"""accel_core, C3: the starting point's controller with a serial multiply-accumulate (outer-product order).

MAC takes MODE cycles per reduction tile instead of one:
  MODE = 4 : in MAC cycle l (counter `row`): acc[a][b] += A[a][l] * B[l][b] for all a, b   (16 multipliers)
  MODE = 16: in MAC cycle (a, l) (counters `row`, `col`): acc[a][b] += A[a][l] * B[l][b] for all b  (4 multipliers)
The accumulator is read as 0 in the first cycle of the first reduction tile. Everything else (ISSUE, WAIT, WRITE,
one outstanding request per channel, every register twice with `err` = some register differs from its copy) is the
starting point's.
"""
from __future__ import annotations
from functools import reduce

from spire import Bool, Component, IORecord, Input, Output, UInt, Wire
from spire.control_structures import case_, default, else_, if_, switch_
from spire.expr import Const, Register, SInt, cat, fit_width, mux, s_ext, reinterpret

MODULE = "accel_core"
MODE = 16
PIPE = False
PROD = False
PIPE3 = True
BASE = True
PAR = 'bamxiydt'      # 'b': a parity bit per buffer word; 'ba': also per accumulator and base element
WORST_CYCLES = 1096
N, W, WA = 4, 4, 11


def sel4(idx, items):
    if 't' in PAR:      # a two-level mux tree on the index bits
        b0, b1 = idx[0:1], idx[1:2]
        return mux(b1, mux(b0, items[3], items[2]), mux(b0, items[1], items[0]))
    x = items[3]
    for k in reversed(range(3)):
        x = mux(idx == k, items[k], x)
    return x


class Accel(Component):
    def __init__(self):
        n, w, wa = N, W, WA
        self.io = IORecord(
            rda_req=Output(UInt(1)), rda_addr=Output(UInt(4)), rda_valid=Input(UInt(1)), rda_data=Input(UInt(n * w)),
            rdw_req=Output(UInt(1)), rdw_addr=Output(UInt(4)), rdw_valid=Input(UInt(1)), rdw_data=Input(UInt(n * w)),
            wr_valid=Output(UInt(1)), wr_addr=Output(UInt(4)), wr_data=Output(UInt(n * wa)),
            wr_ready=Input(UInt(1)), done=Output(UInt(1)), err=Output(UInt(1)))
        self.elaborate()

    def elaborate(self):
        io = self.io
        n, w, wa = N, W, WA
        S_ISSUE, S_WAIT, S_MAC, S_WRITE, S_DONE = (Const(v, UInt(3)) for v in range(5))
        pairs = []

        errs = []

        def reg(typ, name, copy=True):
            x = Register(typ, init=0, name=name)
            x_n = Wire(typ, name=f"{name}_n")
            x_n <<= x
            x <<= x_n
            if copy:
                x_c = Register(typ, init=0, name=f"{name}_c")
                x_c <<= x_n
                pairs.append((x, x_c))
            return x, x_n

        def parity(e):
            return reduce(lambda a, b: a ^ b, [e[k:k + 1] for k in range(e.typ.width)])

        def elpar(e, ew):
            """One parity bit per `ew`-bit element of `e`, element 0 in bit 0."""
            return cat(*[parity(e[ew * k:ew * (k + 1)]) for k in range(e.typ.width // ew)])

        state, state_n = reg(UInt(3), "state")
        I, I_n = reg(UInt(1), "ti")
        J, J_n = reg(UInt(1), "tj")
        L, L_n = reg(UInt(1), "tl")
        r, r_n = reg(UInt(2), "row")
        if MODE == 16:
            col, col_n = reg(UInt(2), "col")
        got_a, got_a_n = reg(Bool(), "got_a")
        got_w, got_w_n = reg(Bool(), "got_w")
        pb, pa = 'b' in PAR, 'a' in PAR
        a_buf, a_buf_n = map(list, zip(*[reg(UInt(n * w), f"a_buf{k}", copy=not pb) for k in range(n)]))
        b_buf, b_buf_n = map(list, zip(*[reg(UInt(n * w), f"b_buf{k}", copy=not pb) for k in range(n)]))
        acc, acc_n = reg(UInt(n * n * wa), "acc", copy=not pa)
        if BASE:
            base, base_n = reg(UInt(n * wa), "base", copy=not pa)
        if pb:
            a_par, a_par_n = map(list, zip(*[reg(UInt(1), f"a_buf{k}_p", copy=False) for k in range(n)]))
            b_par, b_par_n = map(list, zip(*[reg(UInt(1), f"b_buf{k}_p", copy=False) for k in range(n)]))
            errs += [parity(a_buf[k]) != a_par[k] for k in range(n)] + [parity(b_buf[k]) != b_par[k] for k in range(n)]
        if pa:
            acc_p, acc_p_n = reg(UInt(n * n), "acc_p", copy=False)
            base_p, base_p_n = reg(UInt(n), "base_p", copy=False)
            errs += [elpar(acc, wa) != acc_p, elpar(base, wa) != base_p]
        if PIPE3:
            opa, opa_n = reg(UInt(w), "opa")
            opb, opb_n = reg(UInt(n * w), "opb", copy='o' not in PAR)
            prod, prod_n = reg(UInt(n * 2 * w), "prod")
        if 'o' in PAR:
            opb_p, opb_p_n = reg(UInt(1), "opb_p", copy=False)
            errs += [parity(opb) != opb_p]
        if PROD:
            prod, prod_n = reg(UInt(n * 2 * w), "prod")
        if PIPE:
            opa, opa_n = reg(UInt(w), "opa")
            opb, opb_n = reg(UInt(n * w), "opb")

        r_last = r == n - 1
        l_last = L == 1
        j_last = J == 1
        i_last = I == 1

        row_words = [acc[k * n * wa:(k + 1) * n * wa] for k in range(n)]
        if 'm' in PAR:
            # one read mux: the row to write in WRITE, the next row (for the base register) in MAC
            if 'x' in PAR:      # ... and row 0 (the base register's default) in every other state
                rd_idx = mux(state == Const(2, UInt(3)), (r + 1)[0:2],
                             mux(state == Const(3, UInt(3)), r, Const(0, UInt(2))))
            else:
                rd_idx = mux(state == Const(2, UInt(3)), (r + 1)[0:2], r)
            wr_word = sel4(rd_idx, row_words)
        else:
            wr_word = sel4(r, row_words)

        def sx(e):
            return reinterpret(e, SInt(e.typ.width))

        def macel(base, a, b):
            """11-bit base + a*b (signed 4-bit a, b), wrapped to 11 bits."""
            return reinterpret(fit_width(sx(base) + sx(a) * sx(b), SInt(wa)), UInt(wa))

        if MODE == 4:
            first = (L == 0) & (r == 0)
            b_row = sel4(r, b_buf)
            els = []
            for a in range(n):
                a_el = sel4(r, [a_buf[a][w * k:w * (k + 1)] for k in range(n)])
                for b in range(n):
                    old = acc[wa * (n * a + b):wa * (n * a + b + 1)]
                    base = mux(first, Const(0, UInt(wa)), old)
                    els.append(macel(base, a_el, b_row[w * b:w * (b + 1)]))
            y_word = cat(*els)
        else:
            first = (L == 0) & (col == 0)
            if PIPE:
                b_row, a_el = opb, opa
            else:
                b_row = sel4(col, b_buf)
                a_row = sel4(r, a_buf)
                a_el = sel4(col, [a_row[w * k:w * (k + 1)] for k in range(n)])
            els = []
            for b in range(n):
                old = wr_word[wa * b:wa * (b + 1)]
                if BASE:
                    base_el = base[wa * b:wa * (b + 1)]
                else:
                    base_el = mux(first, Const(0, UInt(wa)), old)
                if PROD or PIPE3:
                    p = prod[2 * w * b:2 * w * (b + 1)]
                    els.append(reinterpret(fit_width(sx(base_el) + sx(p), SInt(wa)), UInt(wa)))
                else:
                    els.append(macel(base_el, a_el, b_row[w * b:w * (b + 1)]))
            if PROD:
                # the products of the next MAC cycle (in WAIT: of the first one), from look-ahead counters
                in_mac = state == S_MAC
                col1 = mux(in_mac, (col + 1)[0:2], Const(0, UInt(2)))
                row1 = mux(in_mac, mux(col == n - 1, (r + 1)[0:2], r), Const(0, UInt(2)))
                a_row1 = sel4(row1, a_buf)
                a_el1 = sel4(col1, [a_row1[w * k:w * (k + 1)] for k in range(n)])
                b_row1 = sel4(col1, b_buf)
                prod_next = cat(*[reinterpret(sx(a_el1) * sx(b_row1[w * b:w * (b + 1)]), UInt(2 * w))
                                  for b in range(n)])
            new_row = cat(*els)
            if BASE:
                # the accumulator row the next MAC cycle adds to, read one cycle ahead (0 at the start of a tile)
                zero_row = Const(0, UInt(n * wa))
                nxt_row = wr_word if 'm' in PAR else sel4((r + 1)[0:2], row_words)
                if 'x' in PAR:
                    # one expression for all states: the read mux gives row 0 outside MAC and WRITE (in WRITE the
                    # base register is not used, and it is reloaded in ISSUE/WAIT before the next MAC)
                    keep_sum = (state == Const(2, UInt(3))) & (col != n - 1)
                    base_n <<= mux(keep_sum, new_row, mux(L == 0, zero_row, wr_word))
                    base_mac = mux(keep_sum, new_row, mux(L == 0, zero_row, wr_word))
                else:
                    base_n <<= mux(L == 0, zero_row, row_words[0])
                    base_mac = mux(col == n - 1, mux(L == 0, zero_row, nxt_row), new_row)
                if pa:
                    par_rows = [acc_p[k * n:(k + 1) * n] for k in range(n)]
                    new_par = elpar(new_row, wa)
                    zero_par = Const(0, UInt(n))
                    if 'x' in PAR:
                        nxt_par = mux(L == 0, zero_par, sel4(rd_idx, par_rows))
                        base_p_n <<= mux(keep_sum, new_par, nxt_par)
                        base_p_mac = mux(keep_sum, new_par, nxt_par)
                    else:
                        base_p_n <<= mux(L == 0, zero_par, par_rows[0])
                        base_p_mac = mux(col == n - 1, mux(L == 0, zero_par, sel4((r + 1)[0:2], par_rows)), new_par)
                    acc_p_mac = cat(*[mux(r == k, new_par, par_rows[k]) for k in range(n)])
            y_word = cat(*[mux(r == k, new_row, row_words[k]) for k in range(n)])

        if PIPE3:
            # three stages: select the operands of MAC cycle k+2 -> multiply (cycle k+1) -> accumulate (cycle k).
            # Outside MAC the operand registers hold the first cycle's operands (A[0][0], B row 0).
            if 'k' in PAR:
                # radix-4 Booth over the shared operand opa: two digits, each selects 0, +-b or +-2b
                def digit(h, m, l):
                    one = m ^ l
                    two = (h & ~m & ~l) | (~h & m & l)
                    neg = h & ~(m & l)
                    return one, two, neg
                zero1 = Const(0, UInt(1))
                d0 = digit(opa[1:2], opa[0:1], zero1)
                d1 = digit(opa[3:4], opa[2:3], opa[1:2])

                def bprod(bel):
                    bx = cat(bel, bel[w - 1:w], bel[w - 1:w])                    # 6-bit sign extension
                    b2 = cat(zero1, bel, bel[w - 1:w])                           # 2b, 6 bits
                    rows = []
                    for one, two, neg in (d0, d1):
                        sel = mux(two, b2, mux(one, bx, Const(0, UInt(6))))
                        rows.append((sel ^ cat(*[neg] * 6), neg))
                    (x0, n0), (x1, n1) = rows
                    x0e = cat(x0, x0[5:6], x0[5:6])                              # 8 bits
                    x1e = cat(Const(0, UInt(2)), x1)                             # (x1 << 2), 8 bits
                    corr = cat(n0, zero1, n1, Const(0, UInt(5)))                 # n0 + 4 n1
                    return (x0e + x1e + corr)[0:2 * w]
                prod_n <<= cat(*[bprod(opb[w * b:w * (b + 1)]) for b in range(n)])
            else:
                prod_n <<= cat(*[reinterpret(sx(opa) * sx(opb[w * b:w * (b + 1)]), UInt(2 * w)) for b in range(n)])
            opa_n <<= a_buf[0][0:w]
            opb_n <<= b_buf[0]
            if 'o' in PAR:
                opb_p_n <<= b_par[0]
            col2 = (col + 2)[0:2]
            row2 = mux(col[1:2] == 1, (r + 1)[0:2], r)
            if 'y' in PAR:
                # one pair of select muxes for all states: index (row, col) + 2 in MAC, (0, 1) in the cycle that
                # enters MAC, (0, 0) otherwise
                in_mac_s = state == Const(2, UInt(3))
                enter = (state == Const(1, UInt(3))) & (got_a | (io.rda_valid == 1)) & (got_w | (io.rdw_valid == 1)) \
                    & (r == n - 1)
                col2 = mux(in_mac_s, col2, cat(enter, Const(0, UInt(1))))
                row2 = mux(in_mac_s, row2, Const(0, UInt(2)))
            a_row2 = sel4(row2, a_buf)
            opa_mac = sel4(col2, [a_row2[w * k:w * (k + 1)] for k in range(n)])
            opb_mac = sel4(col2, b_buf)
            if 'y' in PAR:
                opa_n <<= opa_mac
                opb_n <<= opb_mac
                if 'o' in PAR:
                    opb_p_n <<= sel4(col2, b_par)

        in_issue = state == S_ISSUE
        in_write = state == S_WRITE
        if 'i' in PAR:
            # the next row's requests go out in the cycle the current row's second response arrives (no ISSUE cycle)
            adv = (state == S_WAIT) & (got_a | (io.rda_valid == 1)) & (got_w | (io.rdw_valid == 1)) & (r != n - 1)
            r_eff = mux(state == S_WAIT, (r + 1)[0:2], r)
            io.rda_req <<= in_issue | adv
            io.rdw_req <<= in_issue | adv
            io.rda_addr <<= cat(L, r_eff, I)
            io.rdw_addr <<= cat(J, r_eff, L)
        else:
            io.rda_req <<= in_issue
            io.rdw_req <<= in_issue
            io.rda_addr <<= cat(L, r, I)
            io.rdw_addr <<= cat(J, r, L)
        io.wr_valid <<= in_write
        io.wr_addr <<= cat(J, r, I)
        io.wr_data <<= wr_word
        io.done <<= state == S_DONE
        io.err <<= reduce(lambda a, b: a | b, [x != x_c for x, x_c in pairs] + errs)

        rda_valid = io.rda_valid == 1
        rdw_valid = io.rdw_valid == 1
        wr_done = io.wr_ready == 1
        a_now = got_a | rda_valid
        w_now = got_w | rdw_valid
        with switch_(state):
            with case_(S_ISSUE):
                state_n <<= S_WAIT
            with case_(S_WAIT):
                if PROD:
                    prod_n <<= prod_next
                with if_(rda_valid):
                    got_a_n <<= 1
                    for k in range(n):
                        with if_(r == k):
                            a_buf_n[k] <<= io.rda_data
                            if pb:
                                a_par_n[k] <<= parity(io.rda_data)
                with if_(rdw_valid):
                    got_w_n <<= 1
                    for k in range(n):
                        with if_(r == k):
                            b_buf_n[k] <<= io.rdw_data
                            if pb:
                                b_par_n[k] <<= parity(io.rdw_data)
                with if_(a_now & w_now):
                    got_a_n <<= 0
                    got_w_n <<= 0
                    with if_(r_last):
                        r_n <<= 0
                        if MODE == 16:
                            col_n <<= 0
                        if PIPE:
                            opa_n <<= a_buf[0][0:w]
                            opb_n <<= b_buf[0]
                        if PIPE3 and 'y' not in PAR:
                            opa_n <<= a_buf[0][w:2 * w]
                            opb_n <<= b_buf[1]
                            if 'o' in PAR:
                                opb_p_n <<= b_par[1]
                        state_n <<= S_MAC
                    with else_():
                        r_n <<= r + 1
                        if 'i' not in PAR:
                            state_n <<= S_ISSUE
            with case_(S_MAC):
                acc_n <<= y_word
                if BASE:
                    base_n <<= base_mac
                if pa:
                    base_p_n <<= base_p_mac
                    acc_p_n <<= acc_p_mac
                if PIPE3 and 'y' not in PAR:
                    opa_n <<= opa_mac
                    opb_n <<= opb_mac
                    if 'o' in PAR:
                        opb_p_n <<= sel4(col2, b_par)
                if PROD:
                    prod_n <<= prod_next
                if MODE == 4:
                    step_last = r_last
                    r_n <<= r + 1
                else:
                    col_n <<= col + 1
                    with if_(col == n - 1):
                        r_n <<= r + 1
                    if PIPE:
                        # the operands of the next MAC cycle: A[row'][col'], B[col'] (row', col' = the next counters)
                        col1 = (col + 1)[0:2]
                        row1 = mux(col == n - 1, (r + 1)[0:2], r)
                        a_row1 = sel4(row1, a_buf)
                        opa_n <<= sel4(col1, [a_row1[w * k:w * (k + 1)] for k in range(n)])
                        opb_n <<= sel4(col1, b_buf)
                    step_last = r_last & (col == n - 1)
                with if_(step_last):
                    with if_(l_last):
                        L_n <<= 0
                        state_n <<= S_WRITE
                    with else_():
                        L_n <<= L + 1
                        state_n <<= S_ISSUE
            with case_(S_WRITE):
                with if_(wr_done):
                    with if_(r_last):
                        r_n <<= 0
                        with if_(j_last):
                            J_n <<= 0
                            with if_(i_last):
                                state_n <<= S_DONE
                            with else_():
                                I_n <<= I + 1
                                state_n <<= S_ISSUE
                        with else_():
                            J_n <<= J + 1
                            state_n <<= S_ISSUE
                    with else_():
                        r_n <<= r + 1
            if 'd' not in PAR:
                with default():
                    state_n <<= S_DONE


def build():
    return Accel().to_netlist(MODULE, with_clock=True, with_reset=True)


if __name__ == "__main__":
    build().to_verilog_file("design.v")
