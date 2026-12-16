# `noc_router`: the router of a 4 × 4 array of cores, with upsets in the cores

Sequential design task with a contract. You design the module `noc_router`, one router cell. The testbench is a fixed
harness that places 16 copies of your router in a 4 × 4 grid, one per tile, next to a core each, and owns the links
between the routers and the three memories at the edges of the grid. Your job is a router that keeps the contract
below for every traffic the cores may produce, at the lowest cost.

## The array

Every tile holds one core (`accel_core`, a matrix-multiply core that reads words of X and W and writes words of Y)
and one router. Every tile has its own X, W and Y memory contents of 16 words each; the memories sit on three sides of
the grid and every route is a straight line:

| Traffic | Route | Memory port |
|---|---|---|
| X reads | requests travel west along the tile's row, the responses come back east | west end of each row |
| W reads | requests travel north along the tile's column, the responses come back south | north end of each column |
| Y writes | travel east along the tile's row | east end of each row |

So a row or a column is a line of four routers that ends in a port, and a router is at distance 0, 1, 2 or 3 from each
of its three ports. The grid owns one register on every link, also on the link between the last router and a port:
what a router drives in one cycle, its neighbour (or the port) sees in the next.

A unit of traffic on a link is a flit: a valid bit, a 2-bit hop tag and a payload. The hop tags tell the ports and the
routers whose flit it is, so that no router needs to know its position:

- A read port answers a request one cycle after it sees it, with the request's tag and the word at the request's
  address in the memory of the tile at distance `tag` from the port.
- The Y port stores a write, in the cycle it sees it, into the memory of the tile at distance `tag` from the port.
- So a router sends its own request or write with tag 0 and adds 1 to the tag of every request or write it forwards;
  a response with tag 0 is its own, and it forwards every other response with the tag reduced by 1.

A link carries one flit per cycle and cannot refuse one: when a router sends its own flit in a cycle in which its
neighbour's flit arrives for forwarding, one of the two is lost unless the router stores it. Avoiding or resolving
this is the design problem.

## Ports

Module name `noc_router`. All signals are synchronous to `clk`; `rst` is asynchronous and active high (Spire's
framework reset: write the design with `with_clock=True, with_reset=True`). All 16 routers share clock and reset.

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `clk`, `rst` | in | 1 | clock, reset |
| `c_rda_req`, `c_rda_addr` | in | 1, 4 | the core requests one X word in this cycle; its address |
| `c_rdw_req`, `c_rdw_addr` | in | 1, 4 | the same for W |
| `c_wr_valid`, `c_wr_addr`, `c_wr_data` | in | 1, 4, 44 | the core offers one Y word in this cycle |
| `c_rda_valid`, `c_rda_data` | out | 1, 16 | an X response for the core in this cycle; the word |
| `c_rdw_valid`, `c_rdw_data` | out | 1, 16 | the same for W |
| `c_wr_ready` | out | 1 | the router accepts the offered write in this cycle |
| `xq_i_valid`, `xq_i_hop`, `xq_i_addr` | in | 1, 2, 4 | X request from the east neighbour |
| `xq_o_valid`, `xq_o_hop`, `xq_o_addr` | out | 1, 2, 4 | X request to the west neighbour (or the X port) |
| `xr_i_valid`, `xr_i_hop`, `xr_i_data` | in | 1, 2, 16 | X response from the west neighbour (or the X port) |
| `xr_o_valid`, `xr_o_hop`, `xr_o_data` | out | 1, 2, 16 | X response to the east neighbour |
| `wq_i_*`, `wq_o_*` | in, out | 1, 2, 4 | W requests: from the south neighbour, to the north neighbour (or the W port) |
| `wr_i_*`, `wr_o_*` | in, out | 1, 2, 16 | W responses: from the north neighbour (or the W port), to the south neighbour |
| `yw_i_valid`, `yw_i_hop`, `yw_i_addr`, `yw_i_data` | in | 1, 2, 4, 44 | Y write from the west neighbour |
| `yw_o_valid`, `yw_o_hop`, `yw_o_addr`, `yw_o_data` | out | 1, 2, 4, 44 | Y write to the east neighbour (or the Y port) |

A router at the far end of a line has no neighbour there: all wires of that input (valid, hop and data) are
constant 0. Every link register is 0 in all its bits after reset. From then on it takes all wires of its link in
every cycle, so hop and data can be non-zero while valid is low. A design may rely on this.

## The core side

The cores follow the protocol of `accel_core`. In the array a register stage of the harness sits between each core
and its router: what the core drives reaches the router one cycle later, out of a register, and so does what the
router drives on its way to the core; a write the core offers waits in a one-entry buffer of the stage until the
router accepts it. No combinational path leads from a router through its core and back, whatever the router does with
its core-side inputs. The protocol and the contract are stated at the router's own ports, where "the core" is what
the stage drives:

- **Reads.** A request is a cycle with `c_rd*_req` high. The router cannot refuse it. Responses on a channel go to
  the core in request order, at most one per cycle, at least one cycle after their request.
- **Writes.** A write is accepted in a cycle in which `c_wr_valid` and `c_wr_ready` are both high.
- **What the cores promise (C1).** A core never has more than **2 requests outstanding** per read channel: it issues a
  request only if at most one earlier request of that channel is still unanswered after this cycle's response.
  Nothing else is promised: the contract is for every traffic that keeps this limit, not for one core.

**Upsets.** The cores of this array are built for upsets: one register bit of a core may be inverted once during its
run. Such a core still finishes with the right result or raises an error signal. A supervisor of the harness sits
between each core and its stage. When a core raises the error it hides the core from the stage, waits until the reads
the core left outstanding are answered, and starts the core again from reset. None of this changes your task. What a
stage drives keeps C1 with or without an upset, and the registers of the routers, the links, the stages and the
supervisors are not subject to upsets. A restarted core repeats its reads and writes, so its tile takes about twice as
long, and every cycle of your window counts twice for it.

## Contract

For all memory contents, every traffic that keeps C1, every tile and all time:

1. **Reads are right.** A response to the core answers the tile's oldest outstanding request of that channel, with
   the word at that address of the tile's own memory.
2. **Reads come in time.** In every `d_r − @@STAGE@@` consecutive cycles in which a channel has a request outstanding,
   the core gets at least one response on it.
3. **Writes are taken in time.** In every `d_r − @@STAGE@@` consecutive cycles, `c_wr_ready` is high at least once.
4. **Writes arrive.** The Y port stores for a tile exactly the writes its router accepted, in the order of
   acceptance, each within `d_r − @@STAGE@@` cycles of its acceptance.

`d_r` is the router's **window**. It is counted where the core sees it, with the register stage as part of the
network: a request takes one cycle through the stage and its response one cycle back, so a router that keeps clauses
2 and 3 with `d_r − @@STAGE@@` at its own ports serves its core at least once in every `d_r` cycles, and a write is
stored within `2 · d_r` cycles of the cycle in which the core hands it to the stage. You choose `d_r`; the testbench
reports the window it observed, and no window above **@@D_BOUND@@** is accepted: the cores' own bounds on their run
time are proved for a memory system that serves each channel once in every @@D_BOUND@@ cycles.

## Starting point

`context/starting_point.py`: fixed slots. A free-running 2-bit counter, the same in every router, opens a sending
slot every fourth cycle. In it every router sends its oldest waiting request and accepts an offered write; in the
other three cycles it only forwards. The four flits of a line then travel one link apart and never meet. Each read
channel has two request slots, the write channel none. Its window is @@SP_WINDOW@@: the router farthest from a port
waits up to 3 cycles for the slot and 9 more for the round trip, and the stage adds @@STAGE@@.

## Testbench and cost

By default the testbench drives the core-side ports of the 16 routers with random traffic that keeps C1, five kinds of
it (every tile requesting whenever it may; with probability 1/2 or 1/16 per cycle; bursts; a mix), @@NSEEDS@@ runs of
@@NCYC@@ cycles per kind, and checks clauses 1 to 4 in every cycle for every tile. With `-GCORES=1` it runs the array
itself: 16 copies of a fixed core, each behind its supervisor and its register stage and with its own matrices, until
all are done; then every tile's Y memory must hold its `X · W`. With `-GCORES=1 -GFLIPS=f` each such run is followed
by @@NPASS@@ runs of the same matrices with one upset in each of `f` tiles (all 16 for `f = 16`), at a sampled cycle
and register bit; again every tile's Y memory must hold its `X · W`, and every tile must be done within the bound
proved for the array. It prints:

- `TB_CYCLES total=<d_r>`: the window it **observed**, the largest of the three below plus the @@STAGE@@ cycles of
  the stage;
- `TB_WINDOW`: its parts at the routers' ports, the longest wait for a read response, for `c_wr_ready`, and from
  acceptance to storage;
- `TB_ARRAY`, `TB_ARRAYSTATS` (with `-GCORES=1`): the cycles the cores and the whole array took in the runs without
  an upset, and the window the cores saw behind their stages;
- `TB_FAULTS` (with `-GFLIPS=f`): the upsets, how many led to a restart, and the longest run of a tile with one;
- `TB_READS`, `TB_WRITES`, `TB_RUNSTATS`, `TB_SUMMARY`, then `PASS` or `FAIL`.

The cost and the limit on the router's delay are stated with the task, not here; the cycles the cost counts are the
router's window `d_r`.
