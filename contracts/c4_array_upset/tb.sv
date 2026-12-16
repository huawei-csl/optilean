// Testbench of the noc_router benchmark with upsets (description.md): the router under test in the 4 x 4 grid.
// Five modules: noc_grid (the grid: link registers and memory ports, the model of lean/slot/Spec.lean), c1_traffic
// (a random source that keeps C1, in place of a core), core_stage (the register stage between a core and its router),
// core_supervisor (restarts a core that raises err) and tb (the checks of the router contract).
//
// CORES = 0 (default): 16 traffic sources at the routers' core-side ports. Every run is NCYC cycles of traffic of one
// kind (0: every tile requests and writes whenever it may; 1: with probability 1/2 per cycle; 2: 1/16; 3: bursts; 4: a
// kind per tile), NSEEDS runs per kind. CORES = 1 (-GCORES=1): the array, 16 cores (module accel_core, the fixed core
// at the end of this file, with the contract C3), each behind a core_supervisor and a core_stage and with its own
// task from vectors.dat, NRUNS runs; a run ends when all 16 tiles are done and their writes are stored, and every
// tile's Y memory must hold X·W. A tile is done when its supervisor says so.
//
// FLIPS = 0 (default): the array runs are fault-free. FLIPS = f > 0 (-GFLIPS=f, with CORES = 1): after each
// fault-free run, NPASS further runs of the same 16 tasks with upsets: in f tiles (all 16 for f >= 16) one register
// bit of the core is inverted, at a cycle sampled within that tile's fault-free run and a bit sampled over all
// CORE_BITS register bits (flip_en and flip_bit of the core, added by the generator). Checked in every array run:
// every tile's Y memory holds X·W; a tile without an upset is done within CORE_BOUND cycles and its core never
// raises err; a tile with one is done within 2 · CORE_BOUND + 2 · D_BOUND + 2 cycles and restarts at most once.
//
// Checked in every cycle, for every tile (the clauses of RouterGrid.TileOK): a read response answers the oldest
// outstanding request with that tile's memory word; a channel with an outstanding request is never left without a
// response for D_PORT cycles in a row; wr_ready is never low for D_PORT cycles in a row; the Y port stores only
// accepted writes, in order, each within D_PORT cycles; at most 2 requests are outstanding per read channel (C1, the
// rely: an error here is the source's or the core's, or follows from an earlier router error). These checks are at the
// routers' own ports in both kinds of run. A router's window is the one its core sees behind the register stage, at
// most D_BOUND; the stage takes STAGE = 2 cycles of it, so at the routers' ports the limit is D_PORT = D_BOUND - STAGE.
// An array run also checks the stages' core side, where the supervisors drive: a tile waits at most D_BOUND cycles
// (the window the core's bound is proved for) and keeps C1, with or without an upset.
// Plusargs override the parameters without a rebuild: +seed= +nseeds= +ncyc= +nruns= +rot= +npass=.
// Output: TB_CYCLES total=<the observed window: the one at the routers' ports plus STAGE>, TB_WINDOW (its three parts
// at the routers' ports), TB_ARRAY and TB_ARRAYSTATS (the fault-free array runs: the array's cycles and the window the
// cores saw), TB_FAULTS (the upsets and what became of them), TB_READS, TB_WRITES, TB_RUNSTATS, TB_SUMMARY, PASS or
// FAIL.
`timescale 1ns/1ps

module noc_grid (
  input  logic clk, input logic rst,
  input  logic [15:0] c_rda_req, input logic [15:0][3:0] c_rda_addr,
  input  logic [15:0] c_rdw_req, input logic [15:0][3:0] c_rdw_addr,
  input  logic [15:0] c_wr_valid, input logic [15:0][3:0] c_wr_addr, input logic [15:0][43:0] c_wr_data,
  output logic [15:0] c_rda_valid, output logic [15:0][15:0] c_rda_data,
  output logic [15:0] c_rdw_valid, output logic [15:0][15:0] c_rdw_data, output logic [15:0] c_wr_ready,
  // what the Y port of each row stores in this cycle: the tile's column, the address and the word
  output logic [3:0] y_we, output logic [3:0][1:0] y_col, output logic [3:0][3:0] y_addr,
  output logic [3:0][43:0] y_data
);
  // tile (r, c) has index 4*r + c; the testbench writes the memories
  logic [15:0] xmem [0:15][0:15];                    // [tile][address]
  logic [15:0] wmem [0:15][0:15];
  // link registers: what router i sent in the previous cycle (xq, wq, yw) and the response it receives (xr, wr)
  logic [15:0] xq_v, wq_v, yw_v, xr_v, wr_v;
  logic [15:0][1:0] xq_h, wq_h, yw_h, xr_h, wr_h;
  logic [15:0][3:0] xq_a, wq_a, yw_a;
  logic [15:0][15:0] xr_d, wr_d;
  logic [15:0][43:0] yw_d;
  // the routers' outputs of this cycle
  logic [15:0] xq_ov, wq_ov, yw_ov, xr_ov, wr_ov;
  logic [15:0][1:0] xq_oh, wq_oh, yw_oh, xr_oh, wr_oh;
  logic [15:0][3:0] xq_oa, wq_oa, yw_oa;
  logic [15:0][15:0] xr_od, wr_od;
  logic [15:0][43:0] yw_od;

  for (genvar r = 0; r < 4; r++) begin : row
    for (genvar c = 0; c < 4; c++) begin : col
      localparam int I = 4 * r + c;
      logic xq_iv, wq_iv, yw_iv;
      logic [1:0] xq_ih, wq_ih, yw_ih;
      logic [3:0] xq_ia, wq_ia, yw_ia;
      logic [43:0] yw_id;
      if (c < 3) begin : xe                          // X requests come from the east neighbour
        assign xq_iv = xq_v[I + 1]; assign xq_ih = xq_h[I + 1]; assign xq_ia = xq_a[I + 1];
      end else begin : xe
        assign xq_iv = 1'b0; assign xq_ih = '0; assign xq_ia = '0;
      end
      if (r < 3) begin : ws                          // W requests come from the south neighbour
        assign wq_iv = wq_v[I + 4]; assign wq_ih = wq_h[I + 4]; assign wq_ia = wq_a[I + 4];
      end else begin : ws
        assign wq_iv = 1'b0; assign wq_ih = '0; assign wq_ia = '0;
      end
      if (c > 0) begin : yw                          // Y writes come from the west neighbour
        assign yw_iv = yw_v[I - 1]; assign yw_ih = yw_h[I - 1]; assign yw_ia = yw_a[I - 1]; assign yw_id = yw_d[I - 1];
      end else begin : yw
        assign yw_iv = 1'b0; assign yw_ih = '0; assign yw_ia = '0; assign yw_id = '0;
      end
      noc_router u (.clk(clk), .rst(rst),
        .c_rda_req(c_rda_req[I]), .c_rda_addr(c_rda_addr[I]), .c_rdw_req(c_rdw_req[I]), .c_rdw_addr(c_rdw_addr[I]),
        .c_wr_valid(c_wr_valid[I]), .c_wr_addr(c_wr_addr[I]), .c_wr_data(c_wr_data[I]),
        .c_rda_valid(c_rda_valid[I]), .c_rda_data(c_rda_data[I]), .c_rdw_valid(c_rdw_valid[I]),
        .c_rdw_data(c_rdw_data[I]), .c_wr_ready(c_wr_ready[I]),
        .xq_i_valid(xq_iv), .xq_i_hop(xq_ih), .xq_i_addr(xq_ia),
        .xq_o_valid(xq_ov[I]), .xq_o_hop(xq_oh[I]), .xq_o_addr(xq_oa[I]),
        .xr_i_valid(xr_v[I]), .xr_i_hop(xr_h[I]), .xr_i_data(xr_d[I]),
        .xr_o_valid(xr_ov[I]), .xr_o_hop(xr_oh[I]), .xr_o_data(xr_od[I]),
        .wq_i_valid(wq_iv), .wq_i_hop(wq_ih), .wq_i_addr(wq_ia),
        .wq_o_valid(wq_ov[I]), .wq_o_hop(wq_oh[I]), .wq_o_addr(wq_oa[I]),
        .wr_i_valid(wr_v[I]), .wr_i_hop(wr_h[I]), .wr_i_data(wr_d[I]),
        .wr_o_valid(wr_ov[I]), .wr_o_hop(wr_oh[I]), .wr_o_data(wr_od[I]),
        .yw_i_valid(yw_iv), .yw_i_hop(yw_ih), .yw_i_addr(yw_ia), .yw_i_data(yw_id),
        .yw_o_valid(yw_ov[I]), .yw_o_hop(yw_oh[I]), .yw_o_addr(yw_oa[I]), .yw_o_data(yw_od[I]));
    end
  end

  always_ff @(posedge clk or posedge rst) begin
    if (rst) begin
      xq_v <= '0; wq_v <= '0; yw_v <= '0; xr_v <= '0; wr_v <= '0;
      xq_h <= '0; wq_h <= '0; yw_h <= '0; xr_h <= '0; wr_h <= '0;
      xq_a <= '0; wq_a <= '0; yw_a <= '0; xr_d <= '0; wr_d <= '0; yw_d <= '0;
    end else begin
      xq_v <= xq_ov; xq_h <= xq_oh; xq_a <= xq_oa;
      wq_v <= wq_ov; wq_h <= wq_oh; wq_a <= wq_oa;
      yw_v <= yw_ov; yw_h <= yw_oh; yw_a <= yw_oa; yw_d <= yw_od;
      for (int i = 0; i < 16; i++) begin
        if (i % 4 == 0) begin                        // X port of row i/4: the word of the tile at distance hop
          xr_v[i] <= xq_v[i]; xr_h[i] <= xq_h[i]; xr_d[i] <= xmem[i + int'(xq_h[i])][xq_a[i]];
        end else begin
          xr_v[i] <= xr_ov[i - 1]; xr_h[i] <= xr_oh[i - 1]; xr_d[i] <= xr_od[i - 1];
        end
        if (i < 4) begin                             // W port of column i
          wr_v[i] <= wq_v[i]; wr_h[i] <= wq_h[i]; wr_d[i] <= wmem[i + 4 * int'(wq_h[i])][wq_a[i]];
        end else begin
          wr_v[i] <= wr_ov[i - 4]; wr_h[i] <= wr_oh[i - 4]; wr_d[i] <= wr_od[i - 4];
        end
      end
    end
  end
  for (genvar r = 0; r < 4; r++) begin : yport        // Y port of row r: stores the flit at the east end of the row
    assign y_we[r] = yw_v[4 * r + 3]; assign y_col[r] = 2'd3 - yw_h[4 * r + 3];
    assign y_addr[r] = yw_a[4 * r + 3]; assign y_data[r] = yw_d[4 * r + 3];
  end
endmodule

// A source of random traffic with a core's ports. It keeps C1: a request is issued only while fewer than 2 are
// outstanding after this cycle's response. An offered write is held until it is accepted.
module c1_traffic #(parameter int TILE = 0) (
  input  logic clk, input logic rst, input int unsigned seed, input logic [2:0] mode, input logic stop,
  output logic rda_req, output logic [3:0] rda_addr, input logic rda_valid, input logic [15:0] rda_data,
  output logic rdw_req, output logic [3:0] rdw_addr, input logic rdw_valid, input logic [15:0] rdw_data,
  output logic wr_valid, output logic [3:0] wr_addr, output logic [43:0] wr_data, input logic wr_ready,
  output logic done
);
  int unsigned rs;
  function automatic int unsigned rnd();
    rs = rs ^ (rs << 13);
    rs = rs ^ (rs >> 17);
    rs = rs ^ (rs << 5);
    return rs;
  endfunction
  int m;                                             // this tile's kind of traffic
  int left [0:2], kexp [0:2];                        // bursts, per channel: cycles left in the phase, length exponent
  logic [2:0] on;
  function automatic logic draw(input int ch);
    int unsigned u;
    u = rnd();
    if (m == 0) return 1'b1;
    if (m == 1) return u[8];
    if (m == 2) return (u >> 8) % 16 == 0;
    if (left[ch] == 0) begin
      on[ch] = ~on[ch]; left[ch] = 1 + int'((u >> 8) % (32'd4 << kexp[ch]));
    end
    left[ch]--;
    return on[ch];
  endfunction

  logic [1:0] out_a, out_w;                          // outstanding requests at the start of the cycle
  logic want_a, want_w, offer;
  logic [3:0] aa, aw, ay;
  logic [43:0] dy;
  assign rda_req = want_a && (out_a - {1'b0, rda_valid} < 2'd2);
  assign rdw_req = want_w && (out_w - {1'b0, rdw_valid} < 2'd2);
  assign rda_addr = aa; assign rdw_addr = aw;
  assign wr_valid = offer; assign wr_addr = ay; assign wr_data = dy;
  assign done = 1'b0;

  always @(posedge clk or posedge rst) begin
    int unsigned u, v;
    if (rst) begin
      rs = seed ^ (32'h9E3779B9 * (TILE + 1));
      if (rs == 0) rs = 32'd1;
      u = rnd(); u = rnd();
      m = (mode == 3'd4) ? int'((u >> 8) % 4) : int'(mode);
      for (int ch = 0; ch < 3; ch++) begin
        u = rnd(); on[ch] = 1'b0; left[ch] = 0; kexp[ch] = int'((u >> 4) % 6);
      end
      out_a <= '0; out_w <= '0; want_a <= 1'b0; want_w <= 1'b0; offer <= 1'b0;
      aa <= '0; aw <= '0; ay <= '0; dy <= '0;
    end else begin
      out_a <= out_a - {1'b0, rda_valid} + {1'b0, rda_req};
      out_w <= out_w - {1'b0, rdw_valid} + {1'b0, rdw_req};
      want_a <= !stop && draw(0); u = rnd(); aa <= u[11:8];
      want_w <= !stop && draw(1); u = rnd(); aw <= u[11:8];
      if (!offer || wr_ready) begin                  // free, or accepted in this cycle: the next offer
        offer <= !stop && draw(2); u = rnd(); v = rnd(); ay <= u[11:8]; dy <= {v[11:0], u};
      end
    end
  end
endmodule

// The register stage of the harness between a core and its router (array runs): no combinational path leads from one
// to the other. Read requests and read responses pass through one register each way. A write waits in a one-entry
// buffer: the core's wr_ready is "the buffer is empty", the router's c_wr_valid is "the buffer is full", and the buffer
// empties in the cycle after the router accepts.
module core_stage (
  input  logic clk, input logic rst,
  // the core's ports
  input  logic rda_req, input logic [3:0] rda_addr, output logic rda_valid, output logic [15:0] rda_data,
  input  logic rdw_req, input logic [3:0] rdw_addr, output logic rdw_valid, output logic [15:0] rdw_data,
  input  logic wr_valid, input logic [3:0] wr_addr, input logic [43:0] wr_data, output logic wr_ready,
  // the router's core-side ports
  output logic c_rda_req, output logic [3:0] c_rda_addr, input logic c_rda_valid, input logic [15:0] c_rda_data,
  output logic c_rdw_req, output logic [3:0] c_rdw_addr, input logic c_rdw_valid, input logic [15:0] c_rdw_data,
  output logic c_wr_valid, output logic [3:0] c_wr_addr, output logic [43:0] c_wr_data, input logic c_wr_ready
);
  logic full;
  assign wr_ready = !full;
  assign c_wr_valid = full;
  always_ff @(posedge clk or posedge rst) begin
    if (rst) begin
      c_rda_req <= 1'b0; c_rda_addr <= '0; c_rdw_req <= 1'b0; c_rdw_addr <= '0;
      rda_valid <= 1'b0; rda_data <= '0; rdw_valid <= 1'b0; rdw_data <= '0;
      full <= 1'b0; c_wr_addr <= '0; c_wr_data <= '0;
    end else begin
      c_rda_req <= rda_req; c_rda_addr <= rda_addr; c_rdw_req <= rdw_req; c_rdw_addr <= rdw_addr;
      rda_valid <= c_rda_valid; rda_data <= c_rda_data; rdw_valid <= c_rdw_valid; rdw_data <= c_rdw_data;
      if (full) begin
        if (c_wr_ready) full <= 1'b0;
      end else if (wr_valid) begin
        full <= 1'b1; c_wr_addr <= wr_addr; c_wr_data <= wr_data;
      end
    end
  end
endmodule

// The supervisor of a tile (array runs), between a core and its stage; harness, like the stage. It watches the core's
// err and done. From the cycle in which either is high (err first) the stage sees no request and no write of the
// core, and the core is held in reset. After err the supervisor waits until the reads the core left outstanding are
// answered (two counters) and releases the core, which runs again from reset; after done it holds done high. It has
// no timer: the only trigger is the core's err. The model of lean/array/Supervisor.lean.
module core_supervisor (
  input  logic clk, input logic rst,
  // the core's outputs, and its reset
  input  logic k_rda_req, input logic [3:0] k_rda_addr, input logic k_rdw_req, input logic [3:0] k_rdw_addr,
  input  logic k_wr_valid, input logic [3:0] k_wr_addr, input logic [43:0] k_wr_data,
  input  logic k_done, input logic k_err, output logic k_rst,
  // what the stage sees of the core; the read responses the stage hands to the core
  output logic rda_req, output logic [3:0] rda_addr, output logic rdw_req, output logic [3:0] rdw_addr,
  output logic wr_valid, output logic [3:0] wr_addr, output logic [43:0] wr_data, output logic done,
  input  logic rda_valid, input logic rdw_valid,
  output logic [1:0] mode                            // 0: the core runs; 1: waiting for the outstanding reads; 2: done
);
  logic [2:0] na, nw;                                // outstanding requests per read channel
  logic pass;
  assign pass = (mode == 2'd0) && !k_err && !k_done;
  assign rda_req = pass && k_rda_req;
  assign rda_addr = pass ? k_rda_addr : '0;
  assign rdw_req = pass && k_rdw_req;
  assign rdw_addr = pass ? k_rdw_addr : '0;
  assign wr_valid = pass && k_wr_valid;
  assign wr_addr = pass ? k_wr_addr : '0;
  assign wr_data = pass ? k_wr_data : '0;
  assign done = (mode == 2'd2) || ((mode == 2'd0) && !k_err && k_done);
  assign k_rst = rst || (mode != 2'd0);
  always_ff @(posedge clk or posedge rst) begin
    if (rst) begin
      mode <= 2'd0; na <= '0; nw <= '0;
    end else begin
      if (mode == 2'd0) mode <= k_err ? 2'd1 : (k_done ? 2'd2 : 2'd0);
      else if (mode == 2'd1) mode <= (na == '0 && nw == '0) ? 2'd0 : 2'd1;
      na <= na - 3'(rda_valid && na != '0) + 3'(rda_req);
      nw <= nw - 3'(rdw_valid && nw != '0) + 3'(rdw_req);
    end
  end
endmodule

module tb #(
  parameter int CORES = 0,                           // 0: random traffic that keeps C1; 1: the array of 16 cores
  parameter int D_BOUND = 20,                        // the longest window the contract allows (at a core's ports)
  parameter int NSEEDS = 4, parameter int NCYC = 4000, parameter int unsigned SEED = 1,
  parameter int NRUNS = 4, parameter int NCASES = 64, parameter int ROT = 0, parameter int WATCHDOG = 100000,
  parameter int FLIPS = 0, parameter int NPASS = 8,  // tiles with an upset per run; runs with upsets per task set
  parameter int CORE_BOUND = 1096,              // the fixed core's bound (C3)
  parameter int CORE_BITS = 504                // its register bits
);
  // the core's task (accel_core): T = D = D' = 8, tile rows of n = 4 elements of w = 4 bits, sums of 11 bits
  localparam int DM = 8, DP = 8, N = 4, W = 4, WACC = 11, NX = 64, NWE = 64, STRIDE = 192;
  localparam int STAGE = 2, D_PORT = D_BOUND - STAGE;  // the stage's cycles; the longest window at a router's ports
  localparam int QD = 8, WD = 64, DRAIN = 2 * D_PORT + 8;

  logic clk, rst = 1'b1;
  initial clk = 1'b0;
  always #5 clk = ~clk;

  logic [15:0] rda_req, rdw_req, wr_valid, rda_valid, rdw_valid, wr_ready, done;
  logic [15:0][3:0] rda_addr, rdw_addr, wr_addr;
  logic [15:0][43:0] wr_data;
  logic [15:0][15:0] rda_data, rdw_data;
  // the stages' core side (array runs): what the stages see of the cores, through the supervisors
  logic [15:0] k_rda_req, k_rdw_req, k_wr_valid, k_rda_valid, k_rdw_valid, k_wr_ready;
  logic [15:0][3:0] k_rda_addr, k_rdw_addr, k_wr_addr;
  logic [15:0][43:0] k_wr_data;
  logic [15:0][15:0] k_rda_data, k_rdw_data;
  logic [15:0] flip_en = '0;                         // upsets (array runs): the cores' flip inputs
  logic [15:0][15:0] flip_bit = '0;
  logic [15:0][1:0] sup_mode;                        // the supervisors' modes
  logic [3:0] y_we;
  logic [3:0][1:0] y_col;
  logic [3:0][3:0] y_addr;
  logic [3:0][43:0] y_data;
  int unsigned run_seed = 1;
  logic [2:0] mode = '0;
  logic stop = 1'b0;

  noc_grid grid (.clk(clk), .rst(rst), .c_rda_req(rda_req), .c_rda_addr(rda_addr), .c_rdw_req(rdw_req),
    .c_rdw_addr(rdw_addr), .c_wr_valid(wr_valid), .c_wr_addr(wr_addr), .c_wr_data(wr_data),
    .c_rda_valid(rda_valid), .c_rda_data(rda_data), .c_rdw_valid(rdw_valid), .c_rdw_data(rdw_data),
    .c_wr_ready(wr_ready), .y_we(y_we), .y_col(y_col), .y_addr(y_addr), .y_data(y_data));

  for (genvar i = 0; i < 16; i++) begin : tile
    if (CORES != 0) begin : g
      logic q_rda_req, q_rdw_req, q_wr_valid, q_done, q_err, q_rst;   // the core's own outputs, and its reset
      logic [3:0] q_rda_addr, q_rdw_addr, q_wr_addr;
      logic [43:0] q_wr_data;
      accel_core core (.clk(clk), .rst(q_rst), .flip_en(flip_en[i]), .flip_bit(flip_bit[i]),
        .rda_req(q_rda_req), .rda_addr(q_rda_addr), .rda_valid(k_rda_valid[i]), .rda_data(k_rda_data[i]),
        .rdw_req(q_rdw_req), .rdw_addr(q_rdw_addr), .rdw_valid(k_rdw_valid[i]), .rdw_data(k_rdw_data[i]),
        .wr_valid(q_wr_valid), .wr_addr(q_wr_addr), .wr_data(q_wr_data), .wr_ready(k_wr_ready[i]),
        .done(q_done), .err(q_err));
      core_supervisor sup (.clk(clk), .rst(rst),
        .k_rda_req(q_rda_req), .k_rda_addr(q_rda_addr), .k_rdw_req(q_rdw_req), .k_rdw_addr(q_rdw_addr),
        .k_wr_valid(q_wr_valid), .k_wr_addr(q_wr_addr), .k_wr_data(q_wr_data), .k_done(q_done), .k_err(q_err),
        .k_rst(q_rst),
        .rda_req(k_rda_req[i]), .rda_addr(k_rda_addr[i]), .rdw_req(k_rdw_req[i]), .rdw_addr(k_rdw_addr[i]),
        .wr_valid(k_wr_valid[i]), .wr_addr(k_wr_addr[i]), .wr_data(k_wr_data[i]), .done(done[i]),
        .rda_valid(k_rda_valid[i]), .rdw_valid(k_rdw_valid[i]), .mode(sup_mode[i]));
      core_stage stage (.clk(clk), .rst(rst),
        .rda_req(k_rda_req[i]), .rda_addr(k_rda_addr[i]), .rda_valid(k_rda_valid[i]), .rda_data(k_rda_data[i]),
        .rdw_req(k_rdw_req[i]), .rdw_addr(k_rdw_addr[i]), .rdw_valid(k_rdw_valid[i]), .rdw_data(k_rdw_data[i]),
        .wr_valid(k_wr_valid[i]), .wr_addr(k_wr_addr[i]), .wr_data(k_wr_data[i]), .wr_ready(k_wr_ready[i]),
        .c_rda_req(rda_req[i]), .c_rda_addr(rda_addr[i]), .c_rda_valid(rda_valid[i]), .c_rda_data(rda_data[i]),
        .c_rdw_req(rdw_req[i]), .c_rdw_addr(rdw_addr[i]), .c_rdw_valid(rdw_valid[i]), .c_rdw_data(rdw_data[i]),
        .c_wr_valid(wr_valid[i]), .c_wr_addr(wr_addr[i]), .c_wr_data(wr_data[i]), .c_wr_ready(wr_ready[i]));
    end else begin : g
      assign {k_rda_req[i], k_rdw_req[i], k_wr_valid[i], k_rda_valid[i], k_rdw_valid[i], k_wr_ready[i]} = '0;
      assign {k_rda_addr[i], k_rdw_addr[i], k_wr_addr[i], k_wr_data[i], k_rda_data[i], k_rdw_data[i]} = '0;
      assign sup_mode[i] = '0;
      c1_traffic #(.TILE(i)) core (.clk(clk), .rst(rst), .seed(run_seed), .mode(mode), .stop(stop),
        .rda_req(rda_req[i]), .rda_addr(rda_addr[i]), .rda_valid(rda_valid[i]), .rda_data(rda_data[i]),
        .rdw_req(rdw_req[i]), .rdw_addr(rdw_addr[i]), .rdw_valid(rdw_valid[i]), .rdw_data(rdw_data[i]),
        .wr_valid(wr_valid[i]), .wr_addr(wr_addr[i]), .wr_data(wr_data[i]), .wr_ready(wr_ready[i]), .done(done[i]));
    end
  end

  // ---- the tasks of the array runs: memory words as in the core's testbench (tile rows, element 0 low) ----
  logic [WACC-1:0] data_all [0:NCASES*STRIDE-1];
  function automatic logic [15:0] x_word(int cs, int addr);
    logic [15:0] v = '0;
    int row = addr / (DM / N), chunk = addr % (DM / N);
    for (int k = 0; k < N; k++) v[W*k +: W] = data_all[cs * STRIDE + row * DM + chunk * N + k][W-1:0];
    return v;
  endfunction
  function automatic logic [15:0] w_word(int cs, int addr);
    logic [15:0] v = '0;
    int row = addr / (DP / N), chunk = addr % (DP / N);
    for (int k = 0; k < N; k++) v[W*k +: W] = data_all[cs * STRIDE + NX + row * DP + chunk * N + k][W-1:0];
    return v;
  endfunction
  function automatic logic [43:0] y_word(int cs, int addr);
    logic [43:0] v = '0;
    int row = addr / (DP / N), chunk = addr % (DP / N);
    for (int k = 0; k < N; k++) v[WACC*k +: WACC] = data_all[cs * STRIDE + NX + NWE + row * DP + chunk * N + k];
    return v;
  endfunction

  // ---- per tile: outstanding read requests (address, cycle), accepted writes not yet stored, the Y memory ----
  int qa_a [0:15][0:QD-1], qa_t [0:15][0:QD-1], qa_h [0:15], qa_n [0:15];
  int qw_a [0:15][0:QD-1], qw_t [0:15][0:QD-1], qw_h [0:15], qw_n [0:15];
  int wl_a [0:15][0:WD-1], wl_t [0:15][0:WD-1], wl_h [0:15], wl_n [0:15];
  logic [43:0] wl_d [0:15][0:WD-1];
  logic [43:0] ymem [0:15][0:15];
  logic written [0:15][0:15];
  int gap_a [0:15], gap_w [0:15], gap_r [0:15], done_t [0:15], cs [0:15];
  // per tile, at the core's own ports (array runs): outstanding read requests and the waits
  int ko_a [0:15], ko_w [0:15], kgap_a [0:15], kgap_w [0:15], kgap_r [0:15];
  // per tile (array runs): the cycle of its upset (0: none), its done cycle in the fault-free run of the same
  // tasks, its restarts, whether its upset came when the core was no longer running, the supervisor's last mode
  int flip_at [0:15], ff_done [0:15], restarts [0:15];
  logic late [0:15];
  logic [1:0] mode_q [0:15];
  int n_flips = 0, n_restarted = 0, n_masked = 0, n_late = 0, upset_max = 0, ff_runs = 0;

  int total_cycles = 0, total_reads = 0, total_writes = 0, total_checks = 0, total_errors = 0, runs = 0;
  int rd_gap_max = 0, rdy_gap_max = 0, wr_delay_max = 0, rd_lat_max = 0, out_max = 0, last_store = 0, post_done = 0;
  int gap_dist [0:3] = '{0, 0, 0, 0};                // longest read gap by the tile's distance from the port
  int cyc_max = 0, cyc_min = 0, cyc_sum = 0, cyc_n = 0, array_max = 0;
  int k_rd_gap_max = 0, k_rdy_gap_max = 0, k_out_max = 0;

  task automatic fail(input string msg, input int t, input int i);
    total_errors++;
    if (total_errors <= 20) $display("TB_ERROR run=%0d cycle=%0d tile=(%0d,%0d) %s", runs, t, i / 4, i % 4, msg);
  endtask

  // one cycle of checks, with the outputs of cycle t settled
  task automatic monitor(input int t);
    int i;
    for (int r = 0; r < 4; r++)                      // Y ports first: a write stored now was accepted earlier
      if (y_we[r]) begin
        i = 4 * r + int'(y_col[r]);
        total_checks++; last_store = t;
        if (wl_n[i] == 0) fail("the Y port stores a write that was not accepted", t, i);
        else begin
          if (wl_a[i][wl_h[i]] != int'(y_addr[r]) || wl_d[i][wl_h[i]] !== y_data[r])
            fail("the Y port stores a wrong write", t, i);
          if (t - wl_t[i][wl_h[i]] > wr_delay_max) wr_delay_max = t - wl_t[i][wl_h[i]];
          wl_h[i] = (wl_h[i] + 1) % WD; wl_n[i]--;
        end
        ymem[i][y_addr[r]] = y_data[r]; written[i][y_addr[r]] = 1'b1;
      end
    for (i = 0; i < 16; i++) begin
      if (rda_valid[i]) begin                        // X reads; distance from the port: the column
        total_checks++;
        if (qa_n[i] == 0) fail("X response without an outstanding request", t, i);
        else begin
          if (rda_data[i] !== grid.xmem[i][qa_a[i][qa_h[i]]]) fail("wrong X word", t, i);
          if (t - qa_t[i][qa_h[i]] > rd_lat_max) rd_lat_max = t - qa_t[i][qa_h[i]];
          qa_h[i] = (qa_h[i] + 1) % QD; qa_n[i]--;
        end
        gap_a[i] = 0;
      end else gap_a[i] = (qa_n[i] > 0) ? gap_a[i] + 1 : 0;
      if (gap_a[i] > gap_dist[i % 4]) gap_dist[i % 4] = gap_a[i];
      if (gap_a[i] == D_PORT) fail("no X response for D_PORT cycles", t, i);
      if (rda_req[i]) begin
        if (qa_n[i] < QD) begin
          qa_a[i][(qa_h[i] + qa_n[i]) % QD] = int'(rda_addr[i]); qa_t[i][(qa_h[i] + qa_n[i]) % QD] = t; qa_n[i]++;
        end
        total_reads++;
      end
      if (qa_n[i] > out_max) out_max = qa_n[i];
      if (qa_n[i] > 2) fail("more than 2 X requests outstanding (C1)", t, i);

      if (rdw_valid[i]) begin                        // W reads; distance from the port: the row
        total_checks++;
        if (qw_n[i] == 0) fail("W response without an outstanding request", t, i);
        else begin
          if (rdw_data[i] !== grid.wmem[i][qw_a[i][qw_h[i]]]) fail("wrong W word", t, i);
          if (t - qw_t[i][qw_h[i]] > rd_lat_max) rd_lat_max = t - qw_t[i][qw_h[i]];
          qw_h[i] = (qw_h[i] + 1) % QD; qw_n[i]--;
        end
        gap_w[i] = 0;
      end else gap_w[i] = (qw_n[i] > 0) ? gap_w[i] + 1 : 0;
      if (gap_w[i] > gap_dist[i / 4]) gap_dist[i / 4] = gap_w[i];
      if (gap_w[i] == D_PORT) fail("no W response for D_PORT cycles", t, i);
      if (rdw_req[i]) begin
        if (qw_n[i] < QD) begin
          qw_a[i][(qw_h[i] + qw_n[i]) % QD] = int'(rdw_addr[i]); qw_t[i][(qw_h[i] + qw_n[i]) % QD] = t; qw_n[i]++;
        end
        total_reads++;
      end
      if (qw_n[i] > out_max) out_max = qw_n[i];
      if (qw_n[i] > 2) fail("more than 2 W requests outstanding (C1)", t, i);

      gap_r[i] = wr_ready[i] ? 0 : gap_r[i] + 1;     // writes
      if (gap_r[i] > rdy_gap_max) rdy_gap_max = gap_r[i];
      if (gap_r[i] == D_PORT) fail("wr_ready low for D_PORT cycles", t, i);
      if (wl_n[i] > 0 && t - wl_t[i][wl_h[i]] == D_PORT + 1) fail("accepted write not stored in D_PORT cycles", t, i);
      if (wr_valid[i] && wr_ready[i]) begin
        if (wl_n[i] < WD) begin
          wl_a[i][(wl_h[i] + wl_n[i]) % WD] = int'(wr_addr[i]); wl_d[i][(wl_h[i] + wl_n[i]) % WD] = wr_data[i];
          wl_t[i][(wl_h[i] + wl_n[i]) % WD] = t; wl_n[i]++;
        end
        total_writes++;
      end
      if (gap_a[i] > rd_gap_max) rd_gap_max = gap_a[i];
      if (gap_w[i] > rd_gap_max) rd_gap_max = gap_w[i];
    end
  endtask

  // one cycle of checks at the stages' core side (array runs): behind its stage a tile is never left without a
  // response or with wr_ready low for D_BOUND cycles in a row, and it keeps C1; the supervisors' restarts are counted
  task automatic monitor_cores(input int t);
    for (int i = 0; i < 16; i++) begin
      if (k_rda_valid[i]) begin
        total_checks++;
        if (ko_a[i] == 0) fail("X response at the core without an outstanding request", t, i);
        else ko_a[i]--;
        kgap_a[i] = 0;
      end else kgap_a[i] = (ko_a[i] > 0) ? kgap_a[i] + 1 : 0;
      if (kgap_a[i] == D_BOUND) fail("no X response at the core for D_BOUND cycles", t, i);
      if (k_rda_req[i]) ko_a[i]++;
      if (ko_a[i] > 2) fail("more than 2 X requests outstanding at the core (C1)", t, i);

      if (k_rdw_valid[i]) begin
        total_checks++;
        if (ko_w[i] == 0) fail("W response at the core without an outstanding request", t, i);
        else ko_w[i]--;
        kgap_w[i] = 0;
      end else kgap_w[i] = (ko_w[i] > 0) ? kgap_w[i] + 1 : 0;
      if (kgap_w[i] == D_BOUND) fail("no W response at the core for D_BOUND cycles", t, i);
      if (k_rdw_req[i]) ko_w[i]++;
      if (ko_w[i] > 2) fail("more than 2 W requests outstanding at the core (C1)", t, i);

      kgap_r[i] = k_wr_ready[i] ? 0 : kgap_r[i] + 1;
      if (kgap_r[i] == D_BOUND) fail("wr_ready low at the core for D_BOUND cycles", t, i);
      if (done_t[i] != 0 && (k_rda_req[i] || k_rdw_req[i] || k_wr_valid[i])) post_done++;
      if (kgap_a[i] > k_rd_gap_max) k_rd_gap_max = kgap_a[i];
      if (kgap_w[i] > k_rd_gap_max) k_rd_gap_max = kgap_w[i];
      if (kgap_r[i] > k_rdy_gap_max) k_rdy_gap_max = kgap_r[i];
      if (ko_a[i] > k_out_max) k_out_max = ko_a[i];
      if (ko_w[i] > k_out_max) k_out_max = ko_w[i];
      if (sup_mode[i] == 2'd1 && mode_q[i] == 2'd0) restarts[i]++;
      if (flip_en[i] && sup_mode[i] != 2'd0) late[i] = 1'b1;
      mode_q[i] = sup_mode[i];
    end
  endtask

  task automatic start_run();
    for (int i = 0; i < 16; i++) begin
      qa_h[i] = 0; qa_n[i] = 0; qw_h[i] = 0; qw_n[i] = 0; wl_h[i] = 0; wl_n[i] = 0;
      gap_a[i] = 0; gap_w[i] = 0; gap_r[i] = 0; done_t[i] = 0;
      ko_a[i] = 0; ko_w[i] = 0; kgap_a[i] = 0; kgap_w[i] = 0; kgap_r[i] = 0;
      restarts[i] = 0; late[i] = 1'b0; mode_q[i] = 2'd0;
      for (int a = 0; a < 16; a++) written[i][a] = 1'b0;
    end
    stop = 1'b0; last_store = 0; flip_en = '0;
    rst = 1'b1;
    repeat (3) @(posedge clk);
    #1 rst = 1'b0;
  endtask

  // at the end of a run nothing may be left: every request answered, every accepted write stored (in an array run
  // also at the cores' own ports, and no write still in a stage)
  task automatic end_run(input int t);
    for (int i = 0; i < 16; i++) begin
      total_checks++;
      if (qa_n[i] != 0 || qw_n[i] != 0) fail("a read request was never answered", t, i);
      if (wl_n[i] != 0) fail("an accepted write was never stored", t, i);
      if (CORES != 0 && (ko_a[i] != 0 || ko_w[i] != 0)) fail("a core's read request was never answered", t, i);
      if (CORES != 0 && wr_valid[i]) fail("a write is still in the stage", t, i);
    end
    total_cycles += t; runs++;
  endtask

  // ---- a run of random traffic of kind m ----
  int unsigned ms;
  function automatic int unsigned mrnd();
    ms = ms ^ (ms << 13);
    ms = ms ^ (ms >> 17);
    ms = ms ^ (ms << 5);
    return ms;
  endfunction
  task automatic run_traffic(input int m, input int k, input int unsigned seed, input int ncyc);
    int t;
    int unsigned u;
    run_seed = seed + 32'd7919 * m + 32'd104729 * k; mode = m[2:0];
    ms = run_seed ^ 32'h5851F42D;
    if (ms == 0) ms = 32'd1;
    for (int i = 0; i < 16; i++)
      for (int a = 0; a < 16; a++) begin
        u = mrnd(); grid.xmem[i][a] = u[23:8]; u = mrnd(); grid.wmem[i][a] = u[23:8];
      end
    start_run();
    t = 1;
    forever begin
      @(negedge clk);
      monitor(t);
      if (t == ncyc) stop = 1'b1;
      if (t == ncyc + DRAIN) break;
      @(posedge clk); #1;
      t++;
    end
    end_run(t);
  endtask

  // ---- a run of the array: 16 cores, each with its own task; ends when all are done and the writes are stored ----
  // (a write a core has handed over waits at most D_PORT cycles in its stage and D_PORT more to the Y port)
  // pass 0: fault-free. pass > 0: the same tasks with one upset in each of FLIPS tiles: flip_en is high in cycle
  // flip_at, so the bit is inverted at the clock edge that ends it, with the core's cycles counted as below.
  task automatic run_array(input int k, input int rot, input int pass);
    int t, all_done, c, lo, hi, base, ft;
    int unsigned u;
    for (int i = 0; i < 16; i++) begin
      cs[i] = (16 * k + i + rot) % NCASES; flip_at[i] = 0;
      for (int a = 0; a < 16; a++) begin
        grid.xmem[i][a] = x_word(cs[i], a); grid.wmem[i][a] = w_word(cs[i], a);
      end
    end
    if (pass != 0) begin
      ms = (32'd1 + 32'd7919 * k + 32'd104729 * pass + 32'd15485863 * rot) ^ 32'h5851F42D;
      if (ms == 0) ms = 32'd1;
      u = mrnd(); base = int'(u[11:8]);
      for (int j = 0; j < 16 && j < FLIPS; j++) begin
        ft = (base + 5 * j) % 16;
        u = mrnd(); flip_at[ft] = 1 + int'(u[30:1]) % (ff_done[ft] > 1 ? ff_done[ft] - 1 : 1);
        u = mrnd(); flip_bit[ft] = 16'(int'(u[30:1]) % CORE_BITS);
      end
    end
    start_run();
    t = 1; all_done = 0;
    forever begin
      for (int i = 0; i < 16; i++) flip_en[i] = (flip_at[i] == t);
      @(negedge clk);
      monitor(t);
      monitor_cores(t);
      for (int i = 0; i < 16; i++) if (done[i] && done_t[i] == 0) done_t[i] = t;
      if (all_done == 0 && (&done)) all_done = t;
      if (all_done != 0 && t >= all_done + 2 * D_PORT + 1) break;
      if (t > WATCHDOG) begin
        fail("not all cores done within WATCHDOG cycles", t, 0);
        break;
      end
      @(posedge clk); #1;
      t++;
    end
    for (int i = 0; i < 16; i++)
      for (int a = 0; a < 16; a++) begin
        total_checks++;
        if (!written[i][a]) fail($sformatf("Y word %0d not written", a), t, i);
        else if (ymem[i][a] !== y_word(cs[i], a))
          fail($sformatf("Y word %0d expected=%h actual=%h", a, y_word(cs[i], a), ymem[i][a]), t, i);
      end
    for (int i = 0; i < 16; i++) begin               // the bounds of the array theorem, and what became of the upsets
      c = done_t[i] - 1; total_checks++;
      if (flip_at[i] == 0) begin
        if (c > CORE_BOUND) fail($sformatf("done after %0d cycles, bound %0d", c, CORE_BOUND), t, i);
        if (restarts[i] != 0) fail("a core without an upset raised err", t, i);
      end else begin
        n_flips++;
        if (c > 2 * CORE_BOUND + 2 * D_BOUND + 2)
          fail($sformatf("done after %0d cycles with an upset, bound %0d", c, 2 * CORE_BOUND + 2 * D_BOUND + 2), t,
               i);
        if (restarts[i] > 1) fail("a core with one upset was restarted more than once", t, i);
        if (late[i]) n_late++;
        else if (restarts[i] != 0) n_restarted++;
        else n_masked++;
        if (c > upset_max) upset_max = c;
      end
    end
    if (pass != 0) begin
      end_run(t);
      return;
    end
    lo = 0; hi = 0; ff_runs++;
    for (int i = 0; i < 16; i++) begin               // a core's cycles as its own testbench counts them
      c = done_t[i] - 1; ff_done[i] = done_t[i];
      if (i == 0 || c < lo) lo = c;
      if (c > hi) hi = c;
      cyc_sum += c; cyc_n++;
      if (cyc_n == 1 || c < cyc_min) cyc_min = c;
      if (c > cyc_max) cyc_max = c;
    end
    if (hi > array_max) array_max = hi;
    if (last_store > array_max) array_max = last_store;
    $display("TB_ARRAY run=%0d all_done=%0d fastest=%0d slowest=%0d last_store=%0d", k, all_done - 1, lo, hi, last_store);
    if (k == 0)
      for (int r = 0; r < 4; r++)
        $display("TB_TILES row %0d: %0d %0d %0d %0d", r, done_t[4*r] - 1, done_t[4*r+1] - 1, done_t[4*r+2] - 1,
                 done_t[4*r+3] - 1);
    end_run(t);
  endtask

  initial begin
    int nseeds, ncyc, nruns, rot, window, kwin, npass;
    int unsigned seed;
    nseeds = NSEEDS; ncyc = NCYC; nruns = NRUNS; rot = ROT; seed = SEED; npass = NPASS;
    void'($value$plusargs("npass=%d", npass));
    void'($value$plusargs("nseeds=%d", nseeds)); void'($value$plusargs("ncyc=%d", ncyc));
    void'($value$plusargs("nruns=%d", nruns)); void'($value$plusargs("rot=%d", rot));
    void'($value$plusargs("seed=%d", seed));
    if (CORES != 0) begin
      $readmemh("vectors.dat", data_all);
      for (int k = 0; k < nruns; k++) begin
        run_array(k, rot, 0);
        if (FLIPS != 0) for (int p = 1; p <= npass; p++) run_array(k, rot, p);
      end
    end else
      for (int m = 0; m < 5; m++)
        for (int k = 0; k < nseeds; k++) run_traffic(m, k, seed, ncyc);
    window = rd_gap_max + 1;                         // at the routers' ports
    if (rdy_gap_max + 1 > window) window = rdy_gap_max + 1;
    if (wr_delay_max > window) window = wr_delay_max;
    window = window + STAGE;                         // the routers' window: what a core sees behind its stage
    $display("TB_CYCLES total=%0d", window);
    $display("TB_WINDOW observed=%0d allowed=%0d stage=%0d read=%0d ready=%0d write=%0d", window, D_BOUND, STAGE,
             rd_gap_max + 1, rdy_gap_max + 1, wr_delay_max);
    if (CORES != 0) begin
      kwin = k_rd_gap_max + 1;                       // the window the cores saw behind their stages
      if (k_rdy_gap_max + 1 > kwin) kwin = k_rdy_gap_max + 1;
      $write("TB_ARRAYSTATS runs=%0d tiles=%0d core_mean=%0.2f core_min=%0d core_max=%0d array_max=%0d", ff_runs, cyc_n,
             real'(cyc_sum) / cyc_n, cyc_min, cyc_max, array_max);
      $display(" core_window=%0d core_allowed=%0d core_out_max=%0d", kwin, D_BOUND, k_out_max);
      if (FLIPS != 0) begin
        $write("TB_FAULTS runs=%0d flips=%0d restarted=%0d masked=%0d late=%0d", runs - ff_runs, n_flips, n_restarted,
               n_masked, n_late);
        $display(" upset_max=%0d bound=%0d upset_bound=%0d", upset_max, CORE_BOUND, 2 * CORE_BOUND + 2 * D_BOUND + 2);
      end
    end
    $display("TB_READS total=%0d", total_reads);
    $display("TB_WRITES total=%0d", total_writes);
    $write("TB_RUNSTATS runs=%0d mean=%0d.00 max=%0d cycles=%0d rd_gap_max=%0d rdy_gap_max=%0d wr_delay_max=%0d", runs,
           window, window, total_cycles, rd_gap_max, rdy_gap_max, wr_delay_max);
    $write(" rd_lat_max=%0d", rd_lat_max);
    $display(" out_max=%0d gap_by_distance=%0d/%0d/%0d/%0d post_done=%0d", out_max, gap_dist[0], gap_dist[1],
             gap_dist[2], gap_dist[3], post_done);
    $display("TB_SUMMARY total=%0d errors=%0d", total_checks, total_errors);
    if (total_errors != 0) $fatal(1, "FAIL");
    $display("PASS");
    $finish;
  end
endmodule

// ---- the fixed core of the array runs: accel_core, design 70518109ed (src/router_upset/core_70518109ed/), with flip_en and flip_bit ----
// Generated by Spire HDL — https://github.com/huawei-csl/spire-hdl

module accel_core (clk, rst, flip_en, flip_bit, rda_req, rda_addr, rda_valid, rda_data, rdw_req, rdw_addr, rdw_valid, rdw_data, wr_valid, wr_addr, wr_data, wr_ready, done, err);
// Ports
  input  clk;
  input  rst;
  input  flip_en;
  input [15:0] flip_bit;
  output  rda_req;
  output [3:0] rda_addr;
  input  rda_valid;
  input [15:0] rda_data;
  output  rdw_req;
  output [3:0] rdw_addr;
  input  rdw_valid;
  input [15:0] rdw_data;
  output  wr_valid;
  output [3:0] wr_addr;
  output [43:0] wr_data;
  input  wr_ready;
  output  done;
  output  err;
// Wires
  wire [503:0] flip_mask = flip_en ? (504'd1 << flip_bit) : 504'd0;
  wire  sig_0;
  wire  sig_1;
  wire  in_issue;
  wire [2:0] state_n;
  wire [2:0] sig_2;
  wire  cond;
  wire  cond_1;
  wire  cond_2;
  wire  cond_3;
  wire  cmp;
  wire  wr_done;
  wire  r_last;
  wire  r_last_1;
  wire [1:0] row_n;
  wire [2:0] sig_3;
  wire  cond_1_1;
  wire  cond_expr;
  wire  cond_expr_1;
  wire [2:0] sig_4;
  wire [2:0] sig_5;
  wire [1:0] sig_6;
  wire  cond_2_1;
  wire [1:0] sig_7;
  wire [2:0] sig_8;
  wire  cond_3_1;
  wire  cmp_1;
  wire  sig_9;
  wire  sig_10;
  wire [1:0] col_n;
  wire [2:0] sig_11;
  wire  cmp_2;
  wire [2:0] sig_12;
  wire [1:0] sig_13;
  wire  cond_4;
  wire  cond_5;
  wire  cond_6;
  wire  cmp_3;
  wire  sig_14;
  wire  got_a_n;
  wire  sig_15;
  wire  cond_5_1;
  wire  sig_16;
  wire  cond_6_1;
  wire  cond_7;
  wire  rda_valid_1;
  wire  rda_valid_2;
  wire  w_now;
  wire  got_w_n;
  wire  sig_17;
  wire  cond_7_1;
  wire  sig_18;
  wire  cond_8;
  wire  cond_9;
  wire  rdw_valid_1;
  wire  rdw_valid_2;
  wire [2:0] sig_19;
  wire [1:0] sig_20;
  wire [2:0] sig_21;
  wire  cond_9_1;
  wire  cond_expr_1_1;
  wire [2:0] sig_22;
  wire [1:0] sig_23;
  wire  cond_10;
  wire  cond_expr_2;
  wire  j_last;
  wire  tj_n;
  wire [1:0] sig_24;
  wire  cond_11;
  wire [1:0] sig_25;
  wire  sig_26;
  wire  cond_12;
  wire  cond_13;
  wire [2:0] sig_27;
  wire  cond_13_1;
  wire  cond_14;
  wire  cond_expr_3;
  wire  i_last;
  wire  ti_n;
  wire [1:0] sig_28;
  wire  cond_14_1;
  wire [1:0] sig_29;
  wire [2:0] sig_30;
  wire  cond_15;
  wire [2:0] sig_31;
  wire  cond_16;
  wire  cond_17;
  wire  cond_18;
  wire  step_last;
  wire  step_last_1;
  wire  cond_expr_4;
  wire  l_last;
  wire  tl_n;
  wire [1:0] sig_32;
  wire  cond_17_1;
  wire [1:0] sig_33;
  wire  sig_34;
  wire  cond_18_1;
  wire  cond_19;
  wire [2:0] sig_35;
  wire  cond_19_1;
  wire [2:0] sig_36;
  wire  cond_20;
  wire [2:0] sig_37;
  wire  cmp_1_1;
  wire  adv;
  wire  adv_1;
  wire  adv_2;
  wire  adv_3;
  wire  adv_4;
  wire  adv_5;
  wire [3:0] sig_38;
  wire [1:0] sig_39;
  wire  r_eff;
  wire [1:0] sig_40;
  wire [2:0] r_eff_1;
  wire  sig_41;
  wire [3:0] sig_42;
  wire  in_write;
  wire [3:0] sig_43;
  wire [43:0] sig_44;
  wire  sig_45;
  wire  sig_46;
  wire [1:0] sig_47;
  wire  rd_idx;
  wire [1:0] sig_48;
  wire [2:0] rd_idx_1;
  wire [1:0] sig_49;
  wire  sig_50;
  wire [43:0] sig_51;
  wire  sig_52;
  wire  sig_53;
  wire [43:0] sig_54;
  wire [175:0] acc_n;
  wire [175:0] sig_55;
  wire [175:0] sig_56;
  wire [43:0] sig_57;
  wire  y_word;
  wire  y_word_1;
  wire [43:0] sig_58;
  wire [10:0] sig_59;
  wire signed [10:0] sig_60;
  wire signed [11:0] sig_61;
  wire signed [10:0] sig_62;
  wire [10:0] sig_63;
  wire [10:0] sig_64;
  wire [43:0] base_n;
  wire [43:0] sig_65;
  wire [43:0] sig_66;
  wire  keep_sum;
  wire  keep_sum_1;
  wire [43:0] sig_67;
  wire  base_mac;
  wire  base_mac_1;
  wire [43:0] sig_68;
  wire [43:0] sig_69;
  wire  sig_70;
  wire signed [7:0] sig_71;
  wire [7:0] sig_72;
  wire [31:0] prod_n;
  wire [31:0] sig_73;
  wire [7:0] sig_74;
  wire signed [7:0] sig_75;
  wire signed [3:0] sig_76;
  wire [3:0] opa_n;
  wire [3:0] sig_77;
  wire  sig_78;
  wire  sig_79;
  wire [1:0] sig_80;
  wire  in_mac_s;
  wire [1:0] sig_81;
  wire [2:0] col2;
  wire [1:0] sig_82;
  wire  enter;
  wire  enter_1;
  wire  enter_2;
  wire  enter_3;
  wire  enter_4;
  wire  sig_83;
  wire [3:0] sig_84;
  wire  sig_85;
  wire  sig_86;
  wire [3:0] sig_87;
  wire [15:0] sig_88;
  wire  sig_89;
  wire [1:0] sig_90;
  wire [1:0] sig_91;
  wire  row2;
  wire [1:0] sig_92;
  wire [2:0] row2_1;
  wire [15:0] sig_93;
  wire  sig_94;
  wire [15:0] a_buf3_n;
  wire [15:0] sig_95;
  wire  cond_21;
  wire  cond_22;
  wire  sig_96;
  wire [15:0] a_buf2_n;
  wire [15:0] sig_97;
  wire  cond_22_1;
  wire  cond_23;
  wire  sig_98;
  wire  sig_99;
  wire [15:0] sig_100;
  wire [15:0] a_buf1_n;
  wire [15:0] sig_101;
  wire  cond_23_1;
  wire  cond_24;
  wire  sig_102;
  wire  sig_103;
  wire [15:0] a_buf0_n;
  wire [15:0] sig_104;
  wire  cond_24_1;
  wire  cond_25;
  wire  sig_105;
  wire [3:0] sig_106;
  wire [3:0] sig_107;
  wire [3:0] sig_108;
  wire [3:0] sig_109;
  wire signed [3:0] sig_110;
  wire [3:0] sig_111;
  wire [15:0] opb_n;
  wire [15:0] sig_112;
  wire  sig_113;
  wire [15:0] sig_114;
  wire  sig_115;
  wire [15:0] b_buf3_n;
  wire [15:0] sig_116;
  wire  cond_25_1;
  wire  cond_26;
  wire  sig_117;
  wire [15:0] b_buf2_n;
  wire [15:0] sig_118;
  wire  cond_26_1;
  wire  cond_27;
  wire  sig_119;
  wire [15:0] sig_120;
  wire [15:0] b_buf1_n;
  wire [15:0] sig_121;
  wire  cond_27_1;
  wire  cond_28;
  wire  sig_122;
  wire [15:0] b_buf0_n;
  wire [15:0] sig_123;
  wire  cond_28_1;
  wire  cond_29;
  wire  sig_124;
  wire [7:0] sig_125;
  wire signed [7:0] sig_126;
  wire signed [3:0] sig_127;
  wire signed [3:0] sig_128;
  wire [3:0] sig_129;
  wire [7:0] sig_130;
  wire signed [7:0] sig_131;
  wire signed [3:0] sig_132;
  wire signed [3:0] sig_133;
  wire [3:0] sig_134;
  wire [7:0] sig_135;
  wire signed [7:0] sig_136;
  wire signed [3:0] sig_137;
  wire signed [3:0] sig_138;
  wire [3:0] sig_139;
  wire [10:0] sig_140;
  wire signed [10:0] sig_141;
  wire signed [11:0] sig_142;
  wire signed [10:0] sig_143;
  wire [10:0] sig_144;
  wire [10:0] sig_145;
  wire signed [7:0] sig_146;
  wire [7:0] sig_147;
  wire [10:0] sig_148;
  wire signed [10:0] sig_149;
  wire signed [11:0] sig_150;
  wire signed [10:0] sig_151;
  wire [10:0] sig_152;
  wire [10:0] sig_153;
  wire signed [7:0] sig_154;
  wire [7:0] sig_155;
  wire [10:0] sig_156;
  wire signed [10:0] sig_157;
  wire signed [11:0] sig_158;
  wire signed [10:0] sig_159;
  wire [10:0] sig_160;
  wire [10:0] sig_161;
  wire signed [7:0] sig_162;
  wire [7:0] sig_163;
  wire [43:0] sig_164;
  wire [43:0] sig_165;
  wire  y_word_1_1;
  wire [43:0] sig_166;
  wire [43:0] sig_167;
  wire  y_word_2;
  wire [43:0] sig_168;
  wire [43:0] sig_169;
  wire  y_word_3;
  wire [43:0] sig_170;
  wire  sig_171;
  wire  sig_172;
  wire  sig_173;
  wire  sig_174;
  wire  sig_175;
  wire  sig_176;
  wire  sig_177;
  wire  sig_178;
  wire  sig_179;
  wire  sig_180;
  wire  sig_181;
  wire  sig_182;
  wire  sig_183;
  wire  sig_184;
  wire  sig_185;
  wire  sig_186;
  wire  sig_187;
  wire  sig_188;
  wire  sig_189;
  wire  sig_190;
  wire  sig_191;
  wire  sig_192;
  wire  sig_193;
  wire  sig_194;
  wire  sig_195;
  wire  sig_196;
  wire  sig_197;
  wire  sig_198;
  wire  sig_199;
  wire  a_buf0_p_n;
  wire  sig_200;
  wire  cond_29_1;
  wire  sig_201;
  wire  sig_202;
  wire  sig_203;
  wire  sig_204;
  wire  sig_205;
  wire  sig_206;
  wire  sig_207;
  wire  sig_208;
  wire  sig_209;
  wire  sig_210;
  wire  sig_211;
  wire  sig_212;
  wire  sig_213;
  wire  sig_214;
  wire  sig_215;
  wire  sig_216;
  wire  sig_217;
  wire  sig_218;
  wire  sig_219;
  wire  sig_220;
  wire  sig_221;
  wire  sig_222;
  wire  sig_223;
  wire  sig_224;
  wire  sig_225;
  wire  sig_226;
  wire  sig_227;
  wire  sig_228;
  wire  sig_229;
  wire  sig_230;
  wire  sig_231;
  wire  sig_232;
  wire  sig_233;
  wire  sig_234;
  wire  sig_235;
  wire  sig_236;
  wire  sig_237;
  wire  sig_238;
  wire  sig_239;
  wire  sig_240;
  wire  sig_241;
  wire  sig_242;
  wire  sig_243;
  wire  sig_244;
  wire  sig_245;
  wire  sig_246;
  wire  sig_247;
  wire  sig_248;
  wire  a_buf1_p_n;
  wire  sig_249;
  wire  cond_30;
  wire  sig_250;
  wire  sig_251;
  wire  sig_252;
  wire  sig_253;
  wire  sig_254;
  wire  sig_255;
  wire  sig_256;
  wire  sig_257;
  wire  sig_258;
  wire  sig_259;
  wire  sig_260;
  wire  sig_261;
  wire  sig_262;
  wire  sig_263;
  wire  sig_264;
  wire  sig_265;
  wire  sig_266;
  wire  sig_267;
  wire  sig_268;
  wire  sig_269;
  wire  sig_270;
  wire  sig_271;
  wire  sig_272;
  wire  sig_273;
  wire  sig_274;
  wire  sig_275;
  wire  sig_276;
  wire  sig_277;
  wire  sig_278;
  wire  sig_279;
  wire  sig_280;
  wire  sig_281;
  wire  a_buf2_p_n;
  wire  sig_282;
  wire  cond_31;
  wire  sig_283;
  wire  sig_284;
  wire  sig_285;
  wire  sig_286;
  wire  sig_287;
  wire  sig_288;
  wire  sig_289;
  wire  sig_290;
  wire  sig_291;
  wire  sig_292;
  wire  sig_293;
  wire  sig_294;
  wire  sig_295;
  wire  sig_296;
  wire  sig_297;
  wire  sig_298;
  wire  sig_299;
  wire  sig_300;
  wire  sig_301;
  wire  sig_302;
  wire  sig_303;
  wire  sig_304;
  wire  sig_305;
  wire  sig_306;
  wire  sig_307;
  wire  sig_308;
  wire  sig_309;
  wire  sig_310;
  wire  sig_311;
  wire  sig_312;
  wire  sig_313;
  wire  sig_314;
  wire  a_buf3_p_n;
  wire  sig_315;
  wire  cond_32;
  wire  sig_316;
  wire  sig_317;
  wire  sig_318;
  wire  sig_319;
  wire  sig_320;
  wire  sig_321;
  wire  sig_322;
  wire  sig_323;
  wire  sig_324;
  wire  sig_325;
  wire  sig_326;
  wire  sig_327;
  wire  sig_328;
  wire  sig_329;
  wire  sig_330;
  wire  sig_331;
  wire  sig_332;
  wire  sig_333;
  wire  sig_334;
  wire  sig_335;
  wire  sig_336;
  wire  sig_337;
  wire  sig_338;
  wire  sig_339;
  wire  sig_340;
  wire  sig_341;
  wire  sig_342;
  wire  sig_343;
  wire  sig_344;
  wire  sig_345;
  wire  sig_346;
  wire  sig_347;
  wire  b_buf0_p_n;
  wire  sig_348;
  wire  cond_33;
  wire  sig_349;
  wire  sig_350;
  wire  sig_351;
  wire  sig_352;
  wire  sig_353;
  wire  sig_354;
  wire  sig_355;
  wire  sig_356;
  wire  sig_357;
  wire  sig_358;
  wire  sig_359;
  wire  sig_360;
  wire  sig_361;
  wire  sig_362;
  wire  sig_363;
  wire  sig_364;
  wire  sig_365;
  wire  sig_366;
  wire  sig_367;
  wire  sig_368;
  wire  sig_369;
  wire  sig_370;
  wire  sig_371;
  wire  sig_372;
  wire  sig_373;
  wire  sig_374;
  wire  sig_375;
  wire  sig_376;
  wire  sig_377;
  wire  sig_378;
  wire  sig_379;
  wire  sig_380;
  wire  sig_381;
  wire  sig_382;
  wire  sig_383;
  wire  sig_384;
  wire  sig_385;
  wire  sig_386;
  wire  sig_387;
  wire  sig_388;
  wire  sig_389;
  wire  sig_390;
  wire  sig_391;
  wire  sig_392;
  wire  sig_393;
  wire  sig_394;
  wire  sig_395;
  wire  sig_396;
  wire  b_buf1_p_n;
  wire  sig_397;
  wire  cond_34;
  wire  sig_398;
  wire  sig_399;
  wire  sig_400;
  wire  sig_401;
  wire  sig_402;
  wire  sig_403;
  wire  sig_404;
  wire  sig_405;
  wire  sig_406;
  wire  sig_407;
  wire  sig_408;
  wire  sig_409;
  wire  sig_410;
  wire  sig_411;
  wire  sig_412;
  wire  sig_413;
  wire  sig_414;
  wire  sig_415;
  wire  sig_416;
  wire  sig_417;
  wire  sig_418;
  wire  sig_419;
  wire  sig_420;
  wire  sig_421;
  wire  sig_422;
  wire  sig_423;
  wire  sig_424;
  wire  sig_425;
  wire  sig_426;
  wire  sig_427;
  wire  sig_428;
  wire  sig_429;
  wire  b_buf2_p_n;
  wire  sig_430;
  wire  cond_35;
  wire  sig_431;
  wire  sig_432;
  wire  sig_433;
  wire  sig_434;
  wire  sig_435;
  wire  sig_436;
  wire  sig_437;
  wire  sig_438;
  wire  sig_439;
  wire  sig_440;
  wire  sig_441;
  wire  sig_442;
  wire  sig_443;
  wire  sig_444;
  wire  sig_445;
  wire  sig_446;
  wire  sig_447;
  wire  sig_448;
  wire  sig_449;
  wire  sig_450;
  wire  sig_451;
  wire  sig_452;
  wire  sig_453;
  wire  sig_454;
  wire  sig_455;
  wire  sig_456;
  wire  sig_457;
  wire  sig_458;
  wire  sig_459;
  wire  sig_460;
  wire  sig_461;
  wire  sig_462;
  wire  b_buf3_p_n;
  wire  sig_463;
  wire  cond_36;
  wire  sig_464;
  wire  sig_465;
  wire  sig_466;
  wire  sig_467;
  wire  sig_468;
  wire  sig_469;
  wire  sig_470;
  wire  sig_471;
  wire  sig_472;
  wire  sig_473;
  wire  sig_474;
  wire  sig_475;
  wire  sig_476;
  wire  sig_477;
  wire  sig_478;
  wire  sig_479;
  wire  sig_480;
  wire [15:0] sig_481;
  wire  sig_482;
  wire [10:0] sig_483;
  wire  sig_484;
  wire  sig_485;
  wire  sig_486;
  wire  sig_487;
  wire  sig_488;
  wire  sig_489;
  wire  sig_490;
  wire  sig_491;
  wire  sig_492;
  wire  sig_493;
  wire  sig_494;
  wire [10:0] sig_495;
  wire  sig_496;
  wire  sig_497;
  wire  sig_498;
  wire  sig_499;
  wire  sig_500;
  wire  sig_501;
  wire  sig_502;
  wire  sig_503;
  wire  sig_504;
  wire  sig_505;
  wire  sig_506;
  wire [10:0] sig_507;
  wire  sig_508;
  wire  sig_509;
  wire  sig_510;
  wire  sig_511;
  wire  sig_512;
  wire  sig_513;
  wire  sig_514;
  wire  sig_515;
  wire  sig_516;
  wire  sig_517;
  wire  sig_518;
  wire [10:0] sig_519;
  wire  sig_520;
  wire  sig_521;
  wire  sig_522;
  wire  sig_523;
  wire  sig_524;
  wire  sig_525;
  wire  sig_526;
  wire  sig_527;
  wire  sig_528;
  wire  sig_529;
  wire  sig_530;
  wire [10:0] sig_531;
  wire  sig_532;
  wire  sig_533;
  wire  sig_534;
  wire  sig_535;
  wire  sig_536;
  wire  sig_537;
  wire  sig_538;
  wire  sig_539;
  wire  sig_540;
  wire  sig_541;
  wire  sig_542;
  wire [10:0] sig_543;
  wire  sig_544;
  wire  sig_545;
  wire  sig_546;
  wire  sig_547;
  wire  sig_548;
  wire  sig_549;
  wire  sig_550;
  wire  sig_551;
  wire  sig_552;
  wire  sig_553;
  wire  sig_554;
  wire [10:0] sig_555;
  wire  sig_556;
  wire  sig_557;
  wire  sig_558;
  wire  sig_559;
  wire  sig_560;
  wire  sig_561;
  wire  sig_562;
  wire  sig_563;
  wire  sig_564;
  wire  sig_565;
  wire  sig_566;
  wire [10:0] sig_567;
  wire  sig_568;
  wire  sig_569;
  wire  sig_570;
  wire  sig_571;
  wire  sig_572;
  wire  sig_573;
  wire  sig_574;
  wire  sig_575;
  wire  sig_576;
  wire  sig_577;
  wire  sig_578;
  wire [10:0] sig_579;
  wire  sig_580;
  wire  sig_581;
  wire  sig_582;
  wire  sig_583;
  wire  sig_584;
  wire  sig_585;
  wire  sig_586;
  wire  sig_587;
  wire  sig_588;
  wire  sig_589;
  wire  sig_590;
  wire [10:0] sig_591;
  wire  sig_592;
  wire  sig_593;
  wire  sig_594;
  wire  sig_595;
  wire  sig_596;
  wire  sig_597;
  wire  sig_598;
  wire  sig_599;
  wire  sig_600;
  wire  sig_601;
  wire  sig_602;
  wire [10:0] sig_603;
  wire  sig_604;
  wire  sig_605;
  wire  sig_606;
  wire  sig_607;
  wire  sig_608;
  wire  sig_609;
  wire  sig_610;
  wire  sig_611;
  wire  sig_612;
  wire  sig_613;
  wire  sig_614;
  wire [10:0] sig_615;
  wire  sig_616;
  wire  sig_617;
  wire  sig_618;
  wire  sig_619;
  wire  sig_620;
  wire  sig_621;
  wire  sig_622;
  wire  sig_623;
  wire  sig_624;
  wire  sig_625;
  wire  sig_626;
  wire [10:0] sig_627;
  wire  sig_628;
  wire  sig_629;
  wire  sig_630;
  wire  sig_631;
  wire  sig_632;
  wire  sig_633;
  wire  sig_634;
  wire  sig_635;
  wire  sig_636;
  wire  sig_637;
  wire  sig_638;
  wire [10:0] sig_639;
  wire  sig_640;
  wire  sig_641;
  wire  sig_642;
  wire  sig_643;
  wire  sig_644;
  wire  sig_645;
  wire  sig_646;
  wire  sig_647;
  wire  sig_648;
  wire  sig_649;
  wire  sig_650;
  wire [10:0] sig_651;
  wire  sig_652;
  wire  sig_653;
  wire  sig_654;
  wire  sig_655;
  wire  sig_656;
  wire  sig_657;
  wire  sig_658;
  wire  sig_659;
  wire  sig_660;
  wire  sig_661;
  wire  sig_662;
  wire [10:0] sig_663;
  wire  sig_664;
  wire  sig_665;
  wire  sig_666;
  wire  sig_667;
  wire  sig_668;
  wire  sig_669;
  wire  sig_670;
  wire  sig_671;
  wire  sig_672;
  wire  sig_673;
  wire [15:0] acc_p_n;
  wire [15:0] sig_674;
  wire [15:0] sig_675;
  wire [3:0] sig_676;
  wire  acc_p_mac;
  wire [3:0] sig_677;
  wire  sig_678;
  wire [10:0] sig_679;
  wire  sig_680;
  wire  sig_681;
  wire  sig_682;
  wire  sig_683;
  wire  sig_684;
  wire  sig_685;
  wire  sig_686;
  wire  sig_687;
  wire  sig_688;
  wire  sig_689;
  wire  sig_690;
  wire [10:0] sig_691;
  wire  sig_692;
  wire  sig_693;
  wire  sig_694;
  wire  sig_695;
  wire  sig_696;
  wire  sig_697;
  wire  sig_698;
  wire  sig_699;
  wire  sig_700;
  wire  sig_701;
  wire  sig_702;
  wire [10:0] sig_703;
  wire  sig_704;
  wire  sig_705;
  wire  sig_706;
  wire  sig_707;
  wire  sig_708;
  wire  sig_709;
  wire  sig_710;
  wire  sig_711;
  wire  sig_712;
  wire  sig_713;
  wire  sig_714;
  wire [10:0] sig_715;
  wire  sig_716;
  wire  sig_717;
  wire  sig_718;
  wire  sig_719;
  wire  sig_720;
  wire  sig_721;
  wire  sig_722;
  wire  sig_723;
  wire  sig_724;
  wire  sig_725;
  wire [3:0] sig_726;
  wire [3:0] sig_727;
  wire  acc_p_mac_1;
  wire [3:0] sig_728;
  wire [3:0] sig_729;
  wire  acc_p_mac_2;
  wire [3:0] sig_730;
  wire [3:0] sig_731;
  wire  acc_p_mac_3;
  wire [3:0] sig_732;
  wire  sig_733;
  wire [3:0] sig_734;
  wire  sig_735;
  wire [10:0] sig_736;
  wire  sig_737;
  wire  sig_738;
  wire  sig_739;
  wire  sig_740;
  wire  sig_741;
  wire  sig_742;
  wire  sig_743;
  wire  sig_744;
  wire  sig_745;
  wire  sig_746;
  wire  sig_747;
  wire [10:0] sig_748;
  wire  sig_749;
  wire  sig_750;
  wire  sig_751;
  wire  sig_752;
  wire  sig_753;
  wire  sig_754;
  wire  sig_755;
  wire  sig_756;
  wire  sig_757;
  wire  sig_758;
  wire  sig_759;
  wire [10:0] sig_760;
  wire  sig_761;
  wire  sig_762;
  wire  sig_763;
  wire  sig_764;
  wire  sig_765;
  wire  sig_766;
  wire  sig_767;
  wire  sig_768;
  wire  sig_769;
  wire  sig_770;
  wire  sig_771;
  wire [10:0] sig_772;
  wire  sig_773;
  wire  sig_774;
  wire  sig_775;
  wire  sig_776;
  wire  sig_777;
  wire  sig_778;
  wire  sig_779;
  wire  sig_780;
  wire  sig_781;
  wire  sig_782;
  wire [3:0] base_p_n;
  wire [3:0] sig_783;
  wire [3:0] sig_784;
  wire [3:0] sig_785;
  wire [3:0] sig_786;
  wire  nxt_par;
  wire [3:0] sig_787;
  wire  sig_788;
  wire [3:0] sig_789;
  wire  sig_790;
  wire [3:0] sig_791;
  wire [3:0] sig_792;
// Registers
  reg [2:0] state;
  reg [1:0] row;
  reg [1:0] col;
  reg  got_a;
  reg  got_w;
  reg  tj;
  reg  ti;
  reg  tl;
  reg [175:0] acc;
  reg [43:0] base;
  reg [31:0] prod;
  reg [3:0] opa;
  reg [15:0] a_buf3;
  reg [15:0] a_buf2;
  reg [15:0] a_buf1;
  reg [15:0] a_buf0;
  reg [15:0] opb;
  reg [15:0] b_buf3;
  reg [15:0] b_buf2;
  reg [15:0] b_buf1;
  reg [15:0] b_buf0;
  reg [2:0] state_c;
  reg  ti_c;
  reg  tj_c;
  reg  tl_c;
  reg [1:0] row_c;
  reg [1:0] col_c;
  reg  got_a_c;
  reg  got_w_c;
  reg [3:0] opa_c;
  reg [15:0] opb_c;
  reg [31:0] prod_c;
  reg  a_buf0_p;
  reg  a_buf1_p;
  reg  a_buf2_p;
  reg  a_buf3_p;
  reg  b_buf0_p;
  reg  b_buf1_p;
  reg  b_buf2_p;
  reg  b_buf3_p;
  reg [15:0] acc_p;
  reg [3:0] base_p;
// Combinational assignments
  assign sig_0 = sig_1;
  assign sig_1 = (in_issue | adv);
  assign in_issue = (state == 3'd0);
  assign state_n = sig_2;
  assign sig_2 = (cond ? 3'd0 : sig_27);
  assign cond = cond_1;
  assign cond_1 = (cond_2 & cond_expr_2);
  assign cond_2 = (cond_3 & r_last);
  assign cond_3 = (cmp & wr_done);
  assign cmp = (state == 3'd3);
  assign wr_done = (wr_ready == 1'd1);
  assign r_last = r_last_1;
  assign r_last_1 = (row == 2'd3);
  assign row_n = sig_3[1:0];
  assign sig_3 = (cond_1_1 ? sig_4 : {{1{1'b0}}, sig_6});
  assign cond_1_1 = (cond_3 & cond_expr);
  assign cond_expr = cond_expr_1;
  assign cond_expr_1 = (~r_last);
  assign sig_4 = sig_5;
  assign sig_5 = (row + 1'd1);
  assign sig_6 = (cond_2_1 ? 2'd0 : sig_7);
  assign cond_2_1 = cond_2;
  assign sig_7 = sig_8[1:0];
  assign sig_8 = (cond_3_1 ? sig_19 : {{1{1'b0}}, sig_20});
  assign cond_3_1 = (cmp_1 & sig_9);
  assign cmp_1 = (state == 3'd2);
  assign sig_9 = sig_10;
  assign sig_10 = (col == 2'd3);
  assign col_n = sig_11[1:0];
  assign sig_11 = (cmp_2 ? sig_12 : {{1{1'b0}}, sig_13});
  assign cmp_2 = cmp_1;
  assign sig_12 = (col + 1'd1);
  assign sig_13 = (cond_4 ? 2'd0 : col);
  assign cond_4 = cond_5;
  assign cond_5 = (cond_6 & r_last);
  assign cond_6 = (cmp_3 & sig_14);
  assign cmp_3 = (state == 3'd1);
  assign sig_14 = ((got_a | rda_valid_1) & w_now);
  assign got_a_n = sig_15;
  assign sig_15 = (cond_5_1 ? 1'd0 : sig_16);
  assign cond_5_1 = cond_6;
  assign sig_16 = (cond_6_1 ? 1'd1 : got_a);
  assign cond_6_1 = cond_7;
  assign cond_7 = (cmp_3 & rda_valid_1);
  assign rda_valid_1 = rda_valid_2;
  assign rda_valid_2 = (rda_valid == 1'd1);
  assign w_now = (got_w | rdw_valid_1);
  assign got_w_n = sig_17;
  assign sig_17 = (cond_7_1 ? 1'd0 : sig_18);
  assign cond_7_1 = cond_6;
  assign sig_18 = (cond_8 ? 1'd1 : got_w);
  assign cond_8 = cond_9;
  assign cond_9 = (cmp_3 & rdw_valid_1);
  assign rdw_valid_1 = rdw_valid_2;
  assign rdw_valid_2 = (rdw_valid == 1'd1);
  assign sig_19 = sig_5;
  assign sig_20 = sig_21[1:0];
  assign sig_21 = (cond_9_1 ? sig_22 : {{1{1'b0}}, sig_23});
  assign cond_9_1 = (cond_6 & cond_expr_1_1);
  assign cond_expr_1_1 = cond_expr_1;
  assign sig_22 = sig_5;
  assign sig_23 = (cond_10 ? 2'd0 : row);
  assign cond_10 = cond_5;
  assign cond_expr_2 = (~j_last);
  assign j_last = (tj == 1'd1);
  assign tj_n = sig_24[0:0];
  assign sig_24 = (cond_11 ? sig_25 : {{1{1'b0}}, sig_26});
  assign cond_11 = cond_1;
  assign sig_25 = (tj + 1'd1);
  assign sig_26 = (cond_12 ? 1'd0 : tj);
  assign cond_12 = cond_13;
  assign cond_13 = (cond_2 & j_last);
  assign sig_27 = (cond_13_1 ? 3'd0 : sig_30);
  assign cond_13_1 = cond_14;
  assign cond_14 = (cond_13 & cond_expr_3);
  assign cond_expr_3 = (~i_last);
  assign i_last = (ti == 1'd1);
  assign ti_n = sig_28[0:0];
  assign sig_28 = (cond_14_1 ? sig_29 : {{1{1'b0}}, ti});
  assign cond_14_1 = cond_14;
  assign sig_29 = (ti + 1'd1);
  assign sig_30 = (cond_15 ? 3'd4 : sig_31);
  assign cond_15 = (cond_13 & i_last);
  assign sig_31 = (cond_16 ? 3'd0 : sig_35);
  assign cond_16 = cond_17;
  assign cond_17 = (cond_18 & cond_expr_4);
  assign cond_18 = (cmp_1 & step_last);
  assign step_last = (r_last_1 & step_last_1);
  assign step_last_1 = sig_10;
  assign cond_expr_4 = (~l_last);
  assign l_last = (tl == 1'd1);
  assign tl_n = sig_32[0:0];
  assign sig_32 = (cond_17_1 ? sig_33 : {{1{1'b0}}, sig_34});
  assign cond_17_1 = cond_17;
  assign sig_33 = (tl + 1'd1);
  assign sig_34 = (cond_18_1 ? 1'd0 : tl);
  assign cond_18_1 = cond_19;
  assign cond_19 = (cond_18 & l_last);
  assign sig_35 = (cond_19_1 ? 3'd3 : sig_36);
  assign cond_19_1 = cond_19;
  assign sig_36 = (cond_20 ? 3'd2 : sig_37);
  assign cond_20 = cond_5;
  assign sig_37 = (cmp_1_1 ? 3'd1 : state);
  assign cmp_1_1 = in_issue;
  assign adv = (((cmp_3 & adv_1) & adv_3) & adv_5);
  assign adv_1 = (got_a | adv_2);
  assign adv_2 = rda_valid_2;
  assign adv_3 = (got_w | adv_4);
  assign adv_4 = rdw_valid_2;
  assign adv_5 = (row != 2'd3);
  assign sig_38 = {ti, sig_39, tl};
  assign sig_39 = (r_eff ? sig_40 : row);
  assign r_eff = cmp_3;
  assign sig_40 = r_eff_1[1:0];
  assign r_eff_1 = sig_5;
  assign sig_41 = sig_1;
  assign sig_42 = {tl, sig_39, tj};
  assign in_write = cmp;
  assign sig_43 = {ti, row, tj};
  assign sig_44 = (sig_45 ? sig_51 : sig_170);
  assign sig_45 = sig_46;
  assign sig_46 = sig_47[1];
  assign sig_47 = (rd_idx ? sig_48 : sig_49);
  assign rd_idx = cmp_1;
  assign sig_48 = rd_idx_1[1:0];
  assign rd_idx_1 = sig_5;
  assign sig_49 = (sig_50 ? row : 2'd0);
  assign sig_50 = cmp;
  assign sig_51 = (sig_52 ? sig_54 : sig_168);
  assign sig_52 = sig_53;
  assign sig_53 = sig_47[0];
  assign sig_54 = acc[175:132];
  assign acc_n = sig_55;
  assign sig_55 = (cmp_2 ? sig_56 : acc);
  assign sig_56 = {sig_169, sig_167, sig_165, sig_57};
  assign sig_57 = (y_word ? sig_58 : sig_164);
  assign y_word = y_word_1;
  assign y_word_1 = (row == 1'd0);
  assign sig_58 = {sig_156, sig_148, sig_140, sig_59};
  assign sig_59 = sig_60;
  assign sig_60 = sig_61[10:0];
  assign sig_61 = (sig_62 + sig_71);
  assign sig_62 = sig_63;
  assign sig_63 = sig_64;
  assign sig_64 = base[10:0];
  assign base_n = sig_65;
  assign sig_65 = (cmp_2 ? sig_66 : sig_68);
  assign sig_66 = (keep_sum ? sig_58 : sig_67);
  assign keep_sum = (cmp_1 & keep_sum_1);
  assign keep_sum_1 = (col != 2'd3);
  assign sig_67 = (base_mac ? 44'd0 : sig_44);
  assign base_mac = base_mac_1;
  assign base_mac_1 = (tl == 1'd0);
  assign sig_68 = (keep_sum ? sig_58 : sig_69);
  assign sig_69 = (sig_70 ? 44'd0 : sig_44);
  assign sig_70 = base_mac_1;
  assign sig_71 = sig_72;
  assign sig_72 = prod[7:0];
  assign prod_n = sig_73;
  assign sig_73 = {sig_135, sig_130, sig_125, sig_74};
  assign sig_74 = sig_75;
  assign sig_75 = (sig_76 * sig_110);
  assign sig_76 = opa;
  assign opa_n = sig_77;
  assign sig_77 = (sig_78 ? sig_84 : sig_107);
  assign sig_78 = sig_79;
  assign sig_79 = sig_80[1];
  assign sig_80 = (in_mac_s ? sig_81 : sig_82);
  assign in_mac_s = cmp_1;
  assign sig_81 = col2[1:0];
  assign col2 = (col + 2'd2);
  assign sig_82 = {1'd0, enter};
  assign enter = (((cmp_3 & enter_1) & enter_3) & sig_83);
  assign enter_1 = (got_a | enter_2);
  assign enter_2 = rda_valid_2;
  assign enter_3 = (got_w | enter_4);
  assign enter_4 = rdw_valid_2;
  assign sig_83 = r_last_1;
  assign sig_84 = (sig_85 ? sig_87 : sig_106);
  assign sig_85 = sig_86;
  assign sig_86 = sig_80[0];
  assign sig_87 = sig_88[15:12];
  assign sig_88 = (sig_89 ? sig_93 : sig_100);
  assign sig_89 = sig_90[1];
  assign sig_90 = (in_mac_s ? sig_91 : 2'd0);
  assign sig_91 = (row2 ? sig_92 : row);
  assign row2 = (col[1] == 1'd1);
  assign sig_92 = row2_1[1:0];
  assign row2_1 = sig_5;
  assign sig_93 = (sig_94 ? a_buf3 : a_buf2);
  assign sig_94 = sig_90[0];
  assign a_buf3_n = sig_95;
  assign sig_95 = (cond_21 ? rda_data : a_buf3);
  assign cond_21 = cond_22;
  assign cond_22 = (cond_7 & sig_96);
  assign sig_96 = r_last_1;
  assign a_buf2_n = sig_97;
  assign sig_97 = (cond_22_1 ? rda_data : a_buf2);
  assign cond_22_1 = cond_23;
  assign cond_23 = (cond_7 & sig_98);
  assign sig_98 = sig_99;
  assign sig_99 = (row == 2'd2);
  assign sig_100 = (sig_94 ? a_buf1 : a_buf0);
  assign a_buf1_n = sig_101;
  assign sig_101 = (cond_23_1 ? rda_data : a_buf1);
  assign cond_23_1 = cond_24;
  assign cond_24 = (cond_7 & sig_102);
  assign sig_102 = sig_103;
  assign sig_103 = (row == 1'd1);
  assign a_buf0_n = sig_104;
  assign sig_104 = (cond_24_1 ? rda_data : a_buf0);
  assign cond_24_1 = cond_25;
  assign cond_25 = (cond_7 & sig_105);
  assign sig_105 = y_word_1;
  assign sig_106 = sig_88[11:8];
  assign sig_107 = (sig_85 ? sig_108 : sig_109);
  assign sig_108 = sig_88[7:4];
  assign sig_109 = sig_88[3:0];
  assign sig_110 = sig_111;
  assign sig_111 = opb[3:0];
  assign opb_n = sig_112;
  assign sig_112 = (sig_113 ? sig_114 : sig_120);
  assign sig_113 = sig_79;
  assign sig_114 = (sig_115 ? b_buf3 : b_buf2);
  assign sig_115 = sig_86;
  assign b_buf3_n = sig_116;
  assign sig_116 = (cond_25_1 ? rdw_data : b_buf3);
  assign cond_25_1 = cond_26;
  assign cond_26 = (cond_9 & sig_117);
  assign sig_117 = r_last_1;
  assign b_buf2_n = sig_118;
  assign sig_118 = (cond_26_1 ? rdw_data : b_buf2);
  assign cond_26_1 = cond_27;
  assign cond_27 = (cond_9 & sig_119);
  assign sig_119 = sig_99;
  assign sig_120 = (sig_115 ? b_buf1 : b_buf0);
  assign b_buf1_n = sig_121;
  assign sig_121 = (cond_27_1 ? rdw_data : b_buf1);
  assign cond_27_1 = cond_28;
  assign cond_28 = (cond_9 & sig_122);
  assign sig_122 = sig_103;
  assign b_buf0_n = sig_123;
  assign sig_123 = (cond_28_1 ? rdw_data : b_buf0);
  assign cond_28_1 = cond_29;
  assign cond_29 = (cond_9 & sig_124);
  assign sig_124 = y_word_1;
  assign sig_125 = sig_126;
  assign sig_126 = (sig_127 * sig_128);
  assign sig_127 = opa;
  assign sig_128 = sig_129;
  assign sig_129 = opb[7:4];
  assign sig_130 = sig_131;
  assign sig_131 = (sig_132 * sig_133);
  assign sig_132 = opa;
  assign sig_133 = sig_134;
  assign sig_134 = opb[11:8];
  assign sig_135 = sig_136;
  assign sig_136 = (sig_137 * sig_138);
  assign sig_137 = opa;
  assign sig_138 = sig_139;
  assign sig_139 = opb[15:12];
  assign sig_140 = sig_141;
  assign sig_141 = sig_142[10:0];
  assign sig_142 = (sig_143 + sig_146);
  assign sig_143 = sig_144;
  assign sig_144 = sig_145;
  assign sig_145 = base[21:11];
  assign sig_146 = sig_147;
  assign sig_147 = prod[15:8];
  assign sig_148 = sig_149;
  assign sig_149 = sig_150[10:0];
  assign sig_150 = (sig_151 + sig_154);
  assign sig_151 = sig_152;
  assign sig_152 = sig_153;
  assign sig_153 = base[32:22];
  assign sig_154 = sig_155;
  assign sig_155 = prod[23:16];
  assign sig_156 = sig_157;
  assign sig_157 = sig_158[10:0];
  assign sig_158 = (sig_159 + sig_162);
  assign sig_159 = sig_160;
  assign sig_160 = sig_161;
  assign sig_161 = base[43:33];
  assign sig_162 = sig_163;
  assign sig_163 = prod[31:24];
  assign sig_164 = acc[43:0];
  assign sig_165 = (y_word_1_1 ? sig_58 : sig_166);
  assign y_word_1_1 = sig_103;
  assign sig_166 = acc[87:44];
  assign sig_167 = (y_word_2 ? sig_58 : sig_168);
  assign y_word_2 = sig_99;
  assign sig_168 = acc[131:88];
  assign sig_169 = (y_word_3 ? sig_58 : sig_54);
  assign y_word_3 = r_last_1;
  assign sig_170 = (sig_52 ? sig_166 : sig_164);
  assign sig_171 = (state == 3'd4);
  assign sig_172 = ((((((((((((((((((((sig_173 | sig_174) | sig_175) | sig_176) | sig_177) | sig_178) | sig_179) | sig_180) | sig_181) | sig_182) | sig_183) | sig_184) | sig_233) | sig_266) | sig_299) | sig_332) | sig_381) | sig_414) | sig_447) | sig_480) | sig_733);
  assign sig_173 = (state != state_c);
  assign sig_174 = (ti != ti_c);
  assign sig_175 = (tj != tj_c);
  assign sig_176 = (tl != tl_c);
  assign sig_177 = (row != row_c);
  assign sig_178 = (col != col_c);
  assign sig_179 = (got_a != got_a_c);
  assign sig_180 = (got_w != got_w_c);
  assign sig_181 = (opa != opa_c);
  assign sig_182 = (opb != opb_c);
  assign sig_183 = (prod != prod_c);
  assign sig_184 = ((((((((((((((((a_buf0[0] ^ sig_185) ^ sig_186) ^ sig_187) ^ sig_188) ^ sig_189) ^ sig_190) ^ sig_191) ^ sig_192) ^ sig_193) ^ sig_194) ^ sig_195) ^ sig_196) ^ sig_197) ^ sig_198) ^ sig_199) != a_buf0_p);
  assign sig_185 = a_buf0[1];
  assign sig_186 = a_buf0[2];
  assign sig_187 = a_buf0[3];
  assign sig_188 = a_buf0[4];
  assign sig_189 = a_buf0[5];
  assign sig_190 = a_buf0[6];
  assign sig_191 = a_buf0[7];
  assign sig_192 = a_buf0[8];
  assign sig_193 = a_buf0[9];
  assign sig_194 = a_buf0[10];
  assign sig_195 = a_buf0[11];
  assign sig_196 = a_buf0[12];
  assign sig_197 = a_buf0[13];
  assign sig_198 = a_buf0[14];
  assign sig_199 = a_buf0[15];
  assign a_buf0_p_n = sig_200;
  assign sig_200 = (cond_29_1 ? sig_201 : a_buf0_p);
  assign cond_29_1 = cond_25;
  assign sig_201 = (((((((((((((((sig_202 ^ sig_203) ^ sig_205) ^ sig_207) ^ sig_209) ^ sig_211) ^ sig_213) ^ sig_215) ^ sig_217) ^ sig_219) ^ sig_221) ^ sig_223) ^ sig_225) ^ sig_227) ^ sig_229) ^ sig_231);
  assign sig_202 = rda_data[0];
  assign sig_203 = sig_204;
  assign sig_204 = rda_data[1];
  assign sig_205 = sig_206;
  assign sig_206 = rda_data[2];
  assign sig_207 = sig_208;
  assign sig_208 = rda_data[3];
  assign sig_209 = sig_210;
  assign sig_210 = rda_data[4];
  assign sig_211 = sig_212;
  assign sig_212 = rda_data[5];
  assign sig_213 = sig_214;
  assign sig_214 = rda_data[6];
  assign sig_215 = sig_216;
  assign sig_216 = rda_data[7];
  assign sig_217 = sig_218;
  assign sig_218 = rda_data[8];
  assign sig_219 = sig_220;
  assign sig_220 = rda_data[9];
  assign sig_221 = sig_222;
  assign sig_222 = rda_data[10];
  assign sig_223 = sig_224;
  assign sig_224 = rda_data[11];
  assign sig_225 = sig_226;
  assign sig_226 = rda_data[12];
  assign sig_227 = sig_228;
  assign sig_228 = rda_data[13];
  assign sig_229 = sig_230;
  assign sig_230 = rda_data[14];
  assign sig_231 = sig_232;
  assign sig_232 = rda_data[15];
  assign sig_233 = ((((((((((((((((a_buf1[0] ^ sig_234) ^ sig_235) ^ sig_236) ^ sig_237) ^ sig_238) ^ sig_239) ^ sig_240) ^ sig_241) ^ sig_242) ^ sig_243) ^ sig_244) ^ sig_245) ^ sig_246) ^ sig_247) ^ sig_248) != a_buf1_p);
  assign sig_234 = a_buf1[1];
  assign sig_235 = a_buf1[2];
  assign sig_236 = a_buf1[3];
  assign sig_237 = a_buf1[4];
  assign sig_238 = a_buf1[5];
  assign sig_239 = a_buf1[6];
  assign sig_240 = a_buf1[7];
  assign sig_241 = a_buf1[8];
  assign sig_242 = a_buf1[9];
  assign sig_243 = a_buf1[10];
  assign sig_244 = a_buf1[11];
  assign sig_245 = a_buf1[12];
  assign sig_246 = a_buf1[13];
  assign sig_247 = a_buf1[14];
  assign sig_248 = a_buf1[15];
  assign a_buf1_p_n = sig_249;
  assign sig_249 = (cond_30 ? sig_250 : a_buf1_p);
  assign cond_30 = cond_24;
  assign sig_250 = (((((((((((((((sig_202 ^ sig_251) ^ sig_252) ^ sig_253) ^ sig_254) ^ sig_255) ^ sig_256) ^ sig_257) ^ sig_258) ^ sig_259) ^ sig_260) ^ sig_261) ^ sig_262) ^ sig_263) ^ sig_264) ^ sig_265);
  assign sig_251 = sig_204;
  assign sig_252 = sig_206;
  assign sig_253 = sig_208;
  assign sig_254 = sig_210;
  assign sig_255 = sig_212;
  assign sig_256 = sig_214;
  assign sig_257 = sig_216;
  assign sig_258 = sig_218;
  assign sig_259 = sig_220;
  assign sig_260 = sig_222;
  assign sig_261 = sig_224;
  assign sig_262 = sig_226;
  assign sig_263 = sig_228;
  assign sig_264 = sig_230;
  assign sig_265 = sig_232;
  assign sig_266 = ((((((((((((((((a_buf2[0] ^ sig_267) ^ sig_268) ^ sig_269) ^ sig_270) ^ sig_271) ^ sig_272) ^ sig_273) ^ sig_274) ^ sig_275) ^ sig_276) ^ sig_277) ^ sig_278) ^ sig_279) ^ sig_280) ^ sig_281) != a_buf2_p);
  assign sig_267 = a_buf2[1];
  assign sig_268 = a_buf2[2];
  assign sig_269 = a_buf2[3];
  assign sig_270 = a_buf2[4];
  assign sig_271 = a_buf2[5];
  assign sig_272 = a_buf2[6];
  assign sig_273 = a_buf2[7];
  assign sig_274 = a_buf2[8];
  assign sig_275 = a_buf2[9];
  assign sig_276 = a_buf2[10];
  assign sig_277 = a_buf2[11];
  assign sig_278 = a_buf2[12];
  assign sig_279 = a_buf2[13];
  assign sig_280 = a_buf2[14];
  assign sig_281 = a_buf2[15];
  assign a_buf2_p_n = sig_282;
  assign sig_282 = (cond_31 ? sig_283 : a_buf2_p);
  assign cond_31 = cond_23;
  assign sig_283 = (((((((((((((((sig_202 ^ sig_284) ^ sig_285) ^ sig_286) ^ sig_287) ^ sig_288) ^ sig_289) ^ sig_290) ^ sig_291) ^ sig_292) ^ sig_293) ^ sig_294) ^ sig_295) ^ sig_296) ^ sig_297) ^ sig_298);
  assign sig_284 = sig_204;
  assign sig_285 = sig_206;
  assign sig_286 = sig_208;
  assign sig_287 = sig_210;
  assign sig_288 = sig_212;
  assign sig_289 = sig_214;
  assign sig_290 = sig_216;
  assign sig_291 = sig_218;
  assign sig_292 = sig_220;
  assign sig_293 = sig_222;
  assign sig_294 = sig_224;
  assign sig_295 = sig_226;
  assign sig_296 = sig_228;
  assign sig_297 = sig_230;
  assign sig_298 = sig_232;
  assign sig_299 = ((((((((((((((((a_buf3[0] ^ sig_300) ^ sig_301) ^ sig_302) ^ sig_303) ^ sig_304) ^ sig_305) ^ sig_306) ^ sig_307) ^ sig_308) ^ sig_309) ^ sig_310) ^ sig_311) ^ sig_312) ^ sig_313) ^ sig_314) != a_buf3_p);
  assign sig_300 = a_buf3[1];
  assign sig_301 = a_buf3[2];
  assign sig_302 = a_buf3[3];
  assign sig_303 = a_buf3[4];
  assign sig_304 = a_buf3[5];
  assign sig_305 = a_buf3[6];
  assign sig_306 = a_buf3[7];
  assign sig_307 = a_buf3[8];
  assign sig_308 = a_buf3[9];
  assign sig_309 = a_buf3[10];
  assign sig_310 = a_buf3[11];
  assign sig_311 = a_buf3[12];
  assign sig_312 = a_buf3[13];
  assign sig_313 = a_buf3[14];
  assign sig_314 = a_buf3[15];
  assign a_buf3_p_n = sig_315;
  assign sig_315 = (cond_32 ? sig_316 : a_buf3_p);
  assign cond_32 = cond_22;
  assign sig_316 = (((((((((((((((sig_202 ^ sig_317) ^ sig_318) ^ sig_319) ^ sig_320) ^ sig_321) ^ sig_322) ^ sig_323) ^ sig_324) ^ sig_325) ^ sig_326) ^ sig_327) ^ sig_328) ^ sig_329) ^ sig_330) ^ sig_331);
  assign sig_317 = sig_204;
  assign sig_318 = sig_206;
  assign sig_319 = sig_208;
  assign sig_320 = sig_210;
  assign sig_321 = sig_212;
  assign sig_322 = sig_214;
  assign sig_323 = sig_216;
  assign sig_324 = sig_218;
  assign sig_325 = sig_220;
  assign sig_326 = sig_222;
  assign sig_327 = sig_224;
  assign sig_328 = sig_226;
  assign sig_329 = sig_228;
  assign sig_330 = sig_230;
  assign sig_331 = sig_232;
  assign sig_332 = ((((((((((((((((b_buf0[0] ^ sig_333) ^ sig_334) ^ sig_335) ^ sig_336) ^ sig_337) ^ sig_338) ^ sig_339) ^ sig_340) ^ sig_341) ^ sig_342) ^ sig_343) ^ sig_344) ^ sig_345) ^ sig_346) ^ sig_347) != b_buf0_p);
  assign sig_333 = b_buf0[1];
  assign sig_334 = b_buf0[2];
  assign sig_335 = b_buf0[3];
  assign sig_336 = b_buf0[4];
  assign sig_337 = b_buf0[5];
  assign sig_338 = b_buf0[6];
  assign sig_339 = b_buf0[7];
  assign sig_340 = b_buf0[8];
  assign sig_341 = b_buf0[9];
  assign sig_342 = b_buf0[10];
  assign sig_343 = b_buf0[11];
  assign sig_344 = b_buf0[12];
  assign sig_345 = b_buf0[13];
  assign sig_346 = b_buf0[14];
  assign sig_347 = b_buf0[15];
  assign b_buf0_p_n = sig_348;
  assign sig_348 = (cond_33 ? sig_349 : b_buf0_p);
  assign cond_33 = cond_29;
  assign sig_349 = (((((((((((((((sig_350 ^ sig_351) ^ sig_353) ^ sig_355) ^ sig_357) ^ sig_359) ^ sig_361) ^ sig_363) ^ sig_365) ^ sig_367) ^ sig_369) ^ sig_371) ^ sig_373) ^ sig_375) ^ sig_377) ^ sig_379);
  assign sig_350 = rdw_data[0];
  assign sig_351 = sig_352;
  assign sig_352 = rdw_data[1];
  assign sig_353 = sig_354;
  assign sig_354 = rdw_data[2];
  assign sig_355 = sig_356;
  assign sig_356 = rdw_data[3];
  assign sig_357 = sig_358;
  assign sig_358 = rdw_data[4];
  assign sig_359 = sig_360;
  assign sig_360 = rdw_data[5];
  assign sig_361 = sig_362;
  assign sig_362 = rdw_data[6];
  assign sig_363 = sig_364;
  assign sig_364 = rdw_data[7];
  assign sig_365 = sig_366;
  assign sig_366 = rdw_data[8];
  assign sig_367 = sig_368;
  assign sig_368 = rdw_data[9];
  assign sig_369 = sig_370;
  assign sig_370 = rdw_data[10];
  assign sig_371 = sig_372;
  assign sig_372 = rdw_data[11];
  assign sig_373 = sig_374;
  assign sig_374 = rdw_data[12];
  assign sig_375 = sig_376;
  assign sig_376 = rdw_data[13];
  assign sig_377 = sig_378;
  assign sig_378 = rdw_data[14];
  assign sig_379 = sig_380;
  assign sig_380 = rdw_data[15];
  assign sig_381 = ((((((((((((((((b_buf1[0] ^ sig_382) ^ sig_383) ^ sig_384) ^ sig_385) ^ sig_386) ^ sig_387) ^ sig_388) ^ sig_389) ^ sig_390) ^ sig_391) ^ sig_392) ^ sig_393) ^ sig_394) ^ sig_395) ^ sig_396) != b_buf1_p);
  assign sig_382 = b_buf1[1];
  assign sig_383 = b_buf1[2];
  assign sig_384 = b_buf1[3];
  assign sig_385 = b_buf1[4];
  assign sig_386 = b_buf1[5];
  assign sig_387 = b_buf1[6];
  assign sig_388 = b_buf1[7];
  assign sig_389 = b_buf1[8];
  assign sig_390 = b_buf1[9];
  assign sig_391 = b_buf1[10];
  assign sig_392 = b_buf1[11];
  assign sig_393 = b_buf1[12];
  assign sig_394 = b_buf1[13];
  assign sig_395 = b_buf1[14];
  assign sig_396 = b_buf1[15];
  assign b_buf1_p_n = sig_397;
  assign sig_397 = (cond_34 ? sig_398 : b_buf1_p);
  assign cond_34 = cond_28;
  assign sig_398 = (((((((((((((((sig_350 ^ sig_399) ^ sig_400) ^ sig_401) ^ sig_402) ^ sig_403) ^ sig_404) ^ sig_405) ^ sig_406) ^ sig_407) ^ sig_408) ^ sig_409) ^ sig_410) ^ sig_411) ^ sig_412) ^ sig_413);
  assign sig_399 = sig_352;
  assign sig_400 = sig_354;
  assign sig_401 = sig_356;
  assign sig_402 = sig_358;
  assign sig_403 = sig_360;
  assign sig_404 = sig_362;
  assign sig_405 = sig_364;
  assign sig_406 = sig_366;
  assign sig_407 = sig_368;
  assign sig_408 = sig_370;
  assign sig_409 = sig_372;
  assign sig_410 = sig_374;
  assign sig_411 = sig_376;
  assign sig_412 = sig_378;
  assign sig_413 = sig_380;
  assign sig_414 = ((((((((((((((((b_buf2[0] ^ sig_415) ^ sig_416) ^ sig_417) ^ sig_418) ^ sig_419) ^ sig_420) ^ sig_421) ^ sig_422) ^ sig_423) ^ sig_424) ^ sig_425) ^ sig_426) ^ sig_427) ^ sig_428) ^ sig_429) != b_buf2_p);
  assign sig_415 = b_buf2[1];
  assign sig_416 = b_buf2[2];
  assign sig_417 = b_buf2[3];
  assign sig_418 = b_buf2[4];
  assign sig_419 = b_buf2[5];
  assign sig_420 = b_buf2[6];
  assign sig_421 = b_buf2[7];
  assign sig_422 = b_buf2[8];
  assign sig_423 = b_buf2[9];
  assign sig_424 = b_buf2[10];
  assign sig_425 = b_buf2[11];
  assign sig_426 = b_buf2[12];
  assign sig_427 = b_buf2[13];
  assign sig_428 = b_buf2[14];
  assign sig_429 = b_buf2[15];
  assign b_buf2_p_n = sig_430;
  assign sig_430 = (cond_35 ? sig_431 : b_buf2_p);
  assign cond_35 = cond_27;
  assign sig_431 = (((((((((((((((sig_350 ^ sig_432) ^ sig_433) ^ sig_434) ^ sig_435) ^ sig_436) ^ sig_437) ^ sig_438) ^ sig_439) ^ sig_440) ^ sig_441) ^ sig_442) ^ sig_443) ^ sig_444) ^ sig_445) ^ sig_446);
  assign sig_432 = sig_352;
  assign sig_433 = sig_354;
  assign sig_434 = sig_356;
  assign sig_435 = sig_358;
  assign sig_436 = sig_360;
  assign sig_437 = sig_362;
  assign sig_438 = sig_364;
  assign sig_439 = sig_366;
  assign sig_440 = sig_368;
  assign sig_441 = sig_370;
  assign sig_442 = sig_372;
  assign sig_443 = sig_374;
  assign sig_444 = sig_376;
  assign sig_445 = sig_378;
  assign sig_446 = sig_380;
  assign sig_447 = ((((((((((((((((b_buf3[0] ^ sig_448) ^ sig_449) ^ sig_450) ^ sig_451) ^ sig_452) ^ sig_453) ^ sig_454) ^ sig_455) ^ sig_456) ^ sig_457) ^ sig_458) ^ sig_459) ^ sig_460) ^ sig_461) ^ sig_462) != b_buf3_p);
  assign sig_448 = b_buf3[1];
  assign sig_449 = b_buf3[2];
  assign sig_450 = b_buf3[3];
  assign sig_451 = b_buf3[4];
  assign sig_452 = b_buf3[5];
  assign sig_453 = b_buf3[6];
  assign sig_454 = b_buf3[7];
  assign sig_455 = b_buf3[8];
  assign sig_456 = b_buf3[9];
  assign sig_457 = b_buf3[10];
  assign sig_458 = b_buf3[11];
  assign sig_459 = b_buf3[12];
  assign sig_460 = b_buf3[13];
  assign sig_461 = b_buf3[14];
  assign sig_462 = b_buf3[15];
  assign b_buf3_p_n = sig_463;
  assign sig_463 = (cond_36 ? sig_464 : b_buf3_p);
  assign cond_36 = cond_26;
  assign sig_464 = (((((((((((((((sig_350 ^ sig_465) ^ sig_466) ^ sig_467) ^ sig_468) ^ sig_469) ^ sig_470) ^ sig_471) ^ sig_472) ^ sig_473) ^ sig_474) ^ sig_475) ^ sig_476) ^ sig_477) ^ sig_478) ^ sig_479);
  assign sig_465 = sig_352;
  assign sig_466 = sig_354;
  assign sig_467 = sig_356;
  assign sig_468 = sig_358;
  assign sig_469 = sig_360;
  assign sig_470 = sig_362;
  assign sig_471 = sig_364;
  assign sig_472 = sig_366;
  assign sig_473 = sig_368;
  assign sig_474 = sig_370;
  assign sig_475 = sig_372;
  assign sig_476 = sig_374;
  assign sig_477 = sig_376;
  assign sig_478 = sig_378;
  assign sig_479 = sig_380;
  assign sig_480 = (sig_481 != acc_p);
  assign sig_481 = {sig_662, sig_650, sig_638, sig_626, sig_614, sig_602, sig_590, sig_578, sig_566, sig_554, sig_542, sig_530, sig_518, sig_506, sig_494, sig_482};
  assign sig_482 = ((((((((((sig_483[0] ^ sig_484) ^ sig_485) ^ sig_486) ^ sig_487) ^ sig_488) ^ sig_489) ^ sig_490) ^ sig_491) ^ sig_492) ^ sig_493);
  assign sig_483 = acc[10:0];
  assign sig_484 = sig_483[1];
  assign sig_485 = sig_483[2];
  assign sig_486 = sig_483[3];
  assign sig_487 = sig_483[4];
  assign sig_488 = sig_483[5];
  assign sig_489 = sig_483[6];
  assign sig_490 = sig_483[7];
  assign sig_491 = sig_483[8];
  assign sig_492 = sig_483[9];
  assign sig_493 = sig_483[10];
  assign sig_494 = ((((((((((sig_495[0] ^ sig_496) ^ sig_497) ^ sig_498) ^ sig_499) ^ sig_500) ^ sig_501) ^ sig_502) ^ sig_503) ^ sig_504) ^ sig_505);
  assign sig_495 = acc[21:11];
  assign sig_496 = sig_495[1];
  assign sig_497 = sig_495[2];
  assign sig_498 = sig_495[3];
  assign sig_499 = sig_495[4];
  assign sig_500 = sig_495[5];
  assign sig_501 = sig_495[6];
  assign sig_502 = sig_495[7];
  assign sig_503 = sig_495[8];
  assign sig_504 = sig_495[9];
  assign sig_505 = sig_495[10];
  assign sig_506 = ((((((((((sig_507[0] ^ sig_508) ^ sig_509) ^ sig_510) ^ sig_511) ^ sig_512) ^ sig_513) ^ sig_514) ^ sig_515) ^ sig_516) ^ sig_517);
  assign sig_507 = acc[32:22];
  assign sig_508 = sig_507[1];
  assign sig_509 = sig_507[2];
  assign sig_510 = sig_507[3];
  assign sig_511 = sig_507[4];
  assign sig_512 = sig_507[5];
  assign sig_513 = sig_507[6];
  assign sig_514 = sig_507[7];
  assign sig_515 = sig_507[8];
  assign sig_516 = sig_507[9];
  assign sig_517 = sig_507[10];
  assign sig_518 = ((((((((((sig_519[0] ^ sig_520) ^ sig_521) ^ sig_522) ^ sig_523) ^ sig_524) ^ sig_525) ^ sig_526) ^ sig_527) ^ sig_528) ^ sig_529);
  assign sig_519 = acc[43:33];
  assign sig_520 = sig_519[1];
  assign sig_521 = sig_519[2];
  assign sig_522 = sig_519[3];
  assign sig_523 = sig_519[4];
  assign sig_524 = sig_519[5];
  assign sig_525 = sig_519[6];
  assign sig_526 = sig_519[7];
  assign sig_527 = sig_519[8];
  assign sig_528 = sig_519[9];
  assign sig_529 = sig_519[10];
  assign sig_530 = ((((((((((sig_531[0] ^ sig_532) ^ sig_533) ^ sig_534) ^ sig_535) ^ sig_536) ^ sig_537) ^ sig_538) ^ sig_539) ^ sig_540) ^ sig_541);
  assign sig_531 = acc[54:44];
  assign sig_532 = sig_531[1];
  assign sig_533 = sig_531[2];
  assign sig_534 = sig_531[3];
  assign sig_535 = sig_531[4];
  assign sig_536 = sig_531[5];
  assign sig_537 = sig_531[6];
  assign sig_538 = sig_531[7];
  assign sig_539 = sig_531[8];
  assign sig_540 = sig_531[9];
  assign sig_541 = sig_531[10];
  assign sig_542 = ((((((((((sig_543[0] ^ sig_544) ^ sig_545) ^ sig_546) ^ sig_547) ^ sig_548) ^ sig_549) ^ sig_550) ^ sig_551) ^ sig_552) ^ sig_553);
  assign sig_543 = acc[65:55];
  assign sig_544 = sig_543[1];
  assign sig_545 = sig_543[2];
  assign sig_546 = sig_543[3];
  assign sig_547 = sig_543[4];
  assign sig_548 = sig_543[5];
  assign sig_549 = sig_543[6];
  assign sig_550 = sig_543[7];
  assign sig_551 = sig_543[8];
  assign sig_552 = sig_543[9];
  assign sig_553 = sig_543[10];
  assign sig_554 = ((((((((((sig_555[0] ^ sig_556) ^ sig_557) ^ sig_558) ^ sig_559) ^ sig_560) ^ sig_561) ^ sig_562) ^ sig_563) ^ sig_564) ^ sig_565);
  assign sig_555 = acc[76:66];
  assign sig_556 = sig_555[1];
  assign sig_557 = sig_555[2];
  assign sig_558 = sig_555[3];
  assign sig_559 = sig_555[4];
  assign sig_560 = sig_555[5];
  assign sig_561 = sig_555[6];
  assign sig_562 = sig_555[7];
  assign sig_563 = sig_555[8];
  assign sig_564 = sig_555[9];
  assign sig_565 = sig_555[10];
  assign sig_566 = ((((((((((sig_567[0] ^ sig_568) ^ sig_569) ^ sig_570) ^ sig_571) ^ sig_572) ^ sig_573) ^ sig_574) ^ sig_575) ^ sig_576) ^ sig_577);
  assign sig_567 = acc[87:77];
  assign sig_568 = sig_567[1];
  assign sig_569 = sig_567[2];
  assign sig_570 = sig_567[3];
  assign sig_571 = sig_567[4];
  assign sig_572 = sig_567[5];
  assign sig_573 = sig_567[6];
  assign sig_574 = sig_567[7];
  assign sig_575 = sig_567[8];
  assign sig_576 = sig_567[9];
  assign sig_577 = sig_567[10];
  assign sig_578 = ((((((((((sig_579[0] ^ sig_580) ^ sig_581) ^ sig_582) ^ sig_583) ^ sig_584) ^ sig_585) ^ sig_586) ^ sig_587) ^ sig_588) ^ sig_589);
  assign sig_579 = acc[98:88];
  assign sig_580 = sig_579[1];
  assign sig_581 = sig_579[2];
  assign sig_582 = sig_579[3];
  assign sig_583 = sig_579[4];
  assign sig_584 = sig_579[5];
  assign sig_585 = sig_579[6];
  assign sig_586 = sig_579[7];
  assign sig_587 = sig_579[8];
  assign sig_588 = sig_579[9];
  assign sig_589 = sig_579[10];
  assign sig_590 = ((((((((((sig_591[0] ^ sig_592) ^ sig_593) ^ sig_594) ^ sig_595) ^ sig_596) ^ sig_597) ^ sig_598) ^ sig_599) ^ sig_600) ^ sig_601);
  assign sig_591 = acc[109:99];
  assign sig_592 = sig_591[1];
  assign sig_593 = sig_591[2];
  assign sig_594 = sig_591[3];
  assign sig_595 = sig_591[4];
  assign sig_596 = sig_591[5];
  assign sig_597 = sig_591[6];
  assign sig_598 = sig_591[7];
  assign sig_599 = sig_591[8];
  assign sig_600 = sig_591[9];
  assign sig_601 = sig_591[10];
  assign sig_602 = ((((((((((sig_603[0] ^ sig_604) ^ sig_605) ^ sig_606) ^ sig_607) ^ sig_608) ^ sig_609) ^ sig_610) ^ sig_611) ^ sig_612) ^ sig_613);
  assign sig_603 = acc[120:110];
  assign sig_604 = sig_603[1];
  assign sig_605 = sig_603[2];
  assign sig_606 = sig_603[3];
  assign sig_607 = sig_603[4];
  assign sig_608 = sig_603[5];
  assign sig_609 = sig_603[6];
  assign sig_610 = sig_603[7];
  assign sig_611 = sig_603[8];
  assign sig_612 = sig_603[9];
  assign sig_613 = sig_603[10];
  assign sig_614 = ((((((((((sig_615[0] ^ sig_616) ^ sig_617) ^ sig_618) ^ sig_619) ^ sig_620) ^ sig_621) ^ sig_622) ^ sig_623) ^ sig_624) ^ sig_625);
  assign sig_615 = acc[131:121];
  assign sig_616 = sig_615[1];
  assign sig_617 = sig_615[2];
  assign sig_618 = sig_615[3];
  assign sig_619 = sig_615[4];
  assign sig_620 = sig_615[5];
  assign sig_621 = sig_615[6];
  assign sig_622 = sig_615[7];
  assign sig_623 = sig_615[8];
  assign sig_624 = sig_615[9];
  assign sig_625 = sig_615[10];
  assign sig_626 = ((((((((((sig_627[0] ^ sig_628) ^ sig_629) ^ sig_630) ^ sig_631) ^ sig_632) ^ sig_633) ^ sig_634) ^ sig_635) ^ sig_636) ^ sig_637);
  assign sig_627 = acc[142:132];
  assign sig_628 = sig_627[1];
  assign sig_629 = sig_627[2];
  assign sig_630 = sig_627[3];
  assign sig_631 = sig_627[4];
  assign sig_632 = sig_627[5];
  assign sig_633 = sig_627[6];
  assign sig_634 = sig_627[7];
  assign sig_635 = sig_627[8];
  assign sig_636 = sig_627[9];
  assign sig_637 = sig_627[10];
  assign sig_638 = ((((((((((sig_639[0] ^ sig_640) ^ sig_641) ^ sig_642) ^ sig_643) ^ sig_644) ^ sig_645) ^ sig_646) ^ sig_647) ^ sig_648) ^ sig_649);
  assign sig_639 = acc[153:143];
  assign sig_640 = sig_639[1];
  assign sig_641 = sig_639[2];
  assign sig_642 = sig_639[3];
  assign sig_643 = sig_639[4];
  assign sig_644 = sig_639[5];
  assign sig_645 = sig_639[6];
  assign sig_646 = sig_639[7];
  assign sig_647 = sig_639[8];
  assign sig_648 = sig_639[9];
  assign sig_649 = sig_639[10];
  assign sig_650 = ((((((((((sig_651[0] ^ sig_652) ^ sig_653) ^ sig_654) ^ sig_655) ^ sig_656) ^ sig_657) ^ sig_658) ^ sig_659) ^ sig_660) ^ sig_661);
  assign sig_651 = acc[164:154];
  assign sig_652 = sig_651[1];
  assign sig_653 = sig_651[2];
  assign sig_654 = sig_651[3];
  assign sig_655 = sig_651[4];
  assign sig_656 = sig_651[5];
  assign sig_657 = sig_651[6];
  assign sig_658 = sig_651[7];
  assign sig_659 = sig_651[8];
  assign sig_660 = sig_651[9];
  assign sig_661 = sig_651[10];
  assign sig_662 = ((((((((((sig_663[0] ^ sig_664) ^ sig_665) ^ sig_666) ^ sig_667) ^ sig_668) ^ sig_669) ^ sig_670) ^ sig_671) ^ sig_672) ^ sig_673);
  assign sig_663 = acc[175:165];
  assign sig_664 = sig_663[1];
  assign sig_665 = sig_663[2];
  assign sig_666 = sig_663[3];
  assign sig_667 = sig_663[4];
  assign sig_668 = sig_663[5];
  assign sig_669 = sig_663[6];
  assign sig_670 = sig_663[7];
  assign sig_671 = sig_663[8];
  assign sig_672 = sig_663[9];
  assign sig_673 = sig_663[10];
  assign acc_p_n = sig_674;
  assign sig_674 = (cmp_2 ? sig_675 : acc_p);
  assign sig_675 = {sig_731, sig_729, sig_727, sig_676};
  assign sig_676 = (acc_p_mac ? sig_677 : sig_726);
  assign acc_p_mac = y_word_1;
  assign sig_677 = {sig_714, sig_702, sig_690, sig_678};
  assign sig_678 = ((((((((((sig_679[0] ^ sig_680) ^ sig_681) ^ sig_682) ^ sig_683) ^ sig_684) ^ sig_685) ^ sig_686) ^ sig_687) ^ sig_688) ^ sig_689);
  assign sig_679 = sig_58[10:0];
  assign sig_680 = sig_679[1];
  assign sig_681 = sig_679[2];
  assign sig_682 = sig_679[3];
  assign sig_683 = sig_679[4];
  assign sig_684 = sig_679[5];
  assign sig_685 = sig_679[6];
  assign sig_686 = sig_679[7];
  assign sig_687 = sig_679[8];
  assign sig_688 = sig_679[9];
  assign sig_689 = sig_679[10];
  assign sig_690 = ((((((((((sig_691[0] ^ sig_692) ^ sig_693) ^ sig_694) ^ sig_695) ^ sig_696) ^ sig_697) ^ sig_698) ^ sig_699) ^ sig_700) ^ sig_701);
  assign sig_691 = sig_58[21:11];
  assign sig_692 = sig_691[1];
  assign sig_693 = sig_691[2];
  assign sig_694 = sig_691[3];
  assign sig_695 = sig_691[4];
  assign sig_696 = sig_691[5];
  assign sig_697 = sig_691[6];
  assign sig_698 = sig_691[7];
  assign sig_699 = sig_691[8];
  assign sig_700 = sig_691[9];
  assign sig_701 = sig_691[10];
  assign sig_702 = ((((((((((sig_703[0] ^ sig_704) ^ sig_705) ^ sig_706) ^ sig_707) ^ sig_708) ^ sig_709) ^ sig_710) ^ sig_711) ^ sig_712) ^ sig_713);
  assign sig_703 = sig_58[32:22];
  assign sig_704 = sig_703[1];
  assign sig_705 = sig_703[2];
  assign sig_706 = sig_703[3];
  assign sig_707 = sig_703[4];
  assign sig_708 = sig_703[5];
  assign sig_709 = sig_703[6];
  assign sig_710 = sig_703[7];
  assign sig_711 = sig_703[8];
  assign sig_712 = sig_703[9];
  assign sig_713 = sig_703[10];
  assign sig_714 = ((((((((((sig_715[0] ^ sig_716) ^ sig_717) ^ sig_718) ^ sig_719) ^ sig_720) ^ sig_721) ^ sig_722) ^ sig_723) ^ sig_724) ^ sig_725);
  assign sig_715 = sig_58[43:33];
  assign sig_716 = sig_715[1];
  assign sig_717 = sig_715[2];
  assign sig_718 = sig_715[3];
  assign sig_719 = sig_715[4];
  assign sig_720 = sig_715[5];
  assign sig_721 = sig_715[6];
  assign sig_722 = sig_715[7];
  assign sig_723 = sig_715[8];
  assign sig_724 = sig_715[9];
  assign sig_725 = sig_715[10];
  assign sig_726 = acc_p[3:0];
  assign sig_727 = (acc_p_mac_1 ? sig_677 : sig_728);
  assign acc_p_mac_1 = sig_103;
  assign sig_728 = acc_p[7:4];
  assign sig_729 = (acc_p_mac_2 ? sig_677 : sig_730);
  assign acc_p_mac_2 = sig_99;
  assign sig_730 = acc_p[11:8];
  assign sig_731 = (acc_p_mac_3 ? sig_677 : sig_732);
  assign acc_p_mac_3 = r_last_1;
  assign sig_732 = acc_p[15:12];
  assign sig_733 = (sig_734 != base_p);
  assign sig_734 = {sig_771, sig_759, sig_747, sig_735};
  assign sig_735 = ((((((((((sig_736[0] ^ sig_737) ^ sig_738) ^ sig_739) ^ sig_740) ^ sig_741) ^ sig_742) ^ sig_743) ^ sig_744) ^ sig_745) ^ sig_746);
  assign sig_736 = sig_64;
  assign sig_737 = sig_736[1];
  assign sig_738 = sig_736[2];
  assign sig_739 = sig_736[3];
  assign sig_740 = sig_736[4];
  assign sig_741 = sig_736[5];
  assign sig_742 = sig_736[6];
  assign sig_743 = sig_736[7];
  assign sig_744 = sig_736[8];
  assign sig_745 = sig_736[9];
  assign sig_746 = sig_736[10];
  assign sig_747 = ((((((((((sig_748[0] ^ sig_749) ^ sig_750) ^ sig_751) ^ sig_752) ^ sig_753) ^ sig_754) ^ sig_755) ^ sig_756) ^ sig_757) ^ sig_758);
  assign sig_748 = sig_145;
  assign sig_749 = sig_748[1];
  assign sig_750 = sig_748[2];
  assign sig_751 = sig_748[3];
  assign sig_752 = sig_748[4];
  assign sig_753 = sig_748[5];
  assign sig_754 = sig_748[6];
  assign sig_755 = sig_748[7];
  assign sig_756 = sig_748[8];
  assign sig_757 = sig_748[9];
  assign sig_758 = sig_748[10];
  assign sig_759 = ((((((((((sig_760[0] ^ sig_761) ^ sig_762) ^ sig_763) ^ sig_764) ^ sig_765) ^ sig_766) ^ sig_767) ^ sig_768) ^ sig_769) ^ sig_770);
  assign sig_760 = sig_153;
  assign sig_761 = sig_760[1];
  assign sig_762 = sig_760[2];
  assign sig_763 = sig_760[3];
  assign sig_764 = sig_760[4];
  assign sig_765 = sig_760[5];
  assign sig_766 = sig_760[6];
  assign sig_767 = sig_760[7];
  assign sig_768 = sig_760[8];
  assign sig_769 = sig_760[9];
  assign sig_770 = sig_760[10];
  assign sig_771 = ((((((((((sig_772[0] ^ sig_773) ^ sig_774) ^ sig_775) ^ sig_776) ^ sig_777) ^ sig_778) ^ sig_779) ^ sig_780) ^ sig_781) ^ sig_782);
  assign sig_772 = sig_161;
  assign sig_773 = sig_772[1];
  assign sig_774 = sig_772[2];
  assign sig_775 = sig_772[3];
  assign sig_776 = sig_772[4];
  assign sig_777 = sig_772[5];
  assign sig_778 = sig_772[6];
  assign sig_779 = sig_772[7];
  assign sig_780 = sig_772[8];
  assign sig_781 = sig_772[9];
  assign sig_782 = sig_772[10];
  assign base_p_n = sig_783;
  assign sig_783 = (cmp_2 ? sig_784 : sig_792);
  assign sig_784 = sig_785;
  assign sig_785 = (keep_sum ? sig_677 : sig_786);
  assign sig_786 = (nxt_par ? 4'd0 : sig_787);
  assign nxt_par = base_mac_1;
  assign sig_787 = (sig_788 ? sig_789 : sig_791);
  assign sig_788 = sig_46;
  assign sig_789 = (sig_790 ? sig_732 : sig_730);
  assign sig_790 = sig_53;
  assign sig_791 = (sig_790 ? sig_728 : sig_726);
  assign sig_792 = sig_785;
  assign rda_req = sig_0;
  assign rda_addr = sig_38;
  assign rdw_req = sig_41;
  assign rdw_addr = sig_42;
  assign wr_valid = in_write;
  assign wr_addr = sig_43;
  assign wr_data = sig_44;
  assign done = sig_171;
  assign err = sig_172;
// Sequential logic
  always @(posedge clk or posedge rst) begin
    if (rst) begin
      state <= 3'd0;
      row <= 2'd0;
      col <= 2'd0;
      got_a <= 1'b0;
      got_w <= 1'b0;
      tj <= 1'd0;
      ti <= 1'd0;
      tl <= 1'd0;
      acc <= 176'd0;
      base <= 44'd0;
      prod <= 32'd0;
      opa <= 4'd0;
      a_buf3 <= 16'd0;
      a_buf2 <= 16'd0;
      a_buf1 <= 16'd0;
      a_buf0 <= 16'd0;
      opb <= 16'd0;
      b_buf3 <= 16'd0;
      b_buf2 <= 16'd0;
      b_buf1 <= 16'd0;
      b_buf0 <= 16'd0;
      state_c <= 3'd0;
      ti_c <= 1'd0;
      tj_c <= 1'd0;
      tl_c <= 1'd0;
      row_c <= 2'd0;
      col_c <= 2'd0;
      got_a_c <= 1'b0;
      got_w_c <= 1'b0;
      opa_c <= 4'd0;
      opb_c <= 16'd0;
      prod_c <= 32'd0;
      a_buf0_p <= 1'd0;
      a_buf1_p <= 1'd0;
      a_buf2_p <= 1'd0;
      a_buf3_p <= 1'd0;
      b_buf0_p <= 1'd0;
      b_buf1_p <= 1'd0;
      b_buf2_p <= 1'd0;
      b_buf3_p <= 1'd0;
      acc_p <= 16'd0;
      base_p <= 4'd0;
    end else begin
      state <= (state_n) ^ flip_mask[2:0];
      row <= (row_n) ^ flip_mask[4:3];
      col <= (col_n) ^ flip_mask[6:5];
      got_a <= (got_a_n) ^ flip_mask[7:7];
      got_w <= (got_w_n) ^ flip_mask[8:8];
      tj <= (tj_n) ^ flip_mask[9:9];
      ti <= (ti_n) ^ flip_mask[10:10];
      tl <= (tl_n) ^ flip_mask[11:11];
      acc <= (acc_n) ^ flip_mask[187:12];
      base <= (base_n) ^ flip_mask[231:188];
      prod <= (prod_n) ^ flip_mask[263:232];
      opa <= (opa_n) ^ flip_mask[267:264];
      a_buf3 <= (a_buf3_n) ^ flip_mask[283:268];
      a_buf2 <= (a_buf2_n) ^ flip_mask[299:284];
      a_buf1 <= (a_buf1_n) ^ flip_mask[315:300];
      a_buf0 <= (a_buf0_n) ^ flip_mask[331:316];
      opb <= (opb_n) ^ flip_mask[347:332];
      b_buf3 <= (b_buf3_n) ^ flip_mask[363:348];
      b_buf2 <= (b_buf2_n) ^ flip_mask[379:364];
      b_buf1 <= (b_buf1_n) ^ flip_mask[395:380];
      b_buf0 <= (b_buf0_n) ^ flip_mask[411:396];
      state_c <= (state_n) ^ flip_mask[414:412];
      ti_c <= (ti_n) ^ flip_mask[415:415];
      tj_c <= (tj_n) ^ flip_mask[416:416];
      tl_c <= (tl_n) ^ flip_mask[417:417];
      row_c <= (row_n) ^ flip_mask[419:418];
      col_c <= (col_n) ^ flip_mask[421:420];
      got_a_c <= (got_a_n) ^ flip_mask[422:422];
      got_w_c <= (got_w_n) ^ flip_mask[423:423];
      opa_c <= (opa_n) ^ flip_mask[427:424];
      opb_c <= (opb_n) ^ flip_mask[443:428];
      prod_c <= (prod_n) ^ flip_mask[475:444];
      a_buf0_p <= (a_buf0_p_n) ^ flip_mask[476:476];
      a_buf1_p <= (a_buf1_p_n) ^ flip_mask[477:477];
      a_buf2_p <= (a_buf2_p_n) ^ flip_mask[478:478];
      a_buf3_p <= (a_buf3_p_n) ^ flip_mask[479:479];
      b_buf0_p <= (b_buf0_p_n) ^ flip_mask[480:480];
      b_buf1_p <= (b_buf1_p_n) ^ flip_mask[481:481];
      b_buf2_p <= (b_buf2_p_n) ^ flip_mask[482:482];
      b_buf3_p <= (b_buf3_p_n) ^ flip_mask[483:483];
      acc_p <= (acc_p_n) ^ flip_mask[499:484];
      base_p <= (base_p_n) ^ flip_mask[503:500];
    end
  end
endmodule
