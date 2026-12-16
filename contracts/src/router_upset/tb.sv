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
  parameter int CORE_BOUND = @@CORE_BOUND@@,              // the fixed core's bound (C3)
  parameter int CORE_BITS = @@CORE_BITS@@                // its register bits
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
