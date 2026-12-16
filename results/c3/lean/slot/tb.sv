// Testbench of the noc_router benchmark (description.md): the router under test in the 4 x 4 grid.
// Four modules: noc_grid (the grid: link registers and memory ports, the model of lean/slot/Spec.lean), c1_traffic
// (a random source that keeps C1, in place of a core), core_stage (the register stage between a core and its router)
// and tb (the checks of the router contract).
//
// CORES = 0 (default): 16 traffic sources at the routers' core-side ports. Every run is NCYC cycles of traffic of one
// kind (0: every tile requests and writes whenever it may; 1: with probability 1/2 per cycle; 2: 1/16; 3: bursts; 4: a
// kind per tile), NSEEDS runs per kind. CORES = 1 (-GCORES=1): the array, 16 cores (module accel_core, the fixed core
// at the end of this file), each behind a core_stage and with its own task from vectors.dat, NRUNS runs; a run ends
// when all 16 cores are done and their writes are stored, and every tile's Y memory must hold X·W.
//
// Checked in every cycle, for every tile (the clauses of RouterGrid.TileOK): a read response answers the oldest
// outstanding request with that tile's memory word; a channel with an outstanding request is never left without a
// response for D_PORT cycles in a row; wr_ready is never low for D_PORT cycles in a row; the Y port stores only
// accepted writes, in order, each within D_PORT cycles; at most 2 requests are outstanding per read channel (C1, the
// rely: an error here is the source's or the core's, or follows from an earlier router error). These checks are at the
// routers' own ports in both kinds of run. A router's window is the one its core sees behind the register stage, at
// most D_BOUND; the stage takes STAGE = 2 cycles of it, so at the routers' ports the limit is D_PORT = D_BOUND - STAGE.
// An array run also checks the cores' own ports: a core waits at most D_BOUND cycles (the window its own bounds are
// proved for) and keeps C1.
// Plusargs override the parameters without a rebuild: +seed= +nseeds= +ncyc= +nruns= +rot=.
// Output: TB_CYCLES total=<the observed window: the one at the routers' ports plus STAGE>, TB_WINDOW (its three parts
// at the routers' ports), TB_ARRAY and TB_ARRAYSTATS (the array's cycles and the window the cores saw), TB_READS,
// TB_WRITES, TB_RUNSTATS, TB_SUMMARY, PASS or FAIL.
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

module tb #(
  parameter int CORES = 0,                           // 0: random traffic that keeps C1; 1: the array of 16 cores
  parameter int D_BOUND = 20,                        // the longest window the contract allows (at a core's ports)
  parameter int NSEEDS = 4, parameter int NCYC = 4000, parameter int unsigned SEED = 1,
  parameter int NRUNS = 4, parameter int NCASES = 64, parameter int ROT = 0, parameter int WATCHDOG = 100000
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
  // the cores' own ports (array runs): what the stages see of the cores
  logic [15:0] k_rda_req, k_rdw_req, k_wr_valid, k_rda_valid, k_rdw_valid, k_wr_ready;
  logic [15:0][3:0] k_rda_addr, k_rdw_addr, k_wr_addr;
  logic [15:0][43:0] k_wr_data;
  logic [15:0][15:0] k_rda_data, k_rdw_data;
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
      accel_core core (.clk(clk), .rst(rst),
        .rda_req(k_rda_req[i]), .rda_addr(k_rda_addr[i]), .rda_valid(k_rda_valid[i]), .rda_data(k_rda_data[i]),
        .rdw_req(k_rdw_req[i]), .rdw_addr(k_rdw_addr[i]), .rdw_valid(k_rdw_valid[i]), .rdw_data(k_rdw_data[i]),
        .wr_valid(k_wr_valid[i]), .wr_addr(k_wr_addr[i]), .wr_data(k_wr_data[i]), .wr_ready(k_wr_ready[i]),
        .done(done[i]));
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

  // one cycle of checks at the cores' own ports (array runs): behind its stage a core is never left without a response
  // or with wr_ready low for D_BOUND cycles in a row, and it keeps C1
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
    end
  endtask

  task automatic start_run();
    for (int i = 0; i < 16; i++) begin
      qa_h[i] = 0; qa_n[i] = 0; qw_h[i] = 0; qw_n[i] = 0; wl_h[i] = 0; wl_n[i] = 0;
      gap_a[i] = 0; gap_w[i] = 0; gap_r[i] = 0; done_t[i] = 0;
      ko_a[i] = 0; ko_w[i] = 0; kgap_a[i] = 0; kgap_w[i] = 0; kgap_r[i] = 0;
      for (int a = 0; a < 16; a++) written[i][a] = 1'b0;
    end
    stop = 1'b0; last_store = 0;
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
  task automatic run_array(input int k, input int rot);
    int t, all_done, c, lo, hi;
    for (int i = 0; i < 16; i++) begin
      cs[i] = (16 * k + i + rot) % NCASES;
      for (int a = 0; a < 16; a++) begin
        grid.xmem[i][a] = x_word(cs[i], a); grid.wmem[i][a] = w_word(cs[i], a);
      end
    end
    start_run();
    t = 1; all_done = 0;
    forever begin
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
    lo = 0; hi = 0;
    for (int i = 0; i < 16; i++) begin               // a core's cycles as its own testbench counts them
      c = done_t[i] - 1;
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
    int nseeds, ncyc, nruns, rot, window, kwin;
    int unsigned seed;
    nseeds = NSEEDS; ncyc = NCYC; nruns = NRUNS; rot = ROT; seed = SEED;
    void'($value$plusargs("nseeds=%d", nseeds)); void'($value$plusargs("ncyc=%d", ncyc));
    void'($value$plusargs("nruns=%d", nruns)); void'($value$plusargs("rot=%d", rot));
    void'($value$plusargs("seed=%d", seed));
    if (CORES != 0) begin
      $readmemh("vectors.dat", data_all);
      for (int k = 0; k < nruns; k++) run_array(k, rot);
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
      $write("TB_ARRAYSTATS runs=%0d tiles=%0d core_mean=%0.2f core_min=%0d core_max=%0d array_max=%0d", runs, cyc_n,
             real'(cyc_sum) / cyc_n, cyc_min, cyc_max, array_max);
      $display(" core_window=%0d core_allowed=%0d core_out_max=%0d", kwin, D_BOUND, k_out_max);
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

// ---- the fixed core of the array runs: accel_core, design 63b6b55d79 (src/router/core_c2c/) ----
// Generated by Spire HDL — https://github.com/huawei-csl/spire-hdl

module accel_core (clk, rst, rda_req, rda_addr, rda_valid, rda_data, rdw_req, rdw_addr, rdw_valid, rdw_data, wr_valid, wr_addr, wr_data, wr_ready, done);
// Ports
  input  clk;
  input  rst;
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
// Wires
  wire  in_issue;
  wire  in_issue_1;
  wire [2:0] sig_0;
  wire  cond;
  wire  cmp;
  wire  cmp_1;
  wire  cmp_2;
  wire  cmp_2_1;
  wire  cmp_3;
  wire  cmp_3_1;
  wire  cmp_4;
  wire [2:0] sig_1;
  wire  cond_1;
  wire  cond_2;
  wire  cond_3;
  wire  cond_4;
  wire  wr_done;
  wire  r_last;
  wire  r_last_1;
  wire [2:0] sig_2;
  wire  cond_2_1;
  wire  cond_expr;
  wire  cond_expr_1;
  wire [2:0] sig_3;
  wire [2:0] sig_4;
  wire [1:0] sig_5;
  wire  cond_3_1;
  wire [1:0] sig_6;
  wire [2:0] sig_7;
  wire  cond_4_1;
  wire  cond_5;
  wire  cond_6;
  wire  sig_8;
  wire  sig_9;
  wire  cond_5_1;
  wire  sig_10;
  wire  cond_6_1;
  wire  cond_7;
  wire  rda_valid_1;
  wire  w_now;
  wire  sig_11;
  wire  cond_7_1;
  wire  sig_12;
  wire  cond_8;
  wire  cond_9;
  wire  rdw_valid_1;
  wire  wr_now;
  wire  sig_13;
  wire  cond_9_1;
  wire  sig_14;
  wire  sig_15;
  wire  sig_16;
  wire [1:0] sig_17;
  wire  cond_10;
  wire  cond_11;
  wire  cond_12;
  wire  sig_18;
  wire [5:0] sig_19;
  wire [5:0] sig_20;
  wire [4:0] sig_21;
  wire  cond_expr_1_1;
  wire  l_last;
  wire [1:0] sig_22;
  wire  sig_23;
  wire  cond_11_1;
  wire  cond_13;
  wire  sig_24;
  wire [1:0] sig_25;
  wire  cond_12_1;
  wire  cond_14;
  wire  cond_15;
  wire  j_last;
  wire [1:0] sig_26;
  wire  cond_13_1;
  wire [1:0] sig_27;
  wire [1:0] sig_28;
  wire  sig_29;
  wire  cond_14_1;
  wire  sig_30;
  wire [1:0] sig_31;
  wire  cond_15_1;
  wire  cond_16;
  wire  cond_expr_3;
  wire  sig_32;
  wire  i_last;
  wire [1:0] sig_33;
  wire  cond_expr_4;
  wire  i_last_1;
  wire [1:0] sig_34;
  wire [1:0] sig_35;
  wire  sig_36;
  wire [1:0] sig_37;
  wire  cond_16_1;
  wire [1:0] sig_38;
  wire  sig_39;
  wire  cond_expr_5;
  wire [2:0] sig_40;
  wire [1:0] sig_41;
  wire  cond_17;
  wire  cond_18;
  wire  cond_expr_2;
  wire [2:0] sig_42;
  wire  cond_18_1;
  wire [2:0] sig_43;
  wire  cond_19;
  wire [2:0] sig_44;
  wire  cond_20;
  wire [2:0] sig_45;
  wire  cond_21;
  wire [2:0] sig_46;
  wire  cond_22;
  wire [2:0] sig_47;
  wire  cond_23;
  wire [2:0] sig_48;
  wire  cond_24;
  wire [2:0] sig_49;
  wire [3:0] sig_50;
  wire [3:0] sig_51;
  wire  sig_52;
  wire  sig_53;
  wire  sig_54;
  wire [3:0] sig_55;
  wire  in_write;
  wire [3:0] sig_56;
  wire [3:0] sig_57;
  wire  sig_58;
  wire  sig_59;
  wire [43:0] out;
  wire [43:0] out_1;
  wire [43:0] out_2;
  wire [43:0] sig_60;
  wire  t;
  wire [1:0] sig_61;
  wire  row_sel;
  wire [1:0] sig_62;
  wire [1:0] sig_63;
  wire [3:0] sig_64;
  wire [3:0] sig_65;
  wire [43:0] sig_66;
  wire [175:0] sig_67;
  wire  cond_25;
  wire  sig_68;
  wire  sig_69;
  wire  sig_70;
  wire  sig_71;
  wire  sig_72;
  wire [175:0] sig_73;
  wire [43:0] sig_74;
  wire  acc_next;
  wire [43:0] sig_75;
  wire [10:0] sig_76;
  wire signed [10:0] sig_77;
  wire signed [11:0] sig_78;
  wire signed [10:0] sig_79;
  wire [10:0] sig_80;
  wire  first;
  wire  first_1;
  wire [1:0] sig_81;
  wire [10:0] sig_82;
  wire signed [7:0] sig_83;
  wire [7:0] sig_84;
  wire [31:0] sig_85;
  wire [7:0] sig_86;
  wire signed [7:0] pr_next;
  wire signed [3:0] sig_87;
  wire [3:0] sig_88;
  wire  out_1_1;
  wire  out_2_1;
  wire [1:0] sig_89;
  wire [3:0] sig_90;
  wire [15:0] out_2_1_1;
  wire [15:0] out_3;
  wire [15:0] out_4;
  wire [15:0] sig_91;
  wire  t_1;
  wire [1:0] sig_92;
  wire [15:0] sig_93;
  wire  cond_26;
  wire  sig_94;
  wire  sig_95;
  wire [15:0] sig_96;
  wire  t_2;
  wire [15:0] sig_97;
  wire  cond_27;
  wire  sig_98;
  wire  sig_99;
  wire [15:0] sig_100;
  wire  t_3;
  wire [15:0] sig_101;
  wire  cond_28;
  wire  sig_102;
  wire  sig_103;
  wire [15:0] sig_104;
  wire  t_4;
  wire [15:0] sig_105;
  wire  cond_29;
  wire  sig_106;
  wire [3:0] sig_107;
  wire  out_3_1;
  wire  out_4_1;
  wire [3:0] sig_108;
  wire [3:0] sig_109;
  wire  out_4_1_1;
  wire  out_5;
  wire [3:0] sig_110;
  wire [3:0] sig_111;
  wire signed [3:0] sig_112;
  wire [3:0] sig_113;
  wire [15:0] sig_114;
  wire  out_5_1;
  wire [15:0] sig_115;
  wire  cond_30;
  wire  sig_116;
  wire [15:0] sig_117;
  wire  out_6;
  wire [15:0] sig_118;
  wire  cond_31;
  wire  sig_119;
  wire [15:0] sig_120;
  wire  out_7;
  wire [15:0] sig_121;
  wire  cond_32;
  wire  sig_122;
  wire [15:0] sig_123;
  wire  cond_33;
  wire  sig_124;
  wire [7:0] sig_125;
  wire signed [7:0] pr_next_1;
  wire signed [3:0] sig_126;
  wire signed [3:0] sig_127;
  wire [3:0] sig_128;
  wire [7:0] sig_129;
  wire signed [7:0] pr_next_2;
  wire signed [3:0] sig_130;
  wire signed [3:0] sig_131;
  wire [3:0] sig_132;
  wire [7:0] sig_133;
  wire signed [7:0] pr_next_3;
  wire signed [3:0] sig_134;
  wire signed [3:0] sig_135;
  wire [3:0] sig_136;
  wire [10:0] sig_137;
  wire signed [10:0] sig_138;
  wire signed [11:0] sig_139;
  wire signed [10:0] sig_140;
  wire [10:0] sig_141;
  wire [10:0] sig_142;
  wire signed [7:0] sig_143;
  wire [7:0] sig_144;
  wire [10:0] sig_145;
  wire signed [10:0] sig_146;
  wire signed [11:0] sig_147;
  wire signed [10:0] sig_148;
  wire [10:0] sig_149;
  wire [10:0] sig_150;
  wire signed [7:0] sig_151;
  wire [7:0] sig_152;
  wire [10:0] sig_153;
  wire signed [10:0] sig_154;
  wire signed [11:0] sig_155;
  wire signed [10:0] sig_156;
  wire [10:0] sig_157;
  wire [10:0] sig_158;
  wire signed [7:0] sig_159;
  wire [7:0] sig_160;
  wire [43:0] sig_161;
  wire  acc_next_1;
  wire [43:0] sig_162;
  wire [43:0] sig_163;
  wire  acc_next_2;
  wire [43:0] sig_164;
  wire [43:0] sig_165;
  wire  acc_next_3;
  wire [43:0] sig_166;
  wire [43:0] sig_167;
  wire  t_5;
  wire [43:0] sig_168;
  wire  t_6;
  wire [43:0] sig_169;
  wire  t_7;
  wire  sig_170;
// Registers
  reg [2:0] state;
  reg [1:0] row;
  reg  got_a;
  reg  got_w;
  reg  wrote;
  reg  tl;
  reg [4:0] mc;
  reg  ti;
  reg  tj;
  reg [3:0] pi;
  reg [175:0] acc;
  reg [31:0] pr;
  reg [15:0] a_buf0;
  reg [15:0] a_buf1;
  reg [15:0] a_buf2;
  reg [15:0] a_buf3;
  reg [15:0] b_buf0;
  reg [15:0] b_buf1;
  reg [15:0] b_buf2;
  reg [15:0] b_buf3;
// Combinational assignments
  assign in_issue = in_issue_1;
  assign in_issue_1 = (state == 3'd0);
  assign sig_0 = (cond ? 3'd4 : sig_1);
  assign cond = (~((((1'b0 | cmp) | cmp_1) | cmp_2_1) | cmp_3_1));
  assign cmp = in_issue_1;
  assign cmp_1 = cmp_2;
  assign cmp_2 = (state == 3'd1);
  assign cmp_2_1 = cmp_3;
  assign cmp_3 = (state == 3'd2);
  assign cmp_3_1 = cmp_4;
  assign cmp_4 = (state == 3'd3);
  assign sig_1 = (cond_1 ? 3'd0 : sig_42);
  assign cond_1 = cond_2;
  assign cond_2 = (cond_3 & cond_expr_2);
  assign cond_3 = (cond_4 & r_last);
  assign cond_4 = (cmp_4 & wr_done);
  assign wr_done = (wr_ready == 1'd1);
  assign r_last = r_last_1;
  assign r_last_1 = (row == 2'd3);
  assign sig_2 = (cond_2_1 ? sig_3 : {{1{1'b0}}, sig_5});
  assign cond_2_1 = (cond_4 & cond_expr);
  assign cond_expr = cond_expr_1;
  assign cond_expr_1 = (~r_last);
  assign sig_3 = sig_4;
  assign sig_4 = (row + 1'd1);
  assign sig_5 = (cond_3_1 ? 2'd0 : sig_6);
  assign cond_3_1 = cond_3;
  assign sig_6 = sig_7[1:0];
  assign sig_7 = (cond_4_1 ? sig_40 : {{1{1'b0}}, sig_41});
  assign cond_4_1 = cond_5;
  assign cond_5 = (cond_6 & cond_expr_5);
  assign cond_6 = (cmp_2 & sig_8);
  assign sig_8 = (((got_a | rda_valid_1) & w_now) & wr_now);
  assign sig_9 = (cond_5_1 ? 1'd0 : sig_10);
  assign cond_5_1 = cond_6;
  assign sig_10 = (cond_6_1 ? 1'd1 : got_a);
  assign cond_6_1 = cond_7;
  assign cond_7 = (cmp_2 & rda_valid_1);
  assign rda_valid_1 = (rda_valid == 1'd1);
  assign w_now = (got_w | rdw_valid_1);
  assign sig_11 = (cond_7_1 ? 1'd0 : sig_12);
  assign cond_7_1 = cond_6;
  assign sig_12 = (cond_8 ? 1'd1 : got_w);
  assign cond_8 = cond_9;
  assign cond_9 = (cmp_2 & rdw_valid_1);
  assign rdw_valid_1 = (rdw_valid == 1'd1);
  assign wr_now = (wrote | wr_done);
  assign sig_13 = (cond_9_1 ? 1'd1 : sig_14);
  assign cond_9_1 = (cmp_2 & wr_done);
  assign sig_14 = (cmp ? sig_15 : wrote);
  assign sig_15 = (sig_16 | sig_24);
  assign sig_16 = (tl == 1'd1);
  assign sig_17 = (cond_10 ? sig_22 : {{1{1'b0}}, sig_23});
  assign cond_10 = cond_11;
  assign cond_11 = (cond_12 & cond_expr_1_1);
  assign cond_12 = (cmp_3 & sig_18);
  assign sig_18 = (mc == 5'd16);
  assign sig_19 = (cmp_2_1 ? sig_20 : {{1{1'b0}}, sig_21});
  assign sig_20 = (mc + 1'd1);
  assign sig_21 = (cmp_1 ? 5'd0 : mc);
  assign cond_expr_1_1 = (~l_last);
  assign l_last = sig_16;
  assign sig_22 = (tl + 1'd1);
  assign sig_23 = (cond_11_1 ? 1'd0 : tl);
  assign cond_11_1 = cond_13;
  assign cond_13 = (cond_12 & l_last);
  assign sig_24 = ((ti == 1'd0) & sig_39);
  assign sig_25 = (cond_12_1 ? sig_34 : {{1{1'b0}}, sig_36});
  assign cond_12_1 = cond_14;
  assign cond_14 = (cond_15 & cond_expr_4);
  assign cond_15 = (cond_3 & j_last);
  assign j_last = (tj == 1'd1);
  assign sig_26 = (cond_13_1 ? sig_27 : {{1{1'b0}}, sig_29});
  assign cond_13_1 = cond_2;
  assign sig_27 = sig_28;
  assign sig_28 = (tj + 1'd1);
  assign sig_29 = (cond_14_1 ? 1'd0 : sig_30);
  assign cond_14_1 = cond_15;
  assign sig_30 = sig_31[0:0];
  assign sig_31 = (cond_15_1 ? sig_33 : {{1{1'b0}}, tj});
  assign cond_15_1 = cond_16;
  assign cond_16 = (cond_13 & cond_expr_3);
  assign cond_expr_3 = (~sig_32);
  assign sig_32 = (i_last & j_last);
  assign i_last = (ti == 1'd1);
  assign sig_33 = sig_28;
  assign cond_expr_4 = (~i_last_1);
  assign i_last_1 = i_last;
  assign sig_34 = sig_35;
  assign sig_35 = (ti + 1'd1);
  assign sig_36 = sig_37[0:0];
  assign sig_37 = (cond_16_1 ? sig_38 : {{1{1'b0}}, ti});
  assign cond_16_1 = (cond_16 & j_last);
  assign sig_38 = sig_35;
  assign sig_39 = (tj == 1'd0);
  assign cond_expr_5 = cond_expr_1;
  assign sig_40 = sig_4;
  assign sig_41 = (cond_17 ? 2'd0 : row);
  assign cond_17 = cond_18;
  assign cond_18 = (cond_6 & r_last);
  assign cond_expr_2 = (~j_last);
  assign sig_42 = (cond_18_1 ? 3'd0 : sig_43);
  assign cond_18_1 = cond_14;
  assign sig_43 = (cond_19 ? 3'd4 : sig_44);
  assign cond_19 = (cond_15 & i_last_1);
  assign sig_44 = (cond_20 ? 3'd0 : sig_45);
  assign cond_20 = cond_11;
  assign sig_45 = (cond_21 ? 3'd0 : sig_46);
  assign cond_21 = cond_16;
  assign sig_46 = (cond_22 ? 3'd3 : sig_47);
  assign cond_22 = (cond_13 & sig_32);
  assign sig_47 = (cond_23 ? 3'd0 : sig_48);
  assign cond_23 = cond_5;
  assign sig_48 = (cond_24 ? 3'd2 : sig_49);
  assign cond_24 = cond_18;
  assign sig_49 = (cmp ? 3'd1 : state);
  assign sig_50 = {ti, row, tl};
  assign sig_51 = {tl, row, tj};
  assign sig_52 = (cmp_4 | sig_53);
  assign sig_53 = (cmp_2 & sig_54);
  assign sig_54 = (wrote == 1'd0);
  assign sig_55 = (in_write ? sig_56 : sig_57);
  assign in_write = cmp_4;
  assign sig_56 = {ti, row, tj};
  assign sig_57 = {sig_59, row, sig_58};
  assign sig_58 = (~tj);
  assign sig_59 = (ti & tj);
  assign out = (out_1 | sig_169);
  assign out_1 = (out_2 | sig_168);
  assign out_2 = (sig_60 | sig_167);
  assign sig_60 = (t ? sig_66 : 44'd0);
  assign t = (sig_61 == 1'd0);
  assign sig_61 = (row_sel ? sig_62 : row);
  assign row_sel = cmp_3;
  assign sig_62 = sig_63;
  assign sig_63 = pi[3:2];
  assign sig_64 = (cmp_2_1 ? sig_65 : pi);
  assign sig_65 = mc[3:0];
  assign sig_66 = acc[43:0];
  assign sig_67 = (cond_25 ? sig_73 : acc);
  assign cond_25 = (cmp_3 & sig_68);
  assign sig_68 = (((((mc[0] | sig_69) | sig_70) | sig_71) | sig_72) == 1'd1);
  assign sig_69 = mc[1];
  assign sig_70 = mc[2];
  assign sig_71 = mc[3];
  assign sig_72 = mc[4];
  assign sig_73 = {sig_165, sig_163, sig_161, sig_74};
  assign sig_74 = (acc_next ? sig_75 : sig_66);
  assign acc_next = (sig_63 == 1'd0);
  assign sig_75 = {sig_153, sig_145, sig_137, sig_76};
  assign sig_76 = sig_77;
  assign sig_77 = sig_78[10:0];
  assign sig_78 = (sig_79 + sig_83);
  assign sig_79 = sig_80;
  assign sig_80 = (first ? 11'd0 : sig_82);
  assign first = ((tl == 1'd0) & first_1);
  assign first_1 = (sig_81 == 1'd0);
  assign sig_81 = pi[1:0];
  assign sig_82 = out[10:0];
  assign sig_83 = sig_84;
  assign sig_84 = pr[7:0];
  assign sig_85 = {sig_133, sig_129, sig_125, sig_86};
  assign sig_86 = pr_next;
  assign pr_next = (sig_87 * sig_112);
  assign sig_87 = sig_88;
  assign sig_88 = (out_1_1 ? sig_90 : sig_107);
  assign out_1_1 = out_2_1;
  assign out_2_1 = (sig_89 == 1'd0);
  assign sig_89 = mc[1:0];
  assign sig_90 = out_2_1_1[3:0];
  assign out_2_1_1 = (out_3 | sig_104);
  assign out_3 = (out_4 | sig_100);
  assign out_4 = (sig_91 | sig_96);
  assign sig_91 = (t_1 ? a_buf0 : 16'd0);
  assign t_1 = (sig_92 == 1'd0);
  assign sig_92 = mc[3:2];
  assign sig_93 = (cond_26 ? rda_data : a_buf0);
  assign cond_26 = (cond_7 & sig_94);
  assign sig_94 = sig_95;
  assign sig_95 = (row == 1'd0);
  assign sig_96 = (t_2 ? a_buf1 : 16'd0);
  assign t_2 = (sig_92 == 1'd1);
  assign sig_97 = (cond_27 ? rda_data : a_buf1);
  assign cond_27 = (cond_7 & sig_98);
  assign sig_98 = sig_99;
  assign sig_99 = (row == 1'd1);
  assign sig_100 = (t_3 ? a_buf2 : 16'd0);
  assign t_3 = (sig_92 == 2'd2);
  assign sig_101 = (cond_28 ? rda_data : a_buf2);
  assign cond_28 = (cond_7 & sig_102);
  assign sig_102 = sig_103;
  assign sig_103 = (row == 2'd2);
  assign sig_104 = (t_4 ? a_buf3 : 16'd0);
  assign t_4 = (sig_92 == 2'd3);
  assign sig_105 = (cond_29 ? rda_data : a_buf3);
  assign cond_29 = (cond_7 & sig_106);
  assign sig_106 = r_last_1;
  assign sig_107 = (out_3_1 ? sig_108 : sig_109);
  assign out_3_1 = out_4_1;
  assign out_4_1 = (sig_89 == 1'd1);
  assign sig_108 = out_2_1_1[7:4];
  assign sig_109 = (out_4_1_1 ? sig_110 : sig_111);
  assign out_4_1_1 = out_5;
  assign out_5 = (sig_89 == 2'd2);
  assign sig_110 = out_2_1_1[11:8];
  assign sig_111 = out_2_1_1[15:12];
  assign sig_112 = sig_113;
  assign sig_113 = sig_114[3:0];
  assign sig_114 = (out_5_1 ? b_buf0 : sig_117);
  assign out_5_1 = out_2_1;
  assign sig_115 = (cond_30 ? rdw_data : b_buf0);
  assign cond_30 = (cond_9 & sig_116);
  assign sig_116 = sig_95;
  assign sig_117 = (out_6 ? b_buf1 : sig_120);
  assign out_6 = out_4_1;
  assign sig_118 = (cond_31 ? rdw_data : b_buf1);
  assign cond_31 = (cond_9 & sig_119);
  assign sig_119 = sig_99;
  assign sig_120 = (out_7 ? b_buf2 : b_buf3);
  assign out_7 = out_5;
  assign sig_121 = (cond_32 ? rdw_data : b_buf2);
  assign cond_32 = (cond_9 & sig_122);
  assign sig_122 = sig_103;
  assign sig_123 = (cond_33 ? rdw_data : b_buf3);
  assign cond_33 = (cond_9 & sig_124);
  assign sig_124 = r_last_1;
  assign sig_125 = pr_next_1;
  assign pr_next_1 = (sig_126 * sig_127);
  assign sig_126 = sig_88;
  assign sig_127 = sig_128;
  assign sig_128 = sig_114[7:4];
  assign sig_129 = pr_next_2;
  assign pr_next_2 = (sig_130 * sig_131);
  assign sig_130 = sig_88;
  assign sig_131 = sig_132;
  assign sig_132 = sig_114[11:8];
  assign sig_133 = pr_next_3;
  assign pr_next_3 = (sig_134 * sig_135);
  assign sig_134 = sig_88;
  assign sig_135 = sig_136;
  assign sig_136 = sig_114[15:12];
  assign sig_137 = sig_138;
  assign sig_138 = sig_139[10:0];
  assign sig_139 = (sig_140 + sig_143);
  assign sig_140 = sig_141;
  assign sig_141 = (first ? 11'd0 : sig_142);
  assign sig_142 = out[21:11];
  assign sig_143 = sig_144;
  assign sig_144 = pr[15:8];
  assign sig_145 = sig_146;
  assign sig_146 = sig_147[10:0];
  assign sig_147 = (sig_148 + sig_151);
  assign sig_148 = sig_149;
  assign sig_149 = (first ? 11'd0 : sig_150);
  assign sig_150 = out[32:22];
  assign sig_151 = sig_152;
  assign sig_152 = pr[23:16];
  assign sig_153 = sig_154;
  assign sig_154 = sig_155[10:0];
  assign sig_155 = (sig_156 + sig_159);
  assign sig_156 = sig_157;
  assign sig_157 = (first ? 11'd0 : sig_158);
  assign sig_158 = out[43:33];
  assign sig_159 = sig_160;
  assign sig_160 = pr[31:24];
  assign sig_161 = (acc_next_1 ? sig_75 : sig_162);
  assign acc_next_1 = (sig_63 == 1'd1);
  assign sig_162 = acc[87:44];
  assign sig_163 = (acc_next_2 ? sig_75 : sig_164);
  assign acc_next_2 = (sig_63 == 2'd2);
  assign sig_164 = acc[131:88];
  assign sig_165 = (acc_next_3 ? sig_75 : sig_166);
  assign acc_next_3 = (sig_63 == 2'd3);
  assign sig_166 = acc[175:132];
  assign sig_167 = (t_5 ? sig_162 : 44'd0);
  assign t_5 = (sig_61 == 1'd1);
  assign sig_168 = (t_6 ? sig_164 : 44'd0);
  assign t_6 = (sig_61 == 2'd2);
  assign sig_169 = (t_7 ? sig_166 : 44'd0);
  assign t_7 = (sig_61 == 2'd3);
  assign sig_170 = (state == 3'd4);
  assign rda_req = in_issue;
  assign rda_addr = sig_50;
  assign rdw_req = in_issue;
  assign rdw_addr = sig_51;
  assign wr_valid = sig_52;
  assign wr_addr = sig_55;
  assign wr_data = out;
  assign done = sig_170;
// Sequential logic
  always @(posedge clk or posedge rst) begin
    if (rst) begin
      state <= 3'd0;
      row <= 2'd0;
      got_a <= 1'b0;
      got_w <= 1'b0;
      wrote <= 1'b0;
      tl <= 1'd0;
      mc <= 5'd0;
      ti <= 1'd0;
      tj <= 1'd0;
      pi <= 4'd0;
      acc <= 176'd0;
      pr <= 32'd0;
      a_buf0 <= 16'd0;
      a_buf1 <= 16'd0;
      a_buf2 <= 16'd0;
      a_buf3 <= 16'd0;
      b_buf0 <= 16'd0;
      b_buf1 <= 16'd0;
      b_buf2 <= 16'd0;
      b_buf3 <= 16'd0;
    end else begin
      state <= sig_0;
      row <= sig_2[1:0];
      got_a <= sig_9;
      got_w <= sig_11;
      wrote <= sig_13;
      tl <= sig_17[0:0];
      mc <= sig_19[4:0];
      ti <= sig_25[0:0];
      tj <= sig_26[0:0];
      pi <= sig_64;
      acc <= sig_67;
      pr <= sig_85;
      a_buf0 <= sig_93;
      a_buf1 <= sig_97;
      a_buf2 <= sig_101;
      a_buf3 <= sig_105;
      b_buf0 <= sig_115;
      b_buf1 <= sig_118;
      b_buf2 <= sig_121;
      b_buf3 <= sig_123;
    end
  end
endmodule
