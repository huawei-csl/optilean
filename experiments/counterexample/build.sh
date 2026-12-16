#!/bin/bash
# Build the flip testbench of one exported design folder with Verilator (the gate's testbench flags, plus -O3).
#   build.sh <folder with design.v, tb_flip.sv, vectors.dat> [verilator args, e.g. -GNCASES=24]
set -eu
cd "$1"; shift
verilator --binary --top-module tb -o simv --sv -Wall -Wno-DECLFILENAME -Wno-WIDTHEXPAND -Wno-UNUSEDSIGNAL \
  --Wno-EOFNEWLINE -Wno-BLKSEQ -Wno-fatal --timescale 1ns/10ps -O3 -CFLAGS -O2 --build-jobs 8 "$@" \
  design.v tb_flip.sv > build.log 2>&1 || { tail -30 build.log; exit 2; }
