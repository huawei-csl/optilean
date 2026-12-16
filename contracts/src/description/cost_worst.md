The testbench runs @@NCASES@@ test cases, each under @@NSEEDS@@ environment seeds (@@NRUNS@@ runs), and prints:

- `TB_CYCLES total=<C>`: the **largest** number of cycles from reset release to the first `done` cycle over all runs
  (the worst case the testbench observed, not a sum);
- `TB_READS`, `TB_WRITES`: requests on both read channels and committed writes, summed;
- `TB_RUNSTATS`: mean and maximum cycles per run;
- `TB_SUMMARY`, then `PASS` or `FAIL`.

The cost is stated with the task, not here; the cycles it counts are those of `TB_CYCLES`.
