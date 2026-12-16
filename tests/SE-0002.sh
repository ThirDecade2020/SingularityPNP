#!/bin/sh
set -e

for trial in $(seq 1 10); do
  for mode in cached uncached; do
    python3 - "$mode" <<'PY'
import sys, runpy, resource, time
from pathlib import Path
from importlib import import_module

module = "dag" if Path("experiments/dag.py").exists() else "SA-0005"
dag = import_module("experiments." + module)

if sys.argv[1] == "uncached":
    dag.gate = dag.memoized_gate

start = time.perf_counter()
runpy.run_path("tests/SE-0001.py", run_name="__main__")

print(sys.argv[1],
      round(time.perf_counter()-start, 6),
      resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
PY
  done
done
