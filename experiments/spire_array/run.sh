#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export PYTHONDONTWRITEBYTECODE=1
if [[ -n "${ELAN_HOME:-}" ]]; then export PATH="$ELAN_HOME/bin:$PATH"; fi

python -m experiments.spire_array.array
python -m experiments.spire_array.layout
python -m experiments.spire_array.check
python -u -m experiments.spire_array.simulate "$@"
python -m experiments.spire_array.negative
