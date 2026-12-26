#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [[ -n "${ELAN_HOME:-}" ]]; then export PATH="$ELAN_HOME/bin:$PATH"; fi

python mesh.py
python layout.py
python check.py
python -u simulate.py "$@"
