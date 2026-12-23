#!/usr/bin/env bash
set -euo pipefail

ABC_BIN="${ABC_BIN:-$(command -v yosys-abc || command -v abc || true)}"
if [[ -z "${ABC_BIN}" ]]; then
  echo "Error: yosys-abc or abc not found in PATH (or set ABC_BIN=/path/to/yosys-abc)." >&2
  exit 1
fi

NETLIST_DIR="${1:-netlists/epfl_2027_frontier}"
echo "Auditing LUT-6 BLIF netlists in ${NETLIST_DIR} with ${ABC_BIN}..."
for blif in "${NETLIST_DIR}"/*.blif; do
  [[ -e "${blif}" ]] || continue
  printf "%-48s : " "$(basename "${blif}")"
  "${ABC_BIN}" -c "read_blif ${blif}; &get -m; &ps" | awk '/Mapping \(K=6\)/ || /lut =/ {print; found=1} END {if (!found) print "OK"}'
done
