#!/usr/bin/env bash
# Usage: fuzz/run.sh <first seed> <last seed> [arguments of fuzz.py]
set -euo pipefail
cd "$(dirname "$0")"
seq "$1" "$2" | xargs -P"$(nproc)" -I{} timeout -k5 300 ./fuzz.py {} "${@:3}"
