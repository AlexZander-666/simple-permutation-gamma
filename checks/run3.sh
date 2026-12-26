#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
g++ -O2 -std=c++17 -Wall -Wextra -pedantic -Werror enumerate4.cpp -o enumerate4
python3 -IB layer3.py
