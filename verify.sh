#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B audit.py
python3 -B -m unittest test_verify test_response test_dense test_wide
(cd series && python3 -B -m unittest test_series)
(cd upper && python3 -B -m unittest test_upper test_moments)
