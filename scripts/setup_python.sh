#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Check the pins even when the project already has a virtual environment.
set -eu
cd "$(dirname "$0")/.."
[ -x .venv/bin/python ] || python3 -m venv .venv
.venv/bin/python -m pip install --disable-pip-version-check -q --only-binary=:all: \
  --require-hashes -r scripts/requirements.txt "$@"
