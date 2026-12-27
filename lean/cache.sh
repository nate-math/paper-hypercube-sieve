#!/usr/bin/env bash
# Fetch just the pinned Mathlib modules imported by this project.
set -euo pipefail
cd "$(dirname "$0")"
mapfile -t modules < <(awk '/^(public )?import Mathlib\./ {print $NF}' Paper.lean Paper/*.lean | sort -u)
lake exe cache get "${modules[@]}"
