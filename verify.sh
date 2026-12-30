#!/bin/sh
set -e
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS.txt
lake env lean VacuumManifold.lean
echo "OK: checksums verified, Lean kernel accepts all proofs"
