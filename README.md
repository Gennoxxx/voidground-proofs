# Voidground Proofs

Formal proof artifacts for **(∅) = 1: The Voidground Manifold — One Geometry, Many Sciences: Bounded Emptiness, the Quantum Vacuum, Energy, Consciousness and Platonic Form** (version 4.30, 30 December 2026).

- Paper (canonical, English): https://doi.org/10.5281/zenodo.25807271
- Russian translation: https://doi.org/10.5281/zenodo.25807844
- Chinese translation: https://doi.org/10.5281/zenodo.25807985
- Persian translation: https://doi.org/10.5281/zenodo.25808109

This repository holds the machine-checked formal layer and integrity hashes that accompany the paper. It does not replace the paper.

## Contents

- `VacuumManifold.lean` — Lean 4 formalization (504 lines, 36 theorems, no Mathlib, no `sorry`, no author-added axioms). Its SHA-256 is printed in the paper and listed in `SHA256SUMS.txt`; the file is unchanged by metadata refreshes.
- `AXIOMS.txt` — `#print axioms` output for all 36 theorems: 29 depend on no axioms; 7 depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` — reproducible build configuration (Lean 4.37.1).
- `verify.sh` — verification helper: checksums for files present in this repository, then Lean kernel check.
- `SHA256SUMS.txt` — integrity hash for `VacuumManifold.lean` (the only hashed artifact present in this repository; paper files live in the Zenodo record).
- `CITATION.cff` — citation metadata.
- `LICENSE.md` — copyright and licence terms.

## Honest scope

The Lean 4 artifact (504 lines, 36 theorems, no Mathlib) formalises only the definitional core: boundary formation Γ_B, sector identity as an equivalence relation, content emptiness, and finite analogues of quotient descent and entropy monotonicity. Most theorems hold by definition or by direct logical consequence of stated hypotheses; none proves a physical hypothesis, the cogito axiom, or any statement about manifolds. No axioms beyond Lean's standard ones are used (`#print axioms` output in `AXIOMS.txt`).

It does not prove the Poincaré conjecture, geometrisation, Ricci-flow surgery, κ-noncollapsing, the cogito axiom, the physical hypotheses, or the biological claims; those are stated in the paper with their own evidence labels and falsification ledger.

## Verify

```sh
./verify.sh
# or
lake build
```

## Author

**Marcos Genaro Mendoza Morales**, Research Director, Wayne Kapital — Independent Researcher, Puebla, Mexico.
ORCID: https://orcid.org/0009-0009-1664-3864 · GitHub: [@Gennoxxx](https://github.com/Gennoxxx) 😉

Researchers: Gemini (Google) and Zov, AI researchers under the Research Director's direction. They are not human authors or copyright holders.

## Copyright

© 2026 Marcos Genaro Mendoza Morales. Code licensed under **PolyForm Noncommercial 1.0.0**; paper text **CC BY-NC-SA 4.0**, for education, academia, research, and other noncommercial use with attribution, indication of changes, and share-alike. Commercial or business use is reserved and requires prior written permission. No patent, trademark, trade-secret, software, device, method, future-application, or other intellectual-property rights are granted expressly or implicitly. See `LICENSE.md`.
