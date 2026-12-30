# Voidground Proofs

Formal proof artifacts for **(∅) = 1: The Voidground Manifold — One Geometry, Many Sciences: Bounded Emptiness, the Quantum Vacuum, Energy, Consciousness and Platonic Form** (version 4.30, 30 December 2026).

- Paper (canonical, English): https://doi.org/10.5281/zenodo.25807271
- Russian translation: https://doi.org/10.5281/zenodo.25807844
- Chinese translation: https://doi.org/10.5281/zenodo.25807985
- Persian translation: https://doi.org/10.5281/zenodo.25808109

This repository holds the machine-checked formal layer and integrity hashes that accompany the paper. It does not replace the paper.

## Contents

- `VacuumManifold.lean` — **printed artifact** accompanying paper v4.30 (504 lines, 36 theorems, no Mathlib, no `sorry`, no author-added axioms). SHA-256 `8cdf27b2bc3ea00a3d410d0429c8c37d5283b3673162419ae89d0fe7845c4ab6`, as printed in the paper. **This file is unchanged.**
- `VacuumManifoldCore.lean` — **core v2, new artifact version** (528 lines, 46 theorems, Lean 4.37.1, no Mathlib, no `sorry`/`admit`/author axioms). SHA-256 `cff86d6f44acb930710cfa864bd0704b531854a04b13dda3340d162946817e0b`.
- `AXIOMS.txt` — `#print axioms` for the printed artifact's 36 theorems.
- `AXIOMS-CORE-V2.txt` — `#print axioms` for core v2's central theorems; none beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` — reproducible build (Lean 4.37.1); `lake build` compiles both modules.
- `verify.sh` — checksums, then Lean kernel check of both modules.
- `SHA256SUMS.txt` — integrity hashes for both Lean artifacts.
- `CITATION.cff`, `LICENSE.md` — citation and licence terms.

## Correspondence note (printed artifact ↔ core v2)

The paper prints the SHA-256 of `VacuumManifold.lean` (`8cdf27b2…c4ab6`). That file is preserved byte-for-byte; core v2 does **not** replace it silently and does not change the printed hash. Core v2 is a strengthened successor artifact added after an audit found the printed core largely definitional (20 definitional, 16 structural, 0 substantive theorems; three identity theorems returning their hypothesis).

Core v2 removes all identity theorems, `content := False`, Being True/False constructors, the postulated ConfigSpace, and SpectrumBand decoration. It adds substantive results: quotient ≅ Sector as an explicit equivalence, Γ operator algebra over a boundary join-semilattice (composition, absorption, fixed points), finite 1D cavity mode-sum with exact length scaling and injectivity, and concrete integer chirality (det3 mirror sign, orientation separation iff det ≠ 0). A1–A3 enter as explicit labelled hypothesis structures; Lean proves their consequences, not their truth.

## Honest scope

Neither artifact proves a physical hypothesis (H1–H5), the cogito axiom (A0), Poincaré/geometrisation, or any biological claim. The cavity is a finite toy model [MODEL] in cleared-denominator integer form, not Casimir physics. No axioms beyond Lean's standard ones are used in either file.

## Verify

```sh
./verify.sh
# or
lake build && sha256sum -c SHA256SUMS.txt
```

## Author

**Marcos Genaro Mendoza Morales**, Research Director, Wayne Kapital — Independent Researcher, Puebla, Mexico.
ORCID: https://orcid.org/0009-0009-1664-3864 · GitHub: [@Gennoxxx](https://github.com/Gennoxxx) 😉

Researchers: Gemini (Google) and Zov/zit, AI researchers under the Research Director's direction. They are not human authors or copyright holders.

## Copyright

© 2026 Marcos Genaro Mendoza Morales. Code licensed under **PolyForm Noncommercial 1.0.0**; paper text **CC BY-NC-SA 4.0**. Commercial use reserved; see `LICENSE.md`.
