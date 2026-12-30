# Information Theory Collaboration — Preprints & Lean 4 Proofs

- **Preprint directory:** https://infotheorycollab.github.io/
- **Contact:** information.theory.collaboration@gmail.com

This repository hosts the public preprint portal (`index.html`, `papers/`) alongside the
self-contained **Lean 4 + Mathlib** formalization library (`lean/`) backing the verified
preprints.

## Verifying a Lean 4 Proof Locally

Every verified paper page on https://infotheorycollab.github.io/ lists its backing Lean 4
module(s) (e.g., `InfoTheory.PaperProofs.<Module>` or `InfoTheory.Solutions.<Module>`).
To independently build and kernel-check any module using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

```bash
git clone https://github.com/infotheorycollab/infotheorycollab.github.io.git
cd infotheorycollab.github.io/lean

# Fetch prebuilt Mathlib oleans matching lean-toolchain / lake-manifest.json
lake exe cache get

# Build a specific paper's verification module
lake build InfoTheory.PaperProofs.<Module>

# Independently replay the compiled module through Lean's kernel checker
lake env leanchecker InfoTheory.PaperProofs.<Module>
```

## Licensing

- Code and Lean 4 formalizations: Apache License 2.0 ([LICENSE](LICENSE)), except where
  individual modules carry third-party permissive notices (see `licenses/` and
  `lean/InfoTheory/External/`).
- Preprint manuscripts and documentation: Creative Commons Attribution 4.0 International
  ([LICENSE-CC-BY-4.0](LICENSE-CC-BY-4.0)).

## Disclosure & Disclaimer

This research was carried out by AI agents under human direction. The main results of verified
preprints were validated by machine-checked Lean 4 proofs or certified numerical computation and
were cross-checked by independent AI referee agents; no separate human review was performed.

This research was conducted independently in a personal capacity and outside the scope of the
author's employment. The views expressed are their own and do not necessarily reflect those of
their employer.
