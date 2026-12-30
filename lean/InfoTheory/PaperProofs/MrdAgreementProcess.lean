import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Defs
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Grassmannian
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Fourier
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.ExtraMatches
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.ConvAlgebra
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.GeneratingFunc
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Asymptotics
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Overlap

/-!
# The Agreement Process of an MRD Code

Guarded entry module for the complete Lean 4 formalization of *The Agreement Process of an
MRD Code* (`paper/mrd-agreement-process/main.tex`).

## Paper-to-Lean Map

- **Lemma 1** (`lem:energy`):
  - `lemma1_vanishing` (`Fourier.lean`): `b_P(F) = 0` for injective `F` and `0 < rank P < t`.
  - `lemma1_max_MP` (`Fourier.lean`): `M_P ≤ q^{-nk}` for `rank P = t`.
  - `lemma1_sum_MP` (`Fourier.lean`): `∑_{rank P = t} M_P ≤ Q - 1`.
- **Lemma 2** (`lem:extra`):
  - `lemma2_extra_matches` (`ExtraMatches.lean`): conditioned on all `s` spaces of a uniform
    direct family `U_1, ..., U_s` (`1 ≤ s < R`, `R = ⌊n / (2t)⌋ ≥ 12`) being matched, the
    expected number of other matched spaces meeting `S = ⨁ U_i` nontrivially is at most
    `δ_s = 2 λ q^{-n/2} + 4 s^2 q^{4 - n/2}`.
- **Theorem 1** (`thm:law`):
  - `theorem1_agreement_law` (`GeneratingFunc.lean`): for `R = ⌊n / (2t)⌋ ≥ 12` and
    `λ ≤ R / 8`, every MRD code satisfies `d_TV(X, Y) ≤ e^{-λ} η_R` with `η_R < 1`,
    `ρ(C) = n - k`, and `|e^λ p_C - 1| ≤ η_R`.
- **Corollary 1** (`cor:list`):
  - `corollary1_list_size` (`GeneratingFunc.lean`): under the hypotheses of Theorem 1,
    `d_TV(L(A), J) ≤ e^{-λ} η_R + λ^2 / (2 Q^k)`.
- **Theorem 2** (`thm:threshold`):
  - `theorem2_threshold` (`Asymptotics.lean`): for fixed `q` and integer `c`, along any
    admissible sequence of MRD codes with `m = t(n - t) + c` and `n → ∞`,
    `d_TV(X, Y) → 0 ↔ t = o(n)`.
- **Corollary 2** (`cor:window`):
  - `corollary2_critical_covering` (`Asymptotics.lean`): at `m = t(n - t)`, every MRD code
    with `t ≤ n / 64` has covering radius `n - k`.
  - `corollary2_log_window` (`Asymptotics.lean`): for fixed `q` and `t = o(n)`, uniformly
    over MRD codes and heights `m ≥ t(n - t) - log_q(n / t) + 7`, `e^λ p_C → 1`.
  - `corollary2_limiting_density` (`Asymptotics.lean`): if also `t → ∞` and
    `m = t(n - t) + c`, then `p_C → exp(-q^{-c} / ∏'_{i=1}^∞ (1 - q^{-i}))`.
- **Proposition 1** (`prop:overlap`):
  - `proposition1_overlap` (`Overlap.lean`): for fixed `q`, `t = o(n)`, `m = t(n - t)`,
    `r = n - t`, the Gadouleau–Yan (2008) eq. (2) expression is `(1 + o(1)) Q^k v_r`
    uniformly over `0 ≤ ℓ ≤ k` and strictly exceeds `Q^n` eventually.
-/

open Lean InfoTheory.PaperProofs.MrdAgreementProcess in
run_cmd do
  for result in [
      ``lemma1_vanishing,
      ``lemma1_max_MP,
      ``lemma1_sum_MP,
      ``lemma2_extra_matches,
      ``theorem1_agreement_law,
      ``corollary1_list_size,
      ``theorem2_threshold,
      ``corollary2_critical_covering,
      ``corollary2_log_window,
      ``corollary2_limiting_density,
      ``proposition1_overlap
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
