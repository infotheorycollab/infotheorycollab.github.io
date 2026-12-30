import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Comparisons
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.HahnBasis

/-!
# The Johnson Linear Program at the Packing Transition — Theorem 1

Paper: *The Johnson Linear Program at the Packing Transition*.

The Johnson LP is `Feasible n w k a` (`a_w = 1`, `a_s = 0` for `k ≤ s < w`, `a_s ≥ 0` for
`s < k`, `B_j ≥ 0` for `1 ≤ j ≤ w`) with objective `B_0 = Σ_s a_s` (`Bt n w a 0`).
The candidate `aP n w k (pstar n w k)` is the inner distribution whose scaled transforms are
`p_k = x`, `p_1 = y`, `p_0 = 1 - x - y` (`xc`, `yc` are the finite formulas (xy)).

No cited inputs remain. The two Hahn-basis change-of-basis identities `InclusionExpansion` and
`HahnExpansion` (stated in `JohnsonLpTransitionSupport/CitedInputs.lean`) are proved in
`JohnsonLpTransitionSupport/HahnBasis.lean` (`inclusionExpansion_holds`, `hahnExpansion_holds`,
paper Appendix A); internal lemmas that take them as arguments are instantiated here.

Paper-to-Lean map:
- Theorem 1 (`th`), exact value, uniqueness, transforms, windows `λ = 1`, `ξ = 1`: `theorem1`
- Theorem 1, `x → s(ξ)` for `λ < 1`: `theorem1_small`
- Theorem 1, `w x → K s(ξ)` for `λ > 1`: `theorem1_large`
- Appendix A (closed forms of `e_{ri}` and `c_{jr}`): `inclusionExpansion_holds`,
  `hahnExpansion_holds`
- Section V algebra and limits: `plotkin_avg`, `plotkin_ratio`, `Regime.plotkin_lim`,
  `Regime.anticode_lim`, `anticode_gap`, `anticode_gap_pos`, `sfun_lt_one`, `example_vals`
  (the Cauchy–Schwarz packing bound and the Ahlswede–Khachatrian theorem are not formalized)
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Filter Topology

/-- **Theorem 1.** Under the quadratic scaling with `max(λ, ξ) < 2`, for all sufficiently large
terms: the candidate is feasible, attains `J x`, every feasible point has objective at most
`J x`, the optimizer is unique, and its scaled transforms through degree `k` are `p*`.
No assumption separates `λ = 1` or `ξ = 1`. -/
theorem theorem1 {n w k : ℕ → ℕ} {t c : ℝ}
    (R : Regime n w k t c) (hlam : lam t c < 2) (hξ : xi t c < 2) : ∀ᶠ m in atTop,
    Feasible (n m) (w m) (k m) (aP (n m) (w m) (k m) (pstar (n m) (w m) (k m))) ∧
    Bt (n m) (w m) (aP (n m) (w m) (k m) (pstar (n m) (w m) (k m))) 0 =
      Jb (n m) (w m) (k m) * xc (n m) (w m) (k m) ∧
    (∀ a, Feasible (n m) (w m) (k m) a →
      Bt (n m) (w m) a 0 ≤ Jb (n m) (w m) (k m) * xc (n m) (w m) (k m) ∧
      (Bt (n m) (w m) a 0 = Jb (n m) (w m) (k m) * xc (n m) (w m) (k m) →
        ∀ s, s ≤ w m → a s = aP (n m) (w m) (k m) (pstar (n m) (w m) (k m)) s)) ∧
    (∀ h, h ≤ k m → pv (n m) (w m) (k m) (aP (n m) (w m) (k m) (pstar (n m) (w m) (k m))) h =
      pstar (n m) (w m) (k m) h) := by
  have hI := inclusionExpansion_holds
  have hH := hahnExpansion_holds
  filter_upwards [R.main hI hH hlam hξ, R.std] with m hm hs
  exact ⟨hm.1, hm.2.1, hm.2.2, fun h hh =>
    pv_aP hI hH hs.hn (by have := hs.hkw; omega) _ hh⟩

/-- **Theorem 1**, regime `λ < 1`: `x → s(ξ)`. -/
theorem theorem1_small {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c) (hξ : xi t c < 2)
    (hl : lam t c < 1) :
    Tendsto (fun m => xc (n m) (w m) (k m)) atTop (𝓝 (sfun (xi t c))) :=
  R.x_lim_small hξ hl

/-- **Theorem 1**, regime `1 < λ < 2`: `w x → K s(ξ)`. -/
theorem theorem1_large {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c) (hξ : xi t c < 2)
    (hl : 1 < lam t c) :
    Tendsto (fun m => (w m : ℝ) * xc (n m) (w m) (k m)) atTop (𝓝 (Kc t c * sfun (xi t c))) :=
  R.wx_lim_large hξ hl

end InfoTheory.PaperProofs.JohnsonLpTransition

open Lean InfoTheory.PaperProofs.JohnsonLpTransition in
run_cmd do
  for result in [
      -- Theorem 1 (th): exact optimum, uniqueness, transforms, transition windows
      ``theorem1,
      -- Theorem 1 (th): asymptotics
      ``theorem1_small,
      ``theorem1_large,
      -- finite form, entry formulas and sign certification
      ``finite_main,
      ``simplex_opt,
      ``entryI,
      ``entryH,
      ``Regime.ev_signs,
      ``Regime.unifI,
      ``Regime.unifH,
      ``Regime.fixedI,
      ``Regime.fixedH,
      -- Section V comparisons (algebra and limits)
      ``plotkin_avg,
      ``plotkin_ratio,
      ``Regime.plotkin_lim,
      ``Regime.anticode_lim,
      ``anticode_gap,
      ``anticode_gap_pos,
      ``sfun_lt_one,
      ``example_vals,
      -- Appendix A: the Hahn change of basis (formerly cited inputs, now proved)
      ``inclusionExpansion_holds,
      ``hahnExpansion_holds,
      ``hb_chu,
      ``hb_inv_sum] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
