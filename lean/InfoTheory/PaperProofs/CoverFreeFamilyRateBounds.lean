import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Asymptotic

/-!
# Weight-monotone recursion for the rate of `d`-disjunct matrices

Lean companion of the manuscript "Weight-Monotone Upper Bounds on the Rate of Cover-Free
Families and Disjunct Matrices". Every numbered analytic result of the paper is restated here and
proved in `CoverFreeFamilyRateBoundsSupport/`; no cited hypotheses are used.

* Lemma 1 (`lemma1_packing`), Lemma 2 (`lemma2_deletion`);
* Theorem 1 (`theorem1_recursion`): `Φ_d` is continuous and `R(d) ≤ Φ_d^*` for `d ≥ 2`;
* Theorem 2 (`theorem2_strict`): `Φ_2^* = R_unw(2) = log₂(5/4)`, `Φ_d^* < R_unw(d)` for `d ≥ 3`;
* Theorem 3 (`theorem3_explicit`, `theorem3_asymptotic`, `theorem3_bracket`);
* Corollary 1 (`corollary1_test_count`, `corollary1_test_count_asymptotic`,
  `corollary1_separable`);
* Theorem 4 (`theorem4_lower_bound`, `theorem4_sharpness`).

Proposition 1 (the certified table) is a finite interval-arithmetic computation, labelled
"numerically proved" in the paper, with reproducible code supplied separately.
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Real Set Filter Topology

/-- **Lemma 1 (private `⌈w/m⌉`-subset packing).** -/
theorem lemma1_packing {N m w : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hw : w ≤ N) :
    (Tcw N m w : ℝ) ≤ m * N * (N + 1) * (2 : ℝ) ^ ((N : ℝ) * b1 m ((w : ℝ) / N)) :=
  packing hm hN hw

/-- **Lemma 2 (weight-monotone column deletion).** For `δ > 0` and `1 ≤ w ≤ N - 1`,
`T(N,m,w) ≤ max(m, ((p+δ)/δ)(1 + (N-w) max_{1 ≤ w' ≤ ⌊(p+δ)(N-w)⌋} T(N-w, m-1, w')))`
with `p = w/N`. -/
theorem lemma2_deletion {N m w : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hw1 : 1 ≤ w) (hwN : w ≤ N - 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (Tcw N m w : ℝ) ≤ max (m : ℝ) (((w : ℝ) / N + δ) / δ * (1 + ((N - w : ℕ) : ℝ) *
      (((Finset.Icc 1 (min ⌊((w : ℝ) / N + δ) * ((N - w : ℕ) : ℝ)⌋₊ (N - w))).sup
        (fun w' => Tcw (N - w) (m - 1) w') : ℕ) : ℝ))) :=
  deletion hm hN hw1 hwN hδ

/-- **Theorem 1 (weight-monotone upper-bound recursion).** Each `Φ_d` is continuous, and
`R(d) ≤ Φ_d^*` for every `d ≥ 2`. -/
theorem theorem1_recursion :
    (∀ d : ℕ, Continuous (Phi d)) ∧ ∀ d : ℕ, 2 ≤ d → rate d ≤ PhiStar d :=
  ⟨continuous_Phi, fun _ hd => rate_le_PhiStar hd⟩

/-- **Theorem 2 (strict improvement for all `d ≥ 3`).** -/
theorem theorem2_strict :
    (PhiStar 2 = Runw 2 ∧ Runw 2 = logb 2 (5 / 4)) ∧ ∀ d : ℕ, 3 ≤ d → PhiStar d < Runw d :=
  strict_improvement

/-- **Theorem 3 (explicit non-asymptotic bound).** `R(d) ≤ Φ_d^* ≤ U(d)` for `d ≥ 3`. -/
theorem theorem3_explicit {d : ℕ} (hd : 3 ≤ d) :
    rate d ≤ PhiStar d ∧ PhiStar d ≤ Ubound d :=
  rate_le_Ubound hd

/-- **Theorem 3 (leading constant `4/e`).** `R(d) ≤ Φ_d^* ≤ (4/e + o(1)) log₂ d / d²`. -/
theorem theorem3_asymptotic {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, rate d ≤ PhiStar d ∧
      PhiStar d ≤ (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) :=
  eventually_PhiStar_le hη

/-- The numerical brackets for `4/e` and `e/4` quoted in Theorem 3 and Corollary 1. -/
theorem theorem3_bracket :
    (1.47151776 : ℝ) ≤ 4 / exp 1 ∧ 4 / exp 1 ≤ 1.47151777 ∧
    (0.67957045 : ℝ) ≤ exp 1 / 4 ∧ exp 1 / 4 ≤ 0.67957046 :=
  four_div_e_bracket

/-- **Corollary 1 (test count).** For `d ≥ 3`, every sequence of `N × T` `d`-disjunct matrices
with `T → ∞` has `N ≥ (U(d)^{-1} - o(1)) log₂ T`; in the form: for every `ε > 0`, eventually in
`T`, `log₂ T ≤ (U(d) + ε) N`. -/
theorem corollary1_test_count {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℕ, ∀ (N T : ℕ) (c : Fin T → Finset (Fin N)), IsDisjunctMat d c → T0 ≤ T →
      logb 2 T ≤ (Ubound d + ε) * N :=
  test_count hd hε

/-- **Corollary 1 (asymptotic test count).** `N ≥ (e/4 - o(1)) (d²/log₂ d) log₂ T`. -/
theorem corollary1_test_count_asymptotic {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∃ T0 : ℕ, ∀ (N T : ℕ) (c : Fin T → Finset (Fin N)), IsDisjunctMat d c →
      T0 ≤ T → logb 2 T ≤ (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) * N :=
  test_count_asymp hη

/-- **Corollary 1 (`d̄`-separable matrices).** -/
theorem corollary1_separable :
    (∀ d : ℕ, 4 ≤ d → rateSep d ≤ rate (d - 1) ∧ rate (d - 1) ≤ Ubound (d - 1)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop,
      Ubound (d - 1) ≤ (4 / exp 1 + η) * (logb 2 d / (d : ℝ) ^ 2) :=
  separable_bound

/-- **Theorem 4 (explicit lower bound, Eq. (23)).** For `d ≥ 17`,
`Φ_d^* ≥ Φ_d(2/d) ≥ 4 e^{-1-4/(d-2)} (log₂ d - 3) / ((d-2) d)`
(`= (4/e) (d/(d-2)) e^{-4/(d-2)} (log₂ d - 3)/d²`). -/
theorem theorem4_lower_bound {d : ℕ} (hd : 17 ≤ d) :
    Phi d (2 / d) ≤ PhiStar d ∧
      4 * exp (-1 - 4 / ((d : ℝ) - 2)) * (logb 2 d - 3) / (((d : ℝ) - 2) * d) ≤ Phi d (2 / d) :=
  ⟨Phi_le_PhiStar d (two_div_mem hd), Blow_le_Phi hd⟩

/-- **Theorem 4 (exact asymptotic sharpness).** `lim_{d→∞} (d²/log₂ d) Φ_d^* = 4/e`. -/
theorem theorem4_sharpness :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 / logb 2 d * PhiStar d) atTop (𝓝 (4 / exp 1)) :=
  sharpness

/-! Sanity checks that the definitions are the intended objects. -/

example : Runw 1 = 1 := Runw_one
example : aCoef 3 = 4 / 27 := aCoef_three
example : pMax 2 = 2 / 5 := pMax_two

run_cmd do
  for result in #[``lemma1_packing, ``lemma2_deletion, ``theorem1_recursion, ``theorem2_strict,
      ``theorem3_explicit, ``theorem3_asymptotic, ``theorem3_bracket, ``corollary1_test_count,
      ``corollary1_test_count_asymptotic, ``corollary1_separable, ``theorem4_lower_bound,
      ``theorem4_sharpness] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
