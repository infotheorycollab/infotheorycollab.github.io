import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.ZetaAsymptotics
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.ZetaLogSeries

open Filter Finset Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Fejér zeta asymptotics from the reciprocal-root description of the zeta
numerator, Weil's trace formula and the functional equation at (z = 1). -/
theorem zetaAsymptoticsFromRoots {Q : ℝ} (hQ : 1 < Q)
    (n : ℕ → ℝ) (g : ℕ → ℕ) (N : ℕ → ℕ → ℝ)
    (P Z : ℕ → ℝ → ℝ) (J : ℕ → ℝ) (hn : ∀ k, 0 < n k)
    (hgenus_atTop : Tendsto (fun k => (g k : ℝ)) atTop atTop)
    (hgenus : Tendsto (fun k => (g k : ℝ) / n k) atTop (𝓝 (1 / (Real.sqrt Q - 1))))
    (hpoints : ∀ k j, n k ≤ N k j)
    (u : ∀ k, Fin (2 * g k) → ℂ) (hu : ∀ k i, Complex.normSq (u k i) = 1)
    (hTrace : ∀ k j, N k j - 1 - Q ^ (j + 1) =
      -(Real.sqrt Q ^ (j + 1)) * ∑ i, (u k i ^ (j + 1)).re)
    (hPolynomial : ∀ k z, (P k z : ℂ) = ∏ i, (1 - (z : ℂ) * (Real.sqrt Q * u k i)))
    (hZFactor : ∀ k z, z ∈ Ioo 0 (1 / Q) → Z k z = P k z / ((1 - z) * (1 - Q * z)))
    (hClass : ∀ k, J k = Q ^ (g k) * P k (1 / Q)) :
    (∀ j, Tendsto (fun k => N k j / n k) atTop (𝓝 1)) ∧
    (∀ z ∈ Ioo 0 (1 / Q), Tendsto (fun k => Real.log (Z k z) / n k) atTop
      (𝓝 (-Real.log (1 - z)))) ∧
    Tendsto (fun k => Real.log (J k) / n k) atTop
      (𝓝 ((1 / (Real.sqrt Q - 1)) * Real.log Q - Real.log (1 - 1 / Q))) := by
  let root (k : ℕ) (i : Fin (2 * g k)) : ℂ := (Real.sqrt Q : ℂ) * u k i
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  have hSqrt : 1 < Real.sqrt Q := by
    nlinarith [Real.sq_sqrt hQ₀.le, Real.sqrt_nonneg Q]
  have hUnit (k : ℕ) (i : Fin (2 * g k)) : ‖u k i‖ = 1 := by
    have hi := hu k i
    rw [Complex.normSq_eq_norm_sq] at hi
    nlinarith [norm_nonneg (u k i)]
  have hDisk (k : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / Q) (i : Fin (2 * g k)) :
      ‖(z : ℂ) * root k i‖ < 1 := by
    dsimp only [root]
    rw [norm_mul, norm_mul, hUnit, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hz₀, Real.norm_of_nonneg (Real.sqrt_nonneg Q)]
    refine (mul_le_mul_of_nonneg_right hz₁ (Real.sqrt_nonneg Q)).trans_lt ?_
    have hScale : (1 / Q) * Real.sqrt Q = 1 / Real.sqrt Q := by
      field_simp [hQ₀.ne', (zero_lt_one.trans hSqrt).ne']
      nlinarith [Real.sq_sqrt hQ₀.le]
    rw [hScale]
    exact (div_lt_one (zero_lt_one.trans hSqrt)).mpr hSqrt
  have hNonzero (k : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / Q) :
      P k z ≠ 0 := by
    intro hz
    have hp : ∏ i, (1 - (z : ℂ) * root k i) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      intro he
      have hEquality : (1 : ℂ) = (z : ℂ) * root k i := sub_eq_zero.mp he
      have hi := hDisk k hz₀ hz₁ i
      rw [← hEquality, norm_one] at hi
      exact (lt_irrefl _ hi).elim
    apply hp
    have he := hPolynomial k z
    simpa only [hz, Complex.ofReal_zero, root] using he.symm
  have hCoeff (k j : ℕ) : -(∑ i, (root k i ^ (j + 1)).re) =
      N k j - 1 - Q ^ (j + 1) := by
    rw [hTrace]
    simp only [root, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← sum_mul,
      ← mul_sum, neg_mul]
  have hLog (k : ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / Q) :
      Real.log (P k z) =
        ∑' j : ℕ, (N k j - 1 - Q ^ (j + 1)) * (z ^ (j + 1) / (j + 1)) := by
    have hp := logNorm_rootProduct (root k) (hDisk k hz₀ hz₁)
    change Real.log ‖∏ i, (1 - (z : ℂ) * (Real.sqrt Q * u k i))‖ = _ at hp
    rw [← hPolynomial k z, Complex.norm_real, Real.norm_eq_abs, Real.log_abs] at hp
    simpa only [hCoeff] using hp
  refine zetaAsymptotics hQ n g N Z J hn hgenus_atTop hgenus hpoints u hu hTrace ?_ ?_
  · intro k z hz
    have hzLT : z < 1 := hz.2.trans ((div_lt_one hQ₀).mpr hQ)
    have hQz := mul_lt_mul_of_pos_left hz.2 hQ₀
    rw [mul_one_div_cancel hQ₀.ne'] at hQz
    have hzNE : 1 - z ≠ 0 := (sub_pos.mpr hzLT).ne'
    have hQzNE : 1 - Q * z ≠ 0 := (sub_pos.mpr hQz).ne'
    rw [hZFactor k z hz, Real.log_div (hNonzero k hz.1.le hz.2.le) (mul_ne_zero hzNE hQzNE),
      Real.log_mul hzNE hQzNE, hLog k hz.1.le hz.2.le]
    ring
  · intro k
    have hz : 0 ≤ 1 / Q := one_div_nonneg.mpr hQ₀.le
    rw [hClass, Real.log_mul (pow_ne_zero _ hQ₀.ne') (hNonzero k hz le_rfl),
      Real.log_pow, hLog k hz le_rfl]


/-- Formulation of the three limits with the rational place count equal to
the first point count and the class number equal to the numerator at one.
The positive-count tail is automatic from the optimal genus ratio. -/
theorem zetaAsymptoticsFromPointCounts {Q : ℝ} (hQ : 1 < Q)
    (g : ℕ → ℕ) (N : ℕ → ℕ → ℕ) (P Z : ℕ → ℝ → ℝ) (J : ℕ → ℝ)
    (hgenus_atTop : Tendsto (fun k => (g k : ℝ)) atTop atTop)
    (hgenus : Tendsto (fun k => (g k : ℝ) / (N k 0 : ℝ)) atTop (𝓝 (1 / (Real.sqrt Q - 1))))
    (hpoints : ∀ k j, N k 0 ≤ N k j)
    (u : ∀ k, Fin (2 * g k) → ℂ) (hu : ∀ k i, Complex.normSq (u k i) = 1)
    (hTrace : ∀ k j, (N k j : ℝ) - 1 - Q ^ (j + 1) =
      -(Real.sqrt Q ^ (j + 1)) * ∑ i, (u k i ^ (j + 1)).re)
    (hPolynomial : ∀ k z, (P k z : ℂ) = ∏ i, (1 - (z : ℂ) * (Real.sqrt Q * u k i)))
    (hZFactor : ∀ k z, z ∈ Ioo 0 (1 / Q) → Z k z = P k z / ((1 - z) * (1 - Q * z)))
    (hClass : ∀ k, J k = P k 1)
    (hFunctional : ∀ k, P k 1 = Q ^ (g k) * P k (1 / Q)) :
    (∀ j, Tendsto (fun k => (N k j : ℝ) / (N k 0 : ℝ)) atTop (𝓝 1)) ∧
    (∀ z ∈ Ioo 0 (1 / Q), Tendsto (fun k => Real.log (Z k z) / (N k 0 : ℝ)) atTop
      (𝓝 (-Real.log (1 - z)))) ∧
    Tendsto (fun k => Real.log (J k) / (N k 0 : ℝ)) atTop
      (𝓝 ((1 / (Real.sqrt Q - 1)) * Real.log Q - Real.log (1 - 1 / Q))) := by
  have hSqrt : 1 < Real.sqrt Q := by
    nlinarith [Real.sq_sqrt (zero_lt_one.trans hQ).le, Real.sqrt_nonneg Q]
  have hγ : 0 < 1 / (Real.sqrt Q - 1) := one_div_pos.mpr (sub_pos.mpr hSqrt)
  have hratioPos : ∀ᶠ k in atTop, 0 < (g k : ℝ) / (N k 0 : ℝ) :=
    hgenus.eventually_const_lt hγ
  have hn : ∀ᶠ k in atTop, (0 : ℝ) < N k 0 := by
    filter_upwards [hratioPos] with k hk
    by_contra! h
    have heq : (N k 0 : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    simpa [heq] using hk
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hn
  have hs := tendsto_add_atTop_nat k₀
  obtain ⟨hN, hZ, hJ⟩ := zetaAsymptoticsFromRoots hQ
    (fun k => N (k + k₀) 0) (fun k => g (k + k₀)) (fun k j => N (k + k₀) j)
    (fun k => P (k + k₀)) (fun k => Z (k + k₀)) (fun k => J (k + k₀))
    (fun k => hk₀ _ (by omega)) (hgenus_atTop.comp hs) (hgenus.comp hs)
    (fun k j => Nat.cast_le.mpr (hpoints (k + k₀) j))
    (fun k => u (k + k₀)) (fun k => hu (k + k₀)) (fun k => hTrace (k + k₀))
    (fun k => hPolynomial (k + k₀)) (fun k => hZFactor (k + k₀))
    (fun k => (hClass (k + k₀)).trans (hFunctional (k + k₀)))
  exact ⟨fun j => (tendsto_add_atTop_iff_nat k₀).mp (hN j),
    fun z hz => (tendsto_add_atTop_iff_nat k₀).mp (hZ z hz),
    (tendsto_add_atTop_iff_nat k₀).mp hJ⟩

open Lean in
run_cmd do
  for result in #[``zetaAsymptoticsFromRoots, ``zetaAsymptoticsFromPointCounts] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
