import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorGammaEnvelope

/-!
# Weight and coefficient bounds on the retained spatial window
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The square root of the normalized weight is bounded away from zero on
each fixed positive fractional interval, on logarithmic scale. -/
theorem fractionalGammaInput_sqrt_lower_on_band {p θ B u l r : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) (hB : 0 < B) (hl : 0 < l)
    (hul : l ≤ u / B) (hur : u / B ≤ r) (k : ℕ) :
    Real.exp (-((k : ℝ) * (|Real.log (l / p)| + r / θ))) ≤
      Real.sqrt (gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k u) := by
  have hu : 0 < u := (mul_pos hl hB).trans_le ((le_div_iff₀ hB).mp hul)
  have hlog : Real.log (l / p) ≤ Real.log (u / B / p) :=
    Real.log_le_log (div_pos hl hp) (div_le_div_of_nonneg_right hul hp.le)
  have hdiv : u / B / θ ≤ r / θ := div_le_div_of_nonneg_right hur hθ.le
  have hheight : -(|Real.log (l / p)| + r / θ) ≤ fractionalGammaHeight p θ (u / B) := by
    unfold fractionalGammaHeight
    rw [sub_div]
    linarith only [hlog, hdiv, neg_le_abs (Real.log (l / p)), (div_pos hp hθ).le]
  rw [fractionalGammaInput_eq_exp_height hp hθ hB hu]
  rw [← Real.exp_half]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg (α := ℝ) k)
  linarith only [hm]

/-- Every retained spatial coordinate has the same coefficient majorant
for the two gamma-ratio expansions. -/
theorem fractional_gamma_coefficient_majorant (pos : Bool) {θ B x D : ℝ}
    (hθ : 0 < θ) (hB : 0 < B) (hx : x ^ 2 ≤ D * B) (k : ℕ) :
    let γ := fractionalGammaScale θ B k
    let a := if pos then -(γ * x ^ 2 / 4) else γ * x ^ 2 / 4
    let b := if pos then -(γ * x ^ 2 / 8) else γ * x ^ 2 / 8
    |a| + |b| / 2 + 4 * (k : ℝ) ≤ (4 + 5 * D / (8 * θ)) * (k : ℝ) := by
  intro γ a b
  have hγ : 0 ≤ γ := by dsimp [γ, fractionalGammaScale]; positivity
  have habs₁ : |a| = γ * x ^ 2 / 4 := by
    have h : 0 ≤ γ * x ^ 2 / 4 := by positivity
    cases pos <;> simp [a, abs_of_nonneg h]
  have habs₂ : |b| = γ * x ^ 2 / 8 := by
    have h : 0 ≤ γ * x ^ 2 / 8 := by positivity
    cases pos <;> simp [b, abs_of_nonneg h]
  have hγDB : γ * (D * B) = 2 * (k : ℝ) * D / θ := by
    dsimp [γ, fractionalGammaScale]
    field_simp <;> ring
  have hmul := mul_le_mul_of_nonneg_left hx hγ
  rw [hγDB] at hmul
  rw [habs₁, habs₂]
  have heq : (5 * D / (8 * θ)) * (k : ℝ) =
      (5 / 16 : ℝ) * (2 * (k : ℝ) * D / θ) := by field_simp [hθ.ne'] <;> ring
  rw [add_mul, heq]
  linarith only [hmul]

run_cmd do
  for result in #[``fractionalGammaInput_sqrt_lower_on_band, ``fractional_gamma_coefficient_majorant] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
