import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSecondDerivative

/-! Local curvature in the direction transverse to equal Gaussian margins. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf_pos)
open scoped Topology

private theorem signDensity_pos (t : ℝ) : 0 < gaussianSignDensity t :=
  mul_pos (by norm_num) (normalPdf_pos t)

private theorem signDensity_le_at_zero (t : ℝ) : gaussianSignDensity t ≤ gaussianSignDensity 0 := by
  rw [gaussianSignDensity_eq_exp t]
  exact mul_le_of_le_one_right (signDensity_pos 0).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private theorem signMean_abs_le (t : ℝ) : |gaussianSignMean t| ≤ gaussianSignDensity 0 * |t| := by
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : |gaussianSignMean x| ≤ gaussianSignDensity 0 * x := by
    rcases eq_or_lt_of_le hx with rfl | hx
    · simp
    have hc : Continuous gaussianSignMean := continuous_iff_continuousAt.mpr fun s =>
      (gaussianSignMean_hasDerivAt s).continuousAt
    obtain ⟨s, _, hslope⟩ := exists_hasDerivAt_eq_slope gaussianSignMean gaussianSignDensity hx
      hc.continuousOn (fun z _ => gaussianSignMean_hasDerivAt z)
    rw [gaussianSignMean_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at hslope
    rw [← hslope, abs_of_nonneg (mul_nonneg (signDensity_pos s).le hx.le)]
    exact mul_le_mul_of_nonneg_right (signDensity_le_at_zero s) hx.le
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using hnonneg t ht
  · simpa only [gaussianSignMean_odd, abs_neg, abs_of_nonpos ht] using
      hnonneg (-t) (neg_nonneg.mpr ht)

/-- The mixed Gaussian term's transverse curvature has constant term
`2 * gaussianSignDensity 0 ^ 2` and an upper error of order four. -/
theorem gaussian_transverse_interaction_le {u v : ℝ} (hsmall : u ^ 2 + v ^ 2 ≤ 2) :
    u * gaussianSignDensity u * gaussianSignMean v +
      v * gaussianSignDensity v * gaussianSignMean u +
      2 * gaussianSignDensity u * gaussianSignDensity v ≤
    gaussianSignDensity 0 ^ 2 * (2 + (u ^ 2 + v ^ 2) ^ 2 / 2) := by
  let A := gaussianSignDensity 0
  let E := fun x : ℝ => exp (-(x ^ 2 / 2))
  let r := (u ^ 2 + v ^ 2) / 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith only [hsmall]
  have hA : 0 < A := signDensity_pos 0
  have hE₁ (t : ℝ) : E t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hprod : E u * E v = exp (-r) := by
    dsimp [E, r]
    rw [← exp_add]
    congr 1
    ring
  have hsum : E u + E v ≤ 1 + exp (-r) := by
    nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr (hE₁ u)) (sub_nonneg.mpr (hE₁ v))]
  have huv : |u * v| ≤ r := by
    rw [abs_mul]
    dsimp [r]
    nlinarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have hterm (x y : ℝ) : x * gaussianSignDensity x * gaussianSignMean y ≤
      A ^ 2 * (E x * |x * y|) := by
    calc
      _ ≤ |x * gaussianSignDensity x * gaussianSignMean y| := le_abs_self _
      _ = |x| * gaussianSignDensity x * |gaussianSignMean y| := by
        simp only [abs_mul, abs_of_pos (signDensity_pos x)]
      _ ≤ |x| * gaussianSignDensity x * (A * |y|) :=
        mul_le_mul_of_nonneg_left (signMean_abs_le y) (mul_nonneg (abs_nonneg _) (signDensity_pos x).le)
      _ = _ := by rw [gaussianSignDensity_eq_exp x, abs_mul]; dsimp [A, E]; ring
  have habound : E u * |u * v| + E v * |v * u| + 2 * E u * E v ≤
      r + (r + 2) * exp (-r) := by
    rw [mul_comm v u]
    have hm := mul_le_mul hsum huv (abs_nonneg _) (by positivity : 0 ≤ 1 + exp (-r))
    nlinarith only [hm, hprod]
  have hexp : exp (-r) ≤ 1 - r + r ^ 2 := by
    have h := abs_exp_sub_one_sub_id_le (show |-r| ≤ 1 by rwa [abs_neg, abs_of_nonneg hr])
    have hn := (abs_le.mp h).2
    linarith only [hn, neg_sq r]
  have hmul : r + (r + 2) * exp (-r) ≤ 2 + 2 * r ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left hexp (show 0 ≤ r + 2 by positivity)
    have hc := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (sub_nonpos.mpr hr₁)
    nlinarith only [hp, hc]
  have hdens : 2 * gaussianSignDensity u * gaussianSignDensity v = A ^ 2 * (2 * E u * E v) := by
    rw [gaussianSignDensity_eq_exp u, gaussianSignDensity_eq_exp v]
    dsimp [A, E]
    ring
  have htotal := mul_le_mul_of_nonneg_left (habound.trans hmul) (sq_nonneg A)
  dsimp [r] at htotal
  nlinarith only [hterm u v, hterm v u, hdens, htotal]

/-- At the parameter values where the Hessian at zero vanishes, the payoff
has strictly negative transverse curvature at all sufficiently small nonzero margins. -/
theorem gaussian_transverse_curvature_local {b : ℝ} (hb : 0 ≤ b) :
    ∃ ε > 0, ∀ u v, |u| < ε → |v| < ε → (u ≠ 0 ∨ v ≠ 0) →
      deriv (deriv gaussianDivergence) u + deriv (deriv gaussianDivergence) v -
          2 * gaussianSignDensity 0 ^ 2 - 2 * b * gaussianSignDensity 0 ^ 2 +
        b * (u * gaussianSignDensity u * gaussianSignMean v +
          v * gaussianSignDensity v * gaussianSignMean u +
          2 * gaussianSignDensity u * gaussianSignDensity v) < 0 := by
  let A := gaussianSignDensity 0
  have hA : 0 < A := signDensity_pos 0
  obtain ⟨δ, hδ, hgap⟩ := Metric.eventually_nhds_iff.mp gaussianDivergence_secondDeriv_local_gap
  let ε := min δ (sqrt (1 / (4 * (b + 1))))
  have hden : 0 < 4 * (b + 1) := by positivity
  have hes : 0 < sqrt (1 / (4 * (b + 1))) := sqrt_pos.mpr (div_pos one_pos hden)
  refine ⟨ε, lt_min hδ hes, ?_⟩
  intro u v hu hv huv
  let R := u ^ 2 + v ^ 2
  have hR : 0 < R := by
    cases huv with
    | inl h => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg v)
    | inr h => exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero h)
  have hU : u ^ 2 < 1 / (4 * (b + 1)) := by
    have h := (sq_lt_sq.mpr ((hu.trans_le (min_le_right _ _)).trans_le (le_abs_self _)))
    rwa [sq_sqrt (div_nonneg zero_le_one hden.le)] at h
  have hV : v ^ 2 < 1 / (4 * (b + 1)) := by
    have h := (sq_lt_sq.mpr ((hv.trans_le (min_le_right _ _)).trans_le (le_abs_self _)))
    rwa [sq_sqrt (div_nonneg zero_le_one hden.le)] at h
  have hRbound : R < 1 / (2 * (b + 1)) := by
    have he : (1 : ℝ) / (2 * (b + 1)) = 2 * (1 / (4 * (b + 1))) := by
      have hb₁ : 0 < b + 1 := by positivity
      field_simp [hb₁.ne']
      norm_num
    dsimp [R]
    linarith only [he, hU, hV]
  have hsmall : R ≤ 2 := by
    refine hRbound.le.trans ?_
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hb])
  have hbr : b * R < 1 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * (b + 1) by positivity)).mp hRbound
    nlinarith only [hh, hR]
  have hu' := hgap (y := u) (by simpa [Real.dist_eq] using hu.trans_le (min_le_left _ _))
  have hv' := hgap (y := v) (by simpa [Real.dist_eq] using hv.trans_le (min_le_left _ _))
  have hi := mul_le_mul_of_nonneg_left (gaussian_transverse_interaction_le hsmall) hb
  have hneg := mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hA) hR)
    (show (b * R - 1) / 2 < 0 by linarith only [hbr])
  change deriv (deriv gaussianDivergence) u ≤ A ^ 2 - A ^ 2 / 2 * u ^ 2 at hu'
  change deriv (deriv gaussianDivergence) v ≤ A ^ 2 - A ^ 2 / 2 * v ^ 2 at hv'
  change _ ≤ b * (A ^ 2 * (2 + R ^ 2 / 2)) at hi
  have he : A ^ 2 * R * ((b * R - 1) / 2) = b * A ^ 2 * R ^ 2 / 2 - A ^ 2 * R / 2 := by ring
  rw [he] at hneg
  dsimp [R] at hi hneg
  change _ - 2 * A ^ 2 - 2 * b * A ^ 2 + _ < 0
  nlinarith only [hu', hv', hi, hneg]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussian_transverse_interaction_le, ``gaussian_transverse_curvature_local] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
