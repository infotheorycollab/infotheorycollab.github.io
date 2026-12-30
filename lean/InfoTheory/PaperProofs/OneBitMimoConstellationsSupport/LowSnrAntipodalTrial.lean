import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrQuadraticBound
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowAtomicOptimality
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DensityContinuity

/-! The power, output law and information of the equiprobable antipodal trial input. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics MeasureTheory Real CovertCommunicationSecondOrder
open scoped Topology

variable {n r : ℕ}

/-- The Borel law that assigns equal mass to an input and its reflection. -/
noncomputable def gaussianAntipodalInput (x : Fin n → ℝ) : ProbabilityMeasure (Fin n → ℝ) :=
  atomicInput (fun b : Bool => if b then x else -x) (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])

theorem gaussianAntipodalInput_power (x : Fin n → ℝ) :
    (∫ v, inputPower v ∂(gaussianAntipodalInput x).toMeasure) = inputPower x := by
  unfold gaussianAntipodalInput
  rw [atomicInput_integral, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, inputPower, Pi.neg_apply, neg_sq]
  ring

theorem gaussianMimoOutputMass_antipodal (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ)
    (y : Fin r → Bool) : gaussianMimoOutputMass H (gaussianAntipodalInput x) y =
    (gaussianMimoMass H x y + gaussianMimoMass H (-x) y) / 2 := by
  unfold gaussianMimoOutputMass gaussianAntipodalInput
  rw [atomicInput_integral, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

private theorem gaussianMimoMass_radial_analytic (H : Fin r → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin r → Bool) (s : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => gaussianMimoMass H (t • x) y) s := by
  simp only [gaussianMimoMass, rowReadout_smul]
  apply Finset.analyticAt_fun_prod
  intro i _
  let margin := fun t : ℝ => if y i then t * rowReadout (H i) x else -(t * rowReadout (H i) x)
  have hm : AnalyticAt ℝ margin s := by
    unfold margin
    cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact (analyticAt_gaussianPlus (margin s)).comp (f := margin) (x := s) hm

/-- The averaged output on a radial antipodal trial is even and analytic in its radius. -/
theorem gaussianMimoOutputMass_antipodal_radial (H : Fin r → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin r → Bool) :
    let f := fun s : ℝ => gaussianMimoOutputMass H (gaussianAntipodalInput (s • x)) y
    Function.Even f ∧ ∀ s, AnalyticAt ℝ f s := by
  dsimp only
  constructor
  · intro s
    change gaussianMimoOutputMass H (gaussianAntipodalInput ((-s) • x)) y =
      gaussianMimoOutputMass H (gaussianAntipodalInput (s • x)) y
    rw [neg_smul, gaussianMimoOutputMass_antipodal, gaussianMimoOutputMass_antipodal, neg_neg, add_comm]
  · intro s
    simp only [gaussianMimoOutputMass_antipodal, ← smul_neg]
    exact ((gaussianMimoMass_radial_analytic H x y s).fun_add
      (gaussianMimoMass_radial_analytic H (-x) y s)).div_const

private theorem analytic_even_quadratic_remainder {f : ℝ → ℝ}
    (ha : AnalyticAt ℝ f 0) (he : Function.Even f) :
    (fun s => f s - f 0) =O[𝓝 0] (fun s : ℝ => s ^ 2) := by
  have hd : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by
    simpa only [neg_zero] using ha.differentiableAt.hasDerivAt
  have hn : HasDerivAt (fun s => f (-s)) (deriv f 0 * (-1 : ℝ)) 0 :=
    hd.comp 0 (hasDerivAt_id (0 : ℝ)).neg
  rw [show (fun s => f (-s)) = f from funext he] at hn
  have hz : deriv f 0 = 0 := by linarith only [hn.deriv]
  obtain ⟨p, hp⟩ := ha
  have h₁ : p 1 (fun _ => (1 : ℝ)) = 0 := hp.deriv.symm.trans hz
  have hcoef (s : ℝ) : p 1 (fun _ => s) = 0 := by
    have hs := (p 1).map_smul_univ (fun _ => s) (fun _ => 1)
    simpa only [smul_eq_mul, mul_one, Fin.prod_univ_one, h₁, mul_zero] using hs
  have hsum (s : ℝ) : p.partialSum 2 s = f 0 := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, hcoef, add_zero]
  refine (hp.isBigO_sub_partialSum_pow 2).congr (fun s => ?_) (fun s => ?_)
  · rw [zero_add, hsum]
  · rw [Real.norm_eq_abs, sq_abs]

private theorem gaussianMimoMass_at_zero (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) :
    gaussianMimoMass H 0 y = ((2 : ℝ) ^ r)⁻¹ := by
  have h := gaussianPlus_neg 0
  rw [neg_zero] at h
  have hfair : gaussianPlus 0 = (2 : ℝ)⁻¹ := by linarith only [h]
  simp [gaussianMimoMass, rowReadout, hfair, Finset.prod_const]

/-- The trial output law deviates from the uniform sign law by order two in the radius. -/
theorem gaussianMimoOutputMass_antipodal_quadratic (H : Fin r → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin r → Bool) :
    (fun s => gaussianMimoOutputMass H (gaussianAntipodalInput (s • x)) y - ((2 : ℝ) ^ r)⁻¹)
      =O[𝓝 0] (fun s : ℝ => s ^ 2) := by
  obtain ⟨he, ha⟩ := gaussianMimoOutputMass_antipodal_radial H x y
  have h := analytic_even_quadratic_remainder (ha 0) he
  have h₀ : gaussianMimoOutputMass H (gaussianAntipodalInput (0 : Fin n → ℝ)) y = ((2 : ℝ) ^ r)⁻¹ := by
    rw [gaussianMimoOutputMass_antipodal, neg_zero, gaussianMimoMass_at_zero]
    ring
  simpa only [zero_smul, h₀] using h

/-- Output entropy deficit from the uniform distribution on all sign words. -/
noncomputable def gaussianSignOutputDeficit (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) : ℝ :=
  (r : ℝ) * log 2 - ∑ y, negMulLog (gaussianMimoOutputMass H μ y)

/-- Pearson divergence to uniform signs bounds the output entropy deficit. -/
theorem gaussianSignOutputDeficit_le_pearson (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    gaussianSignOutputDeficit H μ ≤
      ∑ y, (gaussianMimoOutputMass H μ y - ((2 : ℝ) ^ r)⁻¹) ^ 2 * (2 : ℝ) ^ r := by
  let u := ((2 : ℝ) ^ r)⁻¹
  have hu : 0 < u := by unfold u; positivity
  let F : InfoTheory.ProbDist (Fin r → Bool) :=
    ⟨gaussianMimoOutputMass H μ, fun y => (gaussianMimoOutputMass_pos H μ y).le,
      gaussianMimoOutputMass_sum H μ⟩
  let U : InfoTheory.ProbDist (Fin r → Bool) :=
    ⟨fun _ => u, fun _ => hu.le, by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ (pow_ne_zero r (by norm_num))⟩
  have hF (y : Fin r → Bool) : 0 < F.pmf y := gaussianMimoOutputMass_pos H μ y
  have hlog : log u = -(r : ℝ) * log 2 := by
    rw [show u = ((2 : ℝ) ^ r)⁻¹ from rfl, log_inv, log_pow]
    ring
  have hdef : klNats F U = gaussianSignOutputDeficit H μ := by
    have hterm (y : Fin r → Bool) :
        (if F.pmf y ≤ 0 then 0 else F.pmf y * log (F.pmf y / U.pmf y)) =
        F.pmf y * ((r : ℝ) * log 2) - negMulLog (F.pmf y) := by
      rw [ite_eq_right (not_le.mpr (hF y))]
      change F.pmf y * log (F.pmf y / u) = _
      rw [log_div (hF y).ne' hu.ne', hlog, negMulLog]
      ring
    rw [klNats_eq_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, F.sum_one, one_mul]
    rfl
  have hpearson : shellChiSq F U U =
      ∑ y, (gaussianMimoOutputMass H μ y - u) ^ 2 * (2 : ℝ) ^ r := by
    unfold shellChiSq
    refine Finset.sum_congr rfl fun y _ => ?_
    change u * ((F.pmf y / u - u / u) ^ 2 / (u / u)) = (F.pmf y - u) ^ 2 * (2 : ℝ) ^ r
    rw [div_self hu.ne', div_one, show (2 : ℝ) ^ r = u⁻¹ by simp [u]]
    field_simp [hu.ne']
  rw [← hdef, ← hpearson]
  exact kl_le_shellChiSq F U U (fun _ => hu) (fun _ => hu)

/-- The uniform-output entropy loss of an antipodal trial is fourth order in its radius. -/
theorem gaussianSignOutputDeficit_antipodal_isBigO (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (fun s => gaussianSignOutputDeficit H (gaussianAntipodalInput (s • x)))
      =O[𝓝 0] (fun s : ℝ => s ^ 4) := by
  let u := ((2 : ℝ) ^ r)⁻¹
  let p := fun s : ℝ => gaussianMimoOutputMass H (gaussianAntipodalInput (s • x))
  have hs (y : Fin r → Bool) : (fun s => (p s y - u) ^ 2 * (2 : ℝ) ^ r)
      =O[𝓝 0] (fun s : ℝ => s ^ 4) := by
    refine (((gaussianMimoOutputMass_antipodal_quadratic H x y).pow 2).const_mul_left
      ((2 : ℝ) ^ r)).congr (fun s => ?_) (fun s => ?_)
    · exact mul_comm _ _
    · ring
  have hsum := IsBigO.sum (s := Finset.univ) (fun y _ => hs y)
  refine (IsBigO.of_norm_le fun s => ?_).trans hsum
  have hnon : 0 ≤ gaussianSignOutputDeficit H (gaussianAntipodalInput (s • x)) :=
    sub_nonneg.mpr (gaussianMimoOutputEntropy_le_uniform H _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  simpa only [Finset.sum_apply, p, u] using
    gaussianSignOutputDeficit_le_pearson H (gaussianAntipodalInput (s • x))

theorem gaussianMimoInformation_eq_amplitude_sub_deficit (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    gaussianMimoInformation H μ = (∫ x, gaussianSignAmplitude H x ∂μ.toMeasure) -
      gaussianSignOutputDeficit H μ := by
  simp only [gaussianMimoInformation, gaussianSignAmplitude_eq_entropy_deficit, gaussianSignOutputDeficit]
  rw [integral_sub (integrable_const _) (conditionalSignEntropy_integrable H μ),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- This input lower-bounds capacity by its amplitude minus its output entropy deficit. -/
theorem gaussianAntipodalInput_capacity_lower (H : Fin r → Fin n → ℝ) {P : ℝ}
    (hP : 0 ≤ P) {x : Fin n → ℝ} (hx : inputPower x ≤ P) :
    gaussianSignAmplitude H x - gaussianSignOutputDeficit H (gaussianAntipodalInput x) ≤
      gaussianMimoCapacity H P := by
  have hint : Integrable inputPower (gaussianAntipodalInput x).toMeasure := by
    unfold gaussianAntipodalInput
    exact atomicInput_integrable _ _ _ _ _
  have hfeas : gaussianAntipodalInput x ∈ powerFeasible n P :=
    (powerFeasible_iff hP _).mpr ⟨hint, (gaussianAntipodalInput_power x).trans_le hx⟩
  have heven : gaussianSignAmplitude H (-x) = gaussianSignAmplitude H x := by
    simp only [gaussianSignAmplitude, rowReadout_neg, gaussianDivergence, neg_neg,
      gaussianPlus_neg, binEntropy_one_sub]
  have hamp : (∫ v, gaussianSignAmplitude H v ∂(gaussianAntipodalInput x).toMeasure) =
      gaussianSignAmplitude H x := by
    unfold gaussianAntipodalInput
    rw [atomicInput_integral, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, heven]
    ring
  have h := gaussianMimoInformation_le_capacity H hP hfeas
  rwa [gaussianMimoInformation_eq_amplitude_sub_deficit, hamp] at h

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianAntipodalInput_power, ``gaussianMimoOutputMass_antipodal,
      ``gaussianMimoInformation_eq_amplitude_sub_deficit, ``gaussianAntipodalInput_capacity_lower, ``gaussianMimoOutputMass_antipodal_radial,
      ``gaussianMimoOutputMass_antipodal_quadratic, ``gaussianSignOutputDeficit_le_pearson,
      ``gaussianSignOutputDeficit_antipodal_isBigO] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
