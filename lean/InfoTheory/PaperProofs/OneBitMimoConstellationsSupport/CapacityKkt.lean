import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityMixtures
import Mathlib.MeasureTheory.Measure.Support

/-! Kuhn–Tucker optimality for the power-constrained Gaussian sign channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

variable {n r : ℕ}

/-- A supporting slope of the finite capacity function on nonnegative budgets. -/
def GaussianPowerSupergradient (H : Fin r → Fin n → ℝ) (P price : ℝ) : Prop :=
  ∀ Q, 0 ≤ Q → gaussianMimoCapacity H Q ≤ gaussianMimoCapacity H P + price * (Q - P)

private theorem integral_inputPower_nonneg (μ : ProbabilityMeasure (Fin n → ℝ)) :
    0 ≤ ∫ x, inputPower x ∂μ.toMeasure :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gaussianMimo_penalized_upper (H : Fin r → Fin n → ℝ) {P price : ℝ}
    (hprice : GaussianPowerSupergradient H P price) (ν : ProbabilityMeasure (Fin n → ℝ))
    (hν : Integrable inputPower ν.toMeasure) :
    gaussianMimoInformation H ν - price * (∫ x, inputPower x ∂ν.toMeasure) ≤ gaussianMimoCapacity H P - price * P := by
  let Q := ∫ x, inputPower x ∂ν.toMeasure
  have hQ : 0 ≤ Q := integral_inputPower_nonneg ν
  have hfeas : ν ∈ powerFeasible n Q := (powerFeasible_iff hQ ν).mpr ⟨hν, le_rfl⟩
  have hI := gaussianMimoInformation_le_capacity H hQ hfeas
  change gaussianMimoInformation H ν - price * Q ≤ _
  linarith only [hI, hprice Q hQ]

/-- Every capacity-achieving law maximizes penalized information and satisfies complementary slackness. -/
theorem gaussianMimo_penalized_optimal (H : Fin r → Fin n → ℝ) {P price : ℝ}
    (hP : 0 ≤ P) (hprice₀ : 0 ≤ price) (hprice : GaussianPowerSupergradient H P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation H μ = gaussianMimoCapacity H P) :
    price * (P - ∫ x, inputPower x ∂μ.toMeasure) = 0 ∧
      ∀ ν : ProbabilityMeasure (Fin n → ℝ), Integrable inputPower ν.toMeasure →
        gaussianMimoInformation H ν - price * (∫ x, inputPower x ∂ν.toMeasure) ≤
          gaussianMimoInformation H μ - price * (∫ x, inputPower x ∂μ.toMeasure) := by
  obtain ⟨hint, hpow⟩ := (powerFeasible_iff hP μ).mp hμ
  let Q := ∫ x, inputPower x ∂μ.toMeasure
  have hle := gaussianMimo_penalized_upper H hprice μ hint
  have hslack : price * (P - Q) = 0 := by
    apply le_antisymm _ (mul_nonneg hprice₀ (sub_nonneg.mpr hpow))
    nlinarith only [hle, hCμ]
  refine ⟨hslack, fun ν hν => (gaussianMimo_penalized_upper H hprice ν hν).trans ?_⟩
  nlinarith only [hslack, hCμ]

private noncomputable def pointInput (x : Fin n → ℝ) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨Measure.dirac x, inferInstance⟩

private theorem integral_pointInput (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ∫ y, f y ∂(pointInput x).toMeasure = f x := integral_dirac f x

private theorem integrable_pointInput (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Integrable f (pointInput x).toMeasure := integrable_dirac (by simp)

/-- KL divergence in nats from a conditional sign law to the averaged output law. -/
noncomputable def gaussianMimoConditionalKl (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ y : Fin r → Bool, gaussianMimoMass H x y *
    log (gaussianMimoMass H x y / gaussianMimoOutputMass H μ y)

private theorem entropy_affine_deriv (p q : ℝ) (hp : 0 < p) :
    HasDerivAt (fun θ : ℝ => negMulLog ((1 - θ) * p + θ * q))
      ((-log p - 1) * (q - p)) 0 := by
  let line := fun θ : ℝ => p + θ * (q - p)
  have hline : HasDerivAt line (q - p) 0 := by
    simpa only [line, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (q - p)).const_add p
  have hline₀ : line 0 = p := by simp [line]
  have hd : HasDerivAt negMulLog (-log p - 1) (line 0) := by
    rw [hline₀]
    exact hasDerivAt_negMulLog hp.ne'
  have he : (fun θ : ℝ => negMulLog ((1 - θ) * p + θ * q)) = negMulLog ∘ line := by
    ext θ
    change negMulLog ((1 - θ) * p + θ * q) = negMulLog (p + θ * (q - p))
    congr 1
    ring
  rw [he]
  exact hd.comp 0 hline

private noncomputable def penalizedLine (H : Fin r → Fin n → ℝ) (price : ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  (∑ y, negMulLog ((1 - θ) * gaussianMimoOutputMass H μ y + θ * gaussianMimoMass H x y)) -
    ((1 - θ) * (∫ v, conditionalSignEntropy H v ∂μ.toMeasure) + θ * conditionalSignEntropy H x) -
    price * ((1 - θ) * (∫ v, inputPower v ∂μ.toMeasure) + θ * inputPower x)

private theorem penalizedLine_of_mem (H : Fin r → Fin n → ℝ) (price : ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (hμ : Integrable inputPower μ.toMeasure)
    (x : Fin n → ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    let ν := inputMixture (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ) μ (pointInput x)
    penalizedLine H price μ x θ = gaussianMimoInformation H ν - price * (∫ v, inputPower v ∂ν.toMeasure) := by
  dsimp only
  unfold penalizedLine gaussianMimoInformation
  simp_rw [gaussianMimoOutputMass_mixture, gaussianMimoOutputMass, integral_pointInput]
  rw [integral_inputMixture _ _ _ _ _ (conditionalSignEntropy_integrable H μ)
    (conditionalSignEntropy_integrable H (pointInput x)),
    integral_inputMixture _ _ _ _ _ hμ (integrable_pointInput inputPower x),
    integral_pointInput, integral_pointInput]

private theorem linearBlend_deriv (p q : ℝ) :
    HasDerivAt (fun θ : ℝ => (1 - θ) * p + θ * q) (q - p) 0 := by
  convert (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const p).add
    ((hasDerivAt_id (0 : ℝ)).mul_const q) using 1 <;> first | rfl | ring

private theorem penalizedLine_hasDerivAt (H : Fin r → Fin n → ℝ) (price : ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (x : Fin n → ℝ) :
    HasDerivAt (penalizedLine H price μ x)
      ((∑ y, (-log (gaussianMimoOutputMass H μ y) - 1) *
        (gaussianMimoMass H x y - gaussianMimoOutputMass H μ y)) -
        (conditionalSignEntropy H x - ∫ v, conditionalSignEntropy H v ∂μ.toMeasure) -
        price * (inputPower x - ∫ v, inputPower v ∂μ.toMeasure)) 0 := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    entropy_affine_deriv (gaussianMimoOutputMass H μ y) (gaussianMimoMass H x y)
      (gaussianMimoOutputMass_pos H μ y)
  exact (hs.sub (linearBlend_deriv _ _)).sub ((linearBlend_deriv _ _).const_mul price)

private theorem right_derivative_nonpos_of_max {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hmax : ∀ θ ∈ Icc (0 : ℝ) 1, f θ ≤ f 0) : d ≤ 0 := by
  have hlim := hd.tendsto_slope_zero.mono_left (nhdsWithin_mono _ (fun t ht =>
    show t ∉ ({0} : Set ℝ) from fun he => (ne_of_gt (mem_Ioi.mp ht)) (mem_singleton_iff.mp he)))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with θ hθ
  simpa only [zero_add, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hθ.1.le) (sub_nonpos.mpr (hmax θ ⟨hθ.1.le, hθ.2.le⟩))

private theorem conditionalKl_eq_cross (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (x : Fin n → ℝ) :
    gaussianMimoConditionalKl H μ x = -conditionalSignEntropy H x -
      ∑ y, gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y) := by
  unfold gaussianMimoConditionalKl conditionalSignEntropy
  have hlog y : log (gaussianMimoMass H x y / gaussianMimoOutputMass H μ y) =
      log (gaussianMimoMass H x y) - log (gaussianMimoOutputMass H μ y) :=
    log_div (gaussianMimoMass_pos H x y).ne' (gaussianMimoOutputMass_pos H μ y).ne'
  simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, negMulLog, neg_mul, neg_neg]

private theorem output_entropy_derivative_eq (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (x : Fin n → ℝ) :
    (∑ y, (-log (gaussianMimoOutputMass H μ y) - 1) *
      (gaussianMimoMass H x y - gaussianMimoOutputMass H μ y)) =
      -(∑ y, gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y)) -
        ∑ y, negMulLog (gaussianMimoOutputMass H μ y) := by
  let p := gaussianMimoOutputMass H μ
  let q := gaussianMimoMass H x
  have hterm y : (-log (p y) - 1) * (q y - p y) =
      (-(q y * log (p y)) - negMulLog (p y)) - q y + p y := by
    unfold negMulLog
    ring
  change (∑ y, (-log (p y) - 1) * (q y - p y)) = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [gaussianMimoMass_sum H x, gaussianMimoOutputMass_sum H μ]
  ring

/-- The Kuhn–Tucker upper bound holds at every Gaussian channel input. -/
theorem gaussianMimo_kkt_upper (H : Fin r → Fin n → ℝ) {P price : ℝ} (hP : 0 ≤ P)
    (hprice₀ : 0 ≤ price) (hprice : GaussianPowerSupergradient H P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation H μ = gaussianMimoCapacity H P) (x : Fin n → ℝ) :
    gaussianMimoConditionalKl H μ x - price * inputPower x ≤ gaussianMimoCapacity H P - price * P := by
  obtain ⟨hint, _⟩ := (powerFeasible_iff hP μ).mp hμ
  obtain ⟨hslack, hopt⟩ := gaussianMimo_penalized_optimal H hP hprice₀ hprice hμ hCμ
  have hmax θ (hθ : θ ∈ Icc (0 : ℝ) 1) : penalizedLine H price μ x θ ≤ penalizedLine H price μ x 0 := by
    let ν := inputMixture (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ) μ (pointInput x)
    have hδ : Integrable inputPower (pointInput x).toMeasure := integrable_pointInput inputPower x
    have hν : Integrable inputPower ν.toMeasure :=
      (hint.smul_measure ENNReal.ofReal_ne_top).add_measure (hδ.smul_measure ENNReal.ofReal_ne_top)
    rw [penalizedLine_of_mem H price μ hint x hθ]
    simpa only [penalizedLine, sub_zero, one_mul, zero_mul, add_zero, gaussianMimoInformation] using hopt ν hν
  have hd := right_derivative_nonpos_of_max (penalizedLine_hasDerivAt H price μ x) hmax
  rw [output_entropy_derivative_eq] at hd
  unfold gaussianMimoInformation at hCμ
  rw [conditionalKl_eq_cross]
  nlinarith only [hd, hslack, hCμ]

private theorem gaussianMimoConditionalKl_integrable (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) : Integrable (gaussianMimoConditionalKl H μ) μ.toMeasure := by
  simp_rw [show gaussianMimoConditionalKl H μ = _ from funext (conditionalKl_eq_cross H μ)]
  exact (conditionalSignEntropy_integrable H μ).neg.sub
    (integrable_finsetSum _ (fun y _ => (gaussianMimoMass_integrable H μ y).mul_const _))

private theorem gaussianMimoConditionalKl_average (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    ∫ x, gaussianMimoConditionalKl H μ x ∂μ.toMeasure = gaussianMimoInformation H μ := by
  simp_rw [conditionalKl_eq_cross]
  have hcross : Integrable (fun x => ∑ y, gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y))
      μ.toMeasure := integrable_finsetSum Finset.univ (fun y _ =>
        (gaussianMimoMass_integrable H μ y).mul_const (log (gaussianMimoOutputMass H μ y)))
  have hsub := integral_sub (conditionalSignEntropy_integrable H μ).neg hcross
  simp only [Pi.neg_apply] at hsub
  rw [hsub, integral_neg, integral_finsetSum Finset.univ
    (fun y _ => (gaussianMimoMass_integrable H μ y).mul_const (log (gaussianMimoOutputMass H μ y)))]
  simp_rw [integral_mul_const]
  change -(∫ x, conditionalSignEntropy H x ∂μ.toMeasure) -
    (∑ y, gaussianMimoOutputMass H μ y * log (gaussianMimoOutputMass H μ y)) = _
  unfold gaussianMimoInformation
  simp_rw [negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The Kuhn–Tucker upper bound is attained throughout the support of an optimal input law. -/
theorem gaussianMimo_kkt_support (H : Fin r → Fin n → ℝ) {P price : ℝ} (hP : 0 ≤ P)
    (hprice₀ : 0 ≤ price) (hprice : GaussianPowerSupergradient H P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation H μ = gaussianMimoCapacity H P) {x : Fin n → ℝ}
    (hx : x ∈ μ.toMeasure.support) :
    gaussianMimoConditionalKl H μ x - price * inputPower x = gaussianMimoCapacity H P - price * P := by
  obtain ⟨hint, _⟩ := (powerFeasible_iff hP μ).mp hμ
  let gap := fun v => (gaussianMimoCapacity H P - price * P) -
    (gaussianMimoConditionalKl H μ v - price * inputPower v)
  have hnon : ∀ v, 0 ≤ gap v := fun v => sub_nonneg.mpr (gaussianMimo_kkt_upper H hP hprice₀ hprice hμ hCμ v)
  have hp : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
  have hkl : Continuous (gaussianMimoConditionalKl H μ) := by
    simp_rw [show gaussianMimoConditionalKl H μ = _ from funext (conditionalKl_eq_cross H μ)]
    exact (continuous_conditionalSignEntropy H).neg.sub
      (continuous_finsetSum _ fun y _ => (continuous_gaussianMimoMass H y).mul_const _)
  have hc : Continuous gap := continuous_const.sub (hkl.sub (continuous_const.mul hp))
  have hpay := (gaussianMimoConditionalKl_integrable H μ).sub (hint.const_mul price)
  have hgap : Integrable gap μ.toMeasure := (integrable_const _).sub hpay
  have hzero : ∫ v, gap v ∂μ.toMeasure = 0 := by
    dsimp [gap]
    have he := integral_sub (f := fun _ : Fin n → ℝ => gaussianMimoCapacity H P - price * P)
      (g := fun v => gaussianMimoConditionalKl H μ v - price * inputPower v)
      (integrable_const _) hpay
    have hepay := integral_sub (f := gaussianMimoConditionalKl H μ) (g := fun v => price * inputPower v)
      (gaussianMimoConditionalKl_integrable H μ) (hint.const_mul price)
    rw [he, hepay,
      integral_const_mul, gaussianMimoConditionalKl_average, hCμ]
    simp only [integral_const, probReal_univ, one_smul]
    have hslack := (gaussianMimo_penalized_optimal H hP hprice₀ hprice hμ hCμ).1
    linarith only [hslack]
  have ha := (integral_eq_zero_iff_of_nonneg hnon hgap).mp hzero
  have hg : gap x = 0 := μ.toMeasure.support_subset_of_isClosed (isClosed_eq hc continuous_const) ha hx
  exact (sub_eq_zero.mp hg).symm

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimo_penalized_optimal, ``gaussianMimo_kkt_upper, ``gaussianMimo_kkt_support] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
