import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.SmallMagnitudeTails

open MeasureTheory ProbabilityTheory InnerProductSpace Module Set
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Half the squared radius of a raw isotropic complex Gaussian has unit-rate exponential law. -/
theorem stdGaussian_complex_half_energy_law :
    (stdGaussian ℂ).map (fun z => ‖z‖ ^ 2 / 2) = expMeasure 1 := by
  have hs := stdGaussian_map_norm_sq (E := ℂ) (by simp [Complex.finrank_real_complex])
  rw [Complex.finrank_real_complex] at hs
  norm_num at hs
  have hdiv : (fun z : ℂ => ‖z‖ ^ 2 / 2) = ((fun q : ℝ => (1 / 2) * q) ∘ fun z : ℂ => ‖z‖ ^ 2) := by
    funext z
    change ‖z‖ ^ 2 / 2 = (1 / 2) * ‖z‖ ^ 2
    ring
  rw [hdiv, ← Measure.map_map (by fun_prop) (by fun_prop), hs,
    gammaMeasure_map_pos_mul one_pos (by norm_num) (by norm_num)]
  norm_num [expMeasure]

/-- Conditional on a fixed nonzero signal, the normalized squared magnitude of a circular design row
    is an exponential with rate equal to the dimension divided by the squared signal norm. -/
theorem complex_normalized_row_energy_law {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℂ (Fin d)} (hx : x ≠ 0) :
    let E := EuclideanSpace ℂ (Fin d)
    let Q (a : E) := ‖(Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ⟪a, x⟫_ℂ)‖ ^ 2
    (stdGaussian E).map Q = expMeasure ((d : ℝ) / ‖x‖ ^ 2) := by
  intro E Q
  let v := (‖x‖ : ℂ)⁻¹ • x
  let scaleSq := ‖x‖ ^ 2 / d
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hσ : 0 < scaleSq := by dsimp [scaleSq]; positivity
  have hdR : 0 < Real.sqrt d := by positivity
  have hsd : (Real.sqrt d)^2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
  let F (a : E) := ⟪v, a⟫_ℂ
  let G (z : ℂ) := ‖z‖ ^ 2 / 2
  let H (r : ℝ) := scaleSq * r
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hH : Measurable H := by dsimp [H]; fun_prop
  have hIP (a : E) : ‖⟪a, x⟫_ℂ‖ = ‖x‖ * ‖F a‖ := by
    change ‖⟪a, x⟫_ℂ‖ = ‖x‖ * ‖⟪(‖x‖ : ℂ)⁻¹ • x, a⟫_ℂ‖
    rw [← inner_conj_symm a x, Complex.norm_conj, inner_smul_left, norm_mul, RCLike.norm_conj,
      norm_inv, Complex.norm_of_nonneg hn.le, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have heq : Q = H ∘ G ∘ F := by
    funext a
    change ‖(Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ⟪a, x⟫_ℂ)‖ ^ 2 =
      (‖x‖ ^ 2 / d) * (‖F a‖ ^ 2 / 2)
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_of_nonneg hdR.le,
      Complex.norm_of_nonneg (by positivity), hIP, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      hsd, Real.sq_sqrt (by norm_num)]
    ring
  rw [heq, ← Measure.map_map hH (hG.comp hF), ← Measure.map_map hG hF,
    stdGaussian_map_complex_inner_unit hv, stdGaussian_complex_half_energy_law, expMeasure,
    gammaMeasure_map_pos_mul one_pos one_pos hσ]
  congr 1
  dsimp [scaleSq]
  field_simp

/-- All normalized squared magnitudes have the independent exponential law for a fixed signal. -/
theorem complex_normalized_energy_vector_law {m d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℂ (Fin d)} (hx : x ≠ 0) :
    let E := EuclideanSpace ℂ (Fin d)
    let z (a : Fin m → E) := (Real.sqrt d : ℂ)⁻¹ • complexSensingMap a x
    (Measure.pi (fun _ : Fin m => stdGaussian E)).map (fun a j => ‖z a j‖ ^ 2) =
      Measure.pi (fun _ : Fin m => expMeasure ((d : ℝ) / ‖x‖ ^ 2)) := by
  intro E z
  let Q (a : E) := ‖(Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ⟪a, x⟫_ℂ)‖ ^ 2
  have hQ : Measurable Q := by dsimp [Q]; fun_prop
  change (Measure.pi fun _ : Fin m => stdGaussian E).map (fun a j => Q (a j)) = _
  rw [Measure.pi_map_pi (fun _ => hQ.aemeasurable)]
  exact congrArg Measure.pi (funext fun _ : Fin m => complex_normalized_row_energy_law hd hx)

/-- The inverse-magnitude constant used in the circular typicality bound is below two. -/
theorem sqrt_two_mul_Gamma_three_quarters_lt_two :
    Real.sqrt 2 * Real.Gamma (3 / 4) < 2 := by
  have hconv := Real.convexOn_log_Gamma.2
    (show (1 / 2 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, Function.comp_apply, Real.Gamma_one, Real.Gamma_one_half_eq,
    Real.log_one, mul_zero, add_zero, show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * 1 = 3 / 4 by norm_num] at hconv
  have hpi : Real.sqrt Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hpiLog := Real.log_lt_log (Real.sqrt_pos.mpr Real.pi_pos) hpi
  have hlog := (Real.log_lt_log_iff (Real.Gamma_pos_of_pos (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))).mp
    (show Real.log (Real.Gamma (3 / 4)) < Real.log (Real.sqrt 2) by
      rw [Real.log_sqrt (by norm_num)]
      linarith)
  exact (mul_lt_mul_of_pos_left hlog (Real.sqrt_pos.mpr (by norm_num))).trans_eq (by
    rw [← sq, Real.sq_sqrt (by norm_num)])

/-- A rate at most two gives the uniform inverse quarter-moment bound needed for typicality. -/
theorem expMeasure_inverse_quarter_moment_le_two {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(1 / 4) : ℝ)) ∂(expMeasure r) ≤ 2 := by
  rw [expMeasure, lintegral_rpow_neg_gammaMeasure one_pos hr (by norm_num : 1 / 4 < (1 : ℝ))]
  rw [Real.Gamma_one, div_one, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
  have hrpow : r ^ (1 / 4 : ℝ) ≤ Real.sqrt 2 := by
    refine (Real.rpow_le_rpow hr.le hr₂ (by norm_num)).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have H := (mul_le_mul_of_nonneg_right hrpow (Real.Gamma_pos_of_pos (by norm_num)).le).trans
    sqrt_two_mul_Gamma_three_quarters_lt_two.le
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal H

/-- Multiplying the independent inverse magnitude factors multiplies their moments. -/
theorem expMeasure_product_inverse_quarter_moment_le {m : ℕ} {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    ∫⁻ t : Fin m → ℝ, ∏ j, ENNReal.ofReal (t j ^ (-(1 / 4) : ℝ))
      ∂(Measure.pi (fun _ : Fin m => expMeasure r)) ≤ 2 ^ m := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [lintegral_pi_prod_fin (fun _ => expMeasure r)
    (fun _ t => ENNReal.ofReal (t ^ (-(1 / 4) : ℝ))) (fun _ => (by fun_prop))]
  calc
    _ ≤ ∏ _j : Fin m, (2 : ℝ≥0∞) := Finset.prod_le_prod fun j _ => expMeasure_inverse_quarter_moment_le_two hr hr₂
    _ = _ := by simp

/-- Product exponential moment for independent exponential energies. -/
theorem expMeasure_sum_mgf {m : ℕ} {r lam : ℝ} (hr : 0 < r) (hlam : lam < r) :
    ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (Real.exp (lam * ∑ j, y j))
      ∂(Measure.pi (fun _ : Fin m => expMeasure r)) =
        ENNReal.ofReal ((1 - lam / r) ^ (-(1 : ℝ))) ^ m := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hprod (y : Fin m → ℝ) : ENNReal.ofReal (Real.exp (lam * ∑ j, y j)) =
      ∏ j, ENNReal.ofReal (Real.exp (lam * y j)) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  simp_rw [hprod]
  rw [lintegral_pi_prod_fin (fun _ => expMeasure r) (fun _ t => ENNReal.ofReal (Real.exp (lam * t)))
    (fun _ => by fun_prop)]
  have HM : (∫⁻ t, ENNReal.ofReal (Real.exp (lam * t)) ∂expMeasure r) =
      ENNReal.ofReal ((1 - lam / r) ^ (-(1 : ℝ))) := lintegral_exp_mul_gammaMeasure one_pos hr hlam
  simp only [HM, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exponential Markov bound written for a measurable event and a pointwise threshold. -/
private theorem measure_event_le_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ}
    {s : ℝ} (hs : ∀ x ∈ S, s ≤ f x) {B : ℝ≥0∞}
    (hB : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ B) :
    μ S ≤ ENNReal.ofReal (Real.exp (-s)) * B := by
  have h := calc
    ENNReal.ofReal (Real.exp s) * μ S = ∫⁻ _ in S, ENNReal.ofReal (Real.exp s) ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
      exact setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hs x hx))
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ B := hB
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ENNReal.ofReal (Real.exp (-s)) from bot_le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul] at h'
  exact h'

/-- The upper sum event is exponentially small for exponential rates at least one half. -/
theorem expMeasure_sum_upper_tail {m : ℕ} {r : ℝ} (hr : 1 / 2 ≤ r) :
    let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => expMeasure r
    μ {y | 4 * (m : ℝ) < ∑ j, y j} ≤ ENNReal.ofReal (Real.exp (-(m : ℝ))) * 2 ^ m := by
  intro μ
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hlam : (1 / 4 : ℝ) < r := lt_of_lt_of_le (by norm_num) hr
  let S := {y : Fin m → ℝ | 4 * (m : ℝ) < ∑ j, y j}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  let f (y : Fin m → ℝ) := (1 / 4 : ℝ) * ∑ j, y j
  have hcomp (y : Fin m → ℝ) (hy : y ∈ S) : (m : ℝ) ≤ f y := by
    change 4 * (m : ℝ) < ∑ j, y j at hy
    dsimp [f]
    linarith
  have hM := expMeasure_sum_mgf (m := m) hr' hlam
  have hbase : (1 - (1 / 4 : ℝ) / r) ^ (-(1 : ℝ)) ≤ 2 := by
    have hdiv : (1 / 4 : ℝ) / r ≤ 1 / 2 := by apply (div_le_iff₀ hr').mpr; linarith
    have hmid : (1 / 2 : ℝ) ≤ 1 - (1 / 4 : ℝ) / r := by linarith
    have hmid' : 0 < 1 - (1 / 4 : ℝ) / r := lt_of_lt_of_le (by norm_num) hmid
    rw [Real.rpow_neg hmid'.le, Real.rpow_one]
    have hi := (inv_le_inv₀ hmid' (by norm_num : (0 : ℝ) < 1 / 2)).mpr hmid
    norm_num at hi
    exact hi
  have hbound : (∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂μ) ≤ 2 ^ m := by
    change (∫⁻ y : Fin m → ℝ, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ∑ j, y j))
        ∂(Measure.pi (fun _ => expMeasure r))) ≤ _
    rw [hM]
    exact pow_le_pow_left' (by simpa using ENNReal.ofReal_le_ofReal hbase) _
  exact measure_event_le_exponential_moment μ hS hcomp hbound

/-- The lower sum event is exponentially small for positive exponential rates at most two. -/
theorem expMeasure_sum_lower_tail {m : ℕ} {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => expMeasure r
    μ {y | ∑ j, y j < (m : ℝ) / 16} ≤ ENNReal.ofReal (Real.exp ((m : ℝ) / 16)) *
      ENNReal.ofReal (2 / 3 : ℝ) ^ m := by
  intro μ
  let S := {y : Fin m → ℝ | ∑ j, y j < (m : ℝ) / 16}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  let f (y : Fin m → ℝ) := (-1 : ℝ) * ∑ j, y j
  have hcomp (y : Fin m → ℝ) (hy : y ∈ S) : -((m : ℝ) / 16) ≤ f y := by
    change ∑ j, y j < (m : ℝ) / 16 at hy
    dsimp [f]
    linarith
  have hlam : (-1 : ℝ) < r := lt_trans (by norm_num) hr
  have hM := expMeasure_sum_mgf (m := m) hr hlam
  have hbase : (1 - (-1 : ℝ) / r) ^ (-(1 : ℝ)) ≤ 2 / 3 := by
    have hdiv : (1 / 2 : ℝ) ≤ 1 / r := by apply (le_div_iff₀ hr).mpr; linarith
    have hmid : (3 / 2 : ℝ) ≤ 1 - (-1 : ℝ) / r := by rw [neg_div]; linarith
    have hmid' : 0 < 1 - (-1 : ℝ) / r := lt_of_lt_of_le (by norm_num) hmid
    rw [Real.rpow_neg hmid'.le, Real.rpow_one]
    have hi := (inv_le_inv₀ hmid' (by norm_num : (0 : ℝ) < 3 / 2)).mpr hmid
    norm_num at hi
    exact hi
  have hbound : (∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂μ) ≤ ENNReal.ofReal (2 / 3 : ℝ) ^ m := by
    change (∫⁻ y : Fin m → ℝ, ENNReal.ofReal (Real.exp ((-1 : ℝ) * ∑ j, y j))
        ∂(Measure.pi (fun _ => expMeasure r))) ≤ _
    rw [hM]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hbase) _
  have H := measure_event_le_exponential_moment μ hS hcomp hbound
  simpa only [neg_neg] using H

/-- The exponential CDF is bounded by `r t` on the nonnegative axis. -/
theorem expMeasure_small_energy_bound {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Iic t) ≤ ENNReal.ofReal (r * t) := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  change ∫⁻ x in Iic t, exponentialPDF r x ≤ _
  rw [lintegral_exponentialPDF_eq_antiDeriv hr, ite_eq_left ht]
  apply ENNReal.ofReal_le_ofReal
  linarith [Real.add_one_le_exp (-(r * t))]

/-- For positive independent energies the small product event has an exponential bound
    throughout the typical rate range. -/
theorem expMeasure_product_lower_tail {m : ℕ} {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => expMeasure r
    μ {y | (∀ j, 0 < y j) ∧ ∏ j, y j < Real.exp (-8 * m)} ≤
      ENNReal.ofReal (Real.exp (-2 * m)) * 2 ^ m := by
  intro μ
  let S := {y : Fin m → ℝ | (∀ j, 0 < y j) ∧ ∏ j, y j < Real.exp (-8 * m)}
  let F (y : Fin m → ℝ) := ∏ j, ENNReal.ofReal (y j ^ (-(1 / 4 : ℝ)))
  have hA : MeasurableSet {y : Fin m → ℝ | ∀ j, 0 < y j} := by
    rw [show {y : Fin m → ℝ | ∀ j, 0 < y j} = ⋂ j : Fin m, {y | 0 < y j} by ext y; simp]
    exact MeasurableSet.iInter (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  have hProd : Measurable (fun y : Fin m → ℝ => ∏ j, y j) := by fun_prop
  have hS : MeasurableSet S := hA.inter (measurableSet_lt hProd measurable_const)
  have hcomp (y : Fin m → ℝ) (hy : y ∈ S) : ENNReal.ofReal (Real.exp (2 * m)) ≤ F y := by
    have hprod : 0 < ∏ j, y j := Finset.prod_pos (fun j _ => hy.1 j)
    have hmono := Real.rpow_lt_rpow_of_neg hprod hy.2 (by norm_num : -(1 / 4 : ℝ) < 0)
    have hbase : Real.exp (-8 * m) ^ (-(1 / 4 : ℝ)) = Real.exp (2 * m) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [hbase, finset_prod_rpow_nonneg Finset.univ (fun j => y j) (fun j _ => (hy.1 j).le)] at hmono
    exact (ENNReal.ofReal_le_ofReal hmono.le).trans_eq
      (ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.rpow_nonneg (hy.1 j).le _))
  have H := calc
    ENNReal.ofReal (Real.exp (2 * m)) * μ S = ∫⁻ _ in S, ENNReal.ofReal (Real.exp (2 * m)) ∂μ := by
      rw [setLIntegral_const]
    _ ≤ ∫⁻ y in S, F y ∂μ := setLIntegral_mono' hS hcomp
    _ ≤ ∫⁻ y, F y ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ 2 ^ m := expMeasure_product_inverse_quarter_moment_le hr hr₂
  have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ ENNReal.ofReal (Real.exp (-2 * m)) from bot_le)
  have hExp : (-2 : ℝ) * m + 2 * m = 0 := by ring
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hExp,
    Real.exp_zero, ENNReal.ofReal_one, one_mul] at H'
  exact H'

/-- The events that violate the energy requirements in the complex typicality condition. -/
def badNormalizedEnergies {m : ℕ} (y : Fin m → ℝ) : Prop :=
  (∃ j, y j < ((m : ℝ)^4)⁻¹) ∨
    (∑ j, y j) < (m : ℝ) / 16 ∨
      4 * (m : ℝ) < (∑ j, y j) ∨
        (∏ j, y j) < Real.exp (-8 * m)

/-- Squared normalized energies encode the paper's magnitude conditions exactly. -/
theorem badNormalizedEnergies_sq_iff {m : ℕ} (v : Fin m → ℝ) (hv : ∀ j, 0 ≤ v j) :
    badNormalizedEnergies (fun j => v j ^ 2) ↔
      (∃ j, v j < ((m : ℝ)^2)⁻¹) ∨
        (∑ j, v j ^ 2) < (m : ℝ) / 16 ∨
          4 * (m : ℝ) < (∑ j, v j ^ 2) ∨
            (∏ j, v j) < Real.exp (-4 * m) := by
  have hmin : (((m : ℝ)^2)⁻¹)^2 = ((m : ℝ)^4)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hprod : Real.exp (-4 * m) ^ 2 = Real.exp (-8 * m) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold badNormalizedEnergies
  refine or_congr ?_ (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  · refine exists_congr (fun j => ?_)
    rw [← hmin, sq_lt_sq₀ (hv j) (by positivity)]
  · rw [Finset.prod_pow, ← hprod, sq_lt_sq₀ (Finset.prod_nonneg fun j _ => hv j) (Real.exp_pos _).le]

theorem measurableSet_badNormalizedEnergies {m : ℕ} :
    MeasurableSet {y : Fin m → ℝ | badNormalizedEnergies y} := by
  let A (j : Fin m) := {y : Fin m → ℝ | y j < ((m : ℝ)^4)⁻¹}
  have hA (j : Fin m) : MeasurableSet (A j) := measurableSet_lt (measurable_pi_apply j) measurable_const
  let B := {y : Fin m → ℝ | (∑ j, y j) < (m : ℝ) / 16}
  let C := {y : Fin m → ℝ | 4 * (m : ℝ) < ∑ j, y j}
  let D := {y : Fin m → ℝ | (∏ j, y j) < Real.exp (-8 * m)}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hC : MeasurableSet C := measurableSet_lt measurable_const (by fun_prop)
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have heq : {y : Fin m → ℝ | badNormalizedEnergies y} = (⋃ j, A j) ∪ (B ∪ (C ∪ D)) := by
    ext y
    simp [badNormalizedEnergies, A, B, C, D]
  rw [heq]
  exact (MeasurableSet.iUnion hA).union (hB.union (hC.union hD))

/-- The normalized complex energy failures have an explicit uniform probability bound for typical rates. -/
theorem expMeasure_badNormalizedEnergies_tail {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 2) :
    let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => expMeasure r
    μ {y | badNormalizedEnergies y} ≤
      (m : ℝ≥0∞) * ENNReal.ofReal (2 * ((m : ℝ)^4)⁻¹) +
        (ENNReal.ofReal (Real.exp ((m : ℝ) / 16)) * ENNReal.ofReal (2 / 3 : ℝ) ^ m +
          (ENNReal.ofReal (Real.exp (-(m : ℝ))) * 2 ^ m + ENNReal.ofReal (Real.exp (-2 * m)) * 2 ^ m)) := by
  intro μ
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hr₀
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let A (j : Fin m) := {y : Fin m → ℝ | y j < ((m : ℝ)^4)⁻¹}
  have hA (j : Fin m) : μ (A j) ≤ ENNReal.ofReal (2 * ((m : ℝ)^4)⁻¹) := by
    let a := ((m : ℝ)^4)⁻¹
    change μ ((Function.eval j : (Fin m → ℝ) → ℝ) ⁻¹' Iio a) ≤ _
    have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Iio, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    exact ((measure_mono Iio_subset_Iic_self).trans (expMeasure_small_energy_bound hr (by positivity))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hr₁ (by positivity)))
  have hAs : μ (⋃ j, A j) ≤ (m : ℝ≥0∞) * ENNReal.ofReal (2 * ((m : ℝ)^4)⁻¹) := by
    refine (measure_iUnion_le A).trans ((tsum_le_tsum hA).trans_eq ?_)
    simp [tsum_fintype, nsmul_eq_mul]
  let B := {y : Fin m → ℝ | (∑ j, y j) < (m : ℝ) / 16}
  let C := {y : Fin m → ℝ | 4 * (m : ℝ) < ∑ j, y j}
  let D := {y : Fin m → ℝ | (∀ j, 0 < y j) ∧ (∏ j, y j) < Real.exp (-8 * m)}
  have hsub : {y : Fin m → ℝ | badNormalizedEnergies y} ⊆ (⋃ j, A j) ∪ (B ∪ (C ∪ D)) := by
    intro y hy
    change badNormalizedEnergies y at hy
    by_cases hh : y ∈ ⋃ j, A j
    · exact Or.inl hh
    · refine Or.inr ?_
      rcases hy with hy₁ | hy₂ | hy₃ | hy₄
      · exact (hh (Set.mem_iUnion.mpr hy₁)).elim
      · exact Or.inl hy₂
      · exact Or.inr (Or.inl hy₃)
      · refine Or.inr (Or.inr ⟨fun j => ?_, hy₄⟩)
        have h : ((m : ℝ)^4)⁻¹ ≤ y j := le_of_not_gt (fun hj => hh (Set.mem_iUnion.mpr ⟨j, hj⟩))
        exact lt_of_lt_of_le (by positivity) h
  have hB := expMeasure_sum_lower_tail (m := m) hr hr₁
  have hC := expMeasure_sum_upper_tail (m := m) hr₀
  have hD := expMeasure_product_lower_tail (m := m) hr hr₁
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add hAs ((measure_union_le _ _).trans (add_le_add hB ((measure_union_le _ _).trans (add_le_add hC hD))))

private theorem norm_sq_complex_physical_signal {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖(Real.sqrt 2 : ℂ)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- The raw Gaussian signal scaled to the circular normalization has exponentially concentrated energy. -/
theorem complex_gaussian_signal_typical_tail {d : ℕ} (hd : 1 ≤ d) :
    let E := EuclideanSpace ℂ (Fin d)
    let x (w : E) : E := (Real.sqrt 2 : ℂ)⁻¹ • w
    stdGaussian E {w | ¬((d : ℝ) / 2 ≤ ‖x w‖ ^ 2 ∧ ‖x w‖ ^ 2 ≤ 2 * d)} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) / 8)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ) * (1 - Real.log 2))) := by
  intro E x
  let μ := stdGaussian E
  have hdim : finrank ℝ E = 2 * d := by rw [finrank_real_of_complex]; simp [E]
  have hnorm : μ.map (fun w : E => ‖w‖ ^ 2) = gammaMeasure (((2 * d : ℕ) : ℝ) / 2) (1 / 2) := by
    have H := stdGaussian_map_norm_sq (E := E) (show 1 ≤ finrank ℝ E by omega)
    rw [hdim] at H
    exact H
  have hlo₀ := chiSq_lower_tail_cramer (n := 2 * d) (by omega) (t := 1 / 2) (by norm_num) (by norm_num)
  have hlo := hlo₀.1.trans (ENNReal.ofReal_le_ofReal hlo₀.2)
  have hhi := chiSq_upper_tail_le (n := 2 * d) (by omega) (t := 1) (by norm_num)
  rw [← hnorm, Measure.map_apply (by fun_prop) measurableSet_Iic] at hlo
  rw [← hnorm, Measure.map_apply (by fun_prop) measurableSet_Ici] at hhi
  have hloE : -(((2 * d : ℕ) : ℝ) * (1 / 2 : ℝ)^2 / 4) = -(d : ℝ) / 8 := by push_cast; ring
  have hhiE : -(((2 * d : ℕ) : ℝ) / 2) * (1 - Real.log (1 + 1)) = -(d : ℝ) * (1 - Real.log 2) := by norm_num
  rw [hloE] at hlo
  rw [hhiE] at hhi
  have hsub : {w : E | ¬((d : ℝ) / 2 ≤ ‖x w‖ ^ 2 ∧ ‖x w‖ ^ 2 ≤ 2 * d)} ⊆
      ((fun w : E => ‖w‖ ^ 2) ⁻¹' Iic ((1 - 1 / 2 : ℝ) * ((2 * d : ℕ) : ℝ))) ∪
      ((fun w : E => ‖w‖ ^ 2) ⁻¹' Ici ((1 + 1 : ℝ) * ((2 * d : ℕ) : ℝ))) := by
    intro w hw
    change ¬((d : ℝ) / 2 ≤ ‖(Real.sqrt 2 : ℂ)⁻¹ • w‖ ^ 2 ∧
      ‖(Real.sqrt 2 : ℂ)⁻¹ • w‖ ^ 2 ≤ 2 * d) at hw
    rw [norm_sq_complex_physical_signal] at hw
    by_cases h : (d : ℝ) / 2 ≤ ‖w‖ ^ 2 / 2
    · right
      have h' := lt_of_not_ge (fun h' => hw ⟨h, h'⟩)
      change (1 + 1 : ℝ) * ((2 * d : ℕ) : ℝ) ≤ ‖w‖ ^ 2
      push_cast
      linarith
    · left
      have h' := lt_of_not_ge h
      change ‖w‖ ^ 2 ≤ (1 - 1 / 2 : ℝ) * ((2 * d : ℕ) : ℝ)
      push_cast
      linarith
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hlo hhi))

private theorem complex_normalized_sensing_coordinate {m d : ℕ}
    (a : Fin m → EuclideanSpace ℂ (Fin d)) (x : EuclideanSpace ℂ (Fin d)) (j : Fin m) :
    ((Real.sqrt d : ℂ)⁻¹ • complexSensingMap a x) j =
      (Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ⟪a j, x⟫_ℂ) := rfl

attribute [local irreducible] complexSensingMap

set_option maxHeartbeats 1000000 in
/-- An explicit complex typicality failure bound, using the squared normalized magnitudes. -/
theorem complex_gaussian_typicality_finite_bound {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    let E := EuclideanSpace ℂ (Fin d)
    let μ := stdGaussian E
    let ν : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let x (w : E) : E := (Real.sqrt 2 : ℂ)⁻¹ • w
    let z (q : E × (Fin m → E)) := (Real.sqrt d : ℂ)⁻¹ • complexSensingMap q.2 (x q.1)
    let B := {w : E | ¬((d : ℝ) / 2 ≤ ‖x w‖ ^ 2 ∧ ‖x w‖ ^ 2 ≤ 2 * d)}
    let S := {q : E × (Fin m → E) | badNormalizedEnergies (fun j => ‖z q j‖ ^ 2)}
    (μ.prod ν) (Prod.fst ⁻¹' B ∪ S) ≤
      2 * (ENNReal.ofReal (Real.exp (-(d : ℝ) / 8)) + ENNReal.ofReal (Real.exp (-(d : ℝ) * (1 - Real.log 2)))) +
        ((m : ℝ≥0∞) * ENNReal.ofReal (2 * ((m : ℝ)^4)⁻¹) +
          (ENNReal.ofReal (Real.exp ((m : ℝ) / 16)) * ENNReal.ofReal (2 / 3 : ℝ) ^ m +
            (ENNReal.ofReal (Real.exp (-(m : ℝ))) * 2 ^ m + ENNReal.ofReal (Real.exp (-2 * m)) * 2 ^ m))) := by
  intro E μ ν x z B S
  let R := (m : ℝ≥0∞) * ENNReal.ofReal (2 * ((m : ℝ)^4)⁻¹) +
      (ENNReal.ofReal (Real.exp ((m : ℝ) / 16)) * ENNReal.ofReal (2 / 3 : ℝ) ^ m +
        (ENNReal.ofReal (Real.exp (-(m : ℝ))) * 2 ^ m + ENNReal.ofReal (Real.exp (-2 * m)) * 2 ^ m))
  let F (q : E × (Fin m → E)) (j : Fin m) := ‖z q j‖ ^ 2
  have hXm : Measurable x := by dsimp [x]; fun_prop
  have hXenergy : Measurable (fun w : E => ‖x w‖ ^ 2) := hXm.norm.pow_const 2
  have hF : Measurable F := Measurable.of_eval fun j => by
    have hInner : Measurable (fun q : E × (Fin m → E) => ⟪q.2 j, x q.1⟫_ℂ) :=
      continuous_inner.measurable2 ((measurable_pi_apply j).comp measurable_snd)
        (hXm.comp measurable_fst)
    have heq (q : E × (Fin m → E)) : z q j =
        (Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ⟪q.2 j, x q.1⟫_ℂ) :=
      complex_normalized_sensing_coordinate q.2 (x q.1) j
    change Measurable (fun q : E × (Fin m → E) => ‖z q j‖ ^ 2)
    simp_rw [heq]
    exact ((hInner.const_mul _).const_mul _).norm.pow_const 2
  have hB : MeasurableSet B := by
    change MeasurableSet {w : E | ¬((d : ℝ) / 2 ≤ ‖x w‖ ^ 2 ∧ ‖x w‖ ^ 2 ≤ 2 * d)}
    exact ((measurableSet_le measurable_const hXenergy).inter (measurableSet_le hXenergy measurable_const)).compl
  have hS : MeasurableSet S := hF measurableSet_badNormalizedEnergies
  have hbound (w : E) (hw : w ∉ B) : ν (Prod.mk w ⁻¹' S) ≤ R := by
    have hw' : (d : ℝ) / 2 ≤ ‖x w‖ ^ 2 ∧ ‖x w‖ ^ 2 ≤ 2 * d := by simpa [B] using hw
    have hdR : (0 : ℝ) < d := by positivity
    have hN : 0 < ‖x w‖ ^ 2 := lt_of_lt_of_le (by positivity) hw'.1
    have hnonzero : x w ≠ 0 := by
      intro h
      simp [h] at hN
    let r := (d : ℝ) / ‖x w‖ ^ 2
    have hr₀ : 1 / 2 ≤ r := by dsimp [r]; apply (le_div_iff₀ hN).mpr; linarith [hw'.2]
    have hr₁ : r ≤ 2 := by dsimp [r]; apply (div_le_iff₀ hN).mpr; linarith [hw'.1]
    let P (a : Fin m → E) := F (w, a)
    have hP : Measurable P := hF.comp (measurable_const.prodMk measurable_id)
    have hPmap : ν.map P = Measure.pi (fun _ : Fin m => expMeasure r) := by
      let z₀ (a : Fin m → E) := (Real.sqrt d : ℂ)⁻¹ • complexSensingMap a (x w)
      change ν.map (fun a j => ‖z₀ a j‖ ^ 2) = _
      exact complex_normalized_energy_vector_law (m := m) (d := d) (x := x w) hd hnonzero
    change ν (P ⁻¹' {y | badNormalizedEnergies y}) ≤ _
    rw [← Measure.map_apply hP measurableSet_badNormalizedEnergies, hPmap]
    exact expMeasure_badNormalizedEnergies_tail hm hr₀ hr₁
  have hfst : (μ.prod ν) ((Prod.fst : E × (Fin m → E) → E) ⁻¹' B) = μ B := by
    rw [← Measure.map_apply measurable_fst hB, Measure.map_fst_prod, measure_univ, one_smul]
  have hnorm := complex_gaussian_signal_typical_tail hd
  have H := product_event_le_bad_add_conditional μ ν hS hB hbound
  refine (measure_union_le _ _).trans ?_
  rw [hfst, two_mul, add_assoc]
  exact add_le_add hnorm (H.trans (add_le_add_left hnorm _))

private theorem exp_neg_linear_le_cube_rate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(a * b)) ≤ (27 / a^3) / b^3 := by
  let q := a * b / 3
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h : q * Real.exp (-q) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos q)]
    linarith [Real.add_one_le_exp q]
  have h3 := pow_le_pow_left₀ (mul_nonneg hq (Real.exp_pos _).le) h 3
  rw [mul_pow, ← Real.exp_nat_mul, one_pow] at h3
  have he : ((3 : ℕ) : ℝ) * -q = -(a * b) := by dsimp [q]; ring
  have hq3 : q ^ 3 = (a ^ 3 * b ^ 3) / 27 := by dsimp [q]; ring
  rw [he, hq3] at h3
  apply (le_div_iff₀ (by positivity : 0 < b^3)).mpr
  apply (le_div_iff₀ (by positivity : 0 < a^3)).mpr
  nlinarith only [h3]

private theorem exp_times_power {s t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (s * n) * t^n = Real.exp ((s + Real.log t) * n) := by
  have h : t^n = Real.exp ((n : ℝ) * Real.log t) := by
    rw [Real.exp_nat_mul, Real.exp_log ht]
  rw [h, ← Real.exp_add]
  congr 1
  ring

/-- Uniformly bounded measurement ratios convert the complex finite typicality estimate to a cubic tail. -/
private theorem complex_typicality_rate_arithmetic {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m d : ℕ}, 1 ≤ m → (m : ℝ) ≤ C * d →
      2 * (Real.exp (-(d : ℝ) / 8) + Real.exp (-(d : ℝ) * (1 - Real.log 2))) +
        ((m : ℝ) * (2 * ((m : ℝ)^4)⁻¹) +
          (Real.exp ((m : ℝ) / 16) * (2 / 3 : ℝ)^m +
            (Real.exp (-(m : ℝ)) * (2 : ℝ)^m + Real.exp (-2 * m) * (2 : ℝ)^m))) ≤
          K / (m : ℝ)^3 := by
  let a := 1 / (8 * C)
  let b := (1 - Real.log 2) / C
  let c := -(1 / 16 + Real.log (2 / 3))
  let e := 1 - Real.log 2
  let f := 2 - Real.log 2
  have hlog₂ : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hlog₀ : Real.log (2 / 3) < -(1 / 3 : ℝ) := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)]
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; linarith
  have he : 0 < e := by dsimp [e]; linarith
  have hf : 0 < f := by dsimp [f]; linarith
  let K := 2 * (27 / a^3 + 27 / b^3) + (2 + (27 / c^3 + (27 / e^3 + 27 / f^3)))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro m d hm hmd
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmd' : (m : ℝ) / C ≤ d := (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hmd)
  have h₁ : Real.exp (-(d : ℝ) / 8) ≤ (27 / a^3) / (m : ℝ)^3 := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_linear_le_cube_rate ha hmR)
    calc
      -(d : ℝ) / 8 ≤ -((m : ℝ) / C) / 8 := by linarith
      _ = -(a * m) := by dsimp [a]; field_simp [hC.ne']
  have h₂ : Real.exp (-(d : ℝ) * (1 - Real.log 2)) ≤ (27 / b^3) / (m : ℝ)^3 := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_linear_le_cube_rate hb hmR)
    calc
      _ ≤ -((m : ℝ) / C) * (1 - Real.log 2) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hmd') (by linarith)
      _ = -(b * m) := by dsimp [b]; ring
  have h₃ : (m : ℝ) * (2 * ((m : ℝ)^4)⁻¹) = 2 / (m : ℝ)^3 := by field_simp [hmR.ne']
  have h₄ : Real.exp ((m : ℝ) / 16) * (2 / 3 : ℝ)^m = Real.exp (-(c * m)) := by
    rw [show (m : ℝ) / 16 = (1 / 16) * m by ring, exp_times_power (by norm_num : (0 : ℝ) < 2 / 3)]
    dsimp [c]
    ring_nf
  have h₅ : Real.exp (-(m : ℝ)) * (2 : ℝ)^m = Real.exp (-(e * m)) := by
    rw [show -(m : ℝ) = (-1 : ℝ) * m by ring, exp_times_power (by norm_num : (0 : ℝ) < 2)]
    dsimp [e]
    ring_nf
  have h₆ : Real.exp (-2 * (m : ℝ)) * (2 : ℝ)^m = Real.exp (-(f * m)) := by
    rw [exp_times_power (by norm_num : (0 : ℝ) < 2)]
    dsimp [f]
    ring_nf
  rw [h₃, h₄, h₅, h₆]
  calc
    _ ≤ 2 * ((27 / a^3) / (m : ℝ)^3 + (27 / b^3) / (m : ℝ)^3) +
        (2 / (m : ℝ)^3 + ((27 / c^3) / (m : ℝ)^3 +
          ((27 / e^3) / (m : ℝ)^3 + (27 / f^3) / (m : ℝ)^3))) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))
        (add_le_add le_rfl (add_le_add (exp_neg_linear_le_cube_rate hc hmR)
          (add_le_add (exp_neg_linear_le_cube_rate he hmR) (exp_neg_linear_le_cube_rate hf hmR))))
    _ = _ := by dsimp [K]; ring

/-- The full complex typicality failure probability is `O(m⁻³)` for any bounded aspect ratio. -/
theorem complex_gaussian_typicality_tail {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m d : ℕ}, 1 ≤ m → 1 ≤ d → (m : ℝ) ≤ C * d →
      let E := EuclideanSpace ℂ (Fin d)
      let μ := stdGaussian E
      let ν : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
      let x (w : E) : E := (Real.sqrt 2 : ℂ)⁻¹ • w
      let z (q : E × (Fin m → E)) := (Real.sqrt d : ℂ)⁻¹ • complexSensingMap q.2 (x q.1)
      let B := {w : E | ¬((d : ℝ) / 2 ≤ ‖x w‖ ^ 2 ∧ ‖x w‖ ^ 2 ≤ 2 * d)}
      let S := {q : E × (Fin m → E) | badNormalizedEnergies (fun j => ‖z q j‖ ^ 2)}
      (μ.prod ν) (Prod.fst ⁻¹' B ∪ S) ≤ ENNReal.ofReal (K / (m : ℝ)^3) := by
  obtain ⟨K, hK, H⟩ := complex_typicality_rate_arithmetic hC
  refine ⟨K, hK, ?_⟩
  intro m d hm hd hmd E μ ν x z B S
  refine (complex_gaussian_typicality_finite_bound hm hd).trans ?_
  have H' := ENNReal.ofReal_le_ofReal (H hm hmd)
  simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow] using H'

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
