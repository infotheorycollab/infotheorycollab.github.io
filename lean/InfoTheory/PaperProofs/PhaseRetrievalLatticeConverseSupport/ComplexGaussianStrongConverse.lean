import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianConverseConcentration
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianFixedDesignConverse
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianStrongConverse
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealSquareConverse
import Mathlib.Topology.Order.Compact

open MeasureTheory ProbabilityTheory Matrix Set Filter InnerProductSpace Asymptotics
open scoped ENNReal NNReal Topology InnerProductSpace

universe u

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

private theorem measurable_complex_matrix_mulVec {m d : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin d) ℂ × (Fin d → ℂ) => p.1 *ᵥ p.2) := by
  change Measurable (fun p : Matrix (Fin m) (Fin d) ℂ × (Fin d → ℂ) =>
    fun i => ∑ j, p.1 i j * p.2 j)
  refine Measurable.of_eval fun i => Finset.measurable_sum _ fun j _ => ?_
  have hEntry : Measurable (fun A : Matrix (Fin m) (Fin d) ℂ => A i j) := by
    change Measurable (fun A : Fin m → Fin d → ℂ => A i j)
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact (hEntry.comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)

private theorem measurable_complex_phase_success {X : Type*} [MeasurableSpace X] {d : ℕ}
    {est signal : X → Fin d → ℂ} (he : Measurable est) (hx : Measurable signal) (t : ℝ) :
    MeasurableSet {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (est p - ω • signal p) ≤ t} := by
  let f (x : X) := (est x, signal x)
  let S : Set ((Fin d → ℂ) × (Fin d → ℂ)) := {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧
    complexEnergy (p.1 - ω • p.2) ≤ t}
  have hS : MeasurableSet S := measurableSet_complex_phase_loss t
  have hf : Measurable f := he.prodMk hx
  change MeasurableSet (f ⁻¹' S)
  exact hS.preimage hf

/-- The operator-norm condition used by the complex phase grid controls
squared energy for every signal coordinate vector. -/
private theorem complex_sensing_operator_energy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hOp : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 6*Real.sqrt d) (v : Fin d → ℂ) :
    complexEnergy (A *ᵥ v) ≤ 36 * (d : ℝ) * complexEnergy v := by
  let E := EuclideanSpace ℂ (Fin d)
  let T : E →L[ℂ] E := A.toEuclideanLin.toContinuousLinearMap
  let x : E := WithLp.toLp 2 v
  have hs : ‖T x‖ ≤ (6*Real.sqrt (d : ℝ))*‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  have hn (w : E) : ‖w‖^2 = complexEnergy w.ofLp := EuclideanSpace.norm_sq_eq _
  have hEq : ‖T x‖^2 = complexEnergy (A *ᵥ v) := by
    rw [hn]
    rfl
  calc
    complexEnergy (A *ᵥ v) = ‖T x‖^2 := hEq.symm
    _ ≤ ((6*Real.sqrt (d : ℝ))*‖x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    _ = 36 * (d : ℝ) * complexEnergy v := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hn]
      norm_num [x]

/-- Sum of the determinant, operator norm, signal norm, and centered
sensing energy tail bounds in the complex square-design converse. -/
noncomputable def complexConverseGaussianTails (d : ℕ) : ℝ≥0∞ :=
(ENNReal.ofReal (2 * (d : ℝ) ^ (3/2 : ℝ) * Real.exp (-((1/64 : ℝ)*d))) +
        ENNReal.ofReal (Real.exp (-(12/5 : ℝ)*d))) +
      (ENNReal.ofReal (Real.exp (-(d : ℝ)/8)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ)*(1-Real.log 2)))) +
      ((ENNReal.ofReal (Real.exp (-(d : ℝ)/8)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ)*(1-Real.log 2)))) +
        ENNReal.ofReal (2*Real.exp (-((1/16384 : ℝ)*d))))

set_option maxHeartbeats 3200000 in
/-- Gaussian averaging of the complex reference-decoder bound, with the
explicit determinant, operator and Gaussian concentration failures. -/
theorem complex_gaussian_square_converse_finite {d M : ℕ} (hd : 1 ≤ d)
    {c : ℝ} (hc : 0 < c)
    (encode : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ) → Fin M)
    (decode : Matrix (Fin d) (Fin d) ℂ × ((Fin d → ℝ) × Fin M) → Fin d → ℂ)
    (hEncode : Measurable encode) (hDecode : Measurable decode) :
    let ν := stdComplexGaussianMat d d
    let μ := stdComplexGaussianVec d
    let est (p : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ)) :=
      decode (p.1, complexMagnitude (p.1 *ᵥ p.2), encode p)
    (ν.prod μ) {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (est p - ω • p.2) ≤ c*d} ≤
      complexConverseGaussianTails d +
      ENNReal.ofReal (Real.exp ((17/16 : ℝ)*d)) * (M : ℝ≥0∞) * (⌈64*Real.pi/Real.sqrt c⌉₊ : ℝ≥0∞) *
        ENNReal.ofReal ((72*Real.exp 1*(33/32 : ℝ)^2*c)^((d : ℝ)/2)) := by
  intro ν μ est
  let D := Matrix (Fin d) (Fin d) ℂ
  let X := Fin d → ℂ
  let η := (1/32 : ℝ)
  let S : Set (D × X) := {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (est p - ω • p.2) ≤ c*d}
  let T : Set (D × X) := {p | 4 * (d : ℝ) < complexEnergy p.2}
  let U : Set (D × X) := {p | η*d < |complexEnergy (p.1 *ᵥ p.2)/(d : ℝ) - complexEnergy p.2|}
  let B₁ : Set D := {A | A.det = 0 ∨ 2 * Real.log ‖A.det‖ < (d : ℝ) * Real.log d - d - η*d}
  let B₂ : Set D := {A | 6 * Real.sqrt d < ‖A.toEuclideanLin.toContinuousLinearMap‖}
  let w (p : D × X) := p.1 *ᵥ p.2
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((1+2*η)*d)) * (M : ℝ≥0∞) *
    (⌈64*Real.pi/Real.sqrt c⌉₊ : ℝ≥0∞) * ENNReal.ofReal ((72*Real.exp 1*(33/32 : ℝ)^2*c)^((d : ℝ)/2))
  have hw : Measurable w := measurable_complex_matrix_mulVec
  have hE : Measurable (@complexEnergy d) := by unfold complexEnergy; fun_prop
  have hMagnitude : Measurable (@complexMagnitude d) := by unfold complexMagnitude; fun_prop
  have hEst : Measurable est := hDecode.comp (measurable_fst.prodMk
    ((hMagnitude.comp hw).prodMk hEncode))
  have hS : MeasurableSet S := measurable_complex_phase_success hEst measurable_snd (c*d)
  have hT : MeasurableSet T := measurableSet_lt measurable_const (hE.comp measurable_snd)
  have hU : MeasurableSet U := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    (((hE.comp hw).div_const _).sub (hE.comp measurable_snd)))
  have hDet : Measurable (fun A : D => A.det) := continuous_id.matrix_det.measurable
  have hB₁ : MeasurableSet B₁ :=
    (measurableSet_eq_fun hDet measurable_const).union
      (measurableSet_lt (measurable_const.mul (Real.measurable_log.comp hDet.norm)) measurable_const)
  have hB₂ : MeasurableSet B₂ := by
    let E := EuclideanSpace ℂ (Fin d)
    let e : D ≃ₗ[ℂ] (E →L[ℂ] E) :=
      Matrix.toEuclideanLin.trans (LinearMap.toContinuousLinearMap : (E →ₗ[ℂ] E) ≃ₗ[ℂ] (E →L[ℂ] E))
    exact measurableSet_lt measurable_const e.toLinearMap.continuous_of_finiteDimensional.norm.measurable
  have hSec (A : D) (hA : A ∉ B₁ ∪ B₂) :
      μ (Prod.mk A ⁻¹' S) ≤ μ (Prod.mk A ⁻¹' T) + μ (Prod.mk A ⁻¹' U) + K := by
    have hA₁ : A ∉ B₁ := fun h => hA (Or.inl h)
    have hA₂ : A ∉ B₂ := fun h => hA (Or.inr h)
    have hA₀ : A.det ≠ 0 := fun h => hA₁ (Or.inl h)
    have hAd : (d : ℝ) * Real.log d - d - η*d ≤ 2 * Real.log ‖A.det‖ :=
      le_of_not_gt fun h => hA₁ (Or.inr h)
    have hAo : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 6*Real.sqrt d := le_of_not_gt hA₂
    let V : Set X := {x | complexEnergy x ≤ 4*(d : ℝ) ∧
      complexEnergy (A *ᵥ x)/(d : ℝ) - complexEnergy x ≤ η*d ∧
      ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (est (A,x) - ω • x) ≤ c*d}
    have hsub : Prod.mk A ⁻¹' S ⊆ (Prod.mk A ⁻¹' T ∪ Prod.mk A ⁻¹' U) ∪ V := by
      intro x hs
      by_cases ht : (A,x) ∈ T
      · exact Or.inl (Or.inl ht)
      by_cases hu : (A,x) ∈ U
      · exact Or.inl (Or.inr hu)
      exact Or.inr ⟨le_of_not_gt ht, (le_abs_self _).trans (le_of_not_gt hu), hs⟩
    have hV : μ V ≤ K :=
      complex_gaussian_square_fixed_design_decoding hd A hA₀ hc hAd
        (complex_sensing_operator_energy A hAo) (fun x => encode (A,x)) (fun p => decode (A,p))
        (hDecode.comp (measurable_const.prodMk measurable_id))
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) hV))
  have hAvg : (ν.prod μ) S ≤ ν (B₁ ∪ B₂) + (ν.prod μ) T + (ν.prod μ) U + K :=
    real_converse_average_over_design ν μ hS hT hU (hB₁.union hB₂) K hSec
  have hb1 : ν B₁ ≤ ENNReal.ofReal (2 * (d : ℝ) ^ (3/2 : ℝ) * Real.exp (-((1/64 : ℝ)*d))) := by
    have he : -(η*(d : ℝ)/2) = -((1/64 : ℝ)*d) := by unfold η; ring
    simpa only [ν, B₁, he] using complex_gaussian_cartesian_det_tail hd (η := η) (by norm_num [η])
  have hb2 : ν B₂ ≤ ENNReal.ofReal (Real.exp (-(12/5 : ℝ)*d)) := by
    have he : -(6/5 : ℝ)*((2*d : ℕ) : ℝ) = -(12/5 : ℝ)*d := by push_cast; ring
    simpa only [ν, B₂, he] using complex_gaussian_cartesian_operator_tail hd
  have hμ := complex_gaussian_cartesian_signal_tail hd
  have ht : (ν.prod μ) T = μ {x | 4*(d : ℝ) < complexEnergy x} := by
    change (ν.prod μ) (Prod.snd ⁻¹' {x | 4*(d : ℝ) < complexEnergy x}) = _
    exact (measurePreserving_snd (μ := ν) (ν := μ)).measure_preimage
      (measurableSet_lt measurable_const hE).nullMeasurableSet
  have htu : (ν.prod μ) U ≤
      (ENNReal.ofReal (Real.exp (-(d : ℝ)/8)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ)*(1-Real.log 2)))) +
        ENNReal.ofReal (2*Real.exp (-((1/16384 : ℝ)*d))) := by
    have he : -(((2*d : ℕ) : ℝ)*(η/2)^2/8) = -((1/16384 : ℝ)*d) := by
      unfold η
      push_cast
      ring
    simpa only [ν, μ, U, he] using
      complex_gaussian_cartesian_square_energy_tail hd (η := η) (by norm_num [η]) (by norm_num [η])
  have hK : K = ENNReal.ofReal (Real.exp ((17/16 : ℝ)*d)) * (M : ℝ≥0∞) *
      (⌈64*Real.pi/Real.sqrt c⌉₊ : ℝ≥0∞) *
      ENNReal.ofReal ((72*Real.exp 1*(33/32 : ℝ)^2*c)^((d : ℝ)/2)) := by norm_num [K,η]
  rw [← hK]
  unfold complexConverseGaussianTails
  exact hAvg.trans (add_le_add (add_le_add
    (add_le_add ((measure_union_le B₁ B₂).trans (add_le_add hb1 hb2)) (ht.trans_le hμ)) htu) le_rfl)

/-- The distortion level in the complex Gaussian strong converse. -/
noncomputable def complexConverseDistortion (R : ℝ) :=
  Real.exp (-3) / 144 * (4 : ℝ)^(-R)

/-- The rate penalty and reference projection bound have a uniform decay
exponent at the exact printed loss. The grid size can depend on the rate. -/
theorem complex_gaussian_reference_rate_envelope {d M : ℕ} (R : ℝ)
    (hM : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊) :
    let c := complexConverseDistortion R
    let L := ⌈64*Real.pi/Real.sqrt c⌉₊
    ENNReal.ofReal (Real.exp ((17/16 : ℝ)*d)) * (M : ℝ≥0∞) * (L : ℝ≥0∞) *
      ENNReal.ofReal ((72*Real.exp 1*(33/32 : ℝ)^2*c)^((d : ℝ)/2)) ≤
      ENNReal.ofReal ((L : ℝ) * Real.exp (-(1/8 : ℝ)*d)) := by
  intro c L
  have hc : 0 < c := by unfold c complexConverseDistortion; positivity
  let D := 72 * Real.exp 1 * (33/32 : ℝ)^2 * c
  have hD : 0 < D := by unfold D; positivity
  let B := (2 : ℝ)^R * Real.exp (17/16) * Real.sqrt D
  have hB : 0 ≤ B := by unfold B; positivity
  have hMb : (M : ℝ) ≤ (2 : ℝ) ^ (R * (d : ℝ)) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (by positivity))
  rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_natCast L,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hDp : D ^ ((d : ℝ) / 2) = (Real.sqrt D)^d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    congr 1
    ring
  have hBase : B = Real.exp (1/16) * (33 / (32*Real.sqrt 2)) := by
    have h := (complex_converse_union_base R).1
    have he : Real.sqrt D = (33/32 : ℝ) * Real.sqrt (72*Real.exp 1*c) := by
      have hEq : D = (33/32 : ℝ)^2*(72*Real.exp 1*c) := by unfold D; ring
      rw [hEq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    dsimp only [B]
    rw [he]
    exact (mul_assoc ((2 : ℝ)^R * Real.exp (17/16)) (33/32) _).symm.trans h
  have he1 : (0.7763 : ℝ) < Real.exp (-(1/8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1/8 : ℝ))]
  have hp1 : (2 : ℝ) ^ (R * (d : ℝ)) = ((2 : ℝ)^R)^d := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hp2 : Real.exp ((17/16 : ℝ)*d) = (Real.exp (17/16 : ℝ))^d := by
    rw [mul_comm, Real.exp_nat_mul]
  have hp3 : (Real.exp (-(1/8 : ℝ)))^d = Real.exp (-(1/8 : ℝ)*d) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change Real.exp ((17/16 : ℝ)*d) * (M : ℝ) * (L : ℝ) * D^((d : ℝ)/2) ≤ _
  calc
    _ ≤ Real.exp ((17/16 : ℝ)*d) * (2 : ℝ)^(R*d) * (L : ℝ) * D^((d : ℝ)/2) := by gcongr
    _ = (L : ℝ) * B^d := by rw [hp1,hp2,hDp]; unfold B; ring
    _ ≤ (L : ℝ) * (Real.exp (-(1/8 : ℝ)))^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB (hBase.le.trans ((complex_converse_union_base R).2.le.trans he1.le)) d)
      (by positivity)
    _ = _ := by rw [hp3]

private theorem complex_gaussian_exponential_term (C p a b : ℝ) (hab : b < a) :
    ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (C * (d : ℝ)^p * Real.exp (-a*d)) ≤
        ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-b*d)) := by
  let f (x : ℝ) := C * x^p * Real.exp (-a*x)
  let g (x : ℝ) := Real.exp (-b*x)
  have h : f =o[atTop] g := by
    have H := (isLittleO_exp_mul_rpow_of_lt p (a := -a) (b := -b) (neg_lt_neg hab)).const_mul_left C
    simpa only [f,g,mul_assoc,mul_comm (Real.exp _)] using H
  have ht := h.comp_tendsto (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop)
  filter_upwards [ht.def (show (0 : ℝ) < 1/8 by norm_num)] with d hd
  apply ENNReal.ofReal_le_ofReal
  exact (le_abs_self _).trans (by
    simpa only [f,g,Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hd)

set_option maxHeartbeats 900000 in
private theorem complex_gaussian_tail_envelope (L : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      complexConverseGaussianTails d + ENNReal.ofReal ((L : ℝ) * Real.exp (-(1/8 : ℝ)*d)) ≤
        ENNReal.ofReal (Real.exp (-b*d)) := by
  let b := min (1/32768 : ℝ) ((1 - Real.log 2)/2)
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  have hb : 0 < b := lt_min (by norm_num) (by linarith)
  have hb₁ : b ≤ (1/32768 : ℝ) := min_le_left _ _
  have hb₂ : b ≤ (1 - Real.log 2)/2 := min_le_right _ _
  have h1 := complex_gaussian_exponential_term 2 (3/2) (1/64) b (by linarith)
  have h2 := complex_gaussian_exponential_term 1 0 (12/5) b (by linarith)
  have h3 := complex_gaussian_exponential_term 1 0 (1/8) b (by linarith)
  have h4 := complex_gaussian_exponential_term 1 0 (1-Real.log 2) b (by linarith)
  have h5 := complex_gaussian_exponential_term 2 0 (1/16384) b (by linarith)
  have h6 := complex_gaussian_exponential_term (L : ℝ) 0 (1/8) b (by linarith)
  refine ⟨b,hb,?_⟩
  filter_upwards [h1,h2,h3,h4,h5,h6] with d h1 h2 h3 h4 h5 h6
  simp only [Real.rpow_zero,mul_one,one_mul] at h2 h3 h4 h5 h6
  simp only [neg_mul] at h1 h2 h3 h4 h5 h6
  let q := ENNReal.ofReal ((1/8 : ℝ)*Real.exp (-(b*d)))
  have h : complexConverseGaussianTails d + ENNReal.ofReal ((L : ℝ)*Real.exp (-(1/8 : ℝ)*d)) ≤
      (q+q)+(q+q)+((q+q)+q)+q := by
    have he : -(d : ℝ)/8 = -(1/8 : ℝ)*(d : ℝ) := by ring
    have he' : -(d : ℝ)*(1-Real.log 2) = -(1-Real.log 2)*(d : ℝ) := by ring
    unfold complexConverseGaussianTails
    rw [he,he']
    simp only [neg_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add h1 h2) (add_le_add h3 h4))
      (add_le_add (add_le_add h3 h4) h5)) h6
  refine h.trans_eq ?_
  calc
    _ = (8 : ℝ≥0∞)*q := by ring
    _ = ENNReal.ofReal (Real.exp (-b*d)) := by
      unfold q
      rw [neg_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

set_option maxHeartbeats 2200000 in
/-- The eventual square-design probability statement for deterministic
measurable encoders and decoders. -/
theorem complex_gaussian_square_converse_eventually (R : ℝ) :
    let c := complexConverseDistortion R
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (M : ℕ) (_ : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊)
        (encode : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ) → Fin M)
        (decode : Matrix (Fin d) (Fin d) ℂ × ((Fin d → ℝ) × Fin M) → Fin d → ℂ)
        (_ : Measurable encode) (_ : Measurable decode),
        let ν := stdComplexGaussianMat d d
        let μ := stdComplexGaussianVec d
        let est (p : Matrix (Fin d) (Fin d) ℂ × (Fin d → ℂ)) :=
          decode (p.1, complexMagnitude (p.1 *ᵥ p.2), encode p)
        (ν.prod μ) {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (est p - ω • p.2) ≤ c*d} ≤
          ENNReal.ofReal (Real.exp (-b*d)) := by
  intro c
  let L := ⌈64*Real.pi/Real.sqrt c⌉₊
  have hc : 0 < c := by unfold c complexConverseDistortion; positivity
  obtain ⟨b,hb,h⟩ := complex_gaussian_tail_envelope L
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),h] with d hd hTail
  intro M hM encode decode hEncode hDecode ν μ est
  have hFinite := complex_gaussian_square_converse_finite hd hc encode decode hEncode hDecode
  have hRate := complex_gaussian_reference_rate_envelope R hM
  exact hFinite.trans ((add_le_add le_rfl hRate).trans hTail)

set_option maxHeartbeats 900000 in
/-- Installing the rectangular code in a square sensing experiment
preserves its success probability because the unused rows are independent. -/
theorem complex_gaussian_converse_eventually (R : ℝ) :
    let c := complexConverseDistortion R
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ) (_ : m ≤ d) (M : ℕ) (_ : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊)
        (encode : Matrix (Fin m) (Fin d) ℂ × (Fin d → ℂ) → Fin M)
        (decode : Matrix (Fin m) (Fin d) ℂ × ((Fin m → ℝ) × Fin M) → Fin d → ℂ)
        (_ : Measurable encode) (_ : Measurable decode),
        let ν := stdComplexGaussianMat m d
        let μ := stdComplexGaussianVec d
        let est (p : Matrix (Fin m) (Fin d) ℂ × (Fin d → ℂ)) :=
          decode (p.1, complexMagnitude (p.1 *ᵥ p.2), encode p)
        (ν.prod μ) {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (est p - ω • p.2) ≤ c*d} ≤
          ENNReal.ofReal (Real.exp (-b*d)) := by
  intro c
  obtain ⟨b,hb,h⟩ := complex_gaussian_square_converse_eventually R
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with d hd
  intro m hm M hM encode decode hEncode hDecode ν μ est
  let D := Matrix (Fin m) (Fin d) ℂ
  let D' := Matrix (Fin d) (Fin d) ℂ
  let X := Fin d → ℂ
  let cutD (A : D') : D := fun i => A (Fin.castLE hm i)
  let cutY (z : Fin d → ℝ) : Fin m → ℝ := fun i => z (Fin.castLE hm i)
  let padE (p : D' × X) := encode (cutD p.1,p.2)
  let padD (p : D' × ((Fin d → ℝ) × Fin M)) := decode (cutD p.1,cutY p.2.1,p.2.2)
  have hCutD : Measurable cutD := by
    change Measurable (fun A : Fin d → Fin d → ℂ => fun i : Fin m => A (Fin.castLE hm i))
    exact Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE hm i)
  have hCutY : Measurable cutY := Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE hm i)
  have hPadE : Measurable padE := hEncode.comp ((hCutD.comp measurable_fst).prodMk measurable_snd)
  have hPadD : Measurable padD := hDecode.comp ((hCutD.comp measurable_fst).prodMk
    ((hCutY.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  have hA : Measurable (fun p : D × X => p.1 *ᵥ p.2) := measurable_complex_matrix_mulVec
  have hMag : Measurable (@complexMagnitude m) := by unfold complexMagnitude; fun_prop
  have hEst : Measurable est := hDecode.comp (measurable_fst.prodMk
    ((hMag.comp hA).prodMk hEncode))
  let S : Set (D × X) := {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (est p - ω • p.2) ≤ c*d}
  have hS : MeasurableSet S := measurable_complex_phase_success hEst measurable_snd (c*d)
  have H := iid_square_padding_preserves_success (stdComplexGaussianVec d) μ hm S hS
  change (ν.prod μ) S ≤ _
  have hEq : (ν.prod μ) S = ((stdComplexGaussianMat d d).prod μ)
      ((fun p : D' × X => (cutD p.1,p.2)) ⁻¹' S) := H.symm
  rw [hEq]
  exact hd M hM padE padD hPadE hPadD

/-- The normalized minimum over a complex global phase in the converse. -/
noncomputable def complexPhaseInvariantLoss {d : ℕ} (xhat x : Fin d → ℂ) : ℝ :=
  sInf (Set.range fun ω : Circle => complexEnergy (xhat - (ω : ℂ) • x)) / (d : ℝ)

/-- The compact unit circle attains the normalized minimum. -/
theorem complex_phase_invariant_loss_le_iff {d : ℕ} (hd : 0 < d)
    (xhat x : Fin d → ℂ) (c : ℝ) :
    complexPhaseInvariantLoss xhat x ≤ c ↔
      ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (xhat - ω • x) ≤ c*d := by
  let f (ω : Circle) := complexEnergy (xhat - (ω : ℂ) • x)
  have hf : Continuous f := by unfold f complexEnergy; fun_prop
  obtain ⟨ω,_,hMin⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set Circle))
    univ_nonempty hf.continuousOn
  have hLeast : IsLeast (Set.range f) (f ω) := by
    refine ⟨⟨ω,rfl⟩,?_⟩
    rintro _ ⟨z,rfl⟩
    exact hMin (mem_univ z)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change sInf (Set.range f) / (d : ℝ) ≤ c ↔ _
  rw [hLeast.csInf_eq, div_le_iff₀ hd']
  constructor
  · intro h
    exact ⟨ω,Circle.norm_coe ω,h⟩
  · rintro ⟨z,hz,h⟩
    let ζ : Circle := ⟨z, by simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using hz⟩
    exact (hMin (mem_univ ζ)).trans h

set_option maxHeartbeats 900000 in
/-- Theorem 3 in the independent-entry circular Gaussian model, including
arbitrary shared or private code randomness, rectangular designs, and the
exact normalized loss and rate-dependent distortion. -/
theorem complex_gaussian_strong_converse (R : ℝ) (_hR : 0 ≤ R) :
    let c := complexConverseDistortion R
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (W : Type u) [MeasurableSpace W] (τ : Measure W) [IsProbabilityMeasure τ]
        (m : ℕ) (_ : m ≤ d) (M : ℕ) (_ : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊)
        (encode : W × (Matrix (Fin m) (Fin d) ℂ × (Fin d → ℂ)) → Fin M)
        (decode : W × (Matrix (Fin m) (Fin d) ℂ × ((Fin m → ℝ) × Fin M)) → Fin d → ℂ)
        (_ : Measurable encode) (_ : Measurable decode),
        let ν := stdComplexGaussianMat m d
        let μ := stdComplexGaussianVec d
        let est (p : W × (Matrix (Fin m) (Fin d) ℂ × (Fin d → ℂ))) :=
          decode (p.1, p.2.1, complexMagnitude (p.2.1 *ᵥ p.2.2), encode p)
        (τ.prod (ν.prod μ)) {p | complexPhaseInvariantLoss (est p) p.2.2 ≤ c} ≤
          ENNReal.ofReal (Real.exp (-b*d)) := by
  intro c
  obtain ⟨b,hb,h⟩ := complex_gaussian_converse_eventually R
  refine ⟨b,hb,?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with d hd hdim
  have hd₀ : 0 < d := by omega
  intro W hW τ hτ m hm M hM encode decode hEncode hDecode ν μ est
  let D := Matrix (Fin m) (Fin d) ℂ
  let X := Fin d → ℂ
  have hA : Measurable (fun p : D × X => p.1 *ᵥ p.2) := measurable_complex_matrix_mulVec
  have hMag : Measurable (@complexMagnitude m) := by unfold complexMagnitude; fun_prop
  have hEst : Measurable est := hDecode.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (((hMag.comp hA).comp measurable_snd).prodMk hEncode)))
  let S : Set (W × (D × X)) := {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧
    complexEnergy (est p - ω • p.2.2) ≤ c*d}
  have hPair : Measurable (fun p : W × (D × X) => p.2.2) := measurable_snd.comp measurable_snd
  have hS : MeasurableSet S := measurable_complex_phase_success hEst hPair (c*d)
  have hSec (z : W) : (ν.prod μ) (Prod.mk z ⁻¹' S) ≤ ENNReal.ofReal (Real.exp (-b*d)) :=
    hd m hm M hM (fun p => encode (z,p)) (fun p => decode (z,p))
      (hEncode.comp (measurable_const.prodMk measurable_id))
      (hDecode.comp (measurable_const.prodMk measurable_id))
  have hBound := product_event_le_bad_add_conditional τ (ν.prod μ) hS
    (MeasurableSet.empty : MeasurableSet (∅ : Set W)) (fun z _ => hSec z)
  simp_rw [complex_phase_invariant_loss_le_iff hd₀]
  exact (by simpa only [measure_empty, zero_add] using hBound)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
