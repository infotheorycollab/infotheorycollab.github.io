import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianDeterminantTails
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealSignEntropy
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealSquareConverse
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Matrix Set Filter Asymptotics Function Module InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

universe u

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The determinant failure event at the likelihood threshold of the real
converse has the manuscript's explicit determinant tail bound. -/
theorem real_gaussian_likelihood_logdet_tail {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    ν {a | (realSensingMatrix a).det = 0 ∨
      Real.log |(realSensingMatrix a).det| <
        (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - η * d / 2} ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(η * d / 4))) := by
  intro E ν
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let t := Real.sqrt (Nat.factorial d) * Real.exp (-(η * d) / 2)
  have hfact : 0 < (d.factorial : ℝ) := by positivity
  have ht : 0 < t := mul_pos (Real.sqrt_pos.2 hfact) (Real.exp_pos _)
  have htlog : Real.log t = Real.log (d.factorial : ℝ) / 2 - η * d / 2 := by
    change Real.log (Real.sqrt (d.factorial : ℝ) * Real.exp (-(η * d) / 2)) = _
    rw [Real.log_mul (Real.sqrt_pos.2 hfact).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hfact.le, Real.log_exp]
    ring
  have hst : (d : ℝ) * Real.log d - d ≤ Real.log (d.factorial : ℝ) := by
    have hs := Stirling.le_log_factorial_stirling (show d ≠ 0 by omega)
    have hd' : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith
  have hsub : {a : Fin d → E | (realSensingMatrix a).det = 0 ∨
      Real.log |(realSensingMatrix a).det| <
        (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - η * d / 2} ⊆
      {a | |b.toBasis.det a| < t} := by
    intro a ha
    change |b.toBasis.det a| < t
    rw [← realSensingMatrix_det_eq_basis_det]
    by_cases hA : (realSensingMatrix a).det = 0
    · simpa [hA] using ht
    · have ha' : Real.log |(realSensingMatrix a).det| < Real.log t := by
        change _ ∨ _ at ha
        exact (ha.resolve_left hA).trans_le (by rw [htlog]; linarith)
      exact (Real.log_lt_log_iff (abs_pos.mpr hA) ht).1 ha'
  exact (measure_mono hsub).trans (real_gaussian_det_tails hd b hη).2

/-- Pull the folded likelihood event back to the signal coordinates and recover
the two typicality predicates used in the real converse proof. -/
theorem real_folded_likelihood_source_iff {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (x : Fin d → ℝ)
    (hzero : ∀ i, (A *ᵥ x) i ≠ 0) (η : ℝ) :
    realMagnitudeSign (A *ᵥ x) ∈ realFoldedLikelihoodEvent A η ↔
      (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - η * d / 2 ≤ Real.log |A.det| ∧
      realEnergy (A *ᵥ x) / (2 * (d : ℝ)) - realEnergy x / 2 ≤ η * d / 2 := by
  let a := (realMagnitudeSign (A *ᵥ x)).1
  let s := (realMagnitudeSign (A *ᵥ x)).2
  have ha : a ∈ realMagnitudeOrthant d := fun i => abs_pos.mpr (hzero i)
  have hSigned : (fun i => realSignValue (s i) * a i) = A *ᵥ x :=
    funext fun i => realSignValue_mul_abs ((A *ᵥ x) i)
  have hRecovered : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  have hEnergy : realEnergy a = realEnergy (A *ᵥ x) :=
    Finset.sum_congr rfl fun i _ => sq_abs ((A *ᵥ x) i)
  change a ∈ realMagnitudeOrthant d ∧ _ ∧
    realEnergy a / (2 * (d : ℝ)) -
      realEnergy (A⁻¹ *ᵥ (fun i => realSignValue (s i) * a i)) / 2 ≤ η * d / 2 ↔ _
  simp only [ha, hSigned, hRecovered, hEnergy, true_and]

/-- The Euclidean sensing-map operator bound gives precisely the Cartesian
energy inequality in the fixed-design decoder converse. -/
theorem real_sensing_map_opNorm_energy {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    {C₀ : ℝ} (_hC₀ : 0 ≤ C₀) (hOp : ‖realSensingMap a‖ ≤ C₀ * Real.sqrt d)
    (v : Fin d → ℝ) :
    realEnergy (realSensingMatrix a *ᵥ v) ≤ C₀^2 * d * realEnergy v := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hu : ‖u‖^2 = realEnergy v := norm_toLp_sq_eq_realEnergy v
  have hv : ‖realSensingMap a u‖^2 = realEnergy (realSensingMatrix a *ᵥ v) := by
    change ‖(realSensingMap a).toLinearMap u‖^2 = _
    rw [← realSensingMatrix_toEuclideanLin]
    exact norm_toLp_sq_eq_realEnergy (realSensingMatrix a *ᵥ v)
  rw [← hu, ← hv]
  have hNorm : ‖realSensingMap a u‖ ≤ C₀ * Real.sqrt d * ‖u‖ :=
    ((realSensingMap a).le_opNorm u).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg u))
  calc
    _ ≤ (C₀ * Real.sqrt d * ‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

/-- The product signal law in Cartesian coordinates maps to the isotropic
Euclidean signal law while retaining the independent sensing design. -/
theorem real_signal_design_euclidean_swap (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    MeasurePreserving (fun p : (Fin d → E) × (Fin d → ℝ) => (WithLp.toLp 2 p.2, p.1))
      (ν.prod (stdRealGaussianVec d)) ((stdGaussian E).prod ν) := by
  intro E ν
  have hv : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → E)
      (stdRealGaussianVec d) (stdGaussian E) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact (hv.prod (MeasurePreserving.id ν)).comp (Measure.measurePreserving_swap (μ := ν) (ν := stdRealGaussianVec d))

/-- Actual Cartesian sensing coordinates coincide with the Gaussian-row inner
products that appear in the small-magnitude estimate. -/
theorem real_sensing_matrix_mulVec_eq_inner {m d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) (i : Fin m) :
      (realSensingMatrix a *ᵥ x) i = ⟪a i, (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  have h := LinearMap.congr_fun (realSensingMatrix_toEuclideanLin a) (WithLp.toLp 2 x)
  exact congrArg (fun y : EuclideanSpace ℝ (Fin m) => y i) h

/-- The square real design's exact amplitude count tail in matrix and signal
coordinates as used by the decoder. -/
theorem real_square_smallMagnitude_cartesian_tail {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    let μ := stdRealGaussianVec d
    (ν.prod μ) {p | ρ * d / 2 <
      ((Finset.univ.filter (fun i : Fin d =>
        |(realSensingMatrix p.1 *ᵥ p.2) i| < ρ / 8 * Real.sqrt d)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (3 / 4 : ℝ)^2 / 4)) +
      ENNReal.ofReal (Real.exp (-2 * d * (ρ / 4)^2)) := by
  classical
  intro E ν μ
  let F := E × (Fin d → E)
  let q := ρ / 8 * Real.sqrt d
  let S : Set F := {p | ρ * (d : ℝ) / 2 <
    countMembers {y : E | |⟪y,p.1⟫_ℝ| < q} p.2}
  let T : Set (E × E) := {p | |⟪p.2,p.1⟫_ℝ| < q}
  have hT : MeasurableSet T := measurableSet_lt (by fun_prop) measurable_const
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_countMembers hT)
  have HM := (real_signal_design_euclidean_swap d).measure_preimage hS.nullMeasurableSet
  have hEvent : {p : (Fin d → E) × (Fin d → ℝ) | ρ * (d : ℝ) / 2 <
      ((Finset.univ.filter (fun i : Fin d =>
        |(realSensingMatrix p.1 *ᵥ p.2) i| < q)).card : ℝ)} =
    (fun p : (Fin d → E) × (Fin d → ℝ) => (WithLp.toLp 2 p.2, p.1)) ⁻¹' S := by
    ext p
    change ρ * (d : ℝ) / 2 < _ ↔ ρ * (d : ℝ) / 2 <
      countMembers {y : E | |⟪y, (WithLp.toLp 2 p.2 : E)⟫_ℝ| < q} p.1
    simp only [countMembers, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq,
      Finset.sum_boole, real_sensing_matrix_mulVec_eq_inner]
    rfl
  change (ν.prod μ) {p | ρ * (d : ℝ) / 2 <
      ((Finset.univ.filter (fun i => |(realSensingMatrix p.1 *ᵥ p.2) i| < q)).card : ℝ)} ≤ _
  rw [hEvent, HM]
  exact real_gaussian_small_magnitude_unconditional hd hρ

/-- Transfer the centered sensing energy concentration to the raw coordinates
used by the likelihood ratio. -/
theorem real_square_energy_cartesian_tail {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 2) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    let μ := stdRealGaussianVec d
    (ν.prod μ) {p | η * d <
      |realEnergy (realSensingMatrix p.1 *ᵥ p.2) / d - realEnergy p.2|} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) / 2 * (1 - Real.log 2))) +
      ENNReal.ofReal (2 * Real.exp (-((d : ℝ) * (η/2)^2 / 8))) := by
  intro E ν μ
  let F := E × (Fin d → E)
  let S : Set F := {p | η * (d : ℝ) <
    |‖realSensingMap p.2 p.1‖^2 / (d : ℝ) - ‖p.1‖^2|}
  have hMap : Measurable (fun p : F => realSensingMap p.2 p.1) := by
    dsimp [F,E,realSensingMap]
    fun_prop
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hMap.norm.pow_const 2 |>.div_const _).sub (measurable_fst.norm.pow_const 2)))
  let T : Set ((Fin d → E) × (Fin d → ℝ)) := {p | η * (d : ℝ) <
    |realEnergy (realSensingMatrix p.1 *ᵥ p.2) / (d : ℝ) - realEnergy p.2|}
  let f (p : (Fin d → E) × (Fin d → ℝ)) := (WithLp.toLp 2 p.2, p.1)
  have hEvent : T = f ⁻¹' S := by
    ext p
    have h₁ : ‖(realSensingMap p.1).toLinearMap (WithLp.toLp 2 p.2)‖^2 =
      realEnergy (realSensingMatrix p.1 *ᵥ p.2) := by
      rw [← realSensingMatrix_toEuclideanLin]
      exact norm_toLp_sq_eq_realEnergy _
    have h₂ : ‖(WithLp.toLp 2 p.2 : E)‖^2 = realEnergy p.2 := norm_toLp_sq_eq_realEnergy _
    change (η * (d : ℝ) < |realEnergy (realSensingMatrix p.1 *ᵥ p.2) / d - realEnergy p.2|) ↔
      η * (d : ℝ) <
      |‖(realSensingMap p.1).toLinearMap (WithLp.toLp 2 p.2)‖^2 / d - ‖(WithLp.toLp 2 p.2 : E)‖^2|
    rw [h₁, h₂]
  have hMP : MeasurePreserving f (ν.prod μ) ((stdGaussian E).prod ν) :=
    real_signal_design_euclidean_swap d
  change (ν.prod μ) T ≤ _
  calc
    _ = (ν.prod μ) (f ⁻¹' S) := congrArg (ν.prod μ) hEvent
    _ = ((stdGaussian E).prod ν) S := hMP.measure_preimage hS.nullMeasurableSet
    _ ≤ _ := by simpa only [neg_div] using real_sensing_energy_difference_tail hd hη hη'

/-- Average the fixed-design real decoding bound over the independent sensing
design, retaining the two joint atypical-event probabilities. -/
theorem real_converse_average_over_design {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (ν : Measure D) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {S T U : Set (D × X)} {B : Set D}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hU : MeasurableSet U) (hB : MeasurableSet B)
    (c : ℝ≥0∞)
    (hbound : ∀ a ∉ B, μ (Prod.mk a ⁻¹' S) ≤ μ (Prod.mk a ⁻¹' T) + μ (Prod.mk a ⁻¹' U) + c) :
    (ν.prod μ) S ≤ ν B + (ν.prod μ) T + (ν.prod μ) U + c := by
  classical
  let b (a : D) := B.indicator (fun _ => (1 : ℝ≥0∞)) a
  let t (a : D) := μ (Prod.mk a ⁻¹' T)
  let u (a : D) := μ (Prod.mk a ⁻¹' U)
  have hb : Measurable b := measurable_const.indicator hB
  have ht : Measurable t := measurable_measure_prodMk_left hT
  have hu : Measurable u := measurable_measure_prodMk_left hU
  calc
    _ = ∫⁻ a, μ (Prod.mk a ⁻¹' S) ∂ν := Measure.prod_apply hS
    _ ≤ ∫⁻ a, b a + t a + u a + c ∂ν := by
      apply lintegral_mono
      intro a
      change μ (Prod.mk a ⁻¹' S) ≤ b a + t a + u a + c
      by_cases ha : a ∈ B
      · have hle : μ (Prod.mk a ⁻¹' S) ≤ 1 := by
          simpa only [measure_univ] using measure_mono (μ := μ)
            (Set.subset_univ (Prod.mk a ⁻¹' S))
        have hb₁ : b a = 1 := Set.indicator_of_mem ha _
        rw [hb₁]
        exact hle.trans (le_add_right (le_add_right (le_add_right le_rfl)))
      · have hb₀ : b a = 0 := Set.indicator_of_notMem ha _
        rw [hb₀, zero_add]
        exact hbound a ha
    _ = _ := by
      have hbt : Measurable (fun a => b a + t a) := hb.add ht
      have hbtu : Measurable (fun a => b a + t a + u a) := hbt.add hu
      rw [lintegral_add_left hbtu (fun _ => c), lintegral_add_left hbt u,
        lintegral_add_left hb t, lintegral_const, measure_univ, mul_one]
      simp only [b, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ,
        one_mul, t, u, ← Measure.prod_apply hT, ← Measure.prod_apply hU]

/-- An exponential envelope absorbs the finite prefactors in the real
strong-converse probability bound. -/
theorem real_converse_eventual_exponential_envelope {ι : Type*} [Fintype ι]
    (C p a : ι → ℝ) {b : ℝ} (ha : ∀ i, b < a i) :
    ∀ᶠ d : ℕ in atTop, ∑ i, C i * (d : ℝ)^(p i) * Real.exp (-a i * d) ≤
      Real.exp (-b * d) := by
  classical
  let f (i : ι) (d : ℝ) := C i * (d : ℝ)^(p i) * Real.exp (-a i * d)
  let g (d : ℝ) := Real.exp (-b * d)
  have h (i : ι) : f i =o[atTop] g := by
    have hm := (isLittleO_exp_mul_rpow_of_lt (p i) (a := -a i) (b := -b)
      (neg_lt_neg (ha i))).const_mul_left (C i)
    simpa only [f, g, mul_assoc, mul_comm (Real.exp _)] using hm
  have htotal : (∑ i, f i) =o[atTop] g := IsLittleO.sum fun i _ => h i
  have hnat := htotal.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop)
  filter_upwards [hnat.eventuallyLE] with d hD
  have hD' := (le_abs_self ((∑ i, f i) (d : ℝ))).trans hD
  simpa only [Function.comp_apply, Finset.sum_apply, Real.norm_of_nonneg (Real.exp_pos _).le, f, g]
    using hD'

/-- Finite-dimensional real square-design decoding bound with measurable
side-information rules and the original distortion and likelihood thresholds. -/
theorem real_gaussian_square_converse_finite {d M : ℕ} (hd : 1 ≤ d)
    {ρ η : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1/2) (hη₀ : 0 < η) (hη₁ : η ≤ 2)
    (encode : (Fin d → EuclideanSpace ℝ (Fin d)) × (Fin d → ℝ) → Fin M)
    (decode : (Fin d → EuclideanSpace ℝ (Fin d)) × ((Fin d → ℝ) × Fin M) → Fin d → ℝ)
    (hencode : Measurable encode) (hdecode : Measurable decode) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    let μ := stdRealGaussianVec d
    let c := ρ * (ρ/8)^2 / (2 * (6 : ℝ)^2)
    let obs (p : (Fin d → E) × (Fin d → ℝ)) := realMagnitudeSign (realSensingMatrix p.1 *ᵥ p.2)
    let est (p : (Fin d → E) × (Fin d → ℝ)) := decode (p.1, (obs p).1, encode p)
    (ν.prod μ) {p | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ realEnergy (est p - σ • p.2) ≤ c*d} ≤
      (ENNReal.ofReal (2 * (d : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(η * d / 4))) +
        ENNReal.ofReal (Real.exp (-(6 / 5) * d))) +
      (ENNReal.ofReal (Real.exp (-(d : ℝ) * (3 / 4 : ℝ)^2 / 4)) +
        ENNReal.ofReal (Real.exp (-2 * d * (ρ / 4)^2))) +
      (ENNReal.ofReal (Real.exp (-(d : ℝ) / 2 * (1 - Real.log 2))) +
        ENNReal.ofReal (2 * Real.exp (-((d : ℝ) * (η/2)^2 / 8)))) +
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η)) *
        (2 * M * Real.exp (d * binaryEntropyNats ρ))) := by
  classical
  intro E ν μ c obs est
  let D := Fin d → E
  let X := Fin d → ℝ
  let A := @realSensingMatrix d d
  let w (p : D × X) := A p.1 *ᵥ p.2
  let S : Set (D × X) := {p | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ realEnergy (est p - σ • p.2) ≤ c*d}
  let q := ρ / 8 * Real.sqrt d
  let T : Set (D × X) := {p | ρ*d/2 < ((Finset.univ.filter (fun i : Fin d => |w p i| < q)).card : ℝ)}
  let Z : Set (D × X) := {p | ∃ i, w p i = 0}
  let V : Set (D × X) := {p | η * d < |realEnergy (w p) / d - realEnergy p.2|}
  let U := Z ∪ V
  let Δ := (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - η * d / 2
  let B₁ : Set D := {a | (A a).det = 0 ∨ Real.log |(A a).det| < Δ}
  let B₂ : Set D := {a | 6 * Real.sqrt d < ‖realSensingMap a‖}
  let B := B₁ ∪ B₂
  let L : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η)) *
    (2 * M * Real.exp (d * binaryEntropyNats ρ)))
  have hA : Measurable A := by unfold A realSensingMatrix; fun_prop
  have hwc : Continuous w := by
    change Continuous (fun (p : D × X) i => ∑ j, p.1 i j * p.2 j)
    dsimp only [D,E,X]
    fun_prop
  have hec : Continuous (@realEnergy d) := by unfold realEnergy; fun_prop
  have hobs : Measurable obs := measurable_realMagnitudeSign.comp hwc.measurable
  have hest : Measurable est := hdecode.comp (measurable_fst.prodMk
    ((measurable_fst.comp hobs).prodMk hencode))
  have hS : MeasurableSet S := by
    have hSet : S = {p | realEnergy (est p - p.2) ≤ c * (d : ℝ)} ∪
        {p | realEnergy (est p + p.2) ≤ c * (d : ℝ)} := by
      ext p
      constructor
      · rintro ⟨σ, rfl | rfl, hp⟩
        · exact Or.inl (by simpa using hp)
        · exact Or.inr (by simpa using hp)
      · intro hp
        rcases hp with h | h
        · exact ⟨1, Or.inl rfl, by simpa using h⟩
        · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    rw [hSet]
    exact (measurableSet_le (hec.measurable.comp (hest.sub measurable_snd)) measurable_const).union
      (measurableSet_le (hec.measurable.comp (hest.add measurable_snd)) measurable_const)
  have hT : MeasurableSet T := by
    let C : Set (X × E) := {p | |⟪p.2, (WithLp.toLp 2 p.1 : E)⟫_ℝ| < q}
    have hC : MeasurableSet C := measurableSet_lt (by dsimp [E,X]; fun_prop) measurable_const
    let H := {p : X × D | ρ*d/2 < countMembers (Prod.mk p.1 ⁻¹' C) p.2}
    have hH : MeasurableSet H := measurableSet_lt measurable_const (measurable_countMembers hC)
    have hEq : T = Prod.swap ⁻¹' H := by
      ext p
      simp only [T, Set.mem_ofPred_eq, Set.mem_preimage, H, countMembers, C, w,
        Prod.fst_swap, Prod.snd_swap, A, real_sensing_matrix_mulVec_eq_inner,
        Set.indicator_apply, Pi.one_apply, Set.mem_preimage, Set.mem_ofPred_eq,
        Finset.sum_boole]
    rw [hEq]
    exact hH.preimage measurable_swap
  have hZ : MeasurableSet Z := by
    have he : Z = ⋃ i : Fin d, {p | w p i = 0} := by ext p; simp [Z]
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_eq_fun ((measurable_pi_apply i).comp hwc.measurable) measurable_const
  have hV : MeasurableSet V := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    (((hec.measurable.comp hwc.measurable).div_const _).sub (hec.measurable.comp measurable_snd)))
  have hU : MeasurableSet U := hZ.union hV
  have hdet : Measurable (fun a : D => (A a).det) := continuous_id.matrix_det.measurable.comp hA
  have hB₁ : MeasurableSet B₁ := (measurableSet_eq_fun hdet measurable_const).union
    (measurableSet_lt ((continuous_abs.measurable.comp hdet).log) measurable_const)
  have hB₂ : MeasurableSet B₂ := by
    have hC : IsOpen B₂ := by
      have he : B₂ = ⋃ x : E, {a : D | (6 * Real.sqrt d) * ‖x‖ < ‖realSensingMap a x‖} := by
        ext a
        simp only [Set.mem_ofPred_eq, B₂, Set.mem_iUnion]
        constructor
        · intro ha
          by_contra hh
          push Not at hh
          exact (not_le_of_gt ha) ((realSensingMap a).opNorm_le_bound (by positivity) hh)
        · rintro ⟨x, hx⟩
          by_contra hh
          exact (not_le_of_gt hx) (((realSensingMap a).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (le_of_not_gt hh) (norm_nonneg _)))
      rw [he]
      exact isOpen_iUnion fun x =>
        isOpen_lt continuous_const (show Continuous (fun a : D => ‖realSensingMap a x‖) by
          dsimp [D,E,realSensingMap]
          fun_prop)
    exact hC.measurableSet
  have hB : MeasurableSet B := hB₁.union hB₂
  have hBbound : ν B ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(η * d / 4))) +
        ENNReal.ofReal (Real.exp (-(6 / 5) * d)) :=
    (measure_union_le B₁ B₂).trans (add_le_add
      (real_gaussian_likelihood_logdet_tail hd hη₀) (real_gaussian_opNorm_tail hd))
  have hZprob : (ν.prod μ) Z = 0 := by
    rw [Measure.prod_apply hZ]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_real_gaussian_sensing_det_ne_zero d] with a ha
    change μ {x | ∃ i, (A a *ᵥ x) i = 0} = 0
    rw [← show {x | ¬∀ i, (A a *ᵥ x) i ≠ 0} = {x | ∃ i, (A a *ᵥ x) i = 0} by
      ext x; simp]
    exact ae_iff.mp (ae_stdRealGaussianVec_image_nonzero (A a) ha)
  have hUbound : (ν.prod μ) U ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) / 2 * (1 - Real.log 2))) +
      ENNReal.ofReal (2 * Real.exp (-((d : ℝ) * (η/2)^2 / 8))) := by
    have h := measure_union_le (μ := ν.prod μ) Z V
    rw [hZprob, zero_add] at h
    exact h.trans (real_square_energy_cartesian_tail hd hη₀ hη₁)
  have hSect (a : D) (ha : a ∉ B) :
      μ (Prod.mk a ⁻¹' S) ≤ μ (Prod.mk a ⁻¹' T) + μ (Prod.mk a ⁻¹' U) + L := by
    have hdetGood : (A a).det ≠ 0 ∧ Δ ≤ Real.log |(A a).det| := by
      have H : a ∉ B₁ := fun h => ha (Or.inl h)
      exact ⟨fun h => H (Or.inl h), le_of_not_gt (fun h => H (Or.inr h))⟩
    have hopGood : ‖realSensingMap a‖ ≤ 6 * Real.sqrt d :=
      le_of_not_gt (fun h => ha (Or.inr h))
    let dec := fun z i => decode (a,z,i)
    let F := fun x => realMagnitudeSign (A a *ᵥ x)
    have hF : Measurable F := measurable_realMagnitudeSign.comp
      (Matrix.toLin' (A a)).continuous_of_finiteDimensional.measurable
    have hdec : Measurable (fun z i j => signBit ((A a *ᵥ dec z i) j)) := by
      apply Measurable.of_eval
      intro i
      change Measurable (fun z => (F (decode (a,z,i))).2)
      exact measurable_snd.comp (hF.comp (hdecode.comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))))
    have hc := real_square_fixed_design_converse (by omega : 0 < d) (A a) hdetGood.1
      (fun x => encode (a,x)) dec hdec hρ₀ hρ₁ (by norm_num : (0 : ℝ) < 6)
      (real_sensing_map_opNorm_energy a (by norm_num) hopGood) η
    have hGood := measurableSet_realFoldedLikelihoodEvent (A a) η
    have hsub : F ⁻¹' (realFoldedLikelihoodEvent (A a) η)ᶜ ⊆ Prod.mk a ⁻¹' U := by
      intro x hx
      by_cases hz : ∃ i, (A a *ᵥ x) i = 0
      · exact Or.inl hz
      · right
        have hne (i : Fin d) : (A a *ᵥ x) i ≠ 0 := fun h => hz ⟨i,h⟩
        by_contra he
        have hE : |realEnergy (A a *ᵥ x) / (d : ℝ) - realEnergy x| ≤ η*d :=
          le_of_not_gt he
        have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have he' : realEnergy (A a *ᵥ x) / (2 * (d : ℝ)) - realEnergy x / 2 ≤ η*d/2 := by
          have H := (le_abs_self _).trans hE
          rw [show (realEnergy (A a *ᵥ x) / (2 * (d : ℝ)) - realEnergy x / 2) =
            (realEnergy (A a *ᵥ x) / d - realEnergy x) / 2 by field_simp [hdR.ne']]
          exact div_le_div_of_nonneg_right H (by norm_num)
        exact hx ((real_folded_likelihood_source_iff (A a) hdetGood.1 x hne η).2
          ⟨hdetGood.2, he'⟩)
    have hbad := measure_mono (μ := μ) hsub
    rw [← Measure.map_apply hF hGood.compl] at hbad
    have hTpre : Prod.mk a ⁻¹' T =
        {x | ((Finset.univ.filter (fun i : Fin d => |(A a *ᵥ x) i| < q)).card : ℝ)
          ≤ ρ * d / 2}ᶜ := by
      ext x
      change ρ * (d : ℝ) / 2 <
        ((Finset.univ.filter (fun i : Fin d => |(A a *ᵥ x) i| < q)).card : ℝ) ↔
        ¬ ((Finset.univ.filter (fun i : Fin d => |(A a *ᵥ x) i| < q)).card : ℝ) ≤ ρ * d / 2
      exact not_le.symm
    have H :
        μ (Prod.mk a ⁻¹' S) ≤ μ (Prod.mk a ⁻¹' T) +
          (μ.map F) (realFoldedLikelihoodEvent (A a) η)ᶜ + L := by
      rw [hTpre]
      exact hc
    exact H.trans (by gcongr)
  change (ν.prod μ) S ≤ _
  refine (real_converse_average_over_design ν μ hS hT hU hB L hSect).trans ?_
  exact add_le_add_left (add_le_add (add_le_add hBbound
    (real_square_smallMagnitude_cartesian_tail hd hρ₀)) hUbound) L

/-- The finite collection of strictly positive decay rates has a positive
common smaller rate. -/
private theorem choose_smaller_decay_rate {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b < r i := by
  classical
  let S := Finset.univ.image r
  have hn : S.Nonempty := Finset.univ_nonempty.image r
  let a := S.min' hn
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hn)
  have ha : 0 < a := by change 0 < S.min' hn; rw [← hi]; exact hr i
  refine ⟨a / 2, by positivity, fun j => ?_⟩
  exact (show a / 2 < a by linarith).trans_le
    (Finset.min'_le S (r j) (Finset.mem_image_of_mem r (Finset.mem_univ j)))

/-- The exponential loss floor for real square Gaussian sensing with an
arbitrary deterministic finite side-information rule. -/
theorem real_gaussian_square_converse_eventually (R : ℝ) (hR₀ : 0 ≤ R)
    (hR₁ : R < 1 - 1 / (2 * Real.log 2)) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      let E := EuclideanSpace ℝ (Fin d)
      let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
      let μ := stdRealGaussianVec d
      ∀ (M : ℕ) (_ : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊)
        (encode : (Fin d → E) × (Fin d → ℝ) → Fin M)
        (decode : (Fin d → E) × ((Fin d → ℝ) × Fin M) → Fin d → ℝ)
        (_ : Measurable encode) (_ : Measurable decode),
        let obs (p : (Fin d → E) × (Fin d → ℝ)) :=
          realMagnitudeSign (realSensingMatrix p.1 *ᵥ p.2)
        let est (p : (Fin d → E) × (Fin d → ℝ)) := decode (p.1, (obs p).1, encode p)
        (ν.prod μ) {p | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ realEnergy (est p - σ • p.2) ≤ c*d} ≤
          ENNReal.ofReal (Real.exp (-b*d)) := by
  let η := (Real.log 2 - 1/2 - R * Real.log 2) / 3
  obtain ⟨hη₀, hη₁, ρ, hρ₀, hρ₁, hρEnt⟩ := real_converse_parameters R hR₀ hR₁
  let C : Fin 7 → ℝ := ![2, 1, 1, 1, 1, 2, 2]
  let p : Fin 7 → ℝ := ![5/4, 0, 0, 0, 0, 0, 0]
  let r : Fin 7 → ℝ :=
    ![η/4, 6/5, (3/4)^2/4, 2*(ρ/4)^2, (1 - Real.log 2)/2, (η/2)^2/8, η]
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  have hl : 0 < 1 - Real.log 2 := sub_pos.mpr hlog
  have hp (i : Fin 7) : 0 < r i := by
    have hη : 0 < η := hη₀
    fin_cases i
    · exact div_pos hη (by norm_num)
    · norm_num [r]
    · norm_num [r]
    · exact mul_pos (by norm_num) (sq_pos_of_pos (div_pos hρ₀ (by norm_num)))
    · exact div_pos hl (by norm_num)
    · exact div_pos (sq_pos_of_pos (div_pos hη (by norm_num))) (by norm_num)
    · exact hη
  obtain ⟨b, hb, hr⟩ := choose_smaller_decay_rate r hp
  let c := ρ * (ρ/8)^2 / (2 * (6 : ℝ)^2)
  refine ⟨c,b, by positivity,hb,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), real_converse_eventual_exponential_envelope C p r hr]
    with d hd hEnvelope
  intro E ν μ M hM encode decode hencode hdecode obs est
  have hM' : (M : ℝ) ≤ (2 : ℝ) ^ (R * (d : ℝ)) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (by positivity))
  have hPenalty := real_converse_rate_penalty hM' hρEnt
  have hF := real_gaussian_square_converse_finite hd hρ₀ hρ₁ hη₀
    (hη₁.le.trans (by norm_num)) encode decode hencode hdecode
  refine hF.trans ?_
  apply le_trans ?_ (ENNReal.ofReal_le_ofReal hEnvelope)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by fin_cases i <;> simp [C] <;> positivity)]
  simp only [C,p,r, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Real.rpow_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_one, one_mul,
    add_zero]
  have he₁ : -(d : ℝ) / 2 * (1 - Real.log 2) = -((1 - Real.log 2) / 2) * d := by ring
  have he₂ : -(η * (d : ℝ) / 4) = -(η / 4) * d := by ring
  have he₃ : -(d : ℝ) * (3 / 4 : ℝ)^2 / 4 = -((3 / 4 : ℝ)^2 / 4) * d := by ring
  have he₄ : -2 * (d : ℝ) * (ρ / 4)^2 = -(2 * (ρ / 4)^2) * d := by ring
  have he₅ : -((d : ℝ) * (η/2)^2 / 8) = -((η/2)^2/8) * d := by ring
  rw [he₁, he₂, he₃, he₄, he₅]
  simp only [← add_assoc]
  gcongr

/-- Independent row padding extends the square-design strong converse to
every rectangular real design with at most as many rows as signal coordinates. -/
theorem real_gaussian_converse_eventually (R : ℝ) (hR₀ : 0 ≤ R)
    (hR₁ : R < 1 - 1 / (2 * Real.log 2)) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      let E := EuclideanSpace ℝ (Fin d)
      let μ := stdRealGaussianVec d
      ∀ (m : ℕ) (_ : m ≤ d) (M : ℕ) (_ : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊)
        (encode : (Fin m → E) × (Fin d → ℝ) → Fin M)
        (decode : (Fin m → E) × ((Fin m → ℝ) × Fin M) → Fin d → ℝ)
        (_ : Measurable encode) (_ : Measurable decode),
        let ν := Measure.pi (fun _ : Fin m => stdGaussian E)
        let obs (p : (Fin m → E) × (Fin d → ℝ)) :=
          realMagnitudeSign (realSensingMatrix p.1 *ᵥ p.2)
        let est (p : (Fin m → E) × (Fin d → ℝ)) := decode (p.1, (obs p).1, encode p)
        (ν.prod μ) {p | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ realEnergy (est p - σ • p.2) ≤ c*d} ≤
          ENNReal.ofReal (Real.exp (-b*d)) := by
  obtain ⟨c,b,hc,hb,h⟩ := real_gaussian_square_converse_eventually R hR₀ hR₁
  refine ⟨c,b,hc,hb,?_⟩
  filter_upwards [h] with d hd
  intro E μ m hm M hM encode decode hE hD ν obs est
  let cutD (a : Fin d → E) (i : Fin m) := a (Fin.castLE hm i)
  let cutX (x : Fin d → ℝ) (i : Fin m) := x (Fin.castLE hm i)
  let padEnc (p : (Fin d → E) × (Fin d → ℝ)) := encode (cutD p.1,p.2)
  let padDec (p : (Fin d → E) × ((Fin d → ℝ) × Fin M)) :=
    decode (cutD p.1, cutX p.2.1, p.2.2)
  let S : Set ((Fin m → E) × (Fin d → ℝ)) := {p |
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ realEnergy (est p - σ • p.2) ≤ c*d}
  have hCutD : Measurable cutD := Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE hm i)
  have hCutX : Measurable cutX := Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE hm i)
  have hPadE : Measurable padEnc :=
    hE.comp ((hCutD.comp measurable_fst).prodMk measurable_snd)
  have hPadD : Measurable padDec := hD.comp ((hCutD.comp measurable_fst).prodMk
    ((hCutX.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  have hA : Continuous (fun p : (Fin m → E) × (Fin d → ℝ) => realSensingMatrix p.1 *ᵥ p.2) := by
    change Continuous (fun p : (Fin m → E) × (Fin d → ℝ) => fun i => ∑ j, p.1 i j * p.2 j)
    dsimp only [E]
    fun_prop
  have hObs : Measurable obs := measurable_realMagnitudeSign.comp hA.measurable
  have hEst : Measurable est := hD.comp (measurable_fst.prodMk
    ((measurable_fst.comp hObs).prodMk hE))
  have hEnergy : Continuous (@realEnergy d) := by unfold realEnergy; fun_prop
  have hS : MeasurableSet S := by
    have hEq : S = {p | realEnergy (est p - p.2) ≤ c * (d : ℝ)} ∪
        {p | realEnergy (est p + p.2) ≤ c * (d : ℝ)} := by
      ext p
      constructor
      · rintro ⟨σ, rfl | rfl, hp⟩
        · exact Or.inl (by simpa using hp)
        · exact Or.inr (by simpa using hp)
      · intro hp
        rcases hp with h | h
        · exact ⟨1, Or.inl rfl, by simpa using h⟩
        · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    rw [hEq]
    exact (measurableSet_le (hEnergy.measurable.comp (hEst.sub measurable_snd)) measurable_const).union
      (measurableSet_le (hEnergy.measurable.comp (hEst.add measurable_snd)) measurable_const)
  have hPad := iid_square_padding_preserves_success (stdGaussian E) μ hm S hS
  change (ν.prod μ) S ≤ _
  rw [← hPad]
  exact hd M hM padEnc padDec hPadE hPadD

/-- The real strong converse after conditioning on all encoder and decoder
randomness independent of the design and signal. -/
theorem real_gaussian_randomized_converse_eventually
    (R : ℝ) (hR₀ : 0 ≤ R) (hR₁ : R < 1 - 1 / (2 * Real.log 2)) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      let E := EuclideanSpace ℝ (Fin d)
      let μ := stdRealGaussianVec d
      ∀ (W : Type u) [MeasurableSpace W] (τ : Measure W) [IsProbabilityMeasure τ]
        (m : ℕ) (_ : m ≤ d) (M : ℕ) (_ : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊)
        (encode : W × ((Fin m → E) × (Fin d → ℝ)) → Fin M)
        (decode : W × ((Fin m → E) × ((Fin m → ℝ) × Fin M)) → Fin d → ℝ)
        (_ : Measurable encode) (_ : Measurable decode),
        let ν := Measure.pi (fun _ : Fin m => stdGaussian E)
        let obs (p : (Fin m → E) × (Fin d → ℝ)) :=
          realMagnitudeSign (realSensingMatrix p.1 *ᵥ p.2)
        let est (p : W × ((Fin m → E) × (Fin d → ℝ))) :=
          decode (p.1, p.2.1, (obs p.2).1, encode p)
        (τ.prod (ν.prod μ)) {p | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          realEnergy (est p - σ • p.2.2) ≤ c*d} ≤ ENNReal.ofReal (Real.exp (-b*d)) := by
  obtain ⟨c,b,hc,hb,h⟩ := real_gaussian_converse_eventually R hR₀ hR₁
  refine ⟨c,b,hc,hb,?_⟩
  filter_upwards [h] with d hd
  intro E μ W hW τ hτ m hm M hM encode decode hEncode hDecode ν obs est
  let D := Fin m → E
  let X := Fin d → ℝ
  let S : Set (W × (D × X)) := {p | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    realEnergy (est p - σ • p.2.2) ≤ c*d}
  have hA : Continuous (fun p : D × X => realSensingMatrix p.1 *ᵥ p.2) := by
    change Continuous (fun p : D × X => fun i => ∑ j, p.1 i j * p.2 j)
    dsimp only [D,E,X]
    fun_prop
  have hobs : Measurable obs := measurable_realMagnitudeSign.comp hA.measurable
  have hEst : Measurable est := hDecode.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (((measurable_fst.comp hobs).comp measurable_snd).prodMk hEncode)))
  have hEnergy : Continuous (@realEnergy d) := by unfold realEnergy; fun_prop
  have hS : MeasurableSet S := by
    have hEq : S = {p | realEnergy (est p - p.2.2) ≤ c * (d : ℝ)} ∪
        {p | realEnergy (est p + p.2.2) ≤ c * (d : ℝ)} := by
      ext p
      constructor
      · rintro ⟨σ, rfl | rfl, hp⟩
        · exact Or.inl (by simpa using hp)
        · exact Or.inr (by simpa using hp)
      · intro hp
        rcases hp with h | h
        · exact ⟨1, Or.inl rfl, by simpa using h⟩
        · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    rw [hEq]
    have hsig : Measurable (fun p : W × (D × X) => p.2.2) :=
      measurable_snd.comp measurable_snd
    exact (measurableSet_le (hEnergy.measurable.comp (hEst.sub hsig)) measurable_const).union
      (measurableSet_le (hEnergy.measurable.comp (hEst.add hsig)) measurable_const)
  have hSec (z : W) :
      (ν.prod μ) (Prod.mk z ⁻¹' S) ≤ ENNReal.ofReal (Real.exp (-b*d)) :=
    hd m hm M hM (fun p => encode (z,p)) (fun p => decode (z,p))
      (hEncode.comp (measurable_const.prodMk measurable_id))
      (hDecode.comp (measurable_const.prodMk measurable_id))
  have h := product_event_le_bad_add_conditional τ (ν.prod μ) hS
    (MeasurableSet.empty : MeasurableSet (∅ : Set W)) (fun z _ => hSec z)
  simpa only [measure_empty, zero_add] using h

/-- Theorem 2(b) in the independent-entry matrix model with normalized squared
loss and an arbitrary independent source of encoder and decoder randomness. -/
theorem real_gaussian_strong_converse
    (R : ℝ) (hR₀ : 0 ≤ R) (hR₁ : R < 1 - 1 / (2 * Real.log 2)) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (W : Type u) [MeasurableSpace W] (τ : Measure W) [IsProbabilityMeasure τ]
        (m : ℕ) (_ : m ≤ d) (M : ℕ) (_ : M ≤ ⌊(2 : ℝ) ^ (R * (d : ℝ))⌋₊)
        (encode : W × (Matrix (Fin m) (Fin d) ℝ × (Fin d → ℝ)) → Fin M)
        (decode : W × (Matrix (Fin m) (Fin d) ℝ × ((Fin m → ℝ) × Fin M)) → Fin d → ℝ)
        (_ : Measurable encode) (_ : Measurable decode),
        let ν := stdRealGaussianMat m d
        let μ := stdRealGaussianVec d
        let est (p : W × (Matrix (Fin m) (Fin d) ℝ × (Fin d → ℝ))) :=
          decode (p.1, p.2.1, (realMagnitudeSign (p.2.1 *ᵥ p.2.2)).1, encode p)
        (τ.prod (ν.prod μ)) {p |
          min (realEnergy (est p - p.2.2)) (realEnergy (est p + p.2.2)) / (d : ℝ) ≤ c} ≤
          ENNReal.ofReal (Real.exp (-b*d)) := by
  obtain ⟨c,b,hc,hb,h⟩ := real_gaussian_randomized_converse_eventually.{u} R hR₀ hR₁
  refine ⟨c,b,hc,hb,?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with d hd hdim
  intro W hW τ hτ m hm M hM encode decode hEncode hDecode ν μ est
  let E := EuclideanSpace ℝ (Fin d)
  let D := Fin m → E
  let X := Fin d → ℝ
  let A := @realSensingMatrix m d
  let νrow : Measure D := Measure.pi fun _ => stdGaussian E
  let f (p : W × (D × X)) := (p.1, A p.2.1, p.2.2)
  let g (p : W × (D × ((Fin m → ℝ) × Fin M))) := (p.1, A p.2.1, p.2.2)
  let z (p : W × (D × X)) :=
    (realMagnitudeSign (A p.2.1 *ᵥ p.2.2)).1
  let estRow (p : W × (D × X)) := (decode ∘ g) (p.1, p.2.1, z p, (encode ∘ f) p)
  let S := {p : W × (Matrix (Fin m) (Fin d) ℝ × X) |
    min (realEnergy (est p - p.2.2)) (realEnergy (est p + p.2.2)) / (d : ℝ) ≤ c}
  have hA : Measurable A := by unfold A realSensingMatrix; fun_prop
  have hA₀ : MeasurePreserving A νrow ν := ⟨hA, real_gaussian_sensing_matrix_law m d⟩
  have hMP : MeasurePreserving f (τ.prod (νrow.prod μ)) (τ.prod (ν.prod μ)) :=
    (MeasurePreserving.id τ).prod (hA₀.prod (MeasurePreserving.id μ))
  have hg : Measurable g := measurable_fst.prodMk
    ((hA.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have hSig : Measurable (fun p : W × (Matrix (Fin m) (Fin d) ℝ × X) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hB : Measurable (fun p : W × (Matrix (Fin m) (Fin d) ℝ × X) => p.2.1 *ᵥ p.2.2) := by
    change Measurable (fun p : W × (Matrix (Fin m) (Fin d) ℝ × X) =>
      fun i => ∑ j, p.2.1 i j * p.2.2 j)
    refine Measurable.of_eval fun i => Finset.measurable_sum _ fun j _ => ?_
    have hEntry : Measurable (fun A : Matrix (Fin m) (Fin d) ℝ => A i j) := by
      change Measurable (fun A : Fin m → Fin d → ℝ => A i j)
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact (hEntry.comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_pi_apply j).comp hSig)
  have hEst : Measurable est :=
    hDecode.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_realMagnitudeSign.comp hB)).prodMk hEncode)))
  have hEnergy : Measurable (@realEnergy d) := by unfold realEnergy; fun_prop
  have hS : MeasurableSet S := measurableSet_le
    (((hEnergy.comp (hEst.sub hSig)).min (hEnergy.comp (hEst.add hSig))).div_const _)
    measurable_const
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hEquiv : f ⁻¹' S = {p | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      realEnergy (estRow p - σ • p.2.2) ≤ c * (d : ℝ)} := by
    ext p
    change min (realEnergy (estRow p - p.2.2)) (realEnergy (estRow p + p.2.2)) / (d : ℝ) ≤ c ↔ _
    rw [div_le_iff₀ hdR, min_le_iff]
    constructor
    · intro hh
      rcases hh with h₁ | h₂
      · exact ⟨1, Or.inl rfl, by simpa using h₁⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h₂⟩
    · rintro ⟨σ, rfl | rfl, hh⟩
      · exact Or.inl (by simpa using hh)
      · exact Or.inr (by simpa using hh)
  change (τ.prod (ν.prod μ)) S ≤ _
  rw [← hMP.measure_preimage hS.nullMeasurableSet, hEquiv]
  exact hd W τ m hm M hM (encode ∘ f) (decode ∘ g) (hEncode.comp hMP.measurable) (hDecode.comp hg)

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
