import InfoTheory.Bridge.RateDistortion
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianQuantizedCodeConverse
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.QuantizedPullback
import Mathlib.MeasureTheory.Integral.Pi

/-! Pullback of finite Wyner--Ziv block codes to the continuous iid law. -/

noncomputable section

open MeasureTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.CascadeRateDistortion

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Decoding the finite side-information word inside an iid real source
block gives a measurable code. Continuous MSE increases by at most the
source quantizer error in root-mean-square units. -/
theorem gaussianWz_block_pullback {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass H] {n M : ℕ} (hn : 0 < n)
    (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (P : ProbDist (X × Y))
    (qX : ℝ → X) (qY : ℝ → Y) (hX : Measurable qX) (hY : Measurable qY)
    (xValue : X → ℝ) (hValue : H → ℝ)
    (hLaw : μ.map (fun z => (qX z.1,qY z.2)) = toMeasure P)
    (enc : (Fin n → X) → Fin M) (dec : Fin M → (Fin n → Y) → (Fin n → H))
    {η D : ℝ} (hη : 0 ≤ η)
    (hL : MemLp (fun z : ℝ × ℝ => z.1 - xValue (qX z.1)) 2 μ)
    (hQuant : (∫ z : ℝ × ℝ, (z.1 - xValue (qX z.1)) ^ 2 ∂μ) ≤ η ^ 2)
    (hCode : ∑ xy : Fin n → X × Y, (iidDist P n).pmf xy * blockDist
      (cascadeRealSquaredDistortion xValue hValue) (fun i => (xy i).1)
        (dec (enc (fun i => (xy i).1)) (fun i => (xy i).2)) ≤ D) :
    let f (s : Fin n → ℝ) := enc (qX ∘ s)
    let g (m : Fin M) (y : Fin n → ℝ) := hValue ∘ dec m (qY ∘ y)
    let ν := Measure.pi (fun _ : Fin n => μ)
    (Measurable f) ∧ (∀ m, Measurable (g m)) ∧
      (∫ z : Fin n → ℝ × ℝ, ∑ i, ((z i).1 -
        g (f (fun j => (z j).1)) (fun j => (z j).2) i)^2 ∂ν) / (n : ℝ) ≤
        (Real.sqrt D + η)^2 := by
  intro f g ν
  let Q (z : Fin n → ℝ × ℝ) (i : Fin n) := (qX (z i).1, qY (z i).2)
  let S (z : Fin n → ℝ × ℝ) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => (z i).1)
  let S' (z : Fin n → ℝ × ℝ) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => xValue (qX (z i).1))
  let R (w : Fin n → X × Y) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => hValue (dec (enc (fun j => (w j).1)) (fun j => (w j).2) i))
  let E (w : Fin n → X × Y) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => xValue (w i).1) - R w
  have hQ : Measurable Q :=
    measurable_pi_iff.mpr fun i => ((hX.comp measurable_fst).prodMk (hY.comp measurable_snd)).comp
      (measurable_pi_apply i)
  have hF : Measurable f := (measurable_of_finite enc).comp
    (measurable_pi_iff.mpr fun i => hX.comp (measurable_pi_apply i))
  have hG (m : Fin M) : Measurable (g m) :=
    (measurable_of_finite (fun t => hValue ∘ dec m t)).comp
      (measurable_pi_iff.mpr fun i => hY.comp (measurable_pi_apply i))
  have hE : Measurable E := measurable_of_finite _
  obtain ⟨B, hB⟩ : BddAbove (Set.range (fun w => ‖E w‖)) := (Set.finite_range _).bddAbove
  have hBound : MemLp (E ∘ Q) 2 ν := MemLp.of_bound (hE.comp hQ).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z => hB ⟨Q z, rfl⟩)
  have hNm (z : Fin n → ℝ × ℝ) : ‖S z - S' z‖ ^ 2 =
      ∑ i, ((z i).1 - xValue (qX (z i).1)) ^ 2 := EuclideanSpace.real_norm_sq_eq _
  have hMeas : Measurable (fun z => S z - S' z) := by
    have h := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
    exact (h.comp (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i))).sub
      (h.comp (measurable_pi_iff.mpr fun i =>
        (measurable_of_finite xValue).comp (hX.comp (measurable_fst.comp (measurable_pi_apply i)))))
  have hI (i : Fin n) : Integrable (fun z : Fin n → ℝ × ℝ => ((z i).1 - xValue (qX (z i).1)) ^ 2) ν :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hL.integrable_sq
  have hQuantL : MemLp (fun z => S z - S' z) 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2 ?_
    simp_rw [hNm]
    exact integrable_finsetSum _ fun i _ => hI i
  have hQuantSq : (∫ z, ‖S z - S' z‖ ^ 2 ∂ν) / (n : ℝ) ≤ η^2 := by
    simp_rw [hNm]
    rw [integral_finsetSum _ (fun i _ => hI i)]
    have hCoord (i : Fin n) : (∫ z : Fin n → ℝ × ℝ, ((z i).1 - xValue (qX (z i).1)) ^ 2 ∂ν) =
        ∫ w : ℝ × ℝ, (w.1 - xValue (qX w.1)) ^ 2 ∂μ := by
      have h : MeasurePreserving (fun z : Fin n → ℝ × ℝ => z i) ν μ :=
        measurePreserving_eval (fun _ : Fin n => μ) i
      have hf : AEStronglyMeasurable (fun w : ℝ × ℝ => (w.1 - xValue (qX w.1)) ^ 2)
          (ν.map (fun z => z i)) := by
        rw [h.map_eq]
        exact hL.integrable_sq.aestronglyMeasurable
      rw [← integral_map h.measurable.aemeasurable hf, h.map_eq]
    simp_rw [hCoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    exact hQuant
  have hCodeSq : (∫ z, ‖E (Q z)‖ ^ 2 ∂ν) / (n : ℝ) ≤ D := by
    rw [← integral_div]
    have h := cascade_quantized_block_expectation μ n qX qY hX hY P hLaw (fun w => ‖E w‖^2 / (n : ℝ))
    rw [h]
    simpa only [iidDist, piProdDist, E, R, EuclideanSpace.real_norm_sq_eq, blockDist,
      cascadeRealSquaredDistortion, div_eq_inv_mul, mul_one, WithLp.ofLp_sub,
      Pi.sub_apply, WithLp.ofLp_toLp] using hCode
  have h := cascade_quadratic_pullback S S' (R ∘ Q) hη hBound hQuantL hCodeSq hQuantSq
  refine ⟨hF, hG, ?_⟩
  simpa only [S, R, Q, f, g, Function.comp_def, EuclideanSpace.real_norm_sq_eq,
    WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp] using h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
