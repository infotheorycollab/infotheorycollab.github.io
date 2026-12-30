import InfoTheory.PaperProofs.UncoupledLdpcBecClosure

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

variable {Y : Type*} [MeasurableSpace Y]

private theorem tagged_density (μ : Measure Y) (i : Fin 3)
    {f : Fin 3 × Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.map (Prod.mk i)).withDensity f =
      (μ.withDensity (fun y => f (i,y))).map (Prod.mk i) := by
  have hi : Measurable (Prod.mk i : Y → Fin 3 × Y) := by fun_prop
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hi hs, withDensity_apply _ (hi hs),
    setLIntegral_map hs hf hi]

private theorem bec_variable_output (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (b : BinaryObservation Y) :
    ((binaryErasure p hp).variableNode b).outputLaw =
      ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-p)) • b.plus.map (Prod.mk (0 : Fin 3)) +
      ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-p)) • b.minus.map (Prod.mk (1 : Fin 3)) +
      ENNReal.ofReal p • b.outputLaw.map (Prod.mk (2 : Fin 3)) := by
  have h : Measurable (Prod.mk (2 : Fin 3) : Y → Fin 3 × Y) := by fun_prop
  simp only [outputLaw, binaryErasure, variableNode, Measure.add_prod, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.map_smul _ h.aemeasurable, Measure.map_add _ _ h,
    smul_add, smul_smul]
  rw [mul_comm (ENNReal.ofReal p)]
  abel

theorem bec_variable_reliability (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (b : BinaryObservation Y) :
    let a := (binaryErasure p hp).variableNode b
    a.reliability =ᵐ[a.outputLaw] fun z => if z.1 = 2 then b.reliability z.2 else 1 := by
  let a := (binaryErasure p hp).variableNode b
  let f (z : Fin 3 × Y) : ℝ≥0∞ :=
    if z.1 = 2 then b.plusDensity z.2 else if z.1 = 0 then 2 else 0
  have hf : Measurable f := by
    unfold f
    exact Measurable.ite (by measurability) (b.measurable_plusDensity.comp measurable_snd)
      (Measurable.ite (by measurability) measurable_const measurable_const)
  have he : a.outputLaw.withDensity f = a.plus := by
    rw [show a.outputLaw = _ from bec_variable_output p hp b]
    simp only [withDensity_add_measure, withDensity_smul_measure, tagged_density _ _ hf]
    have f0 : (fun y : Y => f (0,y)) = fun _ => 2 := rfl
    have f1 : (fun y : Y => f (1,y)) = fun _ => 0 := rfl
    have f2 : (fun y : Y => f (2,y)) = b.plusDensity := rfl
    simp only [f0, f1, f2, withDensity_const, withDensity_plusDensity, zero_smul,
      Measure.map_zero, smul_zero, add_zero, Measure.map_smul _ (show Measurable (Prod.mk (0 : Fin 3) : Y → Fin 3 × Y) by fun_prop).aemeasurable, smul_smul]
    rw [mul_assoc _ _ 2, mul_comm (ENNReal.ofReal (1-p)) 2, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    simp only [a, variableNode, binaryErasure, Measure.add_prod, Measure.prod_smul_left,
      Measure.dirac_prod]
  have h := Measure.rnDeriv_withDensity a.outputLaw hf
  rw [he] at h
  have hd : ∀ᵐ z ∂a.outputLaw, z.1 = 2 → (b.plusDensity z.2).toReal = 1 + b.posteriorMean z.2 := by
    rw [show a.outputLaw = _ from bec_variable_output p hp b]
    simp only [ae_add_measure_iff]
    refine ⟨⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩,
      Measure.ae_smul_measure ?_ _⟩
    all_goals rw [(measurableEmbedding_prodMk_left _).ae_map_iff]
    · simp
    · simp
    · exact b.density_toReal.mono fun y hy _ => hy.1
  change a.reliability =ᵐ[a.outputLaw] _
  filter_upwards [h, hd, a.density_toReal] with z hz hdz haz
  change a.plusDensity z = f z at hz
  have hm := haz.1
  rw [hz] at hm
  unfold reliability
  by_cases h2 : z.1 = 2
  · simp only [f, h2, ite_true, hdz h2] at hm ⊢
    rw [add_left_cancel hm]
  · simp only [f, h2, ite_false] at hm ⊢
    split at hm <;> norm_num at hm
    · rw [show a.posteriorMean z = 1 by linarith, abs_one]
    · rw [show a.posteriorMean z = -1 by linarith, abs_neg, abs_one]

theorem bec_variable_integral (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (b : BinaryObservation Y) (g : ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable (fun y => g (b.reliability y)) b.outputLaw) :
    (∫ z, g (((binaryErasure p hp).variableNode b).reliability z)
      ∂((binaryErasure p hp).variableNode b).outputLaw) =
    (1-p) * g 1 + p * ∫ y, g (b.reliability y) ∂b.outputLaw := by
  let F (z : Fin 3 × Y) := g (if z.1 = 2 then b.reliability z.2 else 1)
  have hF : Measurable F := hg.comp (Measurable.ite (by measurability)
    (b.measurable_reliability.comp measurable_snd) measurable_const)
  have h0 : Integrable F (b.plus.map (Prod.mk (0 : Fin 3))) := by
    rw [integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]
    simp [Function.comp_def, F]
  have h1 : Integrable F (b.minus.map (Prod.mk (1 : Fin 3))) := by
    rw [integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]
    simp [Function.comp_def, F]
  have h2 : Integrable F (b.outputLaw.map (Prod.mk (2 : Fin 3))) := by
    rw [integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]
    simpa [Function.comp_def, F] using hi
  rw [integral_congr_ae ((bec_variable_reliability p hp b).mono fun z hz => congrArg g hz),
    bec_variable_output]
  have ht : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-p) ≠ ∞ := by finiteness
  rw [integral_add_measure ((h0.smul_measure ht).add_measure (h1.smul_measure ht))
      (h2.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (h0.smul_measure ht) (h1.smul_measure ht)]
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable,
    integral_map (by fun_prop) hF.aestronglyMeasurable,
    integral_map (by fun_prop) hF.aestronglyMeasurable]
  simp [F]
  ring

theorem moment_bec_variable (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (b : BinaryObservation Y) (k : ℕ) :
    ((binaryErasure p hp).variableNode b).moment k = 1-p + p * b.moment k := by
  simpa only [moment, one_pow, mul_one] using
    bec_variable_integral p hp b (fun x => x ^ (2*k)) (by fun_prop)
      (b.integrable_reliability_pow _)

private theorem append_erased (a : BinaryObservation Y) :
    a.DegradesTo (a.variableNode (binaryErasure 1 (by norm_num))) := by
  rw [variableNode_binaryErasure_one]
  let f (y : Y) := (y, (2 : Fin 3))
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨Kernel.deterministic f hf, inferInstance, ?_, ?_⟩
  all_goals rw [Measure.deterministic_comp_eq_map hf]; rfl

private theorem reliability_erased (x : Fin 3) :
    (binaryErasure 1 (by norm_num)).reliability x = 0 := by
  simp [reliability, posteriorMean, plusDensity, minusDensity, binaryErasure]

theorem moment_binaryErasure (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (hk : 0 < k) : (binaryErasure p hp).moment k = 1-p := by
  let a := binaryErasure p hp
  let b := binaryErasure 1 (by norm_num)
  have he := le_antisymm (moment_le_of_degradesTo (variableNode_degradesTo_first a b) k)
    (moment_le_of_degradesTo (append_erased a) k)
  have hb : b.moment k = 0 := by
    simp [moment, b, reliability_erased, zero_pow (by omega : 2*k ≠ 0)]
  rw [he, moment_bec_variable, hb, mul_zero, add_zero]

theorem bhattacharyya_binaryErasure (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (binaryErasure p hp).bhattacharyya = p := by
  let a := binaryErasure p hp
  let b := binaryErasure 1 (by norm_num)
  have he := le_antisymm (bhattacharyya_le_of_degradesTo (append_erased a))
    (bhattacharyya_le_of_degradesTo (variableNode_degradesTo_first a b))
  rw [he]
  simpa [bhattacharyya, b, reliability_erased] using
    bec_variable_integral p hp b (fun x => Real.sqrt (1-x^2)) (by fun_prop)
      b.integrable_bhattacharyyaKernel

/-- Positive even moments determine the erasure entropy, including both endpoints. -/
theorem entropy_of_erasure_moments (a : BinaryObservation Y) (p : ℝ)
    (ha : ∀ k : ℕ, 0 < k → a.moment k = 1-p) : a.entropy = p := by
  have h := a.hasSum_entropy_moment
  simp only [ha _ (Nat.succ_pos _)] at h
  have he := h.unique (hasSum_entropyCoefficient.mul_right (1-p))
  linarith

theorem moment_bec_check (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (hk : 0 < k) :
    ((binaryErasure p hp).check (binaryErasure q hq)).moment k = (1-p)*(1-q) := by
  rw [moment_check, moment_binaryErasure p hp k hk, moment_binaryErasure q hq k hk]

theorem bec_node_entropies (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    ((binaryErasure p hp).variableNode (binaryErasure q hq)).entropy = p*q ∧
    ((binaryErasure p hp).check (binaryErasure q hq)).entropy = 1-(1-p)*(1-q) := by
  constructor
  · apply entropy_of_erasure_moments
    intro k hk
    rw [moment_bec_variable, moment_binaryErasure q hq k hk]
    ring
  · apply entropy_of_erasure_moments
    intro k hk
    rw [moment_bec_check p q hp hq k hk]
    ring

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``bec_variable_reliability, ``bec_variable_integral,
      ``moment_bec_variable, ``moment_binaryErasure, ``bhattacharyya_binaryErasure,
      ``entropy_of_erasure_moments, ``moment_bec_check, ``bec_node_entropies] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
