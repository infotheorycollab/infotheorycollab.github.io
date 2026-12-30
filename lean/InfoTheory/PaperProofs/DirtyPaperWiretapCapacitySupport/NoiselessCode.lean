import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NoiselessModulation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NoiselessLeakage
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateFreeGap
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ZeroCapacity

/-! An explicit peak-power code for the positive-power noiseless-Bob branch. -/

open Filter MeasureTheory ProbabilityTheory InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

namespace GaussianWiretapBlockCode

private abbrev Observation (n : ℕ) := Fin (n + 1) → ℝ
private abbrev Source (n m : ℕ) := Fin (m + 1) × Observation n
private abbrev NoiselessSample (n m : ℕ) := Source n m × (Observation n × Observation n)

private def offsetVector {n m : ℕ} (d : ℝ) (p : Source n m) : Observation n :=
  Fin.cons (noiselessOffset d p.1 (p.2 0)) 0

private theorem measurable_offsetVector {n m : ℕ} (d : ℝ) :
    Measurable (offsetVector (n := n) (m := m) d) := by
  apply measurable_pi_iff.mpr
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [offsetVector, Fin.cons_zero]
    have hstate : Measurable (fun p : Source n m => p.2 0) :=
      (measurable_pi_apply (0 : Fin (n + 1))).comp measurable_snd
    let f : Source n m → Fin (m + 1) × ℝ := fun p => (p.1, p.2 0)
    have hf : Measurable f := measurable_fst.prodMk hstate
    change Measurable ((fun q : Fin (m + 1) × ℝ => noiselessOffset d q.1 q.2) ∘ f)
    exact (noiselessOffset_measurable (M := m + 1) d).comp hf
  | succ j =>
    simp only [offsetVector, Fin.cons_succ, Pi.zero_apply]
    exact measurable_const

private theorem offsetVector_power_le {n m : ℕ} {d : ℝ} (hd : 0 ≤ d) (p : Source n m) :
    (∑ i, offsetVector d p i ^ 2) ≤ d ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp only [offsetVector, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]
  have hp := abs_noiselessOffset_le hd p.1 (p.2 0)
  nlinarith [sq_abs (noiselessOffset d p.1 (p.2 0)), abs_nonneg (noiselessOffset d p.1 (p.2 0))]

private def sourceLaw (n m : ℕ) (Q : ℝ) : Measure (Source n m) :=
  (toMeasure ProbDist.uniform).prod (heatNoise (n + 1) Q)

private instance (n m : ℕ) (Q : ℝ) : IsProbabilityMeasure (sourceLaw n m Q) := by
  unfold sourceLaw
  infer_instance

private def sampleLaw (n m : ℕ) (Q B : ℝ) : ProbabilityMeasure (NoiselessSample n m) :=
  ⟨(sourceLaw n m Q).prod ((heatNoise (n + 1) 0).prod (heatNoise (n + 1) B)), inferInstance⟩

/-- A code with any finite message count and a pointwise energy cap `d²`. -/
def noiselessRateCode (n m : ℕ) {P d : ℝ} (Q B : ℝ) (hd : 0 ≤ d)
    (hpower : d ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * P) : GaussianWiretapBlockCode (n + 1) P Q 0 B := by
  let μ := (sampleLaw n m Q B).toMeasure
  have hm : μ.map Prod.fst = sourceLaw n m Q := by
    change (Measure.prod _ _).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hz : μ.map Prod.snd = (heatNoise (n + 1) 0).prod (heatNoise (n + 1) B) := by
    change (Measure.prod _ _).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  let cost := fun p : NoiselessSample n m => ∑ i, offsetVector d p.1 i ^ 2
  have hcost : Measurable cost := Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp (measurable_offsetVector d)).comp measurable_fst).pow_const _
  have hnonneg (p : NoiselessSample n m) : 0 ≤ cost p := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbounded (p : NoiselessSample n m) : cost p ≤ d ^ 2 := offsetVector_power_le hd p.1
  have hint : Integrable cost μ := (integrable_const (d ^ 2)).mono' hcost.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg p)] using hbounded p)
  refine
    { extraMessages := m
      Sample := NoiselessSample n m
      law := sampleLaw n m Q B
      Seed := Unit
      msg := Prod.fst ∘ Prod.fst
      state := Prod.snd ∘ Prod.fst
      seed := fun _ => ()
      noiseY := Prod.fst ∘ Prod.snd
      noiseZ := Prod.snd ∘ Prod.snd
      msg_measurable := measurable_fst.comp measurable_fst
      state_measurable := measurable_snd.comp measurable_fst
      seed_measurable := measurable_const
      noiseY_measurable := measurable_fst.comp measurable_snd
      noiseZ_measurable := measurable_snd.comp measurable_snd
      msg_uniform := ?_
      state_gaussian := ?_
      noiseY_gaussian := ?_
      noiseZ_gaussian := ?_
      msg_indep_state := ?_
      seed_indep := indepFun_const_left _ _
      receiver_indep := ?_
      noise_indep := ?_
      encode := fun p => offsetVector d (p.1, p.2.1)
      encode_measurable := (measurable_offsetVector d).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      square_integrable := hint
      average_power := ?_
      decode := fun y => noiselessIndex (m + 1) d (y 0)
      decode_measurable := (noiselessIndex_measurable (m + 1) d).comp (measurable_pi_apply 0) }
  · rw [← Measure.map_map measurable_fst measurable_fst, hm, sourceLaw, Measure.map_fst_prod,
      measure_univ, one_smul]
  · rw [← Measure.map_map measurable_snd measurable_fst, hm, sourceLaw, Measure.map_snd_prod,
      measure_univ, one_smul]
  · rw [← Measure.map_map measurable_fst measurable_snd, hz, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [← Measure.map_map measurable_snd measurable_snd, hz, Measure.map_snd_prod, measure_univ, one_smul]
  · apply (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp measurable_fst).aemeasurable
      (measurable_snd.comp measurable_fst).aemeasurable).2
    change μ.map Prod.fst = (μ.map (Prod.fst ∘ Prod.fst)).prod (μ.map (Prod.snd ∘ Prod.fst))
    rw [← Measure.map_map measurable_fst measurable_fst, ← Measure.map_map measurable_snd measurable_fst,
      hm, sourceLaw, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
      one_smul, one_smul]
  · exact indepFun_prod (μ := sourceLaw n m Q)
      (ν := (heatNoise (n + 1) 0).prod (heatNoise (n + 1) B))
      (by fun_prop : Measurable (fun p : Source n m => (p.1, p.2, ()))) measurable_id
  · apply (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp measurable_snd).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable).2
    change μ.map Prod.snd = (μ.map (Prod.fst ∘ Prod.snd)).prod (μ.map (Prod.snd ∘ Prod.snd))
    rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.map_map measurable_snd measurable_snd,
      hz, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  · apply (div_le_iff₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ))).2
    calc
      ∫ p, cost p ∂μ ≤ ∫ _ : NoiselessSample n m, d ^ 2 ∂μ :=
        integral_mono hint (integrable_const _) hbounded
      _ = d ^ 2 := by simp
      _ ≤ P * ((n + 1 : ℕ) : ℝ) := by simpa [mul_comm] using hpower

/-- On the physical Gaussian block channel this code decodes with probability
one, obeys the peak constraint, and bounds Eve's unnormalized leakage. -/
theorem noiselessRateCode_exact (n m : ℕ) {P d : ℝ} (Q : ℝ) {B : ℝ}
    (hB : 0 < B) (hd : 0 < d) (hpower : d ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * P) :
    let c := noiselessRateCode n m Q B hd.le hpower
    c.extraMessages = m ∧ c.error = 0 ∧
      (blockMutualInformation c.eveLaw).toReal ≤ d ^ 2 / (2 * B) ∧
      ∀ ω, (∑ i, c.signal ω i ^ 2) ≤ ((n + 1 : ℕ) : ℝ) * P := by
  intro c
  have hS : Measurable c.signal := c.encode_measurable.comp
    (c.msg_measurable.prodMk (c.state_measurable.prodMk c.seed_measurable))
  have hY : c.noiseY =ᵐ[c.law.toMeasure] 0 :=
    zeroState_ae c.law.toMeasure c.noiseY_measurable c.noiseY_gaussian
  refine ⟨rfl, ?_, ?_, fun p => (offsetVector_power_le hd.le p.1).trans hpower⟩
  · have hm : Measurable (fun ω => (c.msg ω, c.signal ω + c.state ω + c.noiseY ω)) :=
      c.msg_measurable.prodMk ((hS.add c.state_measurable).add c.noiseY_measurable)
    have ht : MeasurableSet {p : Fin (c.extraMessages + 1) × Observation n | c.decode p.2 ≠ p.1} :=
      (measurableSet_eq_fun (c.decode_measurable.comp measurable_snd) measurable_fst).compl
    rw [error, blockError, bobLaw, measureReal_def, Measure.map_apply hm ht]
    have hgood : ∀ᵐ p ∂c.law.toMeasure, c.decode (c.signal p + c.state p + c.noiseY p) = c.msg p := by
      filter_upwards [hY] with p hp
      change c.noiseY p = 0 at hp
      simp only [hp, add_zero]
      change noiselessIndex (m + 1) d ((offsetVector d p.1) 0 + p.1.2 0) = p.1.1
      rw [offsetVector, Fin.cons_zero, add_comm (noiselessOffset d p.1.1 (p.1.2 0))]
      exact noiselessIndex_offset hd p.1.1 (p.1.2 0)
    have hnull : c.law.toMeasure {p | c.decode (c.signal p + c.state p + c.noiseY p) ≠ c.msg p} = 0 :=
      ae_iff.mp hgood
    change (c.law.toMeasure {p | c.decode (c.signal p + c.state p + c.noiseY p) ≠ c.msg p}).toReal = 0
    rw [hnull, ENNReal.toReal_zero]
  · let V := Observation n
    let P₀ := sourceLaw n m Q
    let Y := heatNoise (n + 1) 0
    let Z := heatNoise (n + 1) B
    let f : Source n m → V := fun p => offsetVector d p + p.2
    have hf : Measurable f := (measurable_offsetVector d).add measurable_snd
    have hg : Measurable (fun p : Source n m × V => (p.1.1, f p.1 + p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((hf.comp measurable_fst).add measurable_snd)
    have hm : (P₀.prod (Y.prod Z)).map (Prod.map id Prod.snd) = P₀.prod Z := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_snd_prod,
        measure_univ, one_smul]
    have he : c.eveLaw = (P₀.prod Z).map (fun p => (p.1.1, f p.1 + p.2)) := by
      rw [← hm, Measure.map_map hg (measurable_id.prodMap measurable_snd)]
      rfl
    rw [he]
    have hrest (p : Source n m) (i : Fin n) : f p i.succ = p.2 i.succ := by
      simp [f, offsetVector]
    have hbound (p : Source n m) : |f p 0 - p.2 0| ≤ d := by
      simpa [f, offsetVector] using abs_noiselessOffset_le hd.le p.1 (p.2 0)
    have hle := noiselessModulation_eveInformation (toMeasure ProbDist.uniform)
      (heatNoise (n + 1) Q) hf hrest hB hbound
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle'

end GaussianWiretapBlockCode

end

open Lean in
run_cmd do
  for decl in #[``GaussianWiretapBlockCode.noiselessRateCode, ``GaussianWiretapBlockCode.noiselessRateCode_exact] do
    let axioms ← collectAxioms decl
    let bad := axioms.filter (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound)
    unless bad.isEmpty do
      throwError "{decl} depends on disallowed axioms: {bad}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
