import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.DiscreteSideInformation
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalConverse
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.SatoConverse
import Lean.Util.CollectAxioms

/-! Weak secrecy transfer when Eve's normalized equivocation about the discrete sum vanishes. -/

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

namespace Code

variable {n : ℕ} (code : Code n)

/-- A countable alphabet with a measurable one-to-one labeling of the actual channel sum. -/
structure DiscreteSum where
  alphabet : Type
  [measurableAlphabet : MeasurableSpace alphabet]
  [countableAlphabet : Countable alphabet]
  [standardAlphabet : StandardBorelSpace alphabet]
  [nonemptyAlphabet : Nonempty alphabet]
  label : ((Fin (code.m + 1) × Block n) × Block n) → alphabet
  value : alphabet → Block n
  label_measurable : Measurable label
  value_embedding : MeasurableEmbedding value
  value_label : ∀ᵐ p ∂code.transmissionLaw, value (label p) = p.1.2 + p.2

attribute [instance] DiscreteSum.measurableAlphabet DiscreteSum.countableAlphabet
  DiscreteSum.standardAlphabet DiscreteSum.nonemptyAlphabet

namespace DiscreteSum

/-- Any countable support of the sum gives an exact discrete labeling. The reference
label outside that support lies on an event of probability zero. -/
def of_support (support : Set (Block n)) (hCount : support.Countable)
    (hAe : ∀ᵐ p ∂code.transmissionLaw, p.1.2 + p.2 ∈ support) : code.DiscreteSum := by
  classical
  have hSupport : MeasurableSet support := hCount.measurableSet
  let p := Classical.choose hAe.exists
  let u₀ : support := ⟨p.1.2 + p.2, Classical.choose_spec hAe.exists⟩
  let X := (Fin (code.m + 1) × Block n) × Block n
  let sumValue : X → Block n := fun q => q.1.2 + q.2
  have hSum : Measurable sumValue := by fun_prop
  let project : X → Block n :=
    fun q => if sumValue q ∈ support then sumValue q else u₀
  have hProject : Measurable project :=
    Measurable.ite (hSupport.preimage hSum) hSum measurable_const
  have hIn (q : X) : project q ∈ support := by
    unfold project
    split_ifs with h
    · exact h
    · exact u₀.property
  refine { alphabet := support
           measurableAlphabet := inferInstance
           countableAlphabet := hCount.to_subtype
           standardAlphabet := hSupport.standardBorel
           nonemptyAlphabet := ⟨u₀⟩
           label := fun q => ⟨project q, hIn q⟩
           value := Subtype.val
           label_measurable := hProject.subtype_mk
           value_embedding := MeasurableEmbedding.subtype_coe hSupport
           value_label := ?_ }
  filter_upwards [hAe] with q hq
  exact ite_eq_left hq

variable {code} (sum : code.DiscreteSum)

private def observationMap (τ : ℝ) :
    (((Fin (code.m + 1) × Block n) × Block n) × Block n) →
      (Fin (code.m + 1) × Block n) × sum.alphabet :=
  fun p => ((p.1.1.1, p.1.1.2 + p.1.2 + τ • p.2), sum.label p.1)

private theorem measurable_observationMap (τ : ℝ) : Measurable (sum.observationMap τ) := by
  unfold observationMap
  exact (by fun_prop : Measurable fun p : ((Fin (code.m + 1) × Block n) × Block n) × Block n =>
    (p.1.1.1, p.1.1.2 + p.1.2 + τ • p.2)).prodMk (sum.label_measurable.comp measurable_fst)

/-- The joint law of the message, Eve's noisy observation, and the discrete sum label. -/
def observation (τ : ℝ) : Measure ((Fin (code.m + 1) × Block n) × sum.alphabet) :=
  (code.transmissionLaw.prod (standardNoise n)).map (sum.observationMap τ)

instance (τ : ℝ) : IsProbabilityMeasure (sum.observation τ) :=
  (Measure.isProbabilityMeasure_map_iff (sum.measurable_observationMap τ).aemeasurable).mpr inferInstance

/-- Eve's conditional entropy of the discrete sum. -/
def equivocation (τ : ℝ) : ℝ≥0∞ :=
  discreteConditionalEntropy ((sum.observation τ).map (fun p => (p.1.2, p.2)))

private theorem observation_fst (τ : ℝ) :
    (sum.observation τ).fst = code.messageObservation 1 τ := by
  unfold observation Code.messageObservation Measure.fst
  rw [Measure.map_map measurable_fst (sum.measurable_observationMap τ)]
  simp only [Function.comp_def, observationMap, one_smul]

private theorem observation_map_label (τ : ℝ) :
    ((sum.observation τ).map (fun p => (p.1.1, p.2))).map (Prod.map id sum.value) =
      code.messageObservation 1 0 := by
  have hproj : Measurable (fun p : (Fin (code.m + 1) × Block n) × sum.alphabet => (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  unfold observation Code.messageObservation
  rw [Measure.map_map hproj (sum.measurable_observationMap τ),
    Measure.map_map (measurable_id.prodMap sum.value_embedding.measurable)
      (hproj.comp (sum.measurable_observationMap τ))]
  apply Measure.map_congr
  have hlabel : ∀ᵐ p ∂(code.transmissionLaw.prod (standardNoise n)).map Prod.fst,
      sum.value (sum.label p) = p.1.2 + p.2 := by
    change ∀ᵐ p ∂(code.transmissionLaw.prod (standardNoise n)).fst,
      sum.value (sum.label p) = p.1.2 + p.2
    rw [Measure.fst_prod]
    exact sum.value_label
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hlabel] with p hp
  simp [Function.comp_def, observationMap, hp]

/-- At finite length, Eve's noisy leakage plus sum equivocation bounds noiseless leakage. -/
theorem noiseless_leakage_le (τ : ℝ) :
    code.leakage 0 ≤ code.leakage τ + sum.equivocation τ := by
  let P := sum.observation τ
  let ρ := P.map (fun p => (p.1.1, p.2))
  letI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hlabel := discrete_information_le_information_add_entropy P
  have hDPI := jointInformation_map_snd_le ρ sum.value_embedding.measurable
  rw [show ρ.map (Prod.map id sum.value) = code.messageObservation 1 0 from
    sum.observation_map_label τ] at hDPI
  rw [show P.fst = code.messageObservation 1 τ from sum.observation_fst τ] at hlabel
  exact hDPI.trans hlabel

end DiscreteSum
end Code

/-- Theorem 2(3), operational transfer: codes with vanishing per-use equivocation of the
discrete sum are also weakly secure against the noiseless-sum observation. -/
theorem weak_achievable_noiseless_of_discrete_sum {P Q τ d R : ℝ}
    (hR : 0 ≤ R) (codes : ∀ n, Code n) (sums : ∀ n, (codes n).DiscreteSum)
    (hcodes : ∀ᶠ n : ℕ in atTop, (codes n).m + 1 = ⌊Real.exp ((n : ℝ) * R)⌋₊ ∧
      (codes n).PowerOK P Q)
    (herr : Tendsto (fun n => (codes n).error d) atTop (𝓝 0))
    (hleak : Tendsto (fun n => (codes n).leakage τ / (n : ℝ≥0∞)) atTop (𝓝 0))
    (hentropy : Tendsto (fun n => (sums n).equivocation τ / (n : ℝ≥0∞)) atTop (𝓝 0)) :
    Achievable .weak .unrestricted P Q 0 d R := by
  have hupper : Tendsto (fun n => (codes n).leakage τ / (n : ℝ≥0∞) +
      (sums n).equivocation τ / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [add_zero] using hleak.add hentropy
  refine ⟨hR, fun δ hδ => ?_⟩
  filter_upwards [hcodes, ENNReal.tendsto_nhds_zero.mp herr δ hδ,
    ENNReal.tendsto_nhds_zero.mp hupper δ hδ] with n hn herror hbound
  refine ⟨codes n, hn.1, hn.2, trivial, herror, ?_⟩
  have hle := (sums n).noiseless_leakage_le τ
  have hnorm : (codes n).leakage 0 / (n : ℝ≥0∞) ≤
      ((codes n).leakage τ + (sums n).equivocation τ) / (n : ℝ≥0∞) := by gcongr
  exact hnorm.trans (by simpa only [div_eq_mul_inv, add_mul] using hbound)

/-- Theorem 2(3), the printed rate bound through the actual noiseless-sum capacity. -/
theorem discrete_sum_rate_le_noiseless_capacity {P Q τ d R : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hR : 0 ≤ R) (codes : ∀ n, Code n) (sums : ∀ n, (codes n).DiscreteSum)
    (hcodes : ∀ᶠ n : ℕ in atTop, (codes n).m + 1 = ⌊Real.exp ((n : ℝ) * R)⌋₊ ∧
      (codes n).PowerOK P Q)
    (herr : Tendsto (fun n => (codes n).error d) atTop (𝓝 0))
    (hleak : Tendsto (fun n => (codes n).leakage τ / (n : ℝ≥0∞)) atTop (𝓝 0))
    (hentropy : Tendsto (fun n => (sums n).equivocation τ / (n : ℝ≥0∞)) atTop (𝓝 0)) :
    R ≤ (capacity .weak .unrestricted P Q 0 d).toReal ∧
      (capacity .weak .unrestricted P Q 0 d).toReal ≤ C (V_param P Q * d ^ 2) := by
  have hTransfer := weak_achievable_noiseless_of_discrete_sum hR codes sums
    hcodes herr hleak hentropy
  have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (weak_capacity_noiseless_le .unrestricted hP hQ d)
  have hreal := ENNReal.toReal_mono hFinite (rate_le_capacity hTransfer)
  exact ⟨by simpa only [ENNReal.toReal_ofReal hR] using hreal,
    real_capacity_noiseless_le .weak .unrestricted hP hQ d⟩

open Lean in
run_cmd do
  for decl in [``Code.DiscreteSum.of_support, ``weak_achievable_noiseless_of_discrete_sum,
      ``discrete_sum_rate_le_noiseless_capacity] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
