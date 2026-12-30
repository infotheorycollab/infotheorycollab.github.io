import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorMMSEBaseline
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorInformationFinite
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BaselineIntegration
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory Set
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 300000

/-- The exact normalized input--observation information-gap baseline, with
only the published vector I--MMSE identity as a cited premise. This is an
input-information statement; the paper's message-information gap additionally
requires its finite-message Markov and conditioning identities. -/
theorem blockGainInformation_gap_baseline (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {n : ℕ} (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : Integrable blockPower μ) (v b a : ℝ) (hv : 0 ≤ v) (hb : 0 < b) (hba : b < a)
    (hpow : (∫ x, blockPower x ∂μ) = n*v) :
    jointInformation (blockGainJoint μ a) ≠ ⊤ ∧
    jointInformation (blockGainJoint μ b) ≠ ⊤ ∧
    ((jointInformation (blockGainJoint μ a)).toReal - (jointInformation (blockGainJoint μ b)).toReal) / n ≤
      Real.log ((1+a*v)/(1+b*v)) / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let F : ℝ → ℝ := fun t => (jointInformation (blockGainJoint μ t)).toReal / n
  let F' : ℝ → ℝ := fun t => ((blockGainMMSE μ t).toReal / 2) / n
  have hF : ∀ t ∈ Icc b a, HasDerivAt F (F' t) t := by
    intro t ht
    exact (hI n hn μ hμ t (hb.trans_le ht.1)).div_const _
  have hbound : ∀ t ∈ Ioo b a, F' t ≤ v/(2*(1+t*v)) := by
    intro t ht
    have ht0 : 0 ≤ t := (hb.trans ht.1).le
    have hd : 0 < 1+t*v := by positivity
    have h := blockGainMMSE_le_optimalRawRisk μ hμ v t hv ht0 hpow
    have htop : blockGainMMSE μ t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hr := (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).2 h
    have hrhs : 0 ≤ (n : ℝ) * (v/(1+t*v)) := by positivity
    rw [ENNReal.toReal_ofReal hrhs] at hr
    dsimp only [F']
    calc
      _ ≤ ((n : ℝ) * (v/(1+t*v)) / 2) / n := by gcongr
      _ = _ := by field_simp [hnR.ne', hd.ne']
  have hg := baseline_gap_of_derivative F F' v b a hv hb hba hF hbound
  have hne : (n : ℝ) ≠ 0 := hnR.ne'
  refine ⟨blockGainInformation_ne_top μ hμ a, blockGainInformation_ne_top μ hμ b, ?_⟩
  simpa only [F, sub_div] using hg

open Lean in
run_cmd do
  for decl in #[``blockGainInformation_gap_baseline] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
