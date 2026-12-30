import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Fibers
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardInfo

namespace InfoTheory.PaperProofs.Dmbc
open Solutions.WiretapWithFeedbackCapacitySupport Bridge
open scoped Classical
noncomputable section
variable {I Z : Type} [Fintype I] [Fintype Z] {Zp : I → Type} [∀ i, Fintype (Zp i)]
  (μ : ProbDist (Bundle Z Zp))

def proj (i : I) (x : ∀ i, Zp i) := x i

abbrev auxSet := tuples μ proj

theorem common_nonneg : 0 ≤ common μ := by
  haveI := inhabited_of_law μ.fst
  exact sub_nonneg.mpr (shannonEntropy_le_log2_card _)

theorem baseline_eq (i : I) :
    baseline μ i = log2 (Fintype.card (Zp i)) - (base μ proj).2 i := by
  have b := base_eq μ Prod.fst Prod.snd (@proj I Zp)
  change base (μ.map id) _ = _ at b
  rw [map_id'] at b
  rw [b]
  unfold baseline
  congr 1
  change _ = Hc μ (fun w ↦ w.2 i) Prod.fst
  rw [Hc_eq,H_swap,H,H,Known.Operational.map_fst_eq_fst]

theorem baseline_nonneg (i : I) : 0 ≤ baseline μ i := by
  haveI : Nonempty (Zp i) := inhabited_of_law (μ.map fun w ↦ w.2 i)
  have b := base_eq μ Prod.fst Prod.snd (@proj I Zp)
  change base (μ.map id) _ = _ at b
  rw [map_id'] at b
  rw [baseline_eq,b]
  exact sub_nonneg.mpr (Hc_card μ (fun w ↦ w.2 i) Prod.fst)

end
end InfoTheory.PaperProofs.Dmbc
