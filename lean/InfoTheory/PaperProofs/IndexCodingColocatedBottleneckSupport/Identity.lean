import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.CoverEstimate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}

open Filter
open scoped Topology

theorem limit_defect (G : IndexCodingInstance n) :
    (deficit_subadditive G).lim = indexCodingBroadcastRate G := by
  apply le_antisymm (limit_lower G)
  have h := ((deficit_subadditive G).tendsto_lim (deficit_bdd G)).add (overhead_limit n)
  rw [add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with t ht using cover_estimate G ht

def savings (G : IndexCodingInstance n) (t : ℕ) := log2 (alpha G t) / t

theorem savings_gap (G : IndexCodingInstance n) (ht : 0 < t) :
    deficit G t / t = n - savings G t := by
  rw [deficit,savings,sub_div,mul_div_cancel_right₀ _ (by positivity : (t:ℝ) ≠ 0)]

theorem finite_upper (G : IndexCodingInstance n) (ht : 0 < t) :
    indexCodingBroadcastRate G ≤ n - savings G t := by
  rw [← savings_gap G ht,← limit_defect G]
  exact (deficit_subadditive G).lim_le_div (deficit_bdd G) ht.ne'

theorem savings_limit (G : IndexCodingInstance n) :
    Tendsto (savings G) atTop (𝓝 ((n:ℝ) - indexCodingBroadcastRate G)) := by
  have h := (deficit_subadditive G).tendsto_lim (deficit_bdd G)
  rw [limit_defect] at h
  apply (h.const_sub (n:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [savings_gap G ht,sub_sub_cancel]

theorem confusion_rate (G : IndexCodingInstance n) :
    indexCodingBroadcastRate G = n - sSup (savings G '' Set.Ici 1) ∧
    Tendsto (savings G) atTop (𝓝 (sSup (savings G '' Set.Ici 1))) := by
  have hb : (n:ℝ) - indexCodingBroadcastRate G ∈ upperBounds (savings G '' Set.Ici 1) := by
    rintro _ ⟨t,ht,rfl⟩
    exact le_sub_comm.mp (finite_upper G (show 0 < t from ht))
  have he : sSup (savings G '' Set.Ici 1) = (n:ℝ) - indexCodingBroadcastRate G := by
    have hn : (savings G '' Set.Ici 1).Nonempty := ⟨savings G 1,1,Set.self_mem_Ici,rfl⟩
    refine le_antisymm (csSup_le hn (fun _ h => hb h)) ?_
    apply le_of_tendsto (savings_limit G)
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact le_csSup (show BddAbove (savings G '' Set.Ici 1) from ⟨_,hb⟩) ⟨t,ht,rfl⟩
  rw [he,sub_sub_cancel]
  exact ⟨rfl,savings_limit G⟩

open Lean in
run_cmd do
  for n in #[``limit_defect, ``savings, ``savings_gap, ``finite_upper, ``savings_limit, ``confusion_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
