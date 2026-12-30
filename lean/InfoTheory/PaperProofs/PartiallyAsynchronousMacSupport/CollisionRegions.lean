import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseAchievability4
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionConsequences
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionSync
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileBound

/-! Strict inclusions and non-convexity in Proposition 1(2)–(3). -/

open Set
open InfoTheory InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private theorem collisionMac_strict_subset_sync {K : ℕ} (hK : 1 ≤ K) {α : ℝ}
    (hnonconvex : ¬ Convex ℝ (partAsyncMacCapacityRegion (collisionMac K) α)) :
    partAsyncMacCapacityRegion (collisionMac K) α ⊂ cSync (collisionMac K) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨collisionMac_capacity_subset_sync hK α, ?_⟩
  intro heq
  apply hnonconvex
  rw [heq]
  exact convex_convexHull _ _

/-- For every delay fraction in `(0,1)`, all sufficiently large collision MACs have
    non-convex partially asynchronous regions strictly inside their synchronous regions. -/
theorem proposition1_part2_large_alphabet_regions {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hRay : ∀ K : ℕ, 2 ≤ K →
      partAsyncMacRayCapacity (collisionMac K) α 1 1 = profileUpperBound (collisionMac K) α 1 1) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      (¬ Convex ℝ (partAsyncMacCapacityRegion (collisionMac K) α)) ∧
      partAsyncMacCapacityRegion (collisionMac K) α ⊂ cSync (collisionMac K) := by
  obtain ⟨K₀, hK₀, hbig⟩ := proposition1_part2_large_alphabet_bound hα hα1 hRay
  refine ⟨K₀, fun K hK => ?_⟩
  have hK₂ := hK₀.trans hK
  have hnc := (collisionMac_midpoint_excluded hK₂ hα hα1 (hbig K hK)).2
  exact ⟨hnc, collisionMac_strict_subset_sync (by omega) hnc⟩

/-- The three regions at `K = 4096` and `α = 3/20` are successively strictly larger,
    and the intermediate region is non-convex. -/
theorem proposition1_part3_regions (hfk : FarkasKoi2014Input (collisionMac 4096))
    (hmc : McDiarmid1989Input)
    (hRay : partAsyncMacRayCapacity (collisionMac 4096) (3 / 20) 1 1 =
      profileUpperBound (collisionMac 4096) (3 / 20) 1 1) :
    cAsync (collisionMac 4096) ⊂ partAsyncMacCapacityRegion (collisionMac 4096) (3 / 20) ∧
    partAsyncMacCapacityRegion (collisionMac 4096) (3 / 20) ⊂ cSync (collisionMac 4096) ∧
    ¬ Convex ℝ (partAsyncMacCapacityRegion (collisionMac 4096) (3 / 20)) := by
  have hL : log2 ((4096 : ℕ) : ℝ) = 12 := by
    have hpow : ((4096 : ℕ) : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
    rw [hpow]
    unfold log2
    rw [Real.log_pow]
    push_cast
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hsub := theorem3_part1 (collisionMac 4096) hfk hmc
    (by norm_num : (0 : ℝ) ≤ 3 / 20) (by norm_num)
  have hupper : partAsyncMacRayCapacity (collisionMac 4096) (3 / 20) 1 1 <
      log2 ((4096 : ℕ) : ℝ) / 2 := by
    rw [hRay, hL]
    exact proposition1_part3_separation.2.2.2.1.trans_lt (by norm_num)
  have hnc := (collisionMac_midpoint_excluded (by norm_num : 2 ≤ 4096)
    (by norm_num : (0 : ℝ) < 3 / 20) (by norm_num) hupper).2
  refine ⟨Set.ssubset_iff_exists.mpr ⟨hsub, (21 / 5, 21 / 5), ?_, ?_⟩,
    collisionMac_strict_subset_sync (by norm_num) hnc, hnc⟩
  · have htdma := collisionMac_tdma_mem (K := 4096) (by norm_num)
      (α := 3 / 20) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hL] at htdma
    convert htdma using 1 <;> norm_num
  · intro hmem
    have hbound : BddAbove {R : ℝ |
        0 ≤ R ∧ (1 * R, 1 * R) ∈ cAsync (collisionMac 4096)} := by
      refine ⟨log2 (Fintype.card (Fin (2 * 4096 + 2)) : ℝ), ?_⟩
      rintro R ⟨_, hR⟩
      simp only [cAsync, mem_iUnion, one_mul] at hR
      obtain ⟨p, q, _, _, hR, _, _⟩ := hR
      exact hR.trans (macF_S_le_log2_card (collisionMac 4096) .s1 p q)
    have hrate : (21 / 5 : ℝ) ≤ cAsyncRay (collisionMac 4096) 1 1 :=
      le_csSup hbound (show (0 : ℝ) ≤ 21 / 5 ∧
        (1 * (21 / 5), 1 * (21 / 5)) ∈ cAsync (collisionMac 4096) from
        ⟨by norm_num, by simpa only [one_mul] using hmem⟩)
    rw [proposition1_part3_separation.1] at hrate
    norm_num at hrate

open Lean in
run_cmd do
  for decl in [``proposition1_part2_large_alphabet_regions, ``proposition1_part3_regions] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
