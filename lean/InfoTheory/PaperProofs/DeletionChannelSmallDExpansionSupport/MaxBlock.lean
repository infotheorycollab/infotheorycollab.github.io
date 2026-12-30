import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CompactLaw

/-! The block optimum is attained and agrees with the original supremum
over distributions of fixed-length words. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

variable {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem max_block (n : ℕ) :
    ∃ p : Law, Process p ∧ info p d n = binaryDeletionMaxMI d n * log 2 ∧
    ∀ q : Law, Process q → info q d n ≤ info p d n := by
  obtain ⟨p,hp,hmax⟩ := compact_process.exists_isMaxOn
    ⟨_,point_process (fun _ => false)⟩ (continuous_info d n).continuousOn
  change Process p at hp
  have hi (q : Law) (hq : Process q) : info q d n ≤ info p d n := by
    rw [← continuousInfo_eq hd hu (hq.good n),← continuousInfo_eq hd hu (hp.good n)]
    exact hmax hq
  refine ⟨p,hp,?_,hi⟩
  have hm : IsGreatest {r : ℝ | ∃ P : ProbDist (Word n), r = deletionChannelMI d n P}
      (deletionChannelMI d n (dist (hp.good n))) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨P,rfl⟩
    have hh := hi _ (extend_process P)
    rw [info_eq hd hu ((extend_process P).good n),dist_extend,info_eq hd hu (hp.good n)] at hh
    exact (mul_le_mul_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2))).mp hh
  rw [binaryDeletionMaxMI,hm.csSup_eq,info_eq hd hu (hp.good n)]

theorem max_nonneg (n : ℕ) : 0 ≤ binaryDeletionMaxMI d n := by
  obtain ⟨p,hp,he,_⟩ := max_block hd hu n
  have h := info_nonneg hd hu (hp.good n)
  rw [he] at h
  exact nonneg_of_mul_nonneg_left h (log_pos (by norm_num : (1:ℝ) < 2))

theorem capacity_block (n : ℕ) (hn : 0 < n) :
    binaryDeletionCapacity d * log 2 * n ≤ binaryDeletionMaxMI d n * log 2 := by
  have hb : BddBelow {r : ℝ | ∃ m : ℕ, 0 < m ∧ r = binaryDeletionMaxMI d m / m} := by
    refine ⟨0,?_⟩
    rintro _ ⟨m,_,rfl⟩
    exact div_nonneg (max_nonneg hd hu _) (by positivity)
  have ht : binaryDeletionCapacity d ≤ binaryDeletionMaxMI d n / n :=
    csInf_le hb ⟨n,hn,rfl⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp ht)
    (log_nonneg (by norm_num))

open Lean in
run_cmd do
  for nm in #[``max_block,``max_nonneg,``capacity_block] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
