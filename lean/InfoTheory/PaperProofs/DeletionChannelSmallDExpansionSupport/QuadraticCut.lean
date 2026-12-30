import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ClippedTaylor

/-! At a positive parameter the quadratic cutoff selects a finite prefix of the pressure increments. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

def pieces (F : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => F 0
  | k+1 => fun z => F (k+1) z - F k z

theorem select_prefix {a x : ℝ} (hx : 0 < x) (ha : x ≤ a) :
    ∃ N : ℕ, (∀ k : ℕ, x*((k:ℝ)+1)^2 ≤ a ↔ k ≤ N) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (a/x)
  have ht : ∃ j : ℕ, a < x*((j:ℝ)+1)^2 := by
    refine ⟨k,?_⟩
    rw [← div_lt_iff₀' hx]
    exact hk.trans_le (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  let j := Nat.find ht
  have hj : a < x*((j:ℝ)+1)^2 := Nat.find_spec ht
  have hz : j ≠ 0 := by
    intro he
    rw [he] at hj
    exact (not_lt.mpr ha) (by simpa using hj)
  refine ⟨j-1,fun i => ?_⟩
  constructor
  · intro hi
    by_contra h
    have hv : j ≤ i := by omega
    have hh : x*((j:ℝ)+1)^2 ≤ x*((i:ℝ)+1)^2 := by gcongr
    linarith
  · intro hi
    exact le_of_not_gt (Nat.find_min ht (show i < j by omega))

theorem clipped_prefix (F : ℕ → ℂ → ℂ) {a x : ℝ} {N : ℕ}
    (h : ∀ k : ℕ, x*((k:ℝ)+1)^2 ≤ a ↔ k ≤ N) :
    HasSum (fun k => clipped (pieces F k) a x k) (F N x) := by
  have hs : (∑ k ∈ range (N+1), clipped (pieces F k) a x k) = F N x := by
    calc
      _ = ∑ k ∈ range (N+1), pieces F k x := by
        refine sum_congr rfl fun k hk => ?_
        exact ite_eq_left ((h k).mpr (by have := mem_range.mp hk; omega))
      _ = _ := by
        rw [sum_range_succ']
        simp only [pieces,sum_range_sub (fun j => F j x),sub_add_cancel]
  rw [← hs]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  exact ite_eq_right (fun ht => hk (mem_range.mpr (Nat.lt_succ_of_le ((h k).mp ht))))

open Lean in
run_cmd do
  for nm in #[``select_prefix,``clipped_prefix] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
