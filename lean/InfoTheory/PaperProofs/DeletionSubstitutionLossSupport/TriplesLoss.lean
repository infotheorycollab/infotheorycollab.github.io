import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Segments

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem seg_nonneg (P : ProbDist (Word n)) (a m : ℕ) : 0 ≤ segLoss hr hq P a m :=
  blockLoss_nonneg _ _ _

theorem seg_all (P : ProbDist (Word n)) : segLoss hr hq P 0 n = blockLoss hr hq P := by
  have h : P.map (segment 0 n) = P := by
    unfold ProbDist.map
    congr
    funext x
    simp [segment_self]
  rw [segLoss,h]

theorem tail_le (P : ProbDist (Word n)) {a : ℕ} (ha : a ≤ n) :
    segLoss hr hq P a (n-a) ≤ blockLoss hr hq P := by
  have h := seg_split hr hq P 0 a (n-a)
  rw [Nat.zero_add,Nat.add_sub_of_le ha,seg_all] at h
  exact le_trans (le_add_of_nonneg_left (seg_nonneg _ _ _ _ _)) h

theorem triples_loss (P : ProbDist (Word n)) (p t : ℕ) (ht : (t+2)*p ≤ n) :
    ∑ i ∈ Finset.range t, segLoss hr hq P (i*p) (p+p+p) ≤ 3*blockLoss hr hq P := by
  let f (i : ℕ) := segLoss hr hq P (i*p) (n-i*p)
  calc
    _ ≤ ∑ i ∈ Finset.range t, (f i - f (i+3)) := by
      apply Finset.sum_le_sum
      intro i hi
      have he := Nat.mul_le_mul_right p (show i+3 ≤ t+2 by have := Finset.mem_range.mp hi; omega)
      have hm := he.trans ht
      rw [Nat.add_mul,show 3*p=p+p+p by omega] at hm
      have h := seg_split hr hq P (i*p) (p+p+p) (n-(i*p+(p+p+p)))
      rw [show p+p+p+(n-(i*p+(p+p+p)))=n-i*p by omega] at h
      unfold f
      rw [Nat.add_mul,show 3*p=p+p+p by omega,le_sub_iff_add_le]
      exact h

    _ = _ := shift_sum f t 3
    _ ≤ ∑ _i ∈ Finset.range 3, blockLoss hr hq P := by
      apply Finset.sum_le_sum
      intro i hi
      apply le_trans (sub_le_self _ (seg_nonneg _ _ _ _ _))
      exact tail_le hr hq P ((Nat.mul_le_mul_right p (show i ≤ t+2 by
        have := Finset.mem_range.mp hi; omega)).trans ht)
    _ = _ := by simp

run_cmd do
  for result in #[``seg_nonneg, ``seg_all, ``tail_le, ``triples_loss] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
