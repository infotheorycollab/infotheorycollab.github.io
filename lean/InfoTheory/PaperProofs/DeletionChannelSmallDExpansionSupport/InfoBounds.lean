import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockInfo

/-! Uniform finite information bounds, also for zero-length blocks. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

theorem gibbs {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * (log (p i) - log (q i)) := by
  have ht : (∑ i, (p i - q i)) = 0 := by rw [sum_sub_distrib,ha,hb,sub_self]
  refine ht.ge.trans (sum_le_sum fun i _ => ?_)
  rcases (hp i).eq_or_lt with h|h
  · simp [← h,hq]
  · have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (hs i h) h)) h.le
    rw [log_div (hs i h).ne' h.ne',sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hh
    linarith

variable {d : ℝ} {p : Law} {n : ℕ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem info_nonneg (hp : Good p n) : 0 ≤ info p d n := by
  apply sum_nonneg
  intro x _
  rcases (hp.1 x).eq_or_lt with h|h
  · rw [← h,zero_mul]
  apply mul_nonneg h.le
  rw [cost,trace_eq_sum hd hu.le _ (by simp : (List.ofFn x).length ≤ n)]
  apply gibbs (fun y => deletionProb d (List.ofFn x) (wordOf y))
    (fun y => mixture p d n (wordOf y)) (fun _ => kernel_nonneg hd hu _ _)
    (fun _ => mix_nonneg hd hu hp _) _ (kernel_total hd hu _ (by simp)) (mix_total hd hu hp)
  intro y hy
  refine (mul_pos h hy).trans_le (single_le_sum (fun z _ =>
    mul_nonneg (hp.1 z) (kernel_nonneg hd hu _ _)) (mem_univ x))

theorem info_le (hp : Good p n) : info p d n ≤ Fintype.card (Out n) := by
  let q := mixture p d n
  have hh (y : Out n) : negPLogP (q (wordOf y)) * log 2 ≤ 1 := by
    have ha := mix_nonneg hd hu hp (wordOf y)
    rw [nats ha]
    rcases ha.eq_or_lt with h|h
    · simp [← h]
    have ht := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
    rw [log_inv,sub_mul,inv_mul_cancel₀ h.ne'] at ht
    linarith
  have hb (x : Word n) : 0 ≤ p (List.ofFn x) *
      (∑ y : Out n, negPLogP (deletionProb d (List.ofFn x) (wordOf y))) * log 2 := by
    rw [mul_assoc,sum_mul]
    refine mul_nonneg (hp.1 x) (sum_nonneg fun y _ => ?_)
    have ha := kernel_nonneg hd hu (List.ofFn x) (wordOf y)
    have ht := (single_le_sum (fun w _ => kernel_nonneg hd hu (List.ofFn x) (wordOf w))
      (mem_univ y)).trans_eq (kernel_total hd hu _ (by simp))
    rw [nats ha,neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha (log_nonpos ha ht))
  rw [info_eq hd hu hp]
  change ((∑ y : Out n, negPLogP (q (wordOf y))) - ∑ x : Word n,
    p (List.ofFn x) * ∑ y : Out n, negPLogP (deletionProb d (List.ofFn x) (wordOf y))) * log 2 ≤ _
  rw [sub_mul,sum_mul,sum_mul]
  refine (sub_le_self _ (sum_nonneg fun x _ => hb x)).trans ?_
  simpa using sum_le_sum (s := univ) (fun y _ => hh y)

open Lean in
run_cmd do
  for nm in #[``gibbs,``info_nonneg,``info_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
