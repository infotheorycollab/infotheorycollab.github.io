import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.SingleLetter

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype X] [Fintype Y]
variable (N : Channel X Y d) (p : ProbDist L)

lemma contraction {μ : ℝ} (hm : 0 ≤ μ) (x : Input L X) (q : Wire L)
    (hs : (1-μ)*cond p (first N x) q ≤ cond p (second N x) q)
    (he : EntropyLaws p) (hy : S p (first N x) ≤ 1) :
    gap N p x q ≤ μ := by
  have h : cond p (first N x) q ≤ 1 :=
    sub_le_iff_le_add'.mpr ((he.subadd q _).trans (add_le_add le_rfl hy))
  have hb := mul_le_of_le_one_right hm h
  unfold cond at hs hb
  unfold gap
  linarith only [hs,hb]

lemma qubit_iff (x : Input L X) (q : Wire L)
    (hb : S p ((q.pair (second N x)).pair (first N x)) = S p (q.pair (label x))) :
    ((1/2)*cond p (label x) q ≤ cond p (second N x) q ↔
      cond p (first N x) (q.pair (second N x)) ≤ cond p (second N x) q) ∧
    ((1/2)*cond p (label x) q ≤ cond p (second N x) q ↔
      S p q + S p (q.pair (label x)) ≤ 2*S p (q.pair (second N x))) := by
  unfold cond
  constructor <;> constructor <;> intro h <;> linarith

theorem tensor_strong (he : EntropyLaws p)
    (hs : ∀ (x : Input L X) (q : Wire L), (1/2)*cond p (label x) q ≤ cond p (second N x) q)
    (hd : ∀ (xs : List (Input L X)) (x : Input L X),
      cond p (label x) (block label xs) ≤ cond p (label x) (block (second N) xs))
    (xs : List (Input L X)) : (1/2)*S p (block label xs) ≤ S p (block (second N) xs) := by
  induction xs with
  | nil => simp [block,he.empty_zero]
  | cons x xs ih =>
    have h := (mul_le_mul_of_nonneg_left (hd xs x) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (hs x (block (second N) xs))
    unfold cond at h
    rw [block,block,he.swap (label x),he.swap (second N x)]
    linarith

lemma two_pow (n : ℕ) (hn : 2 ≤ n) : (n:ℝ) + 1 < (2:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma high_dimension (d : ℕ) (hd : 3 ≤ d) :
    log2 d < (1-1/(d:ℝ))*(1+log2 d) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hx : (0:ℝ) < ↑(n+1 : ℕ) := by positivity
  have hp := two_pow n (by omega)
  rw [← Nat.cast_succ] at hp
  have hl := Real.log_lt_log hx hp
  rw [Real.log_pow] at hl
  have ht := (div_lt_iff₀ (Real.log_pos (show (1:ℝ) < 2 by norm_num))).mpr hl
  change log2 (n+1 : ℕ) < n at ht
  apply lt_of_mul_lt_mul_left _ hx.le
  rw [← mul_assoc, mul_sub,mul_one,mul_div_cancel₀ _ hx.ne']
  push_cast at *
  linarith

/-- Two orthogonal point masses suffice to defeat the proposed norm bound.
Taking a difference cancels the identical second input to the linear map. -/
theorem interpolation {E F H : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup H] [Module ℝ H]
    (tE : E → ℝ) (tF : F → ℝ) (tH : H → ℝ) (x y : E) (q : F) (u v : H)
    (hx : tE (x-y) = 2) (hq : tF 0 = 0) (hu : tH (u-v) = 2)
    (K : (E × F) →ₗ[ℝ] H) (hk : ∀ a b, tH (K (a,b)) ≤ (tE a+tF b)/2)
    (hu' : K (x,q) = u) (hv' : K (y,q) = v) : False := by
  have he : K (x-y,0) = u-v := by
    rw [show (x-y,(0:F)) = (x,q)-(y,q) by simp, map_sub,hu',hv']
  have hh := hk (x-y) 0
  rw [he,hx,hq,hu] at hh
  norm_num at hh

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.contraction, ``CQ.qubit_iff, ``CQ.tensor_strong, ``CQ.high_dimension, ``CQ.interpolation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
