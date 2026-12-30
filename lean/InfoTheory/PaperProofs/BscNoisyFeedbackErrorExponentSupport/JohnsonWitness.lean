import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonBalance
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonBessel
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonChain
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonTruncate
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonWindow

/-! A finite local bound on the principal coefficient of the stopped minorant. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
variable {n w k r l L : ℕ} {a b c : ℝ} (hn : 2*w ≤ n)

theorem integer_bessel (hk : k ≤ w) (hr : r ≤ w) {x y : Slice n w} (hy : y ∈ shell x r) :
    ((w.choose r:ℝ)*(n-w).choose r)/(n.choose w:ℝ)*
      (∑ i ∈ range k, multiplicity n i*(kernel hn x y i)^2) ≤ 1 := by
  letI : Nonempty ↥(shell x r) := ⟨⟨y,hy⟩⟩
  have hh (j : ↥(shell x r)) :
      (x.val ∩ j.val.val).card = (x.val ∩ y.val).card :=
    (mem_filter.mp j.property).2.trans (mem_filter.mp hy).2.symm
  have he := bessel hn (show k ≤ w+1 by omega) x y (fun j : ↥(shell x r) => j.val)
    Subtype.val_injective hh
  simpa only [Fintype.card_coe,shell_card x hr,Nat.cast_mul] using he

set_option maxHeartbeats 450000 in
theorem local_return (ha : 0 ≤ a) (hw : a*w ≤ 1/2)
    (hk : k ≤ w) (hr : r ≤ w) (hl : 0 < l) (hL : l+L < k)
    (hb : ∀ i, l ≤ i → i ≤ l+L → b ≤ step hn a i i)
    (hc : ∀ i, l ≤ i → i < l+L → c ≤ Real.sqrt (step hn a i (i+1)*step hn a (i+1) i))
    (hloss : ((L:ℝ)+1)*(1-a*r) < (L+1:ℝ)*b+L*(2*c)) (x : Slice n w) (t : ℕ) :
    ((w.choose r:ℝ)*(n-w).choose r)/(n.choose w:ℝ)*(1-a*r)^(t+t) ≤
      killed (step hn a) k (t+t) 0 := by
  obtain ⟨y,hy⟩ := shell_positive hn hr x
  have hxy : test a x y = 1-a*r := by
    rw [test,(mem_filter.mp hy).2,Nat.cast_sub hr,sub_sub_cancel]
  have hp (i) (hi : i < k) (j) (hj : j ≤ k) := step_nonneg hn ha hw
    (show i ≤ w by omega) (show j ≤ w by omega)
  have he (i) (hi : i < k) := kernel_restricted hn a hk x y hi
  have hs := window_sign (K:=kernel hn x y) (x:=test a x y) (P:=step hn a) (k:=k) (r:=b) (c:=c) hl hL hp he hb hc (by rw [hxy]; exact hloss)
  rw [← hxy]
  exact truncate_lower (d:=multiplicity n) (P:=step hn a) (K:=kernel hn x y) (x:=test a x y) (k:=k) (by omega) (by simp [multiplicity])
    (fun i hi => mult_pos (by omega))
    (fun i hi j hj => step_reversible hn a (by omega) (by omega))
    (test_nonneg ha hw x y) (kernel_zero hn x y) hp
    (fun i hi j hj h => step_far hn a (by omega) (by omega) (.inl h))
    he hs (by positivity) (integer_bessel hn hk hr hy) t

end
open Lean Elab Command in
run_cmd do
  for result in #[``integer_bessel,``local_return] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
