import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonBalance
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonMean

/-! Upper bound on the cost of the unrestricted return. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset Spectrum
variable {n w t : ℕ} (hn : 2*w ≤ n) {V z a : ℝ}

theorem shell_sum (f : ℕ → ℝ) (x : Slice n w) :
    (∑ y : Slice n w, f (w-(x.val ∩ y.val).card)) =
    ∑ r ∈ range (w+1), (w.choose r:ℝ)*(n-w).choose r*f r := by
  let g := fun y : Slice n w => w-(x.val ∩ y.val).card
  have hg : ∀ y ∈ univ, g y ∈ range (w+1) :=
    fun y _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ w := Nat.le_of_lt_succ (mem_range.mp hr)
  have he : univ.filter (fun y => g y = r) = shell x r := by
    ext y
    have hh : (x.val ∩ y.val).card ≤ w := (card_le_card inter_subset_left).trans_eq (card_word x)
    simp only [mem_filter,mem_univ,true_and,g,shell]
    omega
  have hf (y) (hy : y ∈ univ.filter (fun y => g y = r)) :
      f (w-(x.val ∩ y.val).card) = f r := congrArg f (mem_filter.mp hy).2
  rw [sum_congr rfl hf,sum_const,he,shell_card x hr',nsmul_eq_mul,Nat.cast_mul]

include hn in
theorem even_sum_le (hz : 0 ≤ z) :
    (∑ r ∈ range (w+1), (n.choose (2*r):ℝ)*z^(2*r)) ≤ (1+z)^n := by
  let S := (range (w+1)).image (fun r => 2*r)
  have hS : S ⊆ range (n+1) := by
    intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mem_range] at hr ⊢
    omega
  have he : ∑ d ∈ S, (n.choose d:ℝ)*z^d =
      ∑ r ∈ range (w+1), (n.choose (2*r):ℝ)*z^(2*r) := by
    apply Finset.sum_image
    intro i _ j _ h
    dsimp at h
    omega
  rw [← he,add_comm (1:ℝ) z,add_pow]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)) ?_
  exact le_of_eq (sum_congr rfl fun i _ => by simp [mul_comm])

theorem return_upper (x : Slice n w) (hz : 0 ≤ z)
    (h : ∀ d ≤ n, V*(commonCount n w d:ℝ)*(1-a*d/2)^t ≤ z^d) :
    V*(n.choose w:ℝ)^2*killed (step hn a) (w+1) t 0 ≤ (1+z)^n := by
  have he (y : Slice n w) :
      test a x y^t = (1-a*((w-(x.val ∩ y.val).card:ℕ):ℝ))^t := by
    rw [test,Nat.cast_sub ((card_le_card inter_subset_left).trans_eq (card_word x))]
  have ht := return_mean hn a x t
  simp_rw [he] at ht
  rw [shell_sum (fun r => (1-a*r)^t) x] at ht
  apply le_trans _ (even_sum_le hn hz)
  rw [show V*(n.choose w:ℝ)^2*killed (step hn a) (w+1) t 0 =
      V*(n.choose w:ℝ)*(killed (step hn a) (w+1) t 0 * n.choose w) by ring,← ht,
    Finset.mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  have hh := h (2*r) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,show a*(2*(r:ℝ))/2=a*r by ring] at hh
  have hb := congrArg (fun v : ℕ => (v:ℝ)) (shell_balance hn hr')
  push_cast at hb
  calc
    _ = V*((n.choose w:ℝ)*(w.choose r*( (n-w).choose r:ℝ)))*(1-a*r)^t := by ring
    _ = V*((n.choose (2*r):ℝ)*commonCount n w (2*r))*(1-a*r)^t := by rw [hb]
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (n.choose (2*r))) using 1
      ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``shell_sum,``even_sum_le,``return_upper] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
