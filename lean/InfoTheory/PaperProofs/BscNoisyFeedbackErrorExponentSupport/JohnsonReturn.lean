import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonStop

/-! Return mass of a reversible killed walk from a positive subeigenvector.
The test vector may come from an actual integer distance on the slice. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
variable {P : ℕ → ℕ → ℝ} {d h : ℕ → ℝ} {k : ℕ} {x : ℝ}

theorem return_split (hk : 0 < k) (hd : d 0 = 1)
    (hr : ∀ i < k, ∀ j < k, P i j/d j = P j i/d i) (s t : ℕ) :
    ∑ i ∈ range k, killed P k s i*killed P k t i/d i = killed P k (s+t) 0 := by
  induction s generalizing t with
  | zero => simp [killed,ite_mul,ite_div,hk,hd]
  | succ s ih =>
    rw [Nat.succ_add,← Nat.add_succ,← ih (t+1)]
    simp only [killed,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have he := hr i (mem_range.mp hi) j (mem_range.mp hj)
    calc
      _ = killed P k s i*killed P k t j*(P i j/d j) := by ring
      _ = _ := by rw [he]; ring

theorem stay_ge (hk : 0 < k) (hx : 0 ≤ x) (hz : h 0 = 1)
    (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j)
    (he : ∀ i < k, x*h i ≤ ∑ j ∈ range k, P i j*h j) (t : ℕ) :
    x^t ≤ stay P k t h := by
  induction t with
  | zero => simp [stay,killed,ite_mul,hk,hz]
  | succ t ih =>
    rw [pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_left ih hx)
    rw [stay,stay,Finset.mul_sum]
    simp only [killed,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    have hh := mul_le_mul_of_nonneg_left (he i (mem_range.mp hi))
      (killed_nonneg hp t (mem_range.mp hi).le)
    simpa only [Finset.mul_sum,mul_assoc] using hh

theorem weighted_square {a b d : ℝ} (hd : 0 < d) :
    2*a*b ≤ a*a/d+d*b^2 := by
  rw [← sub_le_iff_le_add,le_div_iff₀ hd]
  nlinarith only [sq_nonneg (a-d*b)]

theorem return_lower (hk : 0 < k) (hd : d 0 = 1) (hd' : ∀ i < k, 0 < d i)
    (hr : ∀ i < k, ∀ j < k, P i j/d j = P j i/d i)
    (hx : 0 ≤ x) (hz : h 0 = 1) (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j)
    (he : ∀ i < k, x*h i ≤ ∑ j ∈ range k, P i j*h j)
    {b : ℝ} (hb : 0 ≤ b) (hc : b*(∑ i ∈ range k, d i*(h i)^2) ≤ 1) (t : ℕ) :
    b*x^(t+t) ≤ killed P k (t+t) 0 := by
  let a := b*x^t
  have ha : 0 ≤ a := mul_nonneg hb (pow_nonneg hx _)
  have hs (i) (hi : i ∈ range k) :
      2*a*(killed P k t i*h i) ≤
        killed P k t i*killed P k t i/d i + a^2*(d i*(h i)^2) := by
    linarith only [weighted_square (a:=killed P k t i) (b:=a*h i) (hd' i (mem_range.mp hi))]
  have h₁ := Finset.sum_le_sum hs
  rw [← Finset.mul_sum,Finset.sum_add_distrib,return_split hk hd hr,← Finset.mul_sum] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (stay_ge hk hx hz hp he t) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
  have h₃ := mul_le_mul_of_nonneg_left hc (mul_nonneg hb (sq_nonneg (x^t)))
  unfold stay at h₂
  unfold a at h₁ h₂
  rw [pow_add]
  linarith only [h₁,h₂,h₃]

end
open Lean Elab Command in
run_cmd do
  for result in #[``return_split,``stay_ge,``weighted_square,``return_lower] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
