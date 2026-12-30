import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonReturn

/-! Truncate before the first nonpositive polynomial.  This avoids having
to locate a non-integral zero of the last eigenfunction. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
variable {P : ℕ → ℕ → ℝ} {d K : ℕ → ℝ} {k : ℕ} {x : ℝ}

theorem truncate_lower (hk : 0 < k) (hd : d 0 = 1) (hd' : ∀ i < k, 0 < d i)
    (hr : ∀ i < k, ∀ j < k, P i j/d j = P j i/d i)
    (hx : 0 ≤ x) (hz : K 0 = 1) (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j)
    (hs : ∀ i < k, ∀ j ≤ k, i+1 < j → P i j = 0)
    (he : ∀ i < k, x*K i = ∑ j ∈ range (k+1), P i j*K j)
    (hn : ∃ i ≤ k, K i ≤ 0)
    {b : ℝ} (hb : 0 ≤ b) (hc : b*(∑ i ∈ range k, d i*(K i)^2) ≤ 1) (t : ℕ) :
    b*x^(t+t) ≤ killed P k (t+t) 0 := by
  classical
  let l := Nat.find hn
  have hl : l ≤ k ∧ K l ≤ 0 := Nat.find_spec hn
  have h₀ : 0 < l := by
    by_contra! h
    have : l = 0 := by omega
    rw [this,hz] at hl
    norm_num at hl
  let h := fun i => if i < l then K i else 0
  have hh (i) : 0 ≤ h i := by
    unfold h
    split
    · rename_i hi
      exact le_of_not_gt fun hneg => Nat.find_min hn hi ⟨by omega,hneg.le⟩
    exact le_rfl
  refine return_lower hk hd hd' hr hx (show h 0 = 1 by simp [h,h₀,hz]) hp ?_ hb ?_ t
  · intro i hi
    by_cases hil : i < l
    · have hle (j) (hj : j ∈ range (k+1)) : P i j*K j ≤ P i j*h j := by
        have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
        by_cases hjl : j < l
        · simp [h,hjl]
        by_cases hjl' : j = l
        · subst j
          simpa [h] using mul_le_mul_of_nonneg_left hl.2 (hp i hi l hl.1)
        rw [hs i hi j hj' (by omega),zero_mul,zero_mul]
      rw [show h i = K i by simp [h,hil],he i hi]
      apply le_trans (Finset.sum_le_sum hle)
      rw [sum_range_succ,show h k = 0 by simp [h,not_lt.mpr hl.1],mul_zero,add_zero]
    rw [show h i = 0 by simp [h,hil],mul_zero]
    exact sum_nonneg fun j hj => mul_nonneg (hp i hi j (mem_range.mp hj).le) (hh j)
  exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (show h i ^ 2 ≤ K i ^ 2 by
      unfold h
      split
      · exact le_rfl
      simpa using sq_nonneg (K i)) (hd' i (mem_range.mp hi)).le) hb) hc

end
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``truncate_lower do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "truncate_lower depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
