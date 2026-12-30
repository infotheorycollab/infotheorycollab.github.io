import Mathlib.Tactic

/-! A short interval of the tridiagonal recurrence forces a sign change.
No assertions on real zeros of the dual Hahn polynomials are needed. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
variable {P : ℕ → ℕ → ℝ} {K : ℕ → ℝ} {k l L : ℕ} {x r c : ℝ}

theorem adjacent_pair {p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 < u)
    (hv : 0 < v) (hc : c ≤ Real.sqrt (p*q)) :
    2*c ≤ p*v/u+q*u/v := by
  let a := p*v/u
  let b := q*u/v
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : a*b = p*q := by unfold a b; field_simp
  have hg : 2*Real.sqrt (p*q) ≤ a+b := by
    rw [← he,Real.sqrt_mul ha]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha,Real.sq_sqrt hb]
  exact le_trans (by linarith only [hc]) hg

theorem row_pair (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j)
    (he : ∀ i < k, x*K i = ∑ j ∈ range (k+1), P i j*K j)
    (hK : ∀ i ≤ k, 0 < K i) {i : ℕ} (hi : i < k) (h₀ : 0 < i) :
    P i i + P i (i+1)*K (i+1)/K i + P i (i-1)*K (i-1)/K i ≤ x := by
  have hs : {i,i+1,i-1} ⊆ range (k+1) := by
    intro j hj
    simp at hj
    rw [mem_range]
    omega
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun j => P i j*K j) hs
    (fun j hj _ => mul_nonneg (hp i hi j (by simpa using hj)) (hK j (by simpa using hj)).le)
  rw [← he i hi,sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton] at hle
  rw [add_assoc,← add_div,← le_sub_iff_add_le',div_le_iff₀ (hK i hi.le)]
  linarith only [hle]

theorem window_sign (hl : 0 < l) (hk : l+L < k)
    (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j)
    (he : ∀ i < k, x*K i = ∑ j ∈ range (k+1), P i j*K j)
    (hr : ∀ i, l ≤ i → i ≤ l+L → r ≤ P i i)
    (hc : ∀ i, l ≤ i → i < l+L → c ≤ Real.sqrt (P i (i+1)*P (i+1) i))
    (hloss : ((L:ℝ)+1)*x < (L+1:ℝ)*r+L*(2*c)) :
    ∃ i ≤ k, K i ≤ 0 := by
  by_contra! hK
  have hi (j : ℕ) (hj : j ≤ L) :
      (j+1:ℝ)*r+j*(2*c)+P (l+j) (l+j+1)*K (l+j+1)/K (l+j) ≤ (j+1:ℝ)*x := by
    induction j with
    | zero =>
      have h := row_pair hp he hK (show l < k by omega) hl
      have h' := div_nonneg (mul_nonneg (hp l (by omega) (l-1) (by omega))
        (hK (l-1) (by omega)).le) (hK l (by omega)).le
      simp only [Nat.add_zero,Nat.cast_zero]
      linarith only [h,h',hr l le_rfl (by omega)]
    | succ j ih =>
      have h := row_pair hp he hK (show l+j+1 < k by omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      have h' := adjacent_pair (hp (l+j) (by omega) (l+j+1) (by omega))
        (hp (l+j+1) (by omega) (l+j) (by omega)) (hK (l+j) (by omega))
        (hK (l+j+1) (by omega)) (hc (l+j) (by omega) (by omega))
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [h,h',hr (l+j+1) (by omega) (by omega),ih (by omega)]
  have h' := div_nonneg (mul_nonneg (hp (l+L) hk (l+L+1) (by omega))
    (hK (l+L+1) (by omega)).le) (hK (l+L) hk.le).le
  linarith only [hi L le_rfl,h',hloss]

end
open Lean Elab Command in
run_cmd do
  for result in #[``adjacent_pair,``row_pair,``window_sign] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
