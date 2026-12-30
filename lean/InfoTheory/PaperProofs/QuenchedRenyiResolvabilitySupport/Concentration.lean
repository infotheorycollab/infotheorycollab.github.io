import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Basic

/-!
# Variance of i.i.d. sums and Chebyshev's inequality
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X : Type*} [Fintype X]

theorem iidExp_var (V : X → ℝ) (hV1 : ∑ x, V x = 1) (d : X → ℝ) (hd : ∑ x, V x * d x = 0) :
    ∀ n : ℕ, iidExp V n (fun c => (∑ k, d (c k)) ^ 2) = n * ∑ x, V x * d x ^ 2 := by
  intro n
  induction n with
  | zero => rw [iidExp_zero]; simp
  | succ n ih =>
    rw [iidExp_sum_succ V n d (fun t => t ^ 2)]
    have hS : iidExp V n (fun c => ∑ k, d (c k)) = 0 := by
      rw [iidExp_sum V hV1 n d, hd, mul_zero]
    have e : ∀ x, iidExp V n (fun c => (d x + ∑ k, d (c k)) ^ 2) =
        d x ^ 2 + 2 * d x * iidExp V n (fun c => ∑ k, d (c k)) +
          iidExp V n (fun c => (∑ k, d (c k)) ^ 2) := by
      intro x
      have : (fun c : Fin n → X => (d x + ∑ k, d (c k)) ^ 2) =
          fun c => (d x ^ 2 + (2 * d x) * ∑ k, d (c k)) + (∑ k, d (c k)) ^ 2 := by
        funext c; ring
      rw [this, iidExp_add, iidExp_add, iidExp_const V hV1, iidExp_const_mul]
    simp_rw [e, hS, ih]
    simp only [mul_zero, add_zero]
    rw [show ∑ x, V x * (d x ^ 2 + n * ∑ x, V x * d x ^ 2) =
        ∑ x, V x * d x ^ 2 + (∑ x, V x) * (n * ∑ x, V x * d x ^ 2) by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; congr 1; ext x; ring, hV1]
    push_cast; ring

/-- Chebyshev: the empirical mean of `g` under `V^{⊗n}` is within `δ` of its mean with
probability at least `1 - Var/(n δ²)`. -/
theorem chebyshev (V : X → ℝ) (hV : ∀ x, 0 ≤ V x) (hV1 : ∑ x, V x = 1) (g : X → ℝ)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    1 - (∑ x, V x * (g x - ∑ x', V x' * g x') ^ 2) / (n * δ ^ 2) ≤
      iidExp V n (fun c => if |∑ k, g (c k) - n * ∑ x', V x' * g x'| ≤ n * δ then 1 else 0) := by
  classical
  set m := ∑ x', V x' * g x'
  set d := fun x => g x - m
  have hd : ∑ x, V x * d x = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hV1, one_mul, m]; ring
  have hvar := iidExp_var V hV1 d hd n
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hsum : ∀ c : Fin n → X, ∑ k, g (c k) - n * m = ∑ k, d (c k) := by
    intro c; simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hpt : ∀ c : Fin n → X, 1 - (∑ k, d (c k)) ^ 2 / (n * δ) ^ 2 ≤
      (if |∑ k, g (c k) - n * m| ≤ n * δ then 1 else 0) := by
    intro c
    rw [hsum c]
    split_ifs with h
    · have : 0 ≤ (∑ k, d (c k)) ^ 2 / (n * δ) ^ 2 := by positivity
      linarith
    · push_neg at h
      have hnd : 0 < n * δ := mul_pos hnr hδ
      have : (n * δ) ^ 2 < (∑ k, d (c k)) ^ 2 := by
        rw [← sq_abs (∑ k, d (c k))]; exact pow_lt_pow_left₀ h hnd.le (by norm_num)
      rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
      exact this.le
  have := iidExp_mono V hV n hpt
  rw [iidExp_sub, iidExp_const V hV1] at this
  have e : iidExp V n (fun c => (∑ k, d (c k)) ^ 2 / (n * δ) ^ 2) =
      (∑ x, V x * d x ^ 2) / (n * δ ^ 2) := by
    have : (fun c : Fin n → X => (∑ k, d (c k)) ^ 2 / (n * δ) ^ 2) =
        fun c => (1 / (n * δ) ^ 2) * (∑ k, d (c k)) ^ 2 := by funext c; ring
    rw [this, iidExp_const_mul, hvar]
    field_simp
  rw [e] at this
  simpa [d] using this

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
