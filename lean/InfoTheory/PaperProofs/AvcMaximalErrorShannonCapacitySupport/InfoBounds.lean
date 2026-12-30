import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.DualCert
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.TypeCap

/-! # Two-sided score bounds for mutual information, and types of concatenations -/

open scoped BigOperators
open Classical InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A score with `∑ P b ≤ 1` bounds the information from below. -/
theorem score_le_infoNat (P : ProbDist X) {V b : X → Y → ℝ} (hV0 : ∀ x y, 0 ≤ V x y)
    (hV1 : ∀ x, ∑ y, V x y = 1) (hb0 : ∀ x y, 0 ≤ b x y)
    (hzero : ∀ x y, P.pmf x ≠ 0 → V x y ≠ 0 → b x y ≠ 0) (hb : ∀ y, ∑ x, P.pmf x * b x y ≤ 1) :
    ∑ x, ∑ y, P.pmf x * V x y * Real.log (b x y) ≤ infoNat P V := by
  set Q : Y → ℝ := fun y => ∑ x, P.pmf x * V x y with hQ
  have hQ0 : ∀ y, 0 ≤ Q y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hV0 x y)
  have hPV : ∑ x, ∑ y, P.pmf x * V x y = 1 := by
    simp only [← Finset.mul_sum, hV1, mul_one, P.sum_one]
  have hterm : ∀ x y, P.pmf x * V x y * Real.log (b x y) -
      P.pmf x * V x y * (Real.log (V x y) - Real.log (Q y)) ≤
      Q y * (P.pmf x * b x y) - P.pmf x * V x y := by
    intro x y
    by_cases hz : P.pmf x * V x y = 0
    · rw [hz]
      have := mul_nonneg (hQ0 y) (mul_nonneg (P.nonneg x) (hb0 x y))
      linarith
    · have hP : P.pmf x ≠ 0 := left_ne_zero_of_mul hz
      have hV : V x y ≠ 0 := right_ne_zero_of_mul hz
      have hVp : 0 < V x y := lt_of_le_of_ne (hV0 x y) hV.symm
      have hPp : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) hP.symm
      have hbp : 0 < b x y := lt_of_le_of_ne (hb0 x y) (hzero x y hP hV).symm
      have hQp : 0 < Q y := (mul_pos hPp hVp).trans_le
        (Finset.single_le_sum (f := fun x => P.pmf x * V x y)
          (fun x _ => mul_nonneg (P.nonneg x) (hV0 x y)) (Finset.mem_univ x))
      have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hbp hQp) hVp)
      rw [Real.log_div (mul_pos hbp hQp).ne' hV, Real.log_mul hbp.ne' hQp.ne'] at h
      have h2 := mul_le_mul_of_nonneg_left h (mul_pos hPp hVp).le
      have h3 : P.pmf x * V x y * (b x y * Q y / V x y - 1) =
          Q y * (P.pmf x * b x y) - P.pmf x * V x y := by field_simp
      rw [h3] at h2
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm x y
  simp only [Finset.sum_sub_distrib] at hsum
  rw [infoNat_eq_score]
  have h1 : ∑ x, ∑ y, Q y * (P.pmf x * b x y) ≤ 1 := by
    rw [Finset.sum_comm]
    calc ∑ y, ∑ x, Q y * (P.pmf x * b x y) = ∑ y, Q y * ∑ x, P.pmf x * b x y := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ y, Q y := Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hQ0 y) (hb y)
      _ = 1 := by rw [← hPV, Finset.sum_comm]
  rw [hPV] at hsum
  linarith

/-- A reference output law bounds the information from above. -/
theorem infoNat_le_ref (P : ProbDist X) {V : X → Y → ℝ} {q : Y → ℝ} (hV0 : ∀ x y, 0 ≤ V x y)
    (hV1 : ∀ x, ∑ y, V x y = 1) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (hzero : ∀ y, q y = 0 → ∀ x, V x y = 0) :
    infoNat P V ≤ ∑ x, P.pmf x * ∑ y, V x y * (Real.log (V x y) - Real.log (q y)) := by
  set Q : Y → ℝ := fun y => ∑ x, P.pmf x * V x y with hQ
  have hQ0 : ∀ y, 0 ≤ Q y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hV0 x y)
  have hQ1 : ∑ y, Q y = 1 := by
    simp only [hQ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hV1, mul_one, P.sum_one]
  have hterm : ∀ y, Q y * (Real.log (q y) - Real.log (Q y)) ≤ q y - Q y := by
    intro y
    rcases (hQ0 y).eq_or_lt with h | h
    · rw [← h]; simpa using hq0 y
    · have hqp : 0 < q y := by
        refine lt_of_le_of_ne (hq0 y) fun h0 => h.ne' ?_
        simp only [hQ, hzero y h0.symm, mul_zero, Finset.sum_const_zero]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hqp h)
      rw [Real.log_div hqp.ne' h.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : Q y * (q y / Q y - 1) = q y - Q y := by field_simp
      linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm y
  rw [Finset.sum_sub_distrib, hq1, hQ1, sub_self] at hsum
  have hdiff : infoNat P V - ∑ x, P.pmf x * ∑ y, V x y * (Real.log (V x y) - Real.log (q y)) =
      ∑ y, Q y * (Real.log (q y) - Real.log (Q y)) := by
    rw [infoNat_eq_score, ← Finset.sum_sub_distrib]
    calc _ = ∑ x, ∑ y, P.pmf x * V x y * (Real.log (q y) - Real.log (Q y)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ => by simp only [hQ]; ring
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]
  linarith

lemma typeCount_concat {r k : ℕ} (a : Fin r → Fin k → X) (x : X) :
    (typeCount (concat a) x : ℝ) = ∑ j, (typeCount (a j) x : ℝ) := by
  have h1 : (typeCount (concat a) x : ℝ) =
      ∑ i : Fin (r * k), if concat a i = x then (1 : ℝ) else 0 := by
    rw [typeCount_eq_filter, Finset.card_filter]; push_cast; rfl
  have h2 : ∀ j, (typeCount (a j) x : ℝ) = ∑ i : Fin k, if a j i = x then (1 : ℝ) else 0 := by
    intro j; rw [typeCount_eq_filter, Finset.card_filter]; push_cast; rfl
  rw [h1, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [concat, Equiv.symm_apply_apply]

lemma probDist_ext {P Q : ProbDist X} (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; congr; funext x; exact h x

lemma count_eq_of_type {n : ℕ} (hn : 0 < n) {x : Fin n → X} {P : ProbDist X}
    (h : empiricalType hn x = P) (a : X) : (typeCount x a : ℝ) = n * P.pmf a := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← h]
  change _ = (n : ℝ) * ((typeCount x a : ℝ) / (n : ℝ))
  field_simp

lemma type_eq_of_count {n : ℕ} (hn : 0 < n) {x : Fin n → X} {P : ProbDist X}
    (h : ∀ a, (typeCount x a : ℝ) = n * P.pmf a) : empiricalType hn x = P := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine probDist_ext fun a => ?_
  change (typeCount x a : ℝ) / (n : ℝ) = _
  rw [h a]; field_simp

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
