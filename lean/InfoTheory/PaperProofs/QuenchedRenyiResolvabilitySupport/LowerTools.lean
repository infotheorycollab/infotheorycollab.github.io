import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Bregman

/-!
# Elementary inequalities for the lower bound
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

/-- `log₂(1+x) ≥ 1 ∧ x` for `x ≥ 0`. -/
theorem logb_one_add_ge_min {x : ℝ} (hx : 0 ≤ x) : min 1 x ≤ Real.logb 2 (1 + x) := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    have hb := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hx h
    rw [show (1:ℝ) + 1 = 2 by norm_num, mul_one] at hb
    calc x = Real.logb 2 ((2:ℝ) ^ x) := by rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (1 + x) :=
          Real.logb_le_logb_of_le (by norm_num) (rpow_pos_of_pos (by norm_num) _) (by linarith)
  · rw [min_eq_left h]
    calc (1:ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (1 + x) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)

/-- `1 ∧ (c(x+y)) ≤ c((1∧x) + (1∧y))` for `c ≥ 1`, `x,y ≥ 0`. -/
theorem min_one_mul_add_le {c x y : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (c * (x + y)) ≤ c * (min 1 x + min 1 y) := by
  rcases le_total x 1 with h1 | h1 <;> rcases le_total y 1 with h2 | h2
  · rw [min_eq_right h1, min_eq_right h2]; exact min_le_right _ _
  · rw [min_eq_right h1, min_eq_left h2]
    calc min 1 (c * (x + y)) ≤ 1 := min_le_left _ _
      _ ≤ c * (x + 1) := by nlinarith
  · rw [min_eq_left h1, min_eq_right h2]
    calc min 1 (c * (x + y)) ≤ 1 := min_le_left _ _
      _ ≤ c * (1 + y) := by nlinarith
  · rw [min_eq_left h1, min_eq_left h2]
    calc min 1 (c * (x + y)) ≤ 1 := min_le_left _ _
      _ ≤ c * (1 + 1) := by nlinarith

/-- Convexity: `|a - b|^r ≤ 2^{r-1}(|a-1|^r + |b-1|^r)`. -/
theorem abs_sub_rpow_le {r a b : ℝ} (hr : 1 ≤ r) :
    |a - b| ^ r ≤ (2:ℝ) ^ (r - 1) * (|a - 1| ^ r + |b - 1| ^ r) := by
  have h1 : |a - b| ≤ |a - 1| + |b - 1| := by
    calc |a - b| = |(a - 1) - (b - 1)| := by ring_nf
      _ ≤ |a - 1| + |b - 1| := abs_sub _ _
  have hconv := (convexOn_rpow hr).2 (Set.mem_Ici.mpr (abs_nonneg (a - 1)))
    (Set.mem_Ici.mpr (abs_nonneg (b - 1))) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2 : (|a - 1| + |b - 1|) ^ r = (2:ℝ) ^ r * (1 / 2 * |a - 1| + 1 / 2 * |b - 1|) ^ r := by
    rw [← mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have h3 : (2:ℝ) ^ r = 2 * (2:ℝ) ^ (r - 1) := by
    rw [rpow_sub (by norm_num), rpow_one]; field_simp
  calc |a - b| ^ r ≤ (|a - 1| + |b - 1|) ^ r := rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ = (2:ℝ) ^ r * (1 / 2 * |a - 1| + 1 / 2 * |b - 1|) ^ r := h2
    _ ≤ (2:ℝ) ^ r * (1 / 2 * |a - 1| ^ r + 1 / 2 * |b - 1| ^ r) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = _ := by rw [h3]; ring

/-- Superadditivity of `t ↦ t^p`, `p ≥ 1`, over a finite sum. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {p : ℝ} (hp : 1 ≤ p) : ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_rpow (by linarith : p ≠ 0)]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have := rpow_add_ge hp (ha j) (Finset.sum_nonneg (s := s) fun i _ => ha i)
    linarith

/-- Weierstrass product inequality: `1 ∧ ∑ zᵢ ≥ 1 - ∏(1 - zᵢ)` for `zᵢ ∈ [0,1]`. -/
theorem weierstrass {ι : Type*} (s : Finset ι) (z : ι → ℝ) (hz0 : ∀ i, 0 ≤ z i)
    (hz1 : ∀ i, z i ≤ 1) : 1 - ∏ i ∈ s, (1 - z i) ≤ min 1 (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hPr0 : 0 ≤ ∏ i ∈ s, (1 - z i) := Finset.prod_nonneg fun i _ => by linarith [hz1 i]
    have hPr1 : ∏ i ∈ s, (1 - z i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [hz1 i])
      (fun i _ => by linarith [hz0 i])
    have hS : 1 - ∏ i ∈ s, (1 - z i) ≤ ∑ i ∈ s, z i := ih.trans (min_le_right _ _)
    rcases le_total (z j + ∑ i ∈ s, z i) 1 with h | h
    · rw [min_eq_right h]
      nlinarith [hz0 j, hz1 j]
    · rw [min_eq_left h]
      nlinarith [hz0 j, hz1 j]

/-- `1 - (1-p)^M ≥ (1 - e^{-1}) (1 ∧ M p)` for `p ∈ [0,1]`. -/
theorem one_sub_pow_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℕ) :
    (1 - Real.exp (-1)) * min 1 (M * p) ≤ 1 - (1 - p) ^ M := by
  have h1 : (1 - p) ^ M ≤ Real.exp (-(M * p)) := by
    have : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ M ≤ (Real.exp (-p)) ^ M := pow_le_pow_left₀ (by linarith) this M
      _ = Real.exp (-(M * p)) := by rw [← Real.exp_nat_mul]; ring_nf
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have hMp : 0 ≤ (M : ℝ) * p := mul_nonneg (Nat.cast_nonneg M) hp0
  rcases le_total ((M : ℝ) * p) 1 with h | h
  · rw [min_eq_right h]
    -- convexity of exp: e^{-t} ≤ (1-t) + t e^{-1}
    have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-1)) (by linarith : 0 ≤ 1 - (M:ℝ) * p)
      hMp (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hc
    nlinarith
  · rw [min_eq_left h]
    have : Real.exp (-(M * p)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Weighted Cauchy–Schwarz. -/
theorem weighted_cs {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i) ^ 2 ≤ (∑ i ∈ s, w i * a i ^ 2) * ∑ i ∈ s, w i * b i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by
      have : (w i * a i * b i) ^ 2 = w i * a i ^ 2 * (w i * b i ^ 2) := by ring
      rw [this])

/-- Finite Paley–Zygmund: if `E Z² ≤ 3 (E Z)²` and `E Z > 0` then `P(Z ≥ EZ/2) ≥ 1/12`. -/
theorem paley_zygmund {ι : Type*} (s : Finset ι) (w Z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hZ : ∀ i, 0 ≤ Z i) (h4 : ∑ i ∈ s, w i * Z i ^ 2 ≤ 3 * (∑ i ∈ s, w i * Z i) ^ 2)
    (hw1 : ∑ i ∈ s, w i = 1) :
    1 / 12 * (∑ i ∈ s, w i * Z i) ≤
      (∑ i ∈ s, w i * Z i) * ∑ i ∈ s, w i * (if (∑ j ∈ s, w j * Z j) / 2 ≤ Z i then 1 else 0) := by
  classical
  set m := ∑ i ∈ s, w i * Z i
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hZ i)
  set ind : ι → ℝ := fun i => if m / 2 ≤ Z i then 1 else 0
  have hind2 : ∀ i, ind i ^ 2 = ind i := fun i => by simp only [ind]; split_ifs <;> norm_num
  -- m ≤ m/2 + E[Z 1_A]
  have hsplit : m ≤ m / 2 + ∑ i ∈ s, w i * Z i * ind i := by
    have : ∀ i, w i * Z i ≤ w i * (m / 2) + w i * Z i * ind i := by
      intro i
      simp only [ind]
      split_ifs with h
      · nlinarith [hw i, hZ i, hm0]
      · push_neg at h; nlinarith [hw i]
    calc m = ∑ i ∈ s, w i * Z i := rfl
      _ ≤ ∑ i ∈ s, (w i * (m / 2) + w i * Z i * ind i) := Finset.sum_le_sum fun i _ => this i
      _ = m / 2 + ∑ i ∈ s, w i * Z i * ind i := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hcs := weighted_cs s w Z ind hw
  simp only [hind2] at hcs
  have hE : m / 2 ≤ ∑ i ∈ s, w i * Z i * ind i := by linarith
  have hpos : 0 ≤ m / 2 := by linarith
  have hsq : (m / 2) ^ 2 ≤ (∑ i ∈ s, w i * Z i ^ 2) * ∑ i ∈ s, w i * ind i :=
    le_trans (pow_le_pow_left₀ hpos hE 2) hcs
  have hP0 : 0 ≤ ∑ i ∈ s, w i * ind i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
    (by simp only [ind]; split_ifs <;> norm_num)
  have h3 : (m / 2) ^ 2 ≤ 3 * m ^ 2 * ∑ i ∈ s, w i * ind i :=
    le_trans hsq (mul_le_mul_of_nonneg_right h4 hP0)
  -- conclude m/12 ≤ m P(A)
  rcases hm0.lt_or_eq with hm | hm
  · have hm2 : 0 < m ^ 2 := by positivity
    have : 1 / 12 ≤ ∑ i ∈ s, w i * ind i := by
      by_contra hc
      push_neg at hc
      have := mul_lt_mul_of_pos_left hc hm2
      nlinarith
    nlinarith
  · rw [← hm]; simp

/-- Weighted Hölder with conjugate exponents, nonnegative data. -/
theorem weighted_holder {ι : Type*} (s : Finset ι) (ν a b : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∑ i ∈ s, ν i * a i * b i ≤
      (∑ i ∈ s, ν i * a i ^ p) ^ (1 / p) * (∑ i ∈ s, ν i * b i ^ q) ^ (1 / q) := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq (f := fun i => ν i ^ (1 / p) * a i)
    (g := fun i => ν i ^ (1 / q) * b i)
    (fun i _ => mul_nonneg (rpow_nonneg (hν i) _) (ha i))
    (fun i _ => mul_nonneg (rpow_nonneg (hν i) _) (hb i))
  have e1 : ∀ i, ν i ^ (1 / p) * a i * (ν i ^ (1 / q) * b i) = ν i * a i * b i := by
    intro i
    have : ν i ^ (1 / p) * ν i ^ (1 / q) = ν i := by
      rcases (hν i).lt_or_eq with h0 | h0
      · rw [← rpow_add h0, hsum, rpow_one]
      · rw [← h0, zero_rpow (by positivity), zero_mul]
    calc ν i ^ (1 / p) * a i * (ν i ^ (1 / q) * b i) = (ν i ^ (1 / p) * ν i ^ (1 / q)) * a i * b i := by
          ring
      _ = _ := by rw [this]
  have e2 : ∀ i, (ν i ^ (1 / p) * a i) ^ p = ν i * a i ^ p := by
    intro i
    rw [mul_rpow (rpow_nonneg (hν i) _) (ha i), ← rpow_mul (hν i), show 1 / p * p = 1 by
      field_simp, rpow_one]
  have e3 : ∀ i, (ν i ^ (1 / q) * b i) ^ q = ν i * b i ^ q := by
    intro i
    rw [mul_rpow (rpow_nonneg (hν i) _) (hb i), ← rpow_mul (hν i), show 1 / q * q = 1 by
      field_simp, rpow_one]
  simp only [e1, e2, e3] at h
  exact h

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
