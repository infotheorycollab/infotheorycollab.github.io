import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Cube

/-! # Measure and level-one weight of subcubes -/

open scoped BigOperators
open InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- Indicator of `b = s` on one bit. -/
def bitEq (s b : Fin 2) : ℝ := if b = s then 1 else 0

theorem avg_bitEq (s : Fin 2) : avg (bitEq s) = 1 / 2 := by
  rw [avg_fin_two]; fin_cases s <;> simp [bitEq]

theorem avg_bitEq_mul_sgn (s : Fin 2) : avg (fun b => bitEq s b * sgn b) = sgn s / 2 := by
  rw [avg_fin_two]; fin_cases s <;> simp [bitEq, sgn]

theorem ind_subcube {n : ℕ} (I : Finset (Fin n)) (σ x : Cube n) :
    ind (subcube I σ) x = ∏ i, (if i ∈ I then bitEq (σ i) (x i) else 1) := by
  classical
  unfold ind subcube
  by_cases h : ∀ i ∈ I, x i = σ i
  · rw [if_pos (by simpa using h), Finset.prod_eq_one]
    intro i _
    split_ifs with hi
    · simp [bitEq, h i hi]
    · rfl
  · rw [if_neg (by simpa using h)]
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, bitEq, hne])

theorem mass_subcube {n : ℕ} (I : Finset (Fin n)) (σ : Cube n) :
    mass (subcube I σ) = (1 / 2) ^ I.card := by
  classical
  unfold mass
  rw [show ind (subcube I σ) = fun x => ∏ i, (if i ∈ I then bitEq (σ i) (x i) else 1) from
    funext (ind_subcube I σ)]
  rw [avg_prod (fun i b => if i ∈ I then bitEq (σ i) b else 1)]
  have h : ∀ i, avg (fun b => if i ∈ I then bitEq (σ i) b else (1:ℝ)) =
      if i ∈ I then 1/2 else 1 := by
    intro i; split_ifs
    · exact avg_bitEq _
    · exact avg_const 1
  simp only [h]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp [Finset.filter_mem_eq_inter]

theorem coef_subcube {n : ℕ} (I : Finset (Fin n)) (σ : Cube n) (j : Fin n) :
    coef (subcube I σ) j = if j ∈ I then sgn (σ j) * (1 / 2) ^ I.card else 0 := by
  classical
  unfold coef
  let g : Fin n → Fin 2 → ℝ := fun i b =>
    (if i ∈ I then bitEq (σ i) b else 1) * (if i = j then sgn b else 1)
  have hpt : ∀ x : Cube n, ind (subcube I σ) x * sgn (x j) = ∏ i, g i (x i) := by
    intro x
    rw [ind_subcube, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [hpt]
  rw [avg_prod g, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j, avg (g i) =
      ∏ i ∈ Finset.univ.erase j, (if i ∈ I then (1/2 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp only [g, hij, ite_false, mul_one]
    split_ifs
    · exact avg_bitEq _
    · exact avg_const 1
  rw [hrest]
  have hall : ∏ i, (if i ∈ I then (1/2 : ℝ) else 1) = (1/2) ^ I.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp [Finset.filter_mem_eq_inter]
  by_cases hj : j ∈ I
  · have hgj : avg (g j) = sgn (σ j) / 2 := by
      simp only [g, hj, ite_true]
      exact avg_bitEq_mul_sgn _
    rw [hgj, if_pos hj]
    have := Finset.prod_erase_mul Finset.univ (fun i => if i ∈ I then (1/2 : ℝ) else 1)
      (Finset.mem_univ j)
    simp only [hj, ite_true] at this
    rw [hall] at this
    have h2 : ∏ i ∈ Finset.univ.erase j, (if i ∈ I then (1/2 : ℝ) else 1) =
        2 * (1/2) ^ I.card := by linarith
    rw [h2]; ring
  · have hgj : avg (g j) = 0 := by
      simp only [g, hj, ite_false, one_mul, ite_true]
      exact avg_sgn
    rw [hgj, mul_zero, if_neg hj]

theorem W_subcube {n : ℕ} (I : Finset (Fin n)) (σ : Cube n) :
    W (subcube I σ) = I.card * ((1 / 2) ^ I.card) ^ 2 := by
  classical
  unfold W
  simp_rw [coef_subcube]
  have : ∀ j : Fin n, (if j ∈ I then sgn (σ j) * (1 / 2 : ℝ) ^ I.card else 0) ^ 2 =
      if j ∈ I then ((1/2 : ℝ) ^ I.card) ^ 2 else 0 := by
    intro j; split_ifs
    · rw [mul_pow, sgn_sq, one_mul]
    · simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- Subcubes of codimension two and three attain `W = a² + a/4`. -/
theorem subcube_attains {n : ℕ} (I : Finset (Fin n)) (σ : Cube n)
    (hI : I.card = 2 ∨ I.card = 3) :
    W (subcube I σ) = mass (subcube I σ) ^ 2 + mass (subcube I σ) / 4 := by
  rw [W_subcube, mass_subcube]
  rcases hI with h | h <;> rw [h] <;> norm_num

/-- If `coef A i = ± mass A`, then all points of `A` share the same `i`-th bit. -/
theorem coord_const_of_coef {n : ℕ} (A : Finset (Cube n)) (i : Fin n) (s : Fin 2)
    (h : coef A i = sgn s * mass A) : ∀ x ∈ A, x i = s := by
  have hzero : avg (fun x => ind A x * (1 - sgn s * sgn (x i))) = 0 := by
    have : (fun x => ind A x * (1 - sgn s * sgn (x i))) =
        fun x => ind A x - sgn s * (ind A x * sgn (x i)) := by funext x; ring
    rw [this, avg_sub, avg_mul_left]
    change mass A - sgn s * coef A i = 0
    rw [h, ← mul_assoc, sgn_mul_self, one_mul, sub_self]
  intro x hx
  have hnn : ∀ y, 0 ≤ ind A y * (1 - sgn s * sgn (y i)) := by
    intro y
    apply mul_nonneg (ind_nonneg A y)
    rcases sgn_eq_one_or s with h1 | h1 <;> rcases sgn_eq_one_or (y i) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have h0 := eq_zero_of_avg_eq_zero hnn hzero x
  simp only [ind, hx, ite_true, one_mul] at h0
  by_contra hne
  have hs : sgn s * sgn (x i) = -1 := by
    revert hne; generalize x i = b; fin_cases s <;> fin_cases b <;> simp [sgn]
  linarith

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
