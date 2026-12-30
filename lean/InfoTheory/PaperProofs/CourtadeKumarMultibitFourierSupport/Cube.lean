import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Hypercontractivity

/-!
# The Boolean cube, Rademacher sums and level-one Fourier weight

The cube `{-1,1}^n` is encoded as `Fin n → Fin 2` with the sign map `sgn 0 = 1`,
`sgn 1 = -1`; expectations are uniform averages `avg`.  For a finite set `A` of points we
define the measure `mass A`, the level-one coefficients `coef A i = E[1_A X_i]` and the
level-one weight `W A = ∑ i, coef A i ^ 2`.
-/

open scoped BigOperators
open InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- The Boolean cube with `n` coordinates. -/
abbrev Cube (n : ℕ) := Fin n → Fin 2

/-- The sign of a bit: `0 ↦ 1`, `1 ↦ -1`. -/
def sgn (b : Fin 2) : ℝ := if b = 0 then 1 else -1

theorem sgn_mul_self (b : Fin 2) : sgn b * sgn b = 1 := by
  fin_cases b <;> simp [sgn]

theorem sgn_sq (b : Fin 2) : sgn b ^ 2 = 1 := by rw [sq, sgn_mul_self]

theorem abs_sgn (b : Fin 2) : |sgn b| = 1 := by fin_cases b <;> simp [sgn]

theorem sgn_eq_one_or (b : Fin 2) : sgn b = 1 ∨ sgn b = -1 := by
  fin_cases b <;> simp [sgn]

theorem avg_fin_two (g : Fin 2 → ℝ) : avg g = (g 0 + g 1) / 2 := by
  simp [avg, Fin.sum_univ_two]

theorem avg_neg' {A : Type*} [Fintype A] (g : A → ℝ) : avg (fun x => - g x) = - avg g := by
  simp [avg, Finset.sum_neg_distrib, neg_div]

theorem avg_sgn : avg (fun b : Fin 2 => sgn b) = 0 := by
  rw [avg_fin_two]; simp [sgn]

/-- Bit flip. -/
def flip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

theorem flip_flip (b : Fin 2) : flip (flip b) = b := by fin_cases b <;> rfl

theorem sgn_flip (b : Fin 2) : sgn (flip b) = - sgn b := by
  fin_cases b <;> simp [sgn, flip]

/-- The antipodal map of the cube. -/
def negPt {n : ℕ} (x : Cube n) : Cube n := fun i => flip (x i)

theorem negPt_negPt {n : ℕ} (x : Cube n) : negPt (negPt x) = x := by
  funext i; simp [negPt, flip_flip]

/-- The antipodal map as an equivalence. -/
def negEquiv (n : ℕ) : Cube n ≃ Cube n where
  toFun := negPt
  invFun := negPt
  left_inv := negPt_negPt
  right_inv := negPt_negPt

theorem avg_negPt {n : ℕ} (F : Cube n → ℝ) : avg (fun x => F (negPt x)) = avg F := by
  unfold avg
  congr 1
  exact (negEquiv n).sum_comp F

/-- Uniform average of a product of coordinate functions. -/
theorem avg_prod {n : ℕ} (g : Fin n → Fin 2 → ℝ) :
    avg (fun x : Cube n => ∏ i, g i (x i)) = ∏ i, avg (g i) := by
  unfold avg
  rw [← Fintype.prod_sum (fun i b => g i b)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem avg_coord {n : ℕ} (i : Fin n) (g : Fin 2 → ℝ) :
    avg (fun x : Cube n => g (x i)) = avg g := by
  classical
  have h := avg_prod (n := n) (fun j => if j = i then g else fun _ => 1)
  have hl : (fun x : Cube n => ∏ j, (if j = i then g else fun _ => (1:ℝ)) (x j)) =
      fun x => g (x i) := by
    funext x
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hl] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj, avg_const]
  · simp

theorem avg_coord_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (g h : Fin 2 → ℝ) :
    avg (fun x : Cube n => g (x i) * h (x j)) = avg g * avg h := by
  classical
  let G : Fin n → Fin 2 → ℝ := fun k => if k = i then g else if k = j then h else fun _ => 1
  have hl : (fun x : Cube n => ∏ k, G k (x k)) = fun x => g (x i) * h (x j) := by
    funext x
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
    rw [Finset.prod_eq_one]
    · simp [G, hij, hij.symm]
    · intro k hk
      simp only [Finset.mem_erase] at hk
      simp [G, hk.1, hk.2.1]
  have h1 := avg_prod G
  rw [hl] at h1
  rw [h1, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  rw [Finset.prod_eq_one]
  · simp [G, hij, hij.symm]
  · intro k hk
    simp only [Finset.mem_erase] at hk
    simp [G, hk.1, hk.2.1, avg_const]

theorem avg_sgn_mul_sgn {n : ℕ} (i j : Fin n) :
    avg (fun x : Cube n => sgn (x i) * sgn (x j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp only [sgn_mul_self, ite_true]
    exact avg_const 1
  · rw [avg_coord_pair h, avg_sgn]; simp [h]

theorem avg_sgn_coord {n : ℕ} (i : Fin n) : avg (fun x : Cube n => sgn (x i)) = 0 := by
  rw [avg_coord i sgn, avg_sgn]

/-! ## Rademacher sums -/

/-- The Rademacher sum `∑ m_i X_i`. -/
noncomputable def rsum {n : ℕ} (m : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, m i * sgn (x i)

theorem rsum_negPt {n : ℕ} (m : Fin n → ℝ) (x : Cube n) : rsum m (negPt x) = - rsum m x := by
  simp [rsum, negPt, sgn_flip, Finset.sum_neg_distrib]

theorem rsum_cons {n : ℕ} (m : Fin (n+1) → ℝ) (b : Fin 2) (x : Cube n) :
    rsum m (Fin.cons b x) = m 0 * sgn b + rsum (fun i => m i.succ) x := by
  simp [rsum, Fin.sum_univ_succ]

theorem avg_rsum {n : ℕ} (m : Fin n → ℝ) : avg (rsum m) = 0 := by
  unfold rsum
  rw [avg_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [avg_mul_left, avg_sgn_coord, mul_zero]

theorem avg_rsum_mul_sgn {n : ℕ} (m : Fin n → ℝ) (j : Fin n) :
    avg (fun x => rsum m x * sgn (x j)) = m j := by
  unfold rsum
  simp_rw [Finset.sum_mul]
  rw [avg_sum]
  simp_rw [mul_assoc, avg_mul_left, avg_sgn_mul_sgn]
  simp

theorem avg_rsum_sq {n : ℕ} (m : Fin n → ℝ) :
    avg (fun x => rsum m x ^ 2) = ∑ i, m i ^ 2 := by
  have : (fun x => rsum m x ^ 2) = fun x => ∑ i, m i * (rsum m x * sgn (x i)) := by
    funext x
    rw [sq]
    conv_lhs => rw [show rsum m x * rsum m x = rsum m x * ∑ i, m i * sgn (x i) from rfl]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this, avg_sum]
  simp_rw [avg_mul_left, avg_rsum_mul_sgn, sq]

/-- Splitting off the first coordinate in an average over the cube. -/
theorem avg_cube_cons {n : ℕ} (F : Cube (n+1) → ℝ) :
    avg F = avg (fun b : Fin 2 => avg (fun x : Cube n => F (Fin.cons b x))) :=
  avg_cons F

/-- The fourth moment of a Rademacher sum. -/
theorem avg_rsum_cube {n : ℕ} (m : Fin n → ℝ) : avg (fun x => rsum m x ^ 3) = 0 := by
  have e : ∀ x, rsum m (negPt x) ^ 3 = -(rsum m x ^ 3) := fun x => by rw [rsum_negPt]; ring
  have := avg_negPt (fun x => rsum m x ^ 3)
  simp only [e, avg_neg'] at this
  linarith

theorem avg_sin_rsum {n : ℕ} (θ : ℝ) (m : Fin n → ℝ) :
    avg (fun x => Real.sin (θ * rsum m x)) = 0 := by
  have e : ∀ x, Real.sin (θ * rsum m (negPt x)) = -Real.sin (θ * rsum m x) := fun x => by
    rw [rsum_negPt, mul_neg, Real.sin_neg]
  have := avg_negPt (fun x => Real.sin (θ * rsum m x))
  simp only [e, avg_neg'] at this
  linarith

theorem avg_rsum_four : ∀ {n : ℕ} (m : Fin n → ℝ),
    avg (fun x => rsum m x ^ 4) = 3 * (∑ i, m i ^ 2) ^ 2 - 2 * ∑ i, m i ^ 4
  | 0, m => by simp [rsum, avg_const]
  | n+1, m => by
    have ih := avg_rsum_four (fun i : Fin n => m i.succ)
    have h2 := avg_rsum_sq (fun i : Fin n => m i.succ)
    have h1 := avg_rsum (fun i : Fin n => m i.succ)
    have h3 := avg_rsum_cube (fun i : Fin n => m i.succ)
    rw [avg_cube_cons]
    simp_rw [rsum_cons]
    generalize rsum (fun i : Fin n => m i.succ) = R at ih h1 h2 h3 ⊢
    have hexp : ∀ b : Fin 2, avg (fun x => (m 0 * sgn b + R x) ^ 4) =
        m 0 ^ 4 + 4 * (m 0 ^ 3 * sgn b) * avg (fun x => R x ^ 3) * 0 +
        6 * m 0 ^ 2 * avg (fun x => R x ^ 2) +
        4 * (m 0 * sgn b) * avg (fun x => R x ^ 3) + avg (fun x => R x ^ 4) := by
      intro b
      have hs3 : sgn b ^ 3 = sgn b := by
        rcases sgn_eq_one_or b with h | h <;> rw [h] <;> norm_num
      have hs4 : sgn b ^ 4 = 1 := by
        rcases sgn_eq_one_or b with h | h <;> rw [h] <;> norm_num
      have hpt : ∀ x, (m 0 * sgn b + R x) ^ 4 =
          m 0 ^ 4 + (4 * (m 0 ^ 3 * sgn b)) * R x + (6 * m 0 ^ 2) * R x ^ 2 +
          (4 * (m 0 * sgn b)) * R x ^ 3 + R x ^ 4 := by
        intro x
        have : (m 0 * sgn b + R x) ^ 4 = m 0 ^ 4 * sgn b ^ 4 +
            4 * (m 0 ^ 3 * sgn b ^ 3) * R x + 6 * m 0 ^ 2 * sgn b ^ 2 * R x ^ 2 +
            4 * (m 0 * sgn b) * R x ^ 3 + R x ^ 4 := by ring
        rw [this, hs4, hs3, sgn_sq]; ring
      simp_rw [hpt, avg_add, avg_const, avg_mul_left]
      rw [h1]; ring
    simp_rw [hexp, h3, ih, h2, mul_zero, add_zero]
    rw [avg_const]
    simp only [Fin.sum_univ_succ]
    ring

/-- The characteristic function of a Rademacher sum factorizes. -/
theorem avg_cos_rsum : ∀ {n : ℕ} (θ : ℝ) (m : Fin n → ℝ),
    avg (fun x => Real.cos (θ * rsum m x)) = ∏ i, Real.cos (θ * m i)
  | 0, θ, m => by simp [rsum, avg_const]
  | n+1, θ, m => by
    have ih := avg_cos_rsum θ (fun i : Fin n => m i.succ)
    have hs0 := avg_sin_rsum θ (fun i : Fin n => m i.succ)
    rw [avg_cube_cons]
    simp_rw [rsum_cons, mul_add, Real.cos_add]
    have hb : ∀ b : Fin 2, Real.cos (θ * (m 0 * sgn b)) = Real.cos (θ * m 0) := by
      intro b; rcases sgn_eq_one_or b with h | h <;> simp [h]
    simp only [hb, avg_sub, avg_mul_left, ih, hs0, mul_zero, sub_zero, avg_const]
    rw [Fin.prod_univ_succ]

/-- The moment generating function of a Rademacher sum factorizes. -/
theorem avg_exp_rsum : ∀ {n : ℕ} (t : ℝ) (m : Fin n → ℝ),
    avg (fun x => Real.exp (t * rsum m x)) = ∏ i, Real.cosh (t * m i)
  | 0, t, m => by simp [rsum, avg_const]
  | n+1, t, m => by
    have ih := avg_exp_rsum t (fun i : Fin n => m i.succ)
    rw [avg_cube_cons]
    simp_rw [rsum_cons, mul_add, Real.exp_add, avg_mul_left, ih]
    rw [avg_fin_two, Fin.prod_univ_succ, Real.cosh_eq]
    simp [sgn]
    ring

/-- Reflection symmetry: `E[(S-t)_+] = E[(-S-t)_+]`. -/
theorem avg_pos_part_symm {n : ℕ} (m : Fin n → ℝ) (t : ℝ) :
    avg (fun x => max (rsum m x - t) 0) = avg (fun x => max (-rsum m x - t) 0) := by
  rw [← avg_negPt (fun x => max (rsum m x - t) 0)]
  simp [rsum_negPt]

theorem avg_pos_part_half {n : ℕ} (m : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    avg (fun x => max (rsum m x - t) 0) = avg (fun x => max (|rsum m x| - t) 0) / 2 := by
  have hpt : ∀ x, max (|rsum m x| - t) 0 = max (rsum m x - t) 0 + max (-rsum m x - t) 0 := by
    intro x
    rcases le_total 0 (rsum m x) with h | h
    · rw [abs_of_nonneg h, max_eq_right (show -rsum m x - t ≤ 0 by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right (show rsum m x - t ≤ 0 by linarith), zero_add]
  simp_rw [hpt, avg_add, ← avg_pos_part_symm m t]
  ring

/-! ## Sets, measure and level-one weight -/

/-- Indicator of a finite set of points. -/
noncomputable def ind {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : ℝ := if x ∈ A then 1 else 0

/-- Uniform measure of `A`. -/
noncomputable def mass {n : ℕ} (A : Finset (Cube n)) : ℝ := avg (ind A)

/-- Level-one Fourier coefficient `E[1_A X_i]`. -/
noncomputable def coef {n : ℕ} (A : Finset (Cube n)) (i : Fin n) : ℝ :=
  avg (fun x => ind A x * sgn (x i))

/-- Level-one Fourier weight `W(A) = ∑_i (E[1_A X_i])²`. -/
noncomputable def W {n : ℕ} (A : Finset (Cube n)) : ℝ := ∑ i, coef A i ^ 2

/-- The subcube fixing the coordinates in `I` to the values `σ`. -/
def subcube {n : ℕ} (I : Finset (Fin n)) (σ : Cube n) : Finset (Cube n) :=
  Finset.univ.filter fun x => ∀ i ∈ I, x i = σ i

theorem ind_nonneg {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : ind A x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_sq {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : ind A x ^ 2 = ind A x := by
  unfold ind; split_ifs <;> norm_num

theorem mass_eq_card {n : ℕ} (A : Finset (Cube n)) : mass A = A.card / 2 ^ n := by
  unfold mass avg ind
  rw [Finset.sum_boole]
  simp

theorem mass_nonneg {n : ℕ} (A : Finset (Cube n)) : 0 ≤ mass A := avg_nonneg (ind_nonneg A)

theorem mass_le_one {n : ℕ} (A : Finset (Cube n)) : mass A ≤ 1 := by
  have := avg_mono (ind_le_one A)
  rwa [avg_const] at this

theorem mass_pos {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) : 0 < mass A := by
  rw [mass_eq_card]
  have : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  positivity

theorem W_nonneg {n : ℕ} (A : Finset (Cube n)) : 0 ≤ W A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `E[1_A · S] = ∑ m_i coef_i`. -/
theorem avg_ind_rsum {n : ℕ} (A : Finset (Cube n)) (m : Fin n → ℝ) :
    avg (fun x => ind A x * rsum m x) = ∑ i, m i * coef A i := by
  unfold rsum
  simp_rw [Finset.mul_sum]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun x : Cube n => ind A x * (m i * sgn (x i))) =
    fun x => m i * (ind A x * sgn (x i)) from funext fun x => by ring, avg_mul_left]
  rfl

/-- The centroid `c(A) = (coef_i / a)_i`. -/
noncomputable def centroid {n : ℕ} (A : Finset (Cube n)) (i : Fin n) : ℝ := coef A i / mass A

theorem abs_coef_le_mass {n : ℕ} (A : Finset (Cube n)) (i : Fin n) : |coef A i| ≤ mass A := by
  unfold coef mass
  rw [abs_le]
  constructor
  · have : avg (fun x => - ind A x) ≤ avg (fun x => ind A x * sgn (x i)) := avg_mono fun x => by
      rcases sgn_eq_one_or (x i) with h | h <;> rw [h] <;> nlinarith [ind_nonneg A x]
    rw [avg_neg'] at this; linarith
  · refine avg_mono fun x => ?_
    rcases sgn_eq_one_or (x i) with h | h <;> rw [h] <;> nlinarith [ind_nonneg A x]

theorem abs_centroid_le_one {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) (i : Fin n) :
    |centroid A i| ≤ 1 := by
  unfold centroid
  rw [abs_div, abs_of_pos (mass_pos hA), div_le_one (mass_pos hA)]
  exact abs_coef_le_mass A i

/-- `‖c(A)‖² = W/a²`. -/
theorem sum_centroid_sq {n : ℕ} (A : Finset (Cube n)) :
    ∑ i, centroid A i ^ 2 = W A / mass A ^ 2 := by
  unfold centroid W
  rw [Finset.sum_div]
  simp_rw [div_pow]

/-- `E[1_A · ⟨c, X⟩] = W/a`. -/
theorem avg_ind_rsum_centroid {n : ℕ} (A : Finset (Cube n)) :
    avg (fun x => ind A x * rsum (centroid A) x) = W A / mass A := by
  rw [avg_ind_rsum]
  unfold centroid W
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
