import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Bessel

/-!
# Vector and projection lemmas for the near-Bell bound (Theorem 4)
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

section Vec

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem re_star_mul (a b : ℂ) : (star a * b).re = (a * star b).re := by
  simp [Complex.mul_re]

theorem nsq_add (u v : ι → ℂ) : nsq (u + v) = nsq u + nsq v + 2 * (ip u v).re := by
  unfold nsq
  rw [ip_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Complex.sq_norm, Complex.normSq_add, re_star_mul]
  rw [Complex.star_def]

theorem nsq_add_le (u v : ι → ℂ) :
    Real.sqrt (nsq (u + v)) ≤ Real.sqrt (nsq u) + Real.sqrt (nsq v) := by
  rw [Real.sqrt_le_left (by positivity)]
  rw [nsq_add]
  have h := norm_ip_le u v
  have h2 : (ip u v).re ≤ ‖ip u v‖ := Complex.re_le_norm _
  have hu := Real.sq_sqrt (nsq_nonneg u)
  have hv := Real.sq_sqrt (nsq_nonneg v)
  nlinarith

theorem nsq_smul (c : ℂ) (u : ι → ℂ) : nsq (c • u) = ‖c‖ ^ 2 * nsq u := by
  unfold nsq; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [norm_mul, mul_pow]

theorem nsq_neg (u : ι → ℂ) : nsq (-u) = nsq u := by unfold nsq; simp

/-- Eigen-equation `C Cᴴ uⱼ = λⱼ uⱼ`, written as `C wⱼ = λⱼ uⱼ`. -/
theorem mulVec_wvec (C : Matrix ι κ ℂ) (j : ι) : C *ᵥ wvec C j = (sv C j : ℂ) • lvec C j := by
  have h : C *ᵥ wvec C j = (C * Cᴴ) *ᵥ lvec C j := by
    rw [← Matrix.mulVec_mulVec]; rfl
  rw [h, MMH_eq]
  funext r
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : (Umat C)ᴴ *ᵥ lvec C j = Pi.single j 1 := by
    funext i
    have := lvec_orth C i j
    rw [ip_lvec_eq] at this
    rw [this, Pi.single_apply]
  rw [h1, Matrix.mulVec_single_one, Matrix.mulVec, dotProduct]
  simp only [Matrix.col_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, lvec]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro b _ hb; simp [hb]
  · simp

/-- `∑ᵢ ‖Zᴴ uᵢ‖² = ‖Z‖_F²` over the left singular vectors of any `M`. -/
theorem sum_nsq_adj_lvec_gen (Z : Matrix ι κ ℂ) (M : Matrix ι κ ℂ) :
    ∑ i, nsq (Zᴴ *ᵥ lvec M i) = ∑ r, ∑ c, ‖Z r c‖ ^ 2 := by
  have hcol : ∀ c, ∑ i, ‖(Zᴴ *ᵥ lvec M i) c‖ ^ 2 = ∑ r, ‖Z r c‖ ^ 2 := by
    intro c
    have hp := parseval (Umat M) (Umat_unit₂ M) (fun r => Z r c)
    unfold nsq at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Zᴴ *ᵥ lvec M i) c = star (((Umat M)ᴴ *ᵥ fun r => Z r c) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, lvec, star_sum,
        star_mul', star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e, norm_star]
  unfold nsq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r c => ‖Z r c‖ ^ 2)]
  exact Finset.sum_congr rfl fun c _ => hcol c

/-- `‖Z y‖² ≤ ‖Z‖_F² ‖y‖²`. -/
theorem nsq_mulVec_frob (Z : Matrix ι κ ℂ) (y : κ → ℂ) :
    nsq (Z *ᵥ y) ≤ (∑ r, ∑ c, ‖Z r c‖ ^ 2) * nsq y := by
  apply nsq_mulVec_le Z _ (by positivity)
  intro j
  rw [← sum_sv]
  exact Finset.single_le_sum (fun i _ => sv_nonneg Z i) (Finset.mem_univ j)

/-- Operator bound for `C` on vectors orthogonal to its top right singular vector. -/
theorem nsq_mulVec_perp (C : Matrix ι κ ℂ) (j₁ : ι) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ j, j ≠ j₁ → sv C j ≤ t) (y : κ → ℂ) (hy : ip (wvec C j₁) y = 0) :
    nsq (C *ᵥ y) ≤ t * nsq y := by
  rw [nsq_mulVec_eq]
  have hb := bessel_wvec C y
  have : ∀ j, ‖ip (wvec C j) y‖ ^ 2 ≤ t * (‖ip (wvec C j) y‖ ^ 2 / sv C j) := by
    intro j
    by_cases hj : j = j₁
    · subst hj; rw [hy]; simp
    rcases (sv_nonneg C j).eq_or_lt with h | h
    · have h0 : nsq (wvec C j) = 0 := by rw [nsq_wvec, ← h]
      rw [ip_eq_zero_of_nsq_zero h0]; simp
    · rw [mul_div_assoc', le_div_iff₀ h, mul_comm t]
      exact mul_le_mul_of_nonneg_left (ht j hj) (sq_nonneg _)
  calc ∑ j, ‖ip (wvec C j) y‖ ^ 2 ≤ ∑ j, t * (‖ip (wvec C j) y‖ ^ 2 / sv C j) :=
        Finset.sum_le_sum fun j _ => this j
    _ = t * ∑ j, ‖ip (wvec C j) y‖ ^ 2 / sv C j := by rw [Finset.mul_sum]
    _ ≤ t * nsq y := mul_le_mul_of_nonneg_left hb ht0

/-- Operator bound for `Cᴴ` on vectors orthogonal to its top left singular vector. -/
theorem nsq_adj_perp (C : Matrix ι κ ℂ) (j₁ : ι) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ j, j ≠ j₁ → sv C j ≤ t) (x : ι → ℂ) (hx : ip (lvec C j₁) x = 0) :
    nsq (Cᴴ *ᵥ x) ≤ t * nsq x := by
  rw [nsq_MH_apply]
  have hp := parseval (Umat C) (Umat_unit₂ C) x
  rw [← hp]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← ip_lvec_eq]
  by_cases hj : j = j₁
  · subst hj; rw [hx]; simp
  · exact mul_le_mul_of_nonneg_right (ht j hj) (sq_nonneg _)

end Vec

section Proj

variable {R X Y : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- Slice-wise projection off a unit vector `x₁` (the paper's `P`). -/
def Pv (x₁ : X → ℂ) (u : R × X → ℂ) : R × X → ℂ :=
  fun r => u r - x₁ r.2 * ip x₁ (fun x => u (r.1, x))

/-- Slice-wise projection off `w₁` with `‖w₁‖² = κ` (the paper's `Q`). -/
def Qv (w₁ : Y → ℂ) (κ : ℝ) (z : R × Y → ℂ) : R × Y → ℂ :=
  fun c => z c - ((1 / κ : ℝ) : ℂ) * w₁ c.2 * ip w₁ (fun y => z (c.1, y))

theorem ip_add_right (u v w : X → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp only [ip_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_smul_right (u v : X → ℂ) (c : ℂ) : ip u (c • v) = c * ip u v := by
  simp only [ip_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Pv_add (x₁ : X → ℂ) (u v : R × X → ℂ) :
    Pv x₁ (u + v) = Pv x₁ u + Pv x₁ v := by
  funext r
  simp only [Pv, Pi.add_apply]
  rw [show (fun x => u (r.1, x) + v (r.1, x)) = (fun x => u (r.1, x)) + (fun x => v (r.1, x))
    from rfl, ip_add_right]
  ring

theorem Pv_smul (x₁ : X → ℂ) (c : ℂ) (u : R × X → ℂ) : Pv x₁ (c • u) = c • Pv x₁ u := by
  funext r
  simp only [Pv, Pi.smul_apply, smul_eq_mul]
  rw [show (fun x => c * u (r.1, x)) = c • (fun x => u (r.1, x)) from rfl, ip_smul_right]
  ring

theorem Qv_add (w₁ : Y → ℂ) (κ : ℝ) (u v : R × Y → ℂ) :
    Qv w₁ κ (u + v) = Qv w₁ κ u + Qv w₁ κ v := by
  funext r
  simp only [Qv, Pi.add_apply]
  rw [show (fun y => u (r.1, y) + v (r.1, y)) = (fun y => u (r.1, y)) + (fun y => v (r.1, y))
    from rfl, ip_add_right]
  ring

theorem Qv_smul (w₁ : Y → ℂ) (κ : ℝ) (c : ℂ) (u : R × Y → ℂ) :
    Qv w₁ κ (c • u) = c • Qv w₁ κ u := by
  funext r
  simp only [Qv, Pi.smul_apply, smul_eq_mul]
  rw [show (fun y => c * u (r.1, y)) = c • (fun y => u (r.1, y)) from rfl, ip_smul_right]
  ring

/-- Per-slice Pythagoras for a projection off `e` with `‖e‖² = κ > 0`. -/
theorem nsq_proj_slice (e y : X → ℂ) {κ : ℝ} (hκ : 0 < κ) (he : nsq e = κ) :
    nsq (fun x => y x - ((1 / κ : ℝ) : ℂ) * e x * ip e y) = nsq y - ‖ip e y‖ ^ 2 / κ := by
  set c : ℂ := ((1 / κ : ℝ) : ℂ) * ip e y
  have hfun : (fun x => y x - ((1 / κ : ℝ) : ℂ) * e x * ip e y) = y + (-c) • e := by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]; ring
  rw [hfun, nsq_add, nsq_smul, norm_neg, ip_smul_right, he]
  have hie : ip y e = star (ip e y) := by
    simp only [ip_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hie]
  have hc : ‖c‖ = ‖ip e y‖ / κ := by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hκ)]
    ring
  have hre : (-c * star (ip e y)).re = -(‖ip e y‖ ^ 2 / κ) := by
    simp only [c, neg_mul, Complex.neg_re, mul_assoc, ← Complex.star_def]
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  rw [hc, hre]
  field_simp
  ring

theorem nsq_Pv (x₁ : X → ℂ) (hx : nsq x₁ = 1) (u : R × X → ℂ) :
    nsq (Pv x₁ u) = nsq u - nsq (slice x₁ u) := by
  rw [nsq_prod, nsq_prod (R := R) u]
  unfold nsq at *
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := nsq_proj_slice x₁ (fun x => u (a, x)) one_pos hx
  simp only [div_one, Complex.ofReal_one, one_mul] at this
  unfold nsq at this
  simp only [Pv, slice]
  convert this using 2

theorem nsq_Pv_le (x₁ : X → ℂ) (hx : nsq x₁ = 1) (u : R × X → ℂ) : nsq (Pv x₁ u) ≤ nsq u := by
  rw [nsq_Pv x₁ hx]; linarith [nsq_nonneg (slice x₁ u)]

theorem nsq_Qv_le (w₁ : Y → ℂ) {κ : ℝ} (hκ : 0 < κ) (hw : nsq w₁ = κ) (z : R × Y → ℂ) :
    nsq (Qv w₁ κ z) ≤ nsq z := by
  rw [nsq_prod, nsq_prod (R := R) z]
  refine Finset.sum_le_sum fun a _ => ?_
  have := nsq_proj_slice w₁ (fun y => z (a, y)) hκ hw
  simp only [Qv]
  rw [this]
  have : 0 ≤ ‖ip w₁ fun y => z (a, y)‖ ^ 2 / κ := by positivity
  linarith

theorem ip_Qv_slice (w₁ : Y → ℂ) {κ : ℝ} (hκ : 0 < κ) (hw : nsq w₁ = κ) (z : R × Y → ℂ)
    (a : R) : ip w₁ (fun y => Qv w₁ κ z (a, y)) = 0 := by
  have e : (fun y => Qv w₁ κ z (a, y)) =
      (fun y => z (a, y)) + (-(((1 / κ : ℝ) : ℂ) * ip w₁ fun y => z (a, y))) • w₁ := by
    funext y; simp only [Qv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, ip_add_right, ip_smul_right, ip_self, hw]
  have h1 : ((1 / κ : ℝ) : ℂ) * (κ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hκ.ne', Complex.ofReal_one]
  linear_combination (-(ip w₁ fun y => z (a, y))) * h1

theorem ip_Pv_slice (x₁ : X → ℂ) (hx : nsq x₁ = 1) (u : R × X → ℂ) (a : R) :
    ip x₁ (fun x => Pv x₁ u (a, x)) = 0 := by
  have e : (fun x => Pv x₁ u (a, x)) =
      (fun x => u (a, x)) + (-(ip x₁ fun x => u (a, x))) • x₁ := by
    funext x; simp only [Pv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, ip_add_right, ip_smul_right, ip_self, hx]
  simp

/-- `P (I ⊗ C) = (I ⊗ C) Q`, using `C w₁ = κ x₁` and `Cᴴ x₁ = w₁`. -/
theorem Pv_Smat (C : Matrix X Y ℂ) (j₁ : X) (hκ : 0 < sv C j₁) (z : R × Y → ℂ) :
    Pv (lvec C j₁) (Smat (R := R) C *ᵥ z) = Smat (R := R) C *ᵥ Qv (wvec C j₁) (sv C j₁) z := by
  funext ⟨a, x⟩
  simp only [Pv, Qv, Smat_mulVec]
  have h1 : ip (lvec C j₁) (C *ᵥ fun y => z (a, y)) = ip (wvec C j₁) fun y => z (a, y) := by
    have h := ip_mulVec_left Cᴴ (lvec C j₁) (fun y => z (a, y))
    rw [conjTranspose_conjTranspose] at h
    exact h.symm
  have h2 : (C *ᵥ fun y => z (a, y) - ((1 / sv C j₁ : ℝ) : ℂ) * wvec C j₁ y *
      ip (wvec C j₁) fun y => z (a, y)) =
      (C *ᵥ fun y => z (a, y)) - (((1 / sv C j₁ : ℝ) : ℂ) * ip (wvec C j₁) fun y => z (a, y)) •
        (C *ᵥ wvec C j₁) := by
    rw [show (fun y => z (a, y) - ((1 / sv C j₁ : ℝ) : ℂ) * wvec C j₁ y *
        ip (wvec C j₁) fun y => z (a, y)) = (fun y => z (a, y)) -
        (((1 / sv C j₁ : ℝ) : ℂ) * ip (wvec C j₁) fun y => z (a, y)) • wvec C j₁ by
      funext y; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [h2, mulVec_wvec, h1]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have : ((1 / sv C j₁ : ℝ) : ℂ) * (sv C j₁ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hκ.ne', Complex.ofReal_one]
  linear_combination (lvec C j₁ x * ip (wvec C j₁) fun y => z (a, y)) * this

/-- `Q (I ⊗ Cᴴ) = (I ⊗ Cᴴ) P`. -/
theorem Qv_Smat_adj (C : Matrix X Y ℂ) (j₁ : X) (hκ : 0 < sv C j₁) (u : R × X → ℂ) :
    Qv (wvec C j₁) (sv C j₁) (Smat (R := R) Cᴴ *ᵥ u) = Smat (R := R) Cᴴ *ᵥ Pv (lvec C j₁) u := by
  funext ⟨a, y⟩
  simp only [Pv, Qv, Smat_mulVec]
  have h1 : ip (wvec C j₁) (Cᴴ *ᵥ fun x => u (a, x)) =
      (sv C j₁ : ℂ) * ip (lvec C j₁) fun x => u (a, x) := by
    rw [← ip_mulVec_left, mulVec_wvec]
    simp only [ip_apply, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (Cᴴ *ᵥ fun x => u (a, x) - lvec C j₁ x * ip (lvec C j₁) fun x => u (a, x)) =
      (Cᴴ *ᵥ fun x => u (a, x)) - (ip (lvec C j₁) fun x => u (a, x)) • (Cᴴ *ᵥ lvec C j₁) := by
    rw [show (fun x => u (a, x) - lvec C j₁ x * ip (lvec C j₁) fun x => u (a, x)) =
        (fun x => u (a, x)) - (ip (lvec C j₁) fun x => u (a, x)) • lvec C j₁ by
      funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [h1, h2]
  have hw : Cᴴ *ᵥ lvec C j₁ = wvec C j₁ := rfl
  rw [hw]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have : ((1 / sv C j₁ : ℝ) : ℂ) * (sv C j₁ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hκ.ne', Complex.ofReal_one]
  linear_combination (-(wvec C j₁ y * ip (lvec C j₁) fun x => u (a, x))) * this

end Proj

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
