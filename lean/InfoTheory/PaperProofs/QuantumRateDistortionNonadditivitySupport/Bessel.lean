import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Overlap

/-!
# Normalized Bessel bounds for singular vectors, and the action of `S = I ⊗ C`
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

section General

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem norm_ip_comm (u v : ι → ℂ) : ‖ip u v‖ = ‖ip v u‖ := by
  have : ip v u = star (ip u v) := by
    simp only [ip_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this, norm_star]

theorem ip_eq_zero_of_nsq_zero {u : ι → ℂ} (h : nsq u = 0) (v : ι → ℂ) : ip u v = 0 := by
  have := norm_ip_sq_le u v
  rw [h, zero_mul] at this
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))

/-- Bessel for the normalized right singular vectors `wᵢ / √λᵢ` (terms with `λᵢ = 0` vanish). -/
theorem bessel_wvec (M : Matrix ι κ ℂ) (z : κ → ℂ) :
    ∑ i, ‖ip (wvec M i) z‖ ^ 2 / sv M i ≤ nsq z := by
  classical
  let T := Finset.univ.filter fun i => sv M i ≠ 0
  let e : ι → κ → ℂ := fun i => ((Real.sqrt (sv M i))⁻¹ : ℂ) • wvec M i
  have he : ∀ j ∈ T, ∀ k ∈ T, ip (e j) (e k) = if j = k then 1 else 0 := by
    intro j hj k hk
    have hj' : 0 < sv M j := lt_of_le_of_ne (sv_nonneg M j) (Finset.mem_filter.mp hj).2.symm
    simp only [e, ip, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← ip, wvec_orth]
    split_ifs with h
    · subst h
      have hsq : ((Real.sqrt (sv M j) : ℂ)) ^ 2 = sv M j := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (sv_nonneg M j)]
      have hne : ((Real.sqrt (sv M j) : ℂ)) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hj').ne'
      simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← hsq]
      field_simp
    · simp
  have hb := bessel T e he z
  have hterm : ∀ i ∈ T, ‖ip (e i) z‖ ^ 2 = ‖ip (wvec M i) z‖ ^ 2 / sv M i := by
    intro i _
    simp only [e, ip, star_smul, smul_dotProduct, smul_eq_mul, norm_mul, norm_star, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (sv_nonneg M i)]
    rw [div_eq_inv_mul]
  rw [Finset.sum_congr rfl hterm] at hb
  calc ∑ i, ‖ip (wvec M i) z‖ ^ 2 / sv M i = ∑ i ∈ T, ‖ip (wvec M i) z‖ ^ 2 / sv M i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · push Not at h; rw [h, div_zero]
    _ ≤ nsq z := hb

/-- `‖A wᵢ‖²/λᵢ` summed over all singular directions is at most `‖A‖_F²`. -/
theorem sum_nsq_mulVec_wvec_div {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m κ ℂ)
    (M : Matrix ι κ ℂ) :
    ∑ i, nsq (A *ᵥ wvec M i) / sv M i ≤ ∑ r, ∑ c, ‖A r c‖ ^ 2 := by
  have e : ∀ i r, (A *ᵥ wvec M i) r = ip (fun c => star (A r c)) (wvec M i) := by
    intro i r; simp [Matrix.mulVec, dotProduct, ip_apply]
  unfold nsq
  simp only [e, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  have := bessel_wvec M (fun c => star (A r c))
  simp only [norm_ip_comm (wvec M _)] at this
  refine this.trans (le_of_eq ?_)
  simp [nsq]

/-- `C y = ∑ⱼ xⱼ ⟨βⱼ, y⟩` and hence `‖C y‖² = ∑ⱼ |⟨βⱼ, y⟩|²`. -/
theorem mulVec_expand (C : Matrix ι κ ℂ) (y : κ → ℂ) (x : ι) :
    (C *ᵥ y) x = ∑ j, lvec C j x * ip (wvec C j) y := by
  simp only [Matrix.mulVec, dotProduct, M_expand C, ip_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem nsq_mulVec_eq (C : Matrix ι κ ℂ) (y : κ → ℂ) :
    nsq (C *ᵥ y) = ∑ j, ‖ip (wvec C j) y‖ ^ 2 := by
  have h : C *ᵥ y = Umat C *ᵥ fun j => ip (wvec C j) y := by
    funext x; rw [mulVec_expand]; simp [Matrix.mulVec, dotProduct, lvec]
  have hp := parseval (Umat C)ᴴ (by rw [conjTranspose_conjTranspose, Umat_unit₁])
    (fun j => ip (wvec C j) y)
  rw [conjTranspose_conjTranspose] at hp
  rw [h, hp]; rfl

/-- Operator-norm bound `‖C y‖² ≤ t ‖y‖²` when every squared singular value is `≤ t`. -/
theorem nsq_mulVec_le (C : Matrix ι κ ℂ) {t : ℝ} (ht : ∀ j, sv C j ≤ t) (ht0 : 0 ≤ t)
    (y : κ → ℂ) : nsq (C *ᵥ y) ≤ t * nsq y := by
  rw [nsq_mulVec_eq]
  have hb := bessel_wvec C y
  have : ∀ j, ‖ip (wvec C j) y‖ ^ 2 ≤ t * (‖ip (wvec C j) y‖ ^ 2 / sv C j) := by
    intro j
    rcases (sv_nonneg C j).eq_or_lt with h | h
    · have h0 : nsq (wvec C j) = 0 := by rw [nsq_wvec, ← h]
      rw [ip_eq_zero_of_nsq_zero h0]; simp
    · rw [mul_div_assoc', le_div_iff₀ h]
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (ht j) (sq_nonneg _)
  calc ∑ j, ‖ip (wvec C j) y‖ ^ 2 ≤ ∑ j, t * (‖ip (wvec C j) y‖ ^ 2 / sv C j) :=
        Finset.sum_le_sum fun j _ => this j
    _ = t * ∑ j, ‖ip (wvec C j) y‖ ^ 2 / sv C j := by rw [Finset.mul_sum]
    _ ≤ t * nsq y := mul_le_mul_of_nonneg_left hb ht0

end General

section Smat

variable {R X Y : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

theorem Smat_mulVec (C : Matrix X Y ℂ) (z : R × Y → ℂ) (a : R) (x : X) :
    (Smat (R := R) C *ᵥ z) (a, x) = (C *ᵥ fun y => z (a, y)) x := by
  simp only [Matrix.mulVec, dotProduct, Smat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem nsq_Smat_mulVec (C : Matrix X Y ℂ) (z : R × Y → ℂ) :
    nsq (Smat (R := R) C *ᵥ z) = ∑ a, nsq (C *ᵥ fun y => z (a, y)) := by
  unfold nsq
  rw [Fintype.sum_prod_type]
  simp only [Smat_mulVec]

theorem nsq_prod (z : R × Y → ℂ) : nsq z = ∑ a, nsq (fun y => z (a, y)) := by
  unfold nsq; rw [Fintype.sum_prod_type]

theorem nsq_Smat_le (C : Matrix X Y ℂ) {t : ℝ} (ht : ∀ j, sv C j ≤ t) (ht0 : 0 ≤ t)
    (z : R × Y → ℂ) : nsq (Smat (R := R) C *ᵥ z) ≤ t * nsq z := by
  rw [nsq_Smat_mulVec, nsq_prod, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => nsq_mulVec_le C ht ht0 _

theorem ip_Smat (C : Matrix X Y ℂ) (u : R × X → ℂ) (z : R × Y → ℂ) :
    ip u (Smat (R := R) C *ᵥ z) =
      ∑ a, ∑ j, ip (fun x => u (a, x)) (lvec C j) * ip (wvec C j) (fun y => z (a, y)) := by
  rw [ip_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Smat_mulVec]
  simp only [mulVec_expand, Finset.mul_sum, ip_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Parseval over the left singular vectors of `C`, slice by slice. -/
theorem sum_nsq_slice (C : Matrix X Y ℂ) (u : R × X → ℂ) :
    ∑ j, nsq (slice (lvec C j) u) = nsq u := by
  rw [nsq_prod]
  unfold nsq slice
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp := parseval (Umat C) (Umat_unit₂ C) (fun x => u (a, x))
  unfold nsq at hp
  rw [← hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ip_lvec_eq]

end Smat

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
