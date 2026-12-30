import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Toolkit

/-!
# The fixed-reference slice bound

If `Tr_X(M Mᴴ) = diag(w)` with `w ≤ wmax`, then for every eigenpair `(λ, u)` of `M Mᴴ` and every
unit vector `x` of the row ancilla, `λ ‖(I_R ⊗ ⟨x|) u‖² ≤ wmax`.  This is Lemma 1(2) of the paper
(with `wmax = p`) and the compression step of Theorem 4 (with `wmax = 1/d`).
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

variable {R X Y : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- The reference marginal of the row space: `Tr_X(M Mᴴ) = diag(w)`. -/
def RefMarg (M : Matrix (R × X) (R × Y) ℂ) (w : R → ℝ) : Prop :=
  ∀ a a', ∑ x, ∑ c, M (a, x) c * star (M (a', x) c) = if a = a' then (w a : ℂ) else 0

/-- The `X`-slice `(I_R ⊗ ⟨x|) u` of a row vector `u`. -/
def slice (x : X → ℂ) (u : R × X → ℂ) : R → ℂ := fun a => ip x (fun x' => u (a, x'))

/-- The block `M_{x'}` of rows with ancilla index `x'`. -/
def rowBlock (M : Matrix (R × X) (R × Y) ℂ) (x' : X) : Matrix R (R × Y) ℂ :=
  Matrix.of fun a c => M (a, x') c

theorem sum_rowBlock {M : Matrix (R × X) (R × Y) ℂ} {w : R → ℝ} (hM : RefMarg M w) :
    ∑ x', rowBlock M x' * (rowBlock M x')ᴴ = diagonal (fun a => (w a : ℂ)) := by
  ext a a'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowBlock, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [hM a a']

theorem sum_nsq_rowBlock {M : Matrix (R × X) (R × Y) ℂ} {w : R → ℝ} (hM : RefMarg M w)
    (y : R → ℂ) : ∑ x', nsq ((rowBlock M x')ᴴ *ᵥ y) = ∑ a, w a * ‖y a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [nsq_mulVec, conjTranspose_conjTranspose]
  have h : ∑ x', ip y ((rowBlock M x' * (rowBlock M x')ᴴ) *ᵥ y) =
      ip y ((∑ x', rowBlock M x' * (rowBlock M x')ᴴ) *ᵥ y) := by
    simp only [ip, Matrix.sum_mulVec, dotProduct_sum]
  rw [h, sum_rowBlock hM, ip_apply]
  simp only [Matrix.mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul, normSq_eq_mul_star]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem MH_apply_tensor (M : Matrix (R × X) (R × Y) ℂ) (y : R → ℂ) (x : X → ℂ) (c : R × Y) :
    (Mᴴ *ᵥ fun r => y r.1 * x r.2) c = ∑ x', x x' * ((rowBlock M x')ᴴ *ᵥ y) c := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, rowBlock, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `‖Mᴴ (y ⊗ x)‖² ≤ ∑ₐ w(a) |y(a)|²` for a unit vector `x`. -/
theorem nsq_MH_tensor_le {M : Matrix (R × X) (R × Y) ℂ} {w : R → ℝ} (hM : RefMarg M w)
    (y : R → ℂ) (x : X → ℂ) (hx : nsq x = 1) :
    nsq (Mᴴ *ᵥ fun r => y r.1 * x r.2) ≤ ∑ a, w a * ‖y a‖ ^ 2 := by
  rw [← sum_nsq_rowBlock hM y]
  unfold nsq
  simp only [MH_apply_tensor]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  have h := norm_ip_sq_le (fun x' => star (((rowBlock M x')ᴴ *ᵥ y) c)) x
  simp only [ip_apply, star_star, hx, mul_one] at h
  unfold nsq at h
  simp only [norm_star] at h
  calc ‖∑ x', x x' * ((rowBlock M x')ᴴ *ᵥ y) c‖ ^ 2
      = ‖∑ x', ((rowBlock M x')ᴴ *ᵥ y) c * x x'‖ ^ 2 := by
        simp only [mul_comm (x _)]
    _ ≤ _ := h

/-- **Slice bound.** -/
theorem slice_bound {M : Matrix (R × X) (R × Y) ℂ} {w : R → ℝ} (hM : RefMarg M w) {wmax : ℝ}
    (hw : ∀ a, w a ≤ wmax) (hw0 : 0 ≤ wmax) (x : X → ℂ) (hx : nsq x = 1) (i : R × X) :
    sv M i * nsq (slice x (lvec M i)) ≤ wmax := by
  set u := lvec M i
  set y := slice x u
  let φ : R × X → ℂ := fun r => y r.1 * x r.2
  have hip : ip u φ = (nsq y : ℂ) := by
    rw [← ip_self, ip_apply, ip_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : star (y a) = ∑ x', x x' * star (u (a, x')) := by
      simp only [y, slice, ip_apply, star_sum, star_mul', star_star]
    rw [hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp only [φ]; ring
  have h1 : sv M i * ‖ip u φ‖ ^ 2 ≤ nsq (Mᴴ *ᵥ φ) := by
    rw [nsq_MH_apply]
    exact Finset.single_le_sum (f := fun j => sv M j * ‖ip (lvec M j) φ‖ ^ 2)
      (fun j _ => mul_nonneg (sv_nonneg M j) (sq_nonneg _)) (Finset.mem_univ i)
  have h2 : nsq (Mᴴ *ᵥ φ) ≤ wmax * nsq y := by
    refine (nsq_MH_tensor_le hM y x hx).trans ?_
    unfold nsq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hw a) (sq_nonneg _)
  rw [hip, Complex.norm_real, Real.norm_of_nonneg (nsq_nonneg y)] at h1
  have hy := nsq_nonneg y
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hw0
  · have : sv M i * nsq y * nsq y ≤ wmax * nsq y := by nlinarith
    exact le_of_mul_le_mul_right this hpos

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
