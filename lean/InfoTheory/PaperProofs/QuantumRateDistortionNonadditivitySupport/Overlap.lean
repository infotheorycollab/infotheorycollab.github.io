import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Slice
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Model

/-!
# Overlap reduction and the first-weight bound (Lemma 1(1)–(3))
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Squared Frobenius norm. -/
def frob {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ := ∑ x, ∑ y, ‖A x y‖ ^ 2

/-- Real part of the Hilbert–Schmidt inner product `Re⟨A, B⟩ = Re Tr(Aᴴ B)`. -/
def hsRe {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) : ℝ :=
  (∑ x, ∑ y, star (A x y) * B x y).re

/-- `G = √p M₀₀ + √(1-p) M₁₁`: contraction of `Ψ` against the source purification. -/
def Gmat (p : ℝ) (M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ) : Matrix X Y ℂ :=
  Matrix.of fun x y => (Real.sqrt p : ℂ) * M (0, x) (0, y) + (Real.sqrt (1 - p) : ℂ) * M (1, x) (1, y)

/-- The normalized comparison matrix `C = G / ‖G‖_F`. -/
def Cmat (p : ℝ) (M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ) : Matrix X Y ℂ :=
  ((Real.sqrt (frob (Gmat p M)))⁻¹ : ℂ) • Gmat p M

/-- `S = I₂ ⊗ C`. -/
def Smat {R : Type} [DecidableEq R] (C : Matrix X Y ℂ) : Matrix (R × X) (R × Y) ℂ :=
  Matrix.of fun r c => if r.1 = c.1 then C r.2 c.2 else 0

theorem frob_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : 0 ≤ frob A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz for the Hilbert–Schmidt inner product. -/
theorem hsRe_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A B : Matrix m n ℂ) :
    hsRe A B ≤ Real.sqrt (frob A) * Real.sqrt (frob B) := by
  have h := norm_ip_le (fun q : m × n => A q.1 q.2) (fun q => B q.1 q.2)
  have e1 : ip (fun q : m × n => A q.1 q.2) (fun q => B q.1 q.2) = ∑ x, ∑ y, star (A x y) * B x y := by
    rw [ip_apply, Fintype.sum_prod_type]
  have e2 : ∀ C : Matrix m n ℂ, nsq (fun q : m × n => C q.1 q.2) = frob C := by
    intro C; rw [nsq, Fintype.sum_prod_type]; rfl
  rw [e1, e2, e2] at h
  exact (Complex.re_le_norm _).trans h

theorem frob_Smat {R : Type} [Fintype R] [DecidableEq R] (C : Matrix X Y ℂ) :
    frob (Smat (R := R) C) = Fintype.card R * frob C := by
  unfold frob Smat
  simp only [Matrix.of_apply, Fintype.sum_prod_type]
  have h : ∀ (a : R) (x : X), ∑ b : R, ∑ y : Y, ‖(if a = b then C x y else 0)‖ ^ 2 =
      ∑ y, ‖C x y‖ ^ 2 := by
    intro a x
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section Decomp

variable {R : Type} [Fintype R] [DecidableEq R]

/-- `Re⟨A, M⟩ = ∑ᵢ Re⟨uᵢ, A wᵢ⟩` in the singular-vector expansion of `M`. -/
theorem hsRe_decomp (A M : Matrix (R × X) (R × Y) ℂ) :
    hsRe A M = ∑ i, (ip (lvec M i) (A *ᵥ wvec M i)).re := by
  have e1 : ∀ i, star (ip (lvec M i) (A *ᵥ wvec M i)) =
      ∑ r, ∑ c, star (A r c) * (lvec M i r * star (wvec M i c)) := by
    intro i
    simp only [ip_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hc : ∑ r, ∑ c, star (A r c) * M r c = ∑ i, star (ip (lvec M i) (A *ᵥ wvec M i)) := by
    simp only [e1]
    have e2 : ∀ r c, star (A r c) * M r c =
        ∑ i, star (A r c) * (lvec M i r * star (wvec M i c)) := by
      intro r c; rw [M_expand M r c, Finset.mul_sum]
    simp only [e2]
    calc ∑ r, ∑ c, ∑ i, star (A r c) * (lvec M i r * star (wvec M i c))
        = ∑ r, ∑ i, ∑ c, star (A r c) * (lvec M i r * star (wvec M i c)) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold hsRe
  rw [hc, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_re]

/-- `∑ᵢ ‖Aᴴ uᵢ‖² = ‖A‖_F²` (Parseval over the left singular vectors of `M`). -/
theorem sum_nsq_adj_lvec (A M : Matrix (R × X) (R × Y) ℂ) :
    ∑ i, nsq (Aᴴ *ᵥ lvec M i) = frob A := by
  have hcol : ∀ c, ∑ i, ‖(Aᴴ *ᵥ lvec M i) c‖ ^ 2 = ∑ r, ‖A r c‖ ^ 2 := by
    intro c
    have hp := parseval (Umat M) (Umat_unit₂ M) (fun r => A r c)
    unfold nsq at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ((Umat M)ᴴ *ᵥ fun r => A r c) i = star ((Aᴴ *ᵥ lvec M i) c) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star, lvec]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, norm_star]
  unfold nsq frob
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r c => ‖A r c‖ ^ 2)]
  exact Finset.sum_congr rfl fun c _ => hcol c

theorem sum_sv_eq_one {M : Matrix (R × X) (R × Y) ℂ} {w : R → ℝ} (hM : RefMarg M w)
    (hw : ∑ a, w a = 1) : ∑ i, sv M i = 1 := by
  rw [sum_sv, ← hw, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg Complex.re (hM a a)
  simp only [if_true, Complex.ofReal_re, Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← normSq_eq_mul_star, Complex.ofReal_re]

/-- The `S`-adjoint bound `λᵢ ‖Sᴴ uᵢ‖² ≤ wmax ‖C‖_F²` (Lemma 1(2), second assertion). -/
theorem Smat_adj_bound {M : Matrix (R × X) (R × Y) ℂ} {w : R → ℝ} (hM : RefMarg M w) {wmax : ℝ}
    (hw : ∀ a, w a ≤ wmax) (hw0 : 0 ≤ wmax) (C : Matrix X Y ℂ) (i : R × X) :
    sv M i * nsq ((Smat (R := R) C)ᴴ *ᵥ lvec M i) ≤ wmax * frob C := by
  set u := lvec M i
  have h1 : nsq ((Smat (R := R) C)ᴴ *ᵥ u) = ∑ b, nsq (Cᴴ *ᵥ fun x => u (b, x)) := by
    unfold nsq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
    congr 2
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Smat, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab]
    · simp
  have h2 : nsq ((Smat (R := R) C)ᴴ *ᵥ u) =
      ∑ j, sv C j * nsq (slice (lvec C j) u) := by
    rw [h1]
    simp only [nsq_MH_apply C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    rfl
  rw [h2, Finset.mul_sum, show frob C = ∑ j, sv C j from (sum_sv C).symm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hunit : nsq (lvec C j) = 1 := by
    apply Complex.ofReal_injective; rw [← ip_self, lvec_orth]; simp
  have hb := slice_bound hM hw hw0 (lvec C j) hunit i
  calc sv M i * (sv C j * nsq (slice (lvec C j) u))
      = sv C j * (sv M i * nsq (slice (lvec C j) u)) := by ring
    _ ≤ sv C j * wmax := mul_le_mul_of_nonneg_left hb (sv_nonneg C j)
    _ = wmax * sv C j := mul_comm _ _

/-- `Re⟨uᵢ, A wᵢ⟩ ≤ ‖Aᴴ uᵢ‖ √λᵢ`. -/
theorem re_ip_term_le (A M : Matrix (R × X) (R × Y) ℂ) (i : R × X) :
    (ip (lvec M i) (A *ᵥ wvec M i)).re ≤
      Real.sqrt (nsq (Aᴴ *ᵥ lvec M i)) * Real.sqrt (sv M i) := by
  have e := ip_mulVec_left Aᴴ (lvec M i) (wvec M i)
  rw [conjTranspose_conjTranspose] at e
  rw [← e, ← nsq_wvec M i]
  exact (Complex.re_le_norm _).trans (norm_ip_le _ _)

end Decomp

/-! ### Lemma 1(1): overlap reduction -/

theorem frob_Mblock_le {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hM : RefMarg M (qw p))
    (b : Fin 2) : frob (Matrix.of fun x y => M (b, x) (b, y)) ≤ qw p b := by
  have h := congrArg Complex.re (hM b b)
  simp only [if_true, Complex.ofReal_re, Complex.re_sum] at h
  rw [← h]
  unfold frob
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have hsplit : ∑ y, ‖(Matrix.of fun x y => M (b, x) (b, y)) x y‖ ^ 2 ≤
      ∑ b', ∑ y, ‖M (b, x) (b', y)‖ ^ 2 := by
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun b' => ∑ y, ‖M (b, x) (b', y)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  refine hsplit.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← normSq_eq_mul_star, Complex.ofReal_re]

theorem hsRe_Smat_eq (C : Matrix X Y ℂ) (M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ) :
    hsRe (Smat (R := Fin 2) C) M =
      hsRe C (Matrix.of fun x y => M (0, x) (0, y)) + hsRe C (Matrix.of fun x y => M (1, x) (1, y)) := by
  unfold hsRe Smat
  rw [← Complex.add_re]
  congr 1
  simp only [Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, if_true, star_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    show ((0 : Fin 2) = 1) = False from by decide, show ((1 : Fin 2) = 0) = False from by decide,
    if_false]

/-- **Lemma 1(1).** With `z ≤ ‖G‖_F` and `p ≤ z`, the normalized `C` satisfies `‖C‖_F = 1` and
`Re⟨I₂ ⊗ C, M⟩ ≥ √p + (z - p)/√(1-p)`. -/
theorem frob_Cmat {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hg : 0 < frob (Gmat p M)) :
    frob (Cmat p M) = 1 := by
  have hsg : 0 < Real.sqrt (frob (Gmat p M)) := Real.sqrt_pos.mpr hg
  have e : ∀ x y, ‖Cmat p M x y‖ ^ 2 = (frob (Gmat p M))⁻¹ * ‖Gmat p M x y‖ ^ 2 := by
    intro x y
    simp only [Cmat, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsg, inv_pow, Real.sq_sqrt hg.le]
  unfold frob
  simp only [e, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hg.ne'

theorem hsRe_Cmat_G {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p : ℝ} (hg : 0 < frob (Gmat p M)) :
    hsRe (Cmat p M) (Gmat p M) = Real.sqrt (frob (Gmat p M)) := by
  have hsg : 0 < Real.sqrt (frob (Gmat p M)) := Real.sqrt_pos.mpr hg
  have e : ∀ x y, star (Cmat p M x y) * Gmat p M x y =
      (((Real.sqrt (frob (Gmat p M)))⁻¹ * ‖Gmat p M x y‖ ^ 2 : ℝ) : ℂ) := by
    intro x y
    simp only [Cmat, Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    rw [mul_assoc, Complex.conj_mul']
  unfold hsRe
  simp only [e]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]
  simp only [← Finset.mul_sum]
  change (Real.sqrt (frob (Gmat p M)))⁻¹ * frob (Gmat p M) = _
  field_simp
  rw [Real.sq_sqrt hg.le]

/-- **Lemma 1(1).** With `z ≤ ‖G‖_F` and `p ≤ z`, the normalized `C` satisfies `‖C‖_F = 1` and
`Re⟨I₂ ⊗ C, M⟩ ≥ √p + (z - p)/√(1-p)`. -/
theorem overlap {M : Matrix (Fin 2 × X) (Fin 2 × Y) ℂ} {p z : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1)
    (hM : RefMarg M (qw p)) (hz : p ≤ z) (hG : z ^ 2 ≤ frob (Gmat p M)) :
    frob (Cmat p M) = 1 ∧
      Real.sqrt p + (z - p) / Real.sqrt (1 - p) ≤ hsRe (Smat (R := Fin 2) (Cmat p M)) M := by
  have hz0 : 0 < z := by linarith
  have hg : 0 < frob (Gmat p M) := lt_of_lt_of_le (by positivity) hG
  have hfrobC := frob_Cmat hg
  refine ⟨hfrobC, ?_⟩
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hsr : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hG1 : Real.sqrt (frob (Gmat p M)) =
      Real.sqrt p * hsRe (Cmat p M) (Matrix.of fun x y => M (0, x) (0, y)) +
      Real.sqrt (1 - p) * hsRe (Cmat p M) (Matrix.of fun x y => M (1, x) (1, y)) := by
    rw [← hsRe_Cmat_G hg]
    simp only [hsRe, Gmat, Matrix.of_apply, mul_add, Finset.sum_add_distrib, Complex.add_re,
      Complex.re_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_left_comm, Complex.re_ofReal_mul]
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_left_comm, Complex.re_ofReal_mul]
  have hA0 : hsRe (Cmat p M) (Matrix.of fun x y => M (0, x) (0, y)) ≤ Real.sqrt p := by
    refine (hsRe_le _ _).trans ?_
    rw [hfrobC, Real.sqrt_one, one_mul]
    exact Real.sqrt_le_sqrt (by simpa [qw] using frob_Mblock_le hM 0)
  have hzg : z ≤ Real.sqrt (frob (Gmat p M)) := by
    rw [← Real.sqrt_sq hz0.le]; exact Real.sqrt_le_sqrt hG
  rw [hsRe_Smat_eq]
  have hpp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
  have hsr_le : Real.sqrt (1 - p) ≤ Real.sqrt p := Real.sqrt_le_sqrt (by linarith)
  set A0 := hsRe (Cmat p M) (Matrix.of fun x y => M (0, x) (0, y))
  set A1 := hsRe (Cmat p M) (Matrix.of fun x y => M (1, x) (1, y))
  have key : z ≤ Real.sqrt (1 - p) * (A0 + A1) + (Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt p := by
    have := mul_le_mul_of_nonneg_left hA0 (sub_nonneg.mpr hsr_le)
    nlinarith
  have : (z - p) / Real.sqrt (1 - p) ≤ A0 + A1 - Real.sqrt p := by
    rw [div_le_iff₀ hsr]; nlinarith
  linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
