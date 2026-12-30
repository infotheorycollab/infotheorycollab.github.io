import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBlocks

/-!
# Theorem 2 Environment Block Decomposition (`J_Eorth_closed` and `J_Eoff_int`)

Splits `bkmMetric (depolCompRApply p (X_Eps ε ε β)) (depolCompRApply p (sigmaEps ε ε))` into:
1. The orthogonal `{2, 3}` block, proved equal to `J_Eorth_closed p ε β`.
2. The non-orthogonal `{0, 1}` block, proved equal to the explicit rational resolvent integral
   `J_Eoff_int p ε β = ∫ t in Set.Ioi 0, J_Eoff_integrand (depolA p) (depolB p) β ε t`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-! ### Section 1: Explicit `2 × 2` Parity Matrices `S₁, S₂, F` and Integrand -/

/-- Parity-block state `S₁` on `P₁ = span{|00⟩, |11⟩}` (Appendix A). -/
def parS1 (a b ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • !![((a * (1 + ε) : ℝ) : ℂ), ((ε * Real.sqrt (a * b) : ℝ) : ℂ);
                         ((ε * Real.sqrt (a * b) : ℝ) : ℂ), ((b * (1 - ε) : ℝ) : ℂ)]

/-- Parity-block state `S₂` on `P₂ = span{|01⟩, |10⟩}` (Appendix A). -/
def parS2 (a b ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • !![((b * (1 + ε) : ℝ) : ℂ), ((ε * Real.sqrt (a * b) : ℝ) : ℂ);
                         ((ε * Real.sqrt (a * b) : ℝ) : ℂ), ((a * (1 - ε) : ℝ) : ℂ)]

/-- Off-diagonal perturbation block `F : P₂ → P₁` (Appendix A). -/
def parF (a b β ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((ε + β * ε ^ 2) * Real.sqrt (a * b) : ℝ) : ℂ), (a : ℂ);
     (b : ℂ), (((ε - β * ε ^ 2) * Real.sqrt (a * b) : ℝ) : ℂ)]

/-- Determinant `det(S₁ + t I) = (a/2 + t)(b/2 + t) + ((a - b)/2) ε t - (a b / 2) ε²`. -/
def parDet1 (a b ε t : ℝ) : ℝ :=
  (a / 2 + t) * (b / 2 + t) + ((a - b) / 2) * ε * t - (a * b / 2) * ε ^ 2

/-- Determinant `det(S₂ + t I) = (a/2 + t)(b/2 + t) - ((a - b)/2) ε t - (a b / 2) ε²`. -/
def parDet2 (a b ε t : ℝ) : ℝ :=
  (a / 2 + t) * (b / 2 + t) - ((a - b) / 2) * ε * t - (a * b / 2) * ε ^ 2

/-- Numerator `2 Tr(Fᵀ adj(S₁ + t I) F adj(S₂ + t I))` (pure polynomial in `a, b, β, ε, t`). -/
def parNum (a b β ε t : ℝ) : ℝ :=
  let s100 := b * (1 - ε) / 2 + t
  let s111 := a * (1 + ε) / 2 + t
  let s200 := a * (1 - ε) / 2 + t
  let s211 := b * (1 + ε) / 2 + t
  let f00 := ε + β * ε ^ 2
  let f11 := ε - β * ε ^ 2
  let s01 := -ε / 2
  let p00 := (f00 * s100 + b * s01) * (f00 * s200 + a * s01) * (a * b)
  let p01 := (f00 * s01 * (a * b) + b * s111) * (b * s200 + f11 * s01 * (a * b))
  let p10 := (a * s100 + f11 * s01 * (a * b)) * (f00 * s01 * (a * b) + a * s211)
  let p11 := (a * s01 + f11 * s111) * (b * s01 + f11 * s211) * (a * b)
  2 * (p00 + p01 + p10 + p11)

/-- Exact resolvent integrand for the non-orthogonal `{0, 1}` environment block. -/
def J_Eoff_integrand (a b β ε t : ℝ) : ℝ :=
  (2 * ((parF a b β ε)ᴴ * posResolvent (parS1 a b ε) t *
    parF a b β ε * posResolvent (parS2 a b ε) t).trace.re)

/-- Non-orthogonal `{0, 1}` environment BKM contribution `J_{E,off}(p, ε, β)`. -/
def J_Eoff_int (p ε β : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), J_Eoff_integrand (depolA p) (depolB p) β ε t

lemma parDet1_pos {a b ε t : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (ht : 0 ≤ t) : 0 < parDet1 a b ε t := by
  unfold parDet1
  have h1 : (a / 2 + t) * (b / 2 + t) + ((a - b) / 2) * ε * t - a * b / 2 * ε ^ 2 =
      a * b * (1 - 2 * ε ^ 2) / 4 + ((a * (1 + ε) + b * (1 - ε)) / 2) * t + t ^ 2 := by ring
  rw [h1]
  have h2 : 0 < 1 - 2 * ε ^ 2 := by nlinarith
  have h3 : 0 < a * (1 + ε) + b * (1 - ε) := by nlinarith
  nlinarith [sq_nonneg t, mul_pos ha hb]

lemma parDet2_pos {a b ε t : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (ht : 0 ≤ t) : 0 < parDet2 a b ε t := by
  unfold parDet2
  have h1 : (a / 2 + t) * (b / 2 + t) - ((a - b) / 2) * ε * t - a * b / 2 * ε ^ 2 =
      a * b * (1 - 2 * ε ^ 2) / 4 + ((a * (1 - ε) + b * (1 + ε)) / 2) * t + t ^ 2 := by ring
  rw [h1]
  have h2 : 0 < 1 - 2 * ε ^ 2 := by nlinarith
  have h3 : 0 < a * (1 - ε) + b * (1 + ε) := by nlinarith
  nlinarith [sq_nonneg t, mul_pos ha hb]

lemma parS1_strictlyPos {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    IsStrictlyPos (parS1 a b ε) := by
  have hH : (parS1 a b ε).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parS1, Matrix.conjTranspose_apply]
  have hq : ∀ v : Fin 2 → ℂ, (star v ⬝ᵥ (parS1 a b ε).mulVec v).re =
      (1 / 2) * (a * (1 + ε) * ‖v 0‖ ^ 2 + b * (1 - ε) * ‖v 1‖ ^ 2 +
        2 * ε * Real.sqrt (a * b) * (star (v 0) * v 1).re) := by
    intro v
    simp only [parS1, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have h0 : (star (v 0)).re * (v 0).re - (star (v 0)).im * (v 0).im = ‖v 0‖ ^ 2 := by
      have h : (star (v 0) * v 0).re = ‖v 0‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simpa [Complex.mul_re] using h
    have h1 : (star (v 1)).re * (v 1).re - (star (v 1)).im * (v 1).im = ‖v 1‖ ^ 2 := by
      have h : (star (v 1) * v 1).re = ‖v 1‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simpa [Complex.mul_re] using h
    have h01 : (star (v 1)).re * (v 0).re - (star (v 1)).im * (v 0).im =
        (star (v 0)).re * (v 1).re - (star (v 0)).im * (v 1).im := by
      have h : (star (v 1) * v 0).re = (star (v 0) * v 1).re := by
        have hs : star (star (v 0) * v 1) = star (v 1) * v 0 := by rw [star_mul', star_star, mul_comm]
        rw [← hs, Complex.star_def, Complex.conj_re]
      simpa [Complex.mul_re] using h
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    linear_combination (a * (1 + ε) / 2) * h0 + (b * (1 - ε) / 2) * h1 + (ε * Real.sqrt (a * b) / 2) * h01
  have hge : ∀ v : Fin 2 → ℂ, (1 / 8) * min a b * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ (star v ⬝ᵥ (parS1 a b ε).mulVec v).re := by
    intro v; rw [hq v]
    have hcs : |(star (v 0) * v 1).re| ≤ ‖v 0‖ * ‖v 1‖ :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
    have hcross : -(2 * ε * Real.sqrt (a * b) * (‖v 0‖ * ‖v 1‖)) ≤
        2 * ε * Real.sqrt (a * b) * (star (v 0) * v 1).re := by
      have h1 : -(‖v 0‖ * ‖v 1‖) ≤ (star (v 0) * v 1).re := (abs_le.mp hcs).1
      nlinarith [mul_nonneg hε0 (Real.sqrt_nonneg (a * b))]
    have hamgm : 4 * Real.sqrt (a * b) * (‖v 0‖ * ‖v 1‖) ≤ 4 * a * ‖v 0‖ ^ 2 + b * ‖v 1‖ ^ 2 := by
      rw [Real.sqrt_mul ha.le]
      have hsq : 0 ≤ (2 * Real.sqrt a * ‖v 0‖ - Real.sqrt b * ‖v 1‖) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
      have h2 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
      nlinarith
    have hma := min_le_left a b
    have hmb := min_le_right a b
    have h1 : 2 * ε * Real.sqrt (a * b) * (‖v 0‖ * ‖v 1‖) ≤ 2 * ε * a * ‖v 0‖ ^ 2 + (ε / 2) * b * ‖v 1‖ ^ 2 := by
      nlinarith
    have h2 : (1 / 4) * a ≤ a * (1 - ε) := by nlinarith
    have h3 : (1 / 4) * b ≤ b * (1 - 3 * ε / 2) := by nlinarith
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have hpsd : (parS1 a b ε).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨by rw [Complex.zero_re]; exact le_trans (mul_nonneg (by positivity) (by positivity)) (hge v), ?_⟩
    rw [Complex.zero_im]
    have hst : star (star v ⬝ᵥ (parS1 a b ε).mulVec v) = star v ⬝ᵥ (parS1 a b ε).mulVec v := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => star v ⬝ᵥ M.mulVec v) hH.eq
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum] at this ⊢
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (parS1 a b ε j i) = parS1 a b ε i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
      rw [hij]; ring
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  have hpos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hv0 : v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
    have hv1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
    apply hv; ext i; fin_cases i
    · exact hv0
    · exact hv1
  exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (lt_min ha hb)) hpos) (hge v)

lemma parS2_strictlyPos {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    IsStrictlyPos (parS2 a b ε) := by
  have heq : parS2 a b ε = parS1 b a ε := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parS1, parS2, mul_comm a b]
  rw [heq]; exact parS1_strictlyPos hb ha hε0 hε

lemma posResolvent_parS1 {a b ε t : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (ht : 0 ≤ t) :
    posResolvent (parS1 a b ε) t =
      ((parDet1 a b ε t)⁻¹ : ℂ) •
        !![((b * (1 - ε) / 2 + t : ℝ) : ℂ), ((-(ε * Real.sqrt (a * b) / 2) : ℝ) : ℂ);
           ((-(ε * Real.sqrt (a * b) / 2) : ℝ) : ℂ), ((a * (1 + ε) / 2 + t : ℝ) : ℂ)] := by
  refine posResolvent_eq_of_mul_right (parS1_strictlyPos ha hb hε0 hε) ht ?_
  have hD := (parDet1_pos ha hb hε0 hε ht).ne'
  have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [parS1, Matrix.mul_apply, Fin.sum_univ_two]
  · have h : (a * (1 + ε) / 2 + t) * (b * (1 - ε) / 2 + t) - (ε * Real.sqrt (a * b) / 2) ^ 2 = parDet1 a b ε t := by
      unfold parDet1; rw [div_pow, mul_pow, hsq]; ring
    have hR : (((1 / 2 : ℝ) * (a * (1 + ε)) + t) * ((parDet1 a b ε t)⁻¹ * (b * (1 - ε) / 2 + t)) +
        (1 / 2) * (ε * Real.sqrt (a * b)) * ((parDet1 a b ε t)⁻¹ * -(ε * Real.sqrt (a * b) / 2))) = 1 := by
      have h1 : ((a * (1 + ε) / 2 + t) * (b * (1 - ε) / 2 + t) - (ε * Real.sqrt (a * b) / 2) ^ 2) *
          (parDet1 a b ε t)⁻¹ = 1 := by rw [h, mul_inv_cancel₀ hD]
      linear_combination h1
    have hC := congrArg (fun x : ℝ => (x : ℂ)) hR
    push_cast at hC
    linear_combination hC
  · push_cast; ring
  · push_cast; ring
  · have h : (a * (1 + ε) / 2 + t) * (b * (1 - ε) / 2 + t) - (ε * Real.sqrt (a * b) / 2) ^ 2 = parDet1 a b ε t := by
      unfold parDet1; rw [div_pow, mul_pow, hsq]; ring
    have hR : ((1 / 2 : ℝ) * (ε * Real.sqrt (a * b)) * ((parDet1 a b ε t)⁻¹ * -(ε * Real.sqrt (a * b) / 2)) +
        ((1 / 2) * (b * (1 - ε)) + t) * ((parDet1 a b ε t)⁻¹ * (a * (1 + ε) / 2 + t))) = 1 := by
      have h1 : ((a * (1 + ε) / 2 + t) * (b * (1 - ε) / 2 + t) - (ε * Real.sqrt (a * b) / 2) ^ 2) *
          (parDet1 a b ε t)⁻¹ = 1 := by rw [h, mul_inv_cancel₀ hD]
      linear_combination h1
    have hC := congrArg (fun x : ℝ => (x : ℂ)) hR
    push_cast at hC
    linear_combination hC

lemma posResolvent_parS2 {a b ε t : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (ht : 0 ≤ t) :
    posResolvent (parS2 a b ε) t =
      ((parDet2 a b ε t)⁻¹ : ℂ) •
        !![((a * (1 - ε) / 2 + t : ℝ) : ℂ), ((-(ε * Real.sqrt (a * b) / 2) : ℝ) : ℂ);
           ((-(ε * Real.sqrt (a * b) / 2) : ℝ) : ℂ), ((b * (1 + ε) / 2 + t : ℝ) : ℂ)] := by
  have heq : parS2 a b ε = parS1 b a ε := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parS1, parS2, mul_comm a b]
  have hdet : parDet1 b a ε t = parDet2 a b ε t := by unfold parDet1 parDet2; ring
  rw [heq, posResolvent_parS1 hb ha hε0 hε ht, hdet, mul_comm b a]

lemma J_Eoff_integrand_eq {a b ε t : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (ht : 0 ≤ t) (β : ℝ) :
    J_Eoff_integrand a b β ε t = parNum a b β ε t / (parDet1 a b ε t * parDet2 a b ε t) := by
  unfold J_Eoff_integrand
  rw [posResolvent_parS1 ha hb hε0 hε ht, posResolvent_parS2 ha hb hε0 hε ht]
  have hsq : (Real.sqrt (a * b) : ℂ) ^ 2 = ((a * b : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos ha hb).le]
  have hsq4 : (Real.sqrt (a * b) : ℂ) ^ 4 = ((a * b : ℝ) : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  have hD1 : (parDet1 a b ε t : ℂ) ≠ 0 := by exact_mod_cast (parDet1_pos ha hb hε0 hε ht).ne'
  have hD2 : (parDet2 a b ε t : ℂ) ≠ 0 := by exact_mod_cast (parDet2_pos ha hb hε0 hε ht).ne'
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, parF, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
  have h2 : ∀ z : ℂ, (2 : ℝ) * z.re = ((2 : ℂ) * z).re := fun z => by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  rw [h2, ← Complex.ofReal_re (parNum a b β ε t / (parDet1 a b ε t * parDet2 a b ε t))]
  congr 1
  unfold parNum; push_cast
  field_simp [hD1, hD2]
  ring_nf; simp [hsq, hsq4]; ring

/-! ### Section 2: Off-Diagonal Block BKM Formula -/

lemma bkmMetric_fromBlocks_offDiag {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {σ₁ : Matrix I I ℂ} {σ₂ : Matrix J J ℂ} (F : Matrix I J ℂ)
    (hσ₁ : IsStrictlyPos σ₁) (hσ₂ : IsStrictlyPos σ₂) :
    bkmMetric (Matrix.fromBlocks 0 F Fᴴ 0) (Matrix.fromBlocks σ₁ 0 0 σ₂) =
      ∫ t in Set.Ioi (0 : ℝ), 2 * (Fᴴ * posResolvent σ₁ t * F * posResolvent σ₂ t).trace.re := by
  have hXH : (Matrix.fromBlocks (0 : Matrix I I ℂ) F Fᴴ 0).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
  have hσ : IsStrictlyPos (Matrix.fromBlocks σ₁ 0 0 σ₂) := by
    have hq : ∀ v : I ⊕ J → ℂ,
        star v ⬝ᵥ (Matrix.fromBlocks σ₁ 0 0 σ₂).mulVec v =
          star (v ∘ Sum.inl) ⬝ᵥ σ₁.mulVec (v ∘ Sum.inl) +
          star (v ∘ Sum.inr) ⬝ᵥ σ₂.mulVec (v ∘ Sum.inr) := fun v => by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hpsd : (Matrix.fromBlocks σ₁ 0 0 σ₂).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
        hσ₁.isHermitian.eq, hσ₂.isHermitian.eq], fun v => ?_⟩
      rw [hq v]
      exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₁.posSemidef).2 _)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₂.posSemidef).2 _)
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
    rw [hq v, Complex.add_re]
    have hnn1 : 0 ≤ (star (v ∘ Sum.inl) ⬝ᵥ σ₁.mulVec (v ∘ Sum.inl)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₁.posSemidef).2 _)).1
    have hnn2 : 0 ≤ (star (v ∘ Sum.inr) ⬝ᵥ σ₂.mulVec (v ∘ Sum.inr)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₂.posSemidef).2 _)).1
    by_cases h1 : (v ∘ Sum.inl) = 0
    · have h2 : (v ∘ Sum.inr) ≠ 0 := by
        intro h2; apply hv; ext x; cases x with | inl i => exact congrFun h1 i | inr j => exact congrFun h2 j
      linarith [isStrictlyPos_quad_pos hσ₂ h2]
    · linarith [isStrictlyPos_quad_pos hσ₁ h1]
  rw [bkmMetric_eq_resolvent_integral hXH hσ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hres : posResolvent (Matrix.fromBlocks σ₁ 0 0 σ₂) t =
      Matrix.fromBlocks (posResolvent σ₁ t) 0 0 (posResolvent σ₂ t) := by
    refine posResolvent_eq_of_mul_right hσ (Set.mem_Ioi.mp ht).le ?_
    have h1 : (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) = Matrix.fromBlocks 1 0 0 1 := by
      ext x y; cases x <;> cases y <;> simp [Matrix.one_apply]
    have hsmul : (t : ℂ) • Matrix.fromBlocks (1 : Matrix I I ℂ) 0 0 (1 : Matrix J J ℂ) =
        Matrix.fromBlocks ((t : ℂ) • 1) 0 0 ((t : ℂ) • 1) := by
      ext x y; cases x <;> cases y <;> simp [Matrix.fromBlocks]
    rw [h1, hsmul, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
    simp only [add_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul,
      posResolvent_mul_right hσ₁ (Set.mem_Ioi.mp ht).le,
      posResolvent_mul_right hσ₂ (Set.mem_Ioi.mp ht).le]
  rw [hres, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Complex.add_re]
  have hcyc : (F * posResolvent σ₂ t * Fᴴ * posResolvent σ₁ t).trace =
      (Fᴴ * posResolvent σ₁ t * F * posResolvent σ₂ t).trace := by
    rw [Matrix.mul_assoc (F * posResolvent σ₂ t), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hcyc' : ∑ x : I, (F * posResolvent σ₂ t * Fᴴ * posResolvent σ₁ t) x x =
      ∑ x : J, (Fᴴ * posResolvent σ₁ t * F * posResolvent σ₂ t) x x := by
    simpa [Matrix.trace, Matrix.diag] using hcyc
  rw [hcyc']; ring

/-! ### Section 3: Environment Split `bkm_depolCompR_eq_JEorth_add_JEoff` -/

private def eSplitEnv : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 × Fin 2) ≃ Fin 2 × Fin 4 :=
  { toFun := fun x => match x with
      | Sum.inl (Sum.inl 0) => (0, 0)
      | Sum.inl (Sum.inl 1) => (1, 1)
      | Sum.inl (Sum.inr 0) => (0, 1)
      | Sum.inl (Sum.inr 1) => (1, 0)
      | Sum.inr (r, 0) => (r, 2)
      | Sum.inr (r, 1) => (r, 3)
    invFun := fun ⟨r, e⟩ =>
      match r, e with
      | 0, 0 => Sum.inl (Sum.inl 0)
      | 1, 1 => Sum.inl (Sum.inl 1)
      | 0, 1 => Sum.inl (Sum.inr 0)
      | 1, 0 => Sum.inl (Sum.inr 1)
      | 0, 2 => Sum.inr (0, 0)
      | 1, 2 => Sum.inr (1, 0)
      | 0, 3 => Sum.inr (0, 1)
      | 1, 3 => Sum.inr (1, 1)
    left_inv := fun x => by
      rcases x with (i | i) | ⟨r, k⟩
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
      · fin_cases r <;> fin_cases k <;> rfl
    right_inv := fun ⟨r, e⟩ => by fin_cases r <;> fin_cases e <;> rfl }

set_option maxHeartbeats 800000 in
private lemma depolCompR_sigmaEps_split {p ε : ℝ} (hp0 : 0 < p) (hp : p < 3 / 4) :
    (depolCompRApply p (sigmaEps ε ε)).submatrix eSplitEnv eSplitEnv =
      Matrix.fromBlocks (Matrix.fromBlocks (parS1 (depolA p) (depolB p) ε) 0 0 (parS2 (depolA p) (depolB p) ε)) 0 0
        (Matrix.of fun ⟨r1, k1⟩ ⟨r2, k2⟩ =>
          depolCompRApply p (sigmaEps ε ε) (r1, ⟨k1.val + 2, by omega⟩) (r2, ⟨k2.val + 2, by omega⟩)) := by
  have ha : 0 < depolA p := by unfold depolA; linarith
  have hb : 0 < depolB p := by unfold depolB; linarith
  have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb.le]
  have hsqAB : (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolB p) : ℂ) =
      (Real.sqrt (depolA p * depolB p) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul ha.le]
  ext x y
  rcases x with (i | i) | ⟨r1, k1⟩ <;> rcases y with (j | j) | ⟨r2, k2⟩
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parS1, parS2, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, ← hsqAB] <;>
      (try ring_nf) <;> (try simp [hsqA, hsqB]) <;> ring
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parS1, parS2, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
  · fin_cases i <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parS1, parS2, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parS1, parS2, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, ← hsqAB] <;>
      (try ring_nf) <;> (try simp [hsqA, hsqB]) <;> ring
  · fin_cases i <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases r1 <;> fin_cases k1 <;> fin_cases j <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases r1 <;> fin_cases k1 <;> fin_cases j <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases r1 <;> fin_cases k1 <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [eSplitEnv, Matrix.submatrix_apply]

set_option maxHeartbeats 800000 in
private lemma depolCompR_XEps_split {p ε β : ℝ} (hp0 : 0 < p) (hp : p < 3 / 4) :
    (depolCompRApply p (X_Eps ε ε β)).submatrix eSplitEnv eSplitEnv =
      Matrix.fromBlocks (Matrix.fromBlocks 0 (parF (depolA p) (depolB p) β ε)
        (parF (depolA p) (depolB p) β ε)ᴴ 0) 0 0
        (Matrix.of fun ⟨r1, k1⟩ ⟨r2, k2⟩ =>
          depolCompRApply p (X_Eps ε ε β) (r1, ⟨k1.val + 2, by omega⟩) (r2, ⟨k2.val + 2, by omega⟩)) := by
  have ha : 0 < depolA p := by unfold depolA; linarith
  have hb : 0 < depolB p := by unfold depolB; linarith
  have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb.le]
  have hsqAB : (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolB p) : ℂ) =
      (Real.sqrt (depolA p * depolB p) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul ha.le]
  ext x y
  rcases x with (i | i) | ⟨r1, k1⟩ <;> rcases y with (j | j) | ⟨r2, k2⟩
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parF, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parF, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, ← hsqAB] <;>
      (try ring_nf) <;> (try simp [hsqA, hsqB]) <;> ring
  · fin_cases i <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parF, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, ← hsqAB] <;>
      (try ring_nf) <;> (try simp [hsqA, hsqB]) <;> ring
  · fin_cases i <;> fin_cases j <;>
      simp [eSplitEnv, parF, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
  · fin_cases i <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases r1 <;> fin_cases k1 <;> fin_cases j <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases r1 <;> fin_cases k1 <;> fin_cases j <;>
      simp [eSplitEnv, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX,
        pauliY, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I]
  · fin_cases r1 <;> fin_cases k1 <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [eSplitEnv, Matrix.submatrix_apply]

set_option maxHeartbeats 800000 in
/-- **Environment BKM Decomposition**:
For `p ∈ (0, 3/4)` and `ε ∈ (0, 1/2)`:
`bkmMetric (depolCompRApply p (X_Eps ε ε β)) (depolCompRApply p (sigmaEps ε ε)) = J_Eorth_closed p ε β + J_Eoff_int p ε β`. -/
theorem bkm_depolCompR_eq_JEorth_add_JEoff {p ε : ℝ} (hp0 : 0 < p) (hp : p < 3 / 4)
    (hε0 : 0 < ε) (hε : ε < 1 / 2) (β : ℝ) :
    bkmMetric (depolCompRApply p (X_Eps ε ε β)) (depolCompRApply p (sigmaEps ε ε)) =
      J_Eorth_closed p ε β + J_Eoff_int p ε β := by
  set a := depolA p
  set b := depolB p
  have ha : 0 < a := by unfold a depolA; linarith
  have hb : 0 < b := by unfold b depolB; linarith
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb.le]
  let eSplit := eSplitEnv
  -- Orthogonal block `S_orth, X_orth` on `Fin 2 × Fin 2` (before `U_orth` rotation)
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let Uorth : Matrix (Fin 2) (Fin 2) ℂ := !![c, -c * Complex.I; c, c * Complex.I]
  have hc2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hUorth_r : Uorth * Uorthᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Uorth, c, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;> simp [Complex.I_sq, hc2] <;> norm_num
  have hUorth_l : Uorthᴴ * Uorth = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Uorth, c, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;> simp [Complex.I_sq, hc2] <;> norm_num
  let U2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliI ⊗ₖ Uorth
  have hI_H : pauliIᴴ = pauliI := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliI, Matrix.conjTranspose_apply]
  have hU2_r : U2 * U2ᴴ = 1 := by
    dsimp only [U2]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUorth_r]
    have hI : pauliI * pauliIᴴ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [hI]; ext ⟨a1, b1⟩ ⟨a2, b2⟩; fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Matrix.kroneckerMap_apply]
  have hU2_l : U2ᴴ * U2 = 1 := by
    dsimp only [U2]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUorth_l]
    have hI : pauliIᴴ * pauliI = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [hI]; ext ⟨a1, b1⟩ ⟨a2, b2⟩; fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Matrix.kroneckerMap_apply]
  have hU2_kron : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), U2 * (A ⊗ₖ B) * U2ᴴ = A ⊗ₖ (Uorth * B * Uorthᴴ) := fun A B => by
    dsimp only [U2]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hI_H]
    have h1 : pauliI * A * pauliI = A := by
      have hi : pauliI = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliI]
      rw [hi, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
  have hUorth_I : Uorth * pauliI * Uorthᴴ = pauliI := by
    have hi : pauliI = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliI]
    rw [hi, Matrix.mul_one, hUorth_r]
  have hUorth_Y : Uorth * pauliY * Uorthᴴ = pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Uorth, c, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I] <;>
      ring_nf <;> simp [Complex.I_sq, hc2] <;> norm_num
  -- Define the `{2, 3}` subblocks
  let S_orth : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun ⟨r1, k1⟩ ⟨r2, k2⟩ => depolCompRApply p (sigmaEps ε ε) (r1, ⟨k1.val + 2, by omega⟩) (r2, ⟨k2.val + 2, by omega⟩)
  let X_orth : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun ⟨r1, k1⟩ ⟨r2, k2⟩ => depolCompRApply p (X_Eps ε ε β) (r1, ⟨k1.val + 2, by omega⟩) (r2, ⟨k2.val + 2, by omega⟩)
  -- Check that `eSplit` reindexes `depolCompRApply` into `fromBlocks (fromBlocks S1 0 0 S2) 0 0 S_orth`
  have hS_split : (depolCompRApply p (sigmaEps ε ε)).submatrix eSplit eSplit =
      Matrix.fromBlocks (Matrix.fromBlocks (parS1 a b ε) 0 0 (parS2 a b ε)) 0 0 S_orth :=
    depolCompR_sigmaEps_split hp0 hp
  have hX_split : (depolCompRApply p (X_Eps ε ε β)).submatrix eSplit eSplit =
      Matrix.fromBlocks (Matrix.fromBlocks 0 (parF a b β ε) (parF a b β ε)ᴴ 0) 0 0 X_orth :=
    depolCompR_XEps_split hp0 hp
  -- Check that `U2 * S_orth * U2ᴴ` equals `(2b) • (s_+ ⊕ s_-)` and `U2 * X_orth * U2ᴴ` equals `(2b) • (X_+ ⊕ X_-)`
  let e2 : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 :=
    { toFun := fun x => match x with | Sum.inl r => (r, 0) | Sum.inr r => (r, 1)
      invFun := fun ⟨r, k⟩ => if k = 0 then Sum.inl r else Sum.inr r
      left_inv := fun x => by cases x <;> simp
      right_inv := fun ⟨r, k⟩ => by fin_cases k <;> simp }
  let Splus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 4 : ℝ) : ℂ) • (pauliI + (ε : ℂ) • pauliZ + (ε : ℂ) • pauliX)
  let Sminus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 4 : ℝ) : ℂ) • (pauliI + (ε : ℂ) • pauliZ + ((-ε : ℝ) : ℂ) • pauliX)
  let Xplus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((ε / 2 : ℝ) : ℂ) • pauliI + ((β * ε ^ 2 / 2 : ℝ) : ℂ) • pauliZ + ((1 / 2 : ℝ) : ℂ) • pauliX
  let Xminus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((-(ε / 2) : ℝ) : ℂ) • pauliI + ((-(β * ε ^ 2 / 2) : ℝ) : ℂ) • pauliZ + ((1 / 2 : ℝ) : ℂ) • pauliX
  have hSorth_eq : S_orth = ((b / 2 : ℝ) : ℂ) •
      (pauliI ⊗ₖ pauliI + (ε : ℂ) • (pauliZ ⊗ₖ pauliI) + (ε : ℂ) • (pauliX ⊗ₖ pauliY)) := by
    ext ⟨r1, k1⟩ ⟨r2, k2⟩
    fin_cases r1 <;> fin_cases k1 <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [S_orth, depolCompRApply, depolKraus, sigmaEps, pauliI, pauliX, pauliY, pauliZ, b,
        Matrix.kroneckerMap_apply, Fin.sum_univ_two, Complex.conj_ofReal, Complex.conj_I] <;>
      (try ring_nf) <;> (try simp [Complex.I_sq, hsqB]) <;> (try ring)
  have hXorth_eq : X_orth = (b : ℂ) •
      (pauliX ⊗ₖ pauliI + (ε : ℂ) • (pauliI ⊗ₖ pauliY) + ((β * ε ^ 2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliY)) := by
    ext ⟨r1, k1⟩ ⟨r2, k2⟩
    fin_cases r1 <;> fin_cases k1 <;> fin_cases r2 <;> fin_cases k2 <;>
      simp [X_orth, depolCompRApply, depolKraus, X_Eps, pauliI, pauliX, pauliY, pauliZ, b,
        Matrix.kroneckerMap_apply, Fin.sum_univ_two, Complex.conj_ofReal, Complex.conj_I] <;>
      (try ring_nf) <;> (try simp [Complex.I_sq, hsqB]) <;> (try ring)
  have hUSorth_eq : U2 * S_orth * U2ᴴ = ((b / 2 : ℝ) : ℂ) •
      (pauliI ⊗ₖ pauliI + (ε : ℂ) • (pauliZ ⊗ₖ pauliI) + (ε : ℂ) • (pauliX ⊗ₖ pauliZ)) := by
    rw [hSorth_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hU2_kron, hU2_kron, hU2_kron, hUorth_I, hUorth_Y]
  have hUXorth_eq : U2 * X_orth * U2ᴴ = (b : ℂ) •
      (pauliX ⊗ₖ pauliI + (ε : ℂ) • (pauliI ⊗ₖ pauliZ) + ((β * ε ^ 2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ)) := by
    rw [hXorth_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hU2_kron, hU2_kron, hU2_kron, hUorth_I, hUorth_Y]
  have hSorth_diag : (U2 * S_orth * U2ᴴ).submatrix e2 e2 =
      ((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Splus 0 0 Sminus := by
    rw [hUSorth_eq]; ext x y
    rcases x with r1 | r1 <;> rcases y with r2 | r2 <;> fin_cases r1 <;> fin_cases r2 <;>
      simp [e2, Splus, Sminus, pauliI, pauliX, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] <;>
      push_cast <;> ring
  have hXorth_diag : (U2 * X_orth * U2ᴴ).submatrix e2 e2 =
      ((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Xplus 0 0 Xminus := by
    rw [hUXorth_eq]; ext x y
    rcases x with r1 | r1 <;> rcases y with r2 | r2 <;> fin_cases r1 <;> fin_cases r2 <;>
      simp [e2, Xplus, Xminus, pauliI, pauliX, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] <;>
      push_cast <;> ring
  -- Strict positivity & Hermiticity of the blocks
  have hr_pos : 0 < Real.sqrt (ε ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr_lt : Real.sqrt (ε ^ 2 + ε ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; nlinarith
  have hSp_pos : IsStrictlyPos Splus := by
    -- `Splus` is the `p = 0` (`η = 1`) case of `Bplus`!
    have hH : Splus.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Splus, pauliI, pauliZ, pauliX, Matrix.conjTranspose_apply]
    have hq : ∀ v : Fin 2 → ℂ, (star v ⬝ᵥ Splus.mulVec v).re =
        (1 / 4) * ((1 + ε) * ‖v 0‖ ^ 2 + (1 - ε) * ‖v 1‖ ^ 2 + 2 * ε * (star (v 0) * v 1).re) := by
      intro v
      simp only [Splus, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, pauliI, pauliZ, pauliX,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, one_mul, mul_neg]
      have h0 : (star (v 0)).re * (v 0).re - (star (v 0)).im * (v 0).im = ‖v 0‖ ^ 2 := by
        have h : (star (v 0) * v 0).re = ‖v 0‖ ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simpa [Complex.mul_re] using h
      have h1 : (star (v 1)).re * (v 1).re - (star (v 1)).im * (v 1).im = ‖v 1‖ ^ 2 := by
        have h : (star (v 1) * v 1).re = ‖v 1‖ ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simpa [Complex.mul_re] using h
      have h01 : (star (v 1)).re * (v 0).re - (star (v 1)).im * (v 0).im =
          (star (v 0)).re * (v 1).re - (star (v 0)).im * (v 1).im := by
        have h : (star (v 1) * v 0).re = (star (v 0) * v 1).re := by
          have hs : star (star (v 0) * v 1) = star (v 1) * v 0 := by rw [star_mul', star_star, mul_comm]
          rw [← hs, Complex.star_def, Complex.conj_re]
        simpa [Complex.mul_re] using h
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, zero_mul, mul_zero, sub_zero, add_zero, neg_zero]
      linear_combination (1 / 4 + ε / 4) * h0 + (1 / 4 - ε / 4) * h1 + (ε / 4) * h01
    have hge : ∀ v : Fin 2 → ℂ, ((1 - 2 * ε) / 4) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ (star v ⬝ᵥ Splus.mulVec v).re := by
      intro v; rw [hq v]
      have hcs : |(star (v 0) * v 1).re| ≤ ‖v 0‖ * ‖v 1‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
      have h1 : -(‖v 0‖ * ‖v 1‖) ≤ (star (v 0) * v 1).re := (abs_le.mp hcs).1
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
    have hpsd : Splus.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun v => ?_⟩
      rw [Complex.le_def]
      refine ⟨by rw [Complex.zero_re]; exact le_trans (mul_nonneg (by linarith) (by positivity)) (hge v), ?_⟩
      rw [Complex.zero_im]
      have hst : star (star v ⬝ᵥ Splus.mulVec v) = star v ⬝ᵥ Splus.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : star (Splus j i) = Splus i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
        rw [hij]; ring
      have him := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
    have hpos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      by_contra hle; push Not at hle
      have hv0 : v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
      have hv1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
      apply hv; ext i; fin_cases i
      · exact hv0
      · exact hv1
    exact lt_of_lt_of_le (mul_pos (by linarith) hpos) (hge v)
  have hZ_u : pauliZ * pauliZᴴ = 1 := by rw [pauliZ_isHermitian.eq]; exact pauliMat_mul_self 3
  have hZ_u' : pauliZᴴ * pauliZ = 1 := by rw [pauliZ_isHermitian.eq]; exact pauliMat_mul_self 3
  have hZ_S : pauliZ * Splus * pauliZᴴ = Sminus := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Splus, Sminus, pauliI, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring
  have hZ_X : pauliZ * Xplus * pauliZᴴ = -Xminus := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xplus, Xminus, pauliI, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring
  have hSm_pos : IsStrictlyPos Sminus := by rw [← hZ_S]; exact isStrictlyPos_unitary_conj hSp_pos hZ_u
  have hXpH : Xplus.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xplus, pauliI, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have hXmH : Xminus.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xminus, pauliI, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have hS1_pos : IsStrictlyPos (parS1 a b ε) := parS1_strictlyPos ha hb hε0.le hε.le
  have hS2_pos : IsStrictlyPos (parS2 a b ε) := parS2_strictlyPos ha hb hε0.le hε.le
  -- Helper: strict positivity of `fromBlocks`
  have hfrom_pos : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {A : Matrix I I ℂ} {B : Matrix J J ℂ}, IsStrictlyPos A → IsStrictlyPos B →
      IsStrictlyPos (Matrix.fromBlocks A 0 0 B) := by
    intro I J _ _ _ _ A B hA hB
    have hq : ∀ v : I ⊕ J → ℂ, star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B).mulVec v =
        star (v ∘ Sum.inl) ⬝ᵥ A.mulVec (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ B.mulVec (v ∘ Sum.inr) := fun v => by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hpsd : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
        hA.isHermitian.eq, hB.isHermitian.eq], fun v => ?_⟩
      rw [hq v]; exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 _)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.posSemidef).2 _)
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
    rw [hq v, Complex.add_re]
    have hnn1 : 0 ≤ (star (v ∘ Sum.inl) ⬝ᵥ A.mulVec (v ∘ Sum.inl)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 _)).1
    have hnn2 : 0 ≤ (star (v ∘ Sum.inr) ⬝ᵥ B.mulVec (v ∘ Sum.inr)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.posSemidef).2 _)).1
    by_cases h1 : (v ∘ Sum.inl) = 0
    · have h2 : (v ∘ Sum.inr) ≠ 0 := by
        intro h2; apply hv; ext x; cases x with | inl i => exact congrFun h1 i | inr j => exact congrFun h2 j
      linarith [isStrictlyPos_quad_pos hB h2]
    · linarith [isStrictlyPos_quad_pos hA h1]
  have hSpm_pos : IsStrictlyPos (Matrix.fromBlocks Splus 0 0 Sminus) := hfrom_pos hSp_pos hSm_pos
  have h2bSpm_pos : IsStrictlyPos (((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Splus 0 0 Sminus) := by
    have hcC : (0 : ℂ) ≤ ((2 * b : ℝ) : ℂ) := Complex.le_def.mpr ⟨by simp; linarith, by simp⟩
    refine isStrictlyPos_of_posSemidef_quad_pos (hSpm_pos.posSemidef.smul hcC) fun v hv => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_pos (by linarith) (isStrictlyPos_quad_pos hSpm_pos hv)
  have hSorth_pos : IsStrictlyPos S_orth := by
    have hU_pos : IsStrictlyPos (U2 * S_orth * U2ᴴ) := by
      have hsub : U2 * S_orth * U2ᴴ = (((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Splus 0 0 Sminus).submatrix e2.symm e2.symm := by
        rw [← hSorth_diag]; ext i j; simp [Matrix.submatrix_apply]
      rw [hsub]
      have hq : ∀ v : Fin 2 × Fin 2 → ℂ,
          star v ⬝ᵥ ((((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Splus 0 0 Sminus).submatrix e2.symm e2.symm).mulVec v =
            star (v ∘ e2) ⬝ᵥ (((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Splus 0 0 Sminus).mulVec (v ∘ e2) := fun v => by
        simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Function.comp_apply]
        rw [← e2.symm.sum_comp]; refine Finset.sum_congr rfl fun j₁ _ => ?_
        refine congrArg₂ (· * ·) (by simp) ?_
        rw [← e2.symm.sum_comp]; simp
      have hpsd : ((((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Splus 0 0 Sminus).submatrix e2.symm e2.symm).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]; exact congrFun (congrFun h2bSpm_pos.isHermitian.eq _) _,
          fun v => by rw [hq v]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2bSpm_pos.posSemidef).2 _⟩
      refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
      rw [hq v]; refine isStrictlyPos_quad_pos h2bSpm_pos fun h0 => hv ?_
      ext i; have := congrFun h0 (e2.symm i); simpa using this
    have hrec : S_orth = U2ᴴ * (U2 * S_orth * U2ᴴ) * U2 := by
      calc S_orth = (U2ᴴ * U2) * S_orth * (U2ᴴ * U2) := by rw [hU2_l, Matrix.one_mul, Matrix.mul_one]
        _ = U2ᴴ * (U2 * S_orth * U2ᴴ) * U2 := by simp only [Matrix.mul_assoc]
    rw [hrec]
    have hU2_l' : U2ᴴ * (U2ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU2_l
    have hres := isStrictlyPos_unitary_conj hU_pos hU2_l'
    rwa [Matrix.conjTranspose_conjTranspose] at hres
  have hXorth_H : X_orth.IsHermitian := by
    have hUXH : (U2 * X_orth * U2ᴴ).IsHermitian := by
      have hsub : U2 * X_orth * U2ᴴ = (((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Xplus 0 0 Xminus).submatrix e2.symm e2.symm := by
        rw [← hXorth_diag]; ext i j; simp [Matrix.submatrix_apply]
      rw [hsub]; ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      have hH : (((2 * b : ℝ) : ℂ) • Matrix.fromBlocks Xplus 0 0 Xminus).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.fromBlocks_conjTranspose, hXpH.eq, hXmH.eq]
      exact congrFun (congrFun hH.eq _) _
    have hrec : X_orth = U2ᴴ * (U2 * X_orth * U2ᴴ) * U2 := by
      calc X_orth = (U2ᴴ * U2) * X_orth * (U2ᴴ * U2) := by rw [hU2_l, Matrix.one_mul, Matrix.mul_one]
        _ = U2ᴴ * (U2 * X_orth * U2ᴴ) * U2 := by simp only [Matrix.mul_assoc]
    rw [hrec, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hUXH.eq]
    simp only [Matrix.mul_assoc]
  have hS12_pos : IsStrictlyPos (Matrix.fromBlocks (parS1 a b ε) 0 0 (parS2 a b ε)) := hfrom_pos hS1_pos hS2_pos
  have hF_H : (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) (parF a b β ε) (parF a b β ε)ᴴ 0).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
  have hE_pos : IsStrictlyPos (depolCompRApply p (sigmaEps ε ε)) := by
    have hfull := hfrom_pos hS12_pos hSorth_pos
    have hsub : depolCompRApply p (sigmaEps ε ε) =
        (Matrix.fromBlocks (Matrix.fromBlocks (parS1 a b ε) 0 0 (parS2 a b ε)) 0 0 S_orth).submatrix eSplit.symm eSplit.symm := by
      rw [← hS_split]; ext i j; simp [Matrix.submatrix_apply]
    rw [hsub]
    have hq : ∀ v : Fin 2 × Fin 4 → ℂ,
        star v ⬝ᵥ ((Matrix.fromBlocks (Matrix.fromBlocks (parS1 a b ε) 0 0 (parS2 a b ε)) 0 0 S_orth).submatrix eSplit.symm eSplit.symm).mulVec v =
          star (v ∘ eSplit) ⬝ᵥ (Matrix.fromBlocks (Matrix.fromBlocks (parS1 a b ε) 0 0 (parS2 a b ε)) 0 0 S_orth).mulVec (v ∘ eSplit) := fun v => by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Function.comp_apply]
      rw [← eSplit.symm.sum_comp]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      refine congrArg₂ (· * ·) (by simp) ?_
      rw [← eSplit.symm.sum_comp]; simp
    have hpsd : ((Matrix.fromBlocks (Matrix.fromBlocks (parS1 a b ε) 0 0 (parS2 a b ε)) 0 0 S_orth).submatrix eSplit.symm eSplit.symm).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]; exact congrFun (congrFun hfull.isHermitian.eq _) _,
        fun v => by rw [hq v]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hfull.posSemidef).2 _⟩
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
    rw [hq v]; refine isStrictlyPos_quad_pos hfull fun h0 => hv ?_
    ext i; have := congrFun h0 (eSplit.symm i); simpa using this
  have hXE_H : (depolCompRApply p (X_Eps ε ε β)).IsHermitian := by
    have hfullH : (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) (parF a b β ε) (parF a b β ε)ᴴ 0) 0 0 X_orth).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hF_H.eq, hXorth_H.eq]
    have hsub : depolCompRApply p (X_Eps ε ε β) =
        (Matrix.fromBlocks (Matrix.fromBlocks 0 (parF a b β ε) (parF a b β ε)ᴴ 0) 0 0 X_orth).submatrix eSplit.symm eSplit.symm := by
      rw [← hX_split]; ext i j; simp [Matrix.submatrix_apply]
    rw [hsub]; ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hfullH.eq _) _
  -- Assemble the block split
  rw [← bkmMetric_reindex eSplit hXE_H hE_pos, hS_split, hX_split,
    bkmMetric_fromBlocks_diag hF_H hXorth_H hS12_pos hSorth_pos,
    bkmMetric_fromBlocks_offDiag (parF a b β ε) hS1_pos hS2_pos]
  -- Evaluate `bkmMetric X_orth S_orth = J_Eorth_closed p ε β`
  have hUXo_H : (U2 * X_orth * U2ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hXorth_H.eq, ← Matrix.mul_assoc]
  have hUSo_pos : IsStrictlyPos (U2 * S_orth * U2ᴴ) := isStrictlyPos_unitary_conj hSorth_pos hU2_r
  have hXpmH : (Matrix.fromBlocks Xplus 0 0 Xminus).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hXpH.eq, hXmH.eq]
  have h_eq_orth : bkmMetric Xminus Sminus = bkmMetric Xplus Splus := by
    have h1 := bkmMetric_unitary_conj hXpH hSp_pos hZ_u hZ_u'
    rw [hZ_S, hZ_X] at h1
    have hneg : bkmMetric (-Xminus) Sminus = bkmMetric Xminus Sminus := by
      have hsm := bkmMetric_smul_left (-1 : ℝ) Xminus Sminus; simpa using hsm
    linarith
  have horth_val : bkmMetric X_orth S_orth = J_Eorth_closed p ε β := by
    rw [← bkmMetric_unitary_conj hXorth_H hSorth_pos hU2_r hU2_l,
      ← bkmMetric_reindex e2 hUXo_H hUSo_pos, hSorth_diag, hXorth_diag,
      bkmMetric_smul_both (by linarith : 0 < 2 * b) hXpmH hSpm_pos,
      bkmMetric_fromBlocks_diag hXpH hXmH hSp_pos hSm_pos, h_eq_orth]
    have hval := bkmMetric_two_by_two_bloch (ez := ε) (ex := ε) (M0 := ε / 2)
      (az := β * ε ^ 2 / 2) (ax := 1 / 2) hr_pos hr_lt
    dsimp only at hval
    change 2 * b * (bkmMetric Xplus Splus + bkmMetric Xplus Splus) = J_Eorth_closed p ε β
    rw [hval]
    unfold J_Eorth_closed; dsimp only
    have hpar : (ε * (β * ε ^ 2 / 2) + ε * (1 / 2)) / Real.sqrt (ε ^ 2 + ε ^ 2) =
        ε * (1 + β * ε ^ 2) / (2 * Real.sqrt (ε ^ 2 + ε ^ 2)) := by ring
    have hperp : ((ε * (β * ε ^ 2 / 2) - ε * (1 / 2)) / Real.sqrt (ε ^ 2 + ε ^ 2)) ^ 2 =
        (ε * (1 - β * ε ^ 2) / (2 * Real.sqrt (ε ^ 2 + ε ^ 2))) ^ 2 := by ring
    rw [hpar, hperp]; unfold b; ring
  rw [horth_val, add_comm]
  rfl

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
