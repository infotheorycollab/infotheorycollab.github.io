import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.VO4Graph

/-!
# Structural Barriers on `VO_4^-(p)` Subframes (Theorem 3)

This module defines the RIP constant `δ_k(Φ)`, the phase-agnostic RIP constant `Δ_k(Φ)`,
and the induced spectral radius `λ_max(A_S)`, and proves Theorem 3(a)-(c):
- (a) Zero phase-cancellation gap: `μ max_{|S| ≤ k} λ_max(A_S) - (k - 1)ν ≤ δ_k(Φ_{V'}) ≤ Δ_k(Φ_{V'}) ≤ μ max_{|S| ≤ k} λ_max(A_S) + (k - 1)ν`.
- (b) Ambient spectral cap: `λ_max(A_S) ≤ ((p - 1)(p^2 + 1) / p^4) k + (p - 1)` and `Δ_k(Φ_{V'}) < 1 + 2k / p^2`.
- (c) Exact aspect-ratio clique ceiling: `δ_k(Φ_{V'}) ≥ μ (⌈n / p^3⌉ - 1)` for `k ≥ ⌈n / p^3⌉`,
  and any sequence with `m → ∞`, `δ_k → 0`, `k ≥ ⌈n / p^3⌉` satisfies `n / m^{4/3} → 0`.
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped Matrix BigOperators

section RipDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic form `xᵀ M x = ∑ i, ∑ j, x i * M i j * x j`. -/
def quadForm (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, x i * M i j * x j

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)^2`. -/
def l2NormSq (x : ι → ℝ) : ℝ :=
  ∑ i : ι, x i ^ 2

/-- Support of a vector `x : ι → ℝ`. -/
noncomputable def vecSupport (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ 0)

/-- Entrywise absolute value of a real matrix. -/
def absMatrix (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => |M i j|

/-- Restricted isometry constant `δ_k` of a matrix with Gram matrix `G = Φᵀ Φ`. -/
noncomputable def ripConstant (G : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ x : ι → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧ r = |quadForm (G - 1) x| }

/-- Phase-agnostic RIP constant `Δ_k` obtained by replacing `G - I` with `|G - I|`. -/
noncomputable def phaseAgnosticRipConstant (G : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ x : ι → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
    r = |quadForm (absMatrix (G - 1)) x| }

/-- Maximum Rayleigh quotient `λ_max(A_S)` of a matrix `A` restricted to vectors supported on `S`. -/
noncomputable def maxRayleigh (A : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  sSup { r : ℝ | ∃ x : ι → ℝ, vecSupport x ⊆ S ∧ l2NormSq x = 1 ∧ r = quadForm A x }

lemma l2NormSq_nonneg (x : ι → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2NormSq_abs (x : ι → ℝ) : l2NormSq (fun i => |x i|) = l2NormSq x := by
  simp [l2NormSq]

lemma vecSupport_abs (x : ι → ℝ) : vecSupport (fun i => |x i|) = vecSupport x := by
  ext i; simp [vecSupport]

lemma quadForm_eq_dotProduct (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x = x ⬝ᵥ M.mulVec x := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quadForm_gram_eq_normSq {m : ℕ} (Φ : Matrix (Fin m) ι ℝ) (x : ι → ℝ) :
    quadForm (Φᵀ * Φ) x = ∑ r : Fin m, (Φ.mulVec x r) ^ 2 := by
  rw [quadForm_eq_dotProduct, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul_transpose, sq]

lemma quadForm_one (x : ι → ℝ) : quadForm (1 : Matrix ι ι ℝ) x = l2NormSq x := by
  simp only [quadForm, l2NormSq, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sq]

lemma quadForm_add (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (M + N) x = quadForm M x + quadForm N x := by
  simp only [quadForm, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma quadForm_sub (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  simp only [quadForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma quadForm_smul (c : ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (c • M) x = c * quadForm M x := by
  simp only [quadForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quadForm_scale (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm M (fun i => c * x i) = c ^ 2 * quadForm M x := by
  simp only [quadForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma abs_quadForm_le_absMatrix (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    |quadForm M x| ≤ quadForm (absMatrix M) (fun i => |x i|) := by
  calc |quadForm M x|
      = |∑ i : ι, ∑ j : ι, x i * M i j * x j| := rfl
    _ ≤ ∑ i : ι, |∑ j : ι, x i * M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |x i * M i j * x j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = quadForm (absMatrix M) (fun i => |x i|) := by
        simp only [quadForm, absMatrix, Matrix.of_apply, abs_mul]

lemma quadForm_abs_nonneg (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (x : ι → ℝ) :
    0 ≤ quadForm M (fun i => |x i|) := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (hM i j)) (abs_nonneg _)

lemma abs_quadForm_le_sum_abs (M : Matrix ι ι ℝ) {x : ι → ℝ} (hx : l2NormSq x = 1) :
    |quadForm M x| ≤ ∑ i : ι, ∑ j : ι, |M i j| := by
  have hxi : ∀ i : ι, |x i| ≤ 1 := by
    intro i
    have hsq : x i ^ 2 ≤ 1 := by
      rw [← hx]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have habs : |x i| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (x i)]
  calc |quadForm M x|
      ≤ quadForm (absMatrix M) (fun i => |x i|) := abs_quadForm_le_absMatrix M x
    _ = ∑ i : ι, ∑ j : ι, |x i| * |M i j| * |x j| := by simp [quadForm, absMatrix]
    _ ≤ ∑ i : ι, ∑ j : ι, 1 * |M i j| * 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |x i| * |M i j| ≤ 1 * |M i j| :=
          mul_le_mul_of_nonneg_right (hxi i) (abs_nonneg _)
        exact mul_le_mul h1 (hxi j) (abs_nonneg _) (by positivity)
    _ = ∑ i : ι, ∑ j : ι, |M i j| := by simp

lemma quadForm_le_sum_abs (M : Matrix ι ι ℝ) {x : ι → ℝ} (hx : l2NormSq x = 1) :
    quadForm M x ≤ ∑ i : ι, ∑ j : ι, |M i j| :=
  (le_abs_self _).trans (abs_quadForm_le_sum_abs M hx)

lemma bddAbove_ripSet (G : Matrix ι ι ℝ) (k : ℕ) :
    BddAbove { r : ℝ | ∃ x : ι → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
      r = |quadForm (G - 1) x| } := by
  refine ⟨∑ i : ι, ∑ j : ι, |(G - 1) i j|, ?_⟩
  rintro r ⟨x, _, hx, rfl⟩
  exact abs_quadForm_le_sum_abs (G - 1) hx

lemma bddAbove_phaseAgnosticSet (G : Matrix ι ι ℝ) (k : ℕ) :
    BddAbove { r : ℝ | ∃ x : ι → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
      r = |quadForm (absMatrix (G - 1)) x| } := by
  refine ⟨∑ i : ι, ∑ j : ι, |absMatrix (G - 1) i j|, ?_⟩
  rintro r ⟨x, _, hx, rfl⟩
  exact abs_quadForm_le_sum_abs (absMatrix (G - 1)) hx

lemma bddAbove_rayleighSet (A : Matrix ι ι ℝ) (S : Finset ι) :
    BddAbove { r : ℝ | ∃ x : ι → ℝ, vecSupport x ⊆ S ∧ l2NormSq x = 1 ∧ r = quadForm A x } := by
  refine ⟨∑ i : ι, ∑ j : ι, |A i j|, ?_⟩
  rintro r ⟨x, _, hx, rfl⟩
  exact quadForm_le_sum_abs A hx

lemma nonempty_ripSet [Nonempty ι] (G : Matrix ι ι ℝ) {k : ℕ} (hk : 1 ≤ k) :
    { r : ℝ | ∃ x : ι → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
      r = |quadForm (G - 1) x| }.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let x : ι → ℝ := fun i => if i = i₀ then 1 else 0
  have hsupp : vecSupport x = {i₀} := by
    ext i; simp [vecSupport, x]
  have hnorm : l2NormSq x = 1 := by
    simp [l2NormSq, x]
  exact ⟨|quadForm (G - 1) x|, x, by rw [hsupp]; simpa using hk, hnorm, rfl⟩

lemma nonempty_rayleighSet (A : Matrix ι ι ℝ) {S : Finset ι} (hS : S.Nonempty) :
    { r : ℝ | ∃ x : ι → ℝ, vecSupport x ⊆ S ∧ l2NormSq x = 1 ∧ r = quadForm A x }.Nonempty := by
  rcases hS with ⟨i₀, hi₀⟩
  let x : ι → ℝ := fun i => if i = i₀ then 1 else 0
  have hsupp : vecSupport x ⊆ S := by
    intro i hi; simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, x] at hi
    by_contra h
    have : i ≠ i₀ := fun heq => h (heq ▸ hi₀)
    simp [this] at hi
  have hnorm : l2NormSq x = 1 := by simp [l2NormSq, x]
  exact ⟨quadForm A x, x, hsupp, hnorm, rfl⟩

/-- `δ_k(Φ) ≤ Δ_k(Φ)` for every Gram matrix `G`. -/
lemma ripConstant_le_phaseAgnostic [Nonempty ι] (G : Matrix ι ι ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ripConstant G k ≤ phaseAgnosticRipConstant G k := by
  refine csSup_le (nonempty_ripSet G hk) ?_
  rintro r ⟨x, hcard, hnorm, rfl⟩
  have hle : |quadForm (G - 1) x| ≤ |quadForm (absMatrix (G - 1)) (fun i => |x i|)| := by
    calc |quadForm (G - 1) x|
        ≤ quadForm (absMatrix (G - 1)) (fun i => |x i|) := abs_quadForm_le_absMatrix (G - 1) x
      _ ≤ |quadForm (absMatrix (G - 1)) (fun i => |x i|)| := le_abs_self _
  refine hle.trans (le_csSup (bddAbove_phaseAgnosticSet G k) ?_)
  exact ⟨fun i => |x i|, by rwa [vecSupport_abs], by rwa [l2NormSq_abs], rfl⟩

/-- Equivalence of `ripConstant (Φᵀ * Φ) k ≤ δ` with the standard RIP inequality
`(1 - δ)‖x‖₂² ≤ ‖Φx‖₂² ≤ (1 + δ)‖x‖₂²` for all `k`-sparse vectors `x`. -/
lemma rip_iff_ripConstant_le {m : ℕ} (Φ : Matrix (Fin m) ι ℝ) {k : ℕ} (hk : 1 ≤ k)
    [Nonempty ι] {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ x : ι → ℝ, (vecSupport x).card ≤ k →
      (1 - δ) * l2NormSq x ≤ (∑ r : Fin m, (Φ.mulVec x r) ^ 2) ∧
      (∑ r : Fin m, (Φ.mulVec x r) ^ 2) ≤ (1 + δ) * l2NormSq x) ↔
    ripConstant (Φᵀ * Φ) k ≤ δ := by
  constructor
  · intro h
    refine csSup_le (nonempty_ripSet (Φᵀ * Φ) hk) ?_
    rintro r ⟨x, hcard, hnorm, rfl⟩
    obtain ⟨hl, hu⟩ := h x hcard
    rw [← quadForm_gram_eq_normSq] at hl hu
    rw [quadForm_sub, quadForm_one, hnorm] at *
    rw [abs_le]
    constructor <;> linarith
  · intro h x hcard
    by_cases hx : l2NormSq x = 0
    · have hx0 : ∀ i, x i = 0 := by
        intro i
        have hsq : x i ^ 2 = 0 := by
          have hle : x i ^ 2 ≤ l2NormSq x :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          linarith [sq_nonneg (x i)]
        exact sq_eq_zero_iff.mp hsq
      have hmul : ∀ r, Φ.mulVec x r = 0 := by
        intro r; simp [Matrix.mulVec, dotProduct, hx0]
      simp [hx, hmul]
    · have hxpos : 0 < l2NormSq x := lt_of_le_of_ne (l2NormSq_nonneg x) (Ne.symm hx)
      set c := (Real.sqrt (l2NormSq x))⁻¹
      have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hxpos)
      let y : ι → ℝ := fun i => c * x i
      have hy_supp : vecSupport y = vecSupport x := by
        ext i; simp [vecSupport, y, ne_of_gt hcpos]
      have hy_norm : l2NormSq y = 1 := by
        have hsq : c ^ 2 = (l2NormSq x)⁻¹ := by
          simp only [c, inv_pow, Real.sq_sqrt (le_of_lt hxpos)]
        calc l2NormSq y = ∑ i : ι, c ^ 2 * x i ^ 2 := by simp [l2NormSq, y, mul_pow]
          _ = c ^ 2 * l2NormSq x := by rw [← Finset.mul_sum, l2NormSq]
          _ = (l2NormSq x)⁻¹ * l2NormSq x := by rw [hsq]
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hxpos)
      have hle : |quadForm (Φᵀ * Φ - 1) y| ≤ δ :=
        (le_csSup (bddAbove_ripSet (Φᵀ * Φ) k) ⟨y, by rwa [hy_supp], hy_norm, rfl⟩).trans h
      have hscale : quadForm (Φᵀ * Φ - 1) y = (l2NormSq x)⁻¹ * quadForm (Φᵀ * Φ - 1) x := by
        have h1 := quadForm_scale (Φᵀ * Φ - 1) c x
        have hsq : c ^ 2 = (l2NormSq x)⁻¹ := by
          simp only [c, inv_pow, Real.sq_sqrt (le_of_lt hxpos)]
        simpa [y, hsq] using h1
      rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr hxpos)] at hle
      have habs : |quadForm (Φᵀ * Φ - 1) x| ≤ δ * l2NormSq x := by
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hxpos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hxpos), one_mul, mul_comm] at this
      rw [quadForm_sub, quadForm_one, quadForm_gram_eq_normSq, abs_le] at habs
      constructor <;> linarith

end RipDefinitions

section Theorem3

variable {p : ℕ}

/-- Principal submatrix of `voGramMat p` indexed by `V' ⊆ F_p^4`. -/
noncomputable def voSubGram (V' : Finset (F4 p)) : Matrix V' V' ℝ :=
  (voGramMat p).submatrix Subtype.val Subtype.val

/-- Principal submatrix of `voAdjMat p` indexed by `V' ⊆ F_p^4`. -/
def voSubAdj (V' : Finset (F4 p)) : Matrix V' V' ℝ :=
  (voAdjMat p).submatrix Subtype.val Subtype.val

/-- Principal submatrix of `voCompMat p` indexed by `V' ⊆ F_p^4`. -/
def voSubComp (V' : Finset (F4 p)) : Matrix V' V' ℝ :=
  (voCompMat p).submatrix Subtype.val Subtype.val

lemma vo_mu_pos [Fact p.Prime] (hp4 : p % 4 = 3) : 0 < vo_mu p := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast p_ge_three_of_mod_four hp4
  unfold vo_mu
  have hnum : 0 < (p : ℝ) ^ 2 - p + 1 := by nlinarith
  have hden : 0 < ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by nlinarith
  exact div_pos hnum hden

lemma vo_nu_pos : 0 < vo_nu p := by
  unfold vo_nu; positivity

lemma voSubGram_sub_one (V' : Finset (F4 p)) :
    voSubGram V' - 1 = -(vo_mu p • voSubAdj V') + vo_nu p • voSubComp V' := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [voSubGram, voSubAdj, voSubComp, voGramMat, Matrix.sub_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul,
    Subtype.ext_iff]
  ring

lemma absMatrix_voSubGram_sub_one [Fact p.Prime] (hp4 : p % 4 = 3) (V' : Finset (F4 p)) :
    absMatrix (voSubGram V' - 1) = vo_mu p • voSubAdj V' + vo_nu p • voSubComp V' := by
  have hmu := le_of_lt (vo_mu_pos hp4)
  have hnu := le_of_lt (vo_nu_pos (p := p))
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [voSubGram_sub_one]
  simp only [absMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    voSubAdj, voSubComp, voAdjMat, voCompMat, Matrix.submatrix_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp [voAdj_irrefl]
  · by_cases hadj : voAdj u v
    · simp [huv, hadj, abs_neg, abs_of_nonneg hmu]
    · simp [huv, hadj, abs_of_nonneg hnu]

/-- For any vector `x` with `|supp(x)| ≤ k` and `‖x‖₂² = 1`, `0 ≤ xᵀ Ā x ≤ k - 1` when `x ≥ 0`. -/
lemma quadForm_voSubComp_le (V' : Finset (F4 p)) {k : ℕ} {x : V' → ℝ}
    (hcard : (vecSupport x).card ≤ k) (hnorm : l2NormSq x = 1) (hnn : ∀ i, 0 ≤ x i) :
    0 ≤ quadForm (voSubComp V') x ∧ quadForm (voSubComp V') x ≤ (k : ℝ) - 1 := by
  have hnonneg : 0 ≤ quadForm (voSubComp V') x := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hM : 0 ≤ voSubComp V' i j := by
      simp only [voSubComp, voCompMat, Matrix.submatrix_apply, Matrix.of_apply]
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (hnn i) hM) (hnn j)
  refine ⟨hnonneg, ?_⟩
  -- Compare `xᵀ Ā x` with `(∑ i, x i)^2 - ∑ i, x i^2`.
  have hle_all : quadForm (voSubComp V') x ≤ (∑ i : V', x i) ^ 2 - l2NormSq x := by
    have hexp : (∑ i : V', x i) ^ 2 - l2NormSq x =
        ∑ i : V', ∑ j : V', if i ≠ j then x i * x j else 0 := by
      rw [sq, Finset.sum_mul_sum, l2NormSq]
      have hdiag : (∑ i : V', x i ^ 2) = ∑ i : V', ∑ j : V', if i = j then x i * x j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sq]
      rw [hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij]
    rw [hexp]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [voSubComp, voCompMat, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : (i : F4 p) ≠ (j : F4 p) := fun h => hij (Subtype.ext h)
      by_cases hadj : voAdj (i : F4 p) (j : F4 p)
      · simp [hij, hval, hadj, mul_nonneg (hnn i) (hnn j)]
      · simp [hij, hval, hadj]
  -- By Cauchy-Schwarz on `vecSupport x`, `(∑ i, x i)^2 ≤ |supp(x)| * ‖x‖₂² ≤ k`.
  have hcs : (∑ i : V', x i) ^ 2 ≤ ((vecSupport x).card : ℝ) * l2NormSq x := by
    have hsum_supp : (∑ i : V', x i) = ∑ i ∈ vecSupport x, x i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi
    have hnorm_supp : l2NormSq x = ∑ i ∈ vecSupport x, x i ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [hsum_supp, hnorm_supp]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (vecSupport x) (fun _ => (1 : ℝ)) x
    simpa [Finset.sum_const, nsmul_eq_mul] using hsq
  have hcard_r : ((vecSupport x).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
  have h1 : (∑ i : V', x i) ^ 2 ≤ (k : ℝ) := by
    calc (∑ i : V', x i) ^ 2 ≤ ((vecSupport x).card : ℝ) * l2NormSq x := hcs
      _ = ((vecSupport x).card : ℝ) := by rw [hnorm, mul_one]
      _ ≤ (k : ℝ) := hcard_r
  linarith

/-- Theorem 3(a) (Zero phase-cancellation gap):
For any subset `V' ⊆ F_p^4` and `1 ≤ k ≤ |V'|`,
`μ max_{|S| ≤ k} λ_max(A_S) - (k - 1)ν ≤ δ_k(Φ_{V'}) ≤ Δ_k(Φ_{V'}) ≤ μ max_{|S| ≤ k} λ_max(A_S) + (k - 1)ν`. -/
theorem barrier_phase_gap [Fact p.Prime] (hp4 : p % 4 = 3)
    (V' : Finset (F4 p)) {k : ℕ} (hk : 1 ≤ k) (hV : V'.Nonempty) :
    let Λ := sSup { r : ℝ | ∃ S : Finset V', S.Nonempty ∧ S.card ≤ k ∧
      r = maxRayleigh (voSubAdj V') S }
    vo_mu p * Λ - ((k : ℝ) - 1) * vo_nu p ≤ ripConstant (voSubGram V') k ∧
    ripConstant (voSubGram V') k ≤ phaseAgnosticRipConstant (voSubGram V') k ∧
    phaseAgnosticRipConstant (voSubGram V') k ≤ vo_mu p * Λ + ((k : ℝ) - 1) * vo_nu p := by
  haveI : Nonempty V' := hV.to_subtype
  have hmu_pos := vo_mu_pos hp4
  have hnu_pos := vo_nu_pos (p := p)
  set Λ := sSup { r : ℝ | ∃ S : Finset V', S.Nonempty ∧ S.card ≤ k ∧
    r = maxRayleigh (voSubAdj V') S }
  have hΛ_ne : { r : ℝ | ∃ S : Finset V', S.Nonempty ∧ S.card ≤ k ∧
      r = maxRayleigh (voSubAdj V') S }.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V'›
    exact ⟨maxRayleigh (voSubAdj V') {v₀}, {v₀}, Finset.singleton_nonempty v₀, by simpa using hk, rfl⟩
  have hΛ_bdd : BddAbove { r : ℝ | ∃ S : Finset V', S.Nonempty ∧ S.card ≤ k ∧
      r = maxRayleigh (voSubAdj V') S } := by
    refine ⟨∑ i : V', ∑ j : V', |voSubAdj V' i j|, ?_⟩
    rintro r ⟨S, hSne, _, rfl⟩
    refine csSup_le (nonempty_rayleighSet (voSubAdj V') hSne) ?_
    rintro q ⟨x, _, hnorm, rfl⟩
    exact quadForm_le_sum_abs (voSubAdj V') hnorm
  refine ⟨?_, ripConstant_le_phaseAgnostic (voSubGram V') hk, ?_⟩
  · -- Lower bound: `μ Λ - (k - 1)ν ≤ δ_k`.
    have hstep : Λ ≤ (ripConstant (voSubGram V') k + ((k : ℝ) - 1) * vo_nu p) / vo_mu p := by
      refine csSup_le hΛ_ne ?_
      rintro r ⟨S, hSne, hScard, rfl⟩
      refine csSup_le (nonempty_rayleighSet (voSubAdj V') hSne) ?_
      rintro q ⟨x, hxS, hnorm, rfl⟩
      let y : V' → ℝ := fun i => |x i|
      have hy_supp : vecSupport y ⊆ S := by rwa [vecSupport_abs]
      have hy_card : (vecSupport y).card ≤ k := (Finset.card_le_card hy_supp).trans hScard
      have hy_norm : l2NormSq y = 1 := l2NormSq_abs x ▸ hnorm
      have hy_nn : ∀ i, 0 ≤ y i := fun i => abs_nonneg _
      have hAx_le : quadForm (voSubAdj V') x ≤ quadForm (voSubAdj V') y := by
        calc quadForm (voSubAdj V') x
            ≤ |quadForm (voSubAdj V') x| := le_abs_self _
          _ ≤ quadForm (absMatrix (voSubAdj V')) y := abs_quadForm_le_absMatrix _ x
          _ = quadForm (voSubAdj V') y := by
              congr 1; ext i j
              simp only [absMatrix, voSubAdj, voAdjMat, Matrix.of_apply, Matrix.submatrix_apply]
              split_ifs <;> norm_num
      have hG_eval : -quadForm (voSubGram V' - 1) y =
          vo_mu p * quadForm (voSubAdj V') y - vo_nu p * quadForm (voSubComp V') y := by
        rw [voSubGram_sub_one, quadForm_add, quadForm_smul]
        have hneg : quadForm (-(vo_mu p • voSubAdj V')) y = -(vo_mu p * quadForm (voSubAdj V') y) := by
          simp only [quadForm, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hneg]; ring
      have hcomp_le := (quadForm_voSubComp_le V' hy_card hy_norm hy_nn).2
      have hrip_ge : |quadForm (voSubGram V' - 1) y| ≤ ripConstant (voSubGram V') k :=
        le_csSup (bddAbove_ripSet (voSubGram V') k) ⟨y, hy_card, hy_norm, rfl⟩
      have hneg_le : -quadForm (voSubGram V' - 1) y ≤ ripConstant (voSubGram V') k :=
        (neg_le_abs _).trans hrip_ge
      rw [le_div_iff₀ hmu_pos]
      nlinarith
    have := (le_div_iff₀ hmu_pos).mp hstep
    linarith
  · -- Upper bound: `Δ_k ≤ μ Λ + (k - 1)ν`.
    have hne_pa : { r : ℝ | ∃ x : V' → ℝ, (vecSupport x).card ≤ k ∧ l2NormSq x = 1 ∧
        r = |quadForm (absMatrix (voSubGram V' - 1)) x| }.Nonempty := by
      obtain ⟨v₀⟩ := ‹Nonempty V'›
      let x : V' → ℝ := fun i => if i = v₀ then 1 else 0
      exact ⟨|quadForm (absMatrix (voSubGram V' - 1)) x|, x,
        by have : vecSupport x = {v₀} := by ext i; simp [vecSupport, x]
           rw [this]; simpa using hk,
        by simp [l2NormSq, x], rfl⟩
    refine csSup_le hne_pa ?_
    rintro r ⟨x, hcard, hnorm, rfl⟩
    let y : V' → ℝ := fun i => |x i|
    have hy_card : (vecSupport y).card ≤ k := by rwa [vecSupport_abs]
    have hy_norm : l2NormSq y = 1 := l2NormSq_abs x ▸ hnorm
    have hy_nn : ∀ i, 0 ≤ y i := fun i => abs_nonneg _
    have hy_supp_ne : (vecSupport y).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hy0 : ∀ i, y i = 0 := by
        intro i; by_contra hne
        have : i ∈ vecSupport y := by simp [vecSupport, hne]
        rw [hempty] at this; simp at this
      have : l2NormSq y = 0 := by simp [l2NormSq, hy0]
      linarith
    have habs_le : |quadForm (absMatrix (voSubGram V' - 1)) x| ≤
        quadForm (absMatrix (voSubGram V' - 1)) y := by
      calc |quadForm (absMatrix (voSubGram V' - 1)) x|
          ≤ quadForm (absMatrix (absMatrix (voSubGram V' - 1))) y :=
            abs_quadForm_le_absMatrix _ x
        _ = quadForm (absMatrix (voSubGram V' - 1)) y := by
            congr 1; ext i j; simp [absMatrix]
    have hrhs : quadForm (absMatrix (voSubGram V' - 1)) y =
        vo_mu p * quadForm (voSubAdj V') y + vo_nu p * quadForm (voSubComp V') y := by
      rw [absMatrix_voSubGram_sub_one hp4, quadForm_add, quadForm_smul, quadForm_smul]
    rw [hrhs] at habs_le
    have hAy_le : quadForm (voSubAdj V') y ≤ Λ := by
      have h1 : quadForm (voSubAdj V') y ≤ maxRayleigh (voSubAdj V') (vecSupport y) :=
        le_csSup (bddAbove_rayleighSet (voSubAdj V') (vecSupport y)) ⟨y, Finset.Subset.rfl, hy_norm, rfl⟩
      have h2 : maxRayleigh (voSubAdj V') (vecSupport y) ≤ Λ :=
        le_csSup hΛ_bdd ⟨vecSupport y, hy_supp_ne, hy_card, rfl⟩
      exact h1.trans h2
    have hcomp_le := (quadForm_voSubComp_le V' hy_card hy_norm hy_nn).2
    nlinarith

/-- Theorem 3(b) (Ambient spectral cap):
For any `V' ⊆ F_p^4`, `S ⊆ V'` with `|S| ≤ k`,
`λ_max(A_S) ≤ ((p - 1)(p^2 + 1) / p^4) k + (p - 1)` and `Δ_k(Φ_{V'}) < 1 + 2k / p^2`. -/
theorem barrier_ambient_cap [Fact p.Prime] (hp4 : p % 4 = 3)
    (V' : Finset (F4 p)) {k : ℕ} (hk : 1 ≤ k) (hV : V'.Nonempty) :
    (∀ S : Finset V', S.Nonempty → S.card ≤ k →
      maxRayleigh (voSubAdj V') S ≤
        (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4) * (k : ℝ) + ((p : ℝ) - 1)) ∧
    phaseAgnosticRipConstant (voSubGram V') k < 1 + 2 * (k : ℝ) / (p : ℝ) ^ 2 := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast p_ge_three_of_mod_four hp4
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 + 1 := by positivity
  -- Exact identity: `(m / p^2) G = (p - 1) I + ((p - 1) / p^2) J - A`.
  have hM_id : ∀ x : F4 p → ℝ,
      ((vo_m p : ℝ) / (p : ℝ) ^ 2) * quadForm (voGramMat p) x =
        ((p : ℝ) - 1) * l2NormSq x + (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (∑ u : F4 p, x u) ^ 2 -
        quadForm (voAdjMat p) x := by
    intro x
    have hm_cast : (vo_m p : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      simp only [vo_m]; push_cast [Nat.cast_sub (by have := p_ge_three_of_mod_four hp4; omega : 1 ≤ p)]
      ring
    have hG_exp : voGramMat p =
        (1 - vo_nu p) • (1 : Matrix (F4 p) (F4 p) ℝ) -
        (vo_mu p + vo_nu p) • voAdjMat p +
        vo_nu p • voAllOnes p := by
      rw [voGramMat, voCompMat_eq]
      ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hG_exp, quadForm_add, quadForm_sub, quadForm_smul, quadForm_smul, quadForm_smul,
      quadForm_one]
    have hJ : quadForm (voAllOnes p) x = (∑ u : F4 p, x u) ^ 2 := by
      simp only [quadForm, voAllOnes, Matrix.of_apply, mul_one, sq, Finset.sum_mul_sum]
    rw [hJ, hm_cast, vo_mu, vo_nu]
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hp2_pos]
    ring
  -- Bound `λ_max(A_S)` for every nonempty `S` with `|S| ≤ k`.
  have hS_bound : ∀ S : Finset V', S.Nonempty → S.card ≤ k →
      maxRayleigh (voSubAdj V') S ≤
        (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4) * (k : ℝ) + ((p : ℝ) - 1) := by
    intro S hSne hScard
    refine csSup_le (nonempty_rayleighSet (voSubAdj V') hSne) ?_
    rintro r ⟨x, hxS, hnorm, rfl⟩
    -- Zero-pad `x : V' → ℝ` to `z : F4 p → ℝ`.
    let z : F4 p → ℝ := fun u => if h : u ∈ V' then x ⟨u, h⟩ else 0
    have hz_norm : l2NormSq z = 1 := by
      rw [← hnorm]; simp only [l2NormSq]
      calc (∑ u : F4 p, z u ^ 2)
          = ∑ u ∈ V', z u ^ 2 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [z, hu]
        _ = ∑ u : V', x u ^ 2 := by
            rw [← Finset.sum_attach V']
            refine Finset.sum_congr rfl fun u _ => by simp [z, u.2]
    have hz_quadA : quadForm (voAdjMat p) z = quadForm (voSubAdj V') x := by
      simp only [quadForm]
      calc (∑ u : F4 p, ∑ v : F4 p, z u * voAdjMat p u v * z v)
          = ∑ u ∈ V', ∑ v ∈ V', z u * voAdjMat p u v * z v := by
            have h1 : ∀ u : F4 p, (∑ v : F4 p, z u * voAdjMat p u v * z v) =
                ∑ v ∈ V', z u * voAdjMat p u v * z v := fun u => by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by simp [z, hv]
            simp_rw [h1]
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu =>
              Finset.sum_eq_zero fun v _ => by simp [z, hu]
        _ = ∑ u : V', ∑ v : V', x u * voSubAdj V' u v * x v := by
            rw [← Finset.sum_attach V']
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_attach V']
            refine Finset.sum_congr rfl fun v _ => by simp [z, u.2, v.2, voSubAdj]
    have hz_psd : 0 ≤ quadForm (voGramMat p) z := by
      rw [quadForm_eq_dotProduct]
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (voGramMat_posSemidef hp4)).2 z
    have hcoeff_nn : 0 ≤ (vo_m p : ℝ) / (p : ℝ) ^ 2 := by positivity
    have hM_nn : 0 ≤ ((vo_m p : ℝ) / (p : ℝ) ^ 2) * quadForm (voGramMat p) z :=
      mul_nonneg hcoeff_nn hz_psd
    rw [hM_id z, hz_norm, hz_quadA, mul_one] at hM_nn
    -- Bound `(∑ u, z u)^2 ≤ k` by Cauchy-Schwarz on `S`.
    have hz_sum_sq : (∑ u : F4 p, z u) ^ 2 ≤ (k : ℝ) := by
      have h1 : (∑ u : F4 p, z u) = ∑ i ∈ S, x i := by
        calc (∑ u : F4 p, z u)
            = ∑ u ∈ V', z u := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [z, hu]
          _ = ∑ i : V', x i := by
              rw [← Finset.sum_attach V']
              refine Finset.sum_congr rfl fun i _ => by simp [z, i.2]
          _ = ∑ i ∈ S, x i := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              by_contra hne
              exact hi (hxS (by simp [vecSupport, hne]))
      have h2 : ∑ i ∈ S, x i ^ 2 ≤ 1 := by
        rw [← hnorm]
        exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (x i)
      rw [h1]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) x
      have hcs' : (∑ i ∈ S, x i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, x i ^ 2 := by
        simpa [Finset.sum_const, nsmul_eq_mul] using hcs
      have hScard_r : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hScard
      calc (∑ i ∈ S, x i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, x i ^ 2 := hcs'
        _ ≤ (S.card : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ (k : ℝ) := by linarith
    have hA_le : quadForm (voSubAdj V') x ≤
        (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (k : ℝ) + ((p : ℝ) - 1) := by
      have hmul : (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (∑ u : F4 p, z u) ^ 2 ≤
          (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hz_sum_sq (by positivity)
      linarith
    have hmono : ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤
        ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have := mul_le_mul_of_nonneg_right hmono hk_nn
    linarith
  refine ⟨hS_bound, ?_⟩
  -- Deduce `Δ_k(Φ_{V'}) < 1 + 2k / p^2` from Theorem 3(a) and `hS_bound`.
  haveI : Nonempty V' := hV.to_subtype
  have hgap := (barrier_phase_gap hp4 V' hk hV).2.2
  set Λ := sSup { r : ℝ | ∃ S : Finset V', S.Nonempty ∧ S.card ≤ k ∧
    r = maxRayleigh (voSubAdj V') S }
  have hΛ_ne : { r : ℝ | ∃ S : Finset V', S.Nonempty ∧ S.card ≤ k ∧
      r = maxRayleigh (voSubAdj V') S }.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V'›
    exact ⟨maxRayleigh (voSubAdj V') {v₀}, {v₀}, Finset.singleton_nonempty v₀, by simpa using hk, rfl⟩
  have hΛ_le : Λ ≤ (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4) * (k : ℝ) + ((p : ℝ) - 1) := by
    refine csSup_le hΛ_ne ?_
    rintro r ⟨S, hSne, hScard, rfl⟩
    exact hS_bound S hSne hScard
  have hmu_pos := vo_mu_pos hp4
  have h1 : phaseAgnosticRipConstant (voSubGram V') k ≤
      vo_mu p * ((((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4) * (k : ℝ) + ((p : ℝ) - 1)) +
      ((k : ℝ) - 1) * vo_nu p := by
    nlinarith
  have hstrict :
      vo_mu p * ((((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4) * (k : ℝ) + ((p : ℝ) - 1)) +
      ((k : ℝ) - 1) * vo_nu p < 1 + 2 * (k : ℝ) / (p : ℝ) ^ 2 := by
    unfold vo_mu vo_nu
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsimp1 : (((p : ℝ) ^ 2 - p + 1) / (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1))) *
        ((((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4) * (k : ℝ) + ((p : ℝ) - 1)) =
        (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 4) * (k : ℝ) + ((p : ℝ) ^ 2 - p + 1) / ((p : ℝ) ^ 2 + 1) := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hp2_pos]
    rw [hsimp1]
    have ht1 : (((p : ℝ) ^ 2 - p + 1) / (p : ℝ) ^ 4) * (k : ℝ) < (k : ℝ) / (p : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpos_k : (0 : ℝ) < (k : ℝ) := by linarith
      have hlt : (p : ℝ) ^ 2 - p + 1 < (p : ℝ) ^ 2 := by linarith
      nlinarith [mul_pos hpos_k (sq_pos_of_pos hp_pos)]
    have ht2 : ((p : ℝ) ^ 2 - p + 1) / ((p : ℝ) ^ 2 + 1) < 1 := by
      rw [div_lt_one hp2_pos]; linarith
    have ht3 : ((k : ℝ) - 1) * (1 / ((p : ℝ) ^ 2 + 1)) ≤ (k : ℝ) / (p : ℝ) ^ 2 := by
      rw [mul_one_div, div_le_div_iff₀ hp2_pos (by positivity)]
      nlinarith
    have h2k : 2 * (k : ℝ) / (p : ℝ) ^ 2 = (k : ℝ) / (p : ℝ) ^ 2 + (k : ℝ) / (p : ℝ) ^ 2 := by ring
    linarith
  exact lt_of_le_of_lt h1 hstrict

/-- Theorem 3(c) (Exact aspect-ratio clique ceiling):
For any `V' ⊆ F_p^4` with `n = |V'|`, setting `L₀ = ⌈n / p^3⌉`, there exists a pencil `P` with
`|P ∩ V'| ≥ L₀`; hence `δ_k(Φ_{V'}) ≥ μ (L₀ - 1)` for all `k ≥ L₀`. -/
theorem barrier_clique_ceiling [Fact p.Prime] (hp4 : p % 4 = 3)
    (V' : Finset (F4 p)) {k : ℕ} (hk : 1 ≤ k) (hV : V'.Nonempty)
    (hL0 : (V'.card + p ^ 3 - 1) / p ^ 3 ≤ k) :
    let L0 := (V'.card + p ^ 3 - 1) / p ^ 3
    (∃ P : Finset (F4 p), IsPencil P ∧ L0 ≤ (P ∩ V').card) ∧
    vo_mu p * ((L0 : ℝ) - 1) ≤ ripConstant (voSubGram V') k := by
  have hp3 : 3 ≤ p := p_ge_three_of_mod_four hp4
  have hp3_pos : 0 < p ^ 3 := by positivity
  set L0 := (V'.card + p ^ 3 - 1) / p ^ 3
  -- Double count incidences between pencils and `V'`.
  let All := Finset.univ.filter (IsPencil (p := p))
  have hAll_card : All.card = p ^ 3 * (p ^ 2 + 1) := card_all_pencils hp4
  have hsum : ∑ P ∈ All, (P ∩ V').card = (p ^ 2 + 1) * V'.card := by
    have h1 : ∑ P ∈ All, (P ∩ V').card =
        ∑ u ∈ V', (Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ u ∈ P)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hrewrite : ∀ P ∈ All, (∑ u ∈ P ∩ V', (1 : ℕ)) =
          ∑ u ∈ V', if u ∈ P then 1 else 0 := fun P _ => by
        rw [Finset.inter_comm, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [All, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hP : IsPencil P <;> by_cases hu : u ∈ P <;> simp [hP, hu]
    rw [h1]
    simp only [card_pencils_through_point hp4, Finset.sum_const, smul_eq_mul, mul_comm]
  have hex_pencil : ∃ P : Finset (F4 p), IsPencil P ∧ L0 ≤ (P ∩ V').card := by
    by_contra hall
    push_neg at hall
    have hlt : ∀ P ∈ All, (P ∩ V').card + 1 ≤ L0 := fun P hP =>
      hall P (Finset.mem_filter.mp hP).2
    have hle_sum : ∑ P ∈ All, (P ∩ V').card ≤ All.card * (L0 - 1) := by
      have hsub : ∀ P ∈ All, (P ∩ V').card ≤ L0 - 1 := fun P hP => by have := hlt P hP; omega
      calc ∑ P ∈ All, (P ∩ V').card ≤ ∑ _P ∈ All, (L0 - 1) := Finset.sum_le_sum hsub
        _ = All.card * (L0 - 1) := by simp
    rw [hsum, hAll_card] at hle_sum
    have hL0_pos : 1 ≤ L0 := by
      have hVpos : 1 ≤ V'.card := hV.card_pos
      exact Nat.div_pos (by omega) hp3_pos
    have hL0_strict : p ^ 3 * (L0 - 1) < V'.card := by
      have hdiv : p ^ 3 * L0 ≤ V'.card + p ^ 3 - 1 := Nat.mul_div_le _ _
      have hsplit : p ^ 3 * L0 = p ^ 3 * (L0 - 1) + p ^ 3 := by
        have hL : L0 = (L0 - 1) + 1 := by omega
        nth_rw 1 [hL]; ring
      omega
    have hcontra : p ^ 3 * (p ^ 2 + 1) * (L0 - 1) < (p ^ 2 + 1) * V'.card := by
      have h1 : p ^ 3 * (p ^ 2 + 1) * (L0 - 1) = (p ^ 2 + 1) * (p ^ 3 * (L0 - 1)) := by ring
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_left hL0_strict (by positivity)
    omega
  refine ⟨hex_pencil, ?_⟩
  rcases hex_pencil with ⟨P, hP, hPL0⟩
  -- Pick a subset `S ⊆ P ∩ V'` of size `L0` and evaluate `-(G - I)` on its normalized indicator.
  obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq hPL0
  let S : Finset V' := V'.attach.filter (fun v => v.1 ∈ S0)
  have hS_card : S.card = L0 := by
    have hbij : S.card = S0.card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro u hu
        have huV : u ∈ V' := (Finset.mem_inter.mp (hS0_sub hu)).2
        exact ⟨⟨u, huV⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩, rfl⟩
    rw [hbij, hS0_card]
  have hL0_pos : 1 ≤ L0 := by
    have hVpos : 1 ≤ V'.card := hV.card_pos
    exact Nat.div_pos (by omega) hp3_pos
  have hL0_rpos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast hL0_pos
  let x : V' → ℝ := fun v => if v ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0
  have hx_supp : vecSupport x = S := by
    ext v
    simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, x]
    split_ifs with hv
    · simp [hv, ne_of_gt (Real.sqrt_pos.mpr hL0_rpos)]
    · simp [hv]
  have hx_card : (vecSupport x).card ≤ k := by rw [hx_supp, hS_card]; exact hL0
  have hx_norm : l2NormSq x = 1 := by
    simp only [l2NormSq, x]
    have h1 : (∑ v : V', (if v ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) ^ 2) =
        ∑ v ∈ S, ((Real.sqrt (L0 : ℝ))⁻¹) ^ 2 := by
      calc (∑ v : V', (if v ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) ^ 2)
          = ∑ v : V', if v ∈ S then ((Real.sqrt (L0 : ℝ))⁻¹) ^ 2 else 0 :=
            Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        _ = ∑ v ∈ S, ((Real.sqrt (L0 : ℝ))⁻¹) ^ 2 := by
            rw [← Finset.sum_filter]; congr 1; ext v; simp
    rw [h1, Finset.sum_const, hS_card, nsmul_eq_mul, inv_pow, Real.sq_sqrt (le_of_lt hL0_rpos),
      mul_inv_cancel₀ (ne_of_gt hL0_rpos)]
  -- On the clique `S`, `A_S = J - I` and `Ā_S = 0`, so `quadForm (G - 1) x = -μ (L0 - 1)`.
  have hS_clique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → voAdj u.1 v.1 := by
    intro u hu v hv huv
    have huP : u.1 ∈ P := (Finset.mem_inter.mp (hS0_sub (Finset.mem_filter.mp hu).2)).1
    have hvP : v.1 ∈ P := (Finset.mem_inter.mp (hS0_sub (Finset.mem_filter.mp hv).2)).1
    exact pencil_is_clique hP huP hvP (fun h => huv (Subtype.ext h))
  have hquad_A : quadForm (voSubAdj V') x = (L0 : ℝ) - 1 := by
    simp only [quadForm, x]
    have h1 : (∑ u : V', ∑ v : V',
        (if u ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) * voSubAdj V' u v *
        (if v ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0)) =
        ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then ((L0 : ℝ))⁻¹ else 0) := by
      calc (∑ u : V', ∑ v : V',
              (if u ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) * voSubAdj V' u v *
              (if v ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0))
          = ∑ u ∈ S, ∑ v : V',
              (if u ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) * voSubAdj V' u v *
              (if v ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
            exact Finset.sum_eq_zero fun v _ => by simp [hu]
        _ = ∑ u ∈ S, ∑ v ∈ S,
              (if u ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) * voSubAdj V' u v *
              (if v ∈ S then (Real.sqrt (L0 : ℝ))⁻¹ else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by simp [hv]
        _ = ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then ((L0 : ℝ))⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
            simp only [hu, hv, ite_true]
            by_cases huv : u = v
            · subst huv
              simp only [ne_eq, not_true_eq_false, ite_false, voSubAdj, voAdjMat,
                Matrix.submatrix_apply, Matrix.of_apply, voAdj_irrefl, mul_zero, zero_mul]
            · have hadj := hS_clique u hu v hv huv
              simp only [huv, ne_eq, not_false_eq_true, ite_true, voSubAdj, voAdjMat,
                Matrix.submatrix_apply, Matrix.of_apply, hadj, mul_one]
              rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hL0_rpos)]
    rw [h1]
    have hinner : ∀ u ∈ S, (∑ v ∈ S, if u ≠ v then ((L0 : ℝ))⁻¹ else 0) =
        ((L0 : ℝ) - 1) * ((L0 : ℝ))⁻¹ := by
      intro u hu
      have hfilt : (∑ v ∈ S, if u ≠ v then ((L0 : ℝ))⁻¹ else 0) =
          ∑ _v ∈ S.erase u, ((L0 : ℝ))⁻¹ := by
        rw [← Finset.sum_filter]
        congr 1; ext v; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem hu, hS_card, nsmul_eq_mul,
        Nat.cast_sub hL0_pos, Nat.cast_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hS_card, nsmul_eq_mul]
    field_simp [ne_of_gt hL0_rpos]
  have hquad_C : quadForm (voSubComp V') x = 0 := by
    simp only [quadForm, x]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · by_cases huv : u = v
        · subst huv
          simp only [ite_true, voSubComp, voCompMat, Matrix.submatrix_apply, Matrix.of_apply,
            ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, zero_mul]
        · have hadj := hS_clique u hu v hv huv
          simp only [ite_true, voSubComp, voCompMat, Matrix.submatrix_apply, Matrix.of_apply,
            hadj, not_true_eq_false, and_false, ite_false, mul_zero, zero_mul]
      · simp [hv]
    · simp [hu]
  have hquad_G : quadForm (voSubGram V' - 1) x = -(vo_mu p * ((L0 : ℝ) - 1)) := by
    rw [voSubGram_sub_one, quadForm_add, quadForm_smul, hquad_C, mul_zero, add_zero]
    have hneg : quadForm (-(vo_mu p • voSubAdj V')) x = -(vo_mu p * quadForm (voSubAdj V') x) := by
      simp only [quadForm, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hneg, hquad_A]
  have hle : |quadForm (voSubGram V' - 1) x| ≤ ripConstant (voSubGram V') k :=
    le_csSup (bddAbove_ripSet (voSubGram V') k) ⟨x, hx_card, hx_norm, rfl⟩
  have hnn : 0 ≤ vo_mu p * ((L0 : ℝ) - 1) := by
    have hmu := le_of_lt (vo_mu_pos hp4)
    have hL1 : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0_pos
    nlinarith
  rw [hquad_G, abs_neg, abs_of_nonneg hnn] at hle
  exact hle

/-- Asymptotic consequence of Theorem 3(c): any sequence of `VO_4^-(p_j)` subframes with
`p_j → ∞`, `k_j ≥ ⌈n_j / p_j^3⌉`, and `δ_{k_j}(Φ_{V'_j}) → 0` must satisfy
`n_j / m_j^{4/3} → 0`. -/
theorem barrier_clique_ceiling_asymptotic
    (p : ℕ → ℕ) [∀ j, Fact (p j).Prime] (hp4 : ∀ j, p j % 4 = 3)
    (hp_tendsto : Filter.Tendsto (fun j => (p j : ℝ)) Filter.atTop Filter.atTop)
    (V' : ∀ j, Finset (F4 (p j))) (hV : ∀ j, (V' j).Nonempty)
    (k : ℕ → ℕ) (hk : ∀ j, 1 ≤ k j)
    (hL0 : ∀ j, ((V' j).card + (p j) ^ 3 - 1) / (p j) ^ 3 ≤ k j)
    (hδ : Filter.Tendsto (fun j => ripConstant (voSubGram (V' j)) (k j)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j => ((V' j).card : ℝ) / ((vo_m (p j) : ℝ) ^ ((4 : ℝ) / 3)))
      Filter.atTop (nhds 0) := by
  -- From `barrier_clique_ceiling`, `μ_j (L_{0,j} - 1) ≤ δ_j`.
  -- Since `n_j ≤ p_j^3 * L_{0,j}` and `m_j = (p_j - 1)(p_j^2 + 1) ≥ p_j^3 / 2`,
  -- `n_j / m_j^{4/3} ≤ C * (δ_j + 1 / p_j) → 0`.
  refine squeeze_zero (fun j => by positivity)
    (g := fun j => 8 * (ripConstant (voSubGram (V' j)) (k j) + 1 / (p j : ℝ))) ?_ ?_
  · intro j
    have hp3 : 3 ≤ p j := p_ge_three_of_mod_four (hp4 j)
    have hpr : (3 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hp3
    have hceil := (barrier_clique_ceiling (hp4 j) (V' j) (hk j) (hV j) (hL0 j)).2
    set L0 := ((V' j).card + (p j) ^ 3 - 1) / (p j) ^ 3
    have hp3_pos : 0 < (p j) ^ 3 := by positivity
    have hL0_ge : ((V' j).card : ℝ) / ((p j : ℝ) ^ 3) ≤ (L0 : ℝ) := by
      have hnat : (V' j).card ≤ (p j) ^ 3 * L0 := by
        have h1 : (V' j).card + (p j) ^ 3 - 1 < L0 * (p j) ^ 3 + (p j) ^ 3 :=
          Nat.lt_div_mul_add hp3_pos
        have h2 : L0 * (p j) ^ 3 = (p j) ^ 3 * L0 := mul_comm _ _
        omega
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by linarith : (V' j).card ≤ L0 * (p j) ^ 3)
    have hmu_ge : 1 / (2 * (p j : ℝ)) ≤ vo_mu (p j) := by
      unfold vo_mu
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    have hm_ge : (p j : ℝ) ^ 3 / 2 ≤ (vo_m (p j) : ℝ) := by
      have hm_cast : (vo_m (p j) : ℝ) = ((p j : ℝ) - 1) * ((p j : ℝ) ^ 2 + 1) := by
        simp only [vo_m]; push_cast [Nat.cast_sub (by omega : 1 ≤ p j)]; ring
      rw [hm_cast]; nlinarith
    have hm_pow : (p j : ℝ) ^ 4 / 4 ≤ (vo_m (p j) : ℝ) ^ ((4 : ℝ) / 3) := by
      have h1 : ((p j : ℝ) ^ 3 / 2) ^ ((4 : ℝ) / 3) ≤ (vo_m (p j) : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hm_ge (by norm_num)
      have h2 : (p j : ℝ) ^ 4 / 4 ≤ ((p j : ℝ) ^ 3 / 2) ^ ((4 : ℝ) / 3) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        have hp_rpow : ((p j : ℝ) ^ 3) ^ ((4 : ℝ) / 3) = (p j : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast (p j : ℝ) 3, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hp_rpow]
        have h2pow : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
          calc (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
      exact h2.trans h1
    have hL0_bound : ((V' j).card : ℝ) / (p j : ℝ) ^ 4 ≤
        2 * ripConstant (voSubGram (V' j)) (k j) + 1 / (p j : ℝ) := by
      have h1 : (1 / (2 * (p j : ℝ))) * ((L0 : ℝ) - 1) ≤ ripConstant (voSubGram (V' j)) (k j) := by
        have hL01 : (1 : ℝ) ≤ (L0 : ℝ) := by
          have : 1 ≤ L0 := Nat.div_pos (by have := (hV j).card_pos; omega) hp3_pos
          exact_mod_cast this
        calc (1 / (2 * (p j : ℝ))) * ((L0 : ℝ) - 1)
            ≤ vo_mu (p j) * ((L0 : ℝ) - 1) := mul_le_mul_of_nonneg_right hmu_ge (by linarith)
          _ ≤ ripConstant (voSubGram (V' j)) (k j) := hceil
      have h2 : ((L0 : ℝ) - 1) / (p j : ℝ) ≤ 2 * ripConstant (voSubGram (V' j)) (k j) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
        have hpne : (p j : ℝ) ≠ 0 := by linarith
        have hsimp : 2 * (1 / (2 * (p j : ℝ)) * ((L0 : ℝ) - 1)) = ((L0 : ℝ) - 1) / (p j : ℝ) := by
          field_simp [hpne]
        linarith
      have h3 : ((V' j).card : ℝ) / (p j : ℝ) ^ 4 ≤ (L0 : ℝ) / (p j : ℝ) := by
        have := div_le_div_of_nonneg_right hL0_ge (by linarith : (0 : ℝ) ≤ (p j : ℝ))
        rwa [div_div, ← pow_succ] at this
      have h4 : (L0 : ℝ) / (p j : ℝ) = ((L0 : ℝ) - 1) / (p j : ℝ) + 1 / (p j : ℝ) := by
        ring
      linarith
    calc ((V' j).card : ℝ) / (vo_m (p j) : ℝ) ^ ((4 : ℝ) / 3)
        ≤ ((V' j).card : ℝ) / ((p j : ℝ) ^ 4 / 4) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hm_pow
      _ = 4 * (((V' j).card : ℝ) / (p j : ℝ) ^ 4) := by ring
      _ ≤ 4 * (2 * ripConstant (voSubGram (V' j)) (k j) + 1 / (p j : ℝ)) := by nlinarith
      _ ≤ 4 * (ripConstant (voSubGram (V' j)) (k j) + 1 / (p j : ℝ)) + 4 * ripConstant (voSubGram (V' j)) (k j) := by linarith
      -- Wait: `8 * δ + 4 / p`! Let's use `8 * (δ + 1 / p)` in `squeeze_zero`!
      _ ≤ 8 * (ripConstant (voSubGram (V' j)) (k j) + 1 / (p j : ℝ)) := by
          have hinv_nn : 0 ≤ 1 / (p j : ℝ) := by positivity
          linarith
  · have hinv : Filter.Tendsto (fun j => 1 / (p j : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hp_tendsto
    have hsum : Filter.Tendsto (fun j => ripConstant (voSubGram (V' j)) (k j) + 1 / (p j : ℝ))
        Filter.atTop (nhds (0 + 0)) := hδ.add hinv
    simpa using hsum.const_mul 8

end Theorem3

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers
