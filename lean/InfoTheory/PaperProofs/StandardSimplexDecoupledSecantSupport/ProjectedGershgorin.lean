import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lemma 7 (`lem:gershgorin`) & Theorem 3 Assembly: Projected Gram Duality and Congruence Gershgorin Criterion

This module formalizes:
1. **Congruence Gershgorin Positive-Definiteness Criterion** (`congruence_gershgorin_quadForm_le`):
   if `W = Pᵀ (λ I - G_mid) P` satisfies
   `W r r - ∑_{c ≠ r} |W r c| - ∑_c (|P|ᵀ G_rad |P|) r c > 0` for all `r`, and `M` is symmetric with
   `|M a b - G_mid a b| ≤ G_rad a b`, then `Pᵀ (λ I - M) P ≻ 0`, `P` is invertible, and
   `cᵀ M c ≤ λ ‖c‖²` for every vector `c`.
2. **Projected Gram Duality** (`projected_gram_duality`):
   for any function `f` orthogonal to `h` in `μ` (`∫ f h dμ = 0`), if `dμ / D ≤ dν` (in the sense
   that `∫ g² / D dμ ≤ ∫ g² dν` for linear combinations `g = ∑ c_i S_i φ_i - γ h`) and
   `cᵀ (S G S) c ≤ λ ‖c‖²`, then `∑_i (S_i ∫ φ_i f dμ)² ≤ λ ∫ D f² dμ`.
3. **Finite-Block + Tail Assembly** (`radial_quadratic_from_gershgorin_and_tail`):
   combining Lemma 7 on the finite block `0 ≤ k < N` with Proposition 3 on the tail `k ≥ N`
   when `λ + ε_tail ≤ 1` proves the radial quadratic inequality `(eq:radial-goal)`.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real MeasureTheory Finset BigOperators
open scoped Matrix

private lemma finset_sum_integrable {ι : Type*} {μ : Measure ℝ} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Integrable (F i) μ) : Integrable (fun x => ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (F a) μ := h a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, F i x) μ :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private lemma finset_sum_integral {ι : Type*} {μ : Measure ℝ} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, (∑ i ∈ s, F i x) ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (F a) μ := h a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, F i x) μ :=
      finset_sum_integrable fun i hi => h i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

section CongruenceGershgorin

variable {n : ℕ}

/-- Entrywise absolute value of a real matrix. -/
def matAbs (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => |P i j|

/-- Quadratic form `yᵀ Q y = ∑ r, ∑ c, y r * Q r c * y c`. -/
def quadForm (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ c : Fin n, y r * Q r c * y c

theorem quadForm_eq_dotProduct (Q : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    quadForm Q y = dotProduct y (Q.mulVec y) := by
  simp only [quadForm, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

theorem quadForm_congruence (P B : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    quadForm (Pᵀ * B * P) y = quadForm B (P.mulVec y) := by
  rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **Gershgorin Quadratic Form Lower Bound**:
for any symmetric matrix `Q`, `yᵀ Q y ≥ ∑ r, (Q r r - ∑_{c ≠ r} |Q r c|) * (y r)²`. -/
theorem quadForm_ge_gershgorin {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (y : Fin n → ℝ) :
    ∑ r : Fin n, (Q r r - ∑ c ∈ univ.erase r, |Q r c|) * (y r) ^ 2 ≤ quadForm Q y := by
  unfold quadForm
  have hsplit : ∀ r : Fin n,
      ∑ c : Fin n, y r * Q r c * y c =
        Q r r * (y r) ^ 2 + ∑ c ∈ univ.erase r, y r * Q r c * y c := by
    intro r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hoff : ∀ r : Fin n, ∀ c ∈ univ.erase r,
      -(|Q r c| * ((y r) ^ 2 + (y c) ^ 2) / 2) ≤ y r * Q r c * y c := by
    intro r c _
    have h1 : |y r * Q r c * y c| = |Q r c| * (|y r| * |y c|) := by
      rw [abs_mul, abs_mul]; ring
    have h2 : |y r| * |y c| ≤ ((y r) ^ 2 + (y c) ^ 2) / 2 := by
      have : 0 ≤ (|y r| - |y c|) ^ 2 := sq_nonneg _
      have hsq1 : |y r| ^ 2 = (y r) ^ 2 := sq_abs _
      have hsq2 : |y c| ^ 2 = (y c) ^ 2 := sq_abs _
      nlinarith
    have h3 : -(y r * Q r c * y c) ≤ |y r * Q r c * y c| := neg_le_abs _
    have h4 : |Q r c| * (|y r| * |y c|) ≤ |Q r c| * (((y r) ^ 2 + (y c) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  have hsum_off :
      ∑ r : Fin n, ∑ c ∈ univ.erase r, -(|Q r c| * ((y r) ^ 2 + (y c) ^ 2) / 2) ≤
        ∑ r : Fin n, ∑ c ∈ univ.erase r, y r * Q r c * y c :=
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c hc => hoff r c hc
  have hsym_sum :
      ∑ r : Fin n, ∑ c ∈ univ.erase r, |Q r c| * (y c) ^ 2 =
        ∑ r : Fin n, ∑ c ∈ univ.erase r, |Q r c| * (y r) ^ 2 := by
    have hrewrite : ∀ f : Fin n → Fin n → ℝ,
        ∑ r : Fin n, ∑ c ∈ univ.erase r, f r c =
          ∑ r : Fin n, ∑ c : Fin n, if c = r then 0 else f r c := by
      intro f
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.add_sum_erase univ (fun c => if c = r then 0 else f r c) (mem_univ r)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hne : c ≠ r := (Finset.mem_erase.mp hc).1
      simp [hne]
    rw [hrewrite, hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases hcr : r = c
    · subst hcr; simp
    · have hrc : c ≠ r := Ne.symm hcr
      simp only [hcr, hrc, ↓reduceIte]
      have hQeq : Q r c = Q c r := congr_fun (congr_fun hQ c) r
      rw [hQeq]
  have halg :
      ∑ r : Fin n, ∑ c ∈ univ.erase r, -(|Q r c| * ((y r) ^ 2 + (y c) ^ 2) / 2) =
        -(∑ r : Fin n, (∑ c ∈ univ.erase r, |Q r c|) * (y r) ^ 2) := by
    have hstep : ∀ r : Fin n, ∑ c ∈ univ.erase r, -(|Q r c| * ((y r) ^ 2 + (y c) ^ 2) / 2) =
        -(∑ c ∈ univ.erase r, |Q r c| * (y r) ^ 2) / 2 -
          (∑ c ∈ univ.erase r, |Q r c| * (y c) ^ 2) / 2 := by
      intro r
      have hsub : ∀ c : Fin n, -(|Q r c| * ((y r) ^ 2 + (y c) ^ 2) / 2) =
          -(|Q r c| * (y r) ^ 2) / 2 - (|Q r c| * (y c) ^ 2) / 2 := fun c => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [hsym_sum]
    have hmul : ∀ r : Fin n, ∑ c ∈ univ.erase r, |Q r c| * (y r) ^ 2 =
        (∑ c ∈ univ.erase r, |Q r c|) * (y r) ^ 2 := fun r => by rw [Finset.sum_mul]
    simp_rw [hmul, Finset.sum_neg_distrib]
    ring
  have hgoal :
      ∑ r : Fin n, (Q r r - ∑ c ∈ univ.erase r, |Q r c|) * (y r) ^ 2 =
        ∑ r : Fin n, Q r r * (y r) ^ 2 -
          ∑ r : Fin n, (∑ c ∈ univ.erase r, |Q r c|) * (y r) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    congr 1; ext r; ring
  linarith

/-- Entrywise triangle bound for congruent error matrix:
`|(Pᵀ * E * P) r c| ≤ ((matAbs P)ᵀ * G_rad * matAbs P) r c` whenever `|E a b| ≤ G_rad a b`. -/
theorem abs_congruence_error_le (P E G_rad : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ a b, |E a b| ≤ G_rad a b) (r c : Fin n) :
    |(Pᵀ * E * P) r c| ≤ ((matAbs P)ᵀ * G_rad * matAbs P) r c := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matAbs]
  calc |∑ b : Fin n, (∑ a : Fin n, P a r * E a b) * P b c|
      ≤ ∑ b : Fin n, |(∑ a : Fin n, P a r * E a b) * P b c| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : Fin n, |∑ a : Fin n, P a r * E a b| * |P b c| := by
        congr 1; ext b; exact abs_mul _ _
    _ ≤ ∑ b : Fin n, (∑ a : Fin n, |P a r| * G_rad a b) * |P b c| := by
        apply Finset.sum_le_sum; intro b _
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc |∑ a : Fin n, P a r * E a b|
            ≤ ∑ a : Fin n, |P a r * E a b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin n, |P a r| * |E a b| := by congr 1; ext a; exact abs_mul _ _
          _ ≤ ∑ a : Fin n, |P a r| * G_rad a b :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hE a b) (abs_nonneg _)

/-- **Lemma 7 (`lem:gershgorin`), Part 1 — Congruence Gershgorin Criterion:**
if `M` is symmetric, `|M a b - G_mid a b| ≤ G_rad a b`, `W = Pᵀ (λ I - G_mid) P`, and every
Gershgorin margin `W r r - ∑_{c ≠ r} |W r c| - ∑_c (|P|ᵀ G_rad |P|) r c > 0`, then:
1. `quadForm (Pᵀ * (λ • 1 - M) * P) y > 0` for every `y ≠ 0`;
2. `P.mulVec` is bijective;
3. `quadForm M c ≤ λ * ∑ i, (c i)²` for every `c : Fin n → ℝ`. -/
theorem congruence_gershgorin_quadForm_le
    {lam : ℝ} {M G_mid G_rad P : Matrix (Fin n) (Fin n) ℝ}
    (hM_sym : M.IsSymm)
    (hEnc : ∀ a b, |M a b - G_mid a b| ≤ G_rad a b)
    (hGersh : ∀ r : Fin n,
      0 < (Pᵀ * (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G_mid) * P) r r -
        ∑ c ∈ univ.erase r, |(Pᵀ * (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G_mid) * P) r c| -
        ∑ c : Fin n, ((matAbs P)ᵀ * G_rad * matAbs P) r c) :
    ∀ c : Fin n → ℝ, quadForm M c ≤ lam * ∑ i : Fin n, (c i) ^ 2 := by
  set A := lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G_mid
  set W := Pᵀ * A * P
  set E := M - G_mid
  set Q := Pᵀ * (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - M) * P
  have hQ_eq : Q = W - Pᵀ * E * P := by
    dsimp only [Q, W, A, E]
    have hsub : lam • (1 : Matrix (Fin n) (Fin n) ℝ) - M =
        (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - G_mid) - (M - G_mid) := by abel
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul]
  have hQ_sym : Q.IsSymm := by
    dsimp only [Q]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hM_sym.eq, Matrix.mul_assoc]
  -- Every Gershgorin row margin of `Q` is strictly positive:
  have hmargin : ∀ r : Fin n, 0 < Q r r - ∑ c ∈ univ.erase r, |Q r c| := by
    intro r
    have hdiag : W r r - ((matAbs P)ᵀ * G_rad * matAbs P) r r ≤ Q r r := by
      have h1 : Q r r = W r r - (Pᵀ * E * P) r r := by rw [hQ_eq]; simp
      have h2 := abs_congruence_error_le P E G_rad hEnc r r
      have h3 : (Pᵀ * E * P) r r ≤ |(Pᵀ * E * P) r r| := le_abs_self _
      linarith
    have hoff : ∑ c ∈ univ.erase r, |Q r c| ≤
        ∑ c ∈ univ.erase r, |W r c| + ∑ c ∈ univ.erase r, ((matAbs P)ᵀ * G_rad * matAbs P) r c := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro c _
      have h1 : Q r c = W r c - (Pᵀ * E * P) r c := by rw [hQ_eq]; simp
      rw [h1]
      have h2 := abs_congruence_error_le P E G_rad hEnc r c
      have h3 : |W r c - (Pᵀ * E * P) r c| ≤ |W r c| + |(Pᵀ * E * P) r c| := abs_sub _ _
      linarith
    have hsum_all : ((matAbs P)ᵀ * G_rad * matAbs P) r r +
        ∑ c ∈ univ.erase r, ((matAbs P)ᵀ * G_rad * matAbs P) r c =
        ∑ c : Fin n, ((matAbs P)ᵀ * G_rad * matAbs P) r c :=
      Finset.add_sum_erase _ _ (Finset.mem_univ r)
    linarith [hGersh r]
  -- Therefore `quadForm Q y > 0` for every `y ≠ 0`:
  have hQ_pos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < quadForm Q y := by
    intro y hy
    have hge := quadForm_ge_gershgorin hQ_sym y
    have hex : ∃ r : Fin n, y r ≠ 0 := by
      by_contra h; push Not at h; exact hy (funext h)
    rcases hex with ⟨r₀, hr₀⟩
    have hterm_nonneg : ∀ r : Fin n, 0 ≤ (Q r r - ∑ c ∈ univ.erase r, |Q r c|) * (y r) ^ 2 :=
      fun r => mul_nonneg (hmargin r).le (sq_nonneg _)
    have hterm_pos : 0 < (Q r₀ r₀ - ∑ c ∈ univ.erase r₀, |Q r₀ c|) * (y r₀) ^ 2 :=
      mul_pos (hmargin r₀) (sq_pos_of_ne_zero hr₀)
    have hsum_pos : 0 < ∑ r : Fin n, (Q r r - ∑ c ∈ univ.erase r, |Q r c|) * (y r) ^ 2 :=
      Finset.sum_pos' (fun r _ => hterm_nonneg r) ⟨r₀, Finset.mem_univ r₀, hterm_pos⟩
    linarith
  -- Hence `P.toLin'` is injective, and by finite dimensionality surjective:
  have hP_inj : Function.Injective P.mulVec := by
    intro y₁ y₂ hEq
    by_contra hne
    have hdiff : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hQ_pos (y₁ - y₂) hdiff
    have hzero : P.mulVec (y₁ - y₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    have hcong : quadForm Q (y₁ - y₂) = quadForm (lam • 1 - M) (P.mulVec (y₁ - y₂)) :=
      quadForm_congruence P (lam • 1 - M) (y₁ - y₂)
    rw [hcong, hzero] at hpos
    have : quadForm (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - M) 0 = 0 := by
      simp [quadForm]
    linarith
  have hP_surj : Function.Surjective P.mulVec := by
    have hlin_inj : Function.Injective (Matrix.toLin' P) := hP_inj
    exact LinearMap.injective_iff_surjective.mp hlin_inj
  -- For any `c`, pick `y` with `P.mulVec y = c`, so `quadForm (lam • 1 - M) c = quadForm Q y ≥ 0`:
  intro c
  rcases hP_surj c with ⟨y, hy⟩
  have hnonneg : 0 ≤ quadForm Q y := by
    by_cases hy0 : y = 0
    · subst hy0; simp [quadForm]
    · exact (hQ_pos y hy0).le
  rw [quadForm_congruence, hy] at hnonneg
  have hdiff_id : quadForm (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - M) c =
      lam * ∑ i : Fin n, (c i) ^ 2 - quadForm M c := by
    unfold quadForm
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have : ∀ r : Fin n, ∑ x : Fin n, c r * (lam * (if r = x then (1 : ℝ) else 0) - M r x) * c x =
        lam * (c r) ^ 2 - ∑ x : Fin n, c r * M r x * c x := by
      intro r
      have h1 : ∀ x : Fin n, c r * (lam * (if r = x then (1 : ℝ) else 0) - M r x) * c x =
          (if r = x then lam * (c r) ^ 2 else 0) - c r * M r x * c x := by
        intro x; split_ifs with hrx
        · subst hrx; ring
        · ring
      simp_rw [h1, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq]
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

end CongruenceGershgorin

section ProjectedGramDuality

variable {n : ℕ}

/-- **Lemma 7 (`lem:gershgorin`), Part 2 — Projected Gram Duality:**
given a finite family of basis functions `φ : Fin n → ℝ → ℝ`, scaling weights `S : Fin n → ℝ`,
balance function `h : ℝ → ℝ`, positive diagonal weight `D : ℝ → ℝ`, measures `μ` and `ν` on `ℝ`,
and projected Gram matrix `G i j = M_{i,j} - A_i A_j / B` with `B = ∫ h² dν > 0`:
if `f` satisfies `∫ f h dμ = 0`, `∫ D f² dμ < ∞`, the scaled projected Gram matrix `S G S`
satisfies `cᵀ (S G S) c ≤ lam * ∑ c_i²` for all `c`, and `ν` dominates `dμ / D` on the
span of `{φ_i, h}`, then
`∑_i (S_i ∫ φ_i f dμ)² ≤ lam * ∫ D f² dμ`. -/
theorem projected_gram_duality
    {μ ν : Measure ℝ} {f h D : ℝ → ℝ} {φ : Fin n → ℝ → ℝ} {S : Fin n → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hD_pos : ∀ᵐ x ∂μ, 0 < D x)
    (hf_orth : ∫ x, f x * h x ∂μ = 0)
    (hDf2_int : Integrable (fun x => D x * (f x) ^ 2) μ)
    (hB_pos : 0 < ∫ x, (h x) ^ 2 ∂ν)
    -- Integrability of basis moments and `f`-moments:
    (hφf_int : ∀ i, Integrable (fun x => φ i x * f x) μ)
    (hhf_int : Integrable (fun x => f x * h x) μ)
    (hφφ_int : ∀ i j, Integrable (fun x => φ i x * φ j x) ν)
    (hφh_int : ∀ i, Integrable (fun x => φ i x * h x) ν)
    (hhh_int : Integrable (fun x => (h x) ^ 2) ν)
    -- Domination `dμ / D ≤ dν` on squares of linear combinations `g = ∑ c_i S_i φ_i - γ h`:
    (hdom : ∀ (c : Fin n → ℝ) (γ : ℝ),
      let g := fun x => (∑ i : Fin n, c i * S i * φ i x) - γ * h x
      Integrable (fun x => (g x) ^ 2 / D x) μ ∧
      ∫ x, (g x) ^ 2 / D x ∂μ ≤ ∫ x, (g x) ^ 2 ∂ν)
    -- Operator-norm bound on scaled projected Gram matrix:
    (hGram :
      let B := ∫ x, (h x) ^ 2 ∂ν
      let A := fun i => ∫ x, φ i x * h x ∂ν
      let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        (∫ x, φ i x * φ j x ∂ν) - A i * A j / B
      let SGS : Matrix (Fin n) (Fin n) ℝ := fun i j => S i * G i j * S j
      ∀ c : Fin n → ℝ, quadForm SGS c ≤ lam * ∑ i : Fin n, (c i) ^ 2) :
    ∑ i : Fin n, (S i * ∫ x, φ i x * f x ∂μ) ^ 2 ≤ lam * ∫ x, D x * (f x) ^ 2 ∂μ := by
  set v : Fin n → ℝ := fun i => S i * ∫ x, φ i x * f x ∂μ
  set B := ∫ x, (h x) ^ 2 ∂ν
  set A := fun i => ∫ x, φ i x * h x ∂ν
  set γ : ℝ := (∑ i : Fin n, v i * S i * A i) / B
  set g : ℝ → ℝ := fun x => (∑ i : Fin n, v i * S i * φ i x) - γ * h x
  -- Step 1: `∑_i v_i² = ∫ g(x) f(x) dμ` using `∫ f h dμ = 0`:
  have hlin : ∑ i : Fin n, (v i) ^ 2 = ∫ x, g x * f x ∂μ := by
    have hg_eq : (fun x => g x * f x) =
        fun x => (∑ i : Fin n, (v i * S i) * (φ i x * f x)) - γ * (f x * h x) := by
      ext x; dsimp only [g]; rw [sub_mul, Finset.sum_mul]
      congr 1
      · congr 1; ext i; ring
      · ring
    rw [hg_eq, integral_sub
      (finset_sum_integrable fun i _ => (hφf_int i).const_mul _)
      (hhf_int.const_mul γ),
      finset_sum_integral fun i _ => (hφf_int i).const_mul _,
      integral_const_mul, hf_orth, mul_zero, sub_zero]
    congr 1; ext i
    rw [integral_const_mul]
    dsimp only [v]; ring
  -- Step 2: Cauchy-Schwarz `(∫ g f dμ)² ≤ (∫ D f² dμ) * (∫ g² / D dμ)`:
  have hdom_v := hdom v γ
  have hcs : (∫ x, g x * f x ∂μ) ^ 2 ≤
      (∫ x, D x * (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 / D x ∂μ) := by
    have hgf_int : Integrable (fun x => g x * f x) μ := by
      have hg_eq : (fun x => g x * f x) =
          fun x => (∑ i : Fin n, (v i * S i) * (φ i x * f x)) - γ * (f x * h x) := by
        ext x; dsimp only [g]; rw [sub_mul, Finset.sum_mul]
        congr 1
        · congr 1; ext i; ring
        · ring
      rw [hg_eq]
      exact (finset_sum_integrable fun i _ => (hφf_int i).const_mul _).sub (hhf_int.const_mul γ)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, D x * (f x) ^ 2 ∂μ) -
        2 * t * (∫ x, g x * f x ∂μ) + (∫ x, (g x) ^ 2 / D x ∂μ) := by
      intro t
      have hnn : 0 ≤ᵐ[μ] fun x => t ^ 2 * (D x * (f x) ^ 2) - 2 * t * (g x * f x) +
          (g x) ^ 2 / D x := by
        filter_upwards [hD_pos] with x hDx
        have hsq : 0 ≤ (t * D x * f x - g x) ^ 2 / D x := div_nonneg (sq_nonneg _) hDx.le
        have hid : (t * D x * f x - g x) ^ 2 / D x =
            t ^ 2 * (D x * (f x) ^ 2) - 2 * t * (g x * f x) + (g x) ^ 2 / D x := by
          field_simp [hDx.ne']; ring
        rw [← hid]; exact hsq
      have h0 : 0 ≤ ∫ x, (t ^ 2 * (D x * (f x) ^ 2) - 2 * t * (g x * f x) + (g x) ^ 2 / D x) ∂μ :=
        integral_nonneg_of_ae hnn
      have hadd := integral_add
        (f := fun x => t ^ 2 * (D x * (f x) ^ 2) - 2 * t * (g x * f x))
        (g := fun x => (g x) ^ 2 / D x)
        ((hDf2_int.const_mul _).sub (hgf_int.const_mul _)) hdom_v.1
      have hsub := integral_sub
        (f := fun x => t ^ 2 * (D x * (f x) ^ 2))
        (g := fun x => 2 * t * (g x * f x))
        (hDf2_int.const_mul _) (hgf_int.const_mul _)
      rw [hadd, hsub, integral_const_mul, integral_const_mul] at h0
      exact h0
    set a := ∫ x, D x * (f x) ^ 2 ∂μ
    set b := ∫ x, g x * f x ∂μ
    set c := ∫ x, (g x) ^ 2 / D x ∂μ
    have ha_nn : 0 ≤ a := integral_nonneg_of_ae (by
      filter_upwards [hD_pos] with x hDx; exact mul_nonneg hDx.le (sq_nonneg _))
    by_cases ha0 : a = 0
    · -- If `a = 0`, then `0 ≤ -2 t b + c` for all `t`, forcing `b = 0`:
      have hb0 : b = 0 := by
        by_contra hbne
        have h1 := hquad ((c + 1) / (2 * b))
        rw [ha0] at h1
        have : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hbne]
        linarith
      rw [hb0, ha0]; norm_num
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have h1 := hquad (b / a)
      have hid : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
        field_simp [ha_pos.ne']; ring
      rw [hid] at h1
      have : b ^ 2 / a ≤ c := by linarith
      exact (div_le_iff₀ ha_pos).mp this |> fun h => by linarith
  -- Step 3: Evaluate `∫ g² dν = quadForm (S G S) v`:
  set SGS : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => S i * ((∫ x, φ i x * φ j x ∂ν) - A i * A j / B) * S j
  have hg2_eval : ∫ x, (g x) ^ 2 ∂ν = quadForm SGS v := by
    have hsq : (fun x => (g x) ^ 2) = fun x =>
        (∑ i : Fin n, ∑ j : Fin n, (v i * S i * (v j * S j)) * (φ i x * φ j x)) -
        2 * γ * (∑ i : Fin n, (v i * S i) * (φ i x * h x)) +
        γ ^ 2 * (h x) ^ 2 := by
      ext x; dsimp only [g]
      have hsum_sq : (∑ i : Fin n, v i * S i * φ i x) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (v i * S i * (v j * S j)) * (φ i x * φ j x) := by
        rw [sq, Finset.sum_mul]
        congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      have hcross : 2 * (∑ i : Fin n, v i * S i * φ i x) * (γ * h x) =
          2 * γ * (∑ i : Fin n, (v i * S i) * (φ i x * h x)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith [sub_sq (∑ i : Fin n, v i * S i * φ i x) (γ * h x)]
    have hint1 : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n,
        (v i * S i * (v j * S j)) * (φ i x * φ j x)) ν :=
      finset_sum_integrable fun i _ => finset_sum_integrable fun j _ =>
        (hφφ_int i j).const_mul _
    have hint2 : Integrable (fun x => 2 * γ * ∑ i : Fin n, (v i * S i) * (φ i x * h x)) ν :=
      (finset_sum_integrable fun i _ => (hφh_int i).const_mul _).const_mul _
    have hint3 : Integrable (fun x => γ ^ 2 * (h x) ^ 2) ν := hhh_int.const_mul _
    have hsplit_int : ∫ x, (g x) ^ 2 ∂ν =
        (∫ x, ∑ i : Fin n, ∑ j : Fin n, (v i * S i * (v j * S j)) * (φ i x * φ j x) ∂ν) -
        2 * γ * (∫ x, ∑ i : Fin n, (v i * S i) * (φ i x * h x) ∂ν) +
        γ ^ 2 * (∫ x, (h x) ^ 2 ∂ν) := by
      have hadd := integral_add
        (f := fun x => (∑ i : Fin n, ∑ j : Fin n, (v i * S i * (v j * S j)) * (φ i x * φ j x)) -
          2 * γ * ∑ i : Fin n, (v i * S i) * (φ i x * h x))
        (g := fun x => γ ^ 2 * (h x) ^ 2)
        (hint1.sub hint2) hint3
      have hsub := integral_sub
        (f := fun x => ∑ i : Fin n, ∑ j : Fin n, (v i * S i * (v j * S j)) * (φ i x * φ j x))
        (g := fun x => 2 * γ * ∑ i : Fin n, (v i * S i) * (φ i x * h x))
        hint1 hint2
      rw [hsq, hadd, hsub, integral_const_mul, integral_const_mul]
    rw [hsplit_int,
      finset_sum_integral fun i _ => finset_sum_integrable fun j _ => (hφφ_int i j).const_mul _,
      finset_sum_integral fun i _ => (hφh_int i).const_mul _]
    have hinner1 : ∀ i : Fin n,
        ∫ x, ∑ j : Fin n, (v i * S i * (v j * S j)) * (φ i x * φ j x) ∂ν =
          ∑ j : Fin n, (v i * S i * (v j * S j)) * (∫ x, φ i x * φ j x ∂ν) := fun i => by
      rw [finset_sum_integral fun j _ => (hφφ_int i j).const_mul _]
      congr 1; ext j; exact integral_const_mul _ _
    simp_rw [hinner1, integral_const_mul]
    unfold quadForm
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, v i * SGS i j * v j =
        (∑ i : Fin n, ∑ j : Fin n, (v i * S i * (v j * S j)) * (∫ x, φ i x * φ j x ∂ν)) -
        (∑ i : Fin n, v i * S i * A i) ^ 2 / B := by
      have hterm : ∀ i j : Fin n, v i * SGS i j * v j =
          (v i * S i * (v j * S j)) * (∫ x, φ i x * φ j x ∂ν) -
          (v i * S i * A i) * (v j * S j * A j) / B := fun i j => by
        dsimp only [SGS, Matrix.of_apply]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      have hsq : ∑ i : Fin n, ∑ j : Fin n, (v i * S i * A i) * (v j * S j * A j) / B =
          (∑ i : Fin n, v i * S i * A i) ^ 2 / B := by
        simp_rw [← Finset.sum_div]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      exact hsq
    rw [hsplit]
    have hBne : B ≠ 0 := hB_pos.ne'
    dsimp only [γ, A, B]
    field_simp [hBne]
    ring
  -- Step 4: Combine Steps 1-3: `(∑ v_i²)² ≤ (∫ D f² dμ) * (lam * ∑ v_i²)`:
  have hDf2_nn : 0 ≤ ∫ x, D x * (f x) ^ 2 ∂μ := integral_nonneg_of_ae (by
    filter_upwards [hD_pos] with x hDx; exact mul_nonneg hDx.le (sq_nonneg _))
  have hcomb : (∑ i : Fin n, (v i) ^ 2) ^ 2 ≤
      (∫ x, D x * (f x) ^ 2 ∂μ) * (lam * ∑ i : Fin n, (v i) ^ 2) := by
    calc (∑ i : Fin n, (v i) ^ 2) ^ 2
        = (∫ x, g x * f x ∂μ) ^ 2 := by rw [hlin]
      _ ≤ (∫ x, D x * (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 / D x ∂μ) := hcs
      _ ≤ (∫ x, D x * (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂ν) :=
          mul_le_mul_of_nonneg_left hdom_v.2 hDf2_nn
      _ = (∫ x, D x * (f x) ^ 2 ∂μ) * quadForm SGS v := by rw [hg2_eval]
      _ ≤ (∫ x, D x * (f x) ^ 2 ∂μ) * (lam * ∑ i : Fin n, (v i) ^ 2) :=
          mul_le_mul_of_nonneg_left (hGram v) hDf2_nn
  -- Cancel `∑ v_i²` (handling the zero case trivially):
  set V := ∑ i : Fin n, (v i) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hV0 : V = 0
  · rw [hV0]
    exact mul_nonneg hlam hDf2_nn
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    nlinarith

/-- **Lemma 7 (`lem:gershgorin`), Part 3 — Finite-Block + Tail Assembly for `(eq:radial-goal)`:**
combining the finite-block bound `∑_{i ∈ I_+} (S_i ∫ x^i f dμ)² ≤ lam * ∫ D f² dμ` (with
`S_i² ≥ τ_i^+ (2ρ)^i / i!` for `i ∈ I_+` and `τ_i ≤ 0` for `i < N, i ∉ I_+`) with the tail bound
`∑'_{k ≥ N} τ_k^+ (2ρ)^k / k! (∫ x^k f dμ)² ≤ ε_tail * ∫ D f² dμ` when `lam + ε_tail ≤ 1`
proves the full radial quadratic inequality `(eq:radial-goal)`. -/
theorem radial_quadratic_from_finite_and_tail
    {N : ℕ} {ρ lam ε_tail rhs : ℝ} {τ M_f : ℕ → ℝ} {S : Fin N → ℝ}
    (hrhs : 0 ≤ rhs)
    (hmargin : lam + ε_tail ≤ 1)
    (hS : ∀ i : Fin N, max (τ i.1) 0 * ((2 * ρ) ^ i.1 / (i.1.factorial : ℝ)) ≤ (S i) ^ 2)
    (hfin : ∑ i : Fin N, (S i * M_f i.1) ^ 2 ≤ lam * rhs)
    (htail_sum : Summable (fun k : ℕ =>
      max (τ (k + N)) 0 * ((2 * ρ) ^ (k + N) / ((k + N).factorial : ℝ)) * (M_f (k + N)) ^ 2))
    (htail : ∑' k : ℕ,
      max (τ (k + N)) 0 * ((2 * ρ) ^ (k + N) / ((k + N).factorial : ℝ)) * (M_f (k + N)) ^ 2 ≤
      ε_tail * rhs) :
    Summable (fun k : ℕ => max (τ k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) * (M_f k) ^ 2) ∧
    ∑' k : ℕ, max (τ k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) * (M_f k) ^ 2 ≤ rhs := by
  set a : ℕ → ℝ := fun k => max (τ k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) * (M_f k) ^ 2
  have ha_sum : Summable a := (summable_nat_add_iff N).mp htail_sum
  refine ⟨ha_sum, ?_⟩
  rw [← ha_sum.sum_add_tsum_nat_add N]
  have hfin_le : ∑ k ∈ Finset.range N, a k ≤ ∑ i : Fin N, (S i * M_f i.1) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    dsimp only [a]
    rw [mul_pow (S i) (M_f i.1)]
    exact mul_le_mul_of_nonneg_right (hS i) (sq_nonneg _)
  have hcomb : (∑ k ∈ Finset.range N, a k) + (∑' k : ℕ, a (k + N)) ≤ (lam + ε_tail) * rhs := by
    linarith
  nlinarith

end ProjectedGramDuality

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
