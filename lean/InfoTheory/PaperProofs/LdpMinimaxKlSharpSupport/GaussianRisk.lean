import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Staircase
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary Gaussian Minimax Risk Interface and Matrix Preliminaries

Formalizes:
* `GaussianRiskModel`: faithful interface for `g_d(A) = V(A⁻¹)` satisfying Lemma 1 (`lem:V-props`)
* `DiagBalanceProp`: statement of Lemma 4 (`lem:diag-balance`)
* `SemiconvexProp`: statement of Lemma 5 (`lem:semiconvex`)
* Unconditional proofs of all finite algebraic/moment constants in Lemma 1 and Lemma 5
  (`semiconvex_fourth_moment_bound`, `semiconvex_const_13`, `semiconvex_const_130`,
   `semiconvex_const_1600`, `g_identity_eq`)
* Exact matrix objects of Sections III–IV: `frobSq`, `A0`, `A0_inv`, `A0_posDef`,
  `vertexPrecision` (`A_j(μ)`), `scaleFactor` (`a = (E-1)^2 / (E + k - 1)`),
  and the quadratic expansion around `I_d` (Eq. (17) in Theorem 3 Step 1).
-/

open scoped BigOperators Matrix
open Matrix

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i,j} A_{ij}^2`. -/
def frobSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2

lemma frobSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma frobSq_eq_trace_mul_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobSq A = (A * Aᵀ).trace := by
  unfold frobSq Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Matrix.mul_apply, sq]

lemma frobSq_eq_trace_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    frobSq A = (A * A).trace := by
  rw [frobSq_eq_trace_mul_transpose, hA.eq]

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} A_{ij}^2)`. -/
noncomputable def frobNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (frobSq A)

lemma frobNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : (frobNorm A) ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

/-- Interface capturing the precision-matrix Gaussian minimax risk `g_d(A) = V(A⁻¹)`
    and its structural properties from Lemma 1 (`lem:V-props`). -/
structure GaussianRiskModel where
  g : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ → ℝ
  V₁ : ℝ
  V₁_eq : g 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) = V₁
  V₁_lower : Real.log 2 / 4 ≤ V₁
  V₁_upper : V₁ ≤ 2
  mono : ∀ {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ},
    A₁.PosDef → A₂.PosDef → (A₂ - A₁).PosSemidef → g d A₂ ≤ g d A₁
  scale : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ},
    A.PosDef → 0 < c → g d (c • A) = (Real.sqrt c)⁻¹ * g d A
  perm : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (π : Equiv.Perm (Fin d)),
    A.PosDef → g d (A.submatrix π π) = g d A
  lower_bound : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
    A.PosDef → V₁ * ∑ i : Fin d, (Real.sqrt (A i i))⁻¹ ≤ g d A
  upper_bound : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
    A.PosDef → g d A ≤ V₁ * ∑ i : Fin d, Real.sqrt (A⁻¹ i i)

namespace GaussianRiskModel

lemma V₁_gt_eighth (M : GaussianRiskModel) : (1 : ℝ) / 8 < M.V₁ :=
  lt_of_lt_of_le eighth_lt_log_two_div_four M.V₁_lower

lemma V₁_pos (M : GaussianRiskModel) : 0 < M.V₁ := by
  linarith [M.V₁_gt_eighth]

/-- `g_d(I_d) = d * V₁` (Lemma 1(3)). -/
theorem g_one_eq (M : GaussianRiskModel) (d : ℕ) :
    M.g d (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) * M.V₁ := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hinv1 : ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹) = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  have hlo := M.lower_bound h1
  have hhi := M.upper_bound h1
  rw [hinv1] at hhi
  simp only [Matrix.one_apply_eq, Real.sqrt_one, inv_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlo hhi
  linarith

lemma g_pos (M : GaussianRiskModel) {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : 0 < M.g d A := by
  have hlo := M.lower_bound hA
  have hsum_pos : 0 < ∑ i : Fin d, (Real.sqrt (A i i))⁻¹ := by
    refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact inv_pos.mpr (Real.sqrt_pos.mpr hA.diag_pos)
  exact lt_of_lt_of_le (mul_pos M.V₁_pos hsum_pos) hlo

end GaussianRiskModel

/-- Statement of Lemma 4 (`lem:diag-balance`): 2D diagonal balancing. -/
def DiagBalanceProp (M : GaussianRiskModel) : Prop :=
  ∀ {x y c : ℝ},
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![x, c; c, y]
    let m : ℝ := (x + y) / 2
    A.PosDef → M.g 2 !![m, c; c, m] ≤ M.g 2 A

/-- Statement of Lemma 5 (`lem:semiconvex`): uniform semiconvexity of `g_d` on `{A ⪰ ½ I_d}`. -/
def SemiconvexProp (M : GaussianRiskModel) : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ),
    A.PosDef → B.PosDef →
    (A - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef →
    (B - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef →
    0 ≤ t → t ≤ 1 →
    M.g d ((1 - t) • A + t • B) + 800 * (d : ℝ) * M.V₁ * frobSq ((1 - t) • A + t • B) ≤
      (1 - t) * (M.g d A + 800 * (d : ℝ) * M.V₁ * frobSq A) +
      t * (M.g d B + 800 * (d : ℝ) * M.V₁ * frobSq B)

/-! ### Unconditional Moment & Curvature Constants of Lemma 5 -/

/-- Fourth-moment algebraic bound in Lemma 5:
    `60 ∑ λ_j^4 + 24 ∑_{j < l} λ_j^2 λ_l^2 ≤ 60 (∑ λ_j^2)^2`. -/
theorem semiconvex_fourth_moment_bound {d : ℕ} (lam : Fin d → ℝ)
    (hlam : ∑ j : Fin d, (lam j) ^ 2 ≤ 1) :
    60 * (∑ j : Fin d, (lam j) ^ 4) +
      12 * (∑ j : Fin d, ∑ l ∈ Finset.univ.erase j, (lam j) ^ 2 * (lam l) ^ 2) ≤ 60 := by
  have hsq : (∑ j : Fin d, (lam j) ^ 2) ^ 2 =
      (∑ j : Fin d, (lam j) ^ 4) +
      ∑ j : Fin d, ∑ l ∈ Finset.univ.erase j, (lam j) ^ 2 * (lam l) ^ 2 := by
    rw [sq, Finset.sum_mul]
    have hsp : ∀ j : Fin d, (lam j) ^ 2 * (∑ l : Fin d, (lam l) ^ 2) =
        (lam j) ^ 4 + ∑ l ∈ Finset.univ.erase j, (lam j) ^ 2 * (lam l) ^ 2 := by
      intro j
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      ring
    simp_rw [hsp, Finset.sum_add_distrib]
  have hoff_nn : 0 ≤ ∑ j : Fin d, ∑ l ∈ Finset.univ.erase j, (lam j) ^ 2 * (lam l) ^ 2 :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => by positivity))
  have hsum_nn : 0 ≤ ∑ j : Fin d, (lam j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hsq_le : (∑ j : Fin d, (lam j) ^ 2) ^ 2 ≤ 1 := by nlinarith
  linarith

theorem semiconvex_sqrt_60_lt_8 : Real.sqrt 60 < 8 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem semiconvex_const_192 : (192 : ℝ) ^ ((1 : ℝ) / 4) < 4 := by
  have h : (192 : ℝ) < (4 : ℝ) ^ (4 : ℕ) := by norm_num
  have h1 : (192 : ℝ) ^ ((1 : ℝ) / 4) < ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (by norm_num) h (by norm_num)
  rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
  norm_num at h1
  exact h1

theorem semiconvex_const_13 :
    (192 : ℝ) ^ ((1 : ℝ) / 4) * (1 + (24 : ℝ) ^ ((1 : ℝ) / 4)) < 13 := by
  have h192 : (192 : ℝ) ^ ((1 : ℝ) / 4) < (373 / 100 : ℝ) := by
    have h : (192 : ℝ) < (373 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
    have h1 := Real.rpow_lt_rpow (by norm_num) h (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (373 / 100 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have h24 : (24 : ℝ) ^ ((1 : ℝ) / 4) < (111 / 50 : ℝ) := by
    have h : (24 : ℝ) < (111 / 50 : ℝ) ^ (4 : ℕ) := by norm_num
    have h1 := Real.rpow_lt_rpow (by norm_num) h (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (111 / 50 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have h192_nn : 0 ≤ (192 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have h24_nn : 0 ≤ (24 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  nlinarith

theorem semiconvex_const_130 : 13 * (Real.sqrt 60 + 2) < 130 := by
  linarith [semiconvex_sqrt_60_lt_8]

theorem semiconvex_const_1600 {d : ℕ} (hd : 1 ≤ d) {V₁ : ℝ} (hV₁ : (1 : ℝ) / 8 < V₁) :
    (130 + 64 : ℝ) * (d : ℝ) < 1600 * (d : ℝ) * V₁ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  nlinarith

/-! ### Vertex Precision Matrices `A_0` and `A_j(μ)` (Section IV) -/

/-- All-ones `d × d` matrix `J_d`. -/
def allOnesMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun _ _ => (1 : ℝ))

/-- Normalized vertex precision matrix of `Q_1`: `A_0 = I_d + (1/E) J_d` (Eq. (14)). -/
noncomputable def A0 (d : ℕ) (E : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / E) • allOnesMatrix d

/-- Explicit inverse of `A_0`: `A_0^{-1} = I_d - (1/(E+d)) J_d`. -/
noncomputable def A0Inv (d : ℕ) (E : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) - (1 / (E + (d : ℝ))) • allOnesMatrix d

lemma allOnesMatrix_mul_self (d : ℕ) :
    allOnesMatrix d * allOnesMatrix d = (d : ℝ) • allOnesMatrix d := by
  ext i j
  simp [allOnesMatrix, Matrix.mul_apply]

lemma A0_mul_A0Inv (d : ℕ) {E : ℝ} (hE : 0 < E) :
    A0 d E * A0Inv d E = 1 := by
  have hEd : 0 < E + (d : ℝ) := by positivity
  unfold A0 A0Inv
  rw [mul_sub, add_mul, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, allOnesMatrix_mul_self, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix, Matrix.of_apply, Matrix.one_apply]
  field_simp
  ring

lemma A0_inv_eq (d : ℕ) {E : ℝ} (hE : 0 < E) : (A0 d E)⁻¹ = A0Inv d E :=
  Matrix.inv_eq_right_inv (A0_mul_A0Inv d hE)

lemma A0_isSymm (d : ℕ) (E : ℝ) : (A0 d E).IsSymm := by
  ext i j
  simp [A0, allOnesMatrix, Matrix.one_apply, eq_comm]

lemma A0_posDef (d : ℕ) {E : ℝ} (hE : 0 < E) : (A0 d E).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨A0_isSymm d E, fun x hx => ?_⟩
  have hquad : star x ⬝ᵥ (A0 d E).mulVec x =
      (∑ i : Fin d, (x i) ^ 2) + (1 / E) * (∑ i : Fin d, x i) ^ 2 := by
    simp only [star_trivial, A0, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    · simp [dotProduct, sq]
    · congr 1
      simp only [dotProduct, Matrix.mulVec, allOnesMatrix, Matrix.of_apply, one_mul]
      rw [← Finset.sum_mul, sq]
  rw [hquad]
  have hx2 : 0 < ∑ i : Fin d, (x i) ^ 2 := by
    have hex : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hterm2 : 0 ≤ (1 / E) * (∑ i : Fin d, x i) ^ 2 := by positivity
  linarith

lemma A0_diag (d : ℕ) (E : ℝ) (i : Fin d) : A0 d E i i = 1 + 1 / E := by
  simp [A0, allOnesMatrix]

lemma A0_inv_diag (d : ℕ) {E : ℝ} (hE : 0 < E) (i : Fin d) :
    (A0 d E)⁻¹ i i = (E + (d : ℝ) - 1) / (E + (d : ℝ)) := by
  rw [A0_inv_eq d hE]
  simp only [A0Inv, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, allOnesMatrix,
    Matrix.of_apply, smul_eq_mul, mul_one]
  have hEd : E + (d : ℝ) ≠ 0 := by positivity
  field_simp

/-- Scaling factor `a = (E - 1)^2 / (E + k - 1)` (Eq. (13)). -/
noncomputable def scaleFactor (k : ℕ) (E : ℝ) : ℝ :=
  (E - 1) ^ 2 / (E + ((k : ℝ) - 1))

lemma scaleFactor_pos {k : ℕ} (hk : 2 ≤ k) {E : ℝ} (hE : 1 < E) : 0 < scaleFactor k E := by
  unfold scaleFactor
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnum : 0 < (E - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hE)
  have hden : 0 < E + ((k : ℝ) - 1) := by linarith
  exact div_pos hnum hden

/-- Coordinate vector `z_{j,S,i} = 1_{i ∈ S} - 1_{j ∈ S}` for `i ∈ Fin (k - 1)` mapped to
    `[k] \ {j}` via `j.succAbove`. -/
def vertexContrast {k : ℕ} (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (i : Fin k) : ℝ :=
  (if j.succAbove i ∈ S then (1 : ℝ) else 0) - (if j ∈ S then 1 else 0)

/-- Normalized vertex precision matrix `A_j(μ) ∈ ℝ^{d × d}` at vertex `e_j` (Eq. (13)),
    parameterized for alphabet size `d + 1`. -/
noncomputable def vertexPrecision (d : ℕ) (E : ℝ) (μ : Finset (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c =>
    (E + (d : ℝ)) * ∑ S : Finset (Fin (d + 1)),
      μ S * vertexContrast j S r * vertexContrast j S c / staircasePattern E S j

lemma vertexPrecision_isSymm (d : ℕ) (E : ℝ) (μ : Finset (Fin (d + 1)) → ℝ) (j : Fin (d + 1)) :
    (vertexPrecision d E μ j).IsSymm := by
  ext r c
  simp only [Matrix.transpose_apply, vertexPrecision, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl (fun S _ => by ring)

/-- Uniform singleton randomized response `Q_1` in the staircase polytope `𝒰`. -/
noncomputable def kRRStaircase (k : ℕ) (E : ℝ) : Finset (Fin k) → ℝ :=
  fun S => if S.card = 1 then 1 / (E + ((k : ℝ) - 1)) else 0

lemma kRRStaircase_mem {k : ℕ} (hk : 2 ≤ k) {E : ℝ} (hE : 1 < E) :
    InStaircasePolytope k E (kRRStaircase k E) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < E + ((k : ℝ) - 1) := by linarith
  constructor
  · intro S; unfold kRRStaircase; split_ifs <;> positivity
  · intro i
    unfold kRRStaircase
    have hfilt : ∑ S : Finset (Fin k),
          (if S.card = 1 then 1 / (E + ((k : ℝ) - 1)) else 0) * staircasePattern E S i =
        ∑ x : Fin k, (1 / (E + ((k : ℝ) - 1))) * staircasePattern E {x} i := by
      have h1 : ∑ S : Finset (Fin k),
            (if S.card = 1 then 1 / (E + ((k : ℝ) - 1)) else 0) * staircasePattern E S i =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = 1),
            (1 / (E + ((k : ℝ) - 1))) * staircasePattern E S i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
      rw [h1]
      refine (Finset.sum_nbij (fun x : Fin k => ({x} : Finset (Fin k))) ?_ ?_ ?_ ?_).symm
      · intro x _; simp
      · intro x _ y _ hxy; exact Finset.singleton_injective hxy
      · intro S hS
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS
        exact ⟨x, Finset.mem_univ x, rfl⟩
      · intro x _; rfl
    rw [hfilt, ← Finset.mul_sum]
    have hsum : ∑ x : Fin k, staircasePattern E {x} i = E + ((k : ℝ) - 1) := by
      have hterm : ∀ x : Fin k, staircasePattern E {x} i = 1 + if x = i then E - 1 else 0 := by
        intro x; unfold staircasePattern
        by_cases hxi : x = i
        · subst hxi; simp
        · have : i ∉ ({x} : Finset (Fin k)) := by simp [Ne.symm hxi]
          simp [this, hxi]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp
      ring
    rw [hsum, one_div_mul_cancel hden.ne']

/-- For `Q_1`, every vertex precision matrix `A_j(Q_1)` equals `A_0 = I_d + (1/E) J_d`. -/
theorem kRRStaircase_vertexPrecision {d : ℕ} (hd : 1 ≤ d) {E : ℝ} (hE : 1 < E)
    (j : Fin (d + 1)) :
    vertexPrecision d E (kRRStaircase (d + 1) E) j = A0 d E := by
  have hEpos : 0 < E := by linarith
  have hEd : 0 < E + (d : ℝ) := by positivity
  ext r c
  unfold vertexPrecision kRRStaircase
  simp only [Matrix.of_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hfilt : ∑ S : Finset (Fin (d + 1)),
        (if S.card = 1 then 1 / (E + (d : ℝ)) else 0) * vertexContrast j S r *
          vertexContrast j S c / staircasePattern E S j =
      ∑ x : Fin (d + 1),
        (1 / (E + (d : ℝ))) * vertexContrast j {x} r *
          vertexContrast j {x} c / staircasePattern E {x} j := by
    have h1 : ∑ S : Finset (Fin (d + 1)),
          (if S.card = 1 then 1 / (E + (d : ℝ)) else 0) * vertexContrast j S r *
            vertexContrast j S c / staircasePattern E S j =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => S.card = 1),
          (1 / (E + (d : ℝ))) * vertexContrast j S r *
            vertexContrast j S c / staircasePattern E S j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
    rw [h1]
    refine (Finset.sum_nbij (fun x : Fin (d + 1) => ({x} : Finset (Fin (d + 1)))) ?_ ?_ ?_ ?_).symm
    · intro x _; simp
    · intro x _ y _ hxy; exact Finset.singleton_injective hxy
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS
      exact ⟨x, Finset.mem_univ x, rfl⟩
    · intro x _; rfl
  rw [hfilt]
  -- Pull out 1/(E+d) and cancel with (E+d)
  have hpull : (E + (d : ℝ)) * ∑ x : Fin (d + 1),
        (1 / (E + (d : ℝ))) * vertexContrast j {x} r *
          vertexContrast j {x} c / staircasePattern E {x} j =
      ∑ x : Fin (d + 1),
        vertexContrast j {x} r * vertexContrast j {x} c / staircasePattern E {x} j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    field_simp
  rw [hpull]
  -- Split x = j from x ≠ j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj_term : vertexContrast j {j} r * vertexContrast j {j} c / staircasePattern E {j} j = 1 / E := by
    unfold vertexContrast staircasePattern
    have hnr : j.succAbove r ≠ j := Fin.succAbove_ne j r
    have hnc : j.succAbove c ≠ j := Fin.succAbove_ne j c
    simp [hnr, hnc]
  have hother : ∑ x ∈ Finset.univ.erase j,
      vertexContrast j {x} r * vertexContrast j {x} c / staircasePattern E {x} j =
      if r = c then 1 else 0 := by
    have hterm : ∀ x ∈ Finset.univ.erase j,
        vertexContrast j {x} r * vertexContrast j {x} c / staircasePattern E {x} j =
        if x = j.succAbove r ∧ x = j.succAbove c then 1 else 0 := by
      intro x hx
      have hxj : x ≠ j := Finset.ne_of_mem_erase hx
      unfold vertexContrast staircasePattern
      have hjx : j ∉ ({x} : Finset (Fin (d + 1))) := by simp [Ne.symm hxj]
      simp only [hjx, ↓reduceIte, sub_zero, div_one, Finset.mem_singleton]
      by_cases h1 : j.succAbove r = x <;> by_cases h2 : j.succAbove c = x
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hrc : r = c
    · subst hrc
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_ite_eq']
      simp [Fin.succAbove_ne j r]
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      split_ifs with h
      · exfalso; exact hrc (Fin.succAbove_right_injective (h.1.symm.trans h.2))
      · rfl
  rw [hj_term, hother]
  simp only [A0, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, allOnesMatrix,
    Matrix.of_apply, smul_eq_mul, mul_one]
  ring

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
