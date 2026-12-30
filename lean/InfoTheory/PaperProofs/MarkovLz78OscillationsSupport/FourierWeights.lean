import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Infinite-Product Fourier Weights and Gamma Kernel Identity

Formalizes Section III.A and Appendix B of *Oscillations in LZ78 Redundancy for Markov Sources*:
- Matrix `ℓ∞` operator norm `matInfNorm`, entrywise power matrices `M_l = (p_{ij}^l)`,
  Neumann-series inverses `(I - M_l)⁻¹`, and the ordered infinite matrix products
  `U = ∏_{l≥2} (I - M_l)⁻¹` and `U⁻¹ = ∏_{l≥2} (I - M_l)` (reverse order), with uniform
  bounds depending only on `p_* = max p_{ij}` (hence uniform on compact sets).
- Positivity `w_j ≥ π_j > 0` for `w = π U`.
- Common Fourier weights `α_j = w_j (V_F)_j` and `β_{j,k} = w_j (V_G)_{j,k} / h` with
  `(V_F, V_G) = U⁻¹ (1, (P - I) P)`, proving the algebraic invariants
  `∑_j α_j = 1`, `∑_j β_{j,k} = 0`, and `∑_k β_{j,k} = 0`.
- Exact Fourier kernel `g(u) = Γ(1 - i u) / (i u (1 + i u))` and the reflection-formula
  modulus identity `‖g(u)‖² = π / (u (1 + u²) sinh(π u))` (`u ≠ 0`).
-/

noncomputable section

open Finset Filter Topology Matrix Complex
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

namespace PosMarkov

variable {s : ℕ} (M : PosMarkov s)

/-! ### 1. Matrix `ℓ∞` Operator Norm -/

/-- Row-sum (`ℓ∞` operator) norm `‖A‖_∞ = max_i ∑_j |A_{ij}|`. -/
def matInfNorm (A : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin s)).sup' M.univ_nonempty fun i => ∑ j, |A i j|

lemma matInfNorm_nonneg (A : Matrix (Fin s) (Fin s) ℝ) : 0 ≤ M.matInfNorm A := by
  have h0 : Fin s := ⟨0, M.s_pos⟩
  exact le_trans (Finset.sum_nonneg fun j _ => abs_nonneg (A h0 j))
    (Finset.le_sup' (f := fun i => ∑ j, |A i j|) (Finset.mem_univ h0))

lemma sum_abs_le_matInfNorm (A : Matrix (Fin s) (Fin s) ℝ) (i : Fin s) :
    ∑ j, |A i j| ≤ M.matInfNorm A :=
  Finset.le_sup' (f := fun i => ∑ j, |A i j|) (Finset.mem_univ i)

lemma abs_entry_le_matInfNorm (A : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) :
    |A i j| ≤ M.matInfNorm A :=
  (Finset.single_le_sum (f := fun k => |A i k|) (fun k _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (M.sum_abs_le_matInfNorm A i)

lemma matInfNorm_le_iff {A : Matrix (Fin s) (Fin s) ℝ} {c : ℝ} :
    M.matInfNorm A ≤ c ↔ ∀ i, ∑ j, |A i j| ≤ c := by
  simp [matInfNorm, Finset.sup'_le_iff]

lemma matInfNorm_one : M.matInfNorm 1 = 1 := by
  have hrow : ∀ i : Fin s, ∑ j : Fin s, |(1 : Matrix (Fin s) (Fin s) ℝ) i j| = 1 := by
    intro i
    simp [Matrix.one_apply, apply_ite abs]
  apply le_antisymm
  · rw [M.matInfNorm_le_iff]
    intro i; rw [hrow i]
  · have h0 : Fin s := ⟨0, M.s_pos⟩
    have hle := M.sum_abs_le_matInfNorm 1 h0
    rwa [hrow h0] at hle

lemma matInfNorm_add_le (A B : Matrix (Fin s) (Fin s) ℝ) :
    M.matInfNorm (A + B) ≤ M.matInfNorm A + M.matInfNorm B := by
  rw [M.matInfNorm_le_iff]
  intro i
  calc ∑ j, |A i j + B i j|
      ≤ ∑ j, (|A i j| + |B i j|) := Finset.sum_le_sum fun j _ => abs_add_le _ _
    _ = ∑ j, |A i j| + ∑ j, |B i j| := Finset.sum_add_distrib
    _ ≤ M.matInfNorm A + M.matInfNorm B :=
        add_le_add (M.sum_abs_le_matInfNorm A i) (M.sum_abs_le_matInfNorm B i)

lemma matInfNorm_sub_comm (A B : Matrix (Fin s) (Fin s) ℝ) :
    M.matInfNorm (A - B) = M.matInfNorm (B - A) := by
  unfold matInfNorm
  congr 1; ext i; exact Finset.sum_congr rfl fun j _ => abs_sub_comm (A i j) (B i j)

lemma matInfNorm_mul_le (A B : Matrix (Fin s) (Fin s) ℝ) :
    M.matInfNorm (A * B) ≤ M.matInfNorm A * M.matInfNorm B := by
  rw [M.matInfNorm_le_iff]
  intro i
  calc ∑ k, |(A * B) i k|
      = ∑ k, |∑ j, A i j * B j k| := rfl
    _ ≤ ∑ k, ∑ j, |A i j * B j k| := Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ∑ k, |A i j| * |B j k| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ j, |A i j| * ∑ k, |B j k| :=
        Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j, |A i j| * M.matInfNorm B :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (M.sum_abs_le_matInfNorm B j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * M.matInfNorm B := (Finset.sum_mul _ _ _).symm
    _ ≤ M.matInfNorm A * M.matInfNorm B :=
        mul_le_mul_of_nonneg_right (M.sum_abs_le_matInfNorm A i) (M.matInfNorm_nonneg B)

lemma matInfNorm_pow_le (A : Matrix (Fin s) (Fin s) ℝ) (k : ℕ) :
    M.matInfNorm (A ^ k) ≤ M.matInfNorm A ^ k := by
  induction k with
  | zero => simp [M.matInfNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (M.matInfNorm_mul_le (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (M.matInfNorm_nonneg A))

/-! ### 2. Entrywise Power Matrices `M_l = (p_{ij}^l)` and Neumann Inverses -/

/-- Entrywise `l`-th power matrix `M_l = (p_{ij}^l)`. -/
def entryPowMat (l : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => M.P i j ^ l

lemma entryPowMat_nonneg (l : ℕ) (i j : Fin s) : 0 ≤ M.entryPowMat l i j :=
  pow_nonneg (le_of_lt (M.pos i j)) l

lemma matInfNorm_entryPowMat_le {l : ℕ} (hl : 1 ≤ l) :
    M.matInfNorm (M.entryPowMat l) ≤ M.pMax ^ (l - 1) := by
  rw [M.matInfNorm_le_iff]
  intro i
  calc ∑ j, |M.P i j ^ l|
      = ∑ j, M.P i j ^ l := Finset.sum_congr rfl fun j _ =>
          abs_of_nonneg (pow_nonneg (le_of_lt (M.pos i j)) l)
    _ = ∑ j, M.P i j * M.P i j ^ (l - 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have : l = (l - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
    _ ≤ ∑ j, M.P i j * M.pMax ^ (l - 1) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_of_lt (M.pos i j)) (M.le_pMax i j) (l - 1))
          (le_of_lt (M.pos i j))
    _ = (∑ j, M.P i j) * M.pMax ^ (l - 1) := (Finset.sum_mul _ _ _).symm
    _ = M.pMax ^ (l - 1) := by rw [M.row_sum i, one_mul]

/-- Neumann series `(I - A)⁻¹ = ∑_{k=0}^∞ A^k`. -/
def neumannInv (A : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => ∑' k : ℕ, (A ^ k) i j

lemma summable_pow_entry {A : Matrix (Fin s) (Fin s) ℝ} (hA : M.matInfNorm A < 1) (i j : Fin s) :
    Summable (fun k : ℕ => (A ^ k) i j) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => M.matInfNorm A ^ k)
    (summable_geometric_of_lt_one (M.matInfNorm_nonneg A) hA) fun k => ?_
  rw [Real.norm_eq_abs]
  exact (M.abs_entry_le_matInfNorm (A ^ k) i j).trans (M.matInfNorm_pow_le A k)

lemma one_sub_mul_neumannInv {A : Matrix (Fin s) (Fin s) ℝ} (hA : M.matInfNorm A < 1) :
    (1 - A) * neumannInv A = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hterm : ∑ k, A i k * neumannInv A k j = ∑' n : ℕ, (A ^ (n + 1)) i j := by
    calc ∑ k, A i k * ∑' n : ℕ, (A ^ n) k j
        = ∑ k, ∑' n : ℕ, A i k * (A ^ n) k j :=
          Finset.sum_congr rfl fun k _ => (tsum_mul_left).symm
      _ = ∑' n : ℕ, ∑ k, A i k * (A ^ n) k j :=
          (Summable.tsum_finsetSum fun k _ => (M.summable_pow_entry hA k j).mul_left (A i k)).symm
      _ = ∑' n : ℕ, (A ^ (n + 1)) i j := by
          congr 1; ext n; rw [pow_succ']; rfl
  rw [hterm]
  have hsplit := (M.summable_pow_entry hA i j).tsum_eq_zero_add
  simp only [pow_zero, Matrix.one_apply] at hsplit
  have htsum : neumannInv A i j = ∑' n : ℕ, (A ^ n) i j := rfl
  rw [htsum, hsplit]
  ring

lemma neumannInv_mul_one_sub {A : Matrix (Fin s) (Fin s) ℝ} (hA : M.matInfNorm A < 1) :
    neumannInv A * (1 - A) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ∑ k, neumannInv A i k * A k j = ∑' n : ℕ, (A ^ (n + 1)) i j := by
    calc ∑ k, (∑' n : ℕ, (A ^ n) i k) * A k j
        = ∑ k, ∑' n : ℕ, (A ^ n) i k * A k j :=
          Finset.sum_congr rfl fun k _ => (tsum_mul_right).symm
      _ = ∑' n : ℕ, ∑ k, (A ^ n) i k * A k j :=
          (Summable.tsum_finsetSum fun k _ => (M.summable_pow_entry hA i k).mul_right (A k j)).symm
      _ = ∑' n : ℕ, (A ^ (n + 1)) i j := by
          congr 1
  rw [hterm]
  have hsplit := (M.summable_pow_entry hA i j).tsum_eq_zero_add
  simp only [pow_zero, Matrix.one_apply] at hsplit
  have htsum : neumannInv A i j = ∑' n : ℕ, (A ^ n) i j := rfl
  rw [htsum, hsplit]
  ring

lemma matInfNorm_neumannInv_sub_one_le {A : Matrix (Fin s) (Fin s) ℝ} (hA : M.matInfNorm A < 1) :
    M.matInfNorm (neumannInv A - 1) ≤ M.matInfNorm A / (1 - M.matInfNorm A) := by
  rw [M.matInfNorm_le_iff]
  intro i
  have hshift : ∀ j, (neumannInv A - 1) i j = ∑' k : ℕ, (A ^ (k + 1)) i j := by
    intro j
    have hsplit := (M.summable_pow_entry hA i j).tsum_eq_zero_add
    simp only [pow_zero] at hsplit
    change (∑' k : ℕ, (A ^ k) i j) - (1 : Matrix (Fin s) (Fin s) ℝ) i j = _
    linarith
  have hsum_abs : ∀ j, |(neumannInv A - 1) i j| ≤ ∑' k : ℕ, |(A ^ (k + 1)) i j| := by
    intro j
    rw [hshift j]
    have hsumm : Summable (fun k : ℕ => (A ^ (k + 1)) i j) :=
      (M.summable_pow_entry hA i j).comp_injective Nat.succ_injective
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm.norm
  have hsumm_norm : ∀ j, Summable (fun k : ℕ => |(A ^ (k + 1)) i j|) := fun j =>
    ((M.summable_pow_entry hA i j).comp_injective Nat.succ_injective).abs
  have hsumm_fin : Summable (fun k : ℕ => ∑ j, |(A ^ (k + 1)) i j|) := by
    have hfin : ∀ t : Finset (Fin s), Summable (fun k : ℕ => ∑ j ∈ t, |(A ^ (k + 1)) i j|) := by
      intro t; induction t using Finset.induction_on with
      | empty => simpa using summable_zero
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hsumm_norm a).add ih
    exact hfin Finset.univ
  calc ∑ j, |(neumannInv A - 1) i j|
      ≤ ∑ j, ∑' k : ℕ, |(A ^ (k + 1)) i j| := Finset.sum_le_sum fun j _ => hsum_abs j
    _ = ∑' k : ℕ, ∑ j, |(A ^ (k + 1)) i j| := (Summable.tsum_finsetSum fun j _ => hsumm_norm j).symm
    _ ≤ ∑' k : ℕ, M.matInfNorm A ^ (k + 1) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsumm_fin
          ((summable_geometric_of_lt_one (M.matInfNorm_nonneg A) hA).comp_injective Nat.succ_injective)
        exact (M.sum_abs_le_matInfNorm (A ^ (k + 1)) i).trans (M.matInfNorm_pow_le A (k + 1))
    _ = M.matInfNorm A * ∑' k : ℕ, M.matInfNorm A ^ k := by
        simp_rw [pow_succ', tsum_mul_left]
    _ = M.matInfNorm A / (1 - M.matInfNorm A) := by
        rw [tsum_geometric_of_lt_one (M.matInfNorm_nonneg A) hA, div_eq_mul_inv]

lemma matInfNorm_neumannInv_le {A : Matrix (Fin s) (Fin s) ℝ} (hA : M.matInfNorm A < 1) :
    M.matInfNorm (neumannInv A) ≤ 1 / (1 - M.matInfNorm A) := by
  have h1 : neumannInv A = 1 + (neumannInv A - 1) := by abel
  rw [h1]
  have hle : M.matInfNorm (1 + (neumannInv A - 1)) ≤
      M.matInfNorm 1 + M.matInfNorm (neumannInv A - 1) := M.matInfNorm_add_le 1 (neumannInv A - 1)
  have hsub := M.matInfNorm_neumannInv_sub_one_le hA
  rw [M.matInfNorm_one] at hle
  have hpos : 0 < 1 - M.matInfNorm A := sub_pos.mpr hA
  have heq : 1 + M.matInfNorm A / (1 - M.matInfNorm A) = 1 / (1 - M.matInfNorm A) := by
    field_simp; ring
  linarith

lemma pow_nonneg_of_nonneg {A : Matrix (Fin s) (Fin s) ℝ} (hnn : ∀ i j, 0 ≤ A i j) :
    ∀ k i j, 0 ≤ (A ^ k) i j := by
  intro k; induction k with
  | zero =>
    intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hnn l j)

lemma neumannInv_nonneg {A : Matrix (Fin s) (Fin s) ℝ} (hA : M.matInfNorm A < 1)
    (hnn : ∀ i j, 0 ≤ A i j) (i j : Fin s) :
    0 ≤ neumannInv A i j :=
  tsum_nonneg fun k => pow_nonneg_of_nonneg hnn k i j

lemma one_le_neumannInv_diag {A : Matrix (Fin s) (Fin s) ℝ} (hA : M.matInfNorm A < 1)
    (hnn : ∀ i j, 0 ≤ A i j) (i : Fin s) :
    1 ≤ neumannInv A i i := by
  have hsplit := (M.summable_pow_entry hA i i).tsum_eq_zero_add
  simp only [pow_zero, Matrix.one_apply, ↓reduceIte] at hsplit
  have hrest : 0 ≤ ∑' k : ℕ, (A ^ (k + 1)) i i :=
    tsum_nonneg fun k => pow_nonneg_of_nonneg hnn (k + 1) i i
  have htsum : neumannInv A i i = ∑' k : ℕ, (A ^ k) i i := rfl
  rw [htsum, hsplit]
  linarith

/-! ### 3. Ordered Infinite Matrix Products `U = ∏_{l≥2} (I - M_l)⁻¹` and `U⁻¹` -/

/-- Partial ordered product `U_N = ∏_{l=2}^{N+1} (I - M_l)⁻¹` (increasing left-to-right). -/
def prodUPartial (M : PosMarkov s) : ℕ → Matrix (Fin s) (Fin s) ℝ
  | 0 => 1
  | N + 1 => prodUPartial M N * neumannInv (M.entryPowMat (N + 2))

/-- Partial reverse ordered product `U_N⁻¹ = ∏_{l=N+1}^{2} (I - M_l)`. -/
def prodUInvPartial (M : PosMarkov s) : ℕ → Matrix (Fin s) (Fin s) ℝ
  | 0 => 1
  | N + 1 => (1 - M.entryPowMat (N + 2)) * prodUInvPartial M N

lemma matInfNorm_entryPowMat_lt_one (k : ℕ) :
    M.matInfNorm (M.entryPowMat (k + 2)) < 1 := by
  have hle := M.matInfNorm_entryPowMat_le (l := k + 2) (by omega)
  have hlt : M.pMax ^ (k + 1) < 1 := pow_lt_one₀ (le_of_lt M.pMax_pos) M.pMax_lt_one (by omega)
  exact lt_of_le_of_lt hle hlt

lemma prodUPartial_mul_inv (N : ℕ) :
    M.prodUPartial N * M.prodUInvPartial N = 1 := by
  induction N with
  | zero => simp [prodUPartial, prodUInvPartial]
  | succ N ih =>
    simp only [prodUPartial, prodUInvPartial]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (neumannInv _),
      M.neumannInv_mul_one_sub (M.matInfNorm_entryPowMat_lt_one N), Matrix.one_mul, ih]

lemma prodUInvPartial_mul (N : ℕ) :
    M.prodUInvPartial N * M.prodUPartial N = 1 := by
  induction N with
  | zero => simp [prodUPartial, prodUInvPartial]
  | succ N ih =>
    simp only [prodUPartial, prodUInvPartial]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.prodUInvPartial N), ih, Matrix.one_mul,
      M.one_sub_mul_neumannInv (M.matInfNorm_entryPowMat_lt_one N)]

lemma prodUPartial_nonneg (N : ℕ) (i j : Fin s) : 0 ≤ M.prodUPartial N i j := by
  induction N generalizing i j with
  | zero =>
    change 0 ≤ (1 : Matrix (Fin s) (Fin s) ℝ) i j
    simp only [Matrix.one_apply]; split_ifs <;> norm_num
  | succ N ih =>
    change 0 ≤ (M.prodUPartial N * neumannInv (M.entryPowMat (N + 2))) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k)
      (M.neumannInv_nonneg (M.matInfNorm_entryPowMat_lt_one N) (M.entryPowMat_nonneg (N + 2)) k j)

lemma one_le_prodUPartial_diag (N : ℕ) (i : Fin s) : 1 ≤ M.prodUPartial N i i := by
  induction N with
  | zero => simp [prodUPartial]
  | succ N ih =>
    change 1 ≤ (M.prodUPartial N * neumannInv (M.entryPowMat (N + 2))) i i
    have hterm : M.prodUPartial N i i * neumannInv (M.entryPowMat (N + 2)) i i ≤
        (M.prodUPartial N * neumannInv (M.entryPowMat (N + 2))) i i :=
      Finset.single_le_sum (f := fun k => M.prodUPartial N i k * neumannInv (M.entryPowMat (N + 2)) k i)
        (fun k _ => mul_nonneg (M.prodUPartial_nonneg N i k)
          (M.neumannInv_nonneg (M.matInfNorm_entryPowMat_lt_one N) (M.entryPowMat_nonneg (N + 2)) k i))
        (Finset.mem_univ i)
    have hdiag := M.one_le_neumannInv_diag (M.matInfNorm_entryPowMat_lt_one N)
      (M.entryPowMat_nonneg (N + 2)) i
    have h1 : 1 ≤ M.prodUPartial N i i * neumannInv (M.entryPowMat (N + 2)) i i :=
      one_le_mul_of_one_le_of_one_le ih hdiag
    exact h1.trans hterm

/-- Uniform norm bound on `prodUPartial N` depending only on `pMax`. -/
lemma matInfNorm_prodUPartial_le (N : ℕ) :
    M.matInfNorm (M.prodUPartial N) ≤ Real.exp (M.pMax / (1 - M.pMax) ^ 2) := by
  have hstep : ∀ k : ℕ, M.matInfNorm (neumannInv (M.entryPowMat (k + 2))) ≤
      Real.exp (M.pMax ^ (k + 1) / (1 - M.pMax)) := by
    intro k
    have hnorm : M.matInfNorm (M.entryPowMat (k + 2)) ≤ M.pMax ^ (k + 1) := by
      simpa using M.matInfNorm_entryPowMat_le (l := k + 2) (by omega)
    have hlt := M.matInfNorm_entryPowMat_lt_one k
    have h1 := M.matInfNorm_neumannInv_le hlt
    have hp1 : 0 < 1 - M.pMax := sub_pos.mpr M.pMax_lt_one
    have hp2 : 0 < 1 - M.pMax ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ (le_of_lt M.pMax_pos) M.pMax_lt_one (by omega))
    have hpow_le : M.pMax ^ (k + 1) ≤ M.pMax := by
      have : M.pMax ^ (k + 1) = M.pMax * M.pMax ^ k := pow_succ' _ _
      rw [this]
      exact mul_le_of_le_one_right (le_of_lt M.pMax_pos) (pow_le_one₀ (le_of_lt M.pMax_pos) (le_of_lt M.pMax_lt_one))
    have hden : 1 - M.pMax ≤ 1 - M.matInfNorm (M.entryPowMat (k + 2)) := by linarith
    have hinv : 1 / (1 - M.matInfNorm (M.entryPowMat (k + 2))) ≤
        1 + M.pMax ^ (k + 1) / (1 - M.pMax) := by
      have hpos : 0 < 1 - M.matInfNorm (M.entryPowMat (k + 2)) := sub_pos.mpr hlt
      rw [div_le_iff₀ hpos]
      have : M.matInfNorm (M.entryPowMat (k + 2)) ≤ M.pMax ^ (k + 1) := by simpa using hnorm
      have hmul : (1 - M.pMax) * (1 - M.matInfNorm (M.entryPowMat (k + 2))) ≤
          (1 - M.pMax + M.pMax ^ (k + 1)) * (1 - M.matInfNorm (M.entryPowMat (k + 2))) := by
        nlinarith [pow_nonneg (le_of_lt M.pMax_pos) (k + 1)]
      have hkey : 1 - M.pMax ≤ (1 - M.pMax + M.pMax ^ (k + 1)) * (1 - M.matInfNorm (M.entryPowMat (k + 2))) := by
        nlinarith [M.matInfNorm_nonneg (M.entryPowMat (k + 2)), M.pMax_pos, M.pMax_lt_one]
      have hrhs : 1 + M.pMax ^ (k + 1) / (1 - M.pMax) = (1 - M.pMax + M.pMax ^ (k + 1)) / (1 - M.pMax) := by
        field_simp
      rw [hrhs, div_mul_eq_mul_div, one_le_div hp1]
      exact hkey
    exact h1.trans (hinv.trans (by linarith [Real.add_one_le_exp (M.pMax ^ (k + 1) / (1 - M.pMax))]))
  have hprod : M.matInfNorm (M.prodUPartial N) ≤
      Real.exp (∑ k ∈ Finset.range N, M.pMax ^ (k + 1) / (1 - M.pMax)) := by
    induction N with
    | zero => simp [prodUPartial, M.matInfNorm_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, Real.exp_add]
      exact (M.matInfNorm_mul_le _ _).trans
        (mul_le_mul ih (hstep N) (M.matInfNorm_nonneg _) (Real.exp_nonneg _))
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hp1 : 0 < 1 - M.pMax := sub_pos.mpr M.pMax_lt_one
  rw [← Finset.sum_div]
  have hgeom : ∑ k ∈ Finset.range N, M.pMax ^ (k + 1) ≤ M.pMax / (1 - M.pMax) := by
    have hsum : ∑ k ∈ Finset.range N, M.pMax ^ (k + 1) = M.pMax * ∑ k ∈ Finset.range N, M.pMax ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_succ' _ _
    rw [hsum, geom_sum_eq M.pMax_lt_one.ne]
    have hnum : (M.pMax ^ N - 1) / (M.pMax - 1) = (1 - M.pMax ^ N) / (1 - M.pMax) := by
      have hne : M.pMax - 1 ≠ 0 := sub_ne_zero.mpr M.pMax_lt_one.ne
      have hne' : 1 - M.pMax ≠ 0 := hp1.ne'
      field_simp; ring
    rw [hnum, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hp1)
    nlinarith [M.pMax_pos, pow_nonneg (le_of_lt M.pMax_pos) N]
  calc (∑ k ∈ Finset.range N, M.pMax ^ (k + 1)) / (1 - M.pMax)
      ≤ (M.pMax / (1 - M.pMax)) / (1 - M.pMax) := div_le_div_of_nonneg_right hgeom (le_of_lt hp1)
    _ = M.pMax / (1 - M.pMax) ^ 2 := by rw [div_div, sq]

/-- Uniform norm bound on `prodUInvPartial N` depending only on `pMax`. -/
lemma matInfNorm_prodUInvPartial_le (N : ℕ) :
    M.matInfNorm (M.prodUInvPartial N) ≤ Real.exp (M.pMax / (1 - M.pMax)) := by
  have hstep : ∀ k : ℕ, M.matInfNorm (1 - M.entryPowMat (k + 2)) ≤ Real.exp (M.pMax ^ (k + 1)) := by
    intro k
    have hsub : 1 - M.entryPowMat (k + 2) = 1 + (-M.entryPowMat (k + 2)) := sub_eq_add_neg _ _
    have hneg : M.matInfNorm (-M.entryPowMat (k + 2)) = M.matInfNorm (M.entryPowMat (k + 2)) := by
      unfold matInfNorm; congr 1; ext i; exact Finset.sum_congr rfl fun j _ => abs_neg _
    have h1 : M.matInfNorm (1 - M.entryPowMat (k + 2)) ≤ 1 + M.pMax ^ (k + 1) := by
      rw [hsub]
      have hadd := M.matInfNorm_add_le 1 (-M.entryPowMat (k + 2))
      rw [M.matInfNorm_one, hneg] at hadd
      have hnorm : M.matInfNorm (M.entryPowMat (k + 2)) ≤ M.pMax ^ (k + 1) := by
        simpa using M.matInfNorm_entryPowMat_le (l := k + 2) (by omega)
      linarith
    exact h1.trans (by linarith [Real.add_one_le_exp (M.pMax ^ (k + 1))])
  have hprod : M.matInfNorm (M.prodUInvPartial N) ≤
      Real.exp (∑ k ∈ Finset.range N, M.pMax ^ (k + 1)) := by
    induction N with
    | zero => simp [prodUInvPartial, M.matInfNorm_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, Real.exp_add, mul_comm (Real.exp _)]
      exact (M.matInfNorm_mul_le _ _).trans
        (mul_le_mul (hstep N) ih (M.matInfNorm_nonneg _) (Real.exp_nonneg _))
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hp1 : 0 < 1 - M.pMax := sub_pos.mpr M.pMax_lt_one
  have hsum : ∑ k ∈ Finset.range N, M.pMax ^ (k + 1) = M.pMax * ∑ k ∈ Finset.range N, M.pMax ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_succ' _ _
  rw [hsum, geom_sum_eq M.pMax_lt_one.ne]
  have hnum : (M.pMax ^ N - 1) / (M.pMax - 1) = (1 - M.pMax ^ N) / (1 - M.pMax) := by
    have hne : M.pMax - 1 ≠ 0 := sub_ne_zero.mpr M.pMax_lt_one.ne
    have hne' : 1 - M.pMax ≠ 0 := hp1.ne'
    field_simp; ring
  rw [hnum, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hp1)
  nlinarith [M.pMax_pos, pow_nonneg (le_of_lt M.pMax_pos) N]

lemma cauchySeq_prodUPartial (i j : Fin s) :
    CauchySeq (fun N => M.prodUPartial N i j) := by
  let C := Real.exp (M.pMax / (1 - M.pMax) ^ 2) * (M.pMax / (1 - M.pMax))
  refine cauchySeq_of_le_geometric M.pMax C M.pMax_lt_one fun N => ?_
  rw [Real.dist_eq, abs_sub_comm]
  have hdiff : M.prodUPartial (N + 1) - M.prodUPartial N =
      M.prodUPartial N * (neumannInv (M.entryPowMat (N + 2)) - 1) := by
    change M.prodUPartial N * neumannInv (M.entryPowMat (N + 2)) - M.prodUPartial N = _
    rw [mul_sub, Matrix.mul_one]
  have h1 : |M.prodUPartial (N + 1) i j - M.prodUPartial N i j| ≤
      M.matInfNorm (M.prodUPartial (N + 1) - M.prodUPartial N) :=
    M.abs_entry_le_matInfNorm _ i j
  have h2 : M.matInfNorm (neumannInv (M.entryPowMat (N + 2)) - 1) ≤
      M.pMax ^ (N + 1) / (1 - M.pMax) := by
    have hlt := M.matInfNorm_entryPowMat_lt_one N
    have hle := M.matInfNorm_neumannInv_sub_one_le hlt
    have hnorm : M.matInfNorm (M.entryPowMat (N + 2)) ≤ M.pMax ^ (N + 1) := by
      simpa using M.matInfNorm_entryPowMat_le (l := N + 2) (by omega)
    have hp1 : 0 < 1 - M.pMax := sub_pos.mpr M.pMax_lt_one
    have hpow_le : M.pMax ^ (N + 1) ≤ M.pMax := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (le_of_lt M.pMax_pos)
        (pow_le_one₀ (le_of_lt M.pMax_pos) (le_of_lt M.pMax_lt_one))
    have hden : 1 - M.pMax ≤ 1 - M.matInfNorm (M.entryPowMat (N + 2)) := by linarith
    refine hle.trans ?_
    calc M.matInfNorm (M.entryPowMat (N + 2)) / (1 - M.matInfNorm (M.entryPowMat (N + 2)))
        ≤ M.pMax ^ (N + 1) / (1 - M.matInfNorm (M.entryPowMat (N + 2))) :=
          div_le_div_of_nonneg_right hnorm (sub_nonneg.mpr (le_of_lt hlt))
      _ ≤ M.pMax ^ (N + 1) / (1 - M.pMax) :=
          div_le_div_of_nonneg_left (pow_nonneg (le_of_lt M.pMax_pos) _) hp1 hden
  rw [hdiff] at h1
  calc |M.prodUPartial (N + 1) i j - M.prodUPartial N i j|
      ≤ M.matInfNorm (M.prodUPartial N) * M.matInfNorm (neumannInv (M.entryPowMat (N + 2)) - 1) :=
        h1.trans (M.matInfNorm_mul_le _ _)
    _ ≤ Real.exp (M.pMax / (1 - M.pMax) ^ 2) * (M.pMax ^ (N + 1) / (1 - M.pMax)) :=
        mul_le_mul (M.matInfNorm_prodUPartial_le N) h2 (M.matInfNorm_nonneg _) (Real.exp_nonneg _)
    _ = C * M.pMax ^ N := by simp only [C, pow_succ']; ring

lemma cauchySeq_prodUInvPartial (i j : Fin s) :
    CauchySeq (fun N => M.prodUInvPartial N i j) := by
  let C := Real.exp (M.pMax / (1 - M.pMax)) * M.pMax
  refine cauchySeq_of_le_geometric M.pMax C M.pMax_lt_one fun N => ?_
  rw [Real.dist_eq, abs_sub_comm]
  have hdiff : M.prodUInvPartial (N + 1) - M.prodUInvPartial N =
      (-M.entryPowMat (N + 2)) * M.prodUInvPartial N := by
    change (1 - M.entryPowMat (N + 2)) * M.prodUInvPartial N - M.prodUInvPartial N = _
    rw [sub_mul, Matrix.one_mul, sub_sub_cancel_left, neg_mul]
  have h1 : |M.prodUInvPartial (N + 1) i j - M.prodUInvPartial N i j| ≤
      M.matInfNorm (M.prodUInvPartial (N + 1) - M.prodUInvPartial N) :=
    M.abs_entry_le_matInfNorm _ i j
  have hneg : M.matInfNorm (-M.entryPowMat (N + 2)) = M.matInfNorm (M.entryPowMat (N + 2)) := by
    unfold matInfNorm; congr 1; ext a; exact Finset.sum_congr rfl fun b _ => abs_neg _
  rw [hdiff] at h1
  calc |M.prodUInvPartial (N + 1) i j - M.prodUInvPartial N i j|
      ≤ M.matInfNorm (-M.entryPowMat (N + 2)) * M.matInfNorm (M.prodUInvPartial N) :=
        h1.trans (M.matInfNorm_mul_le _ _)
    _ ≤ M.pMax ^ (N + 1) * Real.exp (M.pMax / (1 - M.pMax)) := by
        rw [hneg]
        exact mul_le_mul (by simpa using M.matInfNorm_entryPowMat_le (l := N + 2) (by omega))
          (M.matInfNorm_prodUInvPartial_le N) (M.matInfNorm_nonneg _)
          (pow_nonneg (le_of_lt M.pMax_pos) _)
    _ = C * M.pMax ^ N := by simp only [C, pow_succ']; ring

/-- Infinite ordered product `U = ∏_{l=2}^∞ (I - M_l)⁻¹`. -/
def prodU : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => Classical.choose (cauchySeq_tendsto_of_complete (M.cauchySeq_prodUPartial i j))

/-- Inverse infinite ordered product `U⁻¹ = ∏_{l=2}^∞ (I - M_l)` (reverse order). -/
def prodUInv : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => Classical.choose (cauchySeq_tendsto_of_complete (M.cauchySeq_prodUInvPartial i j))

lemma tendsto_prodUPartial (i j : Fin s) :
    Tendsto (fun N => M.prodUPartial N i j) atTop (𝓝 (M.prodU i j)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (M.cauchySeq_prodUPartial i j))

lemma tendsto_prodUInvPartial (i j : Fin s) :
    Tendsto (fun N => M.prodUInvPartial N i j) atTop (𝓝 (M.prodUInv i j)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (M.cauchySeq_prodUInvPartial i j))

lemma prodU_mul_prodUInv : M.prodU * M.prodUInv = 1 := by
  ext i j
  have h1 : Tendsto (fun N => (M.prodUPartial N * M.prodUInvPartial N) i j) atTop
      (𝓝 ((M.prodU * M.prodUInv) i j)) := by
    simp only [Matrix.mul_apply]
    exact tendsto_sum_finset fun k _ => (M.tendsto_prodUPartial i k).mul (M.tendsto_prodUInvPartial k j)
  have h2 : (fun N => (M.prodUPartial N * M.prodUInvPartial N) i j) =
      fun _ => (1 : Matrix (Fin s) (Fin s) ℝ) i j := by
    ext N; rw [M.prodUPartial_mul_inv]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma prodUInv_mul_prodU : M.prodUInv * M.prodU = 1 := by
  ext i j
  have h1 : Tendsto (fun N => (M.prodUInvPartial N * M.prodUPartial N) i j) atTop
      (𝓝 ((M.prodUInv * M.prodU) i j)) := by
    simp only [Matrix.mul_apply]
    exact tendsto_sum_finset fun k _ => (M.tendsto_prodUInvPartial i k).mul (M.tendsto_prodUPartial k j)
  have h2 : (fun N => (M.prodUInvPartial N * M.prodUPartial N) i j) =
      fun _ => (1 : Matrix (Fin s) (Fin s) ℝ) i j := by
    ext N; rw [M.prodUInvPartial_mul]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma prodU_nonneg (i j : Fin s) : 0 ≤ M.prodU i j :=
  ge_of_tendsto (M.tendsto_prodUPartial i j) (Eventually.of_forall fun N => M.prodUPartial_nonneg N i j)

lemma one_le_prodU_diag (i : Fin s) : 1 ≤ M.prodU i i :=
  ge_of_tendsto (M.tendsto_prodUPartial i i) (Eventually.of_forall fun N => M.one_le_prodUPartial_diag N i)

lemma matInfNorm_prodU_le : M.matInfNorm M.prodU ≤ Real.exp (M.pMax / (1 - M.pMax) ^ 2) := by
  rw [M.matInfNorm_le_iff]
  intro i
  have hlim : Tendsto (fun N => ∑ j, |M.prodUPartial N i j|) atTop (𝓝 (∑ j, |M.prodU i j|)) :=
    tendsto_sum_finset fun j _ => (M.tendsto_prodUPartial i j).abs
  exact le_of_tendsto hlim (Eventually.of_forall fun N =>
    (M.sum_abs_le_matInfNorm (M.prodUPartial N) i).trans (M.matInfNorm_prodUPartial_le N))

lemma matInfNorm_prodUInv_le : M.matInfNorm M.prodUInv ≤ Real.exp (M.pMax / (1 - M.pMax)) := by
  rw [M.matInfNorm_le_iff]
  intro i
  have hlim : Tendsto (fun N => ∑ j, |M.prodUInvPartial N i j|) atTop (𝓝 (∑ j, |M.prodUInv i j|)) :=
    tendsto_sum_finset fun j _ => (M.tendsto_prodUInvPartial i j).abs
  exact le_of_tendsto hlim (Eventually.of_forall fun N =>
    (M.sum_abs_le_matInfNorm (M.prodUInvPartial N) i).trans (M.matInfNorm_prodUInvPartial_le N))

/-! ### 4. Common Fourier Weights `w`, `V_F`, `V_G`, `α`, `β` and Sum Invariants -/

/-- Transition matrix as a `Matrix (Fin s) (Fin s) ℝ`. -/
def matP : Matrix (Fin s) (Fin s) ℝ := Matrix.of M.P

/-- Positive row vector `w = π U`. -/
def weightW (j : Fin s) : ℝ := ∑ i, M.pi i * M.prodU i j

lemma pi_le_weightW (j : Fin s) : M.pi j ≤ M.weightW j := by
  have hterm : M.pi j * M.prodU j j ≤ ∑ i, M.pi i * M.prodU i j :=
    Finset.single_le_sum (f := fun i => M.pi i * M.prodU i j)
      (fun i _ => mul_nonneg (le_of_lt (M.pi_pos i)) (M.prodU_nonneg i j))
      (Finset.mem_univ j)
  have h1 : M.pi j ≤ M.pi j * M.prodU j j :=
    le_mul_of_one_le_right (le_of_lt (M.pi_pos j)) (M.one_le_prodU_diag j)
  exact h1.trans hterm

lemma weightW_pos (j : Fin s) : 0 < M.weightW j :=
  lt_of_lt_of_le (M.pi_pos j) (M.pi_le_weightW j)

/-- Column vector `V_F = U⁻¹ 1`. -/
def vecVF (i : Fin s) : ℝ := ∑ j, M.prodUInv i j

/-- Matrix `V_G = U⁻¹ (P - I) P`. -/
def matVG : Matrix (Fin s) (Fin s) ℝ := M.prodUInv * ((M.matP - 1) * M.matP)

/-- Scalar Fourier depth weights `α_j = w_j (V_F)_j`. -/
def alphaWeight (j : Fin s) : ℝ := M.weightW j * M.vecVF j

/-- Vector Fourier mark weights `β_{j,k} = w_j (V_G)_{j,k} / h`. -/
def betaWeight (j k : Fin s) : ℝ := M.weightW j * M.matVG j k / M.entropyRate

/-- Exact invariant: `∑_j α_j = 1`. -/
theorem sum_alphaWeight : ∑ j, M.alphaWeight j = 1 := by
  unfold alphaWeight weightW vecVF
  calc ∑ j, (∑ i, M.pi i * M.prodU i j) * ∑ l, M.prodUInv j l
      = ∑ j, ∑ i, ∑ l, M.pi i * M.prodU i j * M.prodUInv j l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ l, ∑ j, M.pi i * (M.prodU i j * M.prodUInv j l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, M.pi i * ∑ l, (M.prodU * M.prodUInv) i l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]; rfl
    _ = ∑ i, M.pi i * ∑ l, (1 : Matrix (Fin s) (Fin s) ℝ) i l := by rw [M.prodU_mul_prodUInv]
    _ = ∑ i, M.pi i := by simp [Matrix.one_apply]
    _ = 1 := M.pi_isProbVec.2

/-- Exact invariant: `∑_j β_{j,k} = 0` for every mark coordinate `k`. -/
theorem sum_betaWeight (k : Fin s) : ∑ j, M.betaWeight j k = 0 := by
  unfold betaWeight weightW matVG
  rw [← Finset.sum_div]
  have hnum : ∑ j, (∑ i, M.pi i * M.prodU i j) * (M.prodUInv * ((M.matP - 1) * M.matP)) j k = 0 := by
    let Q := (M.matP - 1) * M.matP
    calc ∑ j, (∑ i, M.pi i * M.prodU i j) * (M.prodUInv * Q) j k
        = ∑ j, ∑ i, M.pi i * M.prodU i j * (M.prodUInv * Q) j k :=
          Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i, ∑ j, M.pi i * (M.prodU i j * (M.prodUInv * Q) j k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, M.pi i * (M.prodU * (M.prodUInv * Q)) i k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; rfl
      _ = ∑ i, M.pi i * Q i k := by
          rw [← Matrix.mul_assoc, M.prodU_mul_prodUInv, Matrix.one_mul]
      _ = ∑ l, (∑ i, M.pi i * (M.matP - 1) i l) * M.matP l k := by
          simp only [Q, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          have hpi : ∑ i, M.pi i * (M.matP - 1) i l = 0 := by
            simp only [Matrix.sub_apply, Matrix.one_apply, matP, Matrix.of_apply, mul_sub,
              Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            have := congrFun M.pi_stationary l
            unfold vecMul at this
            linarith
          rw [hpi, zero_mul]
  rw [hnum, zero_div]

/-- Exact row-sum invariant: `∑_k β_{j,k} = 0` for every state `j`. -/
theorem sum_betaWeight_row (j : Fin s) : ∑ k, M.betaWeight j k = 0 := by
  unfold betaWeight matVG
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hrow : ∑ k, (M.prodUInv * ((M.matP - 1) * M.matP)) j k = 0 := by
    let Q := (M.matP - 1) * M.matP
    have hP1 : ∀ i, ∑ k, Q i k = 0 := by
      intro i
      simp only [Q, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have h1 : ∀ l, ∑ k, (M.matP - 1) i l * M.matP l k = (M.matP - 1) i l := by
        intro l; rw [← Finset.mul_sum]; simp [matP, M.row_sum l]
      simp_rw [h1]
      simp [Matrix.sub_apply, Matrix.one_apply, matP, M.row_sum i]
    change ∑ k, (M.prodUInv * Q) j k = 0
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, hP1 i, mul_zero]
  rw [hrow, mul_zero, zero_div]

/-! ### 5. Exact Fourier Kernel `g(u)` and Reflection-Formula Modulus Identity -/

/-- Exact Mellin--Fourier kernel `g(u) = Γ(1 - i u) / (i u (1 + i u))`. -/
def fourierKernel (u : ℝ) : ℂ :=
  Complex.Gamma (1 - Complex.I * (u : ℂ)) /
    (Complex.I * (u : ℂ) * (1 + Complex.I * (u : ℂ)))

/-- Exact modulus-squared identity (Section IV):
`‖g(u)‖² = π / (u (1 + u²) sinh(π u))` for `u ∈ ℝ \ {0}`. -/
theorem norm_sq_fourierKernel {u : ℝ} (hu : u ≠ 0) :
    ‖fourierKernel u‖ ^ 2 = Real.pi / (u * (1 + u ^ 2) * Real.sinh (Real.pi * u)) := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hiu : Complex.I * (u : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero huC
  have h1iu : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  -- Step 1: `‖Γ(1 - i u)‖² = π u / sinh(π u)` via Euler reflection and conjugation.
  have hconj : starRingEnd ℂ (Complex.Gamma (1 - Complex.I * (u : ℂ))) =
      Complex.Gamma (1 + Complex.I * (u : ℂ)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [sub_eq_add_neg]
  have hgamma_sq : ((‖Complex.Gamma (1 - Complex.I * (u : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma (1 - Complex.I * (u : ℂ)) * Complex.Gamma (1 + Complex.I * (u : ℂ)) := by
    rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrefl : Complex.Gamma (Complex.I * (u : ℂ)) * Complex.Gamma (1 - Complex.I * (u : ℂ)) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (Complex.I * (u : ℂ))) :=
    Complex.Gamma_mul_Gamma_one_sub (Complex.I * (u : ℂ))
  have hrec : Complex.Gamma (1 + Complex.I * (u : ℂ)) =
      (Complex.I * (u : ℂ)) * Complex.Gamma (Complex.I * (u : ℂ)) := by
    rw [add_comm]
    exact Complex.Gamma_add_one (Complex.I * (u : ℂ)) hiu
  have hsin : Complex.sin ((Real.pi : ℂ) * (Complex.I * (u : ℂ))) =
      Complex.I * (Real.sinh (Real.pi * u) : ℂ) := by
    have h1 : (Real.pi : ℂ) * (Complex.I * (u : ℂ)) = ((Real.pi * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.sin_mul_I, Complex.ofReal_sinh, mul_comm]
  have hsinh_pos : ∀ x : ℝ, 0 < x → 0 < Real.sinh x := fun x hx => by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]
  have hsinh_neg : ∀ x : ℝ, x < 0 → Real.sinh x < 0 := fun x hx => by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : x < -x)]
  have hsinh_ne : Real.sinh (Real.pi * u) ≠ 0 := by
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · exact (hsinh_neg _ (mul_neg_of_pos_of_neg Real.pi_pos hneg)).ne
    · exact (hsinh_pos _ (mul_pos Real.pi_pos hpos)).ne'
  have hgamma_val : ‖Complex.Gamma (1 - Complex.I * (u : ℂ))‖ ^ 2 =
      Real.pi * u / Real.sinh (Real.pi * u) := by
    have hC : ((‖Complex.Gamma (1 - Complex.I * (u : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ((Real.pi * u / Real.sinh (Real.pi * u) : ℝ) : ℂ) := by
      rw [hgamma_sq, hrec]
      calc Complex.Gamma (1 - Complex.I * (u : ℂ)) *
              (Complex.I * (u : ℂ) * Complex.Gamma (Complex.I * (u : ℂ)))
          = Complex.I * (u : ℂ) *
              (Complex.Gamma (Complex.I * (u : ℂ)) * Complex.Gamma (1 - Complex.I * (u : ℂ))) := by ring
        _ = Complex.I * (u : ℂ) * ((Real.pi : ℂ) / (Complex.I * (Real.sinh (Real.pi * u) : ℂ))) := by
            rw [hrefl, hsin]
        _ = ((Real.pi * u / Real.sinh (Real.pi * u) : ℝ) : ℂ) := by
            push_cast
            have hsinhC : (Real.sinh (Real.pi * u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh_ne
            field_simp [Complex.I_ne_zero, hsinhC]
    exact Complex.ofReal_injective hC
  -- Step 2: `‖i u (1 + i u)‖² = u² (1 + u²)`.
  have hden_val : ‖Complex.I * (u : ℂ) * (1 + Complex.I * (u : ℂ))‖ ^ 2 = u ^ 2 * (1 + u ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h1 : ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [h1]
  -- Step 3: combine.
  unfold fourierKernel
  rw [norm_div, div_pow, hgamma_val, hden_val]
  field_simp [hu, hsinh_ne]

lemma fourierKernel_ne_zero {u : ℝ} (hu : u ≠ 0) : fourierKernel u ≠ 0 := by
  intro h0
  have hsq := norm_sq_fourierKernel hu
  rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
  have hsinh_pos : ∀ x : ℝ, 0 < x → 0 < Real.sinh x := fun x hx => by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]
  have hsinh_neg : ∀ x : ℝ, x < 0 → Real.sinh x < 0 := fun x hx => by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : x < -x)]
  have hpos : 0 < Real.pi / (u * (1 + u ^ 2) * Real.sinh (Real.pi * u)) := by
    have hprod : 0 < u * Real.sinh (Real.pi * u) := by
      rcases lt_or_gt_of_ne hu with hneg | hpos
      · exact mul_pos_of_neg_of_neg hneg (hsinh_neg _ (mul_neg_of_pos_of_neg Real.pi_pos hneg))
      · exact mul_pos hpos (hsinh_pos _ (mul_pos Real.pi_pos hpos))
    have hden : 0 < u * (1 + u ^ 2) * Real.sinh (Real.pi * u) := by
      have : u * (1 + u ^ 2) * Real.sinh (Real.pi * u) = (u * Real.sinh (Real.pi * u)) * (1 + u ^ 2) := by ring
      rw [this]
      exact mul_pos hprod (by positivity)
    exact div_pos Real.pi_pos hden
  linarith

/-! ### 6. Fourier Coefficients of `(h A_i, T_i)` (Equation (6)) -/

/-- The `k`-th Fourier coefficient (`k ≠ 0`) of `h A_i` in the lattice case with span `d`. -/
def fourierCoeffDepth (d : ℝ) (k : ℤ) (i : Fin s) : ℂ :=
  let ω := 2 * Real.pi / d
  fourierKernel ((k : ℝ) * ω) *
    ∑ j : Fin s, Complex.exp (Complex.I * ((k : ℝ) * ω) * (M.potential i - M.potential j)) *
      (M.alphaWeight j : ℂ)

/-- The `k`-th Fourier coefficient (`k ≠ 0`) of `(T_i)_l` in the lattice case with span `d`. -/
def fourierCoeffMark (d : ℝ) (k : ℤ) (i l : Fin s) : ℂ :=
  let ω := 2 * Real.pi / d
  fourierKernel ((k : ℝ) * ω) *
    ∑ j : Fin s, Complex.exp (Complex.I * ((k : ℝ) * ω) * (M.potential i - M.potential j)) *
      (M.betaWeight j l : ℂ)

end PosMarkov
end InfoTheory.PaperProofs.MarkovLz78Oscillations
