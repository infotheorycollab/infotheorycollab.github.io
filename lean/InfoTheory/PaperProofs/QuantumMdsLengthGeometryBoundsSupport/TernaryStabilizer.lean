import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.SpreadsCompletion
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.TernaryOvoids
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.PaleyTensor
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.MooreTangents
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.RainsShadowRigidity
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.CommutingBounds

/-!
# Section IV (Part 3): Self-Contained Proof of the Ternary Stabilizer Conjecture

Formalizes Theorem 3 (`thm:q3`) of `paper/quantum-mds-length-geometry-bounds/main.tex`:
- **No `[[11, 3, 5]]_3` ternary stabilizer code (`q3_d5_n11_stabilizer_impossible`)**:
  Dualizing a `[[11, 3, 5]]_3` stabilizer code yields 11 planes `W_0, ..., W_{10} ≤ 𝔽₃⁸`
  (represented by `2 × 8` matrices `B_i` over `𝔽₃`, every 4 direct, satisfying the
  trace-symplectic self-orthogonality condition `∑_{i=0}^{10} B_iᵀ J₂ B_i = 0`).
  Forming the totally symmetric 4-tensor `c(a, b, x, y) = det([B_a; B_b; B_x; B_y]) ∈ {±1}`:
  for every pair `{a, b}`, projecting modulo `W_a ⊕ W_b` yields 9 pairwise-disjoint planes
  in `𝔽₃⁴` whose Pl\"ucker vectors sum to `0` in `𝔽₃⁶`; completing via `deficiency1_completion_unique`
  yields a 10-point ovoid of `Q⁺(5, 3)`, `ohall_no_weight9_dependence` rules out `Ohall`,
  `q53_ovoid_classification` + `oreg_nine_subset_unique_dep_and_paley` + `paley9_self_complementary`
  force every 2-link `c(a, b, ·, ·)` to be isomorphic to `P(9)`, contradicting
  `eleven_vertex_paley_obstruction`.
- **Theorem 3 (`ternary_stabilizer_qmds_length_le_10`)**:
  Combining `d = 3` (Huber--Grassl `n ≤ 10`), `d = 4` (`commuting_length_bound_odd_q`),
  `d = 5` (`q3_d5_n11_stabilizer_impossible`), and `d ≥ 6` (`q3_shadow_exclusions_for_thm3`),
  every `[[n, n - 2d + 2, d]]_3` ternary stabilizer QMDS code with `d ≥ 3` satisfies `n ≤ 10`.
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

open scoped BigOperators Matrix Classical

/-! ### Part 1: Pl\"ucker Coordinates and `4 × 4` Block Determinants over `𝔽₃` -/

/-- Pl\"ucker vector `(p₀₁, p₂₃, p₀₂, p₁₃, p₀₃, p₁₂) ∈ 𝔽₃⁶` of a `2 × 4` matrix over `𝔽₃`. -/
def plucker4 (R : Matrix (Fin 2) (Fin 4) F3) : V6 :=
  ![R 0 0 * R 1 1 - R 1 0 * R 0 1,
    R 0 2 * R 1 3 - R 1 2 * R 0 3,
    R 0 0 * R 1 2 - R 1 0 * R 0 2,
    R 0 1 * R 1 3 - R 1 1 * R 0 3,
    R 0 0 * R 1 3 - R 1 0 * R 0 3,
    R 0 1 * R 1 2 - R 1 1 * R 0 2]

/-- Bilinear form associated to the Klein quadric `QKlein`. -/
def BKlein (u v : V6) : F3 :=
  QKlein (u + v) - QKlein u - QKlein v

/-- Stacking two `2 × 4` matrices into a `4 × 4` matrix. -/
def stack2 (R₁ R₂ : Matrix (Fin 2) (Fin 4) F3) : Matrix (Fin 4) (Fin 4) F3 :=
  Matrix.of fun i j =>
    if h : i.1 < 2 then R₁ ⟨i.1, h⟩ j else R₂ ⟨i.1 - 2, by omega⟩ j

lemma plucker4_isotropic (R : Matrix (Fin 2) (Fin 4) F3) : QKlein (plucker4 R) = 0 := by
  simp only [QKlein, plucker4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma det_stack2_eq_BKlein (R₁ R₂ : Matrix (Fin 2) (Fin 4) F3) :
    (stack2 R₁ R₂).det = BKlein (plucker4 R₁) (plucker4 R₂) := by
  have h3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h02 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h12 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3,
    stack2, BKlein, QKlein, plucker4, Matrix.of_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.castSucc_zero, Fin.castSucc_one, hc2,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, h3v,
    Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, ↓reduceIte, ↓reduceDIte, Nat.lt_irrefl, h3, h02, h12]
  ring

private lemma stack2_row0 (R₁ R₂ : Matrix (Fin 2) (Fin 4) F3) : stack2 R₁ R₂ 0 = R₁ 0 := by ext j; rfl
private lemma stack2_row1 (R₁ R₂ : Matrix (Fin 2) (Fin 4) F3) : stack2 R₁ R₂ 1 = R₁ 1 := by ext j; rfl
private lemma stack2_row2 (R₁ R₂ : Matrix (Fin 2) (Fin 4) F3) : stack2 R₁ R₂ 2 = R₂ 0 := by ext j; rfl
private lemma stack2_row3 (R₁ R₂ : Matrix (Fin 2) (Fin 4) F3) : stack2 R₁ R₂ 3 = R₂ 1 := by ext j; rfl

lemma B6_diagToKlein_symm (u v : V6) :
    B6 (diagToKlein.symm u) (diagToKlein.symm v) = BKlein u v := by
  rw [B6_eq_polar, ← klein_to_diag_isometry, ← klein_to_diag_isometry, ← klein_to_diag_isometry,
    map_add, diagToKlein.apply_symm_apply, diagToKlein.apply_symm_apply]
  rfl

lemma Q6_diagToKlein_symm (u : V6) :
    Q6 (diagToKlein.symm u) = QKlein u := by
  rw [← klein_to_diag_isometry, diagToKlein.apply_symm_apply]

/-- Symplectic matrix product `(Rᵀ * J₂ * R)_{p, q} = R 0 p * R 1 q - R 1 p * R 0 q`. -/
lemma symp_entry_eq (R : Matrix (Fin 2) (Fin 4) F3) (p q : Fin 4) :
    (Rᵀ * J2 F3 * R) p q = R 0 p * R 1 q - R 1 p * R 0 q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, J2, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- If `∑ k ∈ S, (R k)ᵀ * J₂ * R k = 0`, then `∑ k ∈ S, plucker4 (R k) = 0`. -/
lemma sum_plucker4_eq_zero_of_symp_sum_zero {ι : Type*} (S : Finset ι)
    (R : ι → Matrix (Fin 2) (Fin 4) F3)
    (hsum : ∑ k ∈ S, (R k)ᵀ * J2 F3 * R k = 0) :
    ∑ k ∈ S, plucker4 (R k) = 0 := by
  have hentry : ∀ p q : Fin 4, ∑ k ∈ S, (R k 0 p * R k 1 q - R k 1 p * R k 0 q) = 0 := by
    intro p q
    have h0 := congr_fun (congr_fun hsum p) q
    simp only [Matrix.sum_apply, Matrix.zero_apply] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun k _ => (symp_entry_eq (R k) p q).symm
  ext i
  simp only [Finset.sum_apply, Pi.zero_apply, plucker4]
  fin_cases i
  · simpa using hentry 0 1
  · simpa using hentry 2 3
  · simpa using hentry 0 2
  · simpa using hentry 1 3
  · simpa using hentry 0 3
  · simpa using hentry 1 2

/-- Row space of a `2 × 4` matrix over `𝔽₃` as a submodule of `Fin 4 → F3`. -/
def rowSpace2 (R : Matrix (Fin 2) (Fin 4) F3) : Submodule F3 (Fin 4 → F3) :=
  Submodule.span F3 {R 0, R 1}

/-- If `det(stack2 R₁ R₂) ≠ 0`, then both `rowSpace2 R₁` and `rowSpace2 R₂` have finrank 2
and are disjoint. -/
lemma rowSpace2_finrank_and_disjoint {R₁ R₂ : Matrix (Fin 2) (Fin 4) F3}
    (hdet : (stack2 R₁ R₂).det ≠ 0) :
    Module.finrank F3 (rowSpace2 R₁) = 2 ∧
    Module.finrank F3 (rowSpace2 R₂) = 2 ∧
    rowSpace2 R₁ ⊓ rowSpace2 R₂ = ⊥ := by
  have hli : LinearIndependent F3 (fun i : Fin 4 => stack2 R₁ R₂ i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hli1 : LinearIndependent F3 (fun i : Fin 2 => R₁ i) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    let g4 : Fin 4 → F3 := ![g 0, g 1, 0, 0]
    have hg4 : ∑ j : Fin 4, g4 j • stack2 R₁ R₂ j = 0 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, g4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, stack2_row0, stack2_row1]
      simpa [Fin.sum_univ_two] using hg
    have := hli g4 hg4 ⟨i.1, by omega⟩
    fin_cases i <;> simpa [g4] using this
  have hli2 : LinearIndependent F3 (fun i : Fin 2 => R₂ i) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    let g4 : Fin 4 → F3 := ![0, 0, g 0, g 1]
    have h3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    have hg4 : ∑ j : Fin 4, g4 j • stack2 R₁ R₂ j = 0 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add, g4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3, stack2_row2, stack2_row3]
      simpa [Fin.sum_univ_two] using hg
    have := hli g4 hg4 ⟨i.1 + 2, by omega⟩
    fin_cases i <;> simpa [g4] using this
  have hspan1 : rowSpace2 R₁ = Submodule.span F3 (Set.range (fun i : Fin 2 => R₁ i)) := by
    simp only [rowSpace2]; congr 1; ext v; simp [Fin.exists_fin_two, eq_comm]
  have hspan2 : rowSpace2 R₂ = Submodule.span F3 (Set.range (fun i : Fin 2 => R₂ i)) := by
    simp only [rowSpace2]; congr 1; ext v; simp [Fin.exists_fin_two, eq_comm]
  have hdim1 : Module.finrank F3 (rowSpace2 R₁) = 2 := by
    rw [hspan1, finrank_span_eq_card hli1, Fintype.card_fin]
  have hdim2 : Module.finrank F3 (rowSpace2 R₂) = 2 := by
    rw [hspan2, finrank_span_eq_card hli2, Fintype.card_fin]
  have hdisj : rowSpace2 R₁ ⊓ rowSpace2 R₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    have hv1' : v ∈ Submodule.span F3 (Set.range (fun i : Fin 2 => R₁ i)) := hspan1 ▸ hv1
    have hv2' : v ∈ Submodule.span F3 (Set.range (fun i : Fin 2 => R₂ i)) := hspan2 ▸ hv2
    rw [Submodule.mem_span_range_iff_exists_fun] at hv1' hv2'
    obtain ⟨c1, hc1⟩ := hv1'
    obtain ⟨c2, hc2⟩ := hv2'
    rw [Fintype.linearIndependent_iff] at hli
    let g4 : Fin 4 → F3 := ![c1 0, c1 1, -c2 0, -c2 1]
    have h3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    have hg4 : ∑ j : Fin 4, g4 j • stack2 R₁ R₂ j = 0 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, g4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3,
        stack2_row0, stack2_row1, stack2_row2, stack2_row3]
      rw [Fin.sum_univ_two] at hc1 hc2
      calc c1 0 • R₁ 0 + (c1 1 • R₁ 1 + (-(c2 0 • R₂ 0) + -(c2 1 • R₂ 1)))
          = (c1 0 • R₁ 0 + c1 1 • R₁ 1) - (c2 0 • R₂ 0 + c2 1 • R₂ 1) := by abel
        _ = v - v := by rw [hc1, hc2]
        _ = 0 := sub_self v
    have hc10 : c1 0 = 0 := by simpa [g4] using hli g4 hg4 0
    have hc11 : c1 1 = 0 := by simpa [g4] using hli g4 hg4 1
    rw [Submodule.mem_bot, ← hc1, Fin.sum_univ_two, hc10, hc11, zero_smul, zero_smul, add_zero]
  exact ⟨hdim1, hdim2, hdisj⟩

/-- Converse: if `R₁, R₂` have linearly independent rows spanning disjoint 2-spaces,
then `det(stack2 R₁ R₂) ≠ 0`. -/
lemma det_stack2_ne_zero_of_disjoint {R₁ R₂ : Matrix (Fin 2) (Fin 4) F3}
    (hdim1 : Module.finrank F3 (rowSpace2 R₁) = 2)
    (hdim2 : Module.finrank F3 (rowSpace2 R₂) = 2)
    (hdisj : rowSpace2 R₁ ⊓ rowSpace2 R₂ = ⊥) :
    (stack2 R₁ R₂).det ≠ 0 := by
  have hspan1 : rowSpace2 R₁ = Submodule.span F3 (Set.range (fun i : Fin 2 => R₁ i)) := by
    simp only [rowSpace2]; congr 1; ext v; simp [Fin.exists_fin_two, eq_comm]
  have hspan2 : rowSpace2 R₂ = Submodule.span F3 (Set.range (fun i : Fin 2 => R₂ i)) := by
    simp only [rowSpace2]; congr 1; ext v; simp [Fin.exists_fin_two, eq_comm]
  have hli1' : LinearIndependent F3 (fun i : Fin 2 => R₁ i) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hspan1, hdim1]
    simp
  have hli2' : LinearIndependent F3 (fun i : Fin 2 => R₂ i) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hspan2, hdim2]
    simp
  have hli : LinearIndependent F3 (fun i : Fin 4 => stack2 R₁ R₂ i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    have h1 : g 0 • R₁ 0 + g 1 • R₁ 1 = -(g 2 • R₂ 0 + g 3 • R₂ 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3,
        stack2_row0, stack2_row1, stack2_row2, stack2_row3] at hg
      have : (g 0 • R₁ 0 + g 1 • R₁ 1) + (g 2 • R₂ 0 + g 3 • R₂ 1) = 0 := by
        simpa [add_assoc] using hg
      exact eq_neg_of_add_eq_zero_left this
    have hmem1 : g 0 • R₁ 0 + g 1 • R₁ 1 ∈ rowSpace2 R₁ :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hmem2 : g 0 • R₁ 0 + g 1 • R₁ 1 ∈ rowSpace2 R₂ := by
      rw [h1]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have hbot : g 0 • R₁ 0 + g 1 • R₁ 1 = 0 := by
      have : g 0 • R₁ 0 + g 1 • R₁ 1 ∈ rowSpace2 R₁ ⊓ rowSpace2 R₂ := ⟨hmem1, hmem2⟩
      rw [hdisj, Submodule.mem_bot] at this; exact this
    have hbot2 : g 2 • R₂ 0 + g 3 • R₂ 1 = 0 := by
      rw [hbot] at h1; exact neg_eq_zero.mp h1.symm
    rw [Fintype.linearIndependent_iff] at hli1' hli2'
    have hg01 := fun i : Fin 2 => hli1' (fun j => g ⟨j.1, by omega⟩) (by simpa [Fin.sum_univ_two] using hbot) i
    have hg23 := fun i : Fin 2 => hli2' (fun j => g ⟨j.1 + 2, by omega⟩) (by simpa [Fin.sum_univ_two] using hbot2) i
    intro i; fin_cases i
    · exact hg01 0
    · exact hg01 1
    · exact hg23 0
    · exact hg23 1
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)).ne_zero

/-! ### Part 2: Stacking Four `2 × 8` Blocks and Total Symmetry -/

/-- Stacking four `2 × 8` matrices into an `8 × 8` matrix. -/
def stack4 (A B C D : Matrix (Fin 2) (Fin 8) F3) : Matrix (Fin 8) (Fin 8) F3 :=
  Matrix.of fun i j =>
    if h0 : i.1 < 2 then A ⟨i.1, h0⟩ j
    else if h1 : i.1 < 4 then B ⟨i.1 - 2, by omega⟩ j
    else if h2 : i.1 < 6 then C ⟨i.1 - 4, by omega⟩ j
    else D ⟨i.1 - 6, by omega⟩ j

lemma stack4_mul (A B C D : Matrix (Fin 2) (Fin 8) F3) (M : Matrix (Fin 8) (Fin 8) F3) :
    stack4 A B C D * M = stack4 (A * M) (B * M) (C * M) (D * M) := by
  ext i j
  fin_cases i <;> simp [stack4, Matrix.mul_apply]

/-- Any permutation of the four `2 × 8` blocks preserves `det (stack4 ...)`. -/
lemma det_stack4_perm (f : Fin 4 → Matrix (Fin 2) (Fin 8) F3) (π : Equiv.Perm (Fin 4)) :
    (stack4 (f (π 0)) (f (π 1)) (f (π 2)) (f (π 3))).det =
    (stack4 (f 0) (f 1) (f 2) (f 3)).det := by
  let σ : Equiv.Perm (Fin 8) :=
    { toFun := fun i => ⟨2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
        have := (π ⟨i.1 / 2, by omega⟩).2; omega⟩
      invFun := fun i => ⟨2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
        have := (π.symm ⟨i.1 / 2, by omega⟩).2; omega⟩
      left_inv := fun i => by
        ext; dsimp only
        have hi := i.2
        have hdiv : (2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 = (π ⟨i.1 / 2, by omega⟩).1 := by omega
        have hmod : (2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2 = i.1 % 2 := by omega
        have hfin : (⟨(2 * (π ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2, by omega⟩ : Fin 4) = π ⟨i.1 / 2, by omega⟩ :=
          Fin.ext hdiv
        rw [hfin, π.symm_apply_apply, hmod]; dsimp; omega
      right_inv := fun i => by
        ext; dsimp only
        have hi := i.2
        have hdiv : (2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 = (π.symm ⟨i.1 / 2, by omega⟩).1 := by omega
        have hmod : (2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2 = i.1 % 2 := by omega
        have hfin : (⟨(2 * (π.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2, by omega⟩ : Fin 4) = π.symm ⟨i.1 / 2, by omega⟩ :=
          Fin.ext hdiv
        rw [hfin, π.apply_symm_apply, hmod]; dsimp; omega }
  -- σ is always an even permutation because it acts identically on the two copies of Fin 4!
  have hsign : Equiv.Perm.sign σ = 1 := by
    let e8 : Fin 8 ≃ Fin 4 × Fin 2 :=
      { toFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
        invFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun p => by ext <;> dsimp <;> omega }
    have hconj : σ = (Equiv.permCongr e8.symm) (Equiv.prodCongr π (Equiv.refl (Fin 2))) := by
      ext i; simp [σ, e8, Equiv.permCongr_apply, Equiv.prodCongr_apply]
    rw [hconj, Equiv.Perm.sign_permCongr]
    -- prodCongr π 1 = (prodCongr π 1 on copy 0) * (prodCongr π 1 on copy 1) has sign (sign π)^2 = 1!
    let copy0 : Equiv.Perm (Fin 4 × Fin 2) :=
      { toFun := fun p => if p.2 = 0 then (π p.1, 0) else p
        invFun := fun p => if p.2 = 0 then (π.symm p.1, 0) else p
        left_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp
        right_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp }
    let copy1 : Equiv.Perm (Fin 4 × Fin 2) :=
      { toFun := fun p => if p.2 = 1 then (π p.1, 1) else p
        invFun := fun p => if p.2 = 1 then (π.symm p.1, 1) else p
        left_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp
        right_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp }
    have hprod : Equiv.prodCongr π (Equiv.refl (Fin 2)) = copy0 * copy1 := by
      ext ⟨a, b⟩ <;> fin_cases b <;> simp [copy0, copy1]
    let swapBit : Equiv.Perm (Fin 4 × Fin 2) := Equiv.prodCongr (Equiv.refl (Fin 4)) (Equiv.swap 0 1)
    have hconj01 : copy1 = Equiv.permCongr swapBit copy0 := by
      ext ⟨a, b⟩ <;> fin_cases b <;> simp [copy0, copy1, swapBit, Equiv.permCongr_apply]
    rw [hprod, map_mul, hconj01, Equiv.Perm.sign_permCongr, Int.units_mul_self]
  have hsub : stack4 (f (π 0)) (f (π 1)) (f (π 2)) (f (π 3)) =
      (stack4 (f 0) (f 1) (f 2) (f 3)).submatrix σ id := by
    ext i j
    have hrow : ∀ (g : Fin 4 → Matrix (Fin 2) (Fin 8) F3) (r : Fin 8),
        stack4 (g 0) (g 1) (g 2) (g 3) r j = g ⟨r.1 / 2, by omega⟩ ⟨r.1 % 2, by omega⟩ j := by
      intro g r; fin_cases r <;> rfl
    rw [Matrix.submatrix_apply, id_eq, hrow (fun k => f (π k)) i, hrow f (σ i)]
    congr 1
    · congr 1; ext; dsimp [σ]; have := (π ⟨i.1 / 2, by omega⟩).2; omega
    · ext; dsimp [σ]; omega
  rw [hsub, Matrix.det_permute, hsign]
  simp

/-- Block-triangular `8 × 8` determinant: if the top 4 rows are `[I₄ | 0]`, then the
determinant equals the determinant of the lower-right `4 × 4` block. -/
lemma det_block_upper_id4 (R₁ R₂ : Matrix (Fin 2) (Fin 4) F3)
    (L₁ L₂ : Matrix (Fin 2) (Fin 4) F3) :
    let I0 : Matrix (Fin 2) (Fin 8) F3 := Matrix.of fun i j => if j.1 = i.1 then 1 else 0
    let I1 : Matrix (Fin 2) (Fin 8) F3 := Matrix.of fun i j => if j.1 = i.1 + 2 then 1 else 0
    let B2 : Matrix (Fin 2) (Fin 8) F3 := Matrix.of fun i j =>
      if h : j.1 < 4 then L₁ i ⟨j.1, h⟩ else R₁ i ⟨j.1 - 4, by omega⟩
    let B3 : Matrix (Fin 2) (Fin 8) F3 := Matrix.of fun i j =>
      if h : j.1 < 4 then L₂ i ⟨j.1, h⟩ else R₂ i ⟨j.1 - 4, by omega⟩
    (stack4 I0 I1 B2 B3).det = (stack2 R₁ R₂).det := by
  intro I0 I1 B2 B3
  let e : Fin 8 ≃ Fin 4 ⊕ Fin 4 :=
    { toFun := fun i => if h : i.1 < 4 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 4, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => ⟨i.1 + 4, by omega⟩
      left_inv := fun i => by by_cases h : i.1 < 4 <;> simp [h] <;> ext <;> dsimp <;> omega
      right_inv := fun s => by
        rcases s with i | i
        · simp [i.2]
        · simp [show ¬(i.1 + 4 < 4) by omega] }
  rw [← Matrix.det_reindex_self e (stack4 I0 I1 B2 B3)]
  have hblk : Matrix.reindex e e (stack4 I0 I1 B2 B3) =
      Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) F3) 0 (stack2 L₁ L₂) (stack2 R₁ R₂) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · fin_cases i <;> fin_cases j <;> simp [e, stack4, I0, I1, Matrix.one_apply]
    · fin_cases i <;> fin_cases j <;> simp [e, stack4, I0, I1]
    · fin_cases i <;> fin_cases j <;> simp [e, stack4, B2, B3, stack2]
    · fin_cases i <;> fin_cases j <;> simp [e, stack4, B2, B3, stack2]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-! ### Part 3: Nonexistence of a `[[11, 3, 5]]_3` Ternary Stabilizer Code -/

/-- Dual `[[11, 3, 5]]_3` ternary stabilizer code data:
11 planes `W_0, ..., W_{10} ≤ 𝔽₃⁸` represented by `2 × 8` generator blocks `B_i`,
every 4 direct (`det [B_a; B_b; B_x; B_y] ≠ 0`), satisfying trace-symplectic self-orthogonality
`∑_{i=0}^{10} B_iᵀ J₂ B_i = 0`. -/
structure TernaryD5N11Stabilizer where
  B : Fin 11 → Matrix (Fin 2) (Fin 8) F3
  mds : ∀ a b x y : Fin 11, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
    (stack4 (B a) (B b) (B x) (B y)).det ≠ 0
  symp : ∑ i : Fin 11, (B i)ᵀ * J2 F3 * B i = 0

/-- Any `Q^+(5, 3)` ovoid `O : Fin 10 → V6` whose first 9 points sum to `0` induces a
`B6`-Gram matrix on `Fin 9` equal up to a global sign `sT ∈ {±1}` to `paley9`. -/
private lemma ovoid_dep9_gives_paley9 (O : Fin 10 → V6) (hO : IsOvoid O)
    (hO_dep9 : ∑ i : Fin 9, O ⟨i.1, by omega⟩ = 0) :
    ∃ (sT : F3) (e : Fin 9 ≃ F3 × F3), (sT = 1 ∨ sT = -1) ∧
      ∀ i j : Fin 9, B6 (O ⟨i.1, by omega⟩) (O ⟨j.1, by omega⟩) = sT * paley9 (e i) (e j) := by
  obtain ⟨T, σ, ε, hTiso, hε, hO_case⟩ := q53_ovoid_classification O hO
  obtain ⟨sT, hsT, hTB⟩ := hTiso.B6_eq
  have hOreg : ∀ i : Fin 10, T (O i) = ε i • Oreg (σ i) := by
    rcases hO_case with hreg | hhall
    · exact hreg
    · exfalso
      let coeff : Fin 10 → F3 := fun j => if (σ.symm j).1 < 9 then ε (σ.symm j) else 0
      have hdep_hall : ∑ j : Fin 10, coeff j • Ohall j = 0 := by
        have hT0 : ∑ i : Fin 9, T (O ⟨i.1, by omega⟩) = 0 := by
          rw [← map_sum, hO_dep9, map_zero]
        rw [← hT0, ← Equiv.sum_comp σ]
        have hsplit : ∑ i : Fin 10, coeff (σ i) • Ohall (σ i) =
            ∑ i ∈ Finset.univ.erase (9 : Fin 10), ε i • Ohall (σ i) := by
          rw [← Finset.sum_subset (Finset.erase_subset (9 : Fin 10) Finset.univ)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi9 : i.1 < 9 := by have := Finset.ne_of_mem_erase hi; have := i.2; omega
            simp [coeff, hi9]
          · intro i _ hi
            have hi9 : i = 9 := by simpa using hi
            subst hi9; simp [coeff]
        rw [hsplit]
        refine Finset.sum_bij (fun (i : Fin 10) hi => ⟨i.1, by have := Finset.ne_of_mem_erase hi; have := i.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (congr_arg (fun x : Fin 9 => x.1) h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have h' : j.1 = 9 := congr_arg (fun x : Fin 10 => x.1) h; have := j.2; omega, Finset.mem_univ _⟩, rfl⟩)
          (fun i _ => (hhall i).symm)
      have hcard9 : (Finset.univ.filter (fun j : Fin 10 => coeff j ≠ 0)).card = 9 := by
        have heq : Finset.univ.filter (fun j : Fin 10 => coeff j ≠ 0) =
            Finset.univ.erase (σ 9) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, coeff]
          constructor
          · intro hne hj; subst hj; simp at hne
          · intro hne
            have hlt : (σ.symm j).1 < 9 := by
              have h9 : σ.symm j ≠ 9 := fun h => hne (by have h' := congr_arg σ h; rwa [σ.apply_symm_apply] at h')
              have := (σ.symm j).2; omega
            rw [if_pos hlt]
            rcases hε (σ.symm j) with h1 | h1 <;> rw [h1] <;> decide
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact ohall_no_weight9_dependence coeff hdep_hall hcard9
  let k0 : Fin 10 := σ 9
  obtain ⟨c₀, hc₀_ne, hc₀_sum, hc₀_uniq, ePal, hePal⟩ := oreg_nine_subset_unique_dep_and_paley k0
  let c_our : {j : Fin 10 // j ≠ k0} → F3 := fun j => ε (σ.symm j.1)
  have hc_our_ne : ∀ j, c_our j ≠ 0 := fun j => by
    rcases hε (σ.symm j.1) with h1 | h1 <;> simp [c_our, h1]
  have hc_our_sum : ∑ j : {j : Fin 10 // j ≠ k0}, c_our j • Oreg j.1 = 0 := by
    have hT0 : ∑ i : Fin 9, T (O ⟨i.1, by omega⟩) = 0 := by
      rw [← map_sum, hO_dep9, map_zero]
    rw [← hT0]
    refine Finset.sum_bij (fun (j : {j : Fin 10 // j ≠ k0}) _ =>
        ⟨(σ.symm j.1).1, by
          have h9 : σ.symm j.1 ≠ 9 := fun h => j.2 (by have h' := congr_arg σ h; rwa [σ.apply_symm_apply] at h')
          have := (σ.symm j.1).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Subtype.ext (σ.symm.injective (Fin.ext (congr_arg (fun x : Fin 9 => x.1) h))))
      (fun i _ => ⟨⟨σ ⟨i.1, by omega⟩, fun h => by
          have h' : (⟨i.1, by omega⟩ : Fin 10).1 = 9 := congr_arg (fun x : Fin 10 => x.1) (σ.injective h)
          dsimp at h'; have := i.2; omega⟩,
        Finset.mem_univ _, by ext; simp⟩)
      (fun j _ => by
        dsimp [c_our]
        have h := hOreg (σ.symm j.1)
        rw [σ.apply_symm_apply] at h
        exact h.symm)
  have hB6_our : ∀ j₁ j₂ : {j : Fin 10 // j ≠ k0},
      B6 (c_our j₁ • Oreg j₁.1) (c_our j₂ • Oreg j₂.1) = paley9 (ePal j₁) (ePal j₂) := by
    rcases hc₀_uniq c_our hc_our_ne hc_our_sum with hpos | hneg
    · intro j₁ j₂; rw [hpos j₁, hpos j₂, hePal j₁ j₂]
    · intro j₁ j₂
      rw [hneg j₁, hneg j₂, neg_smul, neg_smul]
      have h1 : B6 (-(c₀ j₁ • Oreg j₁.1)) (-(c₀ j₂ • Oreg j₂.1)) =
          B6 (c₀ j₁ • Oreg j₁.1) (c₀ j₂ • Oreg j₂.1) := by
        rw [← neg_one_smul F3 (c₀ j₁ • Oreg j₁.1), ← neg_one_smul F3 (c₀ j₂ • Oreg j₂.1),
          B6_smul_left, B6_smul_right]
        ring
      rw [h1, hePal j₁ j₂]
  let ψ : Fin 9 ≃ {j : Fin 10 // j ≠ k0} :=
    { toFun := fun i => ⟨σ ⟨i.1, by omega⟩, fun h => by
        have h' : (⟨i.1, by omega⟩ : Fin 10).1 = 9 := congr_arg (fun x : Fin 10 => x.1) (σ.injective h)
        dsimp at h'; have := i.2; omega⟩
      invFun := fun j => ⟨(σ.symm j.1).1, by
        have h9 : σ.symm j.1 ≠ 9 := fun h => j.2 (by have h' := congr_arg σ h; rwa [σ.apply_symm_apply] at h')
        have := (σ.symm j.1).2; omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun j => by ext; simp }
  have hsT_sq : sT * sT = 1 := by rcases hsT with rfl | rfl <;> decide
  refine ⟨sT, ψ.trans ePal, hsT, fun i j => ?_⟩
  have hBT := hTB (O ⟨i.1, by omega⟩) (O ⟨j.1, by omega⟩)
  have hTi : T (O ⟨i.1, by omega⟩) = c_our (ψ i) • Oreg (ψ i).1 := by
    rw [hOreg]; simp [c_our, ψ]
  have hTj : T (O ⟨j.1, by omega⟩) = c_our (ψ j) • Oreg (ψ j).1 := by
    rw [hOreg]; simp [c_our, ψ]
  rw [hTi, hTj, hB6_our (ψ i) (ψ j)] at hBT
  calc B6 (O ⟨i.1, by omega⟩) (O ⟨j.1, by omega⟩)
      = (sT * sT) * B6 (O ⟨i.1, by omega⟩) (O ⟨j.1, by omega⟩) := by rw [hsT_sq, one_mul]
    _ = sT * (sT * B6 (O ⟨i.1, by omega⟩) (O ⟨j.1, by omega⟩)) := by ring
    _ = sT * paley9 ((ψ.trans ePal) i) ((ψ.trans ePal) j) := by rw [← hBT]; rfl

/-- Every 2-link of the determinant 4-tensor of a `[[11, 3, 5]]_3` stabilizer code is isomorphic to `P(9)`. -/
private lemma q3_d5_n11_link2_is_paley9 (C : TernaryD5N11Stabilizer)
    (c : Sym4Tensor (Fin 11))
    (hc_eval : ∀ a b x y : Fin 11, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      c.val {a, b, x, y} = (stack4 (C.B a) (C.B b) (C.B x) (C.B y)).det)
    (a b : Fin 11) (hab : a ≠ b) :
    ∃ e : {u : Fin 11 // u ≠ a ∧ u ≠ b} ≃ F3 × F3,
      ∀ x y : {u : Fin 11 // u ≠ a ∧ u ≠ b},
        (if x = y then (0 : F3) else c.val {a, b, x.1, y.1}) = paley9 (e x) (e y) := by
  -- Pick two distinct elements c0, d0 ∈ Fin 11 \ {a, b} to form an invertible 8 × 8 change of basis M
  have hex2 : ∃ c0 d0 : Fin 11, c0 ≠ a ∧ c0 ≠ b ∧ d0 ≠ a ∧ d0 ≠ b ∧ c0 ≠ d0 := by
    have hcard : (Finset.univ \ ({a, b} : Finset (Fin 11))).card = 9 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab]
    obtain ⟨S, hSsub, hS2⟩ := Finset.exists_subset_card_eq (n := 2) (by omega : 2 ≤ (Finset.univ \ ({a, b} : Finset (Fin 11))).card)
    obtain ⟨c0, d0, hcd, rfl⟩ := Finset.card_eq_two.mp hS2
    have hc0 := Finset.mem_sdiff.mp (hSsub (Finset.mem_insert_self c0 _))
    have hd0 := Finset.mem_sdiff.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self d0)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0 hd0
    exact ⟨c0, d0, hc0.2.1, hc0.2.2, hd0.2.1, hd0.2.2, hcd⟩
  obtain ⟨c0, d0, hc0a, hc0b, hd0a, hd0b, hc0d0⟩ := hex2
  let M : Matrix (Fin 8) (Fin 8) F3 := stack4 (C.B a) (C.B b) (C.B c0) (C.B d0)
  have hM_det : M.det ≠ 0 := C.mds a b c0 d0 hab hc0a.symm hd0a.symm hc0b.symm hd0b.symm hc0d0
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  -- Keep M_inv opaque as an existential witness so the kernel never unfolds 8 × 8 adjugate!
  obtain ⟨M_inv, hM_inv, hM_inv_det⟩ : ∃ M_inv : Matrix (Fin 8) (Fin 8) F3,
      M * M_inv = 1 ∧ M_inv.det = (M.det)⁻¹ :=
    ⟨M⁻¹, Matrix.mul_nonsing_inv M hM_unit, by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']⟩
  -- Transformed blocks B' k := C.B k * M_inv
  let B' : Fin 11 → Matrix (Fin 2) (Fin 8) F3 := fun k => C.B k * M_inv
  -- B' a = [I_2 | 0 | 0 | 0] and B' b = [0 | I_2 | 0 | 0]
  have hB'a : B' a = Matrix.of fun i j => if j.1 = i.1 then (1 : F3) else 0 := by
    ext i j
    have hrow := congr_fun (congr_fun hM_inv ⟨i.1, by omega⟩) j
    have h1 : (M * M_inv) ⟨i.1, by omega⟩ j = (B' a) i j := by
      simp only [B', Matrix.mul_apply, M, stack4, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hi2 : i.1 < 2 := i.2
      simp [hi2]
    simp [← h1, hrow, Matrix.one_apply, Fin.ext_iff, eq_comm]
  have hB'b : B' b = Matrix.of fun i j => if j.1 = i.1 + 2 then (1 : F3) else 0 := by
    ext i j
    have hrow := congr_fun (congr_fun hM_inv ⟨i.1 + 2, by omega⟩) j
    have h1 : (M * M_inv) ⟨i.1 + 2, by omega⟩ j = (B' b) i j := by
      simp only [B', Matrix.mul_apply, M, stack4, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hi1 : ¬ (i.1 + 2 < 2) := by omega
      have hi2 : i.1 + 2 < 4 := by omega
      simp [hi1, hi2]
    simp [← h1, hrow, Matrix.one_apply, Fin.ext_iff, eq_comm]
  -- Extract the right 2 × 4 projection R k of B' k onto the last 4 coordinates
  let L : Fin 11 → Matrix (Fin 2) (Fin 4) F3 := fun k =>
    Matrix.of fun i j => B' k i ⟨j.1, by omega⟩
  let R : Fin 11 → Matrix (Fin 2) (Fin 4) F3 := fun k =>
    Matrix.of fun i j => B' k i ⟨j.1 + 4, by omega⟩
  have hB'_split : ∀ k : Fin 11, B' k = Matrix.of fun i j =>
      if h : j.1 < 4 then L k i ⟨j.1, h⟩ else R k i ⟨j.1 - 4, by omega⟩ := by
    intro k; ext i j
    by_cases h : j.1 < 4
    · simp [L, h]
    · simp [R, h, show j.1 - 4 + 4 = j.1 by omega]
  -- For any x, y ∉ {a, b}: det(stack4 (B a) (B b) (B x) (B y)) = M.det * BKlein (plucker4 (R x)) (plucker4 (R y))
  have hdet_rel : ∀ x y : Fin 11, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      (stack4 (C.B a) (C.B b) (C.B x) (C.B y)).det =
        M.det * BKlein (plucker4 (R x)) (plucker4 (R y)) := by
    intro x y _ _ _ _
    have h1 : (stack4 (B' a) (B' b) (B' x) (B' y)).det = (stack2 (R x) (R y)).det := by
      rw [hB'a, hB'b, hB'_split x, hB'_split y]
      exact det_block_upper_id4 (R x) (R y) (L x) (L y)
    have h2 : stack4 (B' a) (B' b) (B' x) (B' y) = stack4 (C.B a) (C.B b) (C.B x) (C.B y) * M_inv :=
      (stack4_mul _ _ _ _ _).symm
    rw [h2, Matrix.det_mul, hM_inv_det] at h1
    rw [← det_stack2_eq_BKlein, ← h1]
    have hring : M.det * ((stack4 (C.B a) (C.B b) (C.B x) (C.B y)).det * (M.det)⁻¹) =
        (stack4 (C.B a) (C.B b) (C.B x) (C.B y)).det * (M.det * (M.det)⁻¹) := by ring
    rw [hring, mul_inv_cancel₀ hM_det, mul_one]
  -- Symplectic self-orthogonality of B' yields ∑_{k ∉ {a, b}} (R k)ᵀ * J2 * R k = 0!
  have hR_symp : ∑ k ∈ Finset.univ \ ({a, b} : Finset (Fin 11)), (R k)ᵀ * J2 F3 * R k = 0 := by
    have hB'symp : ∑ k : Fin 11, (B' k)ᵀ * J2 F3 * B' k = 0 := by
      have h1 : ∑ k : Fin 11, (B' k)ᵀ * J2 F3 * B' k = M_invᵀ * (∑ k : Fin 11, (C.B k)ᵀ * J2 F3 * C.B k) * M_inv := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [B', Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, C.symp, Matrix.mul_zero, Matrix.zero_mul]
    ext p q
    have h0 := congr_fun (congr_fun hB'symp ⟨p.1 + 4, by omega⟩) ⟨q.1 + 4, by omega⟩
    simp only [Matrix.sum_apply, Matrix.zero_apply] at h0 ⊢
    rw [← h0, ← Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset (Fin 11)))]
    have hab_zero : ∑ k ∈ ({a, b} : Finset (Fin 11)),
        ((B' k)ᵀ * J2 F3 * B' k) ⟨p.1 + 4, by omega⟩ ⟨q.1 + 4, by omega⟩ = 0 := by
      rw [Finset.sum_pair hab]
      have ha0 : ((B' a)ᵀ * J2 F3 * B' a) ⟨p.1 + 4, by omega⟩ ⟨q.1 + 4, by omega⟩ = 0 := by
        simp only [hB'a, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
        have hp0 : ¬ (p.1 + 4 = 0) := by omega
        have hp1 : ¬ (p.1 + 4 = 1) := by omega
        simp [hp0, hp1]
      have hb0 : ((B' b)ᵀ * J2 F3 * B' b) ⟨p.1 + 4, by omega⟩ ⟨q.1 + 4, by omega⟩ = 0 := by
        simp only [hB'b, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
        have hp0 : ¬ (p.1 + 4 = 2) := by omega
        have hp1 : ¬ (p.1 + 4 = 3) := by omega
        simp [hp0, hp1]
      rw [ha0, hb0, add_zero]
    rw [hab_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  -- Hence ∑_{k ∉ {a, b}} plucker4 (R k) = 0 in F3^6!
  have hplucker_sum : ∑ k ∈ Finset.univ \ ({a, b} : Finset (Fin 11)), plucker4 (R k) = 0 :=
    sum_plucker4_eq_zero_of_symp_sum_zero _ R hR_symp
  -- 3. The 9 subspaces W u := rowSpace2 (R u.1) (u : {u // u ≠ a ∧ u ≠ b}) form a deficiency-1 partial spread of F3^4!
  let ι9 := {u : Fin 11 // u ≠ a ∧ u ≠ b}
  have hι9_card : Fintype.card ι9 = (Fintype.card F3) ^ 2 := by
    have h1 : Fintype.card ι9 = (Finset.univ \ ({a, b} : Finset (Fin 11))).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun u => ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [u.2.1, u.2.2]⟩⟩
          invFun := fun u => ⟨u.1, by have := (Finset.mem_sdiff.mp u.2).2; simp at this; exact this⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab, ZMod.card 3]; norm_num
  have hR_det_ne : ∀ u v : ι9, u ≠ v → (stack2 (R u.1) (R v.1)).det ≠ 0 := by
    intro u v huv
    have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    have hmds := C.mds a b u.1 v.1 hab u.2.1.symm v.2.1.symm u.2.2.symm v.2.2.symm hne
    rw [hdet_rel u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2, ← det_stack2_eq_BKlein] at hmds
    exact right_ne_zero_of_mul hmds
  have hW_dim : ∀ u : ι9, Module.finrank F3 (rowSpace2 (R u.1)) = 2 := by
    intro u
    have hex : ∃ v : ι9, u ≠ v := by
      by_contra hall; push Not at hall
      have hle : Fintype.card ι9 ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by
        rw [← hall x, ← hall y]
      rw [hι9_card, ZMod.card 3] at hle; omega
    obtain ⟨v, huv⟩ := hex
    exact (rowSpace2_finrank_and_disjoint (hR_det_ne u v huv)).1
  have hW_disj : ∀ u v : ι9, u ≠ v → rowSpace2 (R u.1) ⊓ rowSpace2 (R v.1) = ⊥ := fun u v huv =>
    (rowSpace2_finrank_and_disjoint (hR_det_ne u v huv)).2.2
  -- Complete uniquely via Lemma 5(a) (`deficiency1_completion_unique`) to a 10th 2-space W9!
  obtain ⟨W9, ⟨hW9_dim, hW9_disj⟩, _⟩ :=
    deficiency1_completion_unique (F := F3) (V := Fin 4 → F3) (d := 2)
      (by simp [Module.finrank_pi]) hι9_card (fun u : ι9 => rowSpace2 (R u.1)) hW_dim hW_disj
  -- Pick a 2 × 4 basis matrix R9 for W9!
  let b9 := Module.finBasisOfFinrankEq F3 W9 hW9_dim
  let R9 : Matrix (Fin 2) (Fin 4) F3 := Matrix.of fun i j => (b9 i).1 j
  have hR9_space : rowSpace2 R9 = W9 := by
    apply le_antisymm
    · rw [rowSpace2, Submodule.span_le]
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact (b9 0).2
      · exact (b9 1).2
    · intro v hv
      have hrepr := b9.sum_repr ⟨v, hv⟩
      have hv_eq : v = (b9.repr ⟨v, hv⟩ 0) • R9 0 + (b9.repr ⟨v, hv⟩ 1) • R9 1 := by
        ext j
        have h' : (∑ i : Fin 2, (b9.repr ⟨v, hv⟩ i) • (b9 i : Fin 4 → F3)) j = v j :=
          congr_fun (congr_arg Subtype.val hrepr) j
        simpa [Fin.sum_univ_two, R9] using h'.symm
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  -- 4. Build the 10-point ovoid O : Fin 10 → V6 in diagonal coordinates via diagToKlein.symm!
  let e9 : Fin 9 ≃ ι9 := (Fintype.equivFinOfCardEq (by rw [hι9_card, ZMod.card 3]; norm_num)).symm
  let R10 : Fin 10 → Matrix (Fin 2) (Fin 4) F3 := fun i =>
    if h : i.1 < 9 then R (e9 ⟨i.1, h⟩).1 else R9
  let O : Fin 10 → V6 := fun i => diagToKlein.symm (plucker4 (R10 i))
  have hO_B6_ne : ∀ i j : Fin 10, i ≠ j → B6 (O i) (O j) ≠ 0 := by
    intro i j hij
    rw [show B6 (O i) (O j) = (stack2 (R10 i) (R10 j)).det by
      rw [det_stack2_eq_BKlein, ← B6_diagToKlein_symm]]
    by_cases hi : i.1 < 9 <;> by_cases hj : j.1 < 9
    · simp only [R10, hi, hj, ↓reduceDIte]
      apply hR_det_ne
      intro heq; apply hij; ext
      have h' := e9.injective heq
      exact congr_arg (fun x : Fin 9 => x.1) h'
    · simp only [R10, hi, hj, ↓reduceDIte]
      apply det_stack2_ne_zero_of_disjoint (hW_dim _) (hR9_space.symm ▸ hW9_dim)
      rw [hR9_space, inf_comm]; exact hW9_disj _
    · simp only [R10, hi, hj, ↓reduceDIte]
      apply det_stack2_ne_zero_of_disjoint (hR9_space.symm ▸ hW9_dim) (hW_dim _)
      rw [hR9_space]; exact hW9_disj _
    · exfalso; apply hij; ext; omega
  have hO : IsOvoid O := by
    refine ⟨fun i => ⟨?_, ?_⟩, hO_B6_ne⟩
    · intro h0
      let j : Fin 10 := if i = 0 then 1 else 0
      have hij : i ≠ j := by by_cases h : i = 0 <;> simp [j, h]
      have hne := hO_B6_ne i j hij
      rw [h0] at hne
      exact hne (by simp [B6])
    · rw [Q6_diagToKlein_symm, plucker4_isotropic]
  -- Weight-9 linear dependence: ∑_{i : Fin 9} O ⟨i.1, _⟩ = 0!
  have hO_dep9 : ∑ i : Fin 9, O ⟨i.1, by omega⟩ = 0 := by
    have hsum_k : ∑ i : Fin 9, plucker4 (R (e9 i).1) = 0 := by
      rw [← hplucker_sum]
      refine Finset.sum_bij (fun (i : Fin 9) _ => (e9 i).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [(e9 i).2.1, (e9 i).2.2]⟩
      · intro i₁ _ i₂ _ heq; exact e9.injective (Subtype.ext heq)
      · intro k hk
        have hkab : k ≠ a ∧ k ≠ b := by
          have := (Finset.mem_sdiff.mp hk).2; simp at this; exact this
        exact ⟨e9.symm ⟨k, hkab⟩, Finset.mem_univ _, by simp⟩
    have hmap : ∑ i : Fin 9, O ⟨i.1, by omega⟩ = diagToKlein.symm (∑ i : Fin 9, plucker4 (R (e9 i).1)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [O, R10, i.2]
    rw [hmap, hsum_k, map_zero]
  -- 5. Apply ovoid_dep9_gives_paley9!
  obtain ⟨sT, ePal9, hsT, hB6_pal⟩ := ovoid_dep9_gives_paley9 O hO hO_dep9
  have hsT_ne : sT ≠ 0 := by rcases hsT with rfl | rfl <;> decide
  let s_tot : F3 := M.det * sT
  have hs_tot : s_tot = 1 ∨ s_tot = -1 := by
    have hf3 : ∀ z : F3, z ≠ 0 → z = 1 ∨ z = -1 := by decide
    exact hf3 _ (mul_ne_zero hM_det hsT_ne)
  have hlink_eq : ∀ x y : ι9,
      (if x = y then (0 : F3) else c.val {a, b, x.1, y.1}) =
        s_tot * paley9 (ePal9 (e9.symm x)) (ePal9 (e9.symm y)) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [paley9]
    · simp only [hxy, ↓reduceIte]
      have hxy1 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      rw [hc_eval a b x.1 y.1 hab x.2.1.symm y.2.1.symm x.2.2.symm y.2.2.symm hxy1,
        hdet_rel x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2, ← B6_diagToKlein_symm]
      have hOx : O ⟨(e9.symm x).1, by omega⟩ = diagToKlein.symm (plucker4 (R x.1)) := by
        simp [O, R10, (e9.symm x).2]
      have hOy : O ⟨(e9.symm y).1, by omega⟩ = diagToKlein.symm (plucker4 (R y.1)) := by
        simp [O, R10, (e9.symm y).2]
      rw [← hOx, ← hOy, hB6_pal (e9.symm x) (e9.symm y)]
      dsimp [s_tot]; ring
  -- 6. Absorb s_tot ∈ {1, -1} using paley9_self_complementary!
  rcases hs_tot with h1 | hm1
  · refine ⟨e9.symm.trans ePal9, fun x y => ?_⟩
    rw [hlink_eq x y, h1, one_mul]; rfl
  · obtain ⟨eNeg, heNeg⟩ := paley9_self_complementary
    refine ⟨(e9.symm.trans ePal9).trans eNeg, fun x y => ?_⟩
    rw [hlink_eq x y, hm1, neg_one_mul]
    exact (heNeg (ePal9 (e9.symm x)) (ePal9 (e9.symm y))).symm

/-- **Core of Theorem 3 (`q3_d5_n11_stabilizer_impossible`)**:
No `[[11, 3, 5]]_3` ternary quantum stabilizer code exists. -/
theorem q3_d5_n11_stabilizer_impossible (C : TernaryD5N11Stabilizer) : False := by
  let cVal : Finset (Fin 11) → F3 := fun Q =>
    if h : Q.card = 4 then
      let f := Q.orderEmbOfFin h
      (stack4 (C.B (f 0)) (C.B (f 1)) (C.B (f 2)) (C.B (f 3))).det
    else 1
  have hc_eval : ∀ a b x y : Fin 11, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      cVal {a, b, x, y} = (stack4 (C.B a) (C.B b) (C.B x) (C.B y)).det := by
    intro a b x y hab hax hay hbx hby hxy
    have hcard : ({a, b, x, y} : Finset (Fin 11)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hax, hay]),
          Finset.card_insert_of_notMem (by simp [hbx, hby]),
          Finset.card_pair hxy]
    simp only [cVal, hcard, ↓reduceDIte]
    let f := ({a, b, x, y} : Finset (Fin 11)).orderEmbOfFin hcard
    let g : Fin 4 → Fin 11 := ![a, b, x, y]
    have hmem : ∀ i : Fin 4, ∃ j : Fin 4, f i = g j := by
      intro i
      have hi : f i ∈ ({a, b, x, y} : Finset (Fin 11)) := Finset.orderEmbOfFin_mem _ hcard i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    choose π₀ hπ₀ using hmem
    have hπ₀_inj : Function.Injective π₀ := fun i j hij => f.injective (by rw [hπ₀ i, hπ₀ j, hij])
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective π₀ ⟨hπ₀_inj, Finite.injective_iff_surjective.mp hπ₀_inj⟩
    have hfeq : ∀ i : Fin 4, f i = g (π i) := fun i => hπ₀ i
    have hstack : stack4 (C.B (f 0)) (C.B (f 1)) (C.B (f 2)) (C.B (f 3)) =
        stack4 (C.B (g (π 0))) (C.B (g (π 1))) (C.B (g (π 2))) (C.B (g (π 3))) := by
      rw [hfeq 0, hfeq 1, hfeq 2, hfeq 3]
    rw [hstack]
    exact det_stack4_perm (fun j => C.B (g j)) π
  let c : Sym4Tensor (Fin 11) :=
    { val := cVal
      pm := fun Q hQ => by
        simp only [cVal, hQ, ↓reduceDIte]
        let f := Q.orderEmbOfFin hQ
        have hne := C.mds (f 0) (f 1) (f 2) (f 3)
          (fun h => by have := f.injective h; omega)
          (fun h => by have := f.injective h; omega)
          (fun h => by have := f.injective h; omega)
          (fun h => by have := f.injective h; omega)
          (fun h => by have := f.injective h; omega)
          (fun h => by have := f.injective h; omega)
        have hf3 : ∀ z : F3, z ≠ 0 → z = 1 ∨ z = -1 := by decide
        exact hf3 _ hne }
  exact eleven_vertex_paley_obstruction c (fun a b hab => q3_d5_n11_link2_is_paley9 C c hc_eval a b hab)

/-! ### Part 4: Theorem 3 — Unified Ternary Stabilizer Quantum MDS Conjecture (`n ≤ 10`) -/

/-- **Theorem 3 (`thm:q3`, Ternary Quantum MDS Stabilizer Conjecture)**:
For every integer `d ≥ 3`, every `[[n, n - 2d + 2, d]]_3` ternary quantum stabilizer code
satisfies `n ≤ 10 = 3^2 + 1`.
Specifically, given a `[[n, n - 2d + 2, d]]_3` stabilizer code (which is a commuting-projector
QMDS code with nonnegative Rains shadows, satisfies the Huber–Grassl bound `n ≤ 9 + d - 2 = d + 7`,
and when `d = 5, n ≥ 11` shortens to a `[[11, 3, 5]]_3` stabilizer code):
- `d = 3`: `n ≤ 10` (Huber–Grassl `n ≤ 3 + 7`);
- `d = 4`: `n ≤ 10` (Theorem 1(b), `commuting_length_bound_odd_q` + shortening);
- `d = 5`: `n ≤ 10` (`q3_d5_n11_stabilizer_impossible` + shortening);
- `d ≥ 6`: `n ≤ 10` (Theorem 2(d), `q3_shadow_exclusions_for_thm3`). -/
theorem ternary_stabilizer_qmds_length_le_10 {n d : ℕ} {B : UnitaryErrorBasis 3}
    {P : Op n 3} (hd3 : 3 ≤ d) (hP : IsCommutingQMDS n 3 d B P)
    (hhg : n ≤ d + 7)
    (hshadow : ∀ j : ℕ, j ≤ n → 0 ≤ formalShadow n (n - d + 1) 3 j)
    (hd5_stab : d = 5 → 11 ≤ n → Nonempty TernaryD5N11Stabilizer) :
    n ≤ 10 := by
  by_contra hgt
  have hn11 : 11 ≤ n := by omega
  have hlo : 2 * d - 2 ≤ n := hP.hn
  by_cases hd6 : 6 ≤ d
  · obtain ⟨j, hj, hneg⟩ := q3_shadow_exclusions_for_thm3 n d hd6 hlo hhg (by omega)
    exact not_lt_of_ge (hshadow j hj) hneg
  · interval_cases d
    · -- d = 3: Huber–Grassl gives n ≤ 3 + 7 = 10!
      omega
    · -- d = 4: Huber–Grassl gives n ≤ 11, so n = 11 = 3^2 + 4 - 2, contradicting commuting_length_bound_odd_q!
      have hn11_eq : n = 3 * 3 + 4 - 2 := by omega
      subst hn11_eq
      exact commuting_length_bound_odd_q ⟨1, rfl⟩ (by omega) hP
    · -- d = 5: n ≥ 11 yields a [[11, 3, 5]]_3 stabilizer code, contradicting q3_d5_n11_stabilizer_impossible!
      obtain ⟨C⟩ := hd5_stab rfl hn11
      exact q3_d5_n11_stabilizer_impossible C

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
