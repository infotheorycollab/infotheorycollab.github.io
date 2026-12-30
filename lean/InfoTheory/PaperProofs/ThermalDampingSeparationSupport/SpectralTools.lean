import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.Basic

/-!
# Spectral Perturbation, Interlacing, Continuity of `matEntropy`, and Compactness of States

Provides the finite-dimensional Hermitian spectral tools shared across Items 1, 3, and 4:
1. Sorted eigenvalues `sortedEigvals hA : Fin d → ℝ` (nonincreasing: `i ≤ j → λ_j ≤ λ_i`).
2. Courant–Fischer subspace characterizations (`exists_finrank_ge_sortedEigval`,
   `sortedEigval_ge_of_subspace`, `exists_finrank_le_sortedEigval`,
   `sortedEigval_le_of_subspace`).
3. **Weyl's monotonicity theorem** (`sortedEigval_mono_of_posSemidef`):
   `(B - A).PosSemidef → sortedEigvals hA k ≤ sortedEigvals hB k`.
4. **Weyl's perturbation bound** (`abs_sortedEigval_sub_le`):
   `|sortedEigvals hA k - sortedEigvals hB k| ≤ frobNorm (A - B)`.
5. **Cauchy interlacing** (`sortedEigval_principal_le`):
   for an isometric embedding `V : Matrix (Fin d) (Fin m) ℂ` (`Vᴴ * V = 1`),
   `sortedEigvals (Vᴴ * A * V) k ≤ sortedEigvals A k`.
6. **Continuity of `matEntropy`** on Hermitian matrices (`continuousOn_matEntropy_hermitian`).
7. **Compactness of the state space** `{ M : Matrix (Fin d) (Fin d) ℂ | M.PosSemidef ∧ M.trace = 1 }`
   (`isCompact_densityMatSet`).
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools

open InfoTheory InfoTheory.Bridge

/-! ### 1. Sorted Eigenvalues -/

/-- Permutation of `Fin d` sorting the eigenvalues of a Hermitian matrix in nonincreasing order. -/
noncomputable def sortPerm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Equiv.Perm (Fin d) :=
  Tuple.sort (fun i => OrderDual.toDual (hA.eigenvalues i))

/-- Eigenvalues of `A` sorted in nonincreasing order: `i ≤ j → sortedEigvals hA j ≤ sortedEigvals hA i`. -/
noncomputable def sortedEigvals {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Fin d → ℝ :=
  fun i => hA.eigenvalues (sortPerm hA i)

theorem sortedEigvals_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Antitone (sortedEigvals hA) := by
  intro i j hij
  exact Tuple.monotone_sort (fun k => OrderDual.toDual (hA.eigenvalues k)) hij

theorem matEntropy_eq_sum_sortedEigvals {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    matEntropy A = ∑ i : Fin d, negPLogP (sortedEigvals hA i) := by
  unfold matEntropy sortedEigvals
  rw [dif_pos hA]
  exact (Equiv.sum_comp (sortPerm hA) (fun i => negPLogP (hA.eigenvalues i))).symm

/-! ### 2. Quadratic Form and Courant–Fischer Characterizations -/

/-- Real quadratic form `⟨v, A v⟩.re` for Hermitian `A`. -/
noncomputable def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : ℝ :=
  (star v ⬝ᵥ A.mulVec v).re

/-- Squared Euclidean norm `∑ |v_i|²`. -/
noncomputable def sqNorm {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ‖v i‖ ^ 2

theorem sqNorm_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqNorm_pos_of_ne_zero {d : ℕ} {v : Fin d → ℂ} (hv : v ≠ 0) : 0 < sqNorm v := by
  have hne : ∃ i, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i, hi⟩ := hne
  have h1 : 0 < ‖v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  exact lt_of_lt_of_le h1
    (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private lemma star_mulVec_dotProduct_mulVec {d m : ℕ}
    (V : Matrix (Fin d) (Fin m) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (u : Fin m → ℂ) :
    star (V.mulVec u) ⬝ᵥ A.mulVec (V.mulVec u) = star u ⬝ᵥ (Vᴴ * A * V).mulVec u := by
  have hst : star (V.mulVec u) = star u ᵥ* Vᴴ := by
    ext i
    simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hst, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

theorem quadForm_eq_sum_sortedEigvals {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (v : Fin d → ℂ) :
    let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
    let c := Uᴴ.mulVec v
    quadForm A v = ∑ i : Fin d, sortedEigvals hA i * ‖c (sortPerm hA i)‖ ^ 2 ∧
    sqNorm v = ∑ i : Fin d, ‖c (sortPerm hA i)‖ ^ 2 := by
  intro U c
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have hq : star v ⬝ᵥ A.mulVec v =
      ∑ i : Fin d, (hA.eigenvalues i : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hspec]
    have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ).mulVec v =
        star c ⬝ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).mulVec c := by
      have h := star_mulVec_dotProduct_mulVec Uᴴ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) v
      rw [Matrix.conjTranspose_conjTranspose] at h
      exact h.symm
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    set z := c i
    have hz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc star z * ((hA.eigenvalues i : ℂ) * z) = (hA.eigenvalues i : ℂ) * (star z * z) := by ring
      _ = (hA.eigenvalues i : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hz]
  have hsn : (sqNorm v : ℂ) = ∑ i : Fin d, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : star c ⬝ᵥ c = star v ⬝ᵥ v := by
      have h := star_mulVec_dotProduct_mulVec Uᴴ 1 v
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_one, hU_r, Matrix.one_mulVec] at h
      simpa only [Matrix.one_mulVec] using h
    have h2 : ∀ w : Fin d → ℂ, star w ⬝ᵥ w = ∑ i : Fin d, ((‖w i‖ ^ 2 : ℝ) : ℂ) := fun w => by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← h2 c, h1, h2 v]
    unfold sqNorm; rw [Complex.ofReal_sum]
  constructor
  · unfold quadForm
    rw [hq, Complex.re_sum, ← Equiv.sum_comp (sortPerm hA)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  · have hsn' : sqNorm v = ∑ i : Fin d, ‖c i‖ ^ 2 := by
      rw [← Complex.ofReal_sum] at hsn
      exact Complex.ofReal_injective hsn
    rw [hsn', ← Equiv.sum_comp (sortPerm hA)]

/-- Dimension-counting intersection: two subspaces of `Fin d → ℂ` with `finrank V + finrank W > d`
share a nonzero vector. -/
private lemma exists_ne_zero_mem_inf {d : ℕ} (V W : Submodule ℂ (Fin d → ℂ))
    (hdim : d < Module.finrank ℂ V + Module.finrank ℂ W) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ v ∈ V ∧ v ∈ W := by
  have htot := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank ℂ (V ⊔ W : Submodule ℂ (Fin d → ℂ)) ≤ d := by
    have h1 := Submodule.finrank_le (V ⊔ W)
    simpa [Module.finrank_pi] using h1
  have hinf_pos : 0 < Module.finrank ℂ (V ⊓ W : Submodule ℂ (Fin d → ℂ)) := by omega
  have hnt : Nontrivial (V ⊓ W : Submodule ℂ (Fin d → ℂ)) :=
    Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : (V ⊓ W : Submodule ℂ (Fin d → ℂ)))
  refine ⟨v, fun h0 => hne (Subtype.ext h0), hv.1, hv.2⟩

/-- For any `k : Fin d`, there is a subspace `V` of dimension `k.1 + 1` on which
`quadForm A v ≥ sortedEigvals hA k * sqNorm v`. -/
theorem exists_subspace_ge_sortedEigval {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (k : Fin d) :
    ∃ V : Submodule ℂ (Fin d → ℂ),
      Module.finrank ℂ V = k.1 + 1 ∧
      ∀ v ∈ V, sortedEigvals hA k * sqNorm v ≤ quadForm A v := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
  let eU : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := U.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := Matrix.mulVec_smul U
      invFun := Uᴴ.mulVec
      left_inv := fun v => by rw [Matrix.mulVec_mulVec, hU_l, Matrix.one_mulVec]
      right_inv := fun v => by rw [Matrix.mulVec_mulVec, hU_r, Matrix.one_mulVec] }
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i ≤ k)
  let V0 : Submodule ℂ (Fin d → ℂ) :=
    { carrier := { c | ∀ i : Fin d, k < i → c (sortPerm hA i) = 0 }
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a _ hx i hi => by simp [hx i hi] }
  refine ⟨V0.map eU.toLinearMap, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq]
    -- `V0` is linearly equivalent to `Fin (k.1 + 1) → ℂ`
    let f : (Fin (k.1 + 1) → ℂ) ≃ₗ[ℂ] V0 :=
      { toFun := fun x =>
          ⟨fun j =>
            let i := (sortPerm hA).symm j
            if h : i.1 < k.1 + 1 then x ⟨i.1, h⟩ else 0, by
            intro i hi
            simp only [Equiv.symm_apply_apply]
            have hnot : ¬ i.1 < k.1 + 1 := by
              have : k.1 < i.1 := hi
              omega
            simp [hnot]⟩
        map_add' := fun x y => by
          apply Subtype.ext; funext j
          change (if h : ((sortPerm hA).symm j).1 < k.1 + 1 then (x + y) ⟨_, h⟩ else 0) =
            (if h : ((sortPerm hA).symm j).1 < k.1 + 1 then x ⟨_, h⟩ else 0) +
            (if h : ((sortPerm hA).symm j).1 < k.1 + 1 then y ⟨_, h⟩ else 0)
          split_ifs <;> simp only [Pi.add_apply, add_zero]
        map_smul' := fun a x => by
          apply Subtype.ext; funext j
          change (if h : ((sortPerm hA).symm j).1 < k.1 + 1 then (a • x) ⟨_, h⟩ else 0) =
            a • (if h : ((sortPerm hA).symm j).1 < k.1 + 1 then x ⟨_, h⟩ else 0)
          split_ifs <;> simp only [Pi.smul_apply, smul_zero]
        invFun := fun c j => c.1 (sortPerm hA ⟨j.1, by omega⟩)
        left_inv := fun x => by
          ext j; simp [Equiv.symm_apply_apply, j.2]
        right_inv := fun c => by
          ext j
          have hj : j = sortPerm hA ((sortPerm hA).symm j) := ((sortPerm hA).apply_symm_apply j).symm
          dsimp only
          split_ifs with h
          · conv_rhs => rw [hj]
          · have hgt : k < (sortPerm hA).symm j := by
              change k.1 < ((sortPerm hA).symm j).1; omega
            have h0 := c.2 ((sortPerm hA).symm j) hgt
            rw [← hj] at h0
            exact h0.symm }
    rw [← f.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · rintro v ⟨c, hc, rfl⟩
    have hspec := quadForm_eq_sum_sortedEigvals hA (eU c)
    have hc_eq : Uᴴ.mulVec (eU c) = c := eU.left_inv c
    change sortedEigvals hA k * sqNorm (eU c) ≤ quadForm A (eU c)
    rw [hspec.1, hspec.2, hc_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ≤ k
    · exact mul_le_mul_of_nonneg_right (sortedEigvals_antitone hA hi) (sq_nonneg _)
    · have hgt : k < i := lt_of_not_ge hi
      rw [hc i hgt]; simp

/-- For any `k : Fin d`, there is a subspace `W` of dimension `d - k.1` on which
`quadForm A v ≤ sortedEigvals hA k * sqNorm v`. -/
theorem exists_subspace_le_sortedEigval {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (k : Fin d) :
    ∃ W : Submodule ℂ (Fin d → ℂ),
      Module.finrank ℂ W = d - k.1 ∧
      ∀ v ∈ W, quadForm A v ≤ sortedEigvals hA k * sqNorm v := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
  let eU : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := U.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := Matrix.mulVec_smul U
      invFun := Uᴴ.mulVec
      left_inv := fun v => by rw [Matrix.mulVec_mulVec, hU_l, Matrix.one_mulVec]
      right_inv := fun v => by rw [Matrix.mulVec_mulVec, hU_r, Matrix.one_mulVec] }
  let W0 : Submodule ℂ (Fin d → ℂ) :=
    { carrier := { c | ∀ i : Fin d, i < k → c (sortPerm hA i) = 0 }
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a _ hx i hi => by simp [hx i hi] }
  refine ⟨W0.map eU.toLinearMap, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq]
    let f : (Fin (d - k.1) → ℂ) ≃ₗ[ℂ] W0 :=
      { toFun := fun x =>
          ⟨fun j =>
            let i := (sortPerm hA).symm j
            if h : k.1 ≤ i.1 then x ⟨i.1 - k.1, by omega⟩ else 0, by
            intro i hi
            simp only [Equiv.symm_apply_apply]
            have hnot : ¬ k.1 ≤ i.1 := by
              have : i.1 < k.1 := hi; omega
            simp [hnot]⟩
        map_add' := fun x y => by
          apply Subtype.ext; funext j
          change (if h : k.1 ≤ ((sortPerm hA).symm j).1 then (x + y) ⟨_, by omega⟩ else 0) =
            (if h : k.1 ≤ ((sortPerm hA).symm j).1 then x ⟨_, by omega⟩ else 0) +
            (if h : k.1 ≤ ((sortPerm hA).symm j).1 then y ⟨_, by omega⟩ else 0)
          split_ifs <;> simp only [Pi.add_apply, add_zero]
        map_smul' := fun a x => by
          apply Subtype.ext; funext j
          change (if h : k.1 ≤ ((sortPerm hA).symm j).1 then (a • x) ⟨_, by omega⟩ else 0) =
            a • (if h : k.1 ≤ ((sortPerm hA).symm j).1 then x ⟨_, by omega⟩ else 0)
          split_ifs <;> simp only [Pi.smul_apply, smul_zero]
        invFun := fun c j => c.1 (sortPerm hA ⟨k.1 + j.1, by omega⟩)
        left_inv := fun x => by
          ext j; simp [Equiv.symm_apply_apply]
        right_inv := fun c => by
          ext j
          have hj : j = sortPerm hA ((sortPerm hA).symm j) := ((sortPerm hA).apply_symm_apply j).symm
          dsimp only
          split_ifs with h
          · conv_rhs => rw [hj]
            exact congrArg (fun x => c.1 (sortPerm hA x)) (Fin.ext (by dsimp only; omega))
          · have hlt : (sortPerm hA).symm j < k := by
              change ((sortPerm hA).symm j).1 < k.1; omega
            have h0 := c.2 ((sortPerm hA).symm j) hlt
            rw [← hj] at h0
            exact h0.symm }
    rw [← f.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · rintro v ⟨c, hc, rfl⟩
    have hspec := quadForm_eq_sum_sortedEigvals hA (eU c)
    have hc_eq : Uᴴ.mulVec (eU c) = c := eU.left_inv c
    change quadForm A (eU c) ≤ sortedEigvals hA k * sqNorm (eU c)
    rw [hspec.1, hspec.2, hc_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : k ≤ i
    · exact mul_le_mul_of_nonneg_right (sortedEigvals_antitone hA hi) (sq_nonneg _)
    · have hlt : i < k := lt_of_not_ge hi
      rw [hc i hlt]; simp

/-- If `quadForm A v ≥ c * sqNorm v` on a subspace of dimension `k.1 + 1`, then `c ≤ sortedEigvals hA k`. -/
theorem le_sortedEigval_of_subspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (k : Fin d) {c : ℝ}
    (V : Submodule ℂ (Fin d → ℂ)) (hdim : k.1 + 1 ≤ Module.finrank ℂ V)
    (hge : ∀ v ∈ V, c * sqNorm v ≤ quadForm A v) :
    c ≤ sortedEigvals hA k := by
  obtain ⟨W, hWdim, hWle⟩ := exists_subspace_le_sortedEigval hA k
  obtain ⟨v, hv0, hvV, hvW⟩ := exists_ne_zero_mem_inf V W (by omega)
  have h1 := hge v hvV
  have h2 := hWle v hvW
  have hsn := sqNorm_pos_of_ne_zero hv0
  nlinarith

/-! ### 3. Weyl Monotonicity, Weyl Perturbation, and Cauchy Interlacing -/

/-- **Weyl's monotonicity theorem:** if `A ≤ B` (`(B - A).PosSemidef`), then
`sortedEigvals hA k ≤ sortedEigvals hB k` for every `k`. -/
theorem sortedEigval_mono_of_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hle : (B - A).PosSemidef) (k : Fin d) :
    sortedEigvals hA k ≤ sortedEigvals hB k := by
  obtain ⟨V, hVdim, hVge⟩ := exists_subspace_ge_sortedEigval hA k
  refine le_sortedEigval_of_subspace hB k V (le_of_eq hVdim.symm) fun v hv => ?_
  have hdiff : 0 ≤ quadForm B v - quadForm A v := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 v
    have hre : 0 ≤ (star v ⬝ᵥ (B - A).mulVec v).re := (Complex.le_def.mp hq).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
    exact hre
  linarith [hVge v hv]

/-- Frobenius norm `√(∑_{i,j} ‖M i j‖²)`. -/
noncomputable def frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2)

theorem quadForm_abs_le_frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    |quadForm M v| ≤ frobNorm M * sqNorm v := by
  unfold quadForm frobNorm sqNorm
  have h1 : |(star v ⬝ᵥ M.mulVec v).re| ≤ ‖star v ⬝ᵥ M.mulVec v‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖star v ⬝ᵥ M.mulVec v‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖) := by
    have heq : star v ⬝ᵥ M.mulVec v = ∑ i : Fin d, ∑ j : Fin d, M i j * (star (v i) * v j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    calc ‖∑ i, ∑ j, M i j * (star (v i) * v j)‖
        ≤ ∑ i, ‖∑ j, M i j * (star (v i) * v j)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖M i j * (star (v i) * v j)‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i, ∑ j, ‖M i j‖ * (‖v i‖ * ‖v j‖) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, norm_star]
  -- Cauchy–Schwarz on `Fin d × Fin d`
  have hcs : (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖)) ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ i : Fin d, ‖v i‖ ^ 2) ^ 2 := by
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖M p.1 p.2‖) (fun p => ‖v p.1‖ * ‖v p.2‖)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hprod
    refine hprod.trans_eq ?_
    congr 1
    have hfactor : ∑ i : Fin d, ∑ j : Fin d, (‖v i‖ * ‖v j‖) ^ 2 =
        (∑ i : Fin d, ‖v i‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor, sq]
  have hnn1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hnn2 : 0 ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ i : Fin d, ‖v i‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_le : (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖)) ^ 2 ≤
      (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ i : Fin d, ‖v i‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hcs
  have h3 : ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖) ≤
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ i : Fin d, ‖v i‖ ^ 2) := by
    nlinarith
  linarith

/-- **Weyl's perturbation inequality:** `|λ_k^↓(A) - λ_k^↓(B)| ≤ ‖A - B‖_F`. -/
theorem abs_sortedEigval_sub_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin d) :
    |sortedEigvals hA k - sortedEigvals hB k| ≤ frobNorm (A - B) := by
  have hone : ∀ (X Y : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian),
      sortedEigvals hX k - sortedEigvals hY k ≤ frobNorm (X - Y) := by
    intro X Y hX hY
    obtain ⟨V, hVdim, hVge⟩ := exists_subspace_ge_sortedEigval hX k
    have hle := le_sortedEigval_of_subspace hY k V (le_of_eq hVdim.symm)
      (c := sortedEigvals hX k - frobNorm (X - Y)) (fun v hv => by
        have hdiff : quadForm X v - quadForm Y v = quadForm (X - Y) v := by
          unfold quadForm; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        have hbd := (abs_le.mp (quadForm_abs_le_frobNorm (X - Y) v)).2
        linarith [hVge v hv])
    linarith
  rw [abs_le]
  refine ⟨?_, hone A B hA hB⟩
  have hsymm : frobNorm (B - A) = frobNorm (A - B) := by
    unfold frobNorm
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.sub_apply, norm_sub_rev]
  linarith [hone B A hB hA]

/-- **Cauchy interlacing:** for any isometry `V : Matrix (Fin d) (Fin m) ℂ` (`Vᴴ * V = 1`) and
`k : Fin m` with `hk : k.1 < d`, `sortedEigvals (Vᴴ * A * V) k ≤ sortedEigvals A ⟨k.1, hk⟩`. -/
theorem sortedEigval_isometry_le {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (V : Matrix (Fin d) (Fin m) ℂ) (hV : Vᴴ * V = 1)
    (hB : (Vᴴ * A * V).IsHermitian) (k : Fin m) (hk : k.1 < d) :
    sortedEigvals hB k ≤ sortedEigvals hA ⟨k.1, hk⟩ := by
  obtain ⟨U, hUdim, hUge⟩ := exists_subspace_ge_sortedEigval hB k
  let fV : (Fin m → ℂ) →ₗ[ℂ] (Fin d → ℂ) := Matrix.mulVecLin V
  have hinj : Function.Injective fV := by
    intro x y hxy
    have h1 := congrArg Vᴴ.mulVec hxy
    simpa [fV, Matrix.mulVec_mulVec, hV] using h1
  refine le_sortedEigval_of_subspace hA ⟨k.1, hk⟩ (U.map fV) ?_ ?_
  · have hker : LinearMap.ker (fV.domRestrict U) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      exact Subtype.ext (hinj hxy)
    have hdim_eq : Module.finrank ℂ (U.map fV) = Module.finrank ℂ U := by
      have hr : LinearMap.range (fV.domRestrict U) = U.map fV := by
        ext v; simp [Submodule.mem_map, LinearMap.mem_range]
      rw [← hr]
      exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
    rw [hdim_eq, hUdim]
  · rintro _ ⟨u, hu, rfl⟩
    have hq : quadForm A (fV u) = quadForm (Vᴴ * A * V) u := by
      unfold quadForm
      exact congrArg Complex.re (star_mulVec_dotProduct_mulVec V A u)
    have hsn : sqNorm (fV u) = sqNorm u := by
      have h1 : star (V.mulVec u) ⬝ᵥ V.mulVec u = star u ⬝ᵥ u := by
        have h := star_mulVec_dotProduct_mulVec V 1 u
        rw [Matrix.mul_one, hV, Matrix.one_mulVec] at h
        simpa only [Matrix.one_mulVec] using h
      have h2 : ∀ {n : ℕ} (w : Fin n → ℂ), (sqNorm w : ℂ) = star w ⬝ᵥ w := fun w => by
        unfold sqNorm; rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_injective ((h2 (fV u)).trans (h1.trans (h2 u).symm))
    rw [hq, hsn]
    exact hUge u hu

/-! ### 4. Continuity of `matEntropy` and Compactness of Density Matrices -/

theorem continuous_negPLogP : Continuous negPLogP := by
  have heq : negPLogP = fun x : ℝ => if x ≤ 0 then 0 else -(x * Real.log x) / Real.log 2 := by
    funext x; unfold negPLogP log2; split_ifs <;> ring
  rw [heq]
  have hbase : Continuous (fun x : ℝ => Real.negMulLog x / Real.log 2) :=
    Real.continuous_negMulLog.div_const (Real.log 2)
  have hpiece : Continuous (fun x : ℝ => if x ≤ 0 then (0 : ℝ) else Real.negMulLog x / Real.log 2) := by
    refine Continuous.if_le continuous_const hbase continuous_id continuous_const ?_
    intro x hx; rw [hx]; simp [Real.negMulLog]
  convert hpiece using 1
  funext x
  split_ifs <;> simp [Real.negMulLog]

/-- `matEntropy` is continuous on the set of Hermitian `d × d` matrices. -/
theorem continuousOn_matEntropy_hermitian (d : ℕ) :
    ContinuousOn (matEntropy (d := d)) { M : Matrix (Fin d) (Fin d) ℂ | M.IsHermitian } := by
  intro A hA
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  by_cases hd : d = 0
  · subst hd
    filter_upwards [self_mem_nhdsWithin] with B hB
    rw [matEntropy_eq_sum_sortedEigvals hA, matEntropy_eq_sum_sortedEigvals hB]
    simpa using hε
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hδ_k : ∀ k : Fin d, ∃ δ > 0, ∀ y : ℝ, |y - sortedEigvals hA k| < δ →
      |negPLogP y - negPLogP (sortedEigvals hA k)| < ε / d := fun k => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp continuous_negPLogP.continuousAt
      (ε / d) (div_pos hε hd_pos)
    exact ⟨δ, hδ, fun y hy => by simpa [Real.dist_eq] using h hy⟩
  choose δ hδ_pos hδ_spec using hδ_k
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
  let δ_min : ℝ := Finset.univ.inf' hne_fin δ
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff hne_fin).mpr fun k _ => hδ_pos k
  let U : Set (Matrix (Fin d) (Fin d) ℂ) :=
    ⋂ i : Fin d, ⋂ j : Fin d, { B | dist (B i j) (A i j) < δ_min / (d : ℝ) }
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).comp (continuous_apply i) |>.dist continuous_const) continuous_const
  have hA_mem : A ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq, dist_self]
    intro _ _; exact div_pos hδ_min_pos hd_pos
  have hU_nhds : U ∈ 𝓝[ { M : Matrix (Fin d) (Fin d) ℂ | M.IsHermitian } ] A :=
    nhdsWithin_le_nhds (hU_open.mem_nhds hA_mem)
  filter_upwards [hU_nhds, self_mem_nhdsWithin] with B hBU hB
  rw [matEntropy_eq_sum_sortedEigvals hA, matEntropy_eq_sum_sortedEigvals hB, Real.dist_eq]
  have hfrob : frobNorm (B - A) < δ_min := by
    have hentry : ∀ i j : Fin d, ‖(B - A) i j‖ < δ_min / (d : ℝ) := fun i j => by
      have h := Set.mem_iInter.mp (Set.mem_iInter.mp hBU i) j
      simpa [dist_eq_norm, Matrix.sub_apply] using h
    have hsum : ∑ i : Fin d, ∑ j : Fin d, ‖(B - A) i j‖ ^ 2 < δ_min ^ 2 := by
      calc ∑ i : Fin d, ∑ j : Fin d, ‖(B - A) i j‖ ^ 2
          < ∑ _i : Fin d, ∑ _j : Fin d, (δ_min / (d : ℝ)) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩ fun i _ => ?_
            refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩ fun j _ => ?_
            exact sq_lt_sq' (by linarith [norm_nonneg ((B - A) i j), div_pos hδ_min_pos hd_pos]) (hentry i j)
        _ = δ_min ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hd_pos.ne']
    unfold frobNorm
    exact (Real.sqrt_lt' hδ_min_pos).mpr hsum
  calc |∑ k : Fin d, negPLogP (sortedEigvals hB k) - ∑ k : Fin d, negPLogP (sortedEigvals hA k)|
      = |∑ k : Fin d, (negPLogP (sortedEigvals hB k) - negPLogP (sortedEigvals hA k))| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin d, |negPLogP (sortedEigvals hB k) - negPLogP (sortedEigvals hA k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _k : Fin d, (ε / (d : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩ fun k _ => ?_
        have hle_δ : δ_min ≤ δ k := Finset.inf'_le δ (Finset.mem_univ k)
        exact hδ_spec k _ (lt_of_le_of_lt (abs_sortedEigval_sub_le hB hA k) (lt_of_lt_of_le hfrob hle_δ))
    _ = ε := by simp [Finset.sum_const, Fintype.card_fin]; field_simp [hd_pos.ne']

/-- The set of `d × d` density matrices `{ M | M.PosSemidef ∧ M.trace = 1 }` is compact. -/
theorem isCompact_densityMatSet (d : ℕ) :
    IsCompact { M : Matrix (Fin d) (Fin d) ℂ | M.PosSemidef ∧ M.trace = 1 } := by
  let box : Set (Matrix (Fin d) (Fin d) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed { M : Matrix (Fin d) (Fin d) ℂ | M.PosSemidef ∧ M.trace = 1 } := by
    have h_eq : { M : Matrix (Fin d) (Fin d) ℂ | M.PosSemidef ∧ M.trace = 1 } =
        (⋂ i : Fin d, ⋂ j : Fin d, { M : Matrix (Fin d) (Fin d) ℂ | star (M j i) = M i j }) ∩
        (⋂ v : Fin d → ℂ,
          ({ M | 0 ≤ (star v ⬝ᵥ M.mulVec v).re } ∩ { M | 0 = (star v ⬝ᵥ M.mulVec v).im })) ∩
        { M | M.trace = 1 } := by
      ext M
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.le_def,
        Complex.zero_re, Complex.zero_im]
      constructor
      · rintro ⟨⟨hH, hq⟩, htr⟩
        exact ⟨⟨fun i j => by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j, hq⟩, htr⟩
      · rintro ⟨⟨hH, hq⟩, htr⟩
        exact ⟨⟨by ext i j; simpa [Matrix.conjTranspose_apply] using hH i j, hq⟩, htr⟩
    rw [h_eq]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
        ((continuous_apply j).comp (continuous_apply i))
    · refine isClosed_iInter fun v => IsClosed.inter ?_ ?_
      · have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℂ => (star v ⬝ᵥ M.mulVec v).re := by
          unfold dotProduct Matrix.mulVec; fun_prop
        exact isClosed_le continuous_const hc
      · have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℂ => (star v ⬝ᵥ M.mulVec v).im := by
          unfold dotProduct Matrix.mulVec; fun_prop
        exact isClosed_eq continuous_const hc
    · have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℂ => M.trace := by
        unfold Matrix.trace Matrix.diag; fun_prop
      exact isClosed_eq hc continuous_const
  refine hbox.of_isClosed_subset hclosed ?_
  intro M ⟨hpsd, htr⟩ i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  -- Diagonal entries are nonnegative real and sum to 1, so `0 ≤ (M k k).re ≤ 1`
  have hdiag_nn : ∀ k : Fin d, 0 ≤ (M k k).re ∧ (M k k).im = 0 := fun k => by
    let ek : Fin d → ℂ := fun l => if l = k then 1 else 0
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ek
    have hval : star ek ⬝ᵥ M.mulVec ek = M k k := by
      simp [dotProduct, Matrix.mulVec, ek]
    rw [hval, Complex.le_def] at hq
    exact ⟨hq.1, hq.2.symm⟩
  have hdiag_le1 : ∀ k : Fin d, (M k k).re ≤ 1 := fun k => by
    have hsum : ∑ l : Fin d, (M l l).re = 1 := by
      have := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag] using this
    have hle : (M k k).re ≤ ∑ l : Fin d, (M l l).re :=
      Finset.single_le_sum (fun l _ => (hdiag_nn l).1) (Finset.mem_univ k)
    linarith
  by_cases h0 : M i j = 0
  · simp [h0]
  · by_cases hij : i = j
    · subst hij
      have hnorm : ‖M i i‖ = (M i i).re := by
        have him := (hdiag_nn i).2
        have hre := (hdiag_nn i).1
        have hsq : ‖M i i‖ ^ 2 = (M i i).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
        nlinarith [norm_nonneg (M i i)]
      rw [hnorm]; exact hdiag_le1 i
    · let α : ℂ := - (star (M i j) / (‖M i j‖ : ℂ))
      let v : Fin d → ℂ := fun l => if l = i then 1 else if l = j then α else 0
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
      have hre : 0 ≤ (star v ⬝ᵥ M.mulVec v).re := (Complex.le_def.mp hq).1
      have hα_norm : ‖α‖ = 1 := by
        dsimp only [α]
        rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      have hMji : M j i = star (M i j) := by
        have := congrFun (congrFun hpsd.1.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hval : star v ⬝ᵥ M.mulVec v = M i i + M j j * (star α * α) + M i j * α + M j i * star α := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
        have hsum_i : ∀ a : Fin d, (∑ b : Fin d, M a b * (if b = i then 1 else if b = j then α else 0)) =
            M a i + M a j * α := fun a => by
          have h1 : ∀ b : Fin d, M a b * (if b = i then 1 else if b = j then α else 0) =
              (if b = i then M a i else 0) + (if b = j then M a j * α else 0) := fun b => by
            by_cases hbi : b = i
            · subst hbi; simp [hij]
            · by_cases hbj : b = j
              · subst hbj; simp [hbi]
              · simp [hbi, hbj]
          simp_rw [h1]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hsum_i]
        have h2 : ∀ a : Fin d, star (if a = i then (1 : ℂ) else if a = j then α else 0) * (M a i + M a j * α) =
            (if a = i then M i i + M i j * α else 0) +
            (if a = j then star α * (M j i + M j j * α) else 0) := fun a => by
          by_cases hai : a = i
          · subst hai; simp [hij]
          · by_cases haj : a = j
            · subst haj; simp [hai]
            · simp [hai, haj]
        simp_rw [h2]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hα_sq : star α * α = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; norm_num
      have hMij_α : M i j * α = -(‖M i j‖ : ℂ) := by
        dsimp only [α]
        have hn : (‖M i j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
        set z := M i j
        rw [mul_neg, mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
        field_simp [hn]
      have hMji_α : M j i * star α = -(‖M i j‖ : ℂ) := by
        have h1 : M j i * star α = star (M i j * α) := by
          rw [hMji, star_mul', mul_comm]
        rw [h1, hMij_α]; simp
      rw [hval, hα_sq, hMij_α, hMji_α] at hre
      simp only [mul_one, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
      have hsum2 : (M i i).re + (M j j).re ≤ 1 := by
        have hsum : ∑ l : Fin d, (M l l).re = 1 := by
          have := congrArg Complex.re htr
          simpa [Matrix.trace, Matrix.diag] using this
        have hsub : (M i i).re + (M j j).re = ∑ l ∈ ({i, j} : Finset (Fin d)), (M l l).re := by
          rw [Finset.sum_pair hij]
        rw [hsub, ← hsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => (hdiag_nn l).1)
      linarith

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
