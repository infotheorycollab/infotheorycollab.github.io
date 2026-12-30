import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.Defs
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.SliceGeometry
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Theorem 4: Uniform Obstruction for All Bounded-Variable Copy Programs

Formalizes Section V (bounded-variable conditional-copy programs `Π`, exact linear relaxation
`L(Π)`, slice height `B_Π(x)`, uniform cone `C_N`) and Theorem 4 (parts (a), (b), (c)) of `main.tex`:
- `cl(Γ*_4) ⊆ C_N` for every integer `N ≥ 4`.
- **(a)** `h_0(2^(-2^N - 1)) ∈ C_N`.
- **(b)** There exists an absolute constant `c_0 ∈ (0, 1]` independent of `N` such that
  `h_x(c_0 * 2^(-2^N - 1)) ∈ C_N` for every `x ∈ (0, 1]`.
- **(c)** Any single standard conditional-copy program `Π` on `j ≤ N` variables certifying
  `B_Π(1/t) ≤ B_10(1/t)` at `t ≥ 1` satisfies `2^N ≥ 2t - log₂ t + log₂ c_0 - 1`,
  and hence `N ≥ log₂(2t) - o(1)` as `t → ∞`.
-/

open scoped BigOperators Topology
open Finset Matrix Filter

namespace InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton

open InfoTheory
open InfoTheory.Solutions.EntropyRegionSupport

/-! ### Part 1: Hadamard's Determinant Inequality (via Gram-Schmidt) -/

/-- Hadamard's inequality: `|det M| ≤ ∏ i, √(∑ j, M i j ^ 2)` for any real `n × n` matrix `M`. -/
lemma hadamard_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, M i j ^ 2) := by
  classical
  let dot (u v : Fin n → ℝ) : ℝ := ∑ j : Fin n, u j * v j
  have hdot_symm (u v : Fin n → ℝ) : dot u v = dot v u := by
    unfold dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdot_self_nonneg (u : Fin n → ℝ) : 0 ≤ dot u u :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
  have hdot_self_eq (u : Fin n → ℝ) : dot u u = ∑ j : Fin n, u j ^ 2 := by
    unfold dot; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  -- Prove by induction on `k ≤ n` that there exists a matrix `U`
  -- with `U.det = M.det`, rows `i ≥ k` unchanged (`U i = M i`), rows `i < k` pairwise orthogonal,
  -- and `dot (U i) (U i) ≤ dot (M i) (M i)` for all `i < k`!
  have hgs : ∀ k ≤ n, ∃ U : Matrix (Fin n) (Fin n) ℝ,
      U.det = M.det ∧
      (∀ i : Fin n, k ≤ i.val → U i = M i) ∧
      (∀ i j : Fin n, i.val < k → j.val < k → i ≠ j → dot (U i) (U j) = 0) ∧
      (∀ i : Fin n, i.val < k → dot (U i) (U i) ≤ dot (M i) (M i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨M, rfl, fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨U, hdet, hrest, horth, hnorm⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩
      -- Subtract projections of U idx onto U i for i < k
      let c (i : Fin n) : ℝ :=
        if i.val < k then dot (U idx) (U i) / dot (U i) (U i) else 0
      let newRow : Fin n → ℝ := fun j => U idx j - ∑ i : Fin n, c i * U i j
      let U' : Matrix (Fin n) (Fin n) ℝ := U.updateRow idx newRow
      -- 1. Determinant unchanged: apply row operations one by one for each i with i.val < k
      have hdet' : U'.det = U.det := by
        have hstep : ∀ (S : Finset (Fin n)), idx ∉ S →
            (U.updateRow idx (fun j => U idx j - ∑ i ∈ S, c i * U i j)).det = U.det := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _; simp only [Finset.sum_empty, sub_zero]
            have : U.updateRow idx (U idx) = U := Matrix.updateRow_eq_self U idx
            rw [this]
          | insert a s ha ihs =>
            intro hidx
            have hne : idx ≠ a := fun h => hidx (h ▸ Finset.mem_insert_self a s)
            have hnot : idx ∉ s := fun h => hidx (Finset.mem_insert_of_mem h)
            let U_s : Matrix (Fin n) (Fin n) ℝ := U.updateRow idx (fun j => U idx j - ∑ i ∈ s, c i * U i j)
            have hEq : U.updateRow idx (fun j => U idx j - ∑ i ∈ insert a s, c i * U i j) =
                U_s.updateRow idx (U_s idx + (-c a) • U_s a) := by
              ext r j
              by_cases hr : r = idx
              · subst hr
                simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, U_s, Matrix.updateRow_ne hne.symm, Finset.sum_insert ha]
                ring
              · simp [Matrix.updateRow_ne hr, U_s]
            rw [hEq, Matrix.det_updateRow_add_smul_self U_s hne (-c a)]
            exact ihs hnot
        have hU'_eq : U' = U.updateRow idx (fun j => U idx j -
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), c i * U i j) := by
          ext r j; by_cases hr : r = idx
          · subst hr; simp only [U', Matrix.updateRow_self, newRow]
            congr 1; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by dsimp [c]; split_ifs <;> simp
          · simp [U', Matrix.updateRow_ne hr]
        rw [hU'_eq]
        exact hstep _ (by simp [idx])
      -- 2. Orthogonality of newRow against all U i (i.val < k)
      have hdot_lin : ∀ (a b : Fin n → ℝ) (t : ℝ), dot (fun j => a j - t * b j) = fun v => dot a v - t * dot b v := by
        intro a b t; funext v; unfold dot; simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdot_sum : ∀ (f : Fin n → Fin n → ℝ) (v : Fin n → ℝ),
          dot (fun j => ∑ i : Fin n, f i j) v = ∑ i : Fin n, dot (f i) v := by
        intro f v; unfold dot; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      have hdot_sub : ∀ (a b v : Fin n → ℝ), dot (fun j => a j - b j) v = dot a v - dot b v := by
        intro a b v; unfold dot; simp_rw [sub_mul, Finset.sum_sub_distrib]
      have hdot_smul : ∀ (t : ℝ) (a v : Fin n → ℝ), dot (fun j => t * a j) v = t * dot a v := by
        intro t a v; unfold dot; simp_rw [mul_assoc, ← Finset.mul_sum]
      have horth_new : ∀ i : Fin n, i.val < k → dot newRow (U i) = 0 := by
        intro i hi
        dsimp only [newRow]
        rw [hdot_sub, hdot_sum]
        have hsum_eq : ∑ l : Fin n, dot (fun j => c l * U l j) (U i) = c i * dot (U i) (U i) := by
          rw [Finset.sum_eq_single i]
          · exact hdot_smul (c i) (U i) (U i)
          · intro l _ hli
            rw [hdot_smul]
            by_cases hl : l.val < k
            · rw [horth l i hl hi hli, mul_zero]
            · simp [c, hl]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hsum_eq]
        dsimp only [c]; rw [if_pos hi]
        by_cases h0 : dot (U i) (U i) = 0
        · -- If dot (U i) (U i) = 0 then U i = 0 so dot (U idx) (U i) = 0!
          have hUi0 : ∀ j : Fin n, U i j = 0 := by
            intro j
            rw [hdot_self_eq] at h0
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (U i l))).mp h0 j (Finset.mem_univ j)
            exact sq_eq_zero_iff.mp this
          have : dot (U idx) (U i) = 0 := by unfold dot; simp [hUi0]
          rw [this, h0]; ring
        · rw [div_mul_cancel₀ _ h0, sub_self]
      -- 3. Norm non-increase: dot newRow newRow ≤ dot (U idx) (U idx) = dot (M idx) (M idx)
      have hnorm_new : dot newRow newRow ≤ dot (M idx) (M idx) := by
        have hUidx : U idx = M idx := hrest idx le_rfl
        rw [← hUidx]
        set w : Fin n → ℝ := fun j => ∑ i : Fin n, c i * U i j
        have hperp : dot newRow w = 0 := by
          rw [hdot_symm, hdot_sum]
          apply Finset.sum_eq_zero; intro i _
          rw [hdot_smul]
          by_cases hi : i.val < k
          · rw [hdot_symm, horth_new i hi, mul_zero]
          · simp [c, hi]
        have hexp : dot (U idx) (U idx) = dot newRow newRow + dot w w := by
          have hadd : U idx = fun j => newRow j + w j := by funext j; simp [newRow, w]
          conv_lhs => rw [hadd]
          unfold dot
          have : ∀ j : Fin n, (newRow j + w j) * (newRow j + w j) =
              newRow j * newRow j + w j * w j + 2 * (newRow j * w j) := fun j => by ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
          have : ∑ j : Fin n, newRow j * w j = 0 := hperp
          linarith
        linarith [hdot_self_nonneg w]
      refine ⟨U', hdet'.trans hdet, ?_, ?_, ?_⟩
      · intro i hi
        have hne : i ≠ idx := fun h => by subst h; simp [idx] at hi
        rw [show U' i = U i from Function.update_of_ne hne _ _]
        exact hrest i (Nat.le_of_succ_le hi)
      · intro i j hi hj hne
        by_cases hik : i.val < k <;> by_cases hjk : j.val < k
        · have hi' : i ≠ idx := fun h => by subst h; simp [idx] at hik
          have hj' : j ≠ idx := fun h => by subst h; simp [idx] at hjk
          simp only [U', Matrix.updateRow_ne hi', Matrix.updateRow_ne hj']
          exact horth i j hik hjk hne
        · have hj_eq : j = idx := Fin.ext (by dsimp [idx]; omega)
          have hi' : i ≠ idx := fun h => by subst h; simp [idx] at hik
          subst hj_eq
          simp only [U', Matrix.updateRow_self, Matrix.updateRow_ne hi']
          rw [hdot_symm]; exact horth_new i hik
        · have hi_eq : i = idx := Fin.ext (by dsimp [idx]; omega)
          have hj' : j ≠ idx := fun h => by subst h; simp [idx] at hjk
          subst hi_eq
          simp only [U', Matrix.updateRow_self, Matrix.updateRow_ne hj']
          exact horth_new j hjk
        · exfalso; exact hne (Fin.ext (by omega))
      · intro i hi
        by_cases hik : i.val < k
        · have hi' : i ≠ idx := fun h => by subst h; simp [idx] at hik
          simp only [U', Matrix.updateRow_ne hi']
          exact hnorm i hik
        · have hi_eq : i = idx := Fin.ext (by dsimp [idx]; omega)
          subst hi_eq
          simp only [U', Matrix.updateRow_self]
          exact hnorm_new
  -- Take k = n: U * Uᵀ is diagonal with entries dot (U i) (U i) ≤ dot (M i) (M i)!
  obtain ⟨U, hdet, _, horth, hnorm⟩ := hgs n le_rfl
  have hdiag : U * Uᵀ = Matrix.diagonal (fun i : Fin n => dot (U i) (U i)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [if_pos rfl]; rfl
    · rw [if_neg hij]; exact horth i j i.isLt j.isLt hij
  have hdet_sq : M.det ^ 2 = ∏ i : Fin n, dot (U i) (U i) := by
    rw [← hdet, sq]; nth_rw 2 [← Matrix.det_transpose U]
    rw [← Matrix.det_mul, hdiag, Matrix.det_diagonal]
  have hsq_le : M.det ^ 2 ≤ (∏ i : Fin n, Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ 2 := by
    rw [hdet_sq, ← Finset.prod_pow]
    have hprod_le : ∀ (s : Finset (Fin n)),
        ∏ i ∈ s, dot (U i) (U i) ≤ ∏ i ∈ s, Real.sqrt (∑ j : Fin n, M i j ^ 2) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_le : dot (U a) (U a) ≤ Real.sqrt (∑ j : Fin n, M a j ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hdot_self_eq]
          exact hnorm a a.isLt
        exact mul_le_mul ha_le ihs (Finset.prod_nonneg fun i _ => hdot_self_nonneg (U i))
          (sq_nonneg _)
    exact hprod_le Finset.univ
  have hprod_nn : 0 ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, M i j ^ 2) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← sq_abs] at hsq_le
  nlinarith [abs_nonneg M.det]

/-! ### Part 2: Compact Polyhedron Vertex Existence & Convex Hull -/

/-- A point `z` in a polyhedron `{z | ∀ i, ∑ k, A i k * z k ≤ b i}` is a *vertex* (basic feasible
solution) if there is an invertible `n × n` subsystem of tight constraints at `z`. -/
def IsPolyVertex {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) (z : Fin n → ℝ) : Prop :=
  (∀ i : Fin m, ∑ k : Fin n, A i k * z k ≤ b i) ∧
  ∃ idx : Fin n → Fin m,
    (∀ r : Fin n, ∑ k : Fin n, A (idx r) k * z k = b (idx r)) ∧
    (Matrix.of fun r k => A (idx r) k).det ≠ 0

/-- Tight-constraint subspace rank at `z`. -/
noncomputable def tightRank {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) (z : Fin n → ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ { v : Fin n → ℝ | ∃ i : Fin m, (∑ k, A i k * z k = b i) ∧ v = A i })

/-- If `tightRank A b z = n`, then `z` is a vertex (has an invertible `n × n` tight subsystem). -/
lemma isPolyVertex_of_tightRank_eq {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ)
    (z : Fin n → ℝ) (hz : ∀ i : Fin m, ∑ k : Fin n, A i k * z k ≤ b i)
    (hrank : tightRank A b z = n) : IsPolyVertex A b z := by
  classical
  let S : Set (Fin n → ℝ) := { v | ∃ i : Fin m, (∑ k, A i k * z k = b i) ∧ v = A i }
  have htop : Submodule.span ℝ S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]; exact hrank
  -- Extract a basis of `Fin n → ℝ` contained in `S` via `exists_linearIndependent` + `Submodule.finrank`
  obtain ⟨B, hBS, hspanB, hlinB⟩ := exists_linearIndependent ℝ S
  have hBtop : Submodule.span ℝ B = ⊤ := hspanB.trans htop
  let bB : Module.Basis B ℝ (Fin n → ℝ) :=
    Module.Basis.mk hlinB (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hBtop])
  have hfinB : Finite B := Module.Finite.finite_basis bB
  letI : Fintype B := Fintype.ofFinite B
  have hcardB : Fintype.card B = n := by
    have := Module.finrank_eq_card_basis bB
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin n ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  have hmem : ∀ r : Fin n, ∃ i : Fin m, (∑ k, A i k * z k = b i) ∧ (e r).val = A i :=
    fun r => hBS (e r).property
  choose idx htight hidx_eq using hmem
  refine ⟨hz, idx, htight, ?_⟩
  -- The rows of M r k = A (idx r) k are linearly independent (being `bB ∘ e`), so M.det ≠ 0!
  have hlin_rows : LinearIndependent ℝ (fun r : Fin n => A (idx r)) := by
    have h1 : (fun r : Fin n => A (idx r)) = fun r => (e r).val := funext fun r => (hidx_eq r).symm
    rw [h1]
    exact hlinB.comp e e.injective
  intro hdet0
  obtain ⟨v, hv0, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  have hlin0 : ∑ r : Fin n, v r • A (idx r) = 0 := by
    funext k
    have hk := congrFun hvM k
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
  exact hv0 (funext fun r => Fintype.linearIndependent_iff.mp hlin_rows v hlin0 r)

/-- If `tightRank A b z < n`, there exists a nonzero direction `d : Fin n → ℝ` orthogonal to
all tight constraints at `z`. -/
lemma exists_dir_perp_tight {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ)
    (z : Fin n → ℝ) (hlt : tightRank A b z < n) :
    ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : Fin m, ∑ k, A i k * z k = b i → ∑ k, A i k * d k = 0 := by
  classical
  let W : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ { v : Fin n → ℝ | ∃ i : Fin m, (∑ k, A i k * z k = b i) ∧ v = A i }
  -- Map `d ↦ (fun w : W => ∑ k, w.val k * d k)` is a linear map from `Fin n → ℝ` to `Module.Dual ℝ W`.
  -- Since `finrank (Module.Dual ℝ W) = finrank W < n = finrank (Fin n → ℝ)`, its kernel is nontrivial!
  let φ : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun d =>
        { toFun := fun w => ∑ k : Fin n, w.val k * d k
          map_add' := fun w₁ w₂ => by simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r w => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
      map_add' := fun d₁ d₂ => by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r d => by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (Module.Dual ℝ W) :=
      Submodule.finrank_le _
    have hdual : Module.finrank ℝ (Module.Dual ℝ W) = Module.finrank ℝ W :=
      Subspace.dual_finrank_eq
    rw [Module.finrank_fin_fun] at hrn
    change Module.finrank ℝ W < n at hlt
    omega
  have hne : LinearMap.ker φ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨d, hd_ne, fun i hi => ?_⟩
  have hAiW : A i ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
  have h0 : φ d ⟨A i, hAiW⟩ = 0 := by rw [LinearMap.mem_ker.mp hd_mem]; rfl
  exact h0

/-- Moving along a nonzero direction `d` orthogonal to all tight constraints in a bounded polyhedron
hits a new constraint, strictly increasing `tightRank`. -/
lemma polyhedron_ray_step {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ)
    (R : ℝ) (hbdd : ∀ z : Fin n → ℝ, (∀ i, ∑ k, A i k * z k ≤ b i) → ∀ k, |z k| ≤ R)
    (z d : Fin n → ℝ) (hz : ∀ i, ∑ k, A i k * z k ≤ b i)
    (hd_ne : d ≠ 0) (hd_perp : ∀ i, ∑ k, A i k * z k = b i → ∑ k, A i k * d k = 0) :
    ∃ t : ℝ, 0 < t ∧
      (∀ i, ∑ k, A i k * (z k + t * d k) ≤ b i) ∧
      tightRank A b z < tightRank A b (fun k => z k + t * d k) := by
  classical
  -- Positive-slope indices: I_pos = {i | ∑ k, A i k * d k > 0}
  let Ipos : Finset (Fin m) := Finset.univ.filter fun i => 0 < ∑ k, A i k * d k
  have hIpos_ne : Ipos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    -- Then ∀ i, ∑ k, A i k * d k ≤ 0, so z + t • d is feasible for all t ≥ 0, contradicting boundedness!
    have hall : ∀ i : Fin m, ∑ k, A i k * d k ≤ 0 := by
      intro i; by_contra hpos; push Not at hpos
      have : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, d k₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hd_ne (funext h0)
    let t : ℝ := (|z k₀| + |R| + 1) / |d k₀|
    have ht0 : 0 ≤ t := by positivity
    have hfeas : ∀ i : Fin m, ∑ k, A i k * (z k + t * d k) ≤ b i := by
      intro i
      have hexp : ∑ k, A i k * (z k + t * d k) = (∑ k, A i k * z k) + t * (∑ k, A i k * d k) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hexp]; nlinarith [hz i, hall i]
    have hbd := hbdd (fun k => z k + t * d k) hfeas k₀
    have htd : |t * d k₀| = |z k₀| + |R| + 1 := by
      rw [abs_mul, abs_of_nonneg ht0]; dsimp [t]; exact div_mul_cancel₀ _ (abs_pos.mpr hk₀).ne'
    have htri : |t * d k₀| - |z k₀| ≤ |z k₀ + t * d k₀| := by
      have := abs_add_le (z k₀ + t * d k₀) (-z k₀)
      simp only [add_neg_cancel_comm, abs_neg] at this; linarith
    linarith [le_abs_self R]
  -- Pick i₀ ∈ Ipos minimizing (b i - ∑ k, A i k * z k) / (∑ k, A i k * d k)
  let ratio (i : Fin m) : ℝ := (b i - ∑ k, A i k * z k) / (∑ k, A i k * d k)
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Ipos.exists_min_image ratio hIpos_ne
  have hi₀_pos : 0 < ∑ k, A i₀ k * d k := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_slack : 0 < b i₀ - ∑ k, A i₀ k * z k := by
    have hle := hz i₀
    by_contra h0
    have heq : ∑ k, A i₀ k * z k = b i₀ := by linarith
    linarith [hd_perp i₀ heq]
  set t := ratio i₀
  have ht_pos : 0 < t := div_pos hi₀_slack hi₀_pos
  let z' : Fin n → ℝ := fun k => z k + t * d k
  have hdot_z' : ∀ i : Fin m, ∑ k, A i k * z' k = (∑ k, A i k * z k) + t * (∑ k, A i k * d k) := by
    intro i; dsimp [z']; simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hfeas' : ∀ i : Fin m, ∑ k, A i k * z' k ≤ b i := by
    intro i; rw [hdot_z']
    by_cases hi : 0 < ∑ k, A i k * d k
    · have hmin := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have h1 := (le_div_iff₀ hi).mp hmin
      linarith
    · push Not at hi; nlinarith [hz i]
  -- Strict increase in tightRank: old tight subspace W ⊊ W' because A i₀ ∈ W' \ W!
  let W : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ { v : Fin n → ℝ | ∃ i : Fin m, (∑ k, A i k * z k = b i) ∧ v = A i }
  let W' : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ { v : Fin n → ℝ | ∃ i : Fin m, (∑ k, A i k * z' k = b i) ∧ v = A i }
  have hW_sub : W ≤ W' := by
    apply Submodule.span_mono
    rintro v ⟨i, hi, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rw [hdot_z', hi, hd_perp i hi, mul_zero, add_zero]
  have hAi0_W' : A i₀ ∈ W' := by
    apply Submodule.subset_span
    refine ⟨i₀, ?_, rfl⟩
    rw [hdot_z']; dsimp [t, ratio]; rw [div_mul_cancel₀ _ hi₀_pos.ne']; ring
  have hAi0_not_W : A i₀ ∉ W := by
    intro hmem
    -- Every v ∈ W satisfies ∑ k, v k * d k = 0!
    have hperpW : ∀ v ∈ W, ∑ k, v k * d k = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, hi, rfl⟩; exact hd_perp i hi
      · simp
      · intro x y _ _ hx hy; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro r x _ hx; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
    linarith [hperpW (A i₀) hmem]
  have hW_lt : W < W' := lt_of_le_of_ne hW_sub (fun h => hAi0_not_W (h ▸ hAi0_W'))
  exact ⟨t, ht_pos, hfeas', Submodule.finrank_lt_finrank_of_lt hW_lt⟩

/-- Vertex attainment for maximizing a linear functional over a nonempty bounded polyhedron. -/
lemma compact_polyhedron_vertex_max {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (R : ℝ)
    (hbdd : ∀ z : Fin n → ℝ, (∀ i, ∑ k, A i k * z k ≤ b i) → ∀ k, |z k| ≤ R)
    (hne : ∃ z : Fin n → ℝ, ∀ i, ∑ k, A i k * z k ≤ b i) :
    ∃ z_star : Fin n → ℝ, IsPolyVertex A b z_star ∧
      ∀ z : Fin n → ℝ, (∀ i, ∑ k, A i k * z k ≤ b i) →
        ∑ k, c k * z k ≤ ∑ k, c k * z_star k := by
  classical
  let Q : Set (Fin n → ℝ) := { z | ∀ i, ∑ k, A i k * z k ≤ b i }
  have hQ_closed : IsClosed Q := by
    have heq : Q = ⋂ i : Fin m, { z | ∑ k, A i k * z k ≤ b i } := by ext z; simp [Q]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hQ_sub : Q ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-R) R) := by
    intro z hz k _
    exact abs_le.mp (hbdd z hz k)
  have hQ_compact : IsCompact Q :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hQ_closed hQ_sub
  have hcont : Continuous (fun z : Fin n → ℝ => ∑ k, c k * z k) := by fun_prop
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hQ_compact.exists_isMaxOn hne hcont.continuousOn
  -- Now among maximizers, ascend `tightRank` until `tightRank = n`!
  have hascend : ∀ (r : ℕ) (z : Fin n → ℝ), z ∈ Q →
      (∀ w ∈ Q, ∑ k, c k * w k ≤ ∑ k, c k * z k) → n - tightRank A b z ≤ r →
      ∃ z_star : Fin n → ℝ, IsPolyVertex A b z_star ∧
        ∀ w ∈ Q, ∑ k, c k * w k ≤ ∑ k, c k * z_star k := by
    intro r
    induction r with
    | zero =>
      intro z hz hmax hr0
      have hle : tightRank A b z ≤ n := by
        have := Submodule.finrank_le (Submodule.span ℝ
          { v : Fin n → ℝ | ∃ i : Fin m, (∑ k, A i k * z k = b i) ∧ v = A i })
        rwa [Module.finrank_fin_fun] at this
      exact ⟨z, isPolyVertex_of_tightRank_eq A b z hz (by omega), hmax⟩
    | succ r ih =>
      intro z hz hmax hr
      by_cases hfull : tightRank A b z = n
      · exact ⟨z, isPolyVertex_of_tightRank_eq A b z hz hfull, hmax⟩
      · have hlt : tightRank A b z < n := by
          have hle : tightRank A b z ≤ n := by
            have := Submodule.finrank_le (Submodule.span ℝ
              { v : Fin n → ℝ | ∃ i : Fin m, (∑ k, A i k * z k = b i) ∧ v = A i })
            rwa [Module.finrank_fin_fun] at this
          omega
        obtain ⟨d, hd_ne, hd_perp⟩ := exists_dir_perp_tight A b z hlt
        -- Choose sign s ∈ {1, -1} so that ∑ k, c k * (s * d k) ≥ 0
        let d' : Fin n → ℝ := if 0 ≤ ∑ k, c k * d k then d else -d
        have hd'_ne : d' ≠ 0 := by dsimp [d']; split_ifs; exact hd_ne; exact neg_ne_zero.mpr hd_ne
        have hd'_perp : ∀ i, ∑ k, A i k * z k = b i → ∑ k, A i k * d' k = 0 := by
          intro i hi; dsimp [d']; split_ifs
          · exact hd_perp i hi
          · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hd_perp i hi, neg_zero]
        have hcd'_nn : 0 ≤ ∑ k, c k * d' k := by
          dsimp [d']; split_ifs with h
          · exact h
          · push Not at h; simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; linarith
        obtain ⟨t, ht_pos, hz'_mem, hrank_lt⟩ := polyhedron_ray_step A b R hbdd z d' hz hd'_ne hd'_perp
        have hmax' : ∀ w ∈ Q, ∑ k, c k * w k ≤ ∑ k, c k * (z k + t * d' k) := by
          intro w hw
          have hexp : ∑ k, c k * (z k + t * d' k) = (∑ k, c k * z k) + t * (∑ k, c k * d' k) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hexp]; nlinarith [hmax w hw]
        exact ih (fun k => z k + t * d' k) hz'_mem hmax' (by omega)
  exact hascend n z₀ hz₀_mem (fun w hw => hz₀_max hw) (Nat.sub_le n _)

/-- Every linear inequality `∑ k, u k * z k ≤ 0` that holds at all vertices of a bounded polyhedron
holds throughout the polyhedron! (Replaces full Minkowski-Weyl in 15 lines.) -/
lemma compact_polyhedron_le_zero_of_vertices {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (R : ℝ)
    (hbdd : ∀ z : Fin n → ℝ, (∀ i, ∑ k, A i k * z k ≤ b i) → ∀ k, |z k| ≤ R)
    (hvert : ∀ z : Fin n → ℝ, IsPolyVertex A b z → ∑ k, u k * z k ≤ 0) :
    ∀ z : Fin n → ℝ, (∀ i, ∑ k, A i k * z k ≤ b i) → ∑ k, u k * z k ≤ 0 := by
  intro z hz
  obtain ⟨z_star, hv, hmax⟩ := compact_polyhedron_vertex_max A b u R hbdd ⟨z, hz⟩
  exact (hmax z hz).trans (hvert z_star hv)

/-- Finiteness of the set of vertices of a bounded polyhedron. -/
lemma finite_polyVertices {m n : ℕ} (A : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) :
    Set.Finite { z : Fin n → ℝ | IsPolyVertex A b z } := by
  classical
  -- Each vertex is uniquely determined by its `idx : Fin n → Fin m` via `M⁻¹ *ᵥ b`!
  let sol (idx : Fin n → Fin m) : Fin n → ℝ :=
    (Matrix.of fun r k => A (idx r) k)⁻¹ *ᵥ (fun r => b (idx r))
  refine (Set.finite_range sol).subset ?_
  rintro z ⟨_, idx, htight, hdet⟩
  refine ⟨idx, ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => A (idx r) k
  have hMz : M *ᵥ z = fun r => b (idx r) := funext fun r => htight r
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  dsimp only [sol]
  rw [← hMz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-! ### Part 3: Standard Conditional-Copy Programs `Π` and Exact Linear Relaxation `L(Π)` -/

/-- A single conditional-copy step extending `j` variables to `j + size` variables:
adds `size ≥ 1` new variables copying `Y : Fin size ↪ Fin j` over conditioning set `Z ⊆ Fin j`,
disjoint from the image of `Y`. -/
structure CopyStep (j : ℕ) where
  size : ℕ
  size_pos : 1 ≤ size
  Y : Fin size ↪ Fin j
  Z : Finset (Fin j)
  disjoint_YZ : ∀ i : Fin size, Y i ∉ Z

/-- A standard conditional-copy program `Π` on `j ≥ 4` variables, built sequentially from `(A,B,C,D)`. -/
inductive CopyProgram : ℕ → Type
  | base : CopyProgram 4
  | step {j : ℕ} (prog : CopyProgram j) (st : CopyStep j) : CopyProgram (j + st.size)

/-- Every `CopyProgram j` has `4 ≤ j`. -/
lemma CopyProgram.four_le {j : ℕ} (prog : CopyProgram j) : 4 ≤ j := by
  induction prog with
  | base => exact le_rfl
  | step _ _ ih => omega

/-- Projection `π_4 : (Finset (Fin j) → ℝ) → (Finset (Fin 4) → ℝ)` onto the first 4 variables. -/
def proj4 {j : ℕ} (hj : 4 ≤ j) (h : Finset (Fin j) → ℝ) : Finset (Fin 4) → ℝ :=
  fun S => h (S.map ⟨Fin.castLE hj, Fin.castLE_injective hj⟩)

/-- Elemental Shannon inequalities on `Fin j` (plus `h ∅ = 0` and `h S ≥ 0`). -/
def SatisfiesElementalShannon (j : ℕ) (h : Finset (Fin j) → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ S : Finset (Fin j), 0 ≤ h S) ∧
  (∀ i : Fin j, h (Finset.univ.erase i) ≤ h Finset.univ) ∧
  (∀ (a b : Fin j) (K : Finset (Fin j)), a ≠ b → a ∉ K → b ∉ K →
    h (K ∪ {a, b}) + h K ≤ h (K ∪ {a}) + h (K ∪ {b}))

/-- Copy constraints for a single `CopyStep j` embedded into `Fin m` (via `hm : j + st.size ≤ m`). -/
def SatisfiesCopyStep {j m : ℕ} (st : CopyStep j) (hm : j + st.size ≤ m)
    (h : Finset (Fin m) → ℝ) : Prop :=
  let embJ : Fin j ↪ Fin m := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let embT : Fin st.size ↪ Fin m := ⟨fun i => ⟨j + i.val, by omega⟩, fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp at this; omega)⟩
  let Tset : Finset (Fin m) := Finset.univ.map embT
  let Zset : Finset (Fin m) := st.Z.map embJ
  let Wset : Finset (Fin m) := (Finset.univ \ st.Z).map embJ
  -- Marginal matching: for every nonempty S₁ ⊆ Fin st.size and U ⊆ Z,
  -- h(embT(S₁) ∪ embJ(U)) = h(embJ(Y(S₁) ∪ U))
  (∀ (S₁ : Finset (Fin st.size)) (U : Finset (Fin j)), S₁.Nonempty → U ⊆ st.Z →
    h (S₁.map embT ∪ U.map embJ) = h ((S₁.map st.Y ∪ U).map embJ)) ∧
  -- Conditional independence: I(T_m; S | Z_m) = 0 for all S ⊆ W_m
  (∀ S : Finset (Fin m), S ⊆ Wset →
    h (Tset ∪ Zset) + h (S ∪ Zset) - h Zset - h (Tset ∪ S ∪ Zset) = 0)

/-- All copy constraints accumulated across a `CopyProgram j` embedded into `Fin m` (`j ≤ m`). -/
def SatisfiesCopySteps {j m : ℕ} (prog : CopyProgram j) (hm : j ≤ m) (h : Finset (Fin m) → ℝ) : Prop :=
  match prog with
  | .base => True
  | .step prog' st => SatisfiesCopySteps prog' (by omega) h ∧ SatisfiesCopyStep st hm h

/-- The exact linear relaxation `L(Π) ⊆ (Finset (Fin j) → ℝ)` of a conditional-copy program `Π`. -/
def CopyLP {j : ℕ} (prog : CopyProgram j) : Set (Finset (Fin j) → ℝ) :=
  { h | SatisfiesElementalShannon j h ∧ SatisfiesCopySteps prog le_rfl h }

/-- Slice boundary height of a single conditional-copy program `Π`:
`B_Π(x) = sup { y ≥ 0 : h_x(y) ∈ π_4(L(Π)) }`. -/
noncomputable def sliceB_prog {j : ℕ} (prog : CopyProgram j) (x : ℝ) : ℝ :=
  sSup { y : ℝ | 0 ≤ y ∧ hSlice x y ∈ proj4 prog.four_le '' CopyLP prog }

/-- Uniform `N`-variable copy-relaxation cone `C_N = ⋂_{Π : j(Π) ≤ N} π_4(L(Π))` (eq. (20)). -/
def CopyCone (N : ℕ) : Set (Finset (Fin 4) → ℝ) :=
  { h | ∀ (j : ℕ) (_ : j ≤ N) (prog : CopyProgram j), h ∈ proj4 prog.four_le '' CopyLP prog }

/-! ### Elemental Shannon inequalities imply full polymatroid and coordinate bounds -/

lemma submodular_of_elemental {j : ℕ} {h : Finset (Fin j) → ℝ}
    (he : SatisfiesElementalShannon j h) :
    (∀ S T : Finset (Fin j), S ⊆ T → h S ≤ h T) ∧
    (∀ S T : Finset (Fin j), h (S ∪ T) + h (S ∩ T) ≤ h S + h T) := by
  classical
  -- First prove single-element monotonicity: h (S) ≤ h (insert a S) by descending induction on |univ \ insert a S|.
  have hmono_one : ∀ (n : ℕ) (S : Finset (Fin j)) (a : Fin j),
      a ∉ S → (Finset.univ \ insert a S).card = n → h S ≤ h (insert a S) := by
    intro n
    induction n with
    | zero =>
      intro S a ha hcard
      have huniv : insert a S = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
        exact Finset.Subset.antisymm (Finset.subset_univ _) hcard
      have hS_eq : S = Finset.univ.erase a := by
        rw [← huniv, Finset.erase_insert ha]
      rw [huniv, hS_eq]; exact he.2.2.1 a
    | succ n ih =>
      intro S a ha hcard
      have hne : (Finset.univ \ insert a S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hne
      have hb_not : b ∉ insert a S := (Finset.mem_sdiff.mp hb).2
      have hab : a ≠ b := fun h => hb_not (h ▸ Finset.mem_insert_self a S)
      have hbS : b ∉ S := fun h => hb_not (Finset.mem_insert_of_mem h)
      have hsub := he.2.2.2 a b S hab ha hbS
      have hstep := ih (insert b S) a (by simp [ha, hab]) (by
        have heq : Finset.univ \ insert a (insert b S) = (Finset.univ \ insert a S).erase b := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem hb, hcard]; omega)
      have h1 : S ∪ {a, b} = insert a (insert b S) := by ext x; simp [or_comm, or_left_comm]
      have h2 : S ∪ {a} = insert a S := by ext x; simp [or_comm]
      have h3 : S ∪ {b} = insert b S := by ext x; simp [or_comm]
      rw [h1, h2, h3] at hsub
      linarith
  have hmono : ∀ S T : Finset (Fin j), S ⊆ T → h S ≤ h T := by
    intro S T hST
    -- Induction on (T \ S).card
    have : ∀ (k : ℕ) (S T : Finset (Fin j)), S ⊆ T → (T \ S).card = k → h S ≤ h T := by
      intro k
      induction k with
      | zero =>
        intro S T hST hk
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
        rw [Finset.Subset.antisymm hST hk]
      | succ k ih =>
        intro S T hST hk
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (T \ S).card)
        have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
        have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
        have h1 := hmono_one _ S a haS rfl
        have h2 := ih (insert a S) T (Finset.insert_subset haT hST) (by
          have heq : T \ insert a S = (T \ S).erase a := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem ha, hk]; omega)
        exact h1.trans h2
    exact this _ S T hST rfl
  -- Next prove submodularity by induction on |(S \ T)| + |(T \ S)|
  have hsubmod : ∀ (k : ℕ) (S T : Finset (Fin j)),
      (S \ T).card + (T \ S).card ≤ k → h (S ∪ T) + h (S ∩ T) ≤ h S + h T := by
    intro k
    induction k with
    | zero =>
      intro S T hk
      have h1 : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
      have h2 : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
      rw [Finset.Subset.antisymm h1 h2]; simp
    | succ k ih =>
      intro S T hk
      by_cases hST : S \ T = ∅
      · have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hST
        rw [Finset.union_eq_right.mpr hsub, Finset.inter_eq_left.mpr hsub]; linarith
      · by_cases hTS : T \ S = ∅
        · have hsub : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hTS
          rw [Finset.union_eq_left.mpr hsub, Finset.inter_eq_right.mpr hsub]
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hST
          obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hTS
          have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
          have haT : a ∉ T := (Finset.mem_sdiff.mp ha).2
          have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
          have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
          have hab : a ≠ b := fun h => haT (h ▸ hbT)
          -- Case 1: |S \ T| = 1 and |T \ S| = 1 ⇒ elemental inequality!
          -- General case: peel off `a` from `S` (let `S' = S.erase a`), apply IH to `(S', T)` and `(S, S' ∪ T)`!
          let S' := S.erase a
          have hS'T : S' ∩ T = S ∩ T := by
            ext x; simp only [Finset.mem_inter, S', Finset.mem_erase]
            by_cases hx : x = a <;> simp_all
          have h1 := ih S' T (by
            have h1' : S' \ T = (S \ T).erase a := by ext x; simp [S']; tauto
            have h2' : T \ S' = T \ S := by
              ext x; simp only [Finset.mem_sdiff, S', Finset.mem_erase]
              by_cases hx : x = a <;> simp_all
            rw [h1', h2', Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨a, ha⟩; omega)
          rw [hS'T] at h1
          -- Now we need h(S ∪ T) + h(S') ≤ h(S) + h(S' ∪ T):
          -- Notice S \ (S' ∪ T) = {a} (card 1), and (S' ∪ T) \ S = T \ S.
          -- If |S \ T| ≥ 2, then |S \ (S' ∪ T)| + |(S' ∪ T) \ S| = 1 + |T \ S| ≤ k, so IH applies directly!
          by_cases hcardS : 2 ≤ (S \ T).card
          · have h2 := ih S (S' ∪ T) (by
              have e1 : S \ (S' ∪ T) = {a} := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_union, S', Finset.mem_erase, Finset.mem_singleton]
                constructor
                · rintro ⟨hxS, hnot⟩; by_contra hne; exact hnot (Or.inl ⟨hne, hxS⟩)
                · rintro rfl; exact ⟨haS, fun h => by rcases h with ⟨h, _⟩ | h; exact h rfl; exact haT h⟩
              have e2 : (S' ∪ T) \ S = T \ S := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_union, S', Finset.mem_erase]; tauto
              rw [e1, e2, Finset.card_singleton]; omega)
            have eu : S ∪ (S' ∪ T) = S ∪ T := by ext x; simp only [Finset.mem_union, S', Finset.mem_erase]; tauto
            have ei : S ∩ (S' ∪ T) = S' := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union, S', Finset.mem_erase]
              constructor
              · rintro ⟨hxS, ⟨hne, _⟩ | hxT⟩
                · exact ⟨hne, hxS⟩
                · exact ⟨fun h => haT (h ▸ hxT), hxS⟩
              · rintro ⟨hne, hxS⟩; exact ⟨hxS, Or.inl ⟨hne, hxS⟩⟩
            rw [eu, ei] at h2; linarith
          · -- |S \ T| = 1! Check |T \ S| ≥ 2 vs |T \ S| = 1!
            by_cases hcardT : 2 ≤ (T \ S).card
            · -- Symmetric: peel off b from T!
              let T' := T.erase b
              have hST' : S ∩ T' = S ∩ T := by
                ext x; simp only [Finset.mem_inter, T', Finset.mem_erase]
                by_cases hx : x = b <;> simp_all
              have h1' := ih S T' (by
                have e1 : S \ T' = S \ T := by
                  ext x; simp only [Finset.mem_sdiff, T', Finset.mem_erase]
                  by_cases hx : x = b <;> simp_all
                have e2 : T' \ S = (T \ S).erase b := by ext x; simp [T']; tauto
                rw [e1, e2, Finset.card_erase_of_mem hb]; have := Finset.card_pos.mpr ⟨b, hb⟩; omega)
              rw [hST'] at h1'
              have h2' := ih (S ∪ T') T (by
                have e1 : (S ∪ T') \ T = S \ T := by ext x; simp only [Finset.mem_sdiff, Finset.mem_union, T', Finset.mem_erase]; tauto
                have e2 : T \ (S ∪ T') = {b} := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, T', Finset.mem_erase, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hxT, hnot⟩; by_contra hne; exact hnot (Or.inr ⟨hne, hxT⟩)
                  · rintro rfl; exact ⟨hbT, fun h => by rcases h with h | ⟨h, _⟩; exact hbS h; exact h rfl⟩
                rw [e1, e2, Finset.card_singleton]; omega)
              have eu : (S ∪ T') ∪ T = S ∪ T := by ext x; simp only [Finset.mem_union, T', Finset.mem_erase]; tauto
              have ei : (S ∪ T') ∩ T = T' := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union, T', Finset.mem_erase]
                constructor
                · rintro ⟨hxS | ⟨hne, _⟩, hxT⟩
                  · exact ⟨fun h => hbS (h ▸ hxS), hxT⟩
                  · exact ⟨hne, hxT⟩
                · rintro ⟨hne, hxT⟩; exact ⟨Or.inr ⟨hne, hxT⟩, hxT⟩
              rw [eu, ei] at h2'; linarith
            · -- Both |S \ T| = 1 and |T \ S| = 1: S = (S ∩ T) ∪ {a}, T = (S ∩ T) ∪ {b}, apply elemental!
              have hS_eq : S = (S ∩ T) ∪ {a} := by
                have h1' : (S \ T).card = 1 := by have := Finset.card_pos.mpr ⟨a, ha⟩; omega
                have hST_eq : S \ T = {a} := Finset.card_eq_one.mp h1' |>.elim fun x hx => by
                  have : a = x := Finset.mem_singleton.mp (hx ▸ ha); subst this; exact hx
                ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
                by_cases hxT : x ∈ T
                · by_cases hxa : x = a <;> simp_all
                · have : x ∈ S \ T ↔ x = a := by rw [hST_eq, Finset.mem_singleton]
                  simp only [Finset.mem_sdiff, hxT, not_false_eq_true, and_true] at this
                  tauto
              have hT_eq : T = (S ∩ T) ∪ {b} := by
                have h1' : (T \ S).card = 1 := by have := Finset.card_pos.mpr ⟨b, hb⟩; omega
                have hTS_eq : T \ S = {b} := Finset.card_eq_one.mp h1' |>.elim fun x hx => by
                  have : b = x := Finset.mem_singleton.mp (hx ▸ hb); subst this; exact hx
                ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
                by_cases hxS : x ∈ S
                · constructor
                  · intro hxT; exact Or.inl ⟨hxS, hxT⟩
                  · rintro (⟨_, hxT⟩ | rfl); exact hxT; exact absurd hxS hbS
                · have : x ∈ T \ S ↔ x = b := by rw [hTS_eq, Finset.mem_singleton]
                  simp only [Finset.mem_sdiff, hxS, not_false_eq_true, and_true] at this
                  tauto
              have hel := he.2.2.2 a b (S ∩ T) hab (by simp [haT]) (by simp [hbS])
              have hu : S ∪ T = (S ∩ T) ∪ {a, b} := by
                conv_lhs => rw [hS_eq, hT_eq]
                ext x; simp; tauto
              calc h (S ∪ T) + h (S ∩ T)
                  = h ((S ∩ T) ∪ {a, b}) + h (S ∩ T) := by rw [hu]
                _ ≤ h ((S ∩ T) ∪ {a}) + h ((S ∩ T) ∪ {b}) := hel
                _ = h S + h T := by rw [← hS_eq, ← hT_eq]
  exact ⟨hmono, fun S T => hsubmod _ S T le_rfl⟩

/-- Subadditivity `h S ≤ ∑ i ∈ S, h {i}` from elemental Shannon inequalities. -/
lemma le_sum_singletons_of_elemental {j : ℕ} {h : Finset (Fin j) → ℝ}
    (he : SatisfiesElementalShannon j h) (S : Finset (Fin j)) :
    h S ≤ ∑ i ∈ S, h {i} := by
  classical
  have hsub := (submodular_of_elemental he).2
  induction S using Finset.induction_on with
  | empty => simp [he.1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hsub {a} s
    have hu : {a} ∪ s = insert a s := by ext x; simp
    have hi : {a} ∩ s = ∅ := by ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨rfl, h⟩; exact ha h
    rw [hu, hi, he.1, add_zero] at h1
    linarith

/-- Uniform coordinate bound on `CopyLP Π`: every `h S` is bounded by `j * ∑_{k : Fin 4} h {k}`. -/
lemma copyLP_coord_bound {j : ℕ} (prog : CopyProgram j) {h : Finset (Fin j) → ℝ} (hh : h ∈ CopyLP prog) :
    ∀ S : Finset (Fin j), h S ≤ (j : ℝ) * ∑ k : Fin 4, proj4 prog.four_le h {k} := by
  -- Prove by induction on Π that every singleton h {i} ≤ ∑ k : Fin 4, proj4 h {k}!
  have hsing : ∀ {m : ℕ} (prog' : CopyProgram m) (hm : m ≤ j),
      SatisfiesCopySteps prog' hm h →
      ∀ i : Fin m, h {Fin.castLE hm i} ≤ ∑ k : Fin 4, proj4 prog.four_le h {k} := by
    intro m prog'
    induction prog' with
    | base =>
      intro hm _ i
      have h1 : h {Fin.castLE hm i} = proj4 prog.four_le h {i} := by
        simp [proj4, Finset.map_singleton]
      rw [h1]
      exact Finset.single_le_sum (fun k _ => hh.1.2.1 _) (Finset.mem_univ i)
    | @step j₀ prog₀ st ih =>
      intro hm hsteps i
      obtain ⟨hprev, hmarg, _⟩ := hsteps
      by_cases hi : i.val < j₀
      · exact ih (by omega) hprev ⟨i.val, hi⟩
      · -- i is a new copy variable in T_m! By marginal matching on singleton {i - j₀} with U = ∅,
        -- h {i} = h {Y (i - j₀)}!
        let r : Fin st.size := ⟨i.val - j₀, by omega⟩
        have heq := hmarg {r} ∅ (Finset.singleton_nonempty r) (Finset.empty_subset _)
        simp only [Finset.map_empty, Finset.union_empty, Finset.map_singleton,
          Function.Embedding.coeFn_mk] at heq
        have hidx : (⟨j₀ + r.val, by omega⟩ : Fin j) = Fin.castLE hm i := by
          apply Fin.ext; dsimp [r]; omega
        change h {⟨j₀ + r.val, by omega⟩} = h {Fin.castLE (by omega) (st.Y r)} at heq
        rw [← hidx, heq]
        exact ih (by omega) hprev (st.Y r)
  intro S
  have h1 := le_sum_singletons_of_elemental hh.1 S
  have h2 : ∑ i ∈ S, h {i} ≤ ∑ _i ∈ S, ∑ k : Fin 4, proj4 prog.four_le h {k} :=
    Finset.sum_le_sum fun i _ => hsing prog le_rfl hh.2 i
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hcard : (S.card : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin j)
  have hsum_nn : 0 ≤ ∑ k : Fin 4, proj4 prog.four_le h {k} :=
    Finset.sum_nonneg fun k _ => hh.1.2.1 _
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcard hsum_nn))

/-! ### Part 4: `cl(Γ*_4) ⊆ C_N` via repeated Copy Lemma -/

set_option maxHeartbeats 600000 in
/-- Extending a finite distribution on `Fin j → X` along one `CopyStep j` preserves marginals
and satisfies all elemental Shannon and copy-step equalities. -/
lemma extend_copy_step {j : ℕ} {X : Type} [Fintype X]
    (p : (Fin j → X) → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (st : CopyStep j) :
    ∃ (q : (Fin (j + st.size) → X) → ℝ),
      (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      (∀ S : Finset (Fin j),
        EntropyOperations.obs q (fun x (i : S) => x (Fin.castLE (Nat.le_add_right j st.size) i.1)) =
        EntropyOperations.obs p (fun x (i : S) => x i.1)) ∧
      SatisfiesCopyStep st le_rfl (fun S : Finset (Fin (j + st.size)) =>
        EntropyOperations.obs q (fun x (i : S) => x i.1)) := by
  classical
  -- Decompose Fin j → X into (Z → X) × ((Fin j \ Z) → X) and apply EntropyConditionalCopy.glue!
  let I := st.Z → X
  let C := Fin st.size → X
  let D := (Finset.univ \ (st.Z ∪ Finset.univ.map st.Y) : Finset (Fin j)) → X
  -- Even simpler: use `glue (p_z) (marg_z)` directly where `I = st.Z → X`, `X_full = Fin j → X`, `R = Fin st.size → X`!
  let projZ (x : Fin j → X) : I := fun z => x z.1
  let projY (x : Fin j → X) : C := fun r => x (st.Y r)
  let law (z : I) (x : Fin j → X) : ℝ := if projZ x = z then p x else 0
  let marg (z : I) (c : C) : ℝ := ∑ x : Fin j → X, if projZ x = z ∧ projY x = c then p x else 0
  let join (x : Fin j → X) (c : C) : Fin (j + st.size) → X := fun k =>
    if hk : k.val < j then x ⟨k.val, hk⟩ else c ⟨k.val - j, by omega⟩
  let q (y : Fin (j + st.size) → X) : ℝ :=
    let x : Fin j → X := fun i => y (Fin.castLE (Nat.le_add_right j st.size) i)
    let c : C := fun r => y ⟨j + r.val, by omega⟩
    EntropyConditionalCopy.glue (law (projZ x)) (marg (projZ x)) x c
  -- Bijection (Fin (j + st.size) → X) ≃ (Fin j → X) × C
  let splitEquiv : (Fin (j + st.size) → X) ≃ (Fin j → X) × C :=
    { toFun := fun y => (fun i => y (Fin.castLE (Nat.le_add_right j st.size) i), fun r => y ⟨j + r.val, by omega⟩)
      invFun := fun xc => join xc.1 xc.2
      left_inv := fun y => by
        funext k; dsimp [join]
        split_ifs with hk
        · congr 1
        · congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨x, c⟩ => by
        apply Prod.ext
        · funext i; simp [join, i.isLt]
        · funext r; dsimp [join]; rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp; omega }
  have hlaw_nn (z : I) (x : Fin j → X) : 0 ≤ law z x := by dsimp [law]; split_ifs; exact hp x; exact le_rfl
  have hmarg_nn (z : I) (c : C) : 0 ≤ marg z c :=
    Finset.sum_nonneg fun x _ => by split_ifs; exact hp x; exact le_rfl
  have hsum_eq (z : I) : ∑ c : C, marg z c = ∑ x : Fin j → X, law z x := by
    simp only [marg, law]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hz : projZ x = z
    · simp only [hz, true_and, ite_true]
      rw [Finset.sum_eq_single (projY x)]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hz]
  have hq_nn : ∀ y, 0 ≤ q y := fun y => by
    let x : Fin j → X := fun i => y (Fin.castLE (Nat.le_add_right j st.size) i)
    let c : C := fun r => y ⟨j + r.val, by omega⟩
    change 0 ≤ EntropyConditionalCopy.glue (law (projZ x)) (marg (projZ x)) x c
    unfold EntropyConditionalCopy.glue
    exact mul_nonneg (hlaw_nn (projZ x) x)
      (div_nonneg (hmarg_nn (projZ x) c) (Finset.sum_nonneg fun x' _ => hlaw_nn (projZ x) x'))
  -- Left marginal of q on (Fin j → X) is p!
  have hleft_q : ∀ x : Fin j → X, ∑ c : C, q (join x c) = p x := by
    intro x
    have h1 : ∀ c : C, q (join x c) = EntropyConditionalCopy.glue (law (projZ x)) (marg (projZ x)) x c := by
      intro c
      have heq := splitEquiv.right_inv (x, c)
      dsimp only [q]
      have hfst : (fun i : Fin j => join x c (Fin.castLE (Nat.le_add_right j st.size) i)) = x := congrArg Prod.fst heq
      have hsnd : (fun r : Fin st.size => join x c ⟨j + r.val, by omega⟩) = c := congrArg Prod.snd heq
      rw [hfst, hsnd]
    simp_rw [h1]
    rw [EntropyConditionalCopy.left_marginal _ _ (hlaw_nn _) (hsum_eq _) x]
    simp [law]
  have hq_sum : ∑ y, q y = 1 := by
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    simp_rw [splitEquiv, Equiv.coe_fn_symm_mk, hleft_q]
    exact hsum
  -- Pushforward of q along prefix projection is p!
  have hpush_orig : EntropyPushforward.push q (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i)) = p := by
    funext x
    unfold EntropyPushforward.push
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    have h1 : ∀ (x' : Fin j → X) (c : C),
        (if (fun i => join x' c (Fin.castLE (Nat.le_add_right j st.size) i)) = x then q (join x' c) else 0) =
        if x' = x then q (join x' c) else 0 := by
      intro x' c
      have hfst : (fun i : Fin j => join x' c (Fin.castLE (Nat.le_add_right j st.size) i)) = x' :=
        congrArg Prod.fst (splitEquiv.right_inv (x', c))
      rw [hfst]
    simp_rw [splitEquiv, Equiv.coe_fn_symm_mk, h1]
    rw [Finset.sum_eq_single x]
    · simp [hleft_q]
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  -- Pushforward of q along (Z, T) matches pushforward of p along (Z, Y)!
  have hpush_copy : EntropyPushforward.push q
      (fun y => (fun z : st.Z => y (Fin.castLE (Nat.le_add_right j st.size) z.1),
                 fun r : Fin st.size => y ⟨j + r.val, by omega⟩)) =
      EntropyPushforward.push p (fun x => (projZ x, projY x)) := by
    funext ⟨z, c⟩
    unfold EntropyPushforward.push
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    have h1 : ∀ (x : Fin j → X) (c' : C),
        (if (fun z' : st.Z => join x c' (Fin.castLE (Nat.le_add_right j st.size) z'.1),
             fun r : Fin st.size => join x c' ⟨j + r.val, by omega⟩) = (z, c) then q (join x c') else 0) =
        if projZ x = z ∧ c' = c then q (join x c') else 0 := by
      intro x c'
      have heq := splitEquiv.right_inv (x, c')
      have hfst : (fun i : Fin j => join x c' (Fin.castLE (Nat.le_add_right j st.size) i)) = x := congrArg Prod.fst heq
      have hsnd : (fun r : Fin st.size => join x c' ⟨j + r.val, by omega⟩) = c' := congrArg Prod.snd heq
      have hz_eq : (fun z' : st.Z => join x c' (Fin.castLE (Nat.le_add_right j st.size) z'.1)) = projZ x := by
        funext z'; exact congrFun hfst z'.1
      simp only [hz_eq, hsnd, Prod.mk.injEq]
    simp_rw [splitEquiv, Equiv.coe_fn_symm_mk, h1]
    have hinner : ∀ x : Fin j → X,
        (∑ c' : C, if projZ x = z ∧ c' = c then q (join x c') else 0) =
        if projZ x = z then EntropyConditionalCopy.glue (law z) (marg z) x c else 0 := by
      intro x
      by_cases hz : projZ x = z
      · simp only [hz, true_and, ite_true]
        rw [Finset.sum_eq_single c]
        · simp only [ite_true, q]
          have heq := splitEquiv.right_inv (x, c)
          have hfst : (fun i : Fin j => join x c (Fin.castLE (Nat.le_add_right j st.size) i)) = x := congrArg Prod.fst heq
          have hsnd : (fun r : Fin st.size => join x c ⟨j + r.val, by omega⟩) = c := congrArg Prod.snd heq
          rw [hfst, hsnd, hz]
        · intro c' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ c) h
      · simp [hz]
    simp_rw [hinner]
    have h2 : ∑ x : Fin j → X, (if projZ x = z then EntropyConditionalCopy.glue (law z) (marg z) x c else 0) =
        ∑ x : Fin j → X, EntropyConditionalCopy.glue (law z) (marg z) x c := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hz : projZ x = z
      · rw [if_pos hz]
      · rw [if_neg hz]; simp [EntropyConditionalCopy.glue, law, hz]
    rw [h2, EntropyConditionalCopy.right_marginal _ _ (hmarg_nn z) (hsum_eq z) c]
    simp [marg, Prod.mk.injEq]
  -- Now verify the two conclusions!
  refine ⟨q, hq_nn, hq_sum, ?_, ?_, ?_⟩
  · intro S
    have h1 := EntropyMaskLaws.obs_push q (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i))
      (fun x (i : S) => x i.1)
    rw [hpush_orig] at h1
    exact h1.symm
  · -- Marginal matching: any function of (S₁ ⊆ T, U ⊆ Z) is a function of (Z, T), and matches (Z, Y)!
    intro S₁ U _ hUZ
    let fZT (y : Fin (j + st.size) → X) : I × C :=
      (fun z : st.Z => y (Fin.castLE (Nat.le_add_right j st.size) z.1),
       fun r : Fin st.size => y ⟨j + r.val, by omega⟩)
    let fZY (x : Fin j → X) : I × C := (projZ x, projY x)
    let embJ : Fin j ↪ Fin (j + st.size) := ⟨Fin.castLE (Nat.le_add_right j st.size), Fin.castLE_injective _⟩
    let embT : Fin st.size ↪ Fin (j + st.size) := ⟨fun i => ⟨j + i.val, by omega⟩, fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; dsimp at this; omega)⟩
    let extract : I × C → (U → X) × (S₁ → X) := fun zc =>
      (fun u => zc.1 ⟨u.1, hUZ u.2⟩, fun r => zc.2 r.1)
    have hL : EntropyOperations.obs q (fun y (k : (S₁.map embT ∪ U.map embJ : Finset _)) => y k.1) =
        EntropyOperations.obs q (extract ∘ fZT) := by
      apply EntropyMaskLaws.obs_same; intro y₁ y₂
      simp only [funext_iff, Subtype.forall, Finset.mem_union, Finset.mem_map, Function.comp_apply,
        extract, fZT, Prod.mk.injEq]
      constructor
      · intro h
        exact ⟨fun u hu => h _ (Or.inr ⟨u, hu, rfl⟩), fun r hr => h _ (Or.inl ⟨r, hr, rfl⟩)⟩
      · rintro ⟨hU, hS⟩ k (⟨r, hr, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact hS r hr
        · exact hU u hu
    have hR : EntropyOperations.obs q (fun y (k : ((S₁.map st.Y ∪ U).map embJ : Finset _)) => y k.1) =
        EntropyOperations.obs p (extract ∘ fZY) := by
      have hp1 := EntropyMaskLaws.obs_push q (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i))
        (fun x (k : ((S₁.map st.Y ∪ U).map embJ : Finset _)) => x ⟨k.1.val, by
          obtain ⟨i, _, hi⟩ := Finset.mem_map.mp k.2; rw [← hi]; exact i.isLt⟩)
      rw [hpush_orig] at hp1
      have hp2 : EntropyOperations.obs q (fun y (k : ((S₁.map st.Y ∪ U).map embJ : Finset _)) => y k.1) =
          EntropyOperations.obs q ((fun x (k : ((S₁.map st.Y ∪ U).map embJ : Finset _)) => x ⟨k.1.val, by
            obtain ⟨i, _, hi⟩ := Finset.mem_map.mp k.2; rw [← hi]; exact i.isLt⟩) ∘
            (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i))) := rfl
      rw [hp2, ← hp1]
      apply EntropyMaskLaws.obs_same; intro x₁ x₂
      simp only [funext_iff, Subtype.forall, Finset.mem_map, Finset.mem_union, Function.comp_apply,
        extract, fZY, projZ, projY, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨fun u hu => ?_, fun r hr => ?_⟩
        · have := h (embJ u) ⟨u, Or.inr hu, rfl⟩; simpa [embJ] using this
        · have := h (embJ (st.Y r)) ⟨st.Y r, Or.inl ⟨r, hr, rfl⟩, rfl⟩; simpa [embJ] using this
      · rintro ⟨hU, hS⟩ k ⟨i, ⟨r, hr, rfl⟩ | hu, rfl⟩
        · simpa [embJ] using hS r hr
        · simpa [embJ] using hU i hu
    have hq_e := EntropyMaskLaws.obs_push q fZT extract
    have hp_e := EntropyMaskLaws.obs_push p fZY extract
    dsimp only
    rw [hL, hR, ← hq_e, ← hp_e, hpush_copy]
  · -- Conditional independence: I(T; S | Z) = 0 for all S ⊆ W!
    -- First prove full CI I(T; Fin j | Z) = 0 from EntropyConditionalCopy.copy_entropy, then data processing (0 ≤ I(T; S | Z) ≤ I(T; Fin j | Z) = 0)!
    let embJ : Fin j ↪ Fin (j + st.size) := ⟨Fin.castLE (Nat.le_add_right j st.size), Fin.castLE_injective _⟩
    let embT : Fin st.size ↪ Fin (j + st.size) := ⟨fun i => ⟨j + i.val, by omega⟩, fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; dsimp at this; omega)⟩
    let Tset : Finset (Fin (j + st.size)) := Finset.univ.map embT
    let Zset : Finset (Fin (j + st.size)) := st.Z.map embJ
    let Jset : Finset (Fin (j + st.size)) := Finset.univ.map embJ
    have hfull_CI :
        EntropyOperations.obs q (fun y (k : (Tset ∪ Zset : Finset _)) => y k.1) +
        EntropyOperations.obs q (fun y (k : Jset) => y k.1) -
        EntropyOperations.obs q (fun y (k : Zset) => y k.1) -
        EntropyOperations.obs q (fun y (k : (Tset ∪ Jset : Finset _)) => y k.1) = 0 := by
      -- Directly apply EntropyConditionalCopy.entropy_identity summed over z : I!
      have hent : EntropyOperations.ent (fun zxc : I × (Fin j → X) × C =>
            EntropyConditionalCopy.glue (law zxc.1) (marg zxc.1) zxc.2.1 zxc.2.2) +
          EntropyOperations.ent (fun z : I => ∑ x, law z x) =
          EntropyOperations.ent (fun zx : I × (Fin j → X) => law zx.1 zx.2) +
          EntropyOperations.ent (fun zc : I × C => marg zc.1 zc.2) := by
        unfold EntropyOperations.ent
        rw [← add_div, ← add_div]; congr 1
        simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ =>
          EntropyConditionalCopy.entropy_identity (law z) (marg z) (hlaw_nn z) (hmarg_nn z) (hsum_eq z)
      -- Match each of the 4 terms with obs q on Tset ∪ Jset, Zset, Jset, Tset ∪ Zset!
      have h_all : EntropyOperations.obs q (fun y (k : (Tset ∪ Jset : Finset _)) => y k.1) =
          EntropyOperations.ent (fun zxc : I × (Fin j → X) × C =>
            EntropyConditionalCopy.glue (law zxc.1) (marg zxc.1) zxc.2.1 zxc.2.2) := by
        have h1 : EntropyOperations.obs q (fun y (k : (Tset ∪ Jset : Finset _)) => y k.1) = EntropyOperations.ent q := by
          have hinj : Function.Injective (fun (y : Fin (j + st.size) → X) (k : (Tset ∪ Jset : Finset _)) => y k.1) := by
            intro y₁ y₂ h; funext k
            have hk : k ∈ Tset ∪ Jset := by
              by_cases hkj : k.val < j
              · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨k.val, hkj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨k.val - j, by have := k.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by show j + (k.val - j) = k.val; omega)⟩)
            exact congrFun h ⟨k, hk⟩
          exact EntropyOperations.ent_inj q _ hinj
        rw [h1]
        let emb (y : Fin (j + st.size) → X) : I × (Fin j → X) × C :=
          let xc := splitEquiv y
          (projZ xc.1, xc.1, xc.2)
        have hemb_inj : Function.Injective emb := fun y₁ y₂ h =>
          splitEquiv.injective (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
        have hpush_emb : EntropyPushforward.push q emb = fun zxc =>
            EntropyConditionalCopy.glue (law zxc.1) (marg zxc.1) zxc.2.1 zxc.2.2 := by
          funext ⟨z, x, c⟩
          by_cases hz : projZ x = z
          · subst hz
            have heq : emb (join x c) = (projZ x, x, c) := by
              simp only [emb, show splitEquiv (join x c) = (x, c) from splitEquiv.right_inv (x, c)]
            rw [← heq, EntropyPushforward.push_injective q emb hemb_inj (join x c)]
            have hfst : (fun i : Fin j => join x c (Fin.castLE (Nat.le_add_right j st.size) i)) = x :=
              congrArg Prod.fst (splitEquiv.right_inv (x, c))
            have hsnd : (fun r : Fin st.size => join x c ⟨j + r.val, by omega⟩) = c :=
              congrArg Prod.snd (splitEquiv.right_inv (x, c))
            dsimp only [q]
            rw [hfst, hsnd, heq]
          · have hnot : (z, x, c) ∉ Set.range emb := by
              rintro ⟨y, hy⟩
              have h1 := (Prod.mk.inj hy).1
              have h2 := (Prod.mk.inj (Prod.mk.inj hy).2).1
              rw [h2] at h1; exact hz h1
            rw [EntropyPushforward.push_off_image q emb _ hnot]
            simp [EntropyConditionalCopy.glue, law, hz]
        rw [← hpush_emb]
        exact (EntropyOperations.ent_inj q emb hemb_inj).symm
      have h_Z : EntropyOperations.obs q (fun y (k : Zset) => y k.1) =
          EntropyOperations.ent (fun z : I => ∑ x, law z x) := by
        have h1 : EntropyOperations.obs q (fun y (k : Zset) => y k.1) =
            EntropyOperations.obs p projZ := by
          have hp1 := EntropyMaskLaws.obs_push q (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i))
            (fun x (k : Zset) => x ⟨k.1.val, by obtain ⟨i, _, hi⟩ := Finset.mem_map.mp k.2; rw [← hi]; exact i.isLt⟩)
          rw [hpush_orig] at hp1
          have hp2 : EntropyOperations.obs q (fun y (k : Zset) => y k.1) =
              EntropyOperations.obs q ((fun x (k : Zset) => x ⟨k.1.val, by
                obtain ⟨i, _, hi⟩ := Finset.mem_map.mp k.2; rw [← hi]; exact i.isLt⟩) ∘
                (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i))) := rfl
          rw [hp2, ← hp1]
          apply EntropyMaskLaws.obs_same; intro x₁ x₂
          simp only [I, projZ, funext_iff, Subtype.forall, Zset, Finset.mem_map, Function.Embedding.coeFn_mk, embJ]
          constructor
          · intro h z hz; simpa using h (Fin.castLE _ z) ⟨z, hz, rfl⟩
          · rintro h k ⟨z, hz, rfl⟩; simpa using h z hz
        rw [h1]; unfold EntropyOperations.obs; congr 1
        funext z; simp only [EntropyPushforward.push, law]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      have h_J : EntropyOperations.obs q (fun y (k : Jset) => y k.1) =
          EntropyOperations.ent (fun zx : I × (Fin j → X) => law zx.1 zx.2) := by
        have h1 : EntropyOperations.obs q (fun y (k : Jset) => y k.1) = EntropyOperations.ent p := by
          have hp1 := EntropyMaskLaws.obs_push q (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i))
            (fun x (k : Jset) => x ⟨k.1.val, by obtain ⟨i, _, hi⟩ := Finset.mem_map.mp k.2; rw [← hi]; exact i.isLt⟩)
          rw [hpush_orig] at hp1
          have hp2 : EntropyOperations.obs q (fun y (k : Jset) => y k.1) =
              EntropyOperations.obs q ((fun x (k : Jset) => x ⟨k.1.val, by
                obtain ⟨i, _, hi⟩ := Finset.mem_map.mp k.2; rw [← hi]; exact i.isLt⟩) ∘
                (fun y i => y (Fin.castLE (Nat.le_add_right j st.size) i))) := rfl
          rw [hp2, ← hp1]
          apply EntropyOperations.ent_inj p
          intro x₁ x₂ h; funext i
          simpa [embJ] using congrFun h ⟨embJ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        rw [h1]
        have hemb : EntropyPushforward.push p (fun x => (projZ x, x)) = fun zx => law zx.1 zx.2 := by
          funext ⟨z, x⟩
          by_cases hz : projZ x = z
          · subst hz
            rw [EntropyPushforward.push_injective p (fun x => (projZ x, x)) (fun _ _ h => (Prod.mk.inj h).2) x]
            simp [law]
          · rw [EntropyPushforward.push_off_image p _ _ (by rintro ⟨x', h⟩; obtain ⟨h1, rfl⟩ := Prod.mk.inj h; exact hz h1)]
            simp [law, hz]
        rw [← hemb]
        exact (EntropyOperations.ent_inj p (fun x => (projZ x, x)) (fun _ _ h => (Prod.mk.inj h).2)).symm
      have h_TZ : EntropyOperations.obs q (fun y (k : (Tset ∪ Zset : Finset _)) => y k.1) =
          EntropyOperations.ent (fun zc : I × C => marg zc.1 zc.2) := by
        let fZT (y : Fin (j + st.size) → X) : I × C :=
          (fun z : st.Z => y (Fin.castLE (Nat.le_add_right j st.size) z.1),
           fun r : Fin st.size => y ⟨j + r.val, by omega⟩)
        have h1 : EntropyOperations.obs q (fun y (k : (Tset ∪ Zset : Finset _)) => y k.1) =
            EntropyOperations.obs q fZT := by
          apply EntropyMaskLaws.obs_same; intro y₁ y₂
          simp only [fZT, I, C, Prod.mk.injEq, funext_iff, Subtype.forall, Tset, Zset, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk, embT, embJ]
          constructor
          · intro h; exact ⟨fun z hz => h _ (Or.inr ⟨z, hz, rfl⟩), fun r => h _ (Or.inl ⟨r, Finset.mem_univ _, rfl⟩)⟩
          · rintro ⟨hZ, hT⟩ k (⟨r, _, rfl⟩ | ⟨z, hz, rfl⟩)
            · exact hT r
            · exact hZ z hz
        rw [h1]; unfold EntropyOperations.obs; rw [hpush_copy]
        congr 1; funext ⟨z, c⟩; simp [EntropyPushforward.push, marg, Prod.mk.injEq]
      rw [h_all, h_Z, h_J, h_TZ]; linarith
    -- Now for any S ⊆ Wset, S ∪ Zset ⊆ Jset, so by submodularity of obs q:
    -- 0 ≤ I(T; S | Z) ≤ I(T; J | Z) = 0!
    intro S hSW
    -- obs q as a function of Finset (Fin (j + st.size)) satisfies submodularity (from EntropyMaskLaws.mi_nonneg)!
    have hsub_q : ∀ A B : Finset (Fin (j + st.size)),
        EntropyOperations.obs q (fun y (k : (A ∪ B : Finset _)) => y k.1) +
        EntropyOperations.obs q (fun y (k : (A ∩ B : Finset _)) => y k.1) ≤
        EntropyOperations.obs q (fun y (k : A) => y k.1) +
        EntropyOperations.obs q (fun y (k : B) => y k.1) := by
      intro A B
      -- Use EntropyShannon.conditional on (I = A ∩ B → X, X₁ = A → X, X₂ = B → X)
      let f (y : Fin (j + st.size) → X) : ((A ∩ B : Finset _) → X) × (A → X) × (B → X) :=
        (fun k => y k.1, fun k => y k.1, fun k => y k.1)
      let P := EntropyPushforward.push q f
      have hcond := EntropyShannon.conditional (fun i a b => P (i, a, b))
        (fun i a b => EntropyPushforward.push_nonneg q hq_nn f (i, a, b))
      have e_full : EntropyOperations.obs q (fun y (k : (A ∪ B : Finset _)) => y k.1) = EntropyOperations.ent P :=
        EntropyMaskLaws.obs_same q _ f (fun y₁ y₂ => by
          simp only [funext_iff, Subtype.forall, Finset.mem_union, Finset.mem_inter, f, Prod.mk.injEq]
          exact ⟨fun h => ⟨fun k hk => h k (Or.inl hk.1), fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩,
            fun ⟨_, hA, hB⟩ k hk => hk.elim (hA k) (hB k)⟩)
      have e_int : EntropyOperations.obs q (fun y (k : (A ∩ B : Finset _)) => y k.1) =
          EntropyOperations.ent (fun i => ∑ a, ∑ b, P (i, a, b)) := by
        have := EntropyMaskLaws.obs_push q f Prod.fst
        have h1 : EntropyOperations.obs P Prod.fst = EntropyOperations.ent (fun i => ∑ a, ∑ b, P (i, a, b)) := by
          unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj_left]; congr 1; funext i; exact Fintype.sum_prod_type _
        rw [← h1, this]; rfl
      have e_A : EntropyOperations.obs q (fun y (k : A) => y k.1) =
          EntropyOperations.ent (fun z : ((A ∩ B : Finset _) → X) × (A → X) => ∑ b, P (z.1, z.2, b)) := by
        have h1 : EntropyOperations.obs q (fun y (k : A) => y k.1) = EntropyOperations.obs q (fun y => ((f y).1, (f y).2.1)) :=
          EntropyMaskLaws.obs_same q _ _ (fun y₁ y₂ => by
            simp only [funext_iff, Subtype.forall, Finset.mem_inter, f, Prod.mk.injEq]
            exact ⟨fun h => ⟨fun k hk => h k hk.1, h⟩, fun h => h.2⟩)
        have h2 := EntropyMaskLaws.obs_push q f (fun t => (t.1, t.2.1))
        rw [h1]; change EntropyOperations.obs q ((fun t => (t.1, t.2.1)) ∘ f) = _; rw [← h2]
        unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj12]
      have e_B : EntropyOperations.obs q (fun y (k : B) => y k.1) =
          EntropyOperations.ent (fun z : ((A ∩ B : Finset _) → X) × (B → X) => ∑ a, P (z.1, a, z.2)) := by
        have h1 : EntropyOperations.obs q (fun y (k : B) => y k.1) = EntropyOperations.obs q (fun y => ((f y).1, (f y).2.2)) :=
          EntropyMaskLaws.obs_same q _ _ (fun y₁ y₂ => by
            simp only [funext_iff, Subtype.forall, Finset.mem_inter, f, Prod.mk.injEq]
            exact ⟨fun h => ⟨fun k hk => h k hk.2, h⟩, fun h => h.2⟩)
        have h2 := EntropyMaskLaws.obs_push q f (fun t => (t.1, t.2.2))
        rw [h1]; change EntropyOperations.obs q ((fun t => (t.1, t.2.2)) ∘ f) = _; rw [← h2]
        unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj13]
      rw [e_full, e_int, e_A, e_B]; exact hcond
    -- Lower bound: 0 ≤ I(T; S | Z) via hsub_q on (T ∪ Z) and (S ∪ Z)
    have hdisj_TJ : Disjoint Tset Jset := by
      rw [Finset.disjoint_left]; intro k hkT hkJ
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hkT
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hkJ
      have h1 : (embJ i).val = i.val := rfl
      have h2 : (embT r).val = j + r.val := rfl
      have := congrArg Fin.val hi
      have := i.isLt; omega
    have hSJ : S ⊆ Jset := hSW.trans (Finset.map_subset_map.mpr (Finset.subset_univ _))
    have hZJ : Zset ⊆ Jset := Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hlb := hsub_q (Tset ∪ Zset) (S ∪ Zset)
    have heq_u1 : (Tset ∪ Zset) ∪ (S ∪ Zset) = Tset ∪ S ∪ Zset := by ext x; simp
    have heq_i1 : (Tset ∪ Zset) ∩ (S ∪ Zset) = Zset := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxT | hxZ, hxS | hxZ'⟩
        · exact absurd (hSJ hxS) (Finset.disjoint_left.mp hdisj_TJ hxT)
        · exact hxZ'
        · exact hxZ
        · exact hxZ
      · intro hxZ; exact ⟨Or.inr hxZ, Or.inr hxZ⟩
    rw [heq_u1, heq_i1] at hlb
    -- Upper bound: I(T; S | Z) ≤ I(T; J | Z) = 0 via hsub_q on (T ∪ S ∪ Z) and J
    have hub := hsub_q (Tset ∪ S ∪ Zset) Jset
    have heq_u2 : (Tset ∪ S ∪ Zset) ∪ Jset = Tset ∪ Jset := by
      ext x; simp only [Finset.mem_union]
      constructor
      · rintro (((h | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr (hSJ h)
        · exact Or.inr (hZJ h)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inr h
    have heq_i2 : (Tset ∪ S ∪ Zset) ∩ Jset = S ∪ Zset := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(hxT | hxS) | hxZ, hxJ⟩
        · exact absurd hxJ (Finset.disjoint_left.mp hdisj_TJ hxT)
        · exact Or.inl hxS
        · exact Or.inr hxZ
      · rintro (hxS | hxZ)
        · exact ⟨Or.inl (Or.inr hxS), hSJ hxS⟩
        · exact ⟨Or.inr hxZ, hZJ hxZ⟩
    rw [heq_u2, heq_i2] at hub
    linarith

/-- Every `h ∈ cl(Γ*_4)` lies in `CopyCone N` for every `N ≥ 4`. -/
lemma inAlmostEntropicCone_subset_copyCone (N : ℕ) :
    ∀ h : Finset (Fin 4) → ℝ, InAlmostEntropicCone 4 h → h ∈ CopyCone N := by
  intro h hh j hj prog
  -- First show every entropic vector h' ∈ Γ*_4 lies in proj4 '' CopyLP Π
  have hent_mem : ∀ h' : Finset (Fin 4) → ℝ, IsEntropicVector 4 h' →
      h' ∈ proj4 prog.four_le '' CopyLP prog := by
    rintro h' ⟨k, P, hP⟩
    -- Prove by induction on Π that P extends to a distribution q on Fin j → Fin k
    -- satisfying SatisfiesCopySteps Π and matching P on Fin 4!
    have hext : ∀ {m : ℕ} (prog' : CopyProgram m),
        ∃ q : (Fin m → Fin k) → ℝ,
          (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
          (∀ S : Finset (Fin 4),
            EntropyOperations.obs q (fun x (i : S) => x (Fin.castLE prog'.four_le i.1)) = h' S) ∧
          SatisfiesCopySteps prog' le_rfl (fun S : Finset (Fin m) =>
            EntropyOperations.obs q (fun x (i : S) => x i.1)) := by
      intro m prog'
      induction prog' with
      | base =>
        refine ⟨P.pmf, P.nonneg, P.sum_one, ?_, trivial⟩
        intro S
        rw [hP S]; unfold subsetEntropyVec; rw [shannonEntropy_map_eq_obs]; rfl
      | @step m₀ prog₀ st ih =>
        obtain ⟨q₀, hq₀_nn, hq₀_sum, hq₀_match, hq₀_steps⟩ := ih
        obtain ⟨q₁, hq₁_nn, hq₁_sum, hq₁_marg, hq₁_step⟩ := extend_copy_step q₀ hq₀_nn hq₀_sum st
        refine ⟨q₁, hq₁_nn, hq₁_sum, ?_, ?_, hq₁_step⟩
        · intro S
          have h1 := hq₁_marg (S.map ⟨Fin.castLE prog₀.four_le, Fin.castLE_injective _⟩)
          have h2 : EntropyOperations.obs q₁ (fun x (i : S) => x (Fin.castLE (by have := prog₀.four_le; omega) i.1)) =
              EntropyOperations.obs q₁ (fun x (i : (S.map ⟨Fin.castLE prog₀.four_le, Fin.castLE_injective _⟩)) =>
                x (Fin.castLE (Nat.le_add_right _ st.size) i.1)) := by
            apply EntropyMaskLaws.obs_same; intro x₁ x₂
            simp only [funext_iff, Subtype.forall, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro h i ⟨a, ha, rfl⟩; exact h a ha
            · intro h a ha; exact h (Fin.castLE prog₀.four_le a) ⟨a, ha, rfl⟩
          have h3 : EntropyOperations.obs q₀ (fun x (i : (S.map ⟨Fin.castLE prog₀.four_le, Fin.castLE_injective _⟩)) => x i.1) =
              EntropyOperations.obs q₀ (fun x (i : S) => x (Fin.castLE prog₀.four_le i.1)) := by
            apply EntropyMaskLaws.obs_same; intro x₁ x₂
            simp only [funext_iff, Subtype.forall, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · intro h a ha; exact h (Fin.castLE prog₀.four_le a) ⟨a, ha, rfl⟩
            · rintro h i ⟨a, ha, rfl⟩; exact h a ha
          rw [h2, h1, h3, hq₀_match]
        · -- Pull back SatisfiesCopySteps from q₀ to q₁ via hq₁_marg!
          have hpull : ∀ {r : ℕ} (progr : CopyProgram r) (hr : r ≤ m₀),
              SatisfiesCopySteps progr hr (fun S => EntropyOperations.obs q₀ (fun x (i : S) => x i.1)) →
              SatisfiesCopySteps progr (by omega) (fun S => EntropyOperations.obs q₁ (fun x (i : S) => x i.1)) := by
            intro r progr
            induction progr with
            | base => intro _ _; trivial
            | @step r₀ progr' str ihr =>
              intro hr ⟨h1, h2⟩
              refine ⟨ihr (by omega) h1, ?_, ?_⟩
              · intro S₁ U hS₁ hU
                have := h2.1 S₁ U hS₁ hU
                have htr : ∀ A : Finset (Fin m₀),
                    EntropyOperations.obs q₁ (fun x (i : A.map ⟨Fin.castLE (Nat.le_add_right m₀ st.size), Fin.castLE_injective _⟩) => x i.1) =
                    EntropyOperations.obs q₀ (fun x (i : A) => x i.1) := by
                  intro A
                  rw [← hq₁_marg A]
                  apply EntropyMaskLaws.obs_same; intro x₁ x₂
                  simp only [funext_iff, Subtype.forall, Finset.mem_map, Function.Embedding.coeFn_mk]
                  constructor
                  · intro h a ha; exact h _ ⟨a, ha, rfl⟩
                  · rintro h i ⟨a, ha, rfl⟩; exact h a ha
                let emb := (⟨Fin.castLE (Nat.le_add_right m₀ st.size), Fin.castLE_injective _⟩ : Fin m₀ ↪ Fin (m₀ + st.size))
                have eL : (S₁.map ⟨fun i => ⟨r₀ + i.val, by have := i.isLt; omega⟩, fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ ∪
                    U.map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ : Finset (Fin (m₀ + st.size))) =
                    (S₁.map ⟨fun i => ⟨r₀ + i.val, by have := i.isLt; omega⟩, fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ ∪
                    U.map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ : Finset (Fin m₀)).map emb := by
                  ext x; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, emb]
                  constructor
                  · rintro (⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩)
                    · exact ⟨⟨r₀ + a.val, by have := a.isLt; omega⟩, Or.inl ⟨a, ha, rfl⟩, rfl⟩
                    · exact ⟨Fin.castLE (by omega) u, Or.inr ⟨u, hu, rfl⟩, rfl⟩
                  · rintro ⟨y, (⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩
                    · exact Or.inl ⟨a, ha, rfl⟩
                    · exact Or.inr ⟨u, hu, rfl⟩
                have eR : (S₁.map str.Y ∪ U).map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ =
                    ((S₁.map str.Y ∪ U).map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩).map emb := by
                  ext x; simp only [Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk, emb]
                  constructor
                  · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.castLE (by omega) i, ⟨i, hi, rfl⟩, rfl⟩
                  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
                dsimp only; rw [eL, eR, htr, htr]; exact this
              · intro S hSW
                let emb : Fin m₀ ↪ Fin (m₀ + st.size) := ⟨Fin.castLE (Nat.le_add_right m₀ st.size), Fin.castLE_injective _⟩
                let S₀ : Finset (Fin m₀) := Finset.univ.filter fun a => emb a ∈ S
                have hS_eq : S = S₀.map emb := by
                  ext x; simp only [Finset.mem_map, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro hx; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hSW hx)
                    exact ⟨Fin.castLE (by omega) a, hx, rfl⟩
                  · rintro ⟨a, ha, rfl⟩; exact ha
                have hS₀W : S₀ ⊆ (Finset.univ \ str.Z).map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ := by
                  intro a ha
                  have hx := hSW (Finset.mem_filter.mp ha).2
                  obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hx
                  exact Finset.mem_map.mpr ⟨b, hb, Fin.ext (by simpa [emb] using congrArg Fin.val hab)⟩
                have htr : ∀ A : Finset (Fin m₀),
                    EntropyOperations.obs q₁ (fun x (i : A.map emb) => x i.1) =
                    EntropyOperations.obs q₀ (fun x (i : A) => x i.1) := by
                  intro A; rw [← hq₁_marg A]
                  apply EntropyMaskLaws.obs_same; intro x₁ x₂
                  simp only [funext_iff, Subtype.forall, Finset.mem_map, Function.Embedding.coeFn_mk]
                  constructor
                  · intro h a ha; exact h _ ⟨a, ha, rfl⟩
                  · rintro h i ⟨a, ha, rfl⟩; exact h a ha
                have := h2.2 S₀ hS₀W
                have hmap_union (A B : Finset (Fin m₀)) : A.map emb ∪ B.map emb = (A ∪ B).map emb := by
                  ext x; simp only [Finset.mem_union, Finset.mem_map]
                  constructor
                  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
                    · exact ⟨a, Or.inl ha, rfl⟩
                    · exact ⟨a, Or.inr ha, rfl⟩
                  · rintro ⟨a, ha | ha, rfl⟩
                    · exact Or.inl ⟨a, ha, rfl⟩
                    · exact Or.inr ⟨a, ha, rfl⟩
                have eT : Finset.univ.map (⟨fun i : Fin str.size => ⟨r₀ + i.val, by have := i.isLt; omega⟩,
                      fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ : Fin str.size ↪ Fin (m₀ + st.size)) =
                    (Finset.univ.map (⟨fun i : Fin str.size => ⟨r₀ + i.val, by have := i.isLt; omega⟩,
                      fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ : Fin str.size ↪ Fin m₀)).map emb := by
                  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, emb]
                  constructor
                  · rintro ⟨a, rfl⟩; exact ⟨⟨r₀ + a.val, by have := a.isLt; omega⟩, ⟨a, rfl⟩, rfl⟩
                  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
                have eZ : str.Z.map (⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ : Fin r₀ ↪ Fin (m₀ + st.size)) =
                    (str.Z.map (⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ : Fin r₀ ↪ Fin m₀)).map emb := by
                  ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, emb]
                  constructor
                  · rintro ⟨a, ha, rfl⟩; exact ⟨Fin.castLE (by omega) a, ⟨a, ha, rfl⟩, rfl⟩
                  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
                dsimp only
                rw [hS_eq, eT, eZ, hmap_union, hmap_union, hmap_union, hmap_union, htr, htr, htr, htr]
                exact this
          exact hpull prog₀ le_rfl hq₀_steps
    obtain ⟨q, hq_nn, hq_sum, hq_match, hq_steps⟩ := hext prog
    let Hvec : Finset (Fin j) → ℝ := fun S => EntropyOperations.obs q (fun x (i : S) => x i.1)
    refine ⟨Hvec, ⟨?_, hq_steps⟩, ?_⟩
    · -- Elemental Shannon inequalities for Hvec
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- Hvec ∅ = 0
        have h1 : Hvec ∅ = EntropyOperations.obs q (fun _ => ()) :=
          EntropyMaskLaws.obs_same q _ _ (fun _ _ => by simp [funext_iff])
        rw [h1]; simp [EntropyOperations.obs, EntropyOperations.ent, EntropyPushforward.push, hq_sum]
      · -- 0 ≤ Hvec S
        intro S; unfold Hvec EntropyOperations.obs EntropyOperations.ent
        apply div_nonneg _ (Real.log_pos (by norm_num)).le
        apply Finset.sum_nonneg; intro y _
        have hp0 : 0 ≤ EntropyPushforward.push q (fun x (i : S) => x i.1) y :=
          EntropyPushforward.push_nonneg q hq_nn _ y
        have hp1 : EntropyPushforward.push q (fun x (i : S) => x i.1) y ≤ 1 := by
          rw [← hq_sum, ← EntropyPushforward.sum_push q (fun x (i : S) => x i.1)]
          exact Finset.single_le_sum (fun y' _ => EntropyPushforward.push_nonneg q hq_nn _ y') (Finset.mem_univ y)
        exact Real.negMulLog_nonneg hp0 hp1
      · -- Monotonicity Hvec (univ.erase i) ≤ Hvec univ (via submodularity / data processing!)
        intro i
        let Ei : Finset (Fin j) := Finset.univ.erase i
        let f (x : Fin j → Fin k) : (↥Ei → Fin k) × (Fin j → Fin k) × (Fin j → Fin k) :=
          (fun a => x a.1, x, x)
        let P := EntropyPushforward.push q f
        have hcond := EntropyShannon.conditional (fun u a b => P (u, a, b))
          (fun u a b => EntropyPushforward.push_nonneg q hq_nn f (u, a, b))
        have e1 : Hvec Finset.univ = EntropyOperations.ent P :=
          EntropyMaskLaws.obs_same q _ f (fun x₁ x₂ => by
            simp only [funext_iff, Subtype.forall, Finset.mem_univ, forall_true_left, f, Prod.mk.injEq]
            exact ⟨fun h => ⟨fun a _ => h a, h, h⟩, fun h => h.2.1⟩)
        have e2 : Hvec Ei = EntropyOperations.ent (fun u => ∑ a, ∑ b, P (u, a, b)) := by
          have := EntropyMaskLaws.obs_push q f Prod.fst
          have h1 : EntropyOperations.obs P Prod.fst = EntropyOperations.ent (fun u => ∑ a, ∑ b, P (u, a, b)) := by
            unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj_left]; congr 1; funext u; exact Fintype.sum_prod_type _
          rw [← h1, this]; rfl
        have e3 : Hvec Finset.univ = EntropyOperations.ent (fun z : (↥Ei → Fin k) × (Fin j → Fin k) => ∑ b, P (z.1, z.2, b)) := by
          have h1 : Hvec Finset.univ = EntropyOperations.obs q (fun x => ((f x).1, (f x).2.1)) :=
            EntropyMaskLaws.obs_same q _ _ (fun x₁ x₂ => by
              simp only [funext_iff, Subtype.forall, Finset.mem_univ, forall_true_left, f, Prod.mk.injEq]
              exact ⟨fun h => ⟨fun a _ => h a, h⟩, fun h => h.2⟩)
          have h2 := EntropyMaskLaws.obs_push q f (fun t => (t.1, t.2.1))
          rw [h1]
          change EntropyOperations.obs q ((fun t => (t.1, t.2.1)) ∘ f) = _
          rw [← h2]
          unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj12]
        have e4 : Hvec Finset.univ = EntropyOperations.ent (fun z : (↥Ei → Fin k) × (Fin j → Fin k) => ∑ a, P (z.1, a, z.2)) := by
          have h1 : Hvec Finset.univ = EntropyOperations.obs q (fun x => ((f x).1, (f x).2.2)) :=
            EntropyMaskLaws.obs_same q _ _ (fun x₁ x₂ => by
              simp only [funext_iff, Subtype.forall, Finset.mem_univ, forall_true_left, f, Prod.mk.injEq]
              exact ⟨fun h => ⟨fun a _ => h a, h⟩, fun h => h.2⟩)
          have h2 := EntropyMaskLaws.obs_push q f (fun t => (t.1, t.2.2))
          rw [h1]
          change EntropyOperations.obs q ((fun t => (t.1, t.2.2)) ∘ f) = _
          rw [← h2]
          unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj13]
        change Hvec Ei ≤ Hvec Finset.univ
        rw [e1, e2] at *; linarith [e3, e4]
      · -- Submodularity: Hvec (K ∪ {a, b}) + Hvec K ≤ Hvec (K ∪ {a}) + Hvec (K ∪ {b})
        intro a b K _ _ _
        let f (x : Fin j → Fin k) : (K → Fin k) × Fin k × Fin k := (fun u => x u.1, x a, x b)
        let P := EntropyPushforward.push q f
        have hcond := EntropyShannon.conditional (fun u x₁ x₂ => P (u, x₁, x₂))
          (fun u x₁ x₂ => EntropyPushforward.push_nonneg q hq_nn f (u, x₁, x₂))
        have e1 : Hvec (K ∪ {a, b}) = EntropyOperations.ent P :=
          EntropyMaskLaws.obs_same q _ f (fun x₁ x₂ => by
            simp only [funext_iff, Subtype.forall, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              f, Prod.mk.injEq]; constructor
            · intro h; exact ⟨fun u hu => h u (Or.inl hu), h a (Or.inr (Or.inl rfl)), h b (Or.inr (Or.inr rfl))⟩
            · rintro ⟨hK, ha', hb'⟩ u (hu | rfl | rfl); exact hK u hu; exact ha'; exact hb')
        have e2 : Hvec K = EntropyOperations.ent (fun u => ∑ x₁, ∑ x₂, P (u, x₁, x₂)) := by
          have := EntropyMaskLaws.obs_push q f Prod.fst
          have h1 : EntropyOperations.obs P Prod.fst = EntropyOperations.ent (fun u => ∑ x₁, ∑ x₂, P (u, x₁, x₂)) := by
            unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj_left]; congr 1; funext u; exact Fintype.sum_prod_type _
          rw [← h1, this]; rfl
        have e3 : Hvec (K ∪ {a}) = EntropyOperations.ent (fun z : (K → Fin k) × Fin k => ∑ x₂, P (z.1, z.2, x₂)) := by
          have h1 : Hvec (K ∪ {a}) = EntropyOperations.obs q (fun x => ((f x).1, (f x).2.1)) :=
            EntropyMaskLaws.obs_same q _ _ (fun x₁ x₂ => by
              simp only [funext_iff, Subtype.forall, Finset.mem_union, Finset.mem_singleton, f, Prod.mk.injEq]
              constructor
              · intro h; exact ⟨fun u hu => h u (Or.inl hu), h a (Or.inr rfl)⟩
              · rintro ⟨hK, ha'⟩ u (hu | rfl); exact hK u hu; exact ha')
          have h2 := EntropyMaskLaws.obs_push q f (fun t => (t.1, t.2.1))
          rw [h1]
          change EntropyOperations.obs q ((fun t => (t.1, t.2.1)) ∘ f) = _
          rw [← h2]
          unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj12]
        have e4 : Hvec (K ∪ {b}) = EntropyOperations.ent (fun z : (K → Fin k) × Fin k => ∑ x₁, P (z.1, x₁, z.2)) := by
          have h1 : Hvec (K ∪ {b}) = EntropyOperations.obs q (fun x => ((f x).1, (f x).2.2)) :=
            EntropyMaskLaws.obs_same q _ _ (fun x₁ x₂ => by
              simp only [funext_iff, Subtype.forall, Finset.mem_union, Finset.mem_singleton, f, Prod.mk.injEq]
              constructor
              · intro h; exact ⟨fun u hu => h u (Or.inl hu), h b (Or.inr rfl)⟩
              · rintro ⟨hK, hb'⟩ u (hu | rfl); exact hK u hu; exact hb')
          have h2 := EntropyMaskLaws.obs_push q f (fun t => (t.1, t.2.2))
          rw [h1]
          change EntropyOperations.obs q ((fun t => (t.1, t.2.2)) ∘ f) = _
          rw [← h2]
          unfold EntropyOperations.obs; rw [EntropyMaskLaws.proj13]
        rw [e1, e2, e3, e4]; exact hcond
    · -- proj4 Hvec = h'
      funext S
      rw [← hq_match S]
      apply EntropyMaskLaws.obs_same; intro x₁ x₂
      simp only [funext_iff, Subtype.forall, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h a ha; exact h (Fin.castLE prog.four_le a) ⟨a, ha, rfl⟩
      · rintro h i ⟨a, ha, rfl⟩; exact h a ha
  -- Now pass from Γ*_4 to cl(Γ*_4): since CopyLP Π is closed and bounded on any bounded proj4-ball!
  -- Actually, take a sequence h_n ∈ Γ*_4 converging to h; their lifts H_n ∈ CopyLP Π are uniformly bounded
  -- by `j * (∑ k, h {k} + 1)` via `copyLP_coord_bound`! By compactness of the box, a subsequence converges
  -- to a limit H ∈ CopyLP Π with proj4 H = h!
  have hseq : ∃ hn : ℕ → (Finset (Fin 4) → ℝ),
      (∀ n, IsEntropicVector 4 (hn n)) ∧ Tendsto hn atTop (𝓝 h) := by
    have h1 : ∀ n : ℕ, ∃ h' : Finset (Fin 4) → ℝ,
        IsEntropicVector 4 h' ∧ ∀ S : Finset (Fin 4), |h S - h' S| < 1 / ((n : ℝ) + 1) :=
      fun n => hh (1 / ((n : ℝ) + 1)) (by positivity)
    choose hn hnent hclose using h1
    refine ⟨hn, hnent, tendsto_pi_nhds.mpr fun S => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨N₀, fun n hn' => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlt := hclose n S
    have hinv : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
      have h2 := (div_lt_iff₀ hε).mp hN₀
      nlinarith
    exact hlt.trans hinv
  obtain ⟨hn, hnent, hnlim⟩ := hseq
  choose Hn hHn_mem hHn_proj using fun n => hent_mem (hn n) (hnent n)
  -- Uniform bound on Hn n S for all n and all S
  have hbdd_M : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ S : Finset (Fin j), 0 ≤ Hn n S ∧ Hn n S ≤ M := by
    -- Since hn → h, ∑ k : Fin 4, hn n {k} is bounded above!
    have hsum_lim : Tendsto (fun n => ∑ k : Fin 4, hn n {k}) atTop (𝓝 (∑ k : Fin 4, h {k})) := by
      have hk := fun k : Fin 4 => (tendsto_pi_nhds.mp hnlim) {k}
      simp_rw [Fin.sum_univ_four]
      exact (((hk 0).add (hk 1)).add (hk 2)).add (hk 3)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hsum_lim.eventually (gt_mem_nhds (by linarith : ∑ k : Fin 4, h {k} < ∑ k : Fin 4, h {k} + 1)))
    let B : ℝ := max (∑ k : Fin 4, h {k} + 1)
      (∑ n ∈ Finset.range N₁, |∑ k : Fin 4, hn n {k}|)
    refine ⟨(j : ℝ) * max B 0, by positivity, fun n S => ⟨(hHn_mem n).1.2.1 S, ?_⟩⟩
    have h1 := copyLP_coord_bound prog (hHn_mem n) S
    rw [hHn_proj n] at h1
    have h2 : ∑ k : Fin 4, hn n {k} ≤ max B 0 := by
      refine le_trans ?_ (le_max_left B 0)
      by_cases hn1 : N₁ ≤ n
      · exact (hN₁ n hn1).le.trans (le_max_left _ _)
      · refine (le_abs_self _).trans ?_
        have hmem : n ∈ Finset.range N₁ := Finset.mem_range.mpr (Nat.lt_of_not_le hn1)
        exact (Finset.single_le_sum (f := fun m => |∑ k : Fin 4, hn m {k}|) (fun _ _ => abs_nonneg _) hmem).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j))
  obtain ⟨M, hM0, hM⟩ := hbdd_M
  let box : Set (Finset (Fin j) → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 M
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨H, _, φ, hφ_mono, hH_lim⟩ := hbox_comp.tendsto_subseq (fun n => fun S _ => hM n S)
  -- CopyLP Π is closed under pointwise limits!
  have hH_pt : ∀ S : Finset (Fin j), Tendsto (fun n => Hn (φ n) S) atTop (𝓝 (H S)) :=
    tendsto_pi_nhds.mp hH_lim
  have hH_mem : H ∈ CopyLP prog := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact tendsto_nhds_unique (hH_pt ∅) (by simp_rw [fun n => (hHn_mem (φ n)).1.1]; exact tendsto_const_nhds)
    · exact fun S => ge_of_tendsto (hH_pt S) (Filter.Eventually.of_forall fun n => (hHn_mem (φ n)).1.2.1 S)
    · exact fun i => le_of_tendsto_of_tendsto (hH_pt _) (hH_pt _)
        (Filter.Eventually.of_forall fun n => (hHn_mem (φ n)).1.2.2.1 i)
    · exact fun a b K hab ha hb => le_of_tendsto_of_tendsto ((hH_pt _).add (hH_pt _)) ((hH_pt _).add (hH_pt _))
        (Filter.Eventually.of_forall fun n => (hHn_mem (φ n)).1.2.2.2 a b K hab ha hb)
    · have hSt : ∀ {m : ℕ} (prog' : CopyProgram m) (hm : m ≤ j),
          (∀ n, SatisfiesCopySteps prog' hm (Hn (φ n))) → SatisfiesCopySteps prog' hm H := by
        intro m prog'
        induction prog' with
        | base => intro _ _; trivial
        | step prog₀ st ih =>
          intro hm hall
          refine ⟨ih (by omega) fun n => (hall n).1, fun S₁ U hS₁ hU => ?_, fun S hSW => ?_⟩
          · exact tendsto_nhds_unique (hH_pt _)
              (by simpa only [fun n => (hall n).2.1 S₁ U hS₁ hU] using hH_pt _)
          · exact tendsto_nhds_unique ((((hH_pt _).add (hH_pt _)).sub (hH_pt _)).sub (hH_pt _))
              (by simp_rw [fun n => (hall n).2.2 S hSW]; exact tendsto_const_nhds)
      exact hSt prog le_rfl fun n => (hHn_mem (φ n)).2
  have hproj_cont : Continuous (proj4 prog.four_le) := continuous_pi fun S => continuous_apply _
  have hlim1 : Tendsto (fun n => proj4 prog.four_le (Hn (φ n))) atTop (𝓝 (proj4 prog.four_le H)) :=
    (hproj_cont.tendsto H).comp hH_lim
  have hlim2 : Tendsto (fun n => proj4 prog.four_le (Hn (φ n))) atTop (𝓝 h) := by
    simp_rw [hHn_proj]; exact hnlim.comp hφ_mono.tendsto_atTop
  exact ⟨H, hH_mem, tendsto_nhds_unique hlim1 hlim2⟩

/-! ### Part 5: Theorem 4 (a), (b), (c) via Hadamard--Cramer on `Q_0(Π)` -/

/-- Helper: every coordinate `h(1/2, 1, 1, 0, v)_S` has the form `a_S + b_S * v`
with `2 * a_S ∈ ℤ` and `b_S ∈ {0, 1}`. -/
lemma profile_zero_P_decomp (S : Finset (Fin 4)) :
    ∃ (a2 : ℤ) (b : ℤ), (b = 0 ∨ b = 1) ∧
      ∀ v : ℝ, hSlice 0 v S = (a2 : ℝ) / 2 + (b : ℝ) * v := by
  have hS : S = EntropyFixtures.decode (EntropyFixtures.code S) := (EntropyFixtures.decode_code S).symm
  rw [hS]
  generalize EntropyFixtures.code S = i
  fin_cases i
  · exact ⟨0, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]⟩
  · exact ⟨6, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨6, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨10, 1, Or.inr rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; ring⟩
  · exact ⟨3, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨8, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨8, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨12, 1, Or.inr rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; ring⟩
  · exact ⟨3, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨8, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨8, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨12, 1, Or.inr rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; ring⟩
  · exact ⟨6, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨10, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨10, 0, Or.inl rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; norm_num⟩
  · exact ⟨12, 1, Or.inr rfl, fun v => by simp [hSlice, profile4, EntropyFixtures.code_decode, EntropySlice.profile]; ring⟩

/-- Top-level helper collecting copy-step linear inequalities into a finite list. -/
noncomputable def copyStepsList {j n : ℕ} (indS : Finset (Fin j) → (Fin n → ℝ)) :
    ∀ {m : ℕ} (prog' : CopyProgram m) (_ : m ≤ j), List ((Fin n → ℝ) × ℝ)
  | _, .base, _ => []
  | _, @CopyProgram.step j₀ prog₀ st, hm =>
    let mkEq (r : Fin n → ℝ) (rhs : ℝ) : List ((Fin n → ℝ) × ℝ) := [(r, rhs), (-r, -rhs)]
    let embJ : Fin j₀ ↪ Fin j := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    let embT : Fin st.size ↪ Fin j := ⟨fun i => ⟨j₀ + i.val, by omega⟩, fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; dsimp at this; omega)⟩
    let Tset : Finset (Fin j) := Finset.univ.map embT
    let Zset : Finset (Fin j) := st.Z.map embJ
    let Wset : Finset (Fin j) := (Finset.univ \ st.Z).map embJ
    let cMarg := (Finset.univ : Finset (Finset (Fin st.size) × Finset (Fin j₀))).toList.flatMap fun p =>
      if p.1.Nonempty ∧ p.2 ⊆ st.Z then
        mkEq (indS (p.1.map embT ∪ p.2.map embJ) - indS ((p.1.map st.Y ∪ p.2).map embJ)) 0
      else []
    let cCI := (Wset.powerset).toList.flatMap fun S =>
      mkEq (indS (Tset ∪ Zset) + indS (S ∪ Zset) - indS Zset - indS (Tset ∪ S ∪ Zset)) 0
    copyStepsList indS prog₀ (by omega) ++ cMarg ++ cCI

/-- Linear-system encoding of `CopyLP Π` intersected with the slice `h(1/2, 1, 1, P/4, v)`:
each constraint `∑ k, A i k * z k ≤ b i` has integer coefficients with `∑ k, A i k ^ 2 ≤ 4`
(when `P = 0`). We prove both existence of `v > 0` at `P = 0` and the Hadamard--Cramer
lower bound `v* ≥ 2^(-2^j - 1)`. -/
lemma copyProgram_zero_defect_height {j : ℕ} (prog : CopyProgram j) :
    ∃ v_star : ℝ, (2 : ℝ) ^ (-(2 ^ j : ℤ) - 1) ≤ v_star ∧
      hSlice 0 v_star ∈ proj4 prog.four_le '' CopyLP prog := by
  classical
  -- Step 1: First show there exists SOME v > 0 with hSlice 0 v ∈ proj4 '' CopyLP Π!
  -- Encode Q(Π) = {(H, P, v) ∈ ℝ^(2^j + 2) | H ∈ CopyLP Π, proj4 H = h(1/2, 1, 1, P/4, v), P ≥ 0, v ≥ 0}
  -- as a finite linear system in `Fin (2^j + 2) → ℝ`!
  let NEj := { S : Finset (Fin j) // S.Nonempty }
  have hcardNEj : Fintype.card NEj = 2 ^ j - 1 := by
    have h1 : Fintype.card { S : Finset (Fin j) // S.Nonempty } + 1 = Fintype.card (Finset (Fin j)) := by
      have : Fintype.card { S : Finset (Fin j) // S ≠ ∅ } + 1 = Fintype.card (Finset (Fin j)) := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have := Fintype.card_pos (α := Finset (Fin j))
        omega
      simpa [Finset.nonempty_iff_ne_empty] using this
    rw [Fintype.card_finset, Fintype.card_fin] at h1
    exact Nat.eq_sub_of_add_eq h1
  -- For any finite list of inequalities `(row, rhs)` on `Fin n → ℝ`, we can call `compact_polyhedron_*`.
  -- Build a helper that converts `H ∈ CopyLP Π` to a finite list of linear inequalities with entries in `{-1, 0, 1}`
  -- and row squared-norm `≤ 4`!
  -- Represent unknowns for Q_0(Π) directly as `Fin (2^j) → ℝ`, via `e0 : Fin (2^j) ≃ Option NEj`,
  -- where `none` is the unknown `v` and `some S` is `H S` (with `H ∅ = 0` substituted out)!
  have hcardOpt : Fintype.card (Option NEj) = 2 ^ j := by
    rw [Fintype.card_option, hcardNEj]
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  let e0 : Fin (2 ^ j) ≃ Option NEj := (Fintype.equivFinOfCardEq hcardOpt).symm
  -- Helper: basis vector `δ(S)` on `Fin (2^j) → ℝ` (0 if S = ∅, else indicator of `e0.symm (some S)`).
  let indS (S : Finset (Fin j)) : Fin (2 ^ j) → ℝ :=
    if hS : S.Nonempty then fun k => if e0 k = some ⟨S, hS⟩ then 1 else 0 else 0
  let indV : Fin (2 ^ j) → ℝ := fun k => if e0 k = none then 1 else 0
  let toH (z : Fin (2 ^ j) → ℝ) (S : Finset (Fin j)) : ℝ :=
    if hS : S.Nonempty then z (e0.symm (some ⟨S, hS⟩)) else 0
  let toV (z : Fin (2 ^ j) → ℝ) : ℝ := z (e0.symm none)
  have hdot_indS (S : Finset (Fin j)) (z : Fin (2 ^ j) → ℝ) :
      ∑ k : Fin (2 ^ j), indS S k * z k = toH z S := by
    by_cases hS : S.Nonempty
    · simp only [indS, toH, dif_pos hS]
      rw [Finset.sum_eq_single (e0.symm (some ⟨S, hS⟩))]
      · simp
      · intro k _ hne; rw [if_neg (fun h => hne (e0.injective (h.trans (e0.apply_symm_apply _).symm))), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [indS, toH, hS]
  have hdot_indV (z : Fin (2 ^ j) → ℝ) : ∑ k : Fin (2 ^ j), indV k * z k = toV z := by
    dsimp only [indV, toV]
    rw [Finset.sum_eq_single (e0.symm none)]
    · simp
    · intro k _ hne; rw [if_neg (fun h => hne (e0.injective (h.trans (e0.apply_symm_apply _).symm))), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- First, prove `∃ v > 0, hSlice 0 v ∈ proj4 '' CopyLP Π` by working in `Fin (2^j + 1) → ℝ` (adding P)!
  have hex_vpos : ∃ v : ℝ, 0 < v ∧ hSlice 0 v ∈ proj4 prog.four_le '' CopyLP prog := by
    -- Add one extra coordinate `P` at index `Fin.last (2^j)` (total dimension `n1 = 2^j + 1`).
    -- Embed all constraints of `CopyLP Π` + `P ≥ 0, v ≥ 0` + `proj4 H = h(1/2, 1, 1, P/4, v)`.
    -- Collect constraints as a `List ((Fin (2^j + 1) → ℝ) × ℝ)`!
    let n1 := 2 ^ j + 1
    let lift0 (r : Fin (2 ^ j) → ℝ) : Fin n1 → ℝ := Fin.snoc r 0
    let indP1 : Fin n1 → ℝ := Fin.snoc 0 1
    let toH1 (z : Fin n1 → ℝ) : Finset (Fin j) → ℝ := toH (Fin.init z)
    let toV1 (z : Fin n1 → ℝ) : ℝ := toV (Fin.init z)
    let toP1 (z : Fin n1 → ℝ) : ℝ := z (Fin.last (2 ^ j))
    have hdot_lift (r : Fin (2 ^ j) → ℝ) (z : Fin n1 → ℝ) :
        ∑ k : Fin n1, lift0 r k * z k = ∑ k : Fin (2 ^ j), r k * Fin.init z k := by
      rw [Fin.sum_univ_castSucc]
      simp [lift0, Fin.init]
    have hdot_P1 (z : Fin n1 → ℝ) : ∑ k : Fin n1, indP1 k * z k = toP1 z := by
      rw [Fin.sum_univ_castSucc]
      simp [indP1, toP1]
    -- Build the finite list of constraints for Q(Π):
    let mkEq (r : Fin n1 → ℝ) (rhs : ℝ) : List ((Fin n1 → ℝ) × ℝ) := [(r, rhs), (-r, -rhs)]
    -- 1. Nonnegativity: -H S ≤ 0, -v ≤ 0, -P ≤ 0
    let cNonneg : List ((Fin n1 → ℝ) × ℝ) :=
      (Finset.univ.toList.map fun S : Finset (Fin j) => (-lift0 (indS S), 0)) ++
      [(-lift0 indV, 0), (-indP1, 0)]
    -- 2. Elemental monotonicity: H (univ.erase i) - H univ ≤ 0
    let cMono : List ((Fin n1 → ℝ) × ℝ) :=
      Finset.univ.toList.map fun i : Fin j => (lift0 (indS (Finset.univ.erase i) - indS Finset.univ), 0)
    -- 3. Elemental submodularity: H(K ∪ {a,b}) + H(K) - H(K ∪ {a}) - H(K ∪ {b}) ≤ 0
    let cSubmod : List ((Fin n1 → ℝ) × ℝ) :=
      (Finset.univ : Finset (Fin j × Fin j × Finset (Fin j))).toList.flatMap fun t =>
        if t.1 ≠ t.2.1 ∧ t.1 ∉ t.2.2 ∧ t.2.1 ∉ t.2.2 then
          [(lift0 (indS (t.2.2 ∪ {t.1, t.2.1}) + indS t.2.2 - indS (t.2.2 ∪ {t.1}) - indS (t.2.2 ∪ {t.2.1})), 0)]
        else []
    -- 4. Copy step equalities collected recursively over Π
    let cCopySteps : List ((Fin n1 → ℝ) × ℝ) :=
      copyStepsList (fun S => lift0 (indS S)) prog le_rfl
    -- 5. Profile equalities on Fin 4: H(castLE S) = profile4 (1/2) 1 1 (P/4) v S
    let cProf : List ((Fin n1 → ℝ) × ℝ) :=
      (Finset.univ : Finset (Finset (Fin 4))).toList.flatMap fun S =>
        let a := profile4 (1 / 2) 1 1 0 0 S
        let bP := profile4 0 0 0 (1 / 4) 0 S
        let bV := profile4 0 0 0 0 1 S
        let S' := S.map ⟨Fin.castLE prog.four_le, Fin.castLE_injective _⟩
        mkEq (lift0 (indS S' - bV • indV) - bP • indP1) a
    let allC := cNonneg ++ cMono ++ cSubmod ++ cCopySteps ++ cProf
    let mC := allC.length
    let A : Fin mC → (Fin n1 → ℝ) := fun i => (allC.get i).1
    let b : Fin mC → ℝ := fun i => (allC.get i).2
    -- Equivalence: z satisfies all constraints ↔ toH1 z ∈ CopyLP Π ∧ 0 ≤ toP1 z ∧ 0 ≤ toV1 z ∧ proj4 (toH1 z) = profile4 (1/2) 1 1 (toP1 z / 4) (toV1 z)
    have hfeas_iff : ∀ z : Fin n1 → ℝ, (∀ i : Fin mC, ∑ k, A i k * z k ≤ b i) ↔
        toH1 z ∈ CopyLP prog ∧ 0 ≤ toP1 z ∧ 0 ≤ toV1 z ∧
          proj4 prog.four_le (toH1 z) = profile4 (1 / 2) 1 1 (toP1 z / 4) (toV1 z) := by
      intro z
      have hlist : (∀ i : Fin mC, ∑ k, A i k * z k ≤ b i) ↔ ∀ p ∈ allC, ∑ k, p.1 k * z k ≤ p.2 := by
        constructor
        · intro h p hp
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
          exact h i
        · intro h i; exact h _ (List.get_mem allC i)
      rw [hlist]
      have hmkEq : ∀ (r : Fin n1 → ℝ) (rhs : ℝ),
          (∀ p ∈ mkEq r rhs, ∑ k, p.1 k * z k ≤ p.2) ↔ ∑ k, r k * z k = rhs := by
        intro r rhs
        simp only [mkEq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        constructor
        · rintro ⟨h1, h2⟩; linarith
        · intro h; exact ⟨by linarith, by linarith⟩
      have hcopy_iff : ∀ {m : ℕ} (prog' : CopyProgram m) (hm : m ≤ j),
          (∀ p ∈ copyStepsList (fun S => lift0 (indS S)) prog' hm, ∑ k, p.1 k * z k ≤ p.2) ↔
            SatisfiesCopySteps prog' hm (toH1 z) := by
        intro m prog'
        induction prog' with
        | base => intro _; simp [copyStepsList, SatisfiesCopySteps]
        | @step j₀ prog₀ st ih =>
          intro hm
          simp only [copyStepsList, List.mem_append, or_imp, forall_and, and_assoc, SatisfiesCopySteps, ih (by omega),
            List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, Finset.mem_powerset]
          refine and_congr Iff.rfl (and_congr ?_ ?_)
          · constructor
            · intro h S₁ U hS₁ hU
              let embJ : Fin j₀ ↪ Fin j := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
              let embT : Fin st.size ↪ Fin j := ⟨fun i => ⟨j₀ + i.val, by have := i.isLt; omega⟩,
                fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
              have h1 : ∀ p ∈ mkEq (lift0 (indS (S₁.map embT ∪ U.map embJ)) - lift0 (indS ((S₁.map st.Y ∪ U).map embJ))) 0,
                  ∑ k, p.1 k * z k ≤ p.2 := fun p hp =>
                h p ⟨(S₁, U), by simpa [hS₁, hU, embJ, embT, mkEq] using hp⟩
              rw [hmkEq] at h1
              simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot_lift, hdot_indS] at h1
              linarith
            · rintro h p ⟨⟨S₁, U⟩, hp⟩
              split_ifs at hp with hc
              · exact (hmkEq _ 0).mpr (by
                  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot_lift, hdot_indS]
                  linarith [h S₁ U hc.1 hc.2]) p hp
              · simp at hp
          · constructor
            · intro h S hSW
              have h1 : ∀ p ∈ mkEq _ 0, ∑ k, p.1 k * z k ≤ p.2 := fun p hp => h p ⟨S, hSW, hp⟩
              rw [hmkEq] at h1
              simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, hdot_lift, hdot_indS] at h1
              exact h1
            · rintro h p ⟨S, hSW, hp⟩
              exact (hmkEq _ 0).mpr (by
                simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
                  Finset.sum_add_distrib, hdot_lift, hdot_indS]
                exact h S hSW) p hp
      -- Simplify each of cNonneg, cMono, cSubmod, cProf
      have hcNonneg : (∀ p ∈ cNonneg, ∑ k, p.1 k * z k ≤ p.2) ↔
          (∀ S, 0 ≤ toH1 z S) ∧ 0 ≤ toV1 z ∧ 0 ≤ toP1 z := by
        simp only [cNonneg, List.mem_append, or_imp, forall_and, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false,
          forall_exists_index, forall_apply_eq_imp_iff, forall_eq_or_imp, forall_eq,
          Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hdot_lift, hdot_indS, hdot_indV, hdot_P1]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨fun S => by linarith [h1 S], by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨fun S => by linarith [h1 S], by linarith, by linarith⟩
      have hcMono : (∀ p ∈ cMono, ∑ k, p.1 k * z k ≤ p.2) ↔
          ∀ i : Fin j, toH1 z (Finset.univ.erase i) ≤ toH1 z Finset.univ := by
        simp only [cMono, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff, hdot_lift, Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib, hdot_indS]
        exact forall_congr' fun i => sub_nonpos
      have hcSubmod : (∀ p ∈ cSubmod, ∑ k, p.1 k * z k ≤ p.2) ↔
          ∀ (a b : Fin j) (K : Finset (Fin j)), a ≠ b → a ∉ K → b ∉ K →
            toH1 z (K ∪ {a, b}) + toH1 z K ≤ toH1 z (K ∪ {a}) + toH1 z (K ∪ {b}) := by
        simp only [cSubmod, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
        constructor
        · intro h a b K hab ha hb
          have h1 := h (lift0 (indS (K ∪ {a, b}) + indS K - indS (K ∪ {a}) - indS (K ∪ {b})), 0)
            ⟨(a, b, K), by simp [hab, ha, hb]⟩
          rw [hdot_lift] at h1
          simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, hdot_indS] at h1
          linarith
        · rintro h p ⟨⟨a, b, K⟩, hp⟩
          split_ifs at hp with hc
          · simp only [List.mem_singleton] at hp; subst hp
            rw [hdot_lift]
            simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, hdot_indS]
            linarith [h a b K hc.1 hc.2.1 hc.2.2]
          · simp at hp
      have hcProf : (∀ p ∈ cProf, ∑ k, p.1 k * z k ≤ p.2) ↔
          proj4 prog.four_le (toH1 z) = profile4 (1 / 2) 1 1 (toP1 z / 4) (toV1 z) := by
        simp only [cProf, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
        have hlin_prof : ∀ (S : Finset (Fin 4)) (P v : ℝ),
            profile4 (1 / 2) 1 1 (P / 4) v S =
              profile4 (1 / 2) 1 1 0 0 S + P * profile4 0 0 0 (1 / 4) 0 S + v * profile4 0 0 0 0 1 S := by
          intro S P v
          have h1 : profile4 (1 / 2) 1 1 0 0 + P • profile4 0 0 0 (1 / 4) 0 + v • profile4 0 0 0 0 1 =
              profile4 (1 / 2) 1 1 (P / 4) v := by
            rw [profile4_smul, profile4_smul, profile4_add, profile4_add]; congr 1 <;> ring
          simpa using (congrFun h1 S).symm
        constructor
        · intro h; funext S
          have h1 : ∀ p ∈ mkEq _ _, ∑ k, p.1 k * z k ≤ p.2 := fun p hp => h p ⟨S, hp⟩
          rw [hmkEq] at h1
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum, hdot_lift, hdot_indS, hdot_indV, hdot_P1] at h1
          rw [hlin_prof S (toP1 z) (toV1 z)]; unfold proj4; linarith
        · rintro h p ⟨S, hp⟩
          exact (hmkEq _ _).mpr (by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
              mul_assoc, ← Finset.mul_sum, hdot_lift, hdot_indS, hdot_indV, hdot_P1]
            have hS := congrFun h S
            rw [hlin_prof S (toP1 z) (toV1 z)] at hS
            unfold proj4 at hS; linarith) p hp
      simp only [allC, List.mem_append, or_imp, forall_and]
      rw [hcNonneg, hcMono, hcSubmod, show (∀ p ∈ cCopySteps, ∑ k, p.1 k * z k ≤ p.2) ↔
        SatisfiesCopySteps prog le_rfl (toH1 z) from hcopy_iff prog le_rfl, hcProf]
      have hH0 : toH1 z ∅ = 0 := by simp [toH1, toH]
      constructor
      · rintro ⟨⟨⟨⟨⟨hnn, hv, hp⟩, hmo⟩, hsm⟩, hcs⟩, hpr⟩
        exact ⟨⟨⟨hH0, hnn, hmo, hsm⟩, hcs⟩, hp, hv, hpr⟩
      · rintro ⟨⟨⟨_, hnn, hmo, hsm⟩, hcs⟩, hp, hv, hpr⟩
        exact ⟨⟨⟨⟨⟨hnn, hv, hp⟩, hmo⟩, hsm⟩, hcs⟩, hpr⟩
    -- Uniform boundedness of Q(Π): |z k| ≤ 9 * j + 1!
    have hbdd_Q : ∀ z : Fin n1 → ℝ, (∀ i : Fin mC, ∑ k, A i k * z k ≤ b i) →
        ∀ k : Fin n1, |z k| ≤ 9 * (j : ℝ) + 1 := by
      intro z hz
      obtain ⟨hLP, hP0, hV0, hpr⟩ := (hfeas_iff z).mp hz
      -- From U4(proj4 (toH1 z)) ≥ 0, we have 1/2 - P/2 - v ≥ 0 ⇒ P ≤ 1 and v ≤ 1/2!
      have hU_nn : 0 ≤ U4 (proj4 prog.four_le (toH1 z)) := by
        have hsub := (submodular_of_elemental hLP.1).2
        let e4 : Fin 4 ↪ Fin j := ⟨Fin.castLE prog.four_le, Fin.castLE_injective _⟩
        have h1 := hsub (({0, 2} : Finset (Fin 4)).map e4) (({1, 2} : Finset (Fin 4)).map e4)
        have hu : ({0, 2} : Finset (Fin 4)).map e4 ∪ ({1, 2} : Finset (Fin 4)).map e4 =
            ({0, 1, 2} : Finset (Fin 4)).map e4 := by
          rw [← Finset.map_union]; exact congrArg (Finset.map e4) (by decide)
        have hi : ({0, 2} : Finset (Fin 4)).map e4 ∩ ({1, 2} : Finset (Fin 4)).map e4 =
            ({2} : Finset (Fin 4)).map e4 := by
          rw [← Finset.map_inter]; exact congrArg (Finset.map e4) (by decide)
        rw [hu, hi] at h1
        unfold U4 proj4; linarith
      rw [hpr, (profile4_identities ..).2.1] at hU_nn
      have hP_le1 : toP1 z ≤ 1 := by linarith
      have hV_le : toV1 z ≤ 1 / 2 := by linarith
      have hsum4 : ∑ k : Fin 4, proj4 prog.four_le (toH1 z) {k} = 9 := by
        rw [hpr]
        simp only [Fin.sum_univ_four, profile4, EntropySlice.profile]
        have c0 : (EntropyFixtures.code {0}).val = 1 := by decide
        have c1 : (EntropyFixtures.code {1}).val = 2 := by decide
        have c2 : (EntropyFixtures.code {2}).val = 4 := by decide
        have c3 : (EntropyFixtures.code {3}).val = 8 := by decide
        rw [c0, c1, c2, c3]; norm_num
      intro k
      refine Fin.lastCases ?_ ?_ k
      · -- P coordinate
        change |toP1 z| ≤ 9 * (j : ℝ) + 1
        rw [abs_of_nonneg hP0]; linarith [Nat.cast_nonneg (α := ℝ) j]
      · intro k0
        change |Fin.init z k0| ≤ 9 * (j : ℝ) + 1
        cases hk : e0 k0 with
        | none =>
          have h1 : Fin.init z k0 = toV1 z := by
            dsimp [toV1, toV]; congr 1; exact (e0.symm_apply_eq.mpr hk.symm).symm
          rw [h1, abs_of_nonneg hV0]; linarith [Nat.cast_nonneg (α := ℝ) j]
        | some S =>
          have h1 : Fin.init z k0 = toH1 z S.1 := by
            dsimp [toH1, toH]; rw [dif_pos S.2]; congr 1; exact (e0.symm_apply_eq.mpr hk.symm).symm
          rw [h1, abs_of_nonneg (hLP.1.2.1 S.1)]
          have h2 := copyLP_coord_bound prog hLP S.1
          rw [hsum4] at h2; linarith
    -- Suppose for contradiction that ∀ v > 0, hSlice 0 v ∉ proj4 '' CopyLP Π!
    by_contra hnone; push Not at hnone
    -- Then every vertex z of Q(Π) with toP1 z = 0 has toV1 z = 0!
    -- Since there are finitely many vertices, let C = max { toV1 z / toP1 z | z vertex, toP1 z > 0 } (or 0).
    have hfin := finite_polyVertices A b
    let Vset := hfin.toFinset
    let C : ℝ := ∑ z ∈ Vset, if 0 < toP1 z then toV1 z / toP1 z else 0
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun z hz => by
      split_ifs with hP
      · obtain ⟨_, _, hV0, _⟩ := (hfeas_iff z).mp (hfin.mem_toFinset.mp hz).1
        exact div_nonneg hV0 hP.le
      · exact le_rfl
    have hvert_le : ∀ z : Fin n1 → ℝ, IsPolyVertex A b z →
        ∑ k : Fin n1, (lift0 indV k - C * indP1 k) * z k ≤ 0 := by
      intro z hz
      have hdot_eq : ∑ k : Fin n1, (lift0 indV k - C * indP1 k) * z k = toV1 z - C * toP1 z := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hdot_lift, hdot_indV, hdot_P1]; rfl
      rw [hdot_eq]
      obtain ⟨hLP, hP0, hV0, hpr⟩ := (hfeas_iff z).mp hz.1
      by_cases hPpos : 0 < toP1 z
      · have hleC : toV1 z / toP1 z ≤ C := by
          have hzmem : z ∈ Vset := hfin.mem_toFinset.mpr hz
          have := Finset.single_le_sum (f := fun w => if 0 < toP1 w then toV1 w / toP1 w else 0)
            (fun w hw => by
              split_ifs with hPw
              · exact div_nonneg ((hfeas_iff w).mp (hfin.mem_toFinset.mp hw).1).2.2.1 hPw.le
              · exact le_rfl) hzmem
          simpa [hPpos] using this
        have := (div_le_iff₀ hPpos).mp hleC
        linarith
      · have hPeq0 : toP1 z = 0 := le_antisymm (not_lt.mp hPpos) hP0
        have hVeq0 : toV1 z = 0 := by
          by_contra hVne
          have hVpos : 0 < toV1 z := lt_of_le_of_ne hV0 (Ne.symm hVne)
          have hmem : hSlice 0 (toV1 z) ∈ proj4 prog.four_le '' CopyLP prog := by
            refine ⟨toH1 z, hLP, ?_⟩
            rw [hpr, hPeq0]; simp [hSlice]
          exact hnone (toV1 z) hVpos hmem
        rw [hPeq0, hVeq0]; norm_num
    -- By compact_polyhedron_le_zero_of_vertices, EVERY z ∈ Q(Π) satisfies toV1 z ≤ C * toP1 z!
    have hall_le := compact_polyhedron_le_zero_of_vertices A b (fun k => lift0 indV k - C * indP1 k)
      (9 * (j : ℝ) + 1) hbdd_Q hvert_le
    -- Contradicts Theorem 2(b) at x = 1 / (C + 1) > 0!
    have hx_pos : 0 < 1 / (C + 1) := by positivity
    have hBpos : 0 < sliceB (1 / (C + 1)) := thm_slice_lattice_inner.1 (1 / (C + 1)) hx_pos
    have hex_y : ∃ y : ℝ, 0 < y ∧ InAlmostEntropicCone 4 (hSlice (1 / (C + 1)) y) := by
      by_contra h0; push Not at h0
      have : sliceB (1 / (C + 1)) ≤ 0 := csSup_le ⟨0, le_rfl, hSlice_zero_mem _⟩ (fun y ⟨_, hm⟩ => by
        by_contra hgt; push Not at hgt; exact h0 y hgt hm)
      linarith
    obtain ⟨y, hy_pos, hy_cone⟩ := hex_y
    obtain ⟨H, hH_LP, hH_proj⟩ := inAlmostEntropicCone_subset_copyCone j _ hy_cone j le_rfl prog
    -- Pack (H, y / (C + 1), y) into z : Fin n1 → ℝ
    let z0 : Fin (2 ^ j) → ℝ := fun k => match e0 k with | none => y | some S => H S.1
    let z : Fin n1 → ℝ := Fin.snoc z0 (y / (C + 1))
    have hz_feas : ∀ i : Fin mC, ∑ k, A i k * z k ≤ b i := by
      rw [hfeas_iff]
      have hH_eq : toH1 z = H := by
        funext S; dsimp [toH1, toH, z, z0]
        by_cases hS : S.Nonempty
        · simp [hS, Fin.init_snoc]
        · rw [dif_neg hS, Finset.not_nonempty_iff_eq_empty.mp hS, hH_LP.1.1]
      have hV_eq : toV1 z = y := by dsimp [toV1, toV, z, z0]; simp [Fin.init_snoc]
      have hP_eq : toP1 z = y / (C + 1) := by dsimp [toP1, z]; simp
      rw [hH_eq, hV_eq, hP_eq]
      refine ⟨hH_LP, by positivity, hy_pos.le, ?_⟩
      rw [hH_proj]; unfold hSlice; congr 1; ring
    have hcontra := hall_le z hz_feas
    have hdot_eq : ∑ k : Fin n1, (lift0 indV k - C * indP1 k) * z k = toV1 z - C * toP1 z := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hdot_lift, hdot_indV, hdot_P1]; rfl
    rw [hdot_eq] at hcontra
    have hV_eq : toV1 z = y := by dsimp [toV1, toV, z, z0]; simp [Fin.init_snoc]
    have hP_eq : toP1 z = y / (C + 1) := by dsimp [toP1, z]; simp
    rw [hV_eq, hP_eq] at hcontra
    have h1 : y - C * (y / (C + 1)) = y / (C + 1) := by field_simp [(by linarith : C + 1 ≠ 0)]; ring
    rw [h1] at hcontra
    linarith [div_pos hy_pos (by linarith : 0 < C + 1)]
  -- Step 2: Restrict to P = 0 (`Q_0(Π) ⊆ ℝ^(2^j)`), maximize `v` at a vertex `z*` with `v* > 0`,
  -- and apply Cramer's rule + Hadamard's inequality!
  let mkEq0 (r : Fin (2 ^ j) → ℝ) (rhs : ℝ) : List ((Fin (2 ^ j) → ℝ) × ℝ) := [(r, rhs), (-r, -rhs)]
  let cNonneg0 : List ((Fin (2 ^ j) → ℝ) × ℝ) :=
    (Finset.univ.toList.map fun S : Finset (Fin j) => (-indS S, 0)) ++ [(-indV, 0)]
  let cMono0 : List ((Fin (2 ^ j) → ℝ) × ℝ) :=
    Finset.univ.toList.map fun i : Fin j => (indS (Finset.univ.erase i) - indS Finset.univ, 0)
  let cSubmod0 : List ((Fin (2 ^ j) → ℝ) × ℝ) :=
    (Finset.univ : Finset (Fin j × Fin j × Finset (Fin j))).toList.flatMap fun t =>
      if t.1 ≠ t.2.1 ∧ t.1 ∉ t.2.2 ∧ t.2.1 ∉ t.2.2 then
        [(indS (t.2.2 ∪ {t.1, t.2.1}) + indS t.2.2 - indS (t.2.2 ∪ {t.1}) - indS (t.2.2 ∪ {t.2.1}), 0)]
      else []
  let cCopySteps0 : List ((Fin (2 ^ j) → ℝ) × ℝ) :=
    copyStepsList indS prog le_rfl
  let cProf0 : List ((Fin (2 ^ j) → ℝ) × ℝ) :=
    (Finset.univ : Finset (Finset (Fin 4))).toList.flatMap fun S =>
      let a := hSlice 0 0 S
      let bV := profile4 0 0 0 0 1 S
      let S' := S.map ⟨Fin.castLE prog.four_le, Fin.castLE_injective _⟩
      mkEq0 (indS S' - bV • indV) a
  let allC0 := cNonneg0 ++ cMono0 ++ cSubmod0 ++ cCopySteps0 ++ cProf0
  let m0 := allC0.length
  let A0 : Fin m0 → (Fin (2 ^ j) → ℝ) := fun i => (allC0.get i).1
  let b0 : Fin m0 → ℝ := fun i => (allC0.get i).2
  -- Key structural properties of every constraint (r, rhs) ∈ allC0:
  -- (1) r has integer entries, (2) ∑ k, r k ^ 2 ≤ 4, (3) 2 * rhs is an integer!
  have hrow_props : ∀ p ∈ allC0,
      (∀ k : Fin (2 ^ j), ∃ z : ℤ, p.1 k = (z : ℝ)) ∧
      (∑ k : Fin (2 ^ j), p.1 k ^ 2 ≤ 4) ∧
      (∃ z : ℤ, 2 * p.2 = (z : ℝ)) := by
    -- Helper: row norm bound for combinations of ≤ 4 indicator vectors `± indS` / `± indV`!
    have hnorm_sum_le : ∀ (u v : Fin (2 ^ j) → ℝ),
        (∑ k, |u k| ≤ 2) → (∀ k, u k = 0 ∨ u k = 1 ∨ u k = -1) →
        ∑ k, u k ^ 2 ≤ 2 := fun u _ h1 h2 => by
      calc ∑ k, u k ^ 2 ≤ ∑ k, |u k| := Finset.sum_le_sum fun k _ => by
            rcases h2 k with h | h | h <;> simp [h]
        _ ≤ 2 := h1
    have hindS_int (S : Finset (Fin j)) (k : Fin (2 ^ j)) : ∃ z : ℤ, indS S k = (z : ℝ) := by
      by_cases hS : S.Nonempty
      · simp only [indS, dif_pos hS]; split_ifs; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩
      · simp only [indS, dif_neg hS, Pi.zero_apply]; exact ⟨0, by simp⟩
    have hindV_int (k : Fin (2 ^ j)) : ∃ z : ℤ, indV k = (z : ℝ) := by
      dsimp [indV]; split_ifs; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩
    have hindS_sq (S : Finset (Fin j)) : ∑ k, indS S k ^ 2 ≤ 1 := by
      by_cases hS : S.Nonempty
      · simp only [indS, dif_pos hS]
        rw [Finset.sum_eq_single (e0.symm (some ⟨S, hS⟩))]
        · simp
        · intro k _ hne; rw [if_neg (fun h => hne (e0.injective (h.trans (e0.apply_symm_apply _).symm)))]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [indS, hS]
    have hindV_sq : ∑ k, indV k ^ 2 ≤ 1 := by
      dsimp [indV]
      rw [Finset.sum_eq_single (e0.symm none)]
      · simp
      · intro k _ hne; rw [if_neg (fun h => hne (e0.injective (h.trans (e0.apply_symm_apply _).symm)))]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq_sub_le2 (u v : Fin (2 ^ j) → ℝ) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
        (hu1 : ∑ k, u k ^ 2 ≤ 1) (hv1 : ∑ k, v k ^ 2 ≤ 1) :
        ∑ k, (u k - v k) ^ 2 ≤ 2 := by
      calc ∑ k, (u k - v k) ^ 2
          ≤ ∑ k, (u k ^ 2 + v k ^ 2) := Finset.sum_le_sum fun k _ => by nlinarith [hu k, hv k]
        _ = (∑ k, u k ^ 2) + (∑ k, v k ^ 2) := Finset.sum_add_distrib
        _ ≤ 2 := by linarith
    have hsq_4_le4 (u₁ u₂ v₁ v₂ : Fin (2 ^ j) → ℝ)
        (h1 : ∀ k, u₁ k = 0 ∨ u₁ k = 1) (h2 : ∀ k, u₂ k = 0 ∨ u₂ k = 1)
        (h3 : ∀ k, v₁ k = 0 ∨ v₁ k = 1) (h4 : ∀ k, v₂ k = 0 ∨ v₂ k = 1)
        (s1 : ∑ k, u₁ k ≤ 1) (s2 : ∑ k, u₂ k ≤ 1) (s3 : ∑ k, v₁ k ≤ 1) (s4 : ∑ k, v₂ k ≤ 1)
        (hdisj_u : ∀ k, u₁ k = 0 ∨ u₂ k = 0) (hdisj_v : ∀ k, v₁ k = 0 ∨ v₂ k = 0) :
        ∑ k, (u₁ k + u₂ k - v₁ k - v₂ k) ^ 2 ≤ 4 := by
      -- Since u₁, u₂ have disjoint supports (each ≤ 1) and v₁, v₂ have disjoint supports (each ≤ 1),
      -- at each k, (u₁+u₂) ∈ {0, 1} and (v₁+v₂) ∈ {0, 1}, so (u₁+u₂-v₁-v₂)^2 ≤ u₁ + u₂ + v₁ + v₂!
      calc ∑ k, (u₁ k + u₂ k - v₁ k - v₂ k) ^ 2
          ≤ ∑ k, (u₁ k + u₂ k + v₁ k + v₂ k) := Finset.sum_le_sum fun k _ => by
            rcases h1 k with a1 | a1 <;> rcases h2 k with a2 | a2 <;>
              rcases h3 k with a3 | a3 <;> rcases h4 k with a4 | a4 <;>
              (try (rcases hdisj_u k with h | h <;> linarith)) <;>
              (try (rcases hdisj_v k with h | h <;> linarith)) <;>
              simp [a1, a2, a3, a4] <;> norm_num
        _ = (∑ k, u₁ k) + (∑ k, u₂ k) + (∑ k, v₁ k) + (∑ k, v₂ k) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ 4 := by linarith
    have hindS_01 (S : Finset (Fin j)) (k : Fin (2 ^ j)) : indS S k = 0 ∨ indS S k = 1 := by
      by_cases hS : S.Nonempty
      · simp only [indS, dif_pos hS]; split_ifs <;> simp
      · simp [indS, hS]
    have hsub_int : ∀ {u v : Fin (2 ^ j) → ℝ}, (∀ k, ∃ z : ℤ, u k = z) → (∀ k, ∃ z : ℤ, v k = z) →
        ∀ k, ∃ z : ℤ, (u - v) k = z := fun hu hv k =>
      let ⟨z1, h1⟩ := hu k; let ⟨z2, h2⟩ := hv k; ⟨z1 - z2, by simp [h1, h2]⟩
    have hadd_int : ∀ {u v : Fin (2 ^ j) → ℝ}, (∀ k, ∃ z : ℤ, u k = z) → (∀ k, ∃ z : ℤ, v k = z) →
        ∀ k, ∃ z : ℤ, (u + v) k = z := fun hu hv k =>
      let ⟨z1, h1⟩ := hu k; let ⟨z2, h2⟩ := hv k; ⟨z1 + z2, by simp [h1, h2]⟩
    have hindS_sum (S : Finset (Fin j)) : ∑ k, indS S k ≤ 1 := by
      have : ∑ k, indS S k = ∑ k, indS S k ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rcases hindS_01 S k with h | h <;> simp [h]
      rw [this]; exact hindS_sq S
    have hindS_disj {S₁ S₂ : Finset (Fin j)} (hne : S₁ ≠ S₂) (k : Fin (2 ^ j)) :
        indS S₁ k = 0 ∨ indS S₂ k = 0 := by
      by_cases h1 : S₁.Nonempty
      · by_cases h2 : S₂.Nonempty
        · simp only [indS, dif_pos h1, dif_pos h2]
          by_cases hk1 : e0 k = some ⟨S₁, h1⟩
          · right; rw [if_neg (fun hk2 => hne (congrArg Subtype.val (Option.some.inj (hk1.symm.trans hk2))))]
          · left; rw [if_neg hk1]
        · right; simp [indS, h2]
      · left; simp [indS, h1]
    have hneg_prop : ∀ (r : Fin (2 ^ j) → ℝ) (rhs : ℝ),
        ((∀ k, ∃ z : ℤ, r k = (z : ℝ)) ∧ (∑ k, r k ^ 2 ≤ 4) ∧ (∃ z : ℤ, 2 * rhs = (z : ℝ))) →
        ((∀ k, ∃ z : ℤ, (-r) k = (z : ℝ)) ∧ (∑ k, (-r) k ^ 2 ≤ 4) ∧ (∃ z : ℤ, 2 * (-rhs) = (z : ℝ))) := by
      rintro r rhs ⟨h1, h2, z, hz⟩
      exact ⟨fun k => let ⟨z', hz'⟩ := h1 k; ⟨-z', by simp [hz']⟩,
        by simpa using h2, ⟨-z, by push_cast; linarith⟩⟩
    -- Check each of the 5 lists
    intro p hp
    simp only [allC0, List.mem_append] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · -- cNonneg0
      simp only [cNonneg0, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_singleton] at hp
      rcases hp with ⟨S, rfl⟩ | rfl
      · exact hneg_prop _ 0 ⟨hindS_int S, (hindS_sq S).trans (by norm_num), ⟨0, by simp⟩⟩
      · exact hneg_prop _ 0 ⟨hindV_int, hindV_sq.trans (by norm_num), ⟨0, by simp⟩⟩
    · -- cMono0
      simp only [cMono0, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hp
      obtain ⟨i, rfl⟩ := hp
      refine ⟨hsub_int (hindS_int _) (hindS_int _),
        (hsq_sub_le2 _ _ (fun k => by rcases hindS_01 _ k with h | h <;> linarith)
          (fun k => by rcases hindS_01 _ k with h | h <;> linarith) (hindS_sq _) (hindS_sq _)).trans (by norm_num),
        ⟨0, by simp⟩⟩
    · -- cSubmod0
      simp only [cSubmod0, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨a, b, K⟩, hp⟩ := hp
      split_ifs at hp with hc
      · simp only [List.mem_singleton] at hp; subst hp
        have hne1 : K ∪ {a, b} ≠ K := fun h => hc.2.1 (h ▸ Finset.mem_union_right _ (by simp))
        have hne2 : K ∪ {a} ≠ K ∪ {b} := fun h => hc.2.2 (by
          have : b ∈ K ∪ {a} := h ▸ Finset.mem_union_right _ (Finset.mem_singleton_self b)
          simp only [Finset.mem_union, Finset.mem_singleton] at this
          rcases this with hbK | hba; exact hbK; exact absurd hba.symm hc.1)
        refine ⟨hsub_int (hsub_int (hadd_int (hindS_int _) (hindS_int _)) (hindS_int _)) (hindS_int _),
          hsq_4_le4 _ _ _ _ (hindS_01 _) (hindS_01 _) (hindS_01 _) (hindS_01 _)
            (hindS_sum _) (hindS_sum _) (hindS_sum _) (hindS_sum _)
            (hindS_disj hne1) (hindS_disj hne2),
          ⟨0, by simp⟩⟩
      · simp at hp
    · -- cCopySteps0
      have hrec : ∀ {m : ℕ} (prog' : CopyProgram m) (hm : m ≤ j),
          ∀ q ∈ copyStepsList indS prog' hm,
            (∀ k, ∃ z : ℤ, q.1 k = (z : ℝ)) ∧ (∑ k, q.1 k ^ 2 ≤ 4) ∧ (∃ z : ℤ, 2 * q.2 = (z : ℝ)) := by
        intro m prog'
        induction prog' with
        | base => intro _ _ h; simp [copyStepsList] at h
        | @step j₀ prog₀ st ih =>
          intro hm q hq
          simp only [copyStepsList, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
            true_and, Finset.mem_powerset] at hq
          rcases hq with (hq | ⟨⟨S₁, U⟩, hq⟩) | ⟨S, hSW, hq⟩
          · exact ih (by omega) q hq
          · split_ifs at hq with hc
            · let embJ : Fin j₀ ↪ Fin j := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
              let embT : Fin st.size ↪ Fin j := ⟨fun i => ⟨j₀ + i.val, by have := i.isLt; omega⟩,
                fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
              let rL : Finset (Fin j) := S₁.map embT ∪ U.map embJ
              let rR : Finset (Fin j) := (S₁.map st.Y ∪ U).map embJ
              have hbase : (∀ k, ∃ z : ℤ, (indS rL - indS rR) k = (z : ℝ)) ∧
                  (∑ k, (indS rL - indS rR) k ^ 2 ≤ 4) ∧ (∃ z : ℤ, 2 * (0 : ℝ) = (z : ℝ)) :=
                ⟨hsub_int (hindS_int rL) (hindS_int rR),
                 (hsq_sub_le2 (indS rL) (indS rR)
                   (fun k => by rcases hindS_01 rL k with h | h <;> linarith)
                   (fun k => by rcases hindS_01 rR k with h | h <;> linarith)
                   (hindS_sq rL) (hindS_sq rR)).trans (by norm_num),
                 ⟨0, by simp⟩⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl
              · exact hbase
              · exact hneg_prop _ 0 hbase
            · simp at hq
          · -- CI row: (T ∪ Z) + (S ∪ Z) - Z - (T ∪ S ∪ Z)
            let embJ : Fin j₀ ↪ Fin j := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
            let embT : Fin st.size ↪ Fin j := ⟨fun i => ⟨j₀ + i.val, by have := i.isLt; omega⟩,
              fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
            let Tset : Finset (Fin j) := Finset.univ.map embT
            let Zset : Finset (Fin j) := st.Z.map embJ
            have hbase : (∀ k, ∃ z : ℤ, (indS (Tset ∪ Zset) + indS (S ∪ Zset) - indS Zset - indS (Tset ∪ S ∪ Zset)) k = (z : ℝ)) ∧
                (∑ k, (indS (Tset ∪ Zset) + indS (S ∪ Zset) - indS Zset - indS (Tset ∪ S ∪ Zset)) k ^ 2 ≤ 4) ∧
                (∃ z : ℤ, 2 * (0 : ℝ) = (z : ℝ)) := by
              refine ⟨hsub_int (hsub_int (hadd_int (hindS_int (Tset ∪ Zset)) (hindS_int (S ∪ Zset))) (hindS_int Zset)) (hindS_int (Tset ∪ S ∪ Zset)), ?_, ⟨0, by simp⟩⟩
              by_cases hS0 : S = ∅
              · subst hS0
                have hzero : ∀ k, (indS (Tset ∪ Zset) + indS (∅ ∪ Zset) - indS Zset - indS (Tset ∪ ∅ ∪ Zset)) k = 0 := fun k => by
                  simp only [Finset.empty_union, Finset.union_empty, Pi.sub_apply, Pi.add_apply]; ring
                simp [hzero]
              · have hne1 : Tset ∪ Zset ≠ S ∪ Zset := by
                  intro h
                  let t0 : Fin j := embT ⟨0, st.size_pos⟩
                  have hmem : t0 ∈ Tset ∪ Zset :=
                    Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨0, st.size_pos⟩, Finset.mem_univ _, rfl⟩)
                  rw [h, Finset.mem_union] at hmem
                  have ht0_val : t0.val = j₀ := rfl
                  rcases hmem with hS' | hZ'
                  · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hSW hS')
                    have hval : (Fin.castLE (by omega : j₀ ≤ j) a).val = a.val := rfl
                    have ha' : (Fin.castLE (by omega : j₀ ≤ j) a).val = t0.val := congrArg Fin.val ha
                    have := a.isLt; omega
                  · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hZ'
                    have ha_val : (embJ a).val = a.val := rfl
                    have := congrArg Fin.val ha; have := a.isLt; omega
                have hne2 : Zset ≠ Tset ∪ S ∪ Zset := by
                  intro h
                  let t0 : Fin j := embT ⟨0, st.size_pos⟩
                  have hmem : t0 ∈ Tset ∪ S ∪ Zset :=
                    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨0, st.size_pos⟩, Finset.mem_univ _, rfl⟩))
                  rw [← h] at hmem
                  have ht0_val : t0.val = j₀ := rfl
                  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
                  have ha_val : (embJ a).val = a.val := rfl
                  have := congrArg Fin.val ha; have := a.isLt; omega
                exact hsq_4_le4 _ _ _ _ (hindS_01 _) (hindS_01 _) (hindS_01 _) (hindS_01 _)
                  (hindS_sum _) (hindS_sum _) (hindS_sum _) (hindS_sum _)
                  (hindS_disj hne1) (hindS_disj hne2)
            simp only [mkEq0, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact hbase
            · exact hneg_prop _ 0 hbase
      exact hrec prog le_rfl p hp
    · -- cProf0
      simp only [cProf0, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hp
      obtain ⟨S, hp⟩ := hp
      obtain ⟨a2, bZ, hbZ, hdec⟩ := profile_zero_P_decomp S
      have ha_eq : hSlice 0 0 S = (a2 : ℝ) / 2 := by simpa using hdec 0
      have hb_eq : profile4 0 0 0 0 1 S = (bZ : ℝ) := by
        have h1 := hdec 1
        have h0 := hdec 0
        have hadd : hSlice 0 0 + profile4 0 0 0 0 1 = hSlice 0 1 := by
          unfold hSlice; rw [profile4_add]; congr 1 <;> norm_num
        have hS := congrFun hadd S
        simp only [Pi.add_apply] at hS
        linarith
      have hbase : (∀ k, ∃ z : ℤ, (indS (S.map ⟨Fin.castLE prog.four_le, Fin.castLE_injective _⟩) -
            profile4 0 0 0 0 1 S • indV) k = (z : ℝ)) ∧
          (∑ k, (indS (S.map ⟨Fin.castLE prog.four_le, Fin.castLE_injective _⟩) -
            profile4 0 0 0 0 1 S • indV) k ^ 2 ≤ 4) ∧
          (∃ z : ℤ, 2 * hSlice 0 0 S = (z : ℝ)) := by
        rw [ha_eq, hb_eq]
        refine ⟨hsub_int (hindS_int _) (fun k => let ⟨z2, h2⟩ := hindV_int k; ⟨bZ * z2, by simp [h2]⟩), ?_, ⟨a2, by ring⟩⟩
        rcases hbZ with rfl | rfl
        · simp only [Int.cast_zero, zero_smul, sub_zero]; exact (hindS_sq _).trans (by norm_num)
        · simp only [Int.cast_one, one_smul]
          exact (hsq_sub_le2 _ _ (fun k => by rcases hindS_01 _ k with h | h <;> linarith)
            (fun k => by dsimp [indV]; split_ifs <;> norm_num) (hindS_sq _) hindV_sq).trans (by norm_num)
      simp only [mkEq0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hbase
      · exact hneg_prop _ _ hbase
  -- Equivalence for Q_0(Π)
  have hfeas0_iff : ∀ z : Fin (2 ^ j) → ℝ, (∀ i : Fin m0, ∑ k, A0 i k * z k ≤ b0 i) ↔
      toH z ∈ CopyLP prog ∧ 0 ≤ toV z ∧ proj4 prog.four_le (toH z) = hSlice 0 (toV z) := by
    intro z
    have hlist : (∀ i : Fin m0, ∑ k, A0 i k * z k ≤ b0 i) ↔ ∀ p ∈ allC0, ∑ k, p.1 k * z k ≤ p.2 := by
      constructor
      · intro h p hp; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp; exact h i
      · intro h i; exact h _ (List.get_mem allC0 i)
    rw [hlist]
    have hmkEq : ∀ (r : Fin (2 ^ j) → ℝ) (rhs : ℝ),
        (∀ p ∈ mkEq0 r rhs, ∑ k, p.1 k * z k ≤ p.2) ↔ ∑ k, r k * z k = rhs := by
      intro r rhs
      simp only [mkEq0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      constructor
      · rintro ⟨h1, h2⟩; linarith
      · intro h; exact ⟨by linarith, by linarith⟩
    have hcopy_iff : ∀ {m : ℕ} (prog' : CopyProgram m) (hm : m ≤ j),
        (∀ p ∈ copyStepsList indS prog' hm, ∑ k, p.1 k * z k ≤ p.2) ↔ SatisfiesCopySteps prog' hm (toH z) := by
      intro m prog'
      induction prog' with
      | base => intro _; simp [copyStepsList, SatisfiesCopySteps]
      | @step j₀ prog₀ st ih =>
        intro hm
        simp only [copyStepsList, List.mem_append, or_imp, forall_and, and_assoc, SatisfiesCopySteps, ih (by omega),
          List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, Finset.mem_powerset]
        refine and_congr Iff.rfl (and_congr ?_ ?_)
        · constructor
          · intro h S₁ U hS₁ hU
            let embJ : Fin j₀ ↪ Fin j := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
            let embT : Fin st.size ↪ Fin j := ⟨fun i => ⟨j₀ + i.val, by have := i.isLt; omega⟩,
              fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
            have h1 : ∀ p ∈ mkEq0 (indS (S₁.map embT ∪ U.map embJ) - indS ((S₁.map st.Y ∪ U).map embJ)) 0,
                ∑ k, p.1 k * z k ≤ p.2 := fun p hp =>
              h p ⟨(S₁, U), by simpa [hS₁, hU, embJ, embT, mkEq0] using hp⟩
            rw [hmkEq] at h1
            simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot_indS] at h1
            linarith
          · rintro h p ⟨⟨S₁, U⟩, hp⟩
            split_ifs at hp with hc
            · exact (hmkEq _ 0).mpr (by
                simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot_indS]
                linarith [h S₁ U hc.1 hc.2]) p hp
            · simp at hp
        · constructor
          · intro h S hSW
            have h1 : ∀ p ∈ mkEq0 _ 0, ∑ k, p.1 k * z k ≤ p.2 := fun p hp => h p ⟨S, hSW, hp⟩
            rw [hmkEq] at h1
            simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, hdot_indS] at h1
            exact h1
          · rintro h p ⟨S, hSW, hp⟩
            exact (hmkEq _ 0).mpr (by
              simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, hdot_indS]
              exact h S hSW) p hp
    have hcNonneg : (∀ p ∈ cNonneg0, ∑ k, p.1 k * z k ≤ p.2) ↔ (∀ S, 0 ≤ toH z S) ∧ 0 ≤ toV z := by
      simp only [cNonneg0, List.mem_append, or_imp, forall_and, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_singleton, forall_exists_index, forall_apply_eq_imp_iff,
        forall_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hdot_indS, hdot_indV]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun S => by linarith [h1 S], by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun S => by linarith [h1 S], by linarith⟩
    have hcMono : (∀ p ∈ cMono0, ∑ k, p.1 k * z k ≤ p.2) ↔
        ∀ i : Fin j, toH z (Finset.univ.erase i) ≤ toH z Finset.univ := by
      simp only [cMono0, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, hdot_indS]
      exact forall_congr' fun i => sub_nonpos
    have hcSubmod : (∀ p ∈ cSubmod0, ∑ k, p.1 k * z k ≤ p.2) ↔
        ∀ (a b : Fin j) (K : Finset (Fin j)), a ≠ b → a ∉ K → b ∉ K →
          toH z (K ∪ {a, b}) + toH z K ≤ toH z (K ∪ {a}) + toH z (K ∪ {b}) := by
      simp only [cSubmod0, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
      constructor
      · intro h a b K hab ha hb
        have h1 := h (indS (K ∪ {a, b}) + indS K - indS (K ∪ {a}) - indS (K ∪ {b}), 0)
          ⟨(a, b, K), by simp [hab, ha, hb]⟩
        simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, hdot_indS] at h1
        linarith
      · rintro h p ⟨⟨a, b, K⟩, hp⟩
        split_ifs at hp with hc
        · simp only [List.mem_singleton] at hp; subst hp
          simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, hdot_indS]
          linarith [h a b K hc.1 hc.2.1 hc.2.2]
        · simp at hp
    have hcProf : (∀ p ∈ cProf0, ∑ k, p.1 k * z k ≤ p.2) ↔
        proj4 prog.four_le (toH z) = hSlice 0 (toV z) := by
      simp only [cProf0, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
      have hlin : ∀ (S : Finset (Fin 4)) (v : ℝ),
          hSlice 0 v S = hSlice 0 0 S + v * profile4 0 0 0 0 1 S := by
        intro S v
        have h1 : hSlice 0 0 + v • profile4 0 0 0 0 1 = hSlice 0 v := by
          unfold hSlice; rw [profile4_smul, profile4_add]; congr 1 <;> ring
        simpa using (congrFun h1 S).symm
      constructor
      · intro h; funext S
        have h1 : ∀ p ∈ mkEq0 _ _, ∑ k, p.1 k * z k ≤ p.2 := fun p hp => h p ⟨S, hp⟩
        rw [hmkEq] at h1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          mul_assoc, ← Finset.mul_sum, hdot_indS, hdot_indV] at h1
        rw [hlin S (toV z)]; unfold proj4; linarith
      · rintro h p ⟨S, hp⟩
        exact (hmkEq _ _).mpr (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum, hdot_indS, hdot_indV]
          have hS := congrFun h S
          rw [hlin S (toV z)] at hS
          unfold proj4 at hS; linarith) p hp
    simp only [allC0, List.mem_append, or_imp, forall_and]
    rw [hcNonneg, hcMono, hcSubmod, show (∀ p ∈ cCopySteps0, ∑ k, p.1 k * z k ≤ p.2) ↔
      SatisfiesCopySteps prog le_rfl (toH z) from hcopy_iff prog le_rfl, hcProf]
    have hH0 : toH z ∅ = 0 := by simp [toH]
    constructor
    · rintro ⟨⟨⟨⟨⟨hnn, hv⟩, hmo⟩, hsm⟩, hcs⟩, hpr⟩
      exact ⟨⟨⟨hH0, hnn, hmo, hsm⟩, hcs⟩, hv, hpr⟩
    · rintro ⟨⟨⟨_, hnn, hmo, hsm⟩, hcs⟩, hv, hpr⟩
      exact ⟨⟨⟨⟨⟨hnn, hv⟩, hmo⟩, hsm⟩, hcs⟩, hpr⟩
  -- Boundedness of Q_0(Π)
  have hbdd0 : ∀ z : Fin (2 ^ j) → ℝ, (∀ i : Fin m0, ∑ k, A0 i k * z k ≤ b0 i) →
      ∀ k : Fin (2 ^ j), |z k| ≤ 9 * (j : ℝ) + 1 := by
    intro z hz
    obtain ⟨hLP, hV0, hpr⟩ := (hfeas0_iff z).mp hz
    have hU_nn : 0 ≤ U4 (proj4 prog.four_le (toH z)) := by
      have hsub := (submodular_of_elemental hLP.1).2
      let e4 : Fin 4 ↪ Fin j := ⟨Fin.castLE prog.four_le, Fin.castLE_injective _⟩
      have h1 := hsub (({0, 2} : Finset (Fin 4)).map e4) (({1, 2} : Finset (Fin 4)).map e4)
      have hu : ({0, 2} : Finset (Fin 4)).map e4 ∪ ({1, 2} : Finset (Fin 4)).map e4 = ({0, 1, 2} : Finset (Fin 4)).map e4 := by
        rw [← Finset.map_union]; exact congrArg (Finset.map e4) (by decide)
      have hi : ({0, 2} : Finset (Fin 4)).map e4 ∩ ({1, 2} : Finset (Fin 4)).map e4 = ({2} : Finset (Fin 4)).map e4 := by
        rw [← Finset.map_inter]; exact congrArg (Finset.map e4) (by decide)
      rw [hu, hi] at h1; unfold U4 proj4; linarith
    rw [hpr, (hSlice_identities 0 (toV z)).2.1] at hU_nn
    have hV_le : toV z ≤ 1 / 2 := by linarith
    have hsum4 : ∑ k : Fin 4, proj4 prog.four_le (toH z) {k} = 9 := by
      rw [hpr]; simp only [Fin.sum_univ_four, hSlice, profile4, EntropySlice.profile]
      have c0 : (EntropyFixtures.code {0}).val = 1 := by decide
      have c1 : (EntropyFixtures.code {1}).val = 2 := by decide
      have c2 : (EntropyFixtures.code {2}).val = 4 := by decide
      have c3 : (EntropyFixtures.code {3}).val = 8 := by decide
      rw [c0, c1, c2, c3]; norm_num
    intro k
    cases hk : e0 k with
    | none =>
      have h1 : z k = toV z := by dsimp [toV]; congr 1; exact (e0.symm_apply_eq.mpr hk.symm).symm
      rw [h1, abs_of_nonneg hV0]; linarith [Nat.cast_nonneg (α := ℝ) j]
    | some S =>
      have h1 : z k = toH z S.1 := by dsimp [toH]; rw [dif_pos S.2]; congr 1; exact (e0.symm_apply_eq.mpr hk.symm).symm
      rw [h1, abs_of_nonneg (hLP.1.2.1 S.1)]
      have h2 := copyLP_coord_bound prog hLP S.1; rw [hsum4] at h2; linarith
  -- Nonemptiness with v > 0
  obtain ⟨v₀, hv₀_pos, H₀, hH₀_LP, hH₀_proj⟩ := hex_vpos
  let z_init : Fin (2 ^ j) → ℝ := fun k => match e0 k with | none => v₀ | some S => H₀ S.1
  have hz_init_feas : ∀ i : Fin m0, ∑ k, A0 i k * z_init k ≤ b0 i := by
    rw [hfeas0_iff]
    have hH_eq : toH z_init = H₀ := by
      funext S; dsimp [toH, z_init]
      by_cases hS : S.Nonempty
      · simp [hS]
      · rw [dif_neg hS, Finset.not_nonempty_iff_eq_empty.mp hS, hH₀_LP.1.1]
    have hV_eq : toV z_init = v₀ := by dsimp [toV, z_init]; simp
    rw [hH_eq, hV_eq]
    exact ⟨hH₀_LP, hv₀_pos.le, hH₀_proj⟩
  -- Vertex maximization of `v = ∑ k, indV k * z k` over Q_0(Π)
  obtain ⟨z_star, ⟨hz_feas, idx, htight, hdet_ne⟩, hz_max⟩ :=
    compact_polyhedron_vertex_max A0 b0 indV (9 * (j : ℝ) + 1) hbdd0 ⟨z_init, hz_init_feas⟩
  have hv_star_pos : 0 < toV z_star := by
    have h1 := hz_max z_init hz_init_feas
    rw [hdot_indV, hdot_indV] at h1
    have hV_eq : toV z_init = v₀ := by dsimp [toV, z_init]; simp
    linarith
  -- Apply Cramer's rule + Hadamard's inequality!
  let M : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ := Matrix.of fun r k => A0 (idx r) k
  let rhs : Fin (2 ^ j) → ℝ := fun r => b0 (idx r)
  have hMz : M *ᵥ z_star = rhs := funext fun r => htight r
  let kv : Fin (2 ^ j) := e0.symm none
  have hcramer : M.det * z_star kv = (M.updateCol kv rhs).det := by
    have h1 := Matrix.mulVec_cramer M rhs
    rw [← hMz] at h1
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
    have h2 : Matrix.cramer M rhs = M.det • z_star := by
      rw [← hMz]
      have := congrArg (fun v => M⁻¹ *ᵥ v) h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at this
      have h3 : M⁻¹ *ᵥ (M.det • (M *ᵥ z_star)) = M.det • z_star := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      exact this.trans h3
    have hkv := congrFun h2 kv
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hkv
    exact hkv.symm
  -- 2 * det (M.updateCol kv rhs) is a nonzero integer, hence |2 * det (M.updateCol kv rhs)| ≥ 1!
  have hM_int : ∀ r k, ∃ z : ℤ, M r k = (z : ℝ) := fun r k =>
    (hrow_props _ (List.get_mem allC0 (idx r))).1 k
  have hrhs_int : ∀ r, ∃ z : ℤ, 2 * rhs r = (z : ℝ) := fun r =>
    (hrow_props _ (List.get_mem allC0 (idx r))).2.2
  choose M_Z hM_Z using hM_int
  choose rhs2_Z hrhs2_Z using hrhs_int
  let Mv_Z : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℤ := (Matrix.of M_Z).updateCol kv rhs2_Z
  have hdet_2Z : 2 * (M.updateCol kv rhs).det = ((Mv_Z.det : ℤ) : ℝ) := by
    have hcol : M.updateCol kv ((2 : ℝ) • rhs) = Mv_Z.map (Int.cast : ℤ → ℝ) := by
      ext r k
      by_cases hk : k = kv
      · subst hk; simp [Mv_Z, hrhs2_Z]
      · simp [Matrix.updateCol_ne hk, Mv_Z, hM_Z]
    have hdet_scale : (M.updateCol kv ((2 : ℝ) • rhs)).det = 2 * (M.updateCol kv rhs).det := by
      rw [Matrix.det_updateCol_smul]
    have hmap : (Mv_Z.map (Int.cast : ℤ → ℝ)).det = ((Mv_Z.det : ℤ) : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) Mv_Z).symm
    rw [← hdet_scale, hcol, hmap]
  have hnum_ge : (1 : ℝ) ≤ |2 * (M.updateCol kv rhs).det| := by
    have hne0 : (2 : ℝ) * (M.updateCol kv rhs).det ≠ 0 := by
      rw [← hcramer]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hdet_ne hv_star_pos.ne')
    rw [hdet_2Z] at hne0 ⊢
    have hz_ne : Mv_Z.det ≠ 0 := fun h => hne0 (by simp [h])
    have habs_ge : (1 : ℤ) ≤ |Mv_Z.det| := Int.one_le_abs hz_ne
    exact_mod_cast habs_ge
  -- Hadamard: |M.det| ≤ 2^(2^j)
  have hhad : |M.det| ≤ (2 : ℝ) ^ (2 ^ j) := by
    have h1 := hadamard_det_le M
    refine h1.trans ?_
    calc ∏ r : Fin (2 ^ j), Real.sqrt (∑ k, M r k ^ 2)
        ≤ ∏ _r : Fin (2 ^ j), (2 : ℝ) := by
          have hprod_le : ∀ (s : Finset (Fin (2 ^ j))),
              ∏ r ∈ s, Real.sqrt (∑ k, M r k ^ 2) ≤ ∏ _r ∈ s, (2 : ℝ) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha_le : Real.sqrt (∑ k, M a k ^ 2) ≤ 2 := by
                rw [Real.sqrt_le_left (by norm_num)]
                have h4 := (hrow_props _ (List.get_mem allC0 (idx a))).2.1
                change ∑ k, A0 (idx a) k ^ 2 ≤ (2 : ℝ) ^ 2
                linarith
              exact mul_le_mul ha_le ihs (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num)
          exact hprod_le Finset.univ
      _ = (2 : ℝ) ^ (2 ^ j) := by simp
  -- Conclude toV z_star ≥ 2^(-2^j - 1)
  have hv_lb : (2 : ℝ) ^ (-(2 ^ j : ℤ) - 1) ≤ toV z_star := by
    have h1 : (1 : ℝ) ≤ 2 * |M.det| * toV z_star := by
      have : |2 * (M.updateCol kv rhs).det| = 2 * |M.det| * toV z_star := by
        rw [← hcramer, show 2 * (M.det * z_star kv) = 2 * M.det * z_star kv by ring,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hv_star_pos]
      linarith
    have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (2 ^ j) * toV z_star := by
      have : 2 * |M.det| * toV z_star ≤ 2 * (2 : ℝ) ^ (2 ^ j) * toV z_star :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhad (by norm_num)) hv_star_pos.le
      linarith
    have hpow : (2 : ℝ) ^ (-(2 ^ j : ℤ) - 1) = (2 * (2 : ℝ) ^ (2 ^ j))⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), _root_.zpow_neg, _root_.zpow_neg_one, ← mul_inv, mul_comm]
      norm_cast
    rw [hpow, inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hLP, _, hpr⟩ := (hfeas0_iff z_star).mp hz_feas
  exact ⟨toV z_star, hv_lb, ⟨toH z_star, hLP, hpr⟩⟩

/-- **Theorem 4 (Uniform Obstruction for All Bounded-Variable Copy Programs, `main.tex`).**
Let `N ≥ 4`. Then:
1. `cl(Γ*_4) ⊆ C_N`.
2. (a) `h_0(2^(-2^N - 1)) ∈ C_N`.
3. (b) There exists an absolute constant `c_0 ∈ (0, 1]` (independent of `N`) such that
   `h_x(c_0 * 2^(-2^N - 1)) ∈ C_N` for every `x ∈ (0, 1]`.
4. (c) Any single copy program `Π` on `j ≤ N` variables certifying `B_Π(1/t) ≤ B_10(1/t)` at `t ≥ 1`
   satisfies `2^N ≥ 2t - log₂ t + log₂ c_0 - 1`. -/
theorem thm_bounded_copy_obstruction :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ N : ℕ, 4 ≤ N →
        (∀ h : Finset (Fin 4) → ℝ, InAlmostEntropicCone 4 h → h ∈ CopyCone N) ∧
        hSlice 0 ((2 : ℝ) ^ (-(2 ^ N : ℤ) - 1)) ∈ CopyCone N ∧
        (∀ x : ℝ, 0 < x → x ≤ 1 →
          hSlice x (c₀ * (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1)) ∈ CopyCone N) ∧
        (∀ (j : ℕ) (_ : j ≤ N) (prog : CopyProgram j) (t : ℝ), 1 ≤ t →
          sliceB_prog prog (1 / t) ≤ B10_inv t →
            2 * t - log2 t + log2 c₀ - 1 ≤ (2 : ℝ) ^ N) := by
  -- Fix one almost-entropic point h_1(y_1) with y_1 > 0 (from Theorem 2(b) at x = 1), independent of N!
  have hB1 : 0 < sliceB 1 := thm_slice_lattice_inner.1 1 one_pos
  have hex_y1 : ∃ y₁ : ℝ, 0 < y₁ ∧ InAlmostEntropicCone 4 (hSlice 1 y₁) := by
    by_contra h0; push Not at h0
    have : sliceB 1 ≤ 0 := csSup_le ⟨0, le_rfl, hSlice_zero_mem 1⟩ (fun y ⟨_, hm⟩ => by
      by_contra hgt; push Not at hgt; exact h0 y hgt hm)
    linarith
  obtain ⟨y₁, hy₁_pos, hy₁_cone⟩ := hex_y1
  let c₀ : ℝ := min y₁ 1
  have hc₀_pos : 0 < c₀ := lt_min hy₁_pos one_pos
  have hc₀_le1 : c₀ ≤ 1 := min_le_right _ _
  have hc₀_ley1 : c₀ ≤ y₁ := min_le_left _ _
  -- Convexity of CopyLP Π (and hence proj4 '' CopyLP Π and CopyCone N)
  have hconv_LP : ∀ {j : ℕ} (prog : CopyProgram j) {H₁ H₂ : Finset (Fin j) → ℝ} {θ : ℝ},
      0 ≤ θ → θ ≤ 1 → H₁ ∈ CopyLP prog → H₂ ∈ CopyLP prog → θ • H₁ + (1 - θ) • H₂ ∈ CopyLP prog := by
    intro j prog H₁ H₂ θ hθ0 hθ1 h1 h2
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    refine ⟨⟨by simp [h1.1.1, h2.1.1],
        fun S => add_nonneg (mul_nonneg hθ0 (h1.1.2.1 S)) (mul_nonneg h1θ (h2.1.2.1 S)),
        fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [h1.1.2.2.1 i, h2.1.2.2.1 i],
        fun a b K hab ha hb => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [h1.1.2.2.2 a b K hab ha hb, h2.1.2.2.2 a b K hab ha hb]⟩, ?_⟩
    have hrec : ∀ {m : ℕ} (prog' : CopyProgram m) (hm : m ≤ j),
        SatisfiesCopySteps prog' hm H₁ → SatisfiesCopySteps prog' hm H₂ →
        SatisfiesCopySteps prog' hm (θ • H₁ + (1 - θ) • H₂) := by
      intro m prog'
      induction prog' with
      | base => intro _ _ _; trivial
      | step prog₀ st ih =>
        intro hm ⟨a1, b1⟩ ⟨a2, b2⟩
        refine ⟨ih (by omega) a1 a2, fun S₁ U hS₁ hU => ?_, fun S hSW => ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b1.1 S₁ U hS₁ hU, b2.1 S₁ U hS₁ hU]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith [mul_eq_zero_of_right θ (b1.2 S hSW), mul_eq_zero_of_right (1 - θ) (b2.2 S hSW)]
    exact hrec prog le_rfl h1.2 h2.2
  have hconv_CN : ∀ (N : ℕ) {h₁ h₂ : Finset (Fin 4) → ℝ} {θ : ℝ},
      0 ≤ θ → θ ≤ 1 → h₁ ∈ CopyCone N → h₂ ∈ CopyCone N → θ • h₁ + (1 - θ) • h₂ ∈ CopyCone N := by
    intro N h₁ h₂ θ hθ0 hθ1 h1 h2 j hj prog
    obtain ⟨H₁, hH₁, rfl⟩ := h1 j hj prog
    obtain ⟨H₂, hH₂, rfl⟩ := h2 j hj prog
    refine ⟨θ • H₁ + (1 - θ) • H₂, hconv_LP prog hθ0 hθ1 hH₁ hH₂, ?_⟩
    funext S; simp [proj4]
  refine ⟨c₀, hc₀_pos, hc₀_le1, fun N hN => ?_⟩
  have hsub := inAlmostEntropicCone_subset_copyCone N
  -- Part (a): hSlice 0 (2^(-2^N - 1)) ∈ CopyCone N
  have hpart_a : hSlice 0 ((2 : ℝ) ^ (-(2 ^ N : ℤ) - 1)) ∈ CopyCone N := by
    intro j hj prog
    obtain ⟨v_star, hv_lb, hv_mem⟩ := copyProgram_zero_defect_height prog
    have hpow_le : (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1) ≤ (2 : ℝ) ^ (-(2 ^ j : ℤ) - 1) := by
      have h1 : (2 ^ j : ℕ) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hj
      have h1' : ((2 ^ j : ℕ) : ℤ) ≤ ((2 ^ N : ℕ) : ℤ) := Int.ofNat_le.mpr h1
      push_cast at h1'
      have h2 : (-(2 ^ N : ℤ) - 1 : ℤ) ≤ -(2 ^ j : ℤ) - 1 := by linarith
      exact zpow_le_zpow_right₀ (by norm_num) h2
    have h0_mem : hSlice 0 0 ∈ proj4 prog.four_le '' CopyLP prog := hsub _ (hSlice_zero_mem 0) j hj prog
    obtain ⟨H₀, hH₀, hH₀_p⟩ := h0_mem
    obtain ⟨H₁, hH₁, hH₁_p⟩ := hv_mem
    have hv_pos : 0 < v_star := lt_of_lt_of_le (by positivity) hv_lb
    let θ : ℝ := (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1) / v_star
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hv_pos).mpr (hpow_le.trans hv_lb)
    refine ⟨θ • H₁ + (1 - θ) • H₀, hconv_LP prog hθ0 hθ1 hH₁ hH₀, ?_⟩
    have hproj_eq : proj4 prog.four_le (θ • H₁ + (1 - θ) • H₀) = θ • hSlice 0 v_star + (1 - θ) • hSlice 0 0 := by
      funext S; simp [proj4, ← hH₁_p, ← hH₀_p]
    rw [hproj_eq]; unfold hSlice
    rw [profile4_smul, profile4_smul, profile4_add]
    congr 1 <;> dsimp [θ] <;> field_simp [hv_pos.ne'] <;> ring
  -- Part (b): ∀ x ∈ (0, 1], hSlice x (c₀ * 2^(-2^N - 1)) ∈ CopyCone N
  have hpart_b : ∀ x : ℝ, 0 < x → x ≤ 1 →
      hSlice x (c₀ * (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1)) ∈ CopyCone N := by
    intro x hx0 hx1
    set y_star : ℝ := (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1)
    have hystar_pos : 0 < y_star := by positivity
    let lam : ℝ := x * y_star / (x * y_star + (1 - x) * y₁)
    have hden : 0 < x * y_star + (1 - x) * y₁ := by nlinarith
    have hlam0 : 0 ≤ lam := div_nonneg (by positivity) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by nlinarith)
    let v_mid : ℝ := y₁ * y_star / (x * y_star + (1 - x) * y₁)
    have hmid_mem : hSlice x v_mid ∈ CopyCone N := by
      have hcomb := hconv_CN N hlam0 hlam1 (hsub _ hy₁_cone) hpart_a
      have heq : lam • hSlice 1 y₁ + (1 - lam) • hSlice 0 y_star = hSlice x v_mid := by
        unfold hSlice; rw [profile4_smul, profile4_smul, profile4_add]
        congr 1 <;> dsimp [lam, v_mid] <;> field_simp [hden.ne'] <;> ring
      rwa [heq] at hcomb
    have hv_ge : c₀ * y_star ≤ v_mid := by
      dsimp [v_mid]; rw [le_div_iff₀ hden]
      have hys1 : y_star ≤ 1 := by
        dsimp [y_star]
        have h0 : (0 : ℤ) ≤ (2 : ℤ) ^ N := by positivity
        have : (-(2 ^ N : ℤ) - 1 : ℤ) ≤ 0 := by linarith
        exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans (by simp)
      have h1 : x * c₀ * y_star * y_star ≤ x * y₁ * y_star := by
        have ha : c₀ * y_star ≤ y₁ := (mul_le_of_le_one_right hc₀_pos.le hys1).trans hc₀_ley1
        have hb := mul_le_mul_of_nonneg_left ha hx0.le
        have hc := mul_le_mul_of_nonneg_right hb hystar_pos.le
        linarith
      have h2 : (1 - x) * c₀ * y₁ * y_star ≤ (1 - x) * y₁ * y_star := by
        have h1mx : 0 ≤ (1 - x) * y₁ * y_star := mul_nonneg (mul_nonneg (by linarith) hy₁_pos.le) hystar_pos.le
        nlinarith [hc₀_le1]
      linarith
    have hvmid_pos : 0 < v_mid := div_pos (mul_pos hy₁_pos hystar_pos) hden
    let θ : ℝ := (c₀ * y_star) / v_mid
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hvmid_pos).mpr hv_ge
    have hcomb := hconv_CN N hθ0 hθ1 hmid_mem (hsub _ (hSlice_zero_mem x))
    have heq : θ • hSlice x v_mid + (1 - θ) • hSlice x 0 = hSlice x (c₀ * y_star) := by
      unfold hSlice; rw [profile4_smul, profile4_smul, profile4_add]
      congr 1 <;> dsimp [θ] <;> field_simp [hvmid_pos.ne'] <;> ring
    rwa [heq] at hcomb
  -- Part (c): variable lower bound 2^N ≥ 2t - log₂ t + log₂ c₀ - 1 for all t ≥ 1
  have hpart_c : ∀ (j : ℕ) (_ : j ≤ N) (prog : CopyProgram j) (t : ℝ), 1 ≤ t →
      sliceB_prog prog (1 / t) ≤ B10_inv t → 2 * t - log2 t + log2 c₀ - 1 ≤ (2 : ℝ) ^ N := by
    intro j hj prog t ht hcert
    have ht_pos : 0 < t := by linarith
    have hinv0 : 0 < 1 / t := by positivity
    have hinv1 : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht
    have hmem := hpart_b (1 / t) hinv0 hinv1 j hj prog
    have hbdd : BddAbove { y : ℝ | 0 ≤ y ∧ hSlice (1 / t) y ∈ proj4 prog.four_le '' CopyLP prog } := by
      refine ⟨1 / 2, ?_⟩
      rintro y ⟨hy0, H, hH, hpr⟩
      have hU_nn : 0 ≤ U4 (proj4 prog.four_le H) := by
        have hsub := (submodular_of_elemental hH.1).2
        let e4 : Fin 4 ↪ Fin j := ⟨Fin.castLE prog.four_le, Fin.castLE_injective _⟩
        have h1 := hsub (({0, 2} : Finset (Fin 4)).map e4) (({1, 2} : Finset (Fin 4)).map e4)
        have hu : ({0, 2} : Finset (Fin 4)).map e4 ∪ ({1, 2} : Finset (Fin 4)).map e4 = ({0, 1, 2} : Finset (Fin 4)).map e4 := by
          rw [← Finset.map_union]; exact congrArg (Finset.map e4) (by decide)
        have hi : ({0, 2} : Finset (Fin 4)).map e4 ∩ ({1, 2} : Finset (Fin 4)).map e4 = ({2} : Finset (Fin 4)).map e4 := by
          rw [← Finset.map_inter]; exact congrArg (Finset.map e4) (by decide)
        rw [hu, hi] at h1; unfold U4 proj4; linarith
      rw [hpr, (hSlice_identities (1 / t) y).2.1] at hU_nn
      nlinarith
    have hle_B : c₀ * (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1) ≤ sliceB_prog prog (1 / t) :=
      le_csSup hbdd ⟨by positivity, hmem⟩
    have hB10_ub := (thm_slice_dfz_envelope ht_pos).2.2.2.2
    have hchain : c₀ * (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1) ≤ t * (2 : ℝ) ^ (-(2 * t)) :=
      hle_B.trans (hcert.trans hB10_ub)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hchain) hlog2_pos.le
    have hL : Real.log (c₀ * (2 : ℝ) ^ (-(2 ^ N : ℤ) - 1)) / Real.log 2 =
        log2 c₀ - (2 : ℝ) ^ N - 1 := by
      unfold log2
      rw [Real.log_mul hc₀_pos.ne' (by positivity), Real.log_zpow]
      push_cast; field_simp [hlog2_pos.ne']; ring
    have hR : Real.log (t * (2 : ℝ) ^ (-(2 * t))) / Real.log 2 = log2 t - 2 * t := by
      unfold log2
      rw [Real.log_mul ht_pos.ne' (by positivity), Real.log_rpow (by norm_num)]
      field_simp [hlog2_pos.ne']; ring
    rw [hL, hR] at hlog
    linarith
  exact ⟨hsub, hpart_a, hpart_b, hpart_c⟩

end InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton
