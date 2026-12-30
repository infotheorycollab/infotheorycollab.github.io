import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Example 1: Simple Three-Line Brascamp–Lieb Datum in `ℝ²`

Formalizes Example 1 (`ex:three-lines`) of the paper:
- `n = 2`, `m = 3`, weights `c_j = 2/3` (`C = 2`),
- orthogonal projections `P_0, P_1, P_2` onto the three lines at angles `0, π/3, 2π/3`,
- geometricity `∑ c_j P_j = I_2`,
- non-commutativity `P_0 P_1 ≠ P_1 P_0`,
- simplicity: every 1D subspace `V ⊂ ℝ²` satisfies `∑ c_j dim(P_j V) ≥ 4/3 > 1 = dim V`,
  and no nonzero simultaneous eigenspace exists (`r = 0`, `U = ℝ²`).
-/

open Finset BigOperators

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- The three unit direction vectors at angles `0`, `π/3`, and `2π/3` in `ℝ²`. -/
noncomputable def threeLineDir (j : Fin 3) : Vec2 :=
  WithLp.toLp 2 <| match j with
    | 0 => ![1, 0]
    | 1 => ![1 / 2, Real.sqrt 3 / 2]
    | 2 => ![-1 / 2, Real.sqrt 3 / 2]

/-- The uniform weights `c_j = 2/3` for the three-line datum. -/
noncomputable def threeLineWeight (_ : Fin 3) : ℝ := 2 / 3

/-- The rank-one orthogonal projection onto the line spanned by `threeLineDir j`. -/
noncomputable def threeLineProj (j : Fin 3) : Vec2 →ₗ[ℝ] Vec2 where
  toFun x := inner ℝ (threeLineDir j) x • threeLineDir j
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' a x := by rw [inner_smul_right, RingHom.id_apply, mul_smul]

theorem threeLineDir_norm_sq (j : Fin 3) :
    inner ℝ (threeLineDir j) (threeLineDir j) = 1 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases j <;>
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [threeLineDir, dotProduct, Fin.sum_univ_two]
    try nlinarith [hsq3]

theorem threeLineProj_idem (j : Fin 3) (x : Vec2) :
    threeLineProj j (threeLineProj j x) = threeLineProj j x := by
  simp only [threeLineProj, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right,
    threeLineDir_norm_sq, mul_one]

theorem threeLineProj_selfAdjoint (j : Fin 3) (x y : Vec2) :
    inner ℝ (threeLineProj j x) y = inner ℝ x (threeLineProj j y) := by
  simp only [threeLineProj, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_comm (threeLineDir j) x, real_inner_comm (threeLineDir j) y]
  ring

theorem threeLineWeight_sum : ∑ j : Fin 3, threeLineWeight j = 2 := by
  simp [threeLineWeight, Fin.sum_univ_three]
  norm_num

/-- Geometric normalization `∑ j, c_j P_j = I_2`. -/
theorem threeLine_geometric (x : Vec2) :
    ∑ j : Fin 3, threeLineWeight j • threeLineProj j x = x := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
  · simp [Fin.sum_univ_three, threeLineWeight, threeLineProj, threeLineDir,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring_nf
    try rw [hsq3]
    try ring

/-- The projections `P_0` and `P_1` do not commute. -/
theorem threeLine_not_commute :
    threeLineProj 0 ∘ₗ threeLineProj 1 ≠ threeLineProj 1 ∘ₗ threeLineProj 0 := by
  intro h
  have hv := congrArg (fun f : Vec2 →ₗ[ℝ] Vec2 => (f (threeLineDir 0)).ofLp 1) h
  simp only [LinearMap.comp_apply, threeLineProj, threeLineDir, LinearMap.coe_mk, AddHom.coe_mk,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Any nonzero vector in `ℝ²` is orthogonal to at most one of the three directions. -/
theorem threeLine_at_most_one_orthogonal {v : Vec2} (hv : v ≠ 0) :
    2 ≤ (Finset.univ.filter fun j : Fin 3 => threeLineProj j v ≠ 0).card := by
  have hv_coords : v.ofLp 0 ≠ 0 ∨ v.ofLp 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hinner_ne (j : Fin 3) : threeLineProj j v ≠ 0 ↔ inner ℝ (threeLineDir j) v ≠ 0 := by
    constructor
    · intro hne h0
      apply hne
      simp [threeLineProj, h0]
    · intro h0 heq
      have h1 := congrArg (fun w => inner ℝ (threeLineDir j) w) heq
      simp only [threeLineProj, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right,
        threeLineDir_norm_sq, mul_one, inner_zero_right] at h1
      exact h0 h1
  -- If two distinct directions were orthogonal to v, then v = 0.
  have hnot2 : ∀ j k : Fin 3, j ≠ k →
      inner ℝ (threeLineDir j) v = 0 → inner ℝ (threeLineDir k) v = 0 → False := by
    intro j k hjk hj hk
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    fin_cases j <;> fin_cases k <;> try exact absurd rfl hjk
    all_goals
      simp only [threeLineDir, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hj hk
      rcases hv_coords with h0 | h1
      · exact h0 (by nlinarith [hsq3])
      · exact h1 (by nlinarith [hsq3])
  -- Therefore the complement (zero-projection indices) has cardinality ≤ 1.
  have hcomp : (Finset.univ.filter fun j : Fin 3 => threeLineProj j v = 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj k hk
    by_contra hjk
    have hj0 : inner ℝ (threeLineDir j) v = 0 := by
      by_contra hc
      exact ((hinner_ne j).mpr hc) (Finset.mem_filter.mp hj).2
    have hk0 : inner ℝ (threeLineDir k) v = 0 := by
      by_contra hc
      exact ((hinner_ne k).mpr hc) (Finset.mem_filter.mp hk).2
    exact hnot2 j k hjk hj0 hk0
  have hsum :
      (Finset.univ.filter fun j : Fin 3 => threeLineProj j v ≠ 0).card +
      (Finset.univ.filter fun j : Fin 3 => threeLineProj j v = 0).card = 3 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3))) (p := fun j => threeLineProj j v ≠ 0)
    simp only [not_not, Finset.card_univ, Fintype.card_fin] at this
    exact this
  omega

/-- Simplicity of the three-line datum: for every 1D subspace `V = ℝ ∙ v` (`v ≠ 0`),
    `∑ j, c_j dim(P_j V) ≥ 4/3 > 1 = dim V`. -/
theorem threeLine_strictly_supercritical {v : Vec2} (hv : v ≠ 0) :
    (4 / 3 : ℝ) ≤ ∑ j : Fin 3, threeLineWeight j *
      (Module.finrank ℝ (Submodule.map (threeLineProj j) (Submodule.span ℝ {v})) : ℝ) := by
  have hdim (j : Fin 3) :
      (if threeLineProj j v ≠ 0 then (1 : ℝ) else 0) ≤
        (Module.finrank ℝ (Submodule.map (threeLineProj j) (Submodule.span ℝ {v})) : ℝ) := by
    split_ifs with hne
    · have hmem : threeLineProj j v ∈ Submodule.map (threeLineProj j) (Submodule.span ℝ {v}) :=
        ⟨v, Submodule.subset_span (Set.mem_singleton v), rfl⟩
      have hpos : 0 < Module.finrank ℝ (Submodule.map (threeLineProj j) (Submodule.span ℝ {v})) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨threeLineProj j v, hmem⟩, by
          intro heq
          exact hne (congrArg Subtype.val heq)⟩
      exact_mod_cast hpos
    · exact Nat.cast_nonneg _
  have hcard : (2 : ℝ) ≤ (Finset.univ.filter fun j : Fin 3 => threeLineProj j v ≠ 0).card := by
    exact_mod_cast threeLine_at_most_one_orthogonal hv
  calc
    (4 / 3 : ℝ) = (2 / 3 : ℝ) * 2 := by norm_num
    _ ≤ (2 / 3 : ℝ) * ((Finset.univ.filter fun j : Fin 3 => threeLineProj j v ≠ 0).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard (by norm_num)
    _ = ∑ j : Fin 3, threeLineWeight j * (if threeLineProj j v ≠ 0 then (1 : ℝ) else 0) := by
      simp only [threeLineWeight, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j : Fin 3, threeLineWeight j *
        (Module.finrank ℝ (Submodule.map (threeLineProj j) (Submodule.span ℝ {v})) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hdim j) (by norm_num [threeLineWeight])

/-- No nonzero vector in `ℝ²` is a simultaneous eigenvector (with eigenvalue in `{0, 1}`)
    of all three projections `P_0, P_1, P_2`, so `r = 0` and `U = ℝ²`. -/
theorem threeLine_no_simultaneous_eigenvector {v : Vec2} (hv : v ≠ 0) :
    ¬ ∀ j : Fin 3, threeLineProj j v = v ∨ threeLineProj j v = 0 := by
  intro hall
  -- If P_j v = v for some j, then v is a nonzero multiple of threeLineDir j;
  -- checking the other projections shows none of the three directions is an eigenvector of the others.
  have hne : ∃ j : Fin 3, threeLineProj j v ≠ 0 := by
    have hcard := threeLine_at_most_one_orthogonal hv
    have hpos : 0 < (Finset.univ.filter fun j : Fin 3 => threeLineProj j v ≠ 0).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  obtain ⟨j, hjne⟩ := hne
  have hjv : threeLineProj j v = v := (hall j).resolve_right hjne
  -- Pick k ≠ j
  have hk_ex : ∃ k : Fin 3, k ≠ j := by
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨k, hkj⟩ := hk_ex
  -- v = a • threeLineDir j with a ≠ 0
  set a : ℝ := inner ℝ (threeLineDir j) v
  have hv_eq : v = a • threeLineDir j := hjv.symm
  have ha : a ≠ 0 := by
    intro ha0
    apply hv
    rw [hv_eq, ha0, zero_smul]
  have hinner_jk : inner ℝ (threeLineDir k) (threeLineDir j) ≠ 0 ∧
      |inner ℝ (threeLineDir k) (threeLineDir j)| < 1 := by
    fin_cases j <;> fin_cases k <;> try exact absurd rfl hkj
    all_goals
      simp only [threeLineDir, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      constructor
      · intro h0; linarith
      · rw [abs_lt]; constructor <;> linarith
  rcases hall k with hkv | hk0
  · -- P_k v = v implies |⟨u_k, u_j⟩| = 1, contradiction
    have hnorm := congrArg (fun w => inner ℝ w w) hkv
    simp only [threeLineProj, LinearMap.coe_mk, AddHom.coe_mk, hv_eq, inner_smul_right,
      inner_smul_left, conj_trivial, threeLineDir_norm_sq, mul_one] at hnorm
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hsq : (inner ℝ (threeLineDir k) (threeLineDir j)) ^ 2 = 1 := by
      nlinarith [ha2, hnorm]
    have habs : |inner ℝ (threeLineDir k) (threeLineDir j)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
    linarith [hinner_jk.2]
  · -- P_k v = 0 implies a * ⟨u_k, u_j⟩ = 0, contradiction
    have h1 := congrArg (fun w => inner ℝ (threeLineDir k) w) hk0
    simp only [threeLineProj, LinearMap.coe_mk, AddHom.coe_mk, hv_eq, inner_smul_right,
      threeLineDir_norm_sq, mul_one, inner_zero_right] at h1
    exact (mul_ne_zero ha hinner_jk.1) h1

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
