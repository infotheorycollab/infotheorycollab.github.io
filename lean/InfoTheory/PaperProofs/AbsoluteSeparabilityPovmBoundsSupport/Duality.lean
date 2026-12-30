import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hahn–Banach Separability Duality and Spectral Pairing

Proves:
- `permMat_*`: Permutation matrix unitarity and diagonal conjugation.
- `isSeparable_iff_blockPositive_dual`: `A ∈ SEP_{m,n} ↔ ∀ W ∈ W_{m,n}, 0 ≤ Re Tr(W A)` for
  Hermitian `A` (via Carathéodory compactness of product states + geometric Hahn–Banach).
- `doublyStochastic_rearrangement` & `forall_unitary_trace_nonneg_iff_eigDesc_eigAsc`:
  von Neumann / Abel rearrangement spectral pairing.
- `isAbsSeparable_iff_spectral_duality`: Equation `(1)` of the paper.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

section PermMat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Permutation matrix `P_π` with `(P_π)_{ij} = 1` iff `i = π j`. -/
def permMat (π : ι ≃ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = π j then 1 else 0

lemma permMat_mem_unitaryGroup (π : ι ≃ ι) : permMat π ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  change (permMat π * (permMat π)ᴴ) i j = (1 : Matrix ι ι ℂ) i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro l _ hl
    have hne : i ≠ π l := fun h => hl (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_mul_diagonal_mul_conjTranspose (π : ι ≃ ι) (d : ι → ℂ) :
    permMat π * Matrix.diagonal d * (permMat π)ᴴ = Matrix.diagonal (fun i => d (π.symm i)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · rw [Finset.sum_eq_single (π.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    have hne : i ≠ π l := fun h => hl (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_conjTranspose_mul_diagonal_mul (π : ι ≃ ι) (d : ι → ℂ) :
    (permMat π)ᴴ * Matrix.diagonal d * permMat π = Matrix.diagonal (fun i => d (π i)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (π i)]
  · rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : π i ≠ π j := fun h => hij (π.injective h)
        simp [hij, hne]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

end PermMat

section HahnBanachDuality

variable {m n : ℕ}

/-- Plain function type underlying `Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ`, which carries
    the standard `NormedAddCommGroup`, `NormedSpace ℝ`, `LocallyConvexSpace ℝ`, and
    `SequentialSpace` instances from `Pi`. -/
private abbrev BipFun (m n : ℕ) := (Fin m × Fin n) → (Fin m × Fin n) → ℂ

private def unitProdStatesFun (m n : ℕ) : Set (BipFun m n) :=
  { A | ∃ (x : Fin m → ℂ) (y : Fin n → ℂ),
    (∑ i, ‖x i‖ ^ 2 = 1) ∧ (∑ j, ‖y j‖ ^ 2 = 1) ∧ A = (ketbra (tensorVec x y) : BipFun m n) }

private lemma isCompact_unitSpherePi (k : ℕ) :
    IsCompact { x : Fin k → ℂ | ∑ i : Fin k, ‖x i‖ ^ 2 = 1 } := by
  have hclosed : IsClosed { x : Fin k → ℂ | ∑ i : Fin k, ‖x i‖ ^ 2 = 1 } := by
    refine isClosed_eq ?_ continuous_const
    fun_prop
  have hbdd : Bornology.IsBounded { x : Fin k → ℂ | ∑ i : Fin k, ‖x i‖ ^ 2 = 1 } := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : ‖x i‖ ^ 2 ≤ 1 := by
      calc ‖x i‖ ^ 2 ≤ ∑ j : Fin k, ‖x j‖ ^ 2 :=
              Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        _ = 1 := hx
    nlinarith [norm_nonneg (x i)]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma isCompact_unitProdStatesFun (m n : ℕ) : IsCompact (unitProdStatesFun m n) := by
  let S₁ := { x : Fin m → ℂ | ∑ i : Fin m, ‖x i‖ ^ 2 = 1 }
  let S₂ := { y : Fin n → ℂ | ∑ j : Fin n, ‖y j‖ ^ 2 = 1 }
  let φ : (Fin m → ℂ) × (Fin n → ℂ) → BipFun m n :=
    fun p r s => p.1 r.1 * p.2 r.2 * star (p.1 s.1 * p.2 s.2)
  have hcont : Continuous φ := by
    rw [continuous_pi_iff]
    intro r
    rw [continuous_pi_iff]
    intro s
    fun_prop
  have heq : unitProdStatesFun m n = φ '' (S₁ ×ˢ S₂) := by
    ext A
    simp only [unitProdStatesFun, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, S₁, S₂, φ, Prod.exists]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨x, y, ⟨hx, hy⟩, by ext r s; rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, y, hx, hy, by ext r s; rfl⟩
  rw [heq]
  exact ((isCompact_unitSpherePi m).prod (isCompact_unitSpherePi n)).image hcont

private lemma isCompact_convexHull_unitProdStatesFun (m n : ℕ) :
    IsCompact (convexHull ℝ (unitProdStatesFun m n)) := by
  classical
  let N := Module.finrank ℝ (BipFun m n) + 1
  let K := unitProdStatesFun m n
  let Δ := stdSimplex ℝ (Fin N)
  have hΔ : IsCompact Δ := isCompact_stdSimplex ℝ (Fin N)
  have hK : IsCompact K := isCompact_unitProdStatesFun m n
  have hKpi : IsCompact (Set.univ.pi fun _ : Fin N => K) := isCompact_univ_pi fun _ => hK
  let ψ : (Fin N → ℝ) × (Fin N → BipFun m n) → BipFun m n :=
    fun p => ∑ i : Fin N, p.1 i • p.2 i
  have hψ_cont : Continuous ψ := by
    fun_prop
  have himg : convexHull ℝ K = ψ '' (Δ ×ˢ (Set.univ.pi fun _ : Fin N => K)) := by
    ext A
    constructor
    · intro hA
      rw [convexHull_eq_union] at hA
      simp only [Set.mem_iUnion, exists_prop] at hA
      obtain ⟨t, htK, htind, hAt⟩ := hA
      have hcard : t.card ≤ N := by
        have hle := htind.card_le_finrank_succ
        rw [Fintype.card_coe] at hle
        exact le_trans hle (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      rw [Finset.convexHull_eq] at hAt
      rcases hAt with ⟨w, hw0, hw1, hsum⟩
      by_cases hne : t.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
        let f : Fin N → BipFun m n := fun i =>
          if h : i.1 < t.card then (e ⟨i.1, h⟩).1 else x₀
        let u : Fin N → ℝ := fun i =>
          if h : i.1 < t.card then w (e ⟨i.1, h⟩).1 else 0
        refine ⟨(u, f), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro i
          simp only [u]
          split_ifs with h
          · exact hw0 _ (e ⟨i.1, h⟩).2
          · exact le_rfl
        · simp only [u]
          have hfilter : (∑ i : Fin N, if h : i.1 < t.card then w (e ⟨i.1, h⟩).1 else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < t.card),
                if h : i.1 < t.card then w (e ⟨i.1, h⟩).1 else 0 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          rw [hfilter]
          have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < t.card),
              if h : i.1 < t.card then w (e ⟨i.1, h⟩).1 else 0) = ∑ x ∈ t, w x := by
            refine Finset.sum_nbij (fun i => if h : i.1 < t.card then (e ⟨i.1, h⟩).1 else x₀)
              ?_ ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi]
            · intro i₁ hi₁ i₂ hi₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
              simp only [hi₁, hi₂, ↓reduceDIte] at heq
              have := e.injective (Subtype.ext heq)
              exact Fin.ext (by simpa using congrArg Fin.val this)
            · intro x hx
              refine ⟨⟨(e.symm ⟨x, hx⟩).1, lt_of_lt_of_le (e.symm ⟨x, hx⟩).2 hcard⟩, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact (e.symm ⟨x, hx⟩).2
              · have hlt : (e.symm ⟨x, hx⟩).1 < t.card := (e.symm ⟨x, hx⟩).2
                simp only [hlt, ↓reduceDIte]
                exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [hi, ↓reduceDIte]
          rw [hbij, hw1]
        · intro i _
          simp only [f]
          split_ifs with h
          · exact htK (e ⟨i.1, h⟩).2
          · exact htK hx₀
        · simp only [ψ, u, f]
          have hfilter : (∑ i : Fin N, (if h : i.1 < t.card then w (e ⟨i.1, h⟩).1 else 0) •
                (if h : i.1 < t.card then (e ⟨i.1, h⟩).1 else x₀)) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < t.card),
                (if h : i.1 < t.card then w (e ⟨i.1, h⟩).1 else 0) •
                (if h : i.1 < t.card then (e ⟨i.1, h⟩).1 else x₀) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          rw [hfilter, ← hsum]
          simp only [Finset.centerMass_eq_of_sum_1 _ id hw1, id_eq]
          refine Finset.sum_nbij (fun i => if h : i.1 < t.card then (e ⟨i.1, h⟩).1 else x₀)
            ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            simp only [hi₁, hi₂, ↓reduceDIte] at heq
            have := e.injective (Subtype.ext heq)
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · intro x hx
            refine ⟨⟨(e.symm ⟨x, hx⟩).1, lt_of_lt_of_le (e.symm ⟨x, hx⟩).2 hcard⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (e.symm ⟨x, hx⟩).2
            · have hlt : (e.symm ⟨x, hx⟩).1 < t.card := (e.symm ⟨x, hx⟩).2
              simp only [hlt, ↓reduceDIte]
              exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [hi, ↓reduceDIte]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp at hw1
    · rintro ⟨⟨u, f⟩, ⟨⟨hu0, hu1⟩, hf⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hu0 i) hu1
        (fun i _ => subset_convexHull ℝ K (hf i (Set.mem_univ i)))
  rw [himg]
  exact (hΔ.prod hKpi).image hψ_cont

private lemma trace_re_eq_one_of_mem_convexHull_unitProdStatesFun
    {A : BipFun m n} (hA : A ∈ convexHull ℝ (unitProdStatesFun m n)) :
    (Matrix.of A).trace.re = 1 := by
  have hsub : unitProdStatesFun m n ⊆ { B : BipFun m n | (Matrix.of B).trace.re = 1 } := by
    rintro B ⟨x, y, hx, hy, rfl⟩
    change (ketbra (tensorVec x y)).trace.re = 1
    rw [trace_ketbra_re]
    simp only [tensorVec, norm_mul, mul_pow, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hy, mul_one, hx]
  have hconv : Convex ℝ { B : BipFun m n | (Matrix.of B).trace.re = 1 } := by
    intro B₁ hB₁ B₂ hB₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hB₁ hB₂ ⊢
    change ((a : ℂ) • Matrix.of B₁ + (b : ℂ) • Matrix.of B₂).trace.re = 1
    simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hB₁, hB₂]
    linarith
  exact convexHull_min hsub hconv hA

private lemma isSeparable_iff_cone_convexHull (hm : 0 < m) (hn : 0 < n) (A : BipFun m n) :
    IsSeparable (Matrix.of A) ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∃ B ∈ convexHull ℝ (unitProdStatesFun m n), A = t • B := by
  constructor
  · rintro ⟨k, x, y, hAeq⟩
    let c : Fin k → ℝ := fun r => (∑ i, ‖x r i‖ ^ 2) * (∑ j, ‖y r j‖ ^ 2)
    have hc0 : ∀ r, 0 ≤ c r := fun r =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let T : ℝ := ∑ r : Fin k, c r
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun r _ => hc0 r
    by_cases hT : T = 0
    · have hzero : A = 0 := by
        ext ⟨i, a⟩ ⟨j, b⟩
        have hval := congr_fun (congr_fun hAeq (i, a)) (j, b)
        simp only [Matrix.of_apply, Matrix.sum_apply] at hval
        rw [hval]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hcr : c r = 0 :=
          le_antisymm (hT ▸ Finset.single_le_sum (f := c) (fun s _ => hc0 s) (Finset.mem_univ r)) (hc0 r)
        rcases mul_eq_zero.mp hcr with hx0 | hy0
        · have hxi : ‖x r i‖ ^ 2 = 0 :=
            le_antisymm (hx0 ▸ Finset.single_le_sum (f := fun l => ‖x r l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i))
              (sq_nonneg _)
          have hxi' : x r i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hxi)
          simp [ketbra, vecOuter, tensorVec, hxi']
        · have hya : ‖y r a‖ ^ 2 = 0 :=
            le_antisymm (hy0 ▸ Finset.single_le_sum (f := fun l => ‖y r l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ a))
              (sq_nonneg _)
          have hya' : y r a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hya)
          simp [ketbra, vecOuter, tensorVec, hya']
      let x₀ : Fin m → ℂ := stdBasis ⟨0, hm⟩
      let y₀ : Fin n → ℂ := stdBasis ⟨0, hn⟩
      have hB₀ : (ketbra (tensorVec x₀ y₀) : BipFun m n) ∈ unitProdStatesFun m n := by
        refine ⟨x₀, y₀, ?_, ?_, rfl⟩
        · rw [Finset.sum_eq_single ⟨0, hm⟩]
          · simp [x₀, stdBasis]
          · intro i _ hi; simp [x₀, stdBasis, hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp [y₀, stdBasis]
          · intro j _ hj; simp [y₀, stdBasis, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact ⟨0, le_rfl, (ketbra (tensorVec x₀ y₀) : BipFun m n), subset_convexHull ℝ _ hB₀, by
        rw [hzero]; exact (zero_smul ℝ _).symm⟩
    · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hT)
      let x₀ : Fin m → ℂ := stdBasis ⟨0, hm⟩
      let y₀ : Fin n → ℂ := stdBasis ⟨0, hn⟩
      let x' : Fin k → Fin m → ℂ := fun r =>
        if h : ∑ i, ‖x r i‖ ^ 2 = 0 then x₀
        else fun i => ((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ) * x r i
      let y' : Fin k → Fin n → ℂ := fun r =>
        if h : ∑ j, ‖y r j‖ ^ 2 = 0 then y₀
        else fun j => ((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ) * y r j
      have hmem : ∀ r, (ketbra (tensorVec (x' r) (y' r)) : BipFun m n) ∈ unitProdStatesFun m n := by
        intro r
        refine ⟨x' r, y' r, ?_, ?_, rfl⟩
        · simp only [x']
          split_ifs with hx
          · rw [Finset.sum_eq_single ⟨0, hm⟩]
            · simp [x₀, stdBasis]
            · intro i _ hi; simp [x₀, stdBasis, hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hxpos : 0 < ∑ l, ‖x r l‖ ^ 2 :=
              lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx)
            have hnorm_eq : ∀ i : Fin m, ‖((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ) * x r i‖ ^ 2 =
                (∑ l, ‖x r l‖ ^ 2)⁻¹ * ‖x r i‖ ^ 2 := fun i => by
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hxpos.le]
            simp_rw [hnorm_eq, ← Finset.mul_sum]
            exact inv_mul_cancel₀ hx
        · simp only [y']
          split_ifs with hy
          · rw [Finset.sum_eq_single ⟨0, hn⟩]
            · simp [y₀, stdBasis]
            · intro j _ hj; simp [y₀, stdBasis, hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hypos : 0 < ∑ l, ‖y r l‖ ^ 2 :=
              lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hy)
            have hnorm_eq : ∀ j : Fin n, ‖((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ) * y r j‖ ^ 2 =
                (∑ l, ‖y r l‖ ^ 2)⁻¹ * ‖y r j‖ ^ 2 := fun j => by
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hypos.le]
            simp_rw [hnorm_eq, ← Finset.mul_sum]
            exact inv_mul_cancel₀ hy
      let B : BipFun m n := ∑ r : Fin k, (c r / T) • (ketbra (tensorVec (x' r) (y' r)) : BipFun m n)
      have hB : B ∈ convexHull ℝ (unitProdStatesFun m n) := by
        refine (convex_convexHull ℝ _).sum_mem (fun r _ => div_nonneg (hc0 r) hTpos.le) ?_
          (fun r _ => subset_convexHull ℝ _ (hmem r))
        rw [← Finset.sum_div, div_self hT]
      refine ⟨T, hT0, B, hB, ?_⟩
      have hA_fun : A = ∑ r : Fin k, (ketbra (tensorVec (x r) (y r)) : BipFun m n) := by
        ext ⟨i, a⟩ ⟨j, b⟩
        have hval := congr_fun (congr_fun hAeq (i, a)) (j, b)
        simp only [Matrix.of_apply, Matrix.sum_apply] at hval
        simpa [Finset.sum_apply] using hval
      rw [hA_fun]
      change ∑ r : Fin k, (ketbra (tensorVec (x r) (y r)) : BipFun m n) =
        T • ∑ r : Fin k, (c r / T) • (ketbra (tensorVec (x' r) (y' r)) : BipFun m n)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ hT]
      ext ⟨i, a⟩ ⟨j, b⟩
      change ketbra (tensorVec (x r) (y r)) (i, a) (j, b) =
        c r • ketbra (tensorVec (x' r) (y' r)) (i, a) (j, b)
      by_cases hcr : c r = 0
      · rw [hcr, zero_smul]
        rcases mul_eq_zero.mp hcr with hx0 | hy0
        · have hxi : ‖x r i‖ ^ 2 = 0 :=
            le_antisymm (hx0 ▸ Finset.single_le_sum (f := fun l => ‖x r l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i))
              (sq_nonneg _)
          have hxi' : x r i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hxi)
          simp [ketbra, vecOuter, tensorVec, hxi']
        · have hya : ‖y r a‖ ^ 2 = 0 :=
            le_antisymm (hy0 ▸ Finset.single_le_sum (f := fun l => ‖y r l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ a))
              (sq_nonneg _)
          have hya' : y r a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hya)
          simp [ketbra, vecOuter, tensorVec, hya']
      · have hxne : ∑ i, ‖x r i‖ ^ 2 ≠ 0 := fun h => hcr (by simp [c, h])
        have hyne : ∑ j, ‖y r j‖ ^ 2 ≠ 0 := fun h => hcr (by simp [c, h])
        have hxpos : 0 < ∑ i, ‖x r i‖ ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hxne)
        have hypos : 0 < ∑ j, ‖y r j‖ ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hyne)
        simp only [Complex.real_smul, ketbra, vecOuter, tensorVec, Matrix.of_apply, x', y',
          hxne, hyne, ↓reduceDIte, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        have hsqx : ((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ) *
            ((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ) = ((∑ l, ‖x r l‖ ^ 2)⁻¹ : ℂ) := by
          have : (Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ * (Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ =
              (∑ l, ‖x r l‖ ^ 2)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hxpos.le]
          exact_mod_cast this
        have hsqy : ((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ) *
            ((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ) = ((∑ l, ‖y r l‖ ^ 2)⁻¹ : ℂ) := by
          have : (Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ * (Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ =
              (∑ l, ‖y r l‖ ^ 2)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hypos.le]
          exact_mod_cast this
        have hcancel : (c r : ℂ) * (((∑ l, ‖x r l‖ ^ 2)⁻¹ : ℂ) * ((∑ l, ‖y r l‖ ^ 2)⁻¹ : ℂ)) = 1 := by
          have : c r * ((∑ l, ‖x r l‖ ^ 2)⁻¹ * (∑ l, ‖y r l‖ ^ 2)⁻¹) = 1 := by
            simp only [c]; field_simp [hxne, hyne]
          exact_mod_cast this
        have hmul_eq : (c r : ℂ) *
            ((((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ)) *
              (((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ))) = 1 := by
          rw [hsqx, hsqy, hcancel]
        calc x r i * y r a * ((starRingEnd ℂ) (y r b) * (starRingEnd ℂ) (x r j))
            = 1 * (x r i * y r a * ((starRingEnd ℂ) (y r b) * (starRingEnd ℂ) (x r j))) := by ring
          _ = (c r : ℂ) *
              ((((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ)) *
                (((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ))) *
              (x r i * y r a * ((starRingEnd ℂ) (y r b) * (starRingEnd ℂ) (x r j))) := by
                rw [hmul_eq]
          _ = (c r : ℂ) * ((((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ) * x r i *
                (((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ) * y r a)) *
                (((starRingEnd ℂ) (y r b) * ((Real.sqrt (∑ l, ‖y r l‖ ^ 2))⁻¹ : ℂ)) *
                ((starRingEnd ℂ) (x r j) * ((Real.sqrt (∑ l, ‖x r l‖ ^ 2))⁻¹ : ℂ)))) := by ring
  · rintro ⟨t, ht, B, hB, rfl⟩
    have hBsep : IsSeparable (Matrix.of B) := by
      have hconv : Convex ℝ { C : BipFun m n | IsSeparable (Matrix.of C) } := by
        intro C₁ hC₁ C₂ hC₂ a b ha hb _
        change IsSeparable ((a : ℂ) • Matrix.of C₁ + (b : ℂ) • Matrix.of C₂)
        exact isSeparable_add (isSeparable_smul_real ha hC₁) (isSeparable_smul_real hb hC₂)
      have hsub : unitProdStatesFun m n ⊆ { C : BipFun m n | IsSeparable (Matrix.of C) } := by
        rintro C ⟨x, y, _, _, rfl⟩
        exact isSeparable_ketbra_tensorVec x y
      exact convexHull_min hsub hconv hB
    simpa [Complex.real_smul] using isSeparable_smul_real ht hBsep

private lemma isClosed_isSeparableFun (m n : ℕ) :
    IsClosed { A : BipFun m n | IsSeparable (Matrix.of A) } := by
  by_cases hmn : 0 < m ∧ 0 < n
  · rcases hmn with ⟨hm, hn⟩
    rw [← isSeqClosed_iff_isClosed]
    intro u A hu hlim
    have hdecomp : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ ∃ B ∈ convexHull ℝ (unitProdStatesFun m n), u k = t • B :=
      fun k => (isSeparable_iff_cone_convexHull hm hn (u k)).mp (hu k)
    choose t ht B hB hu_eq using hdecomp
    have htr_cont : Continuous (fun M : BipFun m n => (Matrix.of M).trace.re) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum]
      fun_prop
    have ht_eq : ∀ k, t k = (Matrix.of (u k)).trace.re := fun k => by
      rw [hu_eq k]
      change t k = (t k • Matrix.of (B k)).trace.re
      rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero,
        trace_re_eq_one_of_mem_convexHull_unitProdStatesFun (hB k), mul_one]
    have ht_lim : Filter.Tendsto t Filter.atTop (nhds (Matrix.of A).trace.re) := by
      have h1 := (htr_cont.tendsto A).comp hlim
      simpa [Function.comp_def, ← ht_eq] using h1
    obtain ⟨B₀, hB₀, φ, hφ_mono, hB_lim⟩ :=
      (isCompact_convexHull_unitProdStatesFun m n).isSeqCompact hB
    have hprod_lim : Filter.Tendsto (fun k => t (φ k) • B (φ k)) Filter.atTop
        (nhds ((Matrix.of A).trace.re • B₀)) :=
      (ht_lim.comp hφ_mono.tendsto_atTop).smul hB_lim
    have hu_sub : Filter.Tendsto (fun k => u (φ k)) Filter.atTop (nhds A) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hA_eq : A = (Matrix.of A).trace.re • B₀ :=
      tendsto_nhds_unique hu_sub (by simpa [← hu_eq] using hprod_lim)
    have hAtr0 : 0 ≤ (Matrix.of A).trace.re := ge_of_tendsto' ht_lim ht
    exact (isSeparable_iff_cone_convexHull hm hn A).mpr ⟨(Matrix.of A).trace.re, hAtr0, B₀, hB₀, hA_eq⟩
  · have hsub : { A : BipFun m n | IsSeparable (Matrix.of A) } = Set.univ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h0 : Matrix.of A = 0 := by
        ext ⟨i, a⟩ ⟨j, b⟩
        exact absurd ⟨Nat.pos_of_ne_zero (Fin.pos i).ne', Nat.pos_of_ne_zero (Fin.pos a).ne'⟩ hmn
      rw [h0]
      exact isSeparable_zero
    rw [hsub]
    exact isClosed_univ

private lemma isConvex_isSeparableFun (m n : ℕ) :
    Convex ℝ { A : BipFun m n | IsSeparable (Matrix.of A) } := by
  intro A hA B hB a b ha hb _
  change IsSeparable ((a : ℂ) • Matrix.of A + (b : ℂ) • Matrix.of B)
  exact isSeparable_add (isSeparable_smul_real ha hA) (isSeparable_smul_real hb hB)

/-- Representation of any real-linear functional on `ι → ι → ℂ` as `B ↦ Re Tr(W B)` on Hermitian matrices. -/
private lemma exists_hermitian_re_trace_rep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ι → ℂ) →L[ℝ] ℝ) :
    ∃ W : Matrix ι ι ℂ, W.IsHermitian ∧ ∀ B : Matrix ι ι ℂ, B.IsHermitian →
      g B = (W * B).trace.re := by
  let E : ι → ι → (ι → ι → ℂ) := fun p q r s => if r = p ∧ s = q then 1 else 0
  let M : Matrix ι ι ℂ := Matrix.of fun p q => ⟨g (E q p), -g (Complex.I • E q p)⟩
  have hM : ∀ B : Matrix ι ι ℂ, g B = (M * B).trace.re := by
    intro B
    have hB : (B : ι → ι → ℂ) = ∑ q : ι, ∑ p : ι,
        (B q p).re • E q p + ∑ q : ι, ∑ p : ι, (B q p).im • (Complex.I • E q p) := by
      ext r s
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, E, Complex.real_smul, smul_eq_mul]
      have hsum1 : ∑ q : ι, ∑ p : ι, ((B q p).re : ℂ) * (if r = q ∧ s = p then 1 else 0) =
          ((B r s).re : ℂ) := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro p _ hp; simp [Ne.symm hp]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro q _ hq
          refine Finset.sum_eq_zero fun p _ => by simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hsum2 : ∑ q : ι, ∑ p : ι, ((B q p).im : ℂ) * (Complex.I * (if r = q ∧ s = p then 1 else 0)) =
          ((B r s).im : ℂ) * Complex.I := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro p _ hp; simp [Ne.symm hp]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro q _ hq
          refine Finset.sum_eq_zero fun p _ => by simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hsum1, hsum2, Complex.re_add_im]
    conv_lhs => rw [hB]
    rw [map_add, map_sum, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, Matrix.of_apply,
      Complex.re_sum, Complex.mul_re]
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  let W : Matrix ι ι ℂ := ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)
  refine ⟨W, ?_, fun B hB => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp [W]
  · have htr_conj : (Mᴴ * B).trace.re = (M * B).trace.re := by
      have h1 : (Mᴴ * B).trace = star ((M * B).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq,
          Matrix.trace_mul_comm]
      rw [h1, Complex.star_def, Complex.conj_re]
    rw [hM B]
    simp only [W, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, htr_conj]
    ring

/-- **Hahn–Banach Duality for `SEP_{m,n}`:** A Hermitian bipartite operator `A` is separable
    if and only if `Re Tr(W A) ≥ 0` for every block-positive witness `W ∈ W_{m,n}`. -/
theorem isSeparable_iff_blockPositive_dual
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.IsHermitian) :
    IsSeparable A ↔
      ∀ W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        IsBlockPositive W → 0 ≤ (W * A).trace.re := by
  constructor
  · intro hsep W hW
    exact isBlockPositive_trace_mul_separable hW hsep
  · intro hdual
    by_contra hnot
    obtain ⟨f, u, hfu, huA⟩ := geometric_hahn_banach_closed_point
      (isConvex_isSeparableFun m n) (isClosed_isSeparableFun m n)
      (show (A : BipFun m n) ∉ { B : BipFun m n | IsSeparable (Matrix.of B) } from hnot)
    have hf0 : ∀ B : BipFun m n, IsSeparable (Matrix.of B) → f B ≤ 0 := by
      intro B hB
      by_contra hpos
      push_neg at hpos
      let t : ℝ := max 0 ((u + 1) / f B)
      have ht0 : 0 ≤ t := le_max_left _ _
      have htB : IsSeparable (Matrix.of (t • B)) := by
        simpa [Complex.real_smul] using isSeparable_smul_real ht0 hB
      have hlt := hfu (t • B) htB
      rw [f.map_smul, smul_eq_mul] at hlt
      have hge : u + 1 ≤ t * f B := by
        calc u + 1 = ((u + 1) / f B) * f B := by field_simp [hpos.ne']
          _ ≤ t * f B := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
      linarith
    have hu0 : 0 < u := by
      have h0 := hfu 0 isSeparable_zero
      simpa using h0
    have hfA : 0 < f A := lt_trans hu0 huA
    let g : BipFun m n →L[ℝ] ℝ := -f
    obtain ⟨W, hWherm, hWrep⟩ := exists_hermitian_re_trace_rep g
    have hWbp : IsBlockPositive W := by
      refine ⟨hWherm, fun x y => ?_⟩
      rw [← trace_mul_ketbra, ← hWrep _ (ketbra_isHermitian _)]
      change 0 ≤ -f (ketbra (tensorVec x y) : BipFun m n)
      exact neg_nonneg.mpr (hf0 (ketbra (tensorVec x y)) (isSeparable_ketbra_tensorVec x y))
    have hWA := hdual W hWbp
    rw [← hWrep A hA] at hWA
    change 0 ≤ -f (A : BipFun m n) at hWA
    linarith

end HahnBanachDuality

section SpectralPairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Abel summation rearrangement inequality for doubly stochastic matrices:
    if `a` is antitone, `b` is monotone, and `P` is doubly stochastic (`P_{ij} ≥ 0`, row and column
    sums equal `1`), then `∑_{i,j} a_j b_i P_{ij} ≥ ∑_r a_r b_r`. -/
lemma doublyStochastic_rearrangement {k : ℕ} (a b : Fin k → ℝ)
    (ha : Antitone a) (hb : Monotone b) (P : Fin k → Fin k → ℝ)
    (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j : Fin k, P i j = 1)
    (hcol : ∀ j, ∑ i : Fin k, P i j = 1) :
    ∑ r : Fin k, a r * b r ≤ ∑ i : Fin k, ∑ j : Fin k, a j * b i * P i j := by
  by_cases hk : k = 0
  · subst hk; simp
  have hdiff : ∀ (f : Fin k → ℝ) (i : Fin k),
      f i = f ⟨0, Nat.pos_of_ne_zero hk⟩ +
        ∑ t : Fin k, if h : t.1 < i.1 then (f ⟨t.1 + 1, lt_of_le_of_lt h i.2⟩ - f t) else 0 := by
    intro f i
    cases k with
    | zero => exact absurd rfl hk
    | succ k' =>
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hsplit : (∑ t : Fin (k' + 1), if h : t.1 < i.succ.1 then
              f ⟨t.1 + 1, lt_of_le_of_lt h i.succ.2⟩ - f t else 0) =
            (∑ t : Fin (k' + 1), if h : t.1 < i.castSucc.1 then
              f ⟨t.1 + 1, lt_of_le_of_lt h i.castSucc.2⟩ - f t else 0) +
            (f i.succ - f i.castSucc) := by
          have h1 : ∀ t : Fin (k' + 1),
              (if h : t.1 < i.succ.1 then f ⟨t.1 + 1, lt_of_le_of_lt h i.succ.2⟩ - f t else 0) =
              (if h : t.1 < i.castSucc.1 then f ⟨t.1 + 1, lt_of_le_of_lt h i.castSucc.2⟩ - f t else 0) +
              (if t = i.castSucc then f i.succ - f i.castSucc else 0) := by
            intro t
            by_cases hlt : t.1 < i.1
            · have hlt' : t.1 < i.succ.1 := by simp; omega
              have hlt0 : t.1 < (i.castSucc : Fin (k' + 1)).1 := hlt
              have hne : t ≠ i.castSucc := fun h => by subst h; simp at hlt
              rw [dif_pos hlt', dif_pos hlt0, if_neg hne, add_zero]
            · by_cases heq : t = i.castSucc
              · subst heq
                have hlt1 : (i.castSucc : Fin (k' + 1)).1 < i.succ.1 := by simp
                have hnot1 : ¬((i.castSucc : Fin (k' + 1)).1 < (i.castSucc : Fin (k' + 1)).1) := lt_irrefl _
                rw [dif_pos hlt1, dif_neg hnot1, if_pos rfl, zero_add]
                have hfin : (⟨(i.castSucc : Fin (k' + 1)).1 + 1, lt_of_le_of_lt hlt1 i.succ.2⟩ : Fin (k' + 1)) = i.succ := by
                  ext; simp
                rw [hfin]
              · have hnot : ¬(t.1 < i.succ.1) := by
                  intro h
                  have : t.1 = i.1 := by simp at h; omega
                  exact heq (Fin.ext this)
                have hnot0 : ¬(t.1 < (i.castSucc : Fin (k' + 1)).1) := by simpa using hlt
                rw [dif_neg hnot, dif_neg hnot0, if_neg heq, add_zero]
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit]
        linarith [ih]
  have hExpand : ∀ (Q : Fin k → Fin k → ℝ),
      (∀ i, ∑ j, Q i j = 1) → (∀ j, ∑ i, Q i j = 1) →
      ∑ i, ∑ j, a j * b i * Q i j =
        b ⟨0, Nat.pos_of_ne_zero hk⟩ * (∑ j, a j) +
        ∑ t : Fin k, (if h : t.1 + 1 < k then
          (b ⟨t.1 + 1, h⟩ - b t) * (∑ i : Fin k, if t.1 < i.1 then ∑ j : Fin k, a j * Q i j else 0)
          else 0) := by
    intro Q _ hQcol
    have hstep1 : ∑ i, ∑ j, a j * b i * Q i j =
        ∑ i, (b ⟨0, Nat.pos_of_ne_zero hk⟩ +
          ∑ t : Fin k, if h : t.1 < i.1 then b ⟨t.1 + 1, lt_of_le_of_lt h i.2⟩ - b t else 0) *
          (∑ j, a j * Q i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hdiff b i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep1]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hQcol j, mul_one]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.1 + 1 < k
      · simp only [ht, ↓reduceDIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hti : t.1 < i.1
        · simp [hti, ← Finset.mul_sum]
        · simp [hti]
      · simp only [ht, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬(t.1 < i.1) := by omega
        rw [dif_neg hnot, zero_mul]
  let I : Fin k → Fin k → ℝ := fun i j => if i = j then 1 else 0
  have hIrow : ∀ i, ∑ j : Fin k, I i j = 1 := fun i => by simp [I]
  have hIcol : ∀ j, ∑ i : Fin k, I i j = 1 := fun j => by simp [I]
  have hLHS : ∑ r : Fin k, a r * b r = ∑ i : Fin k, ∑ j : Fin k, a j * b i * I i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [I]
  rw [hLHS, hExpand I hIrow hIcol, hExpand P hrow hcol]
  gcongr with t _
  split_ifs with ht
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hb (Fin.mk_le_mk.mpr (Nat.le_succ _))))
    have hL : (∑ i : Fin k, if t.1 < i.1 then ∑ j : Fin k, a j * I i j else 0) =
        ∑ j : Fin k, if t.1 < j.1 then a j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [I]
    have hR : (∑ i : Fin k, if t.1 < i.1 then ∑ j : Fin k, a j * P i j else 0) =
        ∑ j : Fin k, a j * (∑ i : Fin k, if t.1 < i.1 then P i j else 0) := by
      have h1 : ∀ i : Fin k, (if t.1 < i.1 then ∑ j : Fin k, a j * P i j else 0) =
          ∑ j : Fin k, if t.1 < i.1 then a j * P i j else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hL, hR]
    let c : Fin k → ℝ := fun j => ∑ i : Fin k, if t.1 < i.1 then P i j else 0
    have hc_le : ∀ j, c j ≤ 1 := fun j => by
      calc c j ≤ ∑ i : Fin k, P i j := Finset.sum_le_sum fun i _ => by
              split_ifs; exact le_rfl; exact hP0 i j
        _ = 1 := hcol j
    have hc_nonneg : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => by
      split_ifs; exact hP0 i j; exact le_rfl
    have hc_sum : ∑ j : Fin k, c j = ∑ j : Fin k, if t.1 < j.1 then (1 : ℝ) else 0 := by
      simp only [c]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact hrow i
      · simp
    have hkey : 0 ≤ ∑ j : Fin k, (a j - a t) * (c j - if t.1 < j.1 then 1 else 0) := by
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hj : t.1 < j.1
      · simp only [hj, ↓reduceIte]
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (ha (le_of_lt (Fin.mk_lt_mk.mpr hj))))
          (sub_nonpos.mpr (hc_le j))
      · simp only [hj, ↓reduceIte, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr (ha (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hj))))
          (hc_nonneg j)
    have hexp : ∑ j : Fin k, (a j - a t) * (c j - if t.1 < j.1 then 1 else 0) =
        (∑ j : Fin k, a j * c j) - (∑ j : Fin k, if t.1 < j.1 then a j else 0) -
        a t * ((∑ j : Fin k, c j) - ∑ j : Fin k, if t.1 < j.1 then (1 : ℝ) else 0) := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∀ j : Fin k, a j * (if t.1 < j.1 then (1 : ℝ) else 0) =
          if t.1 < j.1 then a j else 0 := fun j => by split_ifs <;> ring
      simp_rw [h1]
      ring
    rw [hexp, hc_sum, sub_self, mul_zero, sub_zero] at hkey
    linarith
  · exact le_rfl

/-- **Von Neumann / Spectral Pairing:** For Hermitian matrices `W` and `ρ`,
    `∀ U ∈ U(ι), 0 ≤ Re Tr(W U ρ U†)` iff `0 ≤ ∑_r λ_r^↓(ρ) μ_r^↑(W)`. -/
theorem forall_unitary_trace_nonneg_iff_eigDesc_eigAsc
    {W ρ : Matrix ι ι ℂ} (hW : W.IsHermitian) (hρ : ρ.IsHermitian) :
    (∀ U ∈ Matrix.unitaryGroup ι ℂ, 0 ≤ (W * (U * ρ * Uᴴ)).trace.re) ↔
      0 ≤ ∑ r : Fin (Fintype.card ι), eigDesc hρ r * eigAsc hW r := by
  let e := Fintype.equivFin ι
  let k := Fintype.card ι
  let σW : Equiv.Perm (Fin k) := Tuple.sort (hW.eigenvalues ∘ e.symm)
  let σρ : Equiv.Perm (Fin k) := Tuple.sort (hρ.eigenvalues ∘ e.symm)
  obtain ⟨UW, hUW_mem, hUW_spec⟩ : ∃ UW : Matrix ι ι ℂ, UW ∈ Matrix.unitaryGroup ι ℂ ∧
      W = UW * Matrix.diagonal (fun i => (hW.eigenvalues i : ℂ)) * UWᴴ :=
    ⟨(hW.eigenvectorUnitary : Matrix ι ι ℂ), hW.eigenvectorUnitary.2, by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hW.spectral_theorem⟩
  obtain ⟨Uρ, hUρ_mem, hUρ_spec⟩ : ∃ Uρ : Matrix ι ι ℂ, Uρ ∈ Matrix.unitaryGroup ι ℂ ∧
      ρ = Uρ * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uρᴴ :=
    ⟨(hρ.eigenvectorUnitary : Matrix ι ι ℂ), hρ.eigenvectorUnitary.2, by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hρ.spectral_theorem⟩
  have hUW_l : UWᴴ * UW = 1 := Matrix.mem_unitaryGroup_iff'.mp hUW_mem
  have hUρ_l : Uρᴴ * Uρ = 1 := Matrix.mem_unitaryGroup_iff'.mp hUρ_mem
  constructor
  · intro hall
    let π : ι ≃ ι := (e.trans σρ.symm).trans ((Fin.revPerm.trans σW).trans e.symm)
    let P : Matrix ι ι ℂ := permMat π
    have hP_unit : P ∈ Matrix.unitaryGroup ι ℂ := permMat_mem_unitaryGroup π
    let U : Matrix ι ι ℂ := UW * P * Uρᴴ
    have hU_unit : U ∈ Matrix.unitaryGroup ι ℂ := by
      have hUρ' : Uρᴴ ∈ Matrix.unitaryGroup ι ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact hUρ_l
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hUW_mem hP_unit) hUρ'
    have hnonneg := hall U hU_unit
    have htr : (W * (U * ρ * Uᴴ)).trace.re = ∑ r : Fin k, eigDesc hρ r * eigAsc hW r := by
      set DW := Matrix.diagonal (fun i => (hW.eigenvalues i : ℂ))
      set Dρ := Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))
      have hU_conj : U * ρ * Uᴴ = UW * (P * Dρ * Pᴴ) * UWᴴ := by
        conv_lhs => rw [hUρ_spec]
        calc (UW * P * Uρᴴ) * (Uρ * Dρ * Uρᴴ) * (UW * P * Uρᴴ)ᴴ
            = UW * P * (Uρᴴ * Uρ) * Dρ * (Uρᴴ * Uρ) * Pᴴ * UWᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UW * P * Dρ * Pᴴ * UWᴴ := by
                rw [hUρ_l, Matrix.mul_one, Matrix.mul_one]
          _ = UW * (P * Dρ * Pᴴ) * UWᴴ := by simp only [Matrix.mul_assoc]
      have hcyc : (W * (U * ρ * Uᴴ)).trace = (DW * (P * Dρ * Pᴴ)).trace := by
        rw [hU_conj]
        conv_lhs => rw [hUW_spec]
        calc ((UW * DW * UWᴴ) * (UW * (P * Dρ * Pᴴ) * UWᴴ)).trace
            = (UWᴴ * (UW * DW * UWᴴ * (UW * (P * Dρ * Pᴴ)))).trace := by
                rw [← Matrix.mul_assoc (UW * DW * UWᴴ) (UW * (P * Dρ * Pᴴ)) UWᴴ,
                  Matrix.trace_mul_comm _ UWᴴ]
          _ = ((UWᴴ * UW) * DW * (UWᴴ * UW) * (P * Dρ * Pᴴ)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (DW * (P * Dρ * Pᴴ)).trace := by rw [hUW_l, Matrix.one_mul, Matrix.mul_one]
      rw [hcyc, permMat_mul_diagonal_mul_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, Complex.re_sum]
      have hterm : ∀ i : ι, ((hW.eigenvalues i : ℂ) * (hρ.eigenvalues (π.symm i) : ℂ)).re =
          hρ.eigenvalues (π.symm i) * hW.eigenvalues i := fun i => by
        rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (σW.trans e.symm)]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Equiv.trans_apply, eigDesc, eigAsc, Function.comp_def, π]
      congr 1
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply, Fin.revPerm_apply]
      rfl
    linarith
  · intro hsum U hU
    set DW := Matrix.diagonal (fun i => (hW.eigenvalues i : ℂ))
    set Dρ := Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))
    let V : Matrix ι ι ℂ := UWᴴ * U * Uρ
    have hV_unit : V ∈ Matrix.unitaryGroup ι ℂ := by
      have hUW' : UWᴴ ∈ Matrix.unitaryGroup ι ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact hUW_l
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hUW' hU) hUρ_mem
    have htr : (W * (U * ρ * Uᴴ)).trace.re =
        ∑ i : ι, ∑ j : ι, hρ.eigenvalues j * hW.eigenvalues i * ‖V i j‖ ^ 2 := by
      have hcyc : (W * (U * ρ * Uᴴ)).trace = (DW * (V * Dρ * Vᴴ)).trace := by
        conv_lhs => rw [hUW_spec, hUρ_spec]
        calc ((UW * DW * UWᴴ) * (U * (Uρ * Dρ * Uρᴴ) * Uᴴ)).trace
            = (DW * (UWᴴ * (U * (Uρ * Dρ * Uρᴴ) * Uᴴ) * UW)).trace := by
                rw [Matrix.mul_assoc UW DW UWᴴ, Matrix.mul_assoc UW (DW * UWᴴ),
                  Matrix.trace_mul_comm UW, Matrix.mul_assoc]
                simp only [Matrix.mul_assoc]
          _ = (DW * (V * Dρ * Vᴴ)).trace := by
                simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, DW, Dρ, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          have hcalc : (hW.eigenvalues i : ℂ) * (V i j * (hρ.eigenvalues j : ℂ) * star (V i j)) =
              ((hρ.eigenvalues j * hW.eigenvalues i : ℝ) : ℂ) * (V i j * star (V i j)) := by
            push_cast; ring
          rw [hcalc, complex_mul_star_self]
          norm_cast
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [htr]
    let eW : Fin k ≃ ι := σW.trans e.symm
    let eρ : Fin k ≃ ι := (Fin.revPerm.trans σρ).trans e.symm
    let P : Fin k → Fin k → ℝ := fun r s => ‖V (eW r) (eρ s)‖ ^ 2
    have hP0 : ∀ r s, 0 ≤ P r s := fun _ _ => sq_nonneg _
    have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV_unit
    have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV_unit
    have hrow : ∀ r, ∑ s : Fin k, P r s = 1 := fun r => by
      simp only [P]
      rw [Equiv.sum_comp eρ (fun j => ‖V (eW r) j‖ ^ 2)]
      have h := congr_fun (congr_fun hVV (eW r)) (eW r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      have hre := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [complex_mul_star_self]; norm_cast
    have hcol : ∀ s, ∑ r : Fin k, P r s = 1 := fun s => by
      simp only [P]
      rw [Equiv.sum_comp eW (fun i => ‖V i (eρ s)‖ ^ 2)]
      have h := congr_fun (congr_fun hVV' (eρ s)) (eρ s)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      have hre := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [complex_star_mul_self]; norm_cast
    have hreindex : ∑ i : ι, ∑ j : ι, hρ.eigenvalues j * hW.eigenvalues i * ‖V i j‖ ^ 2 =
        ∑ r : Fin k, ∑ s : Fin k, eigDesc hρ s * eigAsc hW r * P r s := by
      rw [← Equiv.sum_comp eW]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Equiv.sum_comp eρ]
      refine Finset.sum_congr rfl fun s _ => ?_
      rfl
    rw [hreindex]
    exact le_trans hsum (doublyStochastic_rearrangement (eigDesc hρ) (eigAsc hW)
      (eigDesc_antitone hρ) (eigAsc_monotone hW) P hP0 hrow hcol)

/-- **Equation (1) of the paper:** A Hermitian bipartite operator `ρ` is absolutely separable
    if and only if `∑_r λ_r^↓(ρ) μ_r^↑(W) ≥ 0` for every `W ∈ W_{m,n}`. -/
theorem isAbsSeparable_iff_spectral_duality {m n : ℕ}
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : ρ.IsHermitian) :
    IsAbsSeparable ρ ↔
      ∀ W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, (hW : IsBlockPositive W) →
        0 ≤ ∑ r : Fin (Fintype.card (Fin m × Fin n)), eigDesc hρ r * eigAsc hW.1 r := by
  constructor
  · intro hAS W hW
    rw [← forall_unitary_trace_nonneg_iff_eigDesc_eigAsc hW.1 hρ]
    intro U hU
    exact isBlockPositive_trace_mul_separable hW (hAS U hU)
  · intro hspec U hU
    have hconj_herm : (U * ρ * Uᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
    rw [isSeparable_iff_blockPositive_dual hconj_herm]
    intro W hW
    exact (forall_unitary_trace_nonneg_iff_eigDesc_eigAsc hW.1 hρ).mpr (hspec W hW) U hU

end SpectralPairing

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
