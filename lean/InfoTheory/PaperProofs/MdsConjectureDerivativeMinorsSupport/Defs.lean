import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# Definitions for Derivative-Minor Barriers on Chowdhury's Matrices and Fan's Matching System

This module defines:
- Ordered arcs, linear equivalence, homogeneous and affine normal rational subarcs (NRS);
- Chowdhury's inclusion-determinant matrix `M_G^{\uparrow e}`, its left kernel, left nullity,
  full-support left-kernel vectors, and the column-space weight-one obstruction;
- Ordered Vandermonde products `V(B)` and the moment-equation subspace;
- Fan's projected matching system `D_a^{(e)}(H)` and canonical affine annihilating functionals.
-/

namespace InfoTheory.PaperProofs.MdsConjectureDerivativeMinors

open scoped BigOperators

section Arcs

variable {F : Type*} [Field F]

/-- An ordered `k`-dimensional arc `G` over `F`: every `k`-element subfamily is linearly
independent. -/
def IsArc {ι : Type*} {k : ℕ} (G : ι → Fin k → F) : Prop :=
  ∀ f : Fin k ↪ ι, LinearIndependent F (fun j => G (f j))

/-- Linear equivalence of ordered arcs: `G'` is obtained from `G` by an invertible linear map
`T ∈ GL_k(F)`, nonzero column scalars `c_x ∈ Fˣ`, and reindexing `π : ι ≃ ι'`. -/
def IsLinearEquiv {ι ι' : Type*} {k : ℕ} (G : ι → Fin k → F) (G' : ι' → Fin k → F) : Prop :=
  ∃ (T : (Fin k → F) ≃ₗ[F] (Fin k → F)) (c : ι → Fˣ) (π : ι ≃ ι'),
    ∀ x : ι, G' (π x) = (c x : F) • T (G x)

lemma IsLinearEquiv.refl {ι : Type*} {k : ℕ} (G : ι → Fin k → F) : IsLinearEquiv G G :=
  ⟨LinearEquiv.refl F _, fun _ => 1, Equiv.refl ι, fun _ => by simp⟩

lemma IsLinearEquiv.symm {ι ι' : Type*} {k : ℕ} {G : ι → Fin k → F} {G' : ι' → Fin k → F}
    (h : IsLinearEquiv G G') : IsLinearEquiv G' G := by
  rcases h with ⟨T, c, π, hEq⟩
  refine ⟨T.symm, fun y => (c (π.symm y))⁻¹, π.symm, fun y => ?_⟩
  have hy := hEq (π.symm y)
  simp only [Equiv.apply_symm_apply] at hy
  rw [hy, map_smul, LinearEquiv.symm_apply_apply, smul_smul]
  simp

lemma IsLinearEquiv.trans {ι ι' ι'' : Type*} {k : ℕ}
    {G : ι → Fin k → F} {G' : ι' → Fin k → F} {G'' : ι'' → Fin k → F}
    (h1 : IsLinearEquiv G G') (h2 : IsLinearEquiv G' G'') : IsLinearEquiv G G'' := by
  rcases h1 with ⟨T1, c1, π1, hEq1⟩
  rcases h2 with ⟨T2, c2, π2, hEq2⟩
  refine ⟨T1.trans T2, fun x => c2 (π1 x) * c1 x, π1.trans π2, fun x => ?_⟩
  simp only [Equiv.trans_apply, LinearEquiv.trans_apply, Units.val_mul]
  rw [hEq2 (π1 x), hEq1 x, map_smul, smul_smul]

/-- Homogeneous bracket `[p, q] = s_p t_q - t_p s_q` on `F × F`. -/
def homogBracket {R : Type*} [CommRing R] (p q : R × R) : R :=
  p.1 * q.2 - p.2 * q.1

lemma homogBracket_antisymm {R : Type*} [CommRing R] (p q : R × R) :
    homogBracket p q = -homogBracket q p := by
  unfold homogBracket; ring

lemma homogBracket_self {R : Type*} [CommRing R] (p : R × R) :
    homogBracket p p = 0 := by
  unfold homogBracket; ring

lemma homogBracket_affine {R : Type*} [CommRing R] (x y : R) :
    homogBracket (1, x) (1, y) = y - x := by
  unfold homogBracket; ring

/-- Homogeneous normal rational curve vector `(s^r, s^{r-1} t, ..., t^r)` in `F^{r+1}`. -/
def nrcVec {R : Type*} [CommRing R] (r : ℕ) (p : R × R) : Fin (r + 1) → R :=
  fun i => p.1 ^ (r - i.val) * p.2 ^ i.val

/-- Affine normal rational curve vector `(1, x, x^2, ..., x^r)` in `F^{r+1}`. -/
def affineNrcVec {R : Type*} [CommRing R] (r : ℕ) (x : R) : Fin (r + 1) → R :=
  fun i => x ^ i.val

lemma nrcVec_one {R : Type*} [CommRing R] (r : ℕ) (x : R) :
    nrcVec r (1, x) = affineNrcVec r x := by
  ext i
  simp [nrcVec, affineNrcVec]

/-- An arc `G : ι → Fin (r + 1) → F` is a normal rational subarc (NRS) if it is linearly
equivalent to a subset of the normal rational curve `R_{r+1}(F)` with pairwise distinct
projective parameters in `PG(1, F)`. -/
def IsNRS {ι : Type*} (r : ℕ) (G : ι → Fin (r + 1) → F) : Prop :=
  ∃ pt : ι → F × F,
    (∀ a b : ι, a ≠ b → homogBracket (pt a) (pt b) ≠ 0) ∧
    IsLinearEquiv (fun a => nrcVec r (pt a)) G

/-- An arc `G : ι → Fin (r + 1) → F` is an affine normal rational subarc if it is linearly
equivalent to `a ↦ (1, x_a, ..., x_a^r)` for an injective map `x : ι → F`. -/
def IsAffineNRS {ι : Type*} (r : ℕ) (G : ι → Fin (r + 1) → F) : Prop :=
  ∃ x : ι → F, Function.Injective x ∧ IsLinearEquiv (fun a => affineNrcVec r (x a)) G

lemma IsAffineNRS.isNRS {ι : Type*} {r : ℕ} {G : ι → Fin (r + 1) → F}
    (h : IsAffineNRS r G) : IsNRS r G := by
  rcases h with ⟨x, hx, hEq⟩
  refine ⟨fun a => (1, x a), ?_, ?_⟩
  · intro a b hab
    rw [homogBracket_affine]
    exact sub_ne_zero.mpr (fun hxy => hab (hx hxy.symm))
  · simpa only [nrcVec_one] using hEq

end Arcs

section ChowdhuryMatrix

/-- Row index of `M_G^{\uparrow e}`: `r`-element subsets `B ⊆ X`. -/
abbrev RowIdx (ι : Type*) (r : ℕ) := {B : Finset ι // B.card = r}

/-- Column index of `M_G^{\uparrow e}`: pairs `(U, S)` with `|U| = e`, `|S| = r - 1`,
and `U ∩ S = ∅`. -/
abbrev ColIdx (ι : Type*) (r e : ℕ) :=
  {p : Finset ι × Finset ι // p.1.card = e ∧ p.2.card = r - 1 ∧ Disjoint p.1 p.2}

/-- The `(r + 1) × (r + 1)` matrix `(v_u, v_B)` whose first column is `G u` and whose remaining
`r` columns are `(G x)_{x ∈ B}` in the order inherited from `ι`. -/
def arcMat {R : Type*} {ι : Type*} [LinearOrder ι] {r : ℕ}
    (G : ι → Fin (r + 1) → R) (u : ι) (B : Finset ι) (hB : B.card = r) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i j => Fin.cases (G u i) (fun j' => G (B.orderEmbOfFin hB j') i) j

/-- Chowdhury's inclusion-determinant matrix `M_G^{\uparrow e}`. -/
noncomputable def chowdhuryMatrix {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {r : ℕ}
    (G : ι → Fin (r + 1) → R) (e : ℕ) :
    Matrix (RowIdx ι r) (ColIdx ι r e) R :=
  fun B col =>
    if col.1.2 ⊆ B.1 ∧ Disjoint B.1 col.1.1 then
      ∏ u ∈ col.1.1, Matrix.det (arcMat G u B.1 B.2)
    else
      0

/-- Left kernel `{λ | λᵀ M = 0}` of a matrix `M` over a field `F`. -/
noncomputable def leftKernel {F : Type*} [Field F] {ρ κ : Type*} [Fintype ρ]
    (M : Matrix ρ κ F) : Submodule F (ρ → F) :=
  LinearMap.ker (Matrix.mulVecLin M.transpose)

lemma mem_leftKernel_iff {F : Type*} [Field F] {ρ κ : Type*} [Fintype ρ]
    {M : Matrix ρ κ F} {v : ρ → F} :
    v ∈ leftKernel M ↔ ∀ c : κ, ∑ b : ρ, v b * M b c = 0 := by
  simp only [leftKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h c
    have hc := congr_fun h c
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc
  · intro h
    ext c
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h c

/-- Left nullity `dim_F ker_L(M)`. -/
noncomputable def leftNullity {F : Type*} [Field F] {ρ κ : Type*} [Fintype ρ]
    (M : Matrix ρ κ F) : ℕ :=
  Module.finrank F (leftKernel M)

/-- Full row rank: trivial left kernel (`leftNullity M = 0`). -/
def HasFullRowRank {F : Type*} [Field F] {ρ κ : Type*} [Fintype ρ]
    (M : Matrix ρ κ F) : Prop :=
  leftKernel M = ⊥

lemma hasFullRowRank_iff_leftNullity_eq_zero {F : Type*} [Field F] {ρ κ : Type*} [Fintype ρ]
    (M : Matrix ρ κ F) :
    HasFullRowRank M ↔ leftNullity M = 0 := by
  unfold HasFullRowRank leftNullity
  exact (Submodule.finrank_eq_zero).symm

/-- Existence of a full-support left-kernel vector `λ ∈ ker_L(M)` with `λ_B ≠ 0` for all `B`. -/
def HasFullSupportLeftKernel {F : Type*} [Field F] {ρ κ : Type*} [Fintype ρ]
    (M : Matrix ρ κ F) : Prop :=
  ∃ v ∈ leftKernel M, ∀ b : ρ, v b ≠ 0

/-- A full-support left-kernel vector precludes any Hamming-weight-one vector `e_B` from lying
in the column space of `M` (Ball 2018 / Chowdhury Thm. 1.15 barrier). -/
theorem no_weight_one_in_colSpace_of_fullSupport {F : Type*} [Field F]
    {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
    {M : Matrix ρ κ F} (hfs : HasFullSupportLeftKernel M)
    (b₀ : ρ) (y : κ → F) :
    M.mulVec y ≠ Pi.single b₀ (1 : F) := by
  rcases hfs with ⟨v, hv, hsupp⟩
  intro hEq
  have h1 : dotProduct v (M.mulVec y) = 0 := by
    calc
      dotProduct v (M.mulVec y) = ∑ b : ρ, v b * ∑ c : κ, M b c * y c := by
        simp [dotProduct, Matrix.mulVec]
      _ = ∑ c : κ, (∑ b : ρ, v b * M b c) * y c := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [mem_leftKernel_iff.mp hv c, zero_mul]
  rw [hEq] at h1
  have h2 : dotProduct v (Pi.single b₀ (1 : F)) = v b₀ := by
    simp [dotProduct, Pi.single_apply]
  rw [h2] at h1
  exact hsupp b₀ h1

end ChowdhuryMatrix

section VandermondeAndMoments

/-- Ordered Vandermonde product `V(B) = ∏_{x < y in B} (f y - f x)`. -/
def vandermondeProd {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
    (f : ι → R) (B : Finset ι) : R :=
  ∏ x ∈ B, ∏ y ∈ B.filter (fun y => x < y), (f y - f x)

lemma vandermondeProd_ne_zero {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {f : ι → F} (hf : Function.Injective f) (B : Finset ι) :
    vandermondeProd f B ≠ 0 := by
  unfold vandermondeProd
  refine Finset.prod_ne_zero_iff.mpr fun x _ => Finset.prod_ne_zero_iff.mpr fun y hy => ?_
  have hxy : x < y := (Finset.mem_filter.mp hy).2
  exact sub_ne_zero.mpr (fun h => ne_of_gt hxy (hf h))

lemma vandermondeProd_eq_det_vandermonde {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
    (f : ι → R) (B : Finset ι) {r : ℕ} (hB : B.card = r) :
    vandermondeProd f B = Matrix.det (Matrix.vandermonde (fun j : Fin r => f (B.orderEmbOfFin hB j))) := by
  rw [Matrix.det_vandermonde]
  unfold vandermondeProd
  let e := B.orderEmbOfFin hB
  have hB_eq : B = Finset.univ.map e.toEmbedding := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hx
      exact ⟨(B.orderIsoOfFin hB).symm ⟨x, hx⟩, by
        simpa [e, Finset.orderEmbOfFin] using congr_arg Subtype.val ((B.orderIsoOfFin hB).apply_symm_apply ⟨x, hx⟩)⟩
    · rintro ⟨j, rfl⟩
      exact B.orderEmbOfFin_mem hB j
  conv_lhs => rw [hB_eq, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [RelEmbedding.coe_toEmbedding]
  have hfilt : (Finset.univ.map e.toEmbedding).filter (fun y => e i < y) =
      (Finset.Ioi i).map e.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨j, rfl⟩, hij⟩
      exact ⟨j, e.lt_iff_lt.mp hij, rfl⟩
    · rintro ⟨j, hij, rfl⟩
      exact ⟨⟨j, rfl⟩, e.lt_iff_lt.mpr hij⟩
  rw [hfilt, Finset.prod_map]
  rfl

/-- Moment-equation subspace (Eq. (4) of the paper) on an indexed parameter set `x : ι → F`. -/
noncomputable def momentKernel {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (r e : ℕ) : Submodule F (RowIdx ι r → F) where
  carrier := {f | ∀ S : Finset ι, (hS : S.card + 1 = r) →
    ∀ h : Polynomial F, h.natDegree ≤ e →
      ∑ b : ι, (if hb : b ∉ S then
        f ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩ * h.eval (x b)
      else 0) = 0}
  add_mem' := by
    intro f g hf hg S hS h hh
    have := congr_arg₂ (· + ·) (hf S hS h hh) (hg S hS h hh)
    rw [add_zero, ← Finset.sum_add_distrib] at this
    convert this using 2 with b
    split_ifs <;> simp [add_mul]
  zero_mem' := by
    intro S hS h hh
    simp
  smul_mem' := by
    intro c f hf S hS h hh
    have := congr_arg (c * ·) (hf S hS h hh)
    simp only [mul_zero, Finset.mul_sum] at this
    convert this using 2 with b
    split_ifs <;> simp [mul_assoc]

end VandermondeAndMoments

section MatchingSystem

/-- A family of nonzero linear functionals `α_C ∈ (F^{a+1})*` vanishing on `{H c : c ∈ C}`. -/
structure AnnihilatingFunctionals {F : Type*} [Field F] {ι : Type*} {a : ℕ}
    (H : ι → Fin (a + 1) → F) where
  α : RowIdx ι a → (Fin (a + 1) → F) →ₗ[F] F
  nonzero : ∀ C, α C ≠ 0
  vanishes : ∀ C, ∀ c ∈ C.1, α C (H c) = 0

/-- An `a`-matching `M = {(u_1, w_1), ..., (u_a, w_a)}` in `ι`: `2a` pairwise distinct elements. -/
structure Matching (ι : Type*) (a : ℕ) where
  u : Fin a → ι
  w : Fin a → ι
  disj : Function.Injective (Sum.elim u w)

namespace Matching

variable {ι : Type*} {a : ℕ} [DecidableEq ι]

/-- Support `supp(M) = {u_1, ..., u_a, w_1, ..., w_a}` of an `a`-matching. -/
def supp (M : Matching ι a) : Finset ι :=
  Finset.univ.image M.u ∪ Finset.univ.image M.w

lemma mem_supp_u (M : Matching ι a) (i : Fin a) : M.u i ∈ M.supp :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma mem_supp_w (M : Matching ι a) (i : Fin a) : M.w i ∈ M.supp :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

omit [DecidableEq ι] in
lemma u_ne_w (M : Matching ι a) (i j : Fin a) : M.u i ≠ M.w j := by
  intro h
  have := M.disj (a₁ := Sum.inl i) (a₂ := Sum.inr j) h
  cases this

omit [DecidableEq ι] in
lemma u_injective (M : Matching ι a) : Function.Injective M.u := by
  intro i j h
  have := M.disj (a₁ := Sum.inl i) (a₂ := Sum.inl j) h
  exact Sum.inl.inj this

omit [DecidableEq ι] in
lemma w_injective (M : Matching ι a) : Function.Injective M.w := by
  intro i j h
  have := M.disj (a₁ := Sum.inr i) (a₂ := Sum.inr j) h
  exact Sum.inr.inj this

lemma supp_card (M : Matching ι a) : M.supp.card = 2 * a := by
  unfold supp
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ M.u_injective,
        Finset.card_image_of_injective _ M.w_injective, Finset.card_fin]
    omega
  · rw [Finset.disjoint_left]
    intro x hu hw
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨j, _, hj⟩
    exact M.u_ne_w i j hj.symm

/-- Transversal `C_σ` associated with a choice `σ : Fin a → Bool` (`false ↦ u_i`, `true ↦ w_i`). -/
def transversal (M : Matching ι a) (σ : Fin a → Bool) : Finset ι :=
  Finset.univ.image (fun i => if σ i then M.w i else M.u i)

lemma transversal_injective (M : Matching ι a) (σ : Fin a → Bool) :
    Function.Injective (fun i => if σ i then M.w i else M.u i) := by
  intro i j h
  cases h1 : σ i <;> cases h2 : σ j <;> simp [h1, h2] at h
  · exact M.u_injective h
  · exact absurd h (M.u_ne_w i j)
  · exact absurd h.symm (M.u_ne_w j i)
  · exact M.w_injective h

lemma transversal_card (M : Matching ι a) (σ : Fin a → Bool) :
    (M.transversal σ).card = a := by
  unfold transversal
  rw [Finset.card_image_of_injective _ (M.transversal_injective σ), Finset.card_fin]

lemma transversal_subset_supp (M : Matching ι a) (σ : Fin a → Bool) :
    M.transversal σ ⊆ M.supp := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  cases σ i
  · exact M.mem_supp_u i
  · exact M.mem_supp_w i

/-- Sign `ε_M(C_σ) = (-1)^{|{i : σ i = true}|}`. -/
def sign (F : Type*) [Ring F] (σ : Fin a → Bool) : F :=
  (-1 : F) ^ (Finset.univ.filter (fun i => σ i = true)).card

end Matching

/-- Solution space `ker D_a^{(e)}(H)` of Fan's projected matching system (Definition 3). -/
noncomputable def matchingKernel {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] {a : ℕ}
    (H : ι → Fin (a + 1) → F) (α : AnnihilatingFunctionals H) (e : ℕ) :
    Submodule F (RowIdx ι a → F) where
  carrier := {x | ∀ (M : Matching ι a) (U : Finset ι),
    U.card = e → Disjoint U M.supp →
    ∑ σ : Fin a → Bool,
      Matching.sign F σ * x ⟨M.transversal σ, M.transversal_card σ⟩ *
        ∏ u ∈ U, α.α ⟨M.transversal σ, M.transversal_card σ⟩ (H u) = 0}
  add_mem' := by
    intro x y hx hy M U hU hdisj
    have := congr_arg₂ (· + ·) (hx M U hU hdisj) (hy M U hU hdisj)
    simpa [← Finset.sum_add_distrib, mul_add, add_mul] using this
  zero_mem' := by
    intro M U hU hdisj
    simp
  smul_mem' := by
    intro c x hx M U hU hdisj
    have := congr_arg (c * ·) (hx M U hU hdisj)
    simp only [mul_zero, Finset.mul_sum] at this
    convert this using 2 with σ
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Canonical annihilating functional on an affine NRS `v_x = (1, x, ..., x^a)`:
`α_C(v_u) = ∏_{c ∈ C} (u - c)`. -/
noncomputable def canonicalAffineAnnihilator {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {a : ℕ} (x : ι → F) :
    AnnihilatingFunctionals (fun i => affineNrcVec a (x i)) where
  α C :=
    let P : Polynomial F := ∏ c ∈ C.1, (Polynomial.X - Polynomial.C (x c))
    { toFun := fun v => ∑ j : Fin (a + 1), P.coeff j.val * v j
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  nonzero C := by
    intro h0
    let P : Polynomial F := ∏ c ∈ C.1, (Polynomial.X - Polynomial.C (x c))
    have hmonic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C _)
    have hdeg : P.natDegree = a := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C _)]
      simp [C.2]
    have hlead : P.coeff a = 1 := by
      rw [← hdeg]
      exact hmonic.leadingCoeff
    have hval := LinearMap.congr_fun h0 (Pi.single (M := fun _ => F) (Fin.last a) (1 : F))
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hval
    have hsum : (∑ j : Fin (a + 1), P.coeff j.val * Pi.single (M := fun _ => F) (Fin.last a) (1 : F) j) = P.coeff a := by
      rw [Finset.sum_eq_single (Fin.last a)]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hlead] at hval
    exact one_ne_zero hval
  vanishes C c hc := by
    let P : Polynomial F := ∏ d ∈ C.1, (Polynomial.X - Polynomial.C (x d))
    have hdeg : P.natDegree ≤ a := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun d _ => Polynomial.monic_X_sub_C _)]
      simp [C.2]
    have heval : (∑ j : Fin (a + 1), P.coeff j.val * affineNrcVec a (x c) j) = P.eval (x c) := by
      simp only [affineNrcVec]
      rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x c ^ i),
          ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    change (∑ j : Fin (a + 1), P.coeff j.val * affineNrcVec a (x c) j) = 0
    rw [heval]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero hc (sub_self _)

lemma canonicalAffineAnnihilator_eval {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {a : ℕ} (x : ι → F) (C : RowIdx ι a) (u : ι) :
    (canonicalAffineAnnihilator x).α C (affineNrcVec a (x u)) = ∏ c ∈ C.1, (x u - x c) := by
  let P : Polynomial F := ∏ c ∈ C.1, (Polynomial.X - Polynomial.C (x c))
  have hdeg : P.natDegree ≤ a := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun d _ => Polynomial.monic_X_sub_C _)]
    simp [C.2]
  change (∑ j : Fin (a + 1), P.coeff j.val * affineNrcVec a (x u) j) = _
  simp only [affineNrcVec]
  rw [Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (x u) ^ j),
      ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  simp [P, Polynomial.eval_prod]

end MatchingSystem

end InfoTheory.PaperProofs.MdsConjectureDerivativeMinors
