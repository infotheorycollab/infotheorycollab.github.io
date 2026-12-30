import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Section IV: Rao–Vardy Normalization & Exterior-Square Kernel Dimension (Theorem 3)

Formalizes:
- Rao–Vardy normalization `G' = A * G = [I_s | P]` for any (possibly non-systematic) binary
  `k`-server PIR code `G`.
- The exterior-square space `Λ²(𝔽₂^r)` (modeled canonically on ordered pairs `j < j'`) and the
  Rao–Vardy evaluation map `evalMap P : (PairIdx r → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2)`.
- Surjectivity of `evalMap P` for all `k ≥ 3` (yielding the Rao–Vardy bound `r(r - 1) ≥ 2s` and
  `r_PIR(s, 3) ≥ ⌈√(2s + 1/4) + 1/2⌉`).
- Theorem 3 (`thm:kernel-dim`): For every `k ≥ 4` and every message bit `i`, a canonical subspace
  `K_i^{(k)} ⊆ ker(evalMap P)` of exact dimension `Nat.choose (k - 1) 2 - 1 = k * (k - 3) / 2`,
  with `Nat.choose r 2 ≥ s + finrank (⨆ i, K_i^{(k)})`, and `finrank K_i^{(5)} = 5`.
-/

open Finset BigOperators
open scoped Classical

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-! ### Concrete Exterior Square `Λ²(𝔽₂^r)` and Evaluation Map -/

/-- Ordered pairs `(j₁, j₂)` with `j₁ < j₂` in `Fin r`, indexing the canonical basis of `Λ²(𝔽₂^r)`. -/
abbrev PairIdx (r : ℕ) := { p : Fin r × Fin r // p.1 < p.2 }

/-- Cardinality of `PairIdx r` is `Nat.choose r 2`. -/
lemma card_pairIdx (r : ℕ) : Fintype.card (PairIdx r) = Nat.choose r 2 := by
  have hbij : Fintype.card (PairIdx r) =
      ((Finset.univ : Finset (Fin r)).powersetCard 2).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (p : PairIdx r) _ => ({p.1.1, p.1.2} : Finset (Fin r))) ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin r)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin r)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
      · exfalso; exact ne_of_lt p₁.2 (h11.trans h21.symm)
      · exact Subtype.ext (Prod.ext h11 h22)
      · exfalso; exact not_lt_of_gt p₂.2 (h12 ▸ h21 ▸ p₁.2)
      · exfalso; exact ne_of_lt p₁.2 (h12.trans h22.symm)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Indicator vector `1_S : Fin m → ZMod 2` of a finset `S`. -/
def indVec {m : ℕ} (S : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

/-- Wedge product `t ∧ t'` in `PairIdx r → ZMod 2`. -/
def wedge {r : ℕ} (t t' : Fin r → ZMod 2) : PairIdx r → ZMod 2 :=
  fun p => t p.1.1 * t' p.1.2 + t p.1.2 * t' p.1.1

lemma wedge_add_left {r : ℕ} (t₁ t₂ t' : Fin r → ZMod 2) :
    wedge (t₁ + t₂) t' = wedge t₁ t' + wedge t₂ t' := by
  ext p; simp only [wedge, Pi.add_apply]; ring

lemma wedge_add_right {r : ℕ} (t t₁' t₂' : Fin r → ZMod 2) :
    wedge t (t₁' + t₂') = wedge t t₁' + wedge t t₂' := by
  ext p; simp only [wedge, Pi.add_apply]; ring

lemma wedge_symm {r : ℕ} (t t' : Fin r → ZMod 2) : wedge t t' = wedge t' t := by
  ext p; simp only [wedge]; ring

lemma wedge_self {r : ℕ} (t : Fin r → ZMod 2) : wedge t t = 0 := by
  ext p
  simp only [wedge, Pi.zero_apply]
  rw [mul_comm (t p.1.2)]
  exact CharTwo.add_self_eq_zero _

lemma wedge_zero_left {r : ℕ} (t : Fin r → ZMod 2) : wedge 0 t = 0 := by
  ext p; simp [wedge]

lemma wedge_zero_right {r : ℕ} (t : Fin r → ZMod 2) : wedge t 0 = 0 := by
  ext p; simp [wedge]

/-- The Rao–Vardy exterior-square evaluation map `ℰ : Λ²(𝔽₂^r) →ₗ[𝔽₂] 𝔽₂^s`. -/
def evalMap {s r : ℕ} (P : Matrix (Fin s) (Fin r) (ZMod 2)) :
    (PairIdx r → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) where
  toFun z ℓ := ∑ p : PairIdx r, z p * P ℓ p.1.1 * P ℓ p.1.2
  map_add' z₁ z₂ := by
    ext ℓ; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    ext ℓ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring

/-- Equation (7) (`eq:wedge-disjoint`): whenever `t, t'` have disjoint supports
(`∀ j, t j * t' j = 0`), `ℰ(t ∧ t') = (P t) ∘ (P t')`. -/
lemma evalMap_wedge_disjoint {s r : ℕ} (P : Matrix (Fin s) (Fin r) (ZMod 2))
    {t t' : Fin r → ZMod 2} (hdisj : ∀ j : Fin r, t j * t' j = 0) :
    evalMap P (wedge t t') = fun ℓ => P.mulVec t ℓ * P.mulVec t' ℓ := by
  ext ℓ
  simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, wedge, Matrix.mulVec, dotProduct]
  -- Expand `(∑ j, P ℓ j * t j) * (∑ j', P ℓ j' * t' j')`.
  rw [Finset.sum_mul_sum]
  -- Split `Fin r × Fin r` into `<`, `=`, and `>`.
  let S_lt : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.1 < p.2)
  let S_gt : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.2 < p.1)
  let S_eq : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.1 = p.2)
  have hpart : (Finset.univ : Finset (Fin r × Fin r)) = S_lt ∪ (S_eq ∪ S_gt) := by
    ext ⟨a, b⟩
    simp only [S_lt, S_eq, S_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_trichotomy a b
  have hd1 : Disjoint S_lt (S_eq ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with h | h <;> omega
  have hd2 : Disjoint S_eq S_gt := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [S_eq, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hprod_eq : (∑ x : Fin r, ∑ y : Fin r, P ℓ x * t x * (P ℓ y * t' y)) =
      ∑ p : Fin r × Fin r, P ℓ p.1 * t p.1 * (P ℓ p.2 * t' p.2) := by
    rw [Fintype.sum_prod_type]
  rw [hprod_eq, hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hsum_eq : ∑ x ∈ S_eq, P ℓ x.1 * t x.1 * (P ℓ x.2 * t' x.2) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have heq : x.1 = x.2 := (Finset.mem_filter.mp hx).2
    rw [heq]
    calc P ℓ x.2 * t x.2 * (P ℓ x.2 * t' x.2)
        = P ℓ x.2 * P ℓ x.2 * (t x.2 * t' x.2) := by ring
      _ = P ℓ x.2 * P ℓ x.2 * 0 := by rw [hdisj]
      _ = 0 := by ring
  have hsum_gt : ∑ x ∈ S_gt, P ℓ x.1 * t x.1 * (P ℓ x.2 * t' x.2) =
      ∑ x ∈ S_lt, P ℓ x.2 * t x.2 * (P ℓ x.1 * t' x.1) := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · intro x₁ _ x₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro y hy
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    · intro x _; rfl
  rw [hsum_eq, zero_add, hsum_gt, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun (p : PairIdx r) _ => p.1) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
  · intro p₁ _ p₂ _ h; exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩
  · intro p _; ring

/-! ### Rao–Vardy Normalization of Arbitrary (Possibly Non-Systematic) Binary `k`-PIR Codes -/

/-- A normalized binary `k`-server PIR code of dimension `s` and redundancy `r`:
an invertible `s × s` matrix `A`, a parity matrix `P : s × r`, and for each `i : Fin s`, `k`
pairwise disjoint recovery pairs `(S_α, T_α)` satisfying `P * 1_{T_α} = a_i + 1_{S_α}` where
`a_i = colVec A i`. -/
structure NormalizedPirCode (s r k : ℕ) where
  A : Matrix (Fin s) (Fin s) (ZMod 2)
  hA : IsUnit A.det
  P : Matrix (Fin s) (Fin r) (ZMod 2)
  S : Fin s → Fin k → Finset (Fin s)
  T : Fin s → Fin k → Finset (Fin r)
  hS_disj : ∀ i, Pairwise (fun a b => Disjoint (S i a) (S i b))
  hT_disj : ∀ i, Pairwise (fun a b => Disjoint (T i a) (T i b))
  hrec : ∀ i a, P.mulVec (indVec (T i a)) = colVec A i + indVec (S i a)

/-- Any binary `k`-server PIR code `G : Matrix (Fin s) (Fin (s + r)) (ZMod 2)` (`k ≥ 1`) admits
a Rao–Vardy normalization `G' = A * G_σ = [I_s | P]`. -/
theorem exists_rv_normalization {s r k : ℕ} (hk : 1 ≤ k)
    (G : Matrix (Fin s) (Fin (s + r)) (ZMod 2)) (hG : IsPirCode s (s + r) k G) :
    Nonempty (NormalizedPirCode s r k) := by
  -- Columns of `G` span `Fin s → ZMod 2`.
  have hspan : Submodule.span (ZMod 2) (Set.range (colVec G)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hbasis : ∀ i : Fin s, Pi.single i (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range (colVec G)) := by
      intro i
      rcases hG i with ⟨R, _, hsum⟩
      rw [← hsum ⟨0, hk⟩]
      exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩
    have hv : v = ∑ i : Fin s, v i • Pi.single i (1 : ZMod 2) := by
      ext ℓ; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)
  -- Extract a basis subset `J ⊆ Fin (s + r)` of columns of `G`.
  obtain ⟨J_set, hJ_sub, hJ_span, hJ_li⟩ := exists_linearIndependent (ZMod 2) (Set.range (colVec G))
  have hex_I : ∃ I : Finset (Fin (s + r)),
      LinearIndependent (ZMod 2) (fun j : I => colVec G j.val) ∧ I.card = s := by
    have hmem_J : ∀ x : J_set, ∃ j : Fin (s + r), colVec G j = x.val := fun x => hJ_sub x.property
    choose f hf using hmem_J
    let I : Finset (Fin (s + r)) := Set.Finite.toFinset (Set.toFinite (Set.range f))
    have hfin : Set.Finite J_set := Set.toFinite J_set
    have hJ_card : Fintype.card J_set = s := by
      have hspanJ : Submodule.span (ZMod 2) (Set.range (Subtype.val : J_set → Fin s → ZMod 2)) = ⊤ := by
        rw [Subtype.range_coe, hJ_span, hspan]
      let b : Module.Basis J_set (ZMod 2) (Fin s → ZMod 2) :=
        Module.Basis.mk hJ_li (by rw [hspanJ])
      have hfr := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at hfr
      omega
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ heq
      apply Subtype.ext
      rw [← hf x₁, ← hf x₂, heq]
    have hI_card : I.card = s := by
      have h2 : I.card = Fintype.card J_set := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun (j : Fin (s + r)) hj =>
            Classical.choose ((Set.Finite.mem_toFinset (Set.toFinite (Set.range f))).mp hj)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1' := Classical.choose_spec ((Set.Finite.mem_toFinset (Set.toFinite (Set.range f))).mp hj₁)
          have h2' := Classical.choose_spec ((Set.Finite.mem_toFinset (Set.toFinite (Set.range f))).mp hj₂)
          rw [← h1', ← h2', heq]
        · intro x _
          have hmem : f x ∈ I := (Set.Finite.mem_toFinset (Set.toFinite (Set.range f))).mpr ⟨x, rfl⟩
          refine ⟨f x, hmem, ?_⟩
          apply hf_inj
          exact Classical.choose_spec ((Set.Finite.mem_toFinset (Set.toFinite (Set.range f))).mp hmem)
      rw [h2, hJ_card]
    refine ⟨I, ?_, hI_card⟩
    have hequiv : ∃ e : I ≃ J_set, ∀ j : I, colVec G j.val = (e j).val := by
      let g : J_set → I := fun x => ⟨f x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨fun x₁ x₂ h => hf_inj (congrArg Subtype.val h), fun ⟨j, hj⟩ => ?_⟩
        rcases (Set.Finite.mem_toFinset _).mp hj with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      let e0 := Equiv.ofBijective g hg_bij
      refine ⟨e0.symm, fun j => ?_⟩
      have hgj : g (e0.symm j) = j := e0.apply_symm_apply j
      have hfv : f (e0.symm j) = j.val := congrArg Subtype.val hgj
      rw [← hfv, hf (e0.symm j)]
    rcases hequiv with ⟨e, he⟩
    have hli := hJ_li.comp e e.injective
    convert hli using 1
    funext j; exact he j
  rcases hex_I with ⟨I, hI_li, hI_card⟩
  have hIc_card : Iᶜ.card = r := by
    have := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at this
    omega
  -- Build equivalence `σ : Fin (s + r) ≃ Fin (s + r)` mapping `{0..s-1}` to `I` and `{s..s+r-1}` to `Iᶜ`.
  let eI : Fin s ≃ ↥I := (I.equivFinOfCardEq hI_card).symm
  let eIc : Fin r ≃ ↥(Iᶜ) := (Iᶜ.equivFinOfCardEq hIc_card).symm
  -- First `s` columns of `G` on `I` form an invertible `s × s` matrix `G_J`.
  let G_J : Matrix (Fin s) (Fin s) (ZMod 2) :=
    Matrix.of fun i j => G i (eI j).val
  have hGJ_li : LinearIndependent (ZMod 2) (fun j : Fin s => colVec G_J j) := by
    have := hI_li.comp eI eI.injective
    convert this using 1
    funext j ℓ; rfl
  have hGJ_unit : IsUnit G_J.det := by
    have hinj : Function.Injective G_J.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hlin : ∑ j : Fin s, v j • colVec G_J j = 0 := by
        ext ℓ
        have h := congrFun hv ℓ
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec, Pi.zero_apply]
        rw [← h]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have := (Fintype.linearIndependent_iff.mp hGJ_li) v hlin
      ext j; exact this j
    have hbij : Function.Bijective G_J.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let linEquiv := LinearEquiv.ofBijective G_J.mulVecLin hbij
    let invM := LinearMap.toMatrix' (linEquiv.symm : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2))
    have hinv : invM * G_J = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invM, Matrix.toLin'_toMatrix']
      exact linEquiv.symm_apply_apply v
    have hdet : G_J.det * invM.det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, hinv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨invM.det, hdet⟩
  let A : Matrix (Fin s) (Fin s) (ZMod 2) := G_J⁻¹
  have hA_mul_GJ : A * G_J = 1 := Matrix.nonsing_inv_mul G_J hGJ_unit
  have hA_unit : IsUnit A.det := by
    have hdet : A.det * G_J.det = 1 := by
      rw [← Matrix.det_mul, hA_mul_GJ, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨G_J.det, hdet⟩
  let G_P : Matrix (Fin s) (Fin r) (ZMod 2) :=
    Matrix.of fun i p => G i (eIc p).val
  let P : Matrix (Fin s) (Fin r) (ZMod 2) := A * G_P
  -- Translate recovery sets of `G` through `σ⁻¹`.
  choose R hR_disj hR_sum using hG
  let S_rec : Fin s → Fin k → Finset (Fin s) := fun i a =>
    Finset.univ.filter fun ℓ => (eI ℓ).val ∈ R i a
  let T_rec : Fin s → Fin k → Finset (Fin r) := fun i a =>
    Finset.univ.filter fun p => (eIc p).val ∈ R i a
  refine ⟨⟨A, hA_unit, P, S_rec, T_rec, ?_, ?_, ?_⟩⟩
  · intro i a b hab
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    simp only [S_rec, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp (hR_disj i hab) h1 h2
  · intro i a b hab
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [T_rec, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp (hR_disj i hab) h1 h2
  · intro i a
    -- `G_J * indVec (S_rec i a) + G_P * indVec (T_rec i a) = ∑ j ∈ R i a, colVec G j = e_i`.
    have hsum_split : G_J.mulVec (indVec (S_rec i a)) + G_P.mulVec (indVec (T_rec i a)) =
        Pi.single i (1 : ZMod 2) := by
      rw [← hR_sum i a]
      ext ℓ
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, colVec, indVec, G_J, G_P,
        Matrix.of_apply]
      have h1 : (∑ j : Fin s, G ℓ (eI j).val * (if j ∈ S_rec i a then 1 else 0)) =
          ∑ x ∈ R i a ∩ I, G ℓ x := by
        calc (∑ j : Fin s, G ℓ (eI j).val * (if j ∈ S_rec i a then 1 else 0))
            = ∑ j : Fin s, if j ∈ S_rec i a then G ℓ (eI j).val else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          _ = ∑ j ∈ S_rec i a, G ℓ (eI j).val := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ x ∈ R i a ∩ I, G ℓ x := by
              refine Finset.sum_bij (fun j _ => (eI j).val) ?_ ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2, (eI j).property⟩
              · intro j₁ _ j₂ _ h; exact eI.injective (Subtype.ext h)
              · intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxR, hxI⟩
                refine ⟨eI.symm ⟨x, hxI⟩, ?_, by simp⟩
                simp only [S_rec, Finset.mem_filter, Finset.mem_univ, true_and]
                simpa using hxR
              · intro _ _; rfl
      have h2 : (∑ p : Fin r, G ℓ (eIc p).val * (if p ∈ T_rec i a then 1 else 0)) =
          ∑ x ∈ R i a ∩ Iᶜ, G ℓ x := by
        calc (∑ p : Fin r, G ℓ (eIc p).val * (if p ∈ T_rec i a then 1 else 0))
            = ∑ p : Fin r, if p ∈ T_rec i a then G ℓ (eIc p).val else 0 :=
              Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
          _ = ∑ p ∈ T_rec i a, G ℓ (eIc p).val := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ x ∈ R i a ∩ Iᶜ, G ℓ x := by
              refine Finset.sum_bij (fun p _ => (eIc p).val) ?_ ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eIc p).property⟩
              · intro p₁ _ p₂ _ h; exact eIc.injective (Subtype.ext h)
              · intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxR, hxIc⟩
                refine ⟨eIc.symm ⟨x, hxIc⟩, ?_, by simp⟩
                simp only [T_rec, Finset.mem_filter, Finset.mem_univ, true_and]
                simpa using hxR
              · intro _ _; rfl
      rw [h1, h2, ← Finset.sum_union (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right)]
      rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
    -- Multiply on the left by `A`.
    have hmul := congrArg A.mulVec hsum_split
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hA_mul_GJ, Matrix.one_mulVec,
        Matrix.mulVec_mulVec] at hmul
    have hAe : A.mulVec (Pi.single i 1) = colVec A i := by
      ext ℓ
      simp only [Matrix.mulVec, dotProduct, colVec, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hAe] at hmul
    -- Over `ZMod 2`, `indVec S + P * indVec T = colVec A i ↔ P * indVec T = colVec A i + indVec S`.
    ext ℓ
    have h := congrFun hmul ℓ
    simp only [Pi.add_apply, P] at h ⊢
    have h2 : indVec (S_rec i a) ℓ + indVec (S_rec i a) ℓ = 0 := CharTwo.add_self_eq_zero _
    calc (A * G_P).mulVec (indVec (T_rec i a)) ℓ
        = (indVec (S_rec i a) ℓ + (A * G_P).mulVec (indVec (T_rec i a)) ℓ) + indVec (S_rec i a) ℓ := by
          rw [add_comm (indVec (S_rec i a) ℓ), add_assoc, h2, add_zero]
      _ = colVec A i ℓ + indVec (S_rec i a) ℓ := by rw [h]

/-! ### Surjectivity of `evalMap` for `k ≥ 3` and the Rao–Vardy Lower Bound -/

/-- Columns of an invertible `s × s` matrix `A` are nonzero and span `Fin s → ZMod 2`. -/
lemma colVec_ne_zero_of_isUnit_det {s : ℕ} {A : Matrix (Fin s) (Fin s) (ZMod 2)}
    (hA : IsUnit A.det) (i : Fin s) : colVec A i ≠ 0 := by
  intro h0
  have hdet0 : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro ℓ; exact congrFun h0 ℓ
  rw [hdet0] at hA
  exact not_isUnit_zero hA

/-- In a normalized `k`-PIR code, at most one recovery set of bit `i` has empty parity part `T`. -/
lemma at_most_one_empty_T {s r k : ℕ} (C : NormalizedPirCode s r k) (i : Fin s)
    {a b : Fin k} (ha : C.T i a = ∅) (hb : C.T i b = ∅) : a = b := by
  by_contra hab
  have h1 := C.hrec i a
  have h2 := C.hrec i b
  have ht1 : indVec (C.T i a) = 0 := by ext j; simp [indVec, ha]
  have ht2 : indVec (C.T i b) = 0 := by ext j; simp [indVec, hb]
  rw [ht1, Matrix.mulVec_zero] at h1
  rw [ht2, Matrix.mulVec_zero] at h2
  have ha1 : colVec C.A i = indVec (C.S i a) := by
    ext ℓ
    have := congrFun h1 ℓ
    simp only [Pi.zero_apply, Pi.add_apply] at this
    have hself := CharTwo.add_self_eq_zero (indVec (C.S i a) ℓ)
    calc colVec C.A i ℓ = (colVec C.A i ℓ + indVec (C.S i a) ℓ) + indVec (C.S i a) ℓ := by
          rw [add_assoc, hself, add_zero]
      _ = indVec (C.S i a) ℓ := by rw [← this, zero_add]
  have ha2 : colVec C.A i = indVec (C.S i b) := by
    ext ℓ
    have := congrFun h2 ℓ
    simp only [Pi.zero_apply, Pi.add_apply] at this
    have hself := CharTwo.add_self_eq_zero (indVec (C.S i b) ℓ)
    calc colVec C.A i ℓ = (colVec C.A i ℓ + indVec (C.S i b) ℓ) + indVec (C.S i b) ℓ := by
          rw [add_assoc, hself, add_zero]
      _ = indVec (C.S i b) ℓ := by rw [← this, zero_add]
  have hzero : colVec C.A i = 0 := by
    ext ℓ
    by_cases hm : ℓ ∈ C.S i a
    · have hnot : ℓ ∉ C.S i b := Finset.disjoint_left.mp (C.hS_disj i hab) hm
      rw [ha2]; simp [indVec, hnot]
    · rw [ha1]; simp [indVec, hm]
  exact colVec_ne_zero_of_isUnit_det C.hA i hzero

/-- For every `k ≥ 3`, the Rao–Vardy evaluation map `evalMap C.P` is surjective. -/
theorem evalMap_surjective {s r k : ℕ} (hk : 3 ≤ k) (C : NormalizedPirCode s r k) :
    Function.Surjective (evalMap C.P) := by
  -- First show every `colVec C.A i` lies in the range of `evalMap C.P`.
  have hin_range : ∀ i : Fin s, ∃ z : PairIdx r → ZMod 2, evalMap C.P z = colVec C.A i := by
    intro i
    have hdisj_ind : ∀ a b : Fin k, a ≠ b → ∀ j : Fin r,
        indVec (C.T i a) j * indVec (C.T i b) j = 0 := by
      intro a b hab j
      by_cases hja : j ∈ C.T i a
      · have hjb : j ∉ C.T i b := Finset.disjoint_left.mp (C.hT_disj i hab) hja
        simp [indVec, hja, hjb]
      · simp [indVec, hja]
    by_cases hemp : ∃ a₀ : Fin k, C.T i a₀ = ∅
    · rcases hemp with ⟨a₀, ha₀⟩
      -- Pick two distinct indices `a₁, a₂ ≠ a₀`.
      have hex2 : ∃ a₁ a₂ : Fin k, a₁ ≠ a₀ ∧ a₂ ≠ a₀ ∧ a₁ ≠ a₂ := by
        have hcard : (Finset.univ.erase a₀).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hgt : 1 < (Finset.univ.erase a₀).card := by omega
        rcases Finset.one_lt_card.mp hgt with ⟨a₁, h1, a₂, h2, h12⟩
        exact ⟨a₁, a₂, (Finset.mem_erase.mp h1).1, (Finset.mem_erase.mp h2).1, h12⟩
      rcases hex2 with ⟨a₁, a₂, h10, h20, h12⟩
      refine ⟨wedge (indVec (C.T i a₁)) (indVec (C.T i a₂)), ?_⟩
      rw [evalMap_wedge_disjoint C.P (hdisj_ind a₁ a₂ h12), C.hrec i a₁, C.hrec i a₂]
      have ha0_eq : colVec C.A i = indVec (C.S i a₀) := by
        have h0 := C.hrec i a₀
        have ht0 : indVec (C.T i a₀) = 0 := by ext j; simp [indVec, ha₀]
        rw [ht0, Matrix.mulVec_zero] at h0
        ext ℓ
        have := congrFun h0 ℓ
        simp only [Pi.zero_apply, Pi.add_apply] at this
        have hself := CharTwo.add_self_eq_zero (indVec (C.S i a₀) ℓ)
        calc colVec C.A i ℓ = (colVec C.A i ℓ + indVec (C.S i a₀) ℓ) + indVec (C.S i a₀) ℓ := by
              rw [add_assoc, hself, add_zero]
          _ = indVec (C.S i a₀) ℓ := by rw [← this, zero_add]
      ext ℓ
      simp only [Pi.add_apply]
      rw [ha0_eq]
      by_cases h0 : ℓ ∈ C.S i a₀
      · have h1 : ℓ ∉ C.S i a₁ := Finset.disjoint_left.mp (C.hS_disj i h10.symm) h0
        have h2 : ℓ ∉ C.S i a₂ := Finset.disjoint_left.mp (C.hS_disj i h20.symm) h0
        simp [indVec, h0, h1, h2]
      · by_cases h1 : ℓ ∈ C.S i a₁
        · have h2 : ℓ ∉ C.S i a₂ := Finset.disjoint_left.mp (C.hS_disj i h12) h1
          simp [indVec, h0, h1, h2]
        · simp [indVec, h0, h1]
    · -- All `T i a` are nonempty; use `0, 1, 2`.
      let a0 : Fin k := ⟨0, by omega⟩
      let a1 : Fin k := ⟨1, by omega⟩
      let a2 : Fin k := ⟨2, by omega⟩
      have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
      have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
      have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
      refine ⟨wedge (indVec (C.T i a0)) (indVec (C.T i a1)) +
              wedge (indVec (C.T i a0)) (indVec (C.T i a2)) +
              wedge (indVec (C.T i a1)) (indVec (C.T i a2)), ?_⟩
      simp only [map_add, evalMap_wedge_disjoint C.P (hdisj_ind a0 a1 h01),
        evalMap_wedge_disjoint C.P (hdisj_ind a0 a2 h02),
        evalMap_wedge_disjoint C.P (hdisj_ind a1 a2 h12), C.hrec]
      ext ℓ
      simp only [Pi.add_apply]
      have ha_cases : colVec C.A i ℓ = 0 ∨ colVec C.A i ℓ = 1 :=
        (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (colVec C.A i ℓ)
      by_cases h0 : ℓ ∈ C.S i a0
      · have h1 : ℓ ∉ C.S i a1 := Finset.disjoint_left.mp (C.hS_disj i h01) h0
        have h2 : ℓ ∉ C.S i a2 := Finset.disjoint_left.mp (C.hS_disj i h02) h0
        rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h] <;> decide
      · by_cases h1 : ℓ ∈ C.S i a1
        · have h2 : ℓ ∉ C.S i a2 := Finset.disjoint_left.mp (C.hS_disj i h12) h1
          rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h] <;> decide
        · by_cases h2 : ℓ ∈ C.S i a2
          · rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h] <;> decide
          · rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h] <;> decide
  choose z hz using hin_range
  -- Since `A` is invertible, every `v` is `A * (A⁻¹ * v) = ∑ i, (A⁻¹ * v)_i • colVec A i`.
  intro v
  let w : Fin s → ZMod 2 := C.A⁻¹.mulVec v
  refine ⟨∑ i : Fin s, w i • z i, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, hz]
  have hAw : C.A.mulVec w = v := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C.A C.hA, Matrix.one_mulVec]
  rw [← hAw]
  ext ℓ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Rao–Vardy lower bound (for all `k ≥ 3`): `s ≤ Nat.choose r 2`, and hence
`r_PIR(s, k) ≥ ⌈√(2s + 1/4) + 1/2⌉₊` for `s ≥ 1`. -/
theorem rao_vardy_lower_bound {s k : ℕ} (hs : 1 ≤ s) (hk : 3 ≤ k) :
    s ≤ Nat.choose (r_pir s k) 2 ∧
    Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) ≤ r_pir s k := by
  rcases N_pir_spec s k with ⟨G, hG⟩
  have hsle : s ≤ N_pir s k := le_length_of_pirCode (by omega) G hG
  have hlen : s + r_pir s k = N_pir s k := by unfold r_pir; omega
  let G' : Matrix (Fin s) (Fin (s + r_pir s k)) (ZMod 2) :=
    Matrix.of fun i j => G i ⟨j.val, by omega⟩
  have hG' : IsPirCode s (s + r_pir s k) k G' := by
    intro i
    rcases hG i with ⟨R, hdisj, hsum⟩
    let castE : Fin (N_pir s k) ↪ Fin (s + r_pir s k) :=
      ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    refine ⟨fun a => (R a).map castE, fun a b hab => by dsimp; rw [Finset.disjoint_map]; exact hdisj hab, fun a => ?_⟩
    rw [Finset.sum_map]
    ext ℓ
    have h := congrFun (hsum a) ℓ
    have hterm : ∀ c : Fin (N_pir s k), colVec G' (castE c) ℓ = colVec G c ℓ := fun c => rfl
    simp only [Finset.sum_apply] at h ⊢
    simp_rw [hterm]
    exact h
  rcases exists_rv_normalization (by omega) G' hG' with ⟨C⟩
  have hsurj := evalMap_surjective hk C
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_pairIdx] at hle
  refine ⟨hle, ?_⟩
  have hmul : 2 * s ≤ r_pir s k * (r_pir s k - 1) := by
    rw [Nat.choose_two_right] at hle
    have hev : 2 ∣ r_pir s k * (r_pir s k - 1) := (Nat.even_mul_pred_self _).two_dvd
    have := Nat.mul_le_mul_left 2 hle
    rwa [Nat.mul_div_cancel' hev] at this
  have hr1 : 1 ≤ r_pir s k := by
    by_contra h0
    have : r_pir s k = 0 := by omega
    rw [this] at hmul; simp at hmul; omega
  have hceil := nat_ceil_sqrt_le_of_mul_pred (c := 2 * s) hr1 hmul
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hceil

/-- In particular, `r_PIR(d, 4) ≥ ⌈√(2d + 1/4) + 1/2⌉₊ + 1 ≥ 3` for all `d ≥ 1`. -/
lemma r_pir_four_lower {d : ℕ} (hd : 1 ≤ d) :
    Nat.ceil (Real.sqrt (2 * (d : ℝ) + 1 / 4) + 1 / 2) + 1 ≤ r_pir d 4 ∧
    3 ≤ r_pir d 4 := by
  have hev := (even_server_identity (s := d) (t := 2) hd (by omega)).2
  have hrv := (rao_vardy_lower_bound hd (k := 3) (by omega)).2
  have hge2 : 2 ≤ Nat.ceil (Real.sqrt (2 * (d : ℝ) + 1 / 4) + 1 / 2) := by
    have h1 : (1 : ℝ) < Real.sqrt (2 * (d : ℝ) + 1 / 4) + 1 / 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hsq : (1 : ℝ) ^ 2 < 2 * (d : ℝ) + 1 / 4 := by linarith
      have hsqrt : (1 : ℝ) < Real.sqrt (2 * (d : ℝ) + 1 / 4) := by
        calc (1 : ℝ) = Real.sqrt ((1 : ℝ) ^ 2) := by norm_num
          _ < Real.sqrt (2 * (d : ℝ) + 1 / 4) := Real.sqrt_lt_sqrt (by norm_num) hsq
      linarith
    have hlt : (1 : ℝ) < (Nat.ceil (Real.sqrt (2 * (d : ℝ) + 1 / 4) + 1 / 2) : ℝ) :=
      lt_of_lt_of_le h1 (Nat.le_ceil _)
    have hnat : 1 < Nat.ceil (Real.sqrt (2 * (d : ℝ) + 1 / 4) + 1 / 2) := by exact_mod_cast hlt
    omega
  change r_pir d 4 = r_pir d 3 + 1 at hev
  omega

/-! ### Theorem 3: Exact Exterior-Square Kernel Dimension `k(k - 3) / 2` for All `k ≥ 4` -/

/-- Disjoint nonempty subsets `U : Fin m → Finset (Fin r)` produce linearly independent wedges
`{indVec (U p.1) ∧ indVec (U p.2) | p : PairIdx m}` in `PairIdx r → ZMod 2`. -/
private lemma linearIndependent_wedge_disjoint {r m : ℕ} (U : Fin m → Finset (Fin r))
    (hdisj : Pairwise (fun a b => Disjoint (U a) (U b)))
    (hne : ∀ a : Fin m, (U a).Nonempty) :
    LinearIndependent (ZMod 2) (fun p : PairIdx m => wedge (indVec (U p.1.1)) (indVec (U p.1.2))) := by
  choose rep hrep using hne
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hrep_ne : rep p.1.1 ≠ rep p.1.2 := fun heq =>
    Finset.disjoint_left.mp (hdisj (ne_of_lt p.2)) (hrep p.1.1) (heq ▸ hrep p.1.2)
  -- Evaluate `hc` at the ordered pair `{rep p.1.1, rep p.1.2}`.
  let q_pair : PairIdx r :=
    if hlt : rep p.1.1 < rep p.1.2 then ⟨(rep p.1.1, rep p.1.2), hlt⟩
    else ⟨(rep p.1.2, rep p.1.1), lt_of_le_of_ne (not_lt.mp hlt) hrep_ne.symm⟩
  have hval := congrFun hc q_pair
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hterm : ∀ p' : PairIdx m,
      wedge (indVec (U p'.1.1)) (indVec (U p'.1.2)) q_pair = if p' = p then 1 else 0 := by
    intro p'
    have hmem : ∀ a b : Fin m, rep a ∈ U b ↔ a = b := by
      intro a b
      constructor
      · intro hm; by_contra hne'
        exact Finset.disjoint_left.mp (hdisj hne') (hrep a) hm
      · rintro rfl; exact hrep a
    have heval_symm : wedge (indVec (U p'.1.1)) (indVec (U p'.1.2)) q_pair =
        indVec (U p'.1.1) (rep p.1.1) * indVec (U p'.1.2) (rep p.1.2) +
        indVec (U p'.1.2) (rep p.1.1) * indVec (U p'.1.1) (rep p.1.2) := by
      dsimp only [q_pair, wedge]
      split_ifs <;> ring
    rw [heval_symm]
    by_cases heq : p' = p
    · subst heq
      have h12 : p'.1.1 ≠ p'.1.2 := ne_of_lt p'.2
      simp [indVec, hmem, h12, h12.symm]
    · rw [if_neg heq]
      have hnot1 : ¬ (p.1.1 = p'.1.1 ∧ p.1.2 = p'.1.2) := by
        rintro ⟨h1, h2⟩; exact heq (Subtype.ext (Prod.ext h1.symm h2.symm))
      have hnot2 : ¬ (p.1.1 = p'.1.2 ∧ p.1.2 = p'.1.1) := by
        rintro ⟨h1, h2⟩
        have := p.2; have := p'.2
        rw [h1, h2] at *
        exact lt_asymm ‹p'.1.2 < p'.1.1› ‹p'.1.1 < p'.1.2›
      simp only [indVec, hmem]
      split_ifs <;> simp_all
  simp_rw [hterm] at hval
  simpa using hval

/-- Helper: `Nat.choose (k - 1) 2 - 1 = k * (k - 3) / 2` for all `k ≥ 4`. -/
lemma choose_pred_two_sub_one {k : ℕ} (hk : 4 ≤ k) :
    Nat.choose (k - 1) 2 - 1 = k * (k - 3) / 2 := by
  rw [Nat.choose_two_right]
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub]
  have h1 : (k - 1) * (k - 2) = k * (k - 3) + 2 := by
    have hk_eq : k = (k - 4) + 4 := by omega
    rw [hk_eq]
    have h1' : (k - 4) + 4 - 1 = (k - 4) + 3 := by omega
    have h2' : (k - 4) + 4 - 2 = (k - 4) + 2 := by omega
    have h3' : (k - 4) + 4 - 3 = (k - 4) + 1 := by omega
    rw [h1', h2', h3']; ring
  rw [h1, Nat.add_div_right _ (by norm_num : 0 < 2), Nat.add_sub_cancel]

/-- The triangle-sum subspace `Z_i ⊆ Λ²(𝔽₂^r)` spanned by all triangles
`t_a ∧ t_b + t_a ∧ t_c + t_b ∧ t_c` for distinct `a, b, c : Fin k`, where `t_a = 1_{T_a}`. -/
def Zsp {s r k : ℕ} (C : NormalizedPirCode s r k) (i : Fin s) :
    Submodule (ZMod 2) (PairIdx r → ZMod 2) :=
  let t : Fin k → (Fin r → ZMod 2) := fun a => indVec (C.T i a)
  Submodule.span (ZMod 2) {v | ∃ a b c : Fin k, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    v = wedge (t a) (t b) + wedge (t a) (t c) + wedge (t b) (t c)}

/-- The kernel subspace `K_i^{(k)} := ker(evalMap C.P) ⊓ Z_i` of Theorem 3. -/
def Ksp {s r k : ℕ} (C : NormalizedPirCode s r k) (i : Fin s) :
    Submodule (ZMod 2) (PairIdx r → ZMod 2) :=
  LinearMap.ker (evalMap C.P) ⊓ Zsp C i

/-- Exact dimension of `Ksp C i = ker(evalMap C.P) ⊓ Z_i` for every `k ≥ 4` and bit `i`. -/
lemma finrank_Ksp {s r k : ℕ} (hk : 4 ≤ k) (C : NormalizedPirCode s r k) (i : Fin s) :
    Module.finrank (ZMod 2) (Ksp C i) = Nat.choose (k - 1) 2 - 1 := by
  by_cases hemp : ∃ a₀ : Fin k, C.T i a₀ = ∅
  · -- Case 1: `T i a₀ = ∅`, and the other `k - 1` parity parts are nonempty.
    rcases hemp with ⟨a₀, ha₀⟩
    have hk_eq : (k - 1) + 1 = k := by omega
    let emb : Fin (k - 1) → Fin k := fun x =>
      ((a₀.cast hk_eq.symm).succAbove x).cast hk_eq
    have hemb_inj : Function.Injective emb := fun x y h => by
      have h1 : (a₀.cast hk_eq.symm).succAbove x = (a₀.cast hk_eq.symm).succAbove y :=
        Fin.ext (by simpa [emb] using congrArg Fin.val h)
      exact Fin.succAbove_right_injective h1
    have hemb_ne : ∀ x : Fin (k - 1), emb x ≠ a₀ := fun x h => by
      have h1 : (a₀.cast hk_eq.symm).succAbove x = a₀.cast hk_eq.symm :=
        Fin.ext (by simpa [emb] using congrArg Fin.val h)
      exact Fin.succAbove_ne (a₀.cast hk_eq.symm) x h1
    have hemb_surj : ∀ a : Fin k, a ≠ a₀ → ∃ x : Fin (k - 1), emb x = a := by
      intro a ha
      have ha' : a.cast hk_eq.symm ≠ a₀.cast hk_eq.symm := fun h =>
        ha (Fin.ext (by simpa using congrArg Fin.val h))
      rcases Fin.exists_succAbove_eq ha' with ⟨x, hx⟩
      refine ⟨x, Fin.ext ?_⟩
      simpa [emb] using congrArg Fin.val hx
    let U : Fin (k - 1) → Finset (Fin r) := fun x => C.T i (emb x)
    have hU_disj : Pairwise (fun x y => Disjoint (U x) (U y)) := fun x y hxy =>
      C.hT_disj i (hemb_inj.ne hxy)
    have hU_ne : ∀ x : Fin (k - 1), (U x).Nonempty := fun x =>
      Finset.nonempty_iff_ne_empty.mpr fun h0 =>
        hemb_ne x (at_most_one_empty_T C i h0 ha₀)
    let t : Fin (k - 1) → (Fin r → ZMod 2) := fun x => indVec (U x)
    let basisVec : PairIdx (k - 1) → (PairIdx r → ZMod 2) := fun p => wedge (t p.1.1) (t p.1.2)
    have hli : LinearIndependent (ZMod 2) basisVec :=
      linearIndependent_wedge_disjoint U hU_disj hU_ne
    let W : Submodule (ZMod 2) (PairIdx r → ZMod 2) := Submodule.span (ZMod 2) (Set.range basisVec)
    -- Show `W = Zsp C i` using `indVec (C.T i a₀) = 0`.
    have ht_a0 : indVec (C.T i a₀) = 0 := by ext j; simp [indVec, ha₀]
    have hW_eq_Zsp : W = Zsp C i := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        apply Submodule.subset_span
        refine ⟨emb p.1.1, emb p.1.2, a₀, hemb_inj.ne (ne_of_lt p.2), hemb_ne p.1.1, hemb_ne p.1.2, ?_⟩
        simp only [basisVec, t, U, ht_a0, wedge_zero_right, add_zero]
      · rw [Zsp, Submodule.span_le]
        have hwedge_mem : ∀ x y : Fin k, wedge (indVec (C.T i x)) (indVec (C.T i y)) ∈ W := by
          intro x y
          by_cases hx : x = a₀
          · subst hx; rw [ht_a0, wedge_zero_left]; exact W.zero_mem
          · by_cases hy : y = a₀
            · subst hy; rw [ht_a0, wedge_zero_right]; exact W.zero_mem
            · by_cases hxy : x = y
              · subst hxy; rw [wedge_self]; exact W.zero_mem
              · rcases hemb_surj x hx with ⟨x', rfl⟩
                rcases hemb_surj y hy with ⟨y', rfl⟩
                have hne' : x' ≠ y' := fun h => hxy (congrArg emb h)
                rcases lt_or_gt_of_ne hne' with hlt | hgt
                · exact Submodule.subset_span ⟨⟨(x', y'), hlt⟩, rfl⟩
                · rw [wedge_symm]; exact Submodule.subset_span ⟨⟨(y', x'), hgt⟩, rfl⟩
        rintro _ ⟨a, b, c, _, _, _, rfl⟩
        exact W.add_mem (W.add_mem (hwedge_mem a b) (hwedge_mem a c)) (hwedge_mem b c)
    -- Every `basisVec p` maps under `evalMap C.P` to `colVec C.A i`.
    have hbasis_eval : ∀ p : PairIdx (k - 1), evalMap C.P (basisVec p) = colVec C.A i := by
      intro p
      have hdisj_t : ∀ j : Fin r, t p.1.1 j * t p.1.2 j = 0 := by
        intro j
        by_cases h1 : j ∈ U p.1.1
        · have h2 : j ∉ U p.1.2 := Finset.disjoint_left.mp (hU_disj (ne_of_lt p.2)) h1
          simp [t, indVec, h1, h2]
        · simp [t, indVec, h1]
      rw [evalMap_wedge_disjoint C.P hdisj_t]
      change (fun ℓ => C.P.mulVec (indVec (C.T i (emb p.1.1))) ℓ *
        C.P.mulVec (indVec (C.T i (emb p.1.2))) ℓ) = colVec C.A i
      rw [C.hrec, C.hrec]
      have ha0_eq : colVec C.A i = indVec (C.S i a₀) := by
        have h0 := C.hrec i a₀
        rw [ht_a0, Matrix.mulVec_zero] at h0
        ext ℓ
        have := congrFun h0 ℓ
        simp only [Pi.zero_apply, Pi.add_apply] at this
        have hself := CharTwo.add_self_eq_zero (indVec (C.S i a₀) ℓ)
        calc colVec C.A i ℓ = (colVec C.A i ℓ + indVec (C.S i a₀) ℓ) + indVec (C.S i a₀) ℓ := by
              rw [add_assoc, hself, add_zero]
          _ = indVec (C.S i a₀) ℓ := by rw [← this, zero_add]
      ext ℓ
      simp only [Pi.add_apply]
      rw [ha0_eq]
      by_cases h0 : ℓ ∈ C.S i a₀
      · have h1 : ℓ ∉ C.S i (emb p.1.1) := Finset.disjoint_left.mp (C.hS_disj i (hemb_ne p.1.1).symm) h0
        have h2 : ℓ ∉ C.S i (emb p.1.2) := Finset.disjoint_left.mp (C.hS_disj i (hemb_ne p.1.2).symm) h0
        simp [indVec, h0, h1, h2]
      · by_cases h1 : ℓ ∈ C.S i (emb p.1.1)
        · have h2 : ℓ ∉ C.S i (emb p.1.2) :=
            Finset.disjoint_left.mp (C.hS_disj i (hemb_inj.ne (ne_of_lt p.2))) h1
          simp [indVec, h0, h1, h2]
        · simp [indVec, h0, h1]
    -- The restriction of `evalMap C.P` to `W` has range `span {colVec C.A i}` (dimension 1).
    let f := (evalMap C.P).domRestrict W
    have hrange : LinearMap.range f = Submodule.span (ZMod 2) {colVec C.A i} := by
      apply le_antisymm
      · rintro _ ⟨⟨v, hvW⟩, rfl⟩
        change evalMap C.P v ∈ Submodule.span (ZMod 2) {colVec C.A i}
        rw [Submodule.mem_span_range_iff_exists_fun] at hvW
        rcases hvW with ⟨c, rfl⟩
        rw [map_sum]
        refine Submodule.sum_mem _ fun p _ => ?_
        rw [map_smul, hbasis_eval p]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        let p0 : PairIdx (k - 1) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
        exact ⟨⟨basisVec p0, Submodule.subset_span ⟨p0, rfl⟩⟩, hbasis_eval p0⟩
    have hrank_f : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
      rw [hrange]
      exact finrank_span_singleton (colVec_ne_zero_of_isUnit_det C.hA i)
    have hdim_W : Module.finrank (ZMod 2) W = Nat.choose (k - 1) 2 := by
      rw [finrank_span_eq_card hli, card_pairIdx]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker f) = Module.finrank (ZMod 2) (Ksp C i) := by
      have heq : LinearMap.ker f ≃ₗ[ZMod 2] ↥(LinearMap.ker (evalMap C.P) ⊓ W) :=
        { toFun := fun ⟨⟨v, hvW⟩, hfv⟩ => ⟨v, hfv, hvW⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ⟨v, hvK, hvW⟩ => ⟨⟨v, hvW⟩, hvK⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [heq.finrank_eq, hW_eq_Zsp]; rfl
    rw [hrank_f, hker_eq, hdim_W] at hrn
    omega
  · -- Case 2: All `k` parity parts `T i a` are nonempty.
    push Not at hemp
    have hU_ne : ∀ a : Fin k, (C.T i a).Nonempty := hemp
    let t : Fin k → (Fin r → ZMod 2) := fun a => indVec (C.T i a)
    let basisVec : PairIdx k → (PairIdx r → ZMod 2) := fun p => wedge (t p.1.1) (t p.1.2)
    have hli : LinearIndependent (ZMod 2) basisVec :=
      linearIndependent_wedge_disjoint (C.T i) (C.hT_disj i) hU_ne
    -- Fundamental triangles `Δ p = t_0 ∧ t_{p.1+1} + t_0 ∧ t_{p.2+1} + t_{p.1+1} ∧ t_{p.2+1}`
    -- indexed by `p : PairIdx (k - 1)`.
    let tri : PairIdx (k - 1) → (PairIdx r → ZMod 2) := fun p =>
      let a : Fin k := ⟨p.1.1.val + 1, by omega⟩
      let b : Fin k := ⟨p.1.2.val + 1, by omega⟩
      wedge (t ⟨0, by omega⟩) (t a) + wedge (t ⟨0, by omega⟩) (t b) + wedge (t a) (t b)
    -- Each triangle evaluates to `colVec C.A i` under `evalMap C.P`.
    have htri_eval : ∀ p : PairIdx (k - 1), evalMap C.P (tri p) = colVec C.A i := by
      intro p
      let a0 : Fin k := ⟨0, by omega⟩
      let a1 : Fin k := ⟨p.1.1.val + 1, by omega⟩
      let a2 : Fin k := ⟨p.1.2.val + 1, by omega⟩
      have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
      have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
      have h12 : a1 ≠ a2 := by
        intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this
        exact ne_of_lt p.2 (Fin.ext (by omega))
      have hdisj_t : ∀ x y : Fin k, x ≠ y → ∀ j : Fin r, t x j * t y j = 0 := by
        intro x y hxy j
        by_cases h1 : j ∈ C.T i x
        · have h2 : j ∉ C.T i y := Finset.disjoint_left.mp (C.hT_disj i hxy) h1
          simp [t, indVec, h1, h2]
        · simp [t, indVec, h1]
      have htri_eval_eq : evalMap C.P (tri p) =
          evalMap C.P (wedge (t a0) (t a1)) + evalMap C.P (wedge (t a0) (t a2)) +
          evalMap C.P (wedge (t a1) (t a2)) := by
        simp only [tri, map_add, a0, a1, a2]
      rw [htri_eval_eq, evalMap_wedge_disjoint C.P (hdisj_t a0 a1 h01),
          evalMap_wedge_disjoint C.P (hdisj_t a0 a2 h02),
          evalMap_wedge_disjoint C.P (hdisj_t a1 a2 h12)]
      simp only [t, C.hrec]
      ext ℓ
      simp only [Pi.add_apply]
      have ha_cases : colVec C.A i ℓ = 0 ∨ colVec C.A i ℓ = 1 :=
        (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (colVec C.A i ℓ)
      have h111 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      by_cases h0 : ℓ ∈ C.S i a0
      · have h1 : ℓ ∉ C.S i a1 := Finset.disjoint_left.mp (C.hS_disj i h01) h0
        have h2 : ℓ ∉ C.S i a2 := Finset.disjoint_left.mp (C.hS_disj i h02) h0
        rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h, h11, h111]
      · by_cases h1 : ℓ ∈ C.S i a1
        · have h2 : ℓ ∉ C.S i a2 := Finset.disjoint_left.mp (C.hS_disj i h12) h1
          rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h, h11, h111]
        · by_cases h2 : ℓ ∈ C.S i a2
          · rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h, h11, h111]
          · rcases ha_cases with h | h <;> simp [indVec, h0, h1, h2, h, h11, h111]
    -- The `Nat.choose (k - 1) 2` triangles `tri p` are linearly independent!
    have htri_li : LinearIndependent (ZMod 2) tri := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- Express `∑ p, c p • tri p` in the basis `basisVec`.
      let liftPair : PairIdx (k - 1) → PairIdx k := fun p =>
        ⟨(⟨p.1.1.val + 1, by omega⟩, ⟨p.1.2.val + 1, by omega⟩), by
          have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩
      have hlift_inj : Function.Injective liftPair := by
        intro p₁ p₂ h
        have h1 := congrArg (fun q : PairIdx k => q.1.1.val) h
        have h2 := congrArg (fun q : PairIdx k => q.1.2.val) h
        dsimp [liftPair] at h1 h2
        exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      -- For each `q : PairIdx k`, compute its coefficient in `∑ p, c p • tri p`.
      let coeff : PairIdx k → ZMod 2 := fun q =>
        if h0 : q.1.1.val = 0 then
          ∑ p : PairIdx (k - 1),
            if p.1.1.val + 1 = q.1.2.val ∨ p.1.2.val + 1 = q.1.2.val then c p else 0
        else
          c ⟨(⟨q.1.1.val - 1, by have := q.1.1.isLt; omega⟩,
              ⟨q.1.2.val - 1, by have := q.1.2.isLt; omega⟩), by
            have hlt := q.2; simp only [Fin.lt_def] at hlt ⊢; omega⟩
      have hrew : ∑ p : PairIdx (k - 1), c p • tri p = ∑ q : PairIdx k, coeff q • basisVec q := by
        have htri_eq : ∀ p : PairIdx (k - 1),
            tri p = basisVec ⟨(⟨0, by omega⟩, ⟨p.1.1.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩ +
                    basisVec ⟨(⟨0, by omega⟩, ⟨p.1.2.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩ +
                    basisVec (liftPair p) := fun p => rfl
        simp_rw [htri_eq, smul_add, Finset.sum_add_distrib]
        -- Split `∑ q : PairIdx k` into `q.1.1.val = 0` and `q.1.1.val ≠ 0`.
        have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (PairIdx k)))
          (p := fun q => q.1.1.val = 0) (f := fun q => coeff q • basisVec q)
        rw [← hsplit]
        congr 1
        · -- `q.1.1.val = 0` part
          have hsum1 : ∑ q ∈ Finset.univ.filter (fun q : PairIdx k => q.1.1.val = 0),
              coeff q • basisVec q =
              ∑ p : PairIdx (k - 1), c p •
                (basisVec ⟨(⟨0, by omega⟩, ⟨p.1.1.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩ +
                 basisVec ⟨(⟨0, by omega⟩, ⟨p.1.2.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩) := by
            calc ∑ q ∈ Finset.univ.filter (fun q : PairIdx k => q.1.1.val = 0), coeff q • basisVec q
                = ∑ q ∈ Finset.univ.filter (fun q : PairIdx k => q.1.1.val = 0),
                    ∑ p : PairIdx (k - 1),
                      (if p.1.1.val + 1 = q.1.2.val ∨ p.1.2.val + 1 = q.1.2.val then c p else 0) • basisVec q := by
                  refine Finset.sum_congr rfl fun q hq => ?_
                  have h0 : q.1.1.val = 0 := (Finset.mem_filter.mp hq).2
                  simp only [coeff, h0, ↓reduceDIte, Finset.sum_smul]
              _ = ∑ p : PairIdx (k - 1),
                    ∑ q ∈ Finset.univ.filter (fun q : PairIdx k => q.1.1.val = 0),
                      (if p.1.1.val + 1 = q.1.2.val ∨ p.1.2.val + 1 = q.1.2.val then c p else 0) • basisVec q :=
                  Finset.sum_comm
              _ = ∑ p : PairIdx (k - 1), c p •
                    (basisVec ⟨(⟨0, by omega⟩, ⟨p.1.1.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩ +
                     basisVec ⟨(⟨0, by omega⟩, ⟨p.1.2.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  let q1 : PairIdx k := ⟨(⟨0, by omega⟩, ⟨p.1.1.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩
                  let q2 : PairIdx k := ⟨(⟨0, by omega⟩, ⟨p.1.2.val + 1, by omega⟩), by simp only [Fin.lt_def]; omega⟩
                  have hq12 : q1 ≠ q2 := by
                    intro h; have := congrArg (fun q : PairIdx k => q.1.2.val) h
                    dsimp [q1, q2] at this
                    exact ne_of_lt p.2 (Fin.ext (by omega))
                  rw [← Finset.sum_subset (s₁ := {q1, q2}) (by
                      intro q hq
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl <;> simp [q1, q2]) (by
                      intro q hq hnot
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                      have hne1 : p.1.1.val + 1 ≠ q.1.2.val := fun heq =>
                        hnot.1 (Subtype.ext (Prod.ext (Fin.ext hq) (Fin.ext heq.symm)))
                      have hne2 : p.1.2.val + 1 ≠ q.1.2.val := fun heq =>
                        hnot.2 (Subtype.ext (Prod.ext (Fin.ext hq) (Fin.ext heq.symm)))
                      simp [hne1, hne2])]
                  rw [Finset.sum_pair hq12]
                  simp [q1, q2, smul_add]
          rw [hsum1]
          simp_rw [smul_add, Finset.sum_add_distrib]
        · -- `q.1.1.val ≠ 0` part
          refine Finset.sum_bij (fun p _ => liftPair p) ?_ ?_ ?_ ?_
          · intro p _
            simp [liftPair]
          · intro p₁ _ p₂ _ h; exact hlift_inj h
          · intro q hq
            have hne0 : q.1.1.val ≠ 0 := (Finset.mem_filter.mp hq).2
            have hlt := q.2
            have hq1lt := q.1.1.isLt
            have hq2lt := q.1.2.isLt
            let p : PairIdx (k - 1) :=
              ⟨(⟨q.1.1.val - 1, by omega⟩, ⟨q.1.2.val - 1, by omega⟩), by
                simp only [Fin.lt_def] at hlt ⊢; omega⟩
            refine ⟨p, Finset.mem_univ _, ?_⟩
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [liftPair, p] <;> omega
          · intro p _
            have hne0 : (liftPair p).1.1.val ≠ 0 := by simp [liftPair]
            simp only [coeff, hne0, ↓reduceDIte]
            have hpeq : (⟨(⟨(liftPair p).1.1.val - 1, by have := (liftPair p).1.1.isLt; omega⟩,
                ⟨(liftPair p).1.2.val - 1, by have := (liftPair p).1.2.isLt; omega⟩), by
                have hlt := (liftPair p).2; simp only [Fin.lt_def] at hlt ⊢; omega⟩ : PairIdx (k - 1)) = p := by
              apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [liftPair]
            rw [hpeq]
      rw [hrew] at hc
      have hzero := (Fintype.linearIndependent_iff.mp hli) coeff hc
      intro p
      have hp := hzero (liftPair p)
      have hne0 : (liftPair p).1.1.val ≠ 0 := by simp [liftPair]
      simp only [coeff, hne0, ↓reduceDIte] at hp
      have hpeq : (⟨(⟨(liftPair p).1.1.val - 1, by have := (liftPair p).1.1.isLt; omega⟩,
          ⟨(liftPair p).1.2.val - 1, by have := (liftPair p).1.2.isLt; omega⟩), by
          have hlt := (liftPair p).2; simp only [Fin.lt_def] at hlt ⊢; omega⟩ : PairIdx (k - 1)) = p := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [liftPair]
      rwa [hpeq] at hp
    -- Define `Z := span (range tri)` and show `Z = Zsp C i`.
    let Z : Submodule (ZMod 2) (PairIdx r → ZMod 2) := Submodule.span (ZMod 2) (Set.range tri)
    have hZ_eq_Zsp : Z = Zsp C i := by
      let a0 : Fin k := ⟨0, by omega⟩
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        apply Submodule.subset_span
        let a1 : Fin k := ⟨p.1.1.val + 1, by omega⟩
        let a2 : Fin k := ⟨p.1.2.val + 1, by omega⟩
        refine ⟨a0, a1, a2, by simp [a0, a1, Fin.ext_iff], by simp [a0, a2, Fin.ext_iff], ?_, rfl⟩
        intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this
        exact ne_of_lt p.2 (Fin.ext (by omega))
      · rw [Zsp, Submodule.span_le]
        have htri0_mem : ∀ x y : Fin k, x ≠ a0 → y ≠ a0 → x ≠ y →
            wedge (t a0) (t x) + wedge (t a0) (t y) + wedge (t x) (t y) ∈ Z := by
          intro x y hx0 hy0 hxy
          have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (Fin.ext h)
          have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 (Fin.ext h)
          let x' : Fin (k - 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
          let y' : Fin (k - 1) := ⟨y.val - 1, by have := y.isLt; omega⟩
          have hx_eq : (⟨x'.val + 1, by omega⟩ : Fin k) = x := Fin.ext (by dsimp [x']; omega)
          have hy_eq : (⟨y'.val + 1, by omega⟩ : Fin k) = y := Fin.ext (by dsimp [y']; omega)
          have hxy' : x' ≠ y' := fun h => hxy (Fin.ext (by have := congrArg Fin.val h; dsimp [x', y'] at this; omega))
          rcases lt_or_gt_of_ne hxy' with hlt | hgt
          · have hmem : tri ⟨(x', y'), hlt⟩ ∈ Z := Submodule.subset_span ⟨⟨(x', y'), hlt⟩, rfl⟩
            simpa [tri, hx_eq, hy_eq, a0] using hmem
          · have hmem : tri ⟨(y', x'), hgt⟩ ∈ Z := Submodule.subset_span ⟨⟨(y', x'), hgt⟩, rfl⟩
            have heq : wedge (t a0) (t x) + wedge (t a0) (t y) + wedge (t x) (t y) =
                tri ⟨(y', x'), hgt⟩ := by
              simp only [tri, hx_eq, hy_eq, a0]
              rw [wedge_symm (t x) (t y), add_comm (wedge (t ⟨0, by omega⟩) (t x))]
            rw [heq]; exact hmem
        rintro _ ⟨a, b, c, hab, hac, hbc, rfl⟩
        change wedge (t a) (t b) + wedge (t a) (t c) + wedge (t b) (t c) ∈ Z
        by_cases ha : a = a0
        · subst ha; exact htri0_mem b c hab.symm hac.symm hbc
        · by_cases hb : b = a0
          · subst hb
            have heq : wedge (t a) (t a0) + wedge (t a) (t c) + wedge (t a0) (t c) =
                wedge (t a0) (t a) + wedge (t a0) (t c) + wedge (t a) (t c) := by
              rw [wedge_symm (t a) (t a0)]; abel
            rw [heq]; exact htri0_mem a c ha hbc.symm hac
          · by_cases hc : c = a0
            · subst hc
              have heq : wedge (t a) (t b) + wedge (t a) (t a0) + wedge (t b) (t a0) =
                  wedge (t a0) (t a) + wedge (t a0) (t b) + wedge (t a) (t b) := by
                rw [wedge_symm (t a) (t a0), wedge_symm (t b) (t a0)]; abel
              rw [heq]; exact htri0_mem a b ha hb hab
            · have heq : wedge (t a) (t b) + wedge (t a) (t c) + wedge (t b) (t c) =
                  (wedge (t a0) (t a) + wedge (t a0) (t b) + wedge (t a) (t b)) +
                  (wedge (t a0) (t a) + wedge (t a0) (t c) + wedge (t a) (t c)) +
                  (wedge (t a0) (t b) + wedge (t a0) (t c) + wedge (t b) (t c)) := by
                ext p
                simp only [Pi.add_apply]
                have h2 : (2 : ZMod 2) = 0 := by decide
                ring_nf
                simp [h2]
              rw [heq]
              exact Z.add_mem (Z.add_mem (htri0_mem a b ha hb hab) (htri0_mem a c ha hc hac))
                (htri0_mem b c hb hc hbc)
    let f := (evalMap C.P).domRestrict Z
    have hrange : LinearMap.range f = Submodule.span (ZMod 2) {colVec C.A i} := by
      apply le_antisymm
      · rintro _ ⟨⟨v, hvZ⟩, rfl⟩
        change evalMap C.P v ∈ Submodule.span (ZMod 2) {colVec C.A i}
        rw [Submodule.mem_span_range_iff_exists_fun] at hvZ
        rcases hvZ with ⟨c, rfl⟩
        rw [map_sum]
        refine Submodule.sum_mem _ fun p _ => ?_
        rw [map_smul, htri_eval p]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        let p0 : PairIdx (k - 1) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
        exact ⟨⟨tri p0, Submodule.subset_span ⟨p0, rfl⟩⟩, htri_eval p0⟩
    have hrank_f : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
      rw [hrange]
      exact finrank_span_singleton (colVec_ne_zero_of_isUnit_det C.hA i)
    have hdim_Z : Module.finrank (ZMod 2) Z = Nat.choose (k - 1) 2 := by
      rw [finrank_span_eq_card htri_li, card_pairIdx]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker f) = Module.finrank (ZMod 2) (Ksp C i) := by
      have heq : LinearMap.ker f ≃ₗ[ZMod 2] ↥(LinearMap.ker (evalMap C.P) ⊓ Z) :=
        { toFun := fun ⟨⟨v, hvZ⟩, hfv⟩ => ⟨v, hfv, hvZ⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ⟨v, hvK, hvZ⟩ => ⟨⟨v, hvZ⟩, hvK⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [heq.finrank_eq, hZ_eq_Zsp]; rfl
    rw [hrank_f, hker_eq, hdim_Z] at hrn
    omega

/-- Theorem 3 (`thm:kernel-dim`, exact subspaces `Ksp C i = ker(evalMap C.P) ⊓ Z_i`):
In any (possibly non-systematic) binary `k`-server PIR code with `k ≥ 4`, normalized as
`C : NormalizedPirCode s r k`:
1. `evalMap C.P` is surjective.
2. For every message bit `i : Fin s`, `Module.finrank (ZMod 2) (Ksp C i) = k * (k - 3) / 2`.
3. `s + Module.finrank (ZMod 2) ↥(⨆ i, Ksp C i) ≤ Nat.choose r 2`. -/
theorem theorem3_exact_kernel_dim {s r k : ℕ} (hk : 4 ≤ k) (C : NormalizedPirCode s r k) :
    Function.Surjective (evalMap C.P) ∧
    (∀ i, Module.finrank (ZMod 2) (Ksp C i) = k * (k - 3) / 2) ∧
    s + Module.finrank (ZMod 2) ↥(⨆ i : Fin s, Ksp C i) ≤ Nat.choose r 2 := by
  have hsurj : Function.Surjective (evalMap C.P) := evalMap_surjective (by omega) C
  have hdim : ∀ i, Module.finrank (ZMod 2) (Ksp C i) = k * (k - 3) / 2 := fun i =>
    (finrank_Ksp hk C i).trans (choose_pred_two_sub_one hk)
  have hsup_le : (⨆ i : Fin s, Ksp C i) ≤ LinearMap.ker (evalMap C.P) :=
    iSup_le fun _ => inf_le_left
  have hdim_le : Module.finrank (ZMod 2) ↥(⨆ i : Fin s, Ksp C i) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (evalMap C.P)) := Submodule.finrank_mono hsup_le
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalMap C.P)
  have hrange_top : LinearMap.range (evalMap C.P) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange_top, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_pairIdx] at hrn
  exact ⟨hsurj, hdim, by omega⟩

/-- Specialization of Theorem 3 to `k = 5` for the exact subspaces `Ksp C i`:
`Module.finrank (ZMod 2) (Ksp C i) = 5` for every bit `i`. -/
theorem theorem3_k5_exact_dim_five {s r : ℕ} (C : NormalizedPirCode s r 5) :
    (∀ i, Module.finrank (ZMod 2) (Ksp C i) = 5) ∧
    s + Module.finrank (ZMod 2) ↥(⨆ i : Fin s, Ksp C i) ≤ Nat.choose r 2 := by
  rcases theorem3_exact_kernel_dim (k := 5) (by omega) C with ⟨_, hdim, hsum⟩
  exact ⟨hdim, hsum⟩

/-- Theorem 3 (`thm:kernel-dim`, existential consequence): kept for backward compatibility. -/
theorem theorem3_exterior_square_kernel {s r k : ℕ} (hk : 4 ≤ k) (C : NormalizedPirCode s r k) :
    Function.Surjective (evalMap C.P) ∧
    ∃ K : Fin s → Submodule (ZMod 2) (PairIdx r → ZMod 2),
      (∀ i, K i ≤ LinearMap.ker (evalMap C.P)) ∧
      (∀ i, Module.finrank (ZMod 2) (K i) = Nat.choose (k - 1) 2 - 1 ∧
            Module.finrank (ZMod 2) (K i) = k * (k - 3) / 2) ∧
      s + Module.finrank (ZMod 2) ↥(⨆ i : Fin s, K i) ≤ Nat.choose r 2 := by
  rcases theorem3_exact_kernel_dim hk C with ⟨hsurj, hdim, hsum⟩
  exact ⟨hsurj, Ksp C, fun _ => inf_le_left, fun i => ⟨finrank_Ksp hk C i, hdim i⟩, hsum⟩

/-- Specialization of Theorem 3 to `k = 5`: `dim K_i^{(5)} = 5` for every bit `i`. -/
theorem theorem3_k5_dim_five {s r : ℕ} (C : NormalizedPirCode s r 5) :
    ∃ K : Fin s → Submodule (ZMod 2) (PairIdx r → ZMod 2),
      (∀ i, K i ≤ LinearMap.ker (evalMap C.P)) ∧
      (∀ i, Module.finrank (ZMod 2) (K i) = 5) ∧
      s + Module.finrank (ZMod 2) ↥(⨆ i : Fin s, K i) ≤ Nat.choose r 2 := by
  rcases theorem3_exterior_square_kernel (k := 5) (by omega) C with ⟨_, K, hle, hdim, hsum⟩
  exact ⟨K, hle, fun i => (hdim i).2, hsum⟩

end InfoTheory.PaperProofs.LiftedAffinePirCodes
