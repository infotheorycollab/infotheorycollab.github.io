import Mathlib

/-!
# Core Definitions and Basic Properties for MRD Agreement Process

Defines rank-metric MRD codes, Grassmannians, the labelled agreement process `X`,
its Poisson comparison process `Y`, total variation distance, list size, and
establishes the fundamental `k`-subspace restriction bijectivity of MRD codes.
-/

namespace InfoTheory.PaperProofs.MrdAgreementProcess

open scoped BigOperators
open Classical

/-- Linear maps from `F^n` to `F^m` (representing `m × n` matrices over `F`). -/
abbrev LinMap (F : Type*) [Semiring F] (n m : ℕ) := (Fin n → F) →ₗ[F] (Fin m → F)

/-- Fintype instance for linear maps between finite modules. -/
noncomputable instance instFintypeLinearMap {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Fintype M] [Fintype N] : Fintype (M →ₗ[R] N) :=
  Fintype.ofInjective (DFunLike.coe : (M →ₗ[R] N) → (M → N)) DFunLike.coe_injective

/-- Rank of a linear map `A : F^n →ₗ F^m`. -/
noncomputable def mapRank {F : Type*} [Field F] {n m : ℕ} (A : LinMap F n m) : ℕ :=
  Module.finrank F (LinearMap.range A)

/-- An MRD code `C ⊆ Hom(F^n, F^m)` of size `Q^k` (`Q = |F|^m`) and minimum rank distance
`n - k + 1`. The code `C` may be nonlinear. -/
def IsMRDCode {F : Type*} [Field F] [Fintype F] {n m : ℕ} (k : ℕ)
    (C : Finset (LinMap F n m)) : Prop :=
  C.card = (Fintype.card F ^ m) ^ k ∧
  ∀ B₁ ∈ C, ∀ B₂ ∈ C, B₁ ≠ B₂ → n - k + 1 ≤ mapRank (B₁ - B₂)

/-- Distance from a received matrix `A` to a nonempty code `C`. -/
noncomputable def distToCode {F : Type*} [Field F] {n m : ℕ}
    (C : Finset (LinMap F n m)) (hC : C.Nonempty) (A : LinMap F n m) : ℕ :=
  (C.image (fun B => mapRank (A - B))).min' (hC.image _)

/-- Covering radius `ρ(C) = max_A d(A, C)` of a nonempty code `C`. -/
noncomputable def coveringRadius {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    (C : Finset (LinMap F n m)) (hC : C.Nonempty) : ℕ :=
  (Finset.univ.image (distToCode C hC)).max' (Finset.univ_nonempty.image _)

/-- Deep-hole fraction `p_C = Pr(d(A, C) = n - k)` for uniform `A ∈ Hom(F^n, F^m)`. -/
noncomputable def deepHoleFrac {F : Type*} [Field F] [Fintype F] {n m : ℕ} (k : ℕ)
    (C : Finset (LinMap F n m)) (hC : C.Nonempty) : ℝ :=
  ((Finset.univ.filter (fun A : LinMap F n m => distToCode C hC A = n - k)).card : ℝ) /
    (Fintype.card (LinMap F n m) : ℝ)

/-- Grassmannian of `t`-dimensional subspaces of `F^n`. -/
abbrev Grassmannian (F : Type*) [Field F] (n t : ℕ) :=
  { U : Submodule F (Fin n → F) // Module.finrank F U = t }

noncomputable instance instFintypeSubmoduleFin {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Fintype (Submodule F (Fin n → F)) :=
  Fintype.ofInjective (fun U : Submodule F (Fin n → F) => (U : Set (Fin n → F)))
    SetLike.coe_injective

noncomputable instance instFintypeGrassmannian {F : Type*} [Field F] [Fintype F] (n t : ℕ) :
    Fintype (Grassmannian F n t) :=
  Subtype.fintype _

/-- Index set `I = G × C` of `(t-subspace, codeword)` pairs. -/
abbrev PairIndex {F : Type*} [Field F] {n m : ℕ} (t : ℕ) (C : Finset (LinMap F n m)) :=
  Grassmannian F n t × { B : LinMap F n m // B ∈ C }

/-- The labelled agreement counting measure `X(A)` on `I = G × C`:
`X(A)(U, B) = 1` if `A|_U = B|_U`, else `0`. -/
noncomputable def agreementProcess {F : Type*} [Field F] {n m t : ℕ}
    (C : Finset (LinMap F n m)) (A : LinMap F n m) : PairIndex t C → ℕ :=
  fun ⟨U, B⟩ => if A.domRestrict U.1 = B.1.domRestrict U.1 then 1 else 0

/-- Law of the labelled agreement process `X` for uniform `A ∈ Hom(F^n, F^m)`. -/
noncomputable def lawX {F : Type*} [Field F] [Fintype F] {n m t : ℕ}
    (C : Finset (LinMap F n m)) (x : PairIndex t C → ℕ) : ℝ :=
  ((Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x)).card : ℝ) /
    (Fintype.card (LinMap F n m) : ℝ)

/-- Mean agreement count `λ = |G| / Q`, where `Q = |F|^m`. -/
noncomputable def lambdaParam (F : Type*) [Field F] [Fintype F] (n m t : ℕ) : ℝ :=
  (Fintype.card (Grassmannian F n t) : ℝ) / ((Fintype.card F : ℝ) ^ m)

/-- Product of independent `Pois(rate)` coordinates on a finite index set `I`. -/
noncomputable def poissonProb {I : Type*} [Fintype I] (rate : ℝ) (x : I → ℕ) : ℝ :=
  ∏ i : I, Real.exp (-rate) * rate ^ (x i) / (Nat.factorial (x i) : ℝ)

/-- Law of the Poisson comparison process `Y` with coordinate rate `Q^{-t}`. -/
noncomputable def lawY {F : Type*} [Field F] [Fintype F] {n m t : ℕ}
    (C : Finset (LinMap F n m)) : (PairIndex t C → ℕ) → ℝ :=
  poissonProb ((((Fintype.card F : ℝ) ^ m)⁻¹) ^ t)

/-- Total variation distance `d_TV(p, q) = (1/2) ∑_x |p(x) - q(x)|`. -/
noncomputable def tvDist {α : Type*} (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : α, |p x - q x|

/-- List size `L(A) = |{B ∈ C : rank(A - B) ≤ n - t}|`. -/
noncomputable def listSize {F : Type*} [Field F] {n m : ℕ} (t : ℕ)
    (C : Finset (LinMap F n m)) (A : LinMap F n m) : ℕ :=
  (C.filter (fun B => mapRank (A - B) ≤ n - t)).card

/-- Law of the scalar list size `L(A)` for uniform `A`. -/
noncomputable def lawListSize {F : Type*} [Field F] [Fintype F] {n m : ℕ} (t : ℕ)
    (C : Finset (LinMap F n m)) (j : ℕ) : ℝ :=
  ((Finset.univ.filter (fun A : LinMap F n m => listSize t C A = j)).card : ℝ) /
    (Fintype.card (LinMap F n m) : ℝ)

/-- Scalar Poisson probability mass function `Pois(λ)`. -/
noncomputable def poissonScalar (lam : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ j / (Nat.factorial j : ℝ)

/-- Relative error bound `η_R = 3 (4/5)^R + (3R + 128 R^2) (3/8)^R`. -/
noncomputable def etaR (R : ℕ) : ℝ :=
  3 * (4 / 5 : ℝ) ^ R + (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (3 / 8 : ℝ) ^ R

/-- Lemma 2 excess bound `δ_s = 2 λ q^{-n/2} + 4 s^2 q^{4 - n/2}`. -/
noncomputable def deltaS (F : Type*) [Field F] [Fintype F] (n m t s : ℕ) : ℝ :=
  2 * lambdaParam F n m t * (Fintype.card F : ℝ) ^ (-(n : ℝ) / 2) +
    4 * (s : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2)

section BasicMRD

variable {F : Type*} [Field F] {n m k : ℕ}

/-- Every subspace `W` of dimension `≥ d` contains a `d`-dimensional subspace. -/
lemma exists_submodule_le_finrank_eq {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W : Submodule F V) (d : ℕ) (hd : d ≤ Module.finrank F W) :
    ∃ U ≤ W, Module.finrank F U = d := by
  let b := Module.finBasis F W
  let v : Fin d → V := fun i => (b ⟨i.1, lt_of_lt_of_le i.2 hd⟩ : V)
  refine ⟨Submodule.span F (Set.range v), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact (b ⟨i.1, lt_of_lt_of_le i.2 hd⟩).2
  · have hli : LinearIndependent F v := by
      have hliW : LinearIndependent F (fun i : Fin d => b ⟨i.1, lt_of_lt_of_le i.2 hd⟩) :=
        b.linearIndependent.comp (fun i : Fin d => ⟨i.1, lt_of_lt_of_le i.2 hd⟩)
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
      exact LinearIndependent.map' hliW W.subtype (Submodule.ker_subtype W)
    rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma card_linMap [Fintype F] (n m : ℕ) :
    Fintype.card (LinMap F n m) = (Fintype.card F ^ m) ^ n := by
  let e : (Fin n → Fin m → F) ≃ₗ[F] LinMap F n m := (Pi.basisFun F (Fin n)).constr F
  rw [← Fintype.card_congr e.toEquiv]
  simp

lemma card_linearMap_submodule [Fintype F] (U : Submodule F (Fin n → F)) (m : ℕ) :
    Fintype.card (U →ₗ[F] (Fin m → F)) = (Fintype.card F ^ m) ^ (Module.finrank F U) := by
  let b := Module.finBasis F U
  let e : (Fin (Module.finrank F U) → Fin m → F) ≃ₗ[F] (U →ₗ[F] (Fin m → F)) := b.constr F
  rw [← Fintype.card_congr e.toEquiv]
  simp

lemma mrd_nonempty [Fintype F] {C : Finset (LinMap F n m)} (hC : IsMRDCode k C) : C.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have h1 := hC.1
  rw [h, Finset.card_empty] at h1
  have hpos : 0 < (Fintype.card F ^ m) ^ k :=
    pow_pos (pow_pos Fintype.card_pos m) k
  omega

/-- Rank-nullity for `LinMap F n m`: `rank A + finrank (ker A) = n`. -/
lemma mapRank_add_finrank_ker (A : LinMap F n m) :
    mapRank A + Module.finrank F (LinearMap.ker A) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker A
  simpa [mapRank, Module.finrank_fin_fun] using h

/-- Two maps agree on a subspace `U` iff `U ≤ ker (A - B)`. -/
lemma domRestrict_eq_iff_le_ker {A B : LinMap F n m} {U : Submodule F (Fin n → F)} :
    A.domRestrict U = B.domRestrict U ↔ U ≤ LinearMap.ker (A - B) := by
  constructor
  · intro h v hv
    have h1 : A v = B v := LinearMap.congr_fun h ⟨v, hv⟩
    simp [LinearMap.mem_ker, h1]
  · intro h
    ext ⟨v, hv⟩ i
    have h1 : A v = B v := sub_eq_zero.mp (LinearMap.mem_ker.mp (h hv))
    exact congrFun h1 i

/-- If `A` and `B` agree on a subspace of dimension `d`, then `rank(A - B) ≤ n - d`. -/
lemma mapRank_sub_le_of_domRestrict_eq {A B : LinMap F n m} {U : Submodule F (Fin n → F)}
    (h : A.domRestrict U = B.domRestrict U) :
    mapRank (A - B) ≤ n - Module.finrank F U := by
  have hle : U ≤ LinearMap.ker (A - B) := domRestrict_eq_iff_le_ker.mp h
  have hdim : Module.finrank F U ≤ Module.finrank F (LinearMap.ker (A - B)) :=
    Submodule.finrank_mono hle
  have hrn := mapRank_add_finrank_ker (A - B)
  omega

/-- Restriction of an MRD code to any `k`-dimensional subspace `U` is injective. -/
lemma mrd_restrict_injOn [Fintype F] {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    {U : Submodule F (Fin n → F)} (hU : Module.finrank F U = k) :
    Set.InjOn (fun B : LinMap F n m => B.domRestrict U) (C : Set (LinMap F n m)) := by
  intro B₁ hB₁ B₂ hB₂ heq
  by_contra hne
  have hdist := hC.2 B₁ hB₁ B₂ hB₂ hne
  have hle := mapRank_sub_le_of_domRestrict_eq heq
  rw [hU] at hle
  omega

/-- Restriction of an MRD code to any `k`-dimensional subspace `U` is bijective onto `U →ₗ F^m`. -/
lemma mrd_restrict_bijective [Fintype F] {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    {U : Submodule F (Fin n → F)} (hU : Module.finrank F U = k) :
    Function.Bijective (fun B : { B : LinMap F n m // B ∈ C } => B.1.domRestrict U) := by
  have hinj : Function.Injective (fun B : { B : LinMap F n m // B ∈ C } => B.1.domRestrict U) := by
    intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq
    exact Subtype.ext (mrd_restrict_injOn hC hU hB₁ hB₂ heq)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [Fintype.card_coe, hC.1, card_linearMap_submodule, hU]

/-- For any subspace `U` of dimension `j ≤ k` and any linear map `f : U →ₗ F^m`,
the number of codewords `B ∈ C` with `B|_U = f` is `Q^{k - j}`. -/
lemma mrd_card_extensions [Fintype F] {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    (hk : k ≤ n) {U : Submodule F (Fin n → F)} {j : ℕ} (hU : Module.finrank F U = j)
    (hjk : j ≤ k) (f : U →ₗ[F] (Fin m → F)) :
    (C.filter (fun B => B.domRestrict U = f)).card = (Fintype.card F ^ m) ^ (k - j) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl U
  have hdimK : Module.finrank F K = n - j := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hK
    rw [Module.finrank_fin_fun, hU] at h1
    omega
  have hkj : k - j ≤ Module.finrank F K := by omega
  obtain ⟨K₀, hK₀le, hK₀dim⟩ := exists_submodule_le_finrank_eq K (k - j) hkj
  let W : Submodule F (Fin n → F) := U ⊔ K₀
  have hdisj : Disjoint U K₀ := hK.disjoint.mono_right hK₀le
  have hWdim : Module.finrank F W = k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U K₀
    rw [hdisj.eq_bot, finrank_bot, add_zero, hU, hK₀dim] at h1
    change Module.finrank F ↥(U ⊔ K₀) = k
    omega
  have hbij := mrd_restrict_bijective hC hWdim
  let eC : { B : LinMap F n m // B ∈ C } ≃ (W →ₗ[F] (Fin m → F)) := Equiv.ofBijective _ hbij
  let inclU : U →ₗ[F] W := Submodule.inclusion le_sup_left
  let inclK : K₀ →ₗ[F] W := Submodule.inclusion le_sup_right
  have hcard1 : (C.filter (fun B => B.domRestrict U = f)).card =
      Fintype.card { g : W →ₗ[F] (Fin m → F) // g.comp inclU = f } := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (fun ⟨B, hB⟩ => ⟨eC ⟨B, (Finset.mem_filter.mp hB).1⟩, by
        ext ⟨u, hu⟩ i
        have hf := (Finset.mem_filter.mp hB).2
        have h1 := LinearMap.congr_fun hf ⟨u, hu⟩
        simpa [eC, inclU] using congrFun h1 i⟩)
      ⟨?_, ?_⟩
    · intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ h
      have h' : eC ⟨B₁, (Finset.mem_filter.mp hB₁).1⟩ = eC ⟨B₂, (Finset.mem_filter.mp hB₂).1⟩ :=
        congrArg Subtype.val h
      have h'' := eC.injective h'
      have hBeq : B₁ = B₂ := congrArg (fun x : { B : LinMap F n m // B ∈ C } => x.1) h''
      exact Subtype.ext hBeq
    · intro ⟨g, hg⟩
      obtain ⟨⟨B, hBC⟩, hBg⟩ := eC.surjective g
      refine ⟨⟨B, Finset.mem_filter.mpr ⟨hBC, ?_⟩⟩, Subtype.ext hBg⟩
      ext ⟨u, hu⟩ i
      have h1 := LinearMap.congr_fun hg ⟨u, hu⟩
      have h2 := LinearMap.congr_fun hBg ⟨u, Submodule.mem_sup_left hu⟩
      simpa [eC, inclU] using congrFun (h2.trans h1) i
  rw [hcard1]
  have hW_eq : ∀ w : W, ∃! p : U × K₀, (p.1 : Fin n → F) + (p.2 : Fin n → F) = w.1 := by
    intro ⟨w, hw⟩
    obtain ⟨u, hu, k₀, hk₀, huk⟩ := Submodule.mem_sup.mp hw
    refine ⟨(⟨u, hu⟩, ⟨k₀, hk₀⟩), huk, ?_⟩
    rintro ⟨⟨u', hu'⟩, ⟨k₀', hk₀'⟩⟩ h'
    have hdiff : u' - u = k₀ - k₀' := by
      have : u' + k₀' = u + k₀ := h'.trans huk.symm
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using this
    have hmem : u' - u ∈ U ⊓ K₀ := ⟨U.sub_mem hu' hu, hdiff ▸ K₀.sub_mem hk₀ hk₀'⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
    have hu_eq : u' = u := sub_eq_zero.mp hmem
    have hk_eq : k₀' = k₀ := (sub_eq_zero.mp (hdiff ▸ hmem)).symm
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hk_eq)
  let eW : (U × K₀) ≃ₗ[F] W :=
    LinearEquiv.ofBijective
      (LinearMap.coprod inclU inclK)
      ⟨by
        intro ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ h
        have h1 : (u₁ : Fin n → F) + (k₁ : Fin n → F) = (u₂ : Fin n → F) + (k₂ : Fin n → F) :=
          congrArg Subtype.val h
        exact (hW_eq ⟨(u₂ : Fin n → F) + (k₂ : Fin n → F),
          Submodule.add_mem_sup u₂.2 k₂.2⟩).unique h1 rfl,
      by
        intro w
        obtain ⟨p, hp, _⟩ := hW_eq w
        exact ⟨p, Subtype.ext hp⟩⟩
  have hcard2 : Fintype.card { g : W →ₗ[F] (Fin m → F) // g.comp inclU = f } =
      Fintype.card (K₀ →ₗ[F] (Fin m → F)) := by
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective (fun g => g.1.comp inclK) ⟨?_, ?_⟩
    · intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hKeq
      apply Subtype.ext
      apply LinearMap.ext
      intro w
      obtain ⟨⟨u, k₀⟩, rfl⟩ := eW.surjective w
      have h1 : g₁ (eW (u, k₀)) = g₁ (inclU u) + g₁ (inclK k₀) := by
        change g₁ ((LinearMap.coprod inclU inclK) (u, k₀)) = _
        simp [LinearMap.coprod_apply, map_add]
      have h2 : g₂ (eW (u, k₀)) = g₂ (inclU u) + g₂ (inclK k₀) := by
        change g₂ ((LinearMap.coprod inclU inclK) (u, k₀)) = _
        simp [LinearMap.coprod_apply, map_add]
      rw [h1, h2]
      have hu : g₁ (inclU u) = g₂ (inclU u) := by
        simpa using (LinearMap.congr_fun hg₁ u).trans (LinearMap.congr_fun hg₂ u).symm
      have hk' : g₁ (inclK k₀) = g₂ (inclK k₀) := LinearMap.congr_fun hKeq k₀
      rw [hu, hk']
    · intro h
      let g : W →ₗ[F] (Fin m → F) := (LinearMap.coprod f h).comp eW.symm.toLinearMap
      refine ⟨⟨g, ?_⟩, ?_⟩
      · ext u i
        have he : eW.symm (inclU u) = (u, 0) := by
          apply eW.injective
          simp only [LinearEquiv.apply_symm_apply]
          change inclU u = (LinearMap.coprod inclU inclK) (u, 0)
          simp [LinearMap.coprod_apply]
        simp [g, he]
      · ext k₀ i
        have he : eW.symm (inclK k₀) = (0, k₀) := by
          apply eW.injective
          simp only [LinearEquiv.apply_symm_apply]
          change inclK k₀ = (LinearMap.coprod inclU inclK) (0, k₀)
          simp [LinearMap.coprod_apply]
        simp [g, he]
  rw [hcard2, card_linearMap_submodule, hK₀dim]

/-- Every received matrix `A` lies within rank distance `n - k` of any MRD code `C`. -/
lemma mrd_dist_le [Fintype F] {C : Finset (LinMap F n m)} (hC : IsMRDCode k C) (hk : k ≤ n)
    (A : LinMap F n m) : distToCode C (mrd_nonempty hC) A ≤ n - k := by
  obtain ⟨U, _, hU⟩ := exists_submodule_le_finrank_eq (⊤ : Submodule F (Fin n → F)) k (by simpa)
  obtain ⟨⟨B, hBC⟩, hB⟩ := (mrd_restrict_bijective hC hU).2 (A.domRestrict U)
  have hle : mapRank (A - B) ≤ n - k := by
    have := mapRank_sub_le_of_domRestrict_eq hB.symm
    rwa [hU] at this
  exact le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hBC)) hle

/-- Universal upper bound `ρ(C) ≤ n - k` for any MRD code. -/
lemma mrd_coveringRadius_le [Fintype F] {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    (hk : k ≤ n) : coveringRadius C (mrd_nonempty hC) ≤ n - k := by
  unfold coveringRadius
  rw [Finset.max'_le_iff]
  rintro d hd
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hd
  exact mrd_dist_le hC hk A

/-- For `t = k + 1`, at most one codeword in `C` matches `A` on a `t`-subspace `U`. -/
lemma match_unique [Fintype F] {C : Finset (LinMap F n m)} (hC : IsMRDCode k C) (hk : k < n)
    {U : Grassmannian F n (k + 1)} {A B₁ B₂ : LinMap F n m}
    (hB₁ : B₁ ∈ C) (hB₂ : B₂ ∈ C)
    (h₁ : A.domRestrict U.1 = B₁.domRestrict U.1)
    (h₂ : A.domRestrict U.1 = B₂.domRestrict U.1) : B₁ = B₂ := by
  by_contra hne
  have hdist := hC.2 B₁ hB₁ B₂ hB₂ hne
  have hle := mapRank_sub_le_of_domRestrict_eq (h₁.symm.trans h₂)
  rw [U.2] at hle
  omega

/-- `rank(A - B) ≤ n - t` iff `A` and `B` agree on some `t`-subspace `U`. -/
lemma mapRank_sub_le_iff_exists_grassmannian {t : ℕ} (ht : t ≤ n) (A B : LinMap F n m) :
    mapRank (A - B) ≤ n - t ↔ ∃ U : Grassmannian F n t, A.domRestrict U.1 = B.domRestrict U.1 := by
  constructor
  · intro h
    have hrn := mapRank_add_finrank_ker (A - B)
    have hker : t ≤ Module.finrank F (LinearMap.ker (A - B)) := by omega
    obtain ⟨U, hUle, hUdim⟩ := exists_submodule_le_finrank_eq (LinearMap.ker (A - B)) t hker
    exact ⟨⟨U, hUdim⟩, domRestrict_eq_iff_le_ker.mpr hUle⟩
  · rintro ⟨U, hU⟩
    have := mapRank_sub_le_of_domRestrict_eq hU
    rwa [U.2] at this

/-- `d(A, C) = n - k` iff `X(A) = 0` (no matching `(U, B)` pair exists for `t = k + 1`). -/
lemma dist_eq_iff_agreementProcess_eq_zero [Fintype F] {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk : k < n) (A : LinMap F n m) :
    distToCode C (mrd_nonempty hC) A = n - k ↔
      agreementProcess (t := k + 1) C A = 0 := by
  have hle := mrd_dist_le hC (le_of_lt hk) A
  constructor
  · intro hdist
    ext ⟨U, ⟨B, hBC⟩⟩
    simp only [agreementProcess, Pi.zero_apply]
    split_ifs with h
    · exfalso
      have h1 : mapRank (A - B) ≤ n - (k + 1) :=
        (mapRank_sub_le_iff_exists_grassmannian hk A B).mpr ⟨U, h⟩
      have h2 : distToCode C (mrd_nonempty hC) A ≤ mapRank (A - B) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hBC)
      omega
    · rfl
  · intro hzero
    apply le_antisymm hle
    by_contra hlt
    push Not at hlt
    have hmin_mem : distToCode C (mrd_nonempty hC) A ∈ C.image (fun B => mapRank (A - B)) :=
      Finset.min'_mem _ _
    obtain ⟨B, hBC, hB⟩ := Finset.mem_image.mp hmin_mem
    have hrk : mapRank (A - B) ≤ n - (k + 1) := by omega
    obtain ⟨U, hU⟩ := (mapRank_sub_le_iff_exists_grassmannian hk A B).mp hrk
    have h0 := congrFun hzero ⟨U, ⟨B, hBC⟩⟩
    simp [agreementProcess, hU] at h0

/-- The number of distinct codewords appearing in `X(A)` equals `L(A)`. -/
lemma listSize_eq_card_matched [Fintype F] {t : ℕ} (ht : t ≤ n) (C : Finset (LinMap F n m))
    (A : LinMap F n m) :
    listSize t C A =
      (Finset.univ.filter (fun B : { B : LinMap F n m // B ∈ C } =>
        ∃ U : Grassmannian F n t, agreementProcess C A ⟨U, B⟩ ≠ 0)).card := by
  unfold listSize
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun ⟨B, hB⟩ => ⟨⟨B, (Finset.mem_filter.mp hB).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hrk := (Finset.mem_filter.mp hB).2
      obtain ⟨U, hU⟩ := (mapRank_sub_le_iff_exists_grassmannian ht A B).mp hrk
      exact ⟨U, by simp [agreementProcess, hU]⟩⟩⟩)
    ⟨?_, ?_⟩
  · intro ⟨B₁, _⟩ ⟨B₂, _⟩ h
    exact Subtype.ext (congrArg (fun x => x.1.1) h)
  · rintro ⟨⟨B, hBC⟩, hmem⟩
    have hex := (Finset.mem_filter.mp hmem).2
    obtain ⟨U, hU⟩ := hex
    have hdom : A.domRestrict U.1 = B.domRestrict U.1 := by
      by_contra hne
      simp [agreementProcess, hne] at hU
    have hrk := (mapRank_sub_le_iff_exists_grassmannian ht A B).mpr ⟨U, hdom⟩
    exact ⟨⟨B, Finset.mem_filter.mpr ⟨hBC, hrk⟩⟩, Subtype.ext (Subtype.ext rfl)⟩

end BasicMRD

end InfoTheory.PaperProofs.MrdAgreementProcess
