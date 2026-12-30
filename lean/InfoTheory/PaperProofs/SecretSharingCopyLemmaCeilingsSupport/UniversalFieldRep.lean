import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.CopyCeiling
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Lemmas 1–2, Theorem 2, and Corollary 1: Universal-Field Marked Realization,
  Kernel Duality, Joint Depth-`k` Copy + Arity-`r` Linear-Rank Ceiling, and Trade-off

This module proves:
- `marked_gU_rep` (Lemma 1): Universal-field marked realization of Csirmaz's profile `g_U`
- `signed_predicate_marked_rep` (Lemma 2(a)): Marked realization of `b_r g_U` for monotone `v`
- `signed_predicate_rep` (Lemma 2(b)): Realization of `b_r g_U + σ v` for both `σ ∈ {-1, +1}`
- `joint_copy_arity_ceiling` (Theorem 2): Single normalized `Γ`-polymatroid of share value
  `b_r S(n; m₁, ..., mₖ)` extending through every depth-`k` copy history with local `r`-group
  linear representability over every field `F` at every stage `j`
- `joint_depth_arity_barrier` (Corollary 1): `k log₂ 3 + r ≥ ε log₂ n`
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings

/-! ### 1. Linear Representation Toolkit (`LinearRepOn`) -/

lemma biSup_sup_eq {α β : Type*} [CompleteLattice β] (s : Finset α) (f g : α → β) :
    (⨆ a ∈ s, (f a ⊔ g a)) = (⨆ a ∈ s, f a) ⊔ (⨆ a ∈ s, g a) := by
  apply le_antisymm
  · refine iSup₂_le fun a ha => sup_le
      ((le_biSup f ha).trans le_sup_left) ((le_biSup g ha).trans le_sup_right)
  · refine sup_le (iSup₂_le fun a ha => le_sup_left.trans (le_biSup (fun x => f x ⊔ g x) ha))
      (iSup₂_le fun a ha => le_sup_right.trans (le_biSup (fun x => f x ⊔ g x) ha))

lemma finrank_map_of_injective {F W₁ W₂ : Type*} [Field F] [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] {f : W₁ →ₗ[F] W₂} (hf : Function.Injective f)
    (S : Submodule F W₁) : Module.finrank F (S.map f) = Module.finrank F S :=
  (Submodule.equivMapOfInjective f hf S).finrank_eq.symm

/-- A set function `h : Finset V → ℝ` is linearly representable on a family `Fam` over field `F`
    if there exist `d : ℕ` and subspaces `Vs : V → Submodule F (Fin d → F)` matching `h` on `Fam`. -/
def LinearRepOn (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (Fam : Finset (Finset V)) (h : Finset V → ℝ) : Prop :=
  ∃ (d : ℕ) (Vs : V → Submodule F (Fin d → F)),
    ∀ X ∈ Fam, (Module.finrank F (⨆ v ∈ X, Vs v : Submodule F (Fin d → F)) : ℝ) = h X

/-- Transport a representation from any finite-dimensional `F`-vector space `W` to `Fin d → F`. -/
lemma LinearRepOn.of_module {F : Type*} [Field F] {V : Type*} [DecidableEq V]
    {Fam : Finset (Finset V)} {h : Finset V → ℝ}
    {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W]
    (Vs : V → Submodule F W)
    (hVs : ∀ X ∈ Fam, (Module.finrank F (⨆ v ∈ X, Vs v : Submodule F W) : ℝ) = h X) :
    LinearRepOn F Fam h := by
  let e : W ≃ₗ[F] (Fin (Module.finrank F W) → F) :=
    (Module.finBasis F W).equivFun
  refine ⟨Module.finrank F W, fun v => (Vs v).map e.toLinearMap, fun X hX => ?_⟩
  have hmap : (⨆ v ∈ X, (Vs v).map e.toLinearMap) = (⨆ v ∈ X, Vs v).map e.toLinearMap := by
    simp [Submodule.map_iSup]
  rw [hmap, LinearEquiv.finrank_map_eq, hVs X hX]

lemma LinearRepOn.congr {F : Type*} [Field F] {V : Type*} [DecidableEq V]
    {Fam : Finset (Finset V)} {h₁ h₂ : Finset V → ℝ}
    (h : LinearRepOn F Fam h₁) (heq : ∀ X ∈ Fam, h₁ X = h₂ X) :
    LinearRepOn F Fam h₂ := by
  obtain ⟨d, Vs, hVs⟩ := h
  exact ⟨d, Vs, fun X hX => by rw [hVs X hX, heq X hX]⟩

lemma LinearRepOn.zero (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (Fam : Finset (Finset V)) : LinearRepOn F Fam (fun _ => 0) := by
  refine ⟨0, fun _ => ⊥, fun X _ => ?_⟩
  simp

/-- Direct sum of two representations realizes the sum of their rank functions. -/
lemma LinearRepOn.add {F : Type*} [Field F] {V : Type*} [DecidableEq V]
    {Fam : Finset (Finset V)} {h₁ h₂ : Finset V → ℝ}
    (hr₁ : LinearRepOn F Fam h₁) (hr₂ : LinearRepOn F Fam h₂) :
    LinearRepOn F Fam (fun X => h₁ X + h₂ X) := by
  obtain ⟨d₁, Vs₁, hVs₁⟩ := hr₁
  obtain ⟨d₂, Vs₂, hVs₂⟩ := hr₂
  let W := (Fin d₁ → F) × (Fin d₂ → F)
  let inl : (Fin d₁ → F) →ₗ[F] W := LinearMap.inl F (Fin d₁ → F) (Fin d₂ → F)
  let inr : (Fin d₂ → F) →ₗ[F] W := LinearMap.inr F (Fin d₁ → F) (Fin d₂ → F)
  let Vs : V → Submodule F W := fun v => (Vs₁ v).map inl ⊔ (Vs₂ v).map inr
  refine LinearRepOn.of_module (W := W) Vs fun X hX => ?_
  set S₁ : Submodule F (Fin d₁ → F) := ⨆ v ∈ X, Vs₁ v
  set S₂ : Submodule F (Fin d₂ → F) := ⨆ v ∈ X, Vs₂ v
  have hsup : (⨆ v ∈ X, Vs v) = S₁.map inl ⊔ S₂.map inr := by
    simp only [Vs, S₁, S₂, Submodule.map_iSup]
    exact biSup_sup_eq X (fun v => (Vs₁ v).map inl) (fun v => (Vs₂ v).map inr)
  have hdisj : S₁.map inl ⊓ S₂.map inr = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    simp only [Submodule.mem_map, inl, inr, LinearMap.inl_apply, LinearMap.inr_apply] at hx₁ hx₂
    obtain ⟨a, _, ha⟩ := hx₁
    obtain ⟨b, _, hb⟩ := hx₂
    have h1 : x₁ = 0 := (Prod.ext_iff.mp hb).1.symm
    have h2 : x₂ = 0 := (Prod.ext_iff.mp ha).2.symm
    exact Prod.ext h1 h2
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq (S₁.map inl) (S₂.map inr)
  rw [hdisj, finrank_bot, add_zero] at hfr
  have hinl : Function.Injective inl := fun a b h => (Prod.ext_iff.mp h).1
  have hinr : Function.Injective inr := fun a b h => (Prod.ext_iff.mp h).2
  rw [hsup, hfr, finrank_map_of_injective hinl, finrank_map_of_injective hinr]
  push_cast
  rw [hVs₁ X hX, hVs₂ X hX]

lemma LinearRepOn.smul_nat {F : Type*} [Field F] {V : Type*} [DecidableEq V]
    {Fam : Finset (Finset V)} {h : Finset V → ℝ}
    (c : ℕ) (hr : LinearRepOn F Fam h) :
    LinearRepOn F Fam (fun X => (c : ℝ) * h X) := by
  induction c with
  | zero =>
    exact (LinearRepOn.zero F Fam).congr fun _ _ => by simp
  | succ c ih =>
    exact (ih.add hr).congr fun X _ => by push_cast; ring

lemma LinearRepOn.sum_list {F : Type*} [Field F] {V α : Type*} [DecidableEq V]
    {Fam : Finset (Finset V)} (L : List α) (f : α → Finset V → ℝ)
    (hf : ∀ a ∈ L, LinearRepOn F Fam (f a)) :
    LinearRepOn F Fam (fun X => (L.map fun a => f a X).sum) := by
  induction L with
  | nil => exact (LinearRepOn.zero F Fam).congr fun _ _ => by simp
  | cons a rest ih =>
    have h1 := hf a (by simp)
    have h2 := ih (fun x hx => hf x (by simp [hx]))
    exact (h1.add h2).congr fun X _ => by simp

lemma LinearRepOn.sum_finset {F : Type*} [Field F] {V α : Type*} [DecidableEq V]
    {Fam : Finset (Finset V)} (s : Finset α) (f : α → Finset V → ℝ)
    (hf : ∀ a ∈ s, LinearRepOn F Fam (f a)) :
    LinearRepOn F Fam (fun X => ∑ a ∈ s, f a X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (LinearRepOn.zero F Fam).congr fun _ _ => by simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact (h1.add h2).congr fun X _ => by rw [Finset.sum_insert ha]

/-- A single hitting coordinate `X ↦ 1_{X ∩ E ≠ ∅}` is linearly representable over every field. -/
lemma LinearRepOn.of_hittingCoord (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (Fam : Finset (Finset V)) (E : Finset V) :
    LinearRepOn F Fam (hittingCoord E) := by
  refine ⟨1, fun v => if v ∈ E then ⊤ else ⊥, fun X _ => ?_⟩
  unfold hittingCoord
  by_cases h : (X ∩ E).Nonempty
  · have htop : (⨆ v ∈ X, (if v ∈ E then (⊤ : Submodule F (Fin 1 → F)) else ⊥)) = ⊤ := by
      rw [eq_top_iff]
      obtain ⟨u, hu⟩ := h
      rw [Finset.mem_inter] at hu
      calc (⊤ : Submodule F (Fin 1 → F)) = (if u ∈ E then ⊤ else ⊥) := by simp [hu.2]
        _ ≤ ⨆ v ∈ X, (if v ∈ E then ⊤ else ⊥) := le_biSup (fun v => if v ∈ E then ⊤ else ⊥) hu.1
    rw [htop, finrank_top, Module.finrank_fin_fun]
    simp [h]
  · have hbot : (⨆ v ∈ X, (if v ∈ E then (⊤ : Submodule F (Fin 1 → F)) else ⊥)) = ⊥ := by
      rw [iSup₂_eq_bot]
      intro v hv
      have hvE : v ∉ E := fun hvE => h ⟨v, Finset.mem_inter.mpr ⟨hv, hvE⟩⟩
      simp [hvE]
    rw [hbot, finrank_bot]
    simp [h]

/-- Plain coordinate realization of `g_U` over every field. -/
lemma LinearRepOn.of_csirmazProfile (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (Fam : Finset (Finset V)) (U : Finset V) :
    LinearRepOn F Fam (fun X => (csirmazProfile U X : ℝ)) := by
  have h1 := LinearRepOn.sum_finset (F := F) (Fam := Fam) U (fun u => hittingCoord {u})
    (fun u _ => LinearRepOn.of_hittingCoord F Fam {u})
  have h2 := LinearRepOn.sum_finset (F := F) (Fam := Fam) (U.powersetCard 2) (fun e => hittingCoord e)
    (fun e _ => LinearRepOn.of_hittingCoord F Fam e)
  exact (h1.add h2).congr fun X _ => (csirmazProfile_eq_singletons_add_pairs U X).symm

/-- `LinearRepOn` on the union-closure of `A : Fin r → Finset V` gives `IsLocallyRGroupLinearRep`. -/
lemma isLocallyRGroupLinearRep_of_linearRepOn {F : Type*} [Field F] {r : ℕ}
    {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hrep : ∀ A : Fin r → Finset V,
      LinearRepOn F (Finset.univ.image fun I : Finset (Fin r) => I.biUnion A) h) :
    IsLocallyRGroupLinearRep F r h := by
  intro A
  obtain ⟨d, Vs, hVs⟩ := hrep A
  refine ⟨d, fun i => ⨆ v ∈ A i, Vs v, fun I => ?_⟩
  have hsup : (⨆ i ∈ I, ⨆ v ∈ A i, Vs v) = ⨆ v ∈ I.biUnion A, Vs v := by
    apply le_antisymm
    · refine iSup₂_le fun i hi => iSup₂_le fun v hv => ?_
      exact le_biSup Vs (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)
    · refine iSup₂_le fun v hv => ?_
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
      exact (le_biSup Vs hvi).trans (le_biSup (fun i => ⨆ v ∈ A i, Vs v) hi)
  rw [hsup]
  exact hVs (I.biUnion A) (Finset.mem_image_of_mem _ (Finset.mem_univ I))

/-! ### 2. Lemma 1: Universal-Field Marked Realization of `g_U` -/

/-- Basis index type for the `E`-block of Lemma 1:
    `none` is `v*`, `Sum.inl e` is `e_{u,v}` for `{u,v} ⊆ E`, `Sum.inr u` is `f_u` for `u ∈ E`. -/
abbrev EBlockIdx {V : Type*} [DecidableEq V] (E : Finset V) :=
  Option ({e : Finset V // e ∈ E.powersetCard 2} ⊕ {u : V // u ∈ E})

/-- Subspace `V_u` inside the `E`-block for `u ∈ E` (and `⊥` for `u ∉ E`). -/
noncomputable def eBlockSubspace (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (E : Finset V) (u : V) : Submodule F (EBlockIdx E → F) :=
  if hu : u ∈ E then
    Submodule.span F (
      {Pi.single (none : EBlockIdx E) (1 : F)} ∪
      (Set.range fun v : {w : V // w ∈ E.erase u} =>
        Pi.single (some (Sum.inl ⟨{u, v.1}, by
          have hv : v.1 ≠ u ∧ v.1 ∈ E := Finset.mem_erase.mp v.2
          rw [Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair hv.1.symm⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hu; exact hv.2⟩)) (1 : F) +
        Pi.single (some (Sum.inr ⟨u, hu⟩)) (1 : F)))
  else ⊥

/-- Core `E`-block calculation for Lemma 1: for every `A ⊆ V`,
    `dim_F (∑_{u ∈ A} V_u) = g_E(A)` and `v* ∈ ∑_{u ∈ A} V_u ↔ (A ∩ E).Nonempty`. -/
lemma eBlock_rank_and_mark (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (E : Finset V) (A : Finset V) :
    Module.finrank F (⨆ u ∈ A, eBlockSubspace F E u : Submodule F (EBlockIdx E → F)) = csirmazProfile E A ∧
    (Pi.single (none : EBlockIdx E) (1 : F) ∈ (⨆ u ∈ A, eBlockSubspace F E u) ↔
      (A ∩ E).Nonempty) := by
  classical
  set AE := A ∩ E with hAE_def
  -- First note ⨆ u ∈ A, V_u = ⨆ u ∈ AE, V_u
  have hsup_eq : (⨆ u ∈ A, eBlockSubspace F E u) = ⨆ u ∈ AE, eBlockSubspace F E u := by
    apply le_antisymm
    · refine iSup₂_le fun u hu => ?_
      by_cases huE : u ∈ E
      · exact le_biSup (eBlockSubspace F E) (Finset.mem_inter.mpr ⟨hu, huE⟩)
      · simp [eBlockSubspace, huE]
    · exact iSup₂_le fun u hu => le_biSup (eBlockSubspace F E) (Finset.mem_inter.mp hu).1
  rw [hsup_eq]
  -- Case AE = ∅
  by_cases hne : AE.Nonempty
  swap
  · have hAE0 : AE = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hAE0]
    have hbot : (⨆ u ∈ (∅ : Finset V), eBlockSubspace F E u) = ⊥ := by simp
    rw [hbot, finrank_bot]
    simp only [Submodule.mem_bot, csirmazProfile, ← hAE_def, hAE0,
      Finset.card_empty, mul_zero, Nat.choose_zero_succ, tsub_zero]
    refine ⟨trivial, ⟨fun h => ?_, fun h => absurd h Finset.not_nonempty_empty⟩⟩
    have h0 := congrFun h (none : EBlockIdx E)
    simp at h0
  -- Case AE.Nonempty: pick a basepoint u₀ ∈ AE
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀E : u₀ ∈ E := (Finset.mem_inter.mp hu₀).2
  -- Verify v* ∈ ⨆ u ∈ AE, V_u
  have hv_mem : Pi.single (none : EBlockIdx E) (1 : F) ∈ (⨆ u ∈ AE, eBlockSubspace F E u) := by
    have h1 : Pi.single (none : EBlockIdx E) (1 : F) ∈ eBlockSubspace F E u₀ := by
      simp only [eBlockSubspace, hu₀E, ↓reduceDIte]
      exact Submodule.subset_span (Set.mem_union_left _ rfl)
    exact Submodule.mem_iSup_of_mem u₀ (Submodule.mem_iSup_of_mem hu₀ h1)
  refine ⟨?_, ⟨fun _ => ⟨u₀, hu₀⟩, fun _ => hv_mem⟩⟩
  -- Build an explicit basis of ⨆ u ∈ AE, V_u indexed by BIdx:
  -- 1. Unit (v*)
  -- 2. Cross pairs: AE × (E \ AE)
  -- 3. Internal pairs: AE.powersetCard 2
  -- 4. Zero-sum hyperplane: AE.erase u₀
  let BIdx := Unit ⊕ ({p : V × V // p ∈ AE ×ˢ (E \ AE)} ⊕
    ({e : Finset V // e ∈ AE.powersetCard 2} ⊕ {u : V // u ∈ AE.erase u₀}))
  -- Helper: canonical representative endpoint of an internal pair e ∈ AE.powersetCard 2
  have hrep_mem : ∀ e : {e : Finset V // e ∈ AE.powersetCard 2}, e.1.Nonempty := fun e =>
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp e.2).2]; omega)
  let rep : {e : Finset V // e ∈ AE.powersetCard 2} → V := fun e => (hrep_mem e).choose
  have rep_in_e : ∀ e, rep e ∈ e.1 := fun e => (hrep_mem e).choose_spec
  have rep_in_AE : ∀ e, rep e ∈ AE := fun e => (Finset.mem_powersetCard.mp e.2).1 (rep_in_e e)
  have rep_in_E : ∀ e, rep e ∈ E := fun e => (Finset.mem_inter.mp (rep_in_AE e)).2
  let vec : BIdx → (EBlockIdx E → F) := fun
    | Sum.inl () => Pi.single none 1
    | Sum.inr (Sum.inl p) =>
        Pi.single (some (Sum.inl ⟨{p.1.1, p.1.2}, by
          have hp1 : p.1.1 ∈ AE := (Finset.mem_product.mp p.2).1
          have hp2 : p.1.2 ∈ E \ AE := (Finset.mem_product.mp p.2).2
          have hp1E : p.1.1 ∈ E := (Finset.mem_inter.mp hp1).2
          have hp2E : p.1.2 ∈ E := (Finset.mem_sdiff.mp hp2).1
          have hne_p : p.1.1 ≠ p.1.2 := fun h => (Finset.mem_sdiff.mp hp2).2 (h ▸ hp1)
          rw [Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair hne_p⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hp1E; exact hp2E⟩)) 1 +
        Pi.single (some (Sum.inr ⟨p.1.1, (Finset.mem_inter.mp (Finset.mem_product.mp p.2).1).2⟩)) 1
    | Sum.inr (Sum.inr (Sum.inl e)) =>
        Pi.single (some (Sum.inl ⟨e.1, Finset.mem_powersetCard.mpr
          ⟨(Finset.mem_powersetCard.mp e.2).1.trans Finset.inter_subset_right,
           (Finset.mem_powersetCard.mp e.2).2⟩⟩)) 1 +
        Pi.single (some (Sum.inr ⟨rep e, rep_in_E e⟩)) 1
    | Sum.inr (Sum.inr (Sum.inr u)) =>
        Pi.single (some (Sum.inr ⟨u.1, (Finset.mem_inter.mp (Finset.mem_of_mem_erase u.2)).2⟩)) 1 -
        Pi.single (some (Sum.inr ⟨u₀, hu₀E⟩)) 1
  -- Step A: Show Submodule.span F (Set.range vec) = ⨆ u ∈ AE, eBlockSubspace F E u
  have hspan_eq : Submodule.span F (Set.range vec) = ⨆ u ∈ AE, eBlockSubspace F E u := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      rcases idx with ⟨⟩ | ⟨p | ⟨e | u⟩⟩
      · exact hv_mem
      · -- Cross pair (p.1.1, p.1.2) ∈ AE × (E \ AE)
        have hp1 : p.1.1 ∈ AE := (Finset.mem_product.mp p.2).1
        have hp2 : p.1.2 ∈ E \ AE := (Finset.mem_product.mp p.2).2
        have hp1E : p.1.1 ∈ E := (Finset.mem_inter.mp hp1).2
        have hp2E : p.1.2 ∈ E := (Finset.mem_sdiff.mp hp2).1
        have hne_p : p.1.2 ≠ p.1.1 := fun h => (Finset.mem_sdiff.mp hp2).2 (h.symm ▸ hp1)
        have hmem : vec (Sum.inr (Sum.inl p)) ∈ eBlockSubspace F E p.1.1 := by
          simp only [eBlockSubspace, hp1E, ↓reduceDIte]
          apply Submodule.subset_span
          right
          exact ⟨⟨p.1.2, Finset.mem_erase.mpr ⟨hne_p, hp2E⟩⟩, rfl⟩
        exact Submodule.mem_iSup_of_mem p.1.1 (Submodule.mem_iSup_of_mem hp1 hmem)
      · -- Internal pair e ⊆ AE
        have hre : rep e ∈ e.1 := rep_in_e e
        have he2 : e.1.card = 2 := (Finset.mem_powersetCard.mp e.2).2
        have her1 : (e.1.erase (rep e)).card = 1 := by rw [Finset.card_erase_of_mem hre, he2]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp her1
        have hwmem : w ∈ e.1.erase (rep e) := by rw [hw]; simp
        have hwne : w ≠ rep e := (Finset.mem_erase.mp hwmem).1
        have hwe : w ∈ e.1 := (Finset.mem_erase.mp hwmem).2
        have hwE : w ∈ E := (Finset.mem_inter.mp ((Finset.mem_powersetCard.mp e.2).1 hwe)).2
        have hpair_eq : ({rep e, w} : Finset V) = e.1 := by
          have hsub : ({rep e, w} : Finset V) ⊆ e.1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hre; exact hwe
          exact Finset.eq_of_subset_of_card_le hsub (by rw [he2, Finset.card_pair hwne.symm])
        have hmem : vec (Sum.inr (Sum.inr (Sum.inl e))) ∈ eBlockSubspace F E (rep e) := by
          simp only [eBlockSubspace, rep_in_E e, ↓reduceDIte]
          apply Submodule.subset_span
          right
          refine ⟨⟨w, Finset.mem_erase.mpr ⟨hwne, hwE⟩⟩, ?_⟩
          simp only [vec, Subtype.mk.injEq, hpair_eq]
        exact Submodule.mem_iSup_of_mem (rep e) (Submodule.mem_iSup_of_mem (rep_in_AE e) hmem)
      · -- Zero-sum vector f_u - f_{u₀} = (e_{u,u₀} + f_u) - (e_{u,u₀} + f_{u₀})
        have hu_ne : u.1 ≠ u₀ := (Finset.mem_erase.mp u.2).1
        have hu_AE : u.1 ∈ AE := Finset.mem_of_mem_erase u.2
        have huE : u.1 ∈ E := (Finset.mem_inter.mp hu_AE).2
        have hpair_comm : ({u.1, u₀} : Finset V) = {u₀, u.1} := Finset.pair_comm u.1 u₀
        have hm1 : Pi.single (some (Sum.inl ⟨{u.1, u₀}, by
            rw [Finset.mem_powersetCard]; refine ⟨?_, Finset.card_pair hu_ne⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption⟩)) (1 : F) +
            Pi.single (some (Sum.inr ⟨u.1, huE⟩)) (1 : F) ∈ ⨆ v ∈ AE, eBlockSubspace F E v := by
          refine Submodule.mem_iSup_of_mem u.1 (Submodule.mem_iSup_of_mem hu_AE ?_)
          simp only [eBlockSubspace, huE, ↓reduceDIte]
          exact Submodule.subset_span (Set.mem_union_right _ ⟨⟨u₀, Finset.mem_erase.mpr ⟨hu_ne.symm, hu₀E⟩⟩, rfl⟩)
        have hm2 : Pi.single (some (Sum.inl ⟨{u.1, u₀}, by
            rw [Finset.mem_powersetCard]; refine ⟨?_, Finset.card_pair hu_ne⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption⟩)) (1 : F) +
            Pi.single (some (Sum.inr ⟨u₀, hu₀E⟩)) (1 : F) ∈ ⨆ v ∈ AE, eBlockSubspace F E v := by
          refine Submodule.mem_iSup_of_mem u₀ (Submodule.mem_iSup_of_mem hu₀ ?_)
          simp only [eBlockSubspace, hu₀E, ↓reduceDIte]
          apply Submodule.subset_span; right
          refine ⟨⟨u.1, Finset.mem_erase.mpr ⟨hu_ne, huE⟩⟩, ?_⟩
          simp only [hpair_comm]
        have hsub_eq : vec (Sum.inr (Sum.inr (Sum.inr u))) =
            (Pi.single (some (Sum.inl ⟨{u.1, u₀}, by
              rw [Finset.mem_powersetCard]; refine ⟨?_, Finset.card_pair hu_ne⟩
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption⟩)) (1 : F) +
              Pi.single (some (Sum.inr ⟨u.1, huE⟩)) (1 : F)) -
            (Pi.single (some (Sum.inl ⟨{u.1, u₀}, by
              rw [Finset.mem_powersetCard]; refine ⟨?_, Finset.card_pair hu_ne⟩
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption⟩)) (1 : F) +
              Pi.single (some (Sum.inr ⟨u₀, hu₀E⟩)) (1 : F)) := by
          ext k; simp [vec]
        rw [hsub_eq]
        exact Submodule.sub_mem _ hm1 hm2
    · -- Conversely, every generator of eBlockSubspace F E u (u ∈ AE) lies in span(range vec)
      refine iSup₂_le fun u huAE => ?_
      have huE : u ∈ E := (Finset.mem_inter.mp huAE).2
      simp only [eBlockSubspace, huE, ↓reduceDIte, Submodule.span_le]
      rintro x (rfl | ⟨⟨v, hv⟩, rfl⟩)
      · exact Submodule.subset_span ⟨Sum.inl (), rfl⟩
      · have hvne : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvE : v ∈ E := (Finset.mem_erase.mp hv).2
        by_cases hvAE : v ∈ AE
        · -- Internal pair {u, v} ⊆ AE
          let eSub : {e : Finset V // e ∈ AE.powersetCard 2} :=
            ⟨{u, v}, Finset.mem_powersetCard.mpr ⟨fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption, Finset.card_pair hvne.symm⟩⟩
          have hv1 : vec (Sum.inr (Sum.inr (Sum.inl eSub))) ∈ Submodule.span F (Set.range vec) :=
            Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl eSub)), rfl⟩
          -- f_x - f_{u₀} ∈ span for every x ∈ AE
          have hdiff : ∀ x (hx : x ∈ AE),
              Pi.single (some (Sum.inr ⟨x, (Finset.mem_inter.mp hx).2⟩)) (1 : F) -
              Pi.single (some (Sum.inr ⟨u₀, hu₀E⟩)) (1 : F) ∈ Submodule.span F (Set.range vec) := by
            intro x hx
            by_cases hxu : x = u₀
            · subst hxu; simp
            · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr ⟨x, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩)), rfl⟩
          have hd1 := hdiff u huAE
          have hd2 := hdiff (rep eSub) (rep_in_AE eSub)
          have hcomb : Pi.single (some (Sum.inl ⟨{u, v}, by
              rw [Finset.mem_powersetCard]; refine ⟨?_, Finset.card_pair hvne.symm⟩
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption⟩)) (1 : F) +
              Pi.single (some (Sum.inr ⟨u, huE⟩)) (1 : F) =
              vec (Sum.inr (Sum.inr (Sum.inl eSub))) +
              ((Pi.single (some (Sum.inr ⟨u, huE⟩)) (1 : F) - Pi.single (some (Sum.inr ⟨u₀, hu₀E⟩)) (1 : F)) -
               (Pi.single (some (Sum.inr ⟨rep eSub, rep_in_E eSub⟩)) (1 : F) - Pi.single (some (Sum.inr ⟨u₀, hu₀E⟩)) (1 : F))) := by
            ext k; simp [vec, eSub]
          dsimp only
          rw [hcomb]
          exact Submodule.add_mem _ hv1 (Submodule.sub_mem _ hd1 hd2)
        · -- Cross pair (u, v) ∈ AE × (E \ AE)
          exact Submodule.subset_span ⟨Sum.inr (Sum.inl ⟨(u, v),
            Finset.mem_product.mpr ⟨huAE, Finset.mem_sdiff.mpr ⟨hvE, hvAE⟩⟩⟩), rfl⟩
  -- Step B: Show `vec` is linearly independent over `F` via 4 coordinate evaluations
  have hli : LinearIndependent F vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Helper: evaluate hg at any coordinate k
    have eval_k : ∀ k : EBlockIdx E, ∑ idx : BIdx, g idx * vec idx k = 0 := by
      intro k
      have hk := congrFun hg k
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
    -- 1. Evaluate at none (v*): only Sum.inl () is nonzero
    have hg_v : g (Sum.inl ()) = 0 := by
      have h0 := eval_k none
      rw [Finset.sum_eq_single (Sum.inl ())] at h0
      · simpa [vec] using h0
      · rintro (⟨⟩ | ⟨p | ⟨e | u⟩⟩) _ hne
        · exact absurd rfl hne
        · simp [vec]
        · simp [vec]
        · simp [vec]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- 2. Evaluate at cross pair (p.1.1, p.1.2)
    have hg_cross : ∀ p : {p : V × V // p ∈ AE ×ˢ (E \ AE)}, g (Sum.inr (Sum.inl p)) = 0 := by
      intro p
      have hp1 : p.1.1 ∈ AE := (Finset.mem_product.mp p.2).1
      have hp2 : p.1.2 ∈ E \ AE := (Finset.mem_product.mp p.2).2
      have hp1E : p.1.1 ∈ E := (Finset.mem_inter.mp hp1).2
      have hp2E : p.1.2 ∈ E := (Finset.mem_sdiff.mp hp2).1
      have hne_p : p.1.1 ≠ p.1.2 := fun h => (Finset.mem_sdiff.mp hp2).2 (h ▸ hp1)
      let eP : {e : Finset V // e ∈ E.powersetCard 2} :=
        ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr ⟨fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hp1E; exact hp2E, Finset.card_pair hne_p⟩⟩
      have h0 := eval_k (some (Sum.inl eP))
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl p))] at h0
      · simpa [vec, eP] using h0
      · rintro (⟨⟩ | ⟨q | ⟨e | u⟩⟩) _ hne
        · simp [vec]
        · have hne_pair : ({q.1.1, q.1.2} : Finset V) ≠ {p.1.1, p.1.2} := by
            intro heq
            have hq1 : q.1.1 ∈ AE := (Finset.mem_product.mp q.2).1
            have hq2 : q.1.2 ∈ E \ AE := (Finset.mem_product.mp q.2).2
            have h1 : q.1.1 ∈ ({p.1.1, p.1.2} : Finset V) := heq ▸ (by simp)
            have h2 : q.1.2 ∈ ({p.1.1, p.1.2} : Finset V) := heq ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            have hfst : q.1.1 = p.1.1 := by
              rcases h1 with h | h; exact h
              exact absurd (h ▸ hq1) (Finset.mem_sdiff.mp hp2).2
            have hsnd : q.1.2 = p.1.2 := by
              rcases h2 with h | h
              · exact absurd (h ▸ hp1) (Finset.mem_sdiff.mp hq2).2
              · exact h
            exact hne (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (Prod.ext hfst hsnd)))
          have hsub_ne : ∀ h, (⟨{q.1.1, q.1.2}, h⟩ : {e : Finset V // e ∈ E.powersetCard 2}) ≠ eP :=
            fun _ h => hne_pair (congrArg Subtype.val h)
          simp [vec, eP, Pi.single_apply, hsub_ne]
        · have hne_pair : e.1 ≠ {p.1.1, p.1.2} := by
            intro heq
            have hp2_in_e : p.1.2 ∈ e.1 := heq ▸ (by simp)
            exact (Finset.mem_sdiff.mp hp2).2 ((Finset.mem_powersetCard.mp e.2).1 hp2_in_e)
          have hsub_ne : ∀ h, (⟨e.1, h⟩ : {e : Finset V // e ∈ E.powersetCard 2}) ≠ eP :=
            fun _ h => hne_pair (congrArg Subtype.val h)
          simp [vec, eP, Pi.single_apply, hsub_ne]
        · simp [vec]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- 3. Evaluate at internal pair e
    have hg_int : ∀ e : {e : Finset V // e ∈ AE.powersetCard 2}, g (Sum.inr (Sum.inr (Sum.inl e))) = 0 := by
      intro e
      let eE : {e : Finset V // e ∈ E.powersetCard 2} :=
        ⟨e.1, Finset.mem_powersetCard.mpr
          ⟨(Finset.mem_powersetCard.mp e.2).1.trans Finset.inter_subset_right,
           (Finset.mem_powersetCard.mp e.2).2⟩⟩
      have h0 := eval_k (some (Sum.inl eE))
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inl e)))] at h0
      · simpa [vec, eE] using h0
      · rintro (⟨⟩ | ⟨p | ⟨e' | u⟩⟩) _ hne
        · simp [vec]
        · rw [hg_cross p, zero_mul]
        · have hne_e : e'.1 ≠ e.1 := fun h => hne (by congr 3; exact Subtype.ext h)
          have hsub_ne : ∀ h, (⟨e'.1, h⟩ : {e : Finset V // e ∈ E.powersetCard 2}) ≠ eE :=
            fun _ h => hne_e (congrArg (Subtype.val (p := fun x => x ∈ E.powersetCard 2)) h)
          simp [vec, eE, Pi.single_apply, hsub_ne]
        · simp [vec]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- 4. Evaluate at f_u for u ∈ AE.erase u₀
    have hg_f : ∀ u : {u : V // u ∈ AE.erase u₀}, g (Sum.inr (Sum.inr (Sum.inr u))) = 0 := by
      intro u
      have huE : u.1 ∈ E := (Finset.mem_inter.mp (Finset.mem_of_mem_erase u.2)).2
      have hune : u.1 ≠ u₀ := (Finset.mem_erase.mp u.2).1
      have h0 := eval_k (some (Sum.inr ⟨u.1, huE⟩))
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr u)))] at h0
      · have hne_sub : (⟨u₀, hu₀E⟩ : {x : V // x ∈ E}) ≠ ⟨u.1, huE⟩ :=
          fun h => hune (congrArg Subtype.val h).symm
        simpa [vec, Pi.single_apply, hne_sub] using h0
      · rintro (⟨⟩ | ⟨p | ⟨e | u'⟩⟩) _ hne
        · rw [hg_v, zero_mul]
        · rw [hg_cross p, zero_mul]
        · rw [hg_int e, zero_mul]
        · have hu'_ne : u'.1 ≠ u.1 := fun h => hne (by congr 3; exact Subtype.ext h)
          have hsub1 : ∀ h, (⟨u'.1, h⟩ : {x : V // x ∈ E}) ≠ ⟨u.1, huE⟩ :=
            fun _ h => hu'_ne (congrArg (Subtype.val (p := fun x => x ∈ E)) h)
          have hsub2 : (⟨u₀, hu₀E⟩ : {x : V // x ∈ E}) ≠ ⟨u.1, huE⟩ :=
            fun h => hune (congrArg Subtype.val h).symm
          simp [vec, Pi.single_apply, hsub1, hsub2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rintro (⟨⟩ | ⟨p | ⟨e | u⟩⟩)
    · exact hg_v
    · exact hg_cross p
    · exact hg_int e
    · exact hg_f u
  -- Step C: Compute finrank = Fintype.card BIdx = g_E(A)
  rw [← hspan_eq, finrank_span_eq_card hli]
  simp only [BIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe,
    Finset.card_product, Finset.card_powersetCard, Finset.card_erase_of_mem hu₀]
  have hle : AE.card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
  have hpos : 1 ≤ AE.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hsdiff : (E \ AE).card = E.card - AE.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
  rw [hsdiff]
  unfold csirmazProfile
  rw [← hAE_def]
  have hch := choose_two_le_mul hle
  have hc2 := two_mul_choose_two_int AE.card
  zify [hle, hpos, hch]
  linarith

/-- **Lemma 1 (Universal-Field Marked Realization of `g_U`):**
    For any field `F`, any finite set `U ⊆ V`, and any nonempty `E ⊆ U`, there exist
    a finite-dimensional `F`-vector space `W`, subspaces `(V_u)_{u ∈ U}` of `W`, and a
    nonzero vector `v* ∈ W` such that for every `A ⊆ V`:
    `dim_F (∑_{u ∈ A ∩ U} V_u) = g_U(A)` and `v* ∈ ∑_{u ∈ A ∩ U} V_u ↔ (A ∩ E).Nonempty`. -/
theorem marked_gU_rep (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (U E : Finset V) (hEU : E ⊆ U) (hEne : E.Nonempty) :
    ∃ (d : ℕ) (Vs : V → Submodule F (Fin d → F)) (vstar : Fin d → F),
      vstar ≠ 0 ∧
      (∀ u, u ∉ U → Vs u = ⊥) ∧
      (∀ A : Finset V,
        Module.finrank F (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) = csirmazProfile U A ∧
        (vstar ∈ (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) ↔ (A ∩ E).Nonempty)) := by
  classical
  -- Complementary block: singletons in U \ E and pairs in U.powersetCard 2 not contained in E
  let CIdx := {u : V // u ∈ U \ E} ⊕ {e : Finset V // e ∈ (U.powersetCard 2).filter (fun e => ¬ e ⊆ E)}
  let W := (EBlockIdx E → F) × (CIdx → F)
  let inl : (EBlockIdx E → F) →ₗ[F] W := LinearMap.inl F _ _
  let inr : (CIdx → F) →ₗ[F] W := LinearMap.inr F _ _
  let compSub : V → Submodule F (CIdx → F) := fun u =>
    Submodule.span F (
      {x : CIdx → F | ∃ (h : u ∈ U \ E), x = Pi.single (Sum.inl ⟨u, h⟩) 1} ∪
      {x : CIdx → F | ∃ (e : {e : Finset V // e ∈ (U.powersetCard 2).filter (fun e => ¬ e ⊆ E)}),
        u ∈ e.1 ∧ x = Pi.single (Sum.inr e) 1})
  let VsW : V → Submodule F W := fun u =>
    if u ∈ U then (eBlockSubspace F E u).map inl ⊔ (compSub u).map inr else ⊥
  let vstarW : W := inl (Pi.single none 1)
  have hvstar_ne : vstarW ≠ 0 := by
    intro h
    have h1 : (Pi.single (none : EBlockIdx E) (1 : F) : EBlockIdx E → F) none = 0 :=
      congrFun (Prod.ext_iff.mp h).1 none
    simp at h1
  -- Compute finrank of compSub on any A ⊆ V
  have hcomp_rank : ∀ A : Finset V,
      Module.finrank F (⨆ u ∈ A ∩ U, compSub u : Submodule F (CIdx → F)) =
        ((A ∩ (U \ E)).card) +
        (((U.powersetCard 2).filter (fun e => ¬ e ⊆ E)).filter (fun e => (A ∩ e).Nonempty)).card := by
    intro A
    -- Active basis indices S ⊆ CIdx
    let S : Finset CIdx :=
      Finset.univ.filter fun
        | Sum.inl u => u.1 ∈ A
        | Sum.inr e => (A ∩ e.1).Nonempty
    have hspan : (⨆ u ∈ A ∩ U, compSub u) =
        Submodule.span F (Set.range fun s : S => Pi.single s.1 (1 : F)) := by
      apply le_antisymm
      · refine iSup₂_le fun u hu => ?_
        have huA : u ∈ A := (Finset.mem_inter.mp hu).1
        simp only [compSub, Submodule.span_le]
        rintro x (⟨huS, rfl⟩ | ⟨e, hue, rfl⟩)
        · exact Submodule.subset_span ⟨⟨Sum.inl ⟨u, huS⟩, by simp [S, huA]⟩, rfl⟩
        · exact Submodule.subset_span ⟨⟨Sum.inr e, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨u, Finset.mem_inter.mpr ⟨huA, hue⟩⟩⟩, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨⟨idx, hidx⟩, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        rcases idx with u | e
        · have huU : u.1 ∈ U := (Finset.mem_sdiff.mp u.2).1
          exact Submodule.mem_iSup_of_mem u.1 (Submodule.mem_iSup_of_mem
            (Finset.mem_inter.mpr ⟨hidx, huU⟩)
            (Submodule.subset_span (Set.mem_union_left _ ⟨u.2, rfl⟩)))
        · obtain ⟨u, hu⟩ := hidx
          rw [Finset.mem_inter] at hu
          have huU : u ∈ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp e.2).1).1 hu.2
          exact Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem
            (Finset.mem_inter.mpr ⟨hu.1, huU⟩)
            (Submodule.subset_span (Set.mem_union_right _ ⟨e, hu.2, rfl⟩)))
    have hli : LinearIndependent F (fun s : S => (Pi.single s.1 (1 : F) : CIdx → F)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg s
      have h := congrFun hg s.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Finset.sum_eq_single s] at h
      · simpa using h
      · intro s' _ hne
        have hval : s'.1 ≠ s.1 := fun heq => hne (Subtype.ext heq)
        simp [Pi.single_apply, hval]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    -- Count S.card
    have hScard : S.card = (A ∩ (U \ E)).card +
        (((U.powersetCard 2).filter (fun e => ¬ e ⊆ E)).filter (fun e => (A ∩ e).Nonempty)).card := by
      have h1 : S = (Finset.univ.filter fun u : {u : V // u ∈ U \ E} => u.1 ∈ A).image Sum.inl ∪
          (Finset.univ.filter fun e : {e : Finset V // e ∈ (U.powersetCard 2).filter (fun e => ¬ e ⊆ E)} =>
            (A ∩ e.1).Nonempty).image Sum.inr := by
        ext x
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases x with u | e
        · exact ⟨fun h => Or.inl ⟨u, h, rfl⟩, by rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩); cases h; exact hu'; cases h⟩
        · exact ⟨fun h => Or.inr ⟨e, h, rfl⟩, by rintro (⟨_, _, h⟩ | ⟨e', he', h⟩); cases h; cases h; exact he'⟩
      rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rw [Finset.mem_image] at hx1 hx2; obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2; simp at h)]
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      congr 1
      · refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_inter.mpr ⟨hu, u.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro u hu; rw [Finset.mem_inter] at hu
          exact ⟨⟨u, hu.2⟩, by simp [hu.1], rfl⟩
      · refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact Finset.mem_filter.mpr ⟨e.2, he⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro e he; rw [Finset.mem_filter] at he
          exact ⟨⟨e, he.1⟩, by simp [he.2], rfl⟩
    exact hScard
  -- Now transport W to Fin d → F via finBasis
  let eW : W ≃ₗ[F] (Fin (Module.finrank F W) → F) := (Module.finBasis F W).equivFun
  refine ⟨Module.finrank F W, fun u => (VsW u).map eW.toLinearMap, eW vstarW, ?_, ?_, ?_⟩
  · intro h; exact hvstar_ne (eW.injective (by simpa using h))
  · intro u hu; simp [VsW, hu]
  · intro A
    have hmap : (⨆ u ∈ A, (VsW u).map eW.toLinearMap) = (⨆ u ∈ A, VsW u).map eW.toLinearMap := by
      simp [Submodule.map_iSup]
    rw [hmap, LinearEquiv.finrank_map_eq]
    have hmem_iff : eW vstarW ∈ (⨆ u ∈ A, VsW u).map eW.toLinearMap ↔ vstarW ∈ (⨆ u ∈ A, VsW u) := by
      constructor
      · rintro ⟨x, hx, hxe⟩; exact (eW.injective hxe) ▸ hx
      · intro h; exact ⟨vstarW, h, rfl⟩
    rw [hmem_iff]
    -- Split ⨆ u ∈ A, VsW u = (⨆ u ∈ A ∩ U, eBlock).map inl ⊔ (⨆ u ∈ A ∩ U, compSub).map inr
    have hsplit : (⨆ u ∈ A, VsW u) =
        (⨆ u ∈ A ∩ U, eBlockSubspace F E u).map inl ⊔ (⨆ u ∈ A ∩ U, compSub u).map inr := by
      have hAU : (⨆ u ∈ A, VsW u) = ⨆ u ∈ A ∩ U, ((eBlockSubspace F E u).map inl ⊔ (compSub u).map inr) := by
        apply le_antisymm
        · refine iSup₂_le fun u hu => ?_
          by_cases huU : u ∈ U
          · simp only [VsW, huU, ↓reduceDIte]
            exact le_biSup (fun u => (eBlockSubspace F E u).map inl ⊔ (compSub u).map inr)
              (Finset.mem_inter.mpr ⟨hu, huU⟩)
          · simp [VsW, huU]
        · refine iSup₂_le fun u hu => ?_
          have huA := (Finset.mem_inter.mp hu).1
          have huU := (Finset.mem_inter.mp hu).2
          calc (eBlockSubspace F E u).map inl ⊔ (compSub u).map inr = VsW u := by simp [VsW, huU]
            _ ≤ ⨆ u ∈ A, VsW u := le_biSup VsW huA
      rw [hAU]
      simp only [Submodule.map_iSup]
      exact biSup_sup_eq (A ∩ U) (fun u => (eBlockSubspace F E u).map inl) (fun u => (compSub u).map inr)
    rw [hsplit]
    have hdisj : (⨆ u ∈ A ∩ U, eBlockSubspace F E u).map inl ⊓
        (⨆ u ∈ A ∩ U, compSub u).map inr = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      obtain ⟨_, _, ha⟩ := Submodule.mem_map.mp hx₁
      obtain ⟨_, _, hb⟩ := Submodule.mem_map.mp hx₂
      exact Prod.ext (Prod.ext_iff.mp hb).1.symm (Prod.ext_iff.mp ha).2.symm
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq
      ((⨆ u ∈ A ∩ U, eBlockSubspace F E u).map inl) ((⨆ u ∈ A ∩ U, compSub u).map inr)
    rw [hdisj, finrank_bot, add_zero] at hfr
    have hinl : Function.Injective inl := fun _ _ h => (Prod.ext_iff.mp h).1
    have hinr : Function.Injective inr := fun _ _ h => (Prod.ext_iff.mp h).2
    have heb := eBlock_rank_and_mark F E (A ∩ U)
    have hAUE : (A ∩ U) ∩ E = A ∩ E := by
      ext x; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hEU h3⟩, h3⟩⟩
    constructor
    · rw [hfr, finrank_map_of_injective hinl, finrank_map_of_injective hinr,
          heb.1, hcomp_rank A]
      -- Verify csirmazProfile E (A ∩ U) + comp = csirmazProfile U A via ℝ cast + singletons/pairs!
      have hreal : ((csirmazProfile E (A ∩ U) + ((A ∩ (U \ E)).card +
          (((U.powersetCard 2).filter (fun e => ¬ e ⊆ E)).filter (fun e => (A ∩ e).Nonempty)).card) : ℕ) : ℝ) =
          (csirmazProfile U A : ℝ) := by
        push_cast
        have hEeq : csirmazProfile E (A ∩ U) = csirmazProfile E A := by
          simp [csirmazProfile, hAUE]
        rw [hEeq, csirmazProfile_eq_singletons_add_pairs E A, csirmazProfile_eq_singletons_add_pairs U A]
        have hsing_split : (∑ u ∈ U, hittingCoord {u} A) =
            (∑ u ∈ E, hittingCoord {u} A) + ((A ∩ (U \ E)).card : ℝ) := by
          have h1 := (sum_inter_add_sum_sdiff U E (fun u => hittingCoord {u} A)).symm
          rw [Finset.inter_eq_right.mpr hEU] at h1
          rw [h1]; congr 1
          simp only [hittingCoord_singleton, Finset.sum_boole]
          exact_mod_cast congrArg Finset.card
            (by ext x; simp [and_comm] : (U \ E).filter (· ∈ A) = A ∩ (U \ E))
        have hpair_split : (∑ e ∈ U.powersetCard 2, hittingCoord e A) =
            (∑ e ∈ E.powersetCard 2, hittingCoord e A) +
            ((((U.powersetCard 2).filter (fun e => ¬ e ⊆ E)).filter (fun e => (A ∩ e).Nonempty)).card : ℝ) := by
          have hsub_p : E.powersetCard 2 = (U.powersetCard 2).filter (fun e => e ⊆ E) := by
            ext e; simp only [Finset.mem_powersetCard, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans hEU, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
          have hd : Disjoint ((U.powersetCard 2).filter (fun e => e ⊆ E))
              ((U.powersetCard 2).filter (fun e => ¬ e ⊆ E)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hun : (U.powersetCard 2).filter (fun e => e ⊆ E) ∪
              (U.powersetCard 2).filter (fun e => ¬ e ⊆ E) = U.powersetCard 2 := by
            ext e; simp only [Finset.mem_union, Finset.mem_filter]
            by_cases h : e ⊆ E <;> simp [h]
          conv_lhs => rw [← hun]
          rw [Finset.sum_union hd, ← hsub_p]
          congr 1
          simp [hittingCoord, Finset.sum_boole]
        rw [hsing_split, hpair_split]; ring
      exact_mod_cast hreal
    · -- vstarW ∈ S₁.map inl ⊔ S₂.map inr ↔ Pi.single none 1 ∈ S₁ ↔ (A ∩ E).Nonempty
      rw [← hAUE, ← heb.2]
      constructor
      · intro hmem
        rw [Submodule.mem_sup] at hmem
        obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := hmem
        obtain ⟨x₁, hx₁, rfl⟩ := Submodule.mem_map.mp hy₁
        obtain ⟨x₂, _, rfl⟩ := Submodule.mem_map.mp hy₂
        have h1 : x₁ = Pi.single none 1 := by
          have hfst : x₁ + 0 = Pi.single none 1 := (Prod.ext_iff.mp hsum).1
          simpa only [add_zero] using hfst
        exact h1 ▸ hx₁
      · intro hmem
        exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hmem)

/-! ### 3. Lemma 2: Marked Realization and Kernel Duality for Signed Predicates -/

/-- Central binomial coefficient `b_r = C(r, ⌊r / 2⌋)`. -/
def centralBinom (r : ℕ) : ℕ := r.choose (r / 2)

/-- Maximal elements of a finite family of finsets form an antichain. -/
lemma isAntichain_maximal {α : Type*} [DecidableEq α] (S : Finset (Finset α)) :
    IsAntichain (· ⊆ ·)
      (SetLike.coe (S.filter fun A => ∀ B ∈ S, A ⊆ B → B = A)) := by
  intro A hA B hB hne hAB
  simp only [Finset.mem_coe, Finset.mem_filter] at hA hB
  exact hne (hA.2 B hB.1 hAB).symm

/-- Every element of a nonempty finset of finsets is contained in a maximal element. -/
lemma exists_maximal_superset {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) {A : Finset α} (hA : A ∈ S) :
    ∃ L ∈ S.filter (fun X => ∀ B ∈ S, X ⊆ B → B = X), A ⊆ L := by
  have hne : (S.filter (fun B => A ⊆ B)).Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, Finset.Subset.rfl⟩⟩
  obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image (S.filter (fun B => A ⊆ B)) Finset.card hne
  rw [Finset.mem_filter] at hLmem
  refine ⟨L, Finset.mem_filter.mpr ⟨hLmem.1, fun B hB hLB => ?_⟩, hLmem.2⟩
  have hB' : B ∈ S.filter (fun B => A ⊆ B) := Finset.mem_filter.mpr ⟨hB, hLmem.2.trans hLB⟩
  have hcle : B.card ≤ L.card := hLmax B hB'
  exact (Finset.eq_of_subset_of_card_le hLB hcle).symm

/-- Plain coordinate realization of `b · g_U(A)` for all `A ⊆ V` over any field `F`. -/
lemma plain_gU_rep (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (U : Finset V) (b : ℕ) :
    ∃ (d : ℕ) (Vs : V → Submodule F (Fin d → F)),
      (∀ u, u ∉ U → Vs u = ⊥) ∧
      (∀ A : Finset V,
        Module.finrank F (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) = b * csirmazProfile U A) := by
  classical
  let PIdx := Fin b × ({u : V // u ∈ U} ⊕ {e : Finset V // e ∈ U.powersetCard 2})
  let plainSub : V → Submodule F (PIdx → F) := fun u =>
    if hu : u ∈ U then
      Submodule.span F (
        {x | ∃ (j : Fin b), x = Pi.single (j, Sum.inl ⟨u, hu⟩) 1} ∪
        {x | ∃ (j : Fin b) (e : {e : Finset V // e ∈ U.powersetCard 2}), u ∈ e.1 ∧ x = Pi.single (j, Sum.inr e) 1})
    else ⊥
  let eW : (PIdx → F) ≃ₗ[F] (Fin (Module.finrank F (PIdx → F)) → F) :=
    (Module.finBasis F (PIdx → F)).equivFun
  refine ⟨Module.finrank F (PIdx → F), fun u => (plainSub u).map eW.toLinearMap, ?_, ?_⟩
  · intro u hu; simp [plainSub, hu]
  · intro A
    have hmap : (⨆ u ∈ A, (plainSub u).map eW.toLinearMap) = (⨆ u ∈ A, plainSub u).map eW.toLinearMap := by
      simp [Submodule.map_iSup]
    rw [hmap, LinearEquiv.finrank_map_eq]
    let S : Finset PIdx := Finset.univ.filter fun
      | (_, Sum.inl u) => u.1 ∈ A
      | (_, Sum.inr e) => (A ∩ e.1).Nonempty
    have hspan : (⨆ u ∈ A, plainSub u) =
        Submodule.span F (Set.range fun s : S => Pi.single s.1 (1 : F)) := by
      apply le_antisymm
      · refine iSup₂_le fun u huA => ?_
        by_cases huU : u ∈ U
        · simp only [plainSub, huU, ↓reduceDIte, Submodule.span_le]
          rintro x (⟨j, rfl⟩ | ⟨j, e, hue, rfl⟩)
          · exact Submodule.subset_span ⟨⟨(j, Sum.inl ⟨u, huU⟩), by simp [S, huA]⟩, rfl⟩
          · exact Submodule.subset_span ⟨⟨(j, Sum.inr e), by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨u, Finset.mem_inter.mpr ⟨huA, hue⟩⟩⟩, rfl⟩
        · simp [plainSub, huU]
      · rw [Submodule.span_le]
        rintro _ ⟨⟨⟨j, idx⟩, hidx⟩, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        rcases idx with u | e
        · refine Submodule.mem_iSup_of_mem u.1 (Submodule.mem_iSup_of_mem hidx ?_)
          simp only [plainSub, u.2, ↓reduceDIte]
          exact Submodule.subset_span (Set.mem_union_left _ ⟨j, rfl⟩)
        · obtain ⟨u, hu⟩ := hidx; rw [Finset.mem_inter] at hu
          have huU : u ∈ U := (Finset.mem_powersetCard.mp e.2).1 hu.2
          refine Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem hu.1 ?_)
          simp only [plainSub, huU, ↓reduceDIte]
          exact Submodule.subset_span (Set.mem_union_right _ ⟨j, e, hu.2, rfl⟩)
    have hli : LinearIndependent F (fun s : S => (Pi.single s.1 (1 : F) : PIdx → F)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg s
      have h := congrFun hg s.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Finset.sum_eq_single s] at h
      · simpa using h
      · intro s' _ hne
        have hval : s'.1 ≠ s.1 := fun heq => hne (Subtype.ext heq)
        simp [Pi.single_apply, hval]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    let S1 : Finset ({u : V // u ∈ U} ⊕ {e : Finset V // e ∈ U.powersetCard 2}) :=
      Finset.univ.filter fun
        | Sum.inl u => u.1 ∈ A
        | Sum.inr e => (A ∩ e.1).Nonempty
    have hS_prod : S = (Finset.univ : Finset (Fin b)) ×ˢ S1 := by
      ext ⟨j, idx⟩
      rw [Finset.mem_product]
      simp only [Finset.mem_univ, true_and]
      rcases idx with u | e <;> simp [S, S1]
    rw [hS_prod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hS1 : (S1.card : ℝ) = (csirmazProfile U A : ℝ) := by
      rw [csirmazProfile_eq_singletons_add_pairs]
      have hsplit : S1 = (Finset.univ.filter fun u : {u : V // u ∈ U} => u.1 ∈ A).image Sum.inl ∪
          (Finset.univ.filter fun e : {e : Finset V // e ∈ U.powersetCard 2} => (A ∩ e.1).Nonempty).image Sum.inr := by
        ext x
        simp only [S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases x with u | e
        · exact ⟨fun h => Or.inl ⟨u, h, rfl⟩, by rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩); cases h; exact hu'; cases h⟩
        · exact ⟨fun h => Or.inr ⟨e, h, rfl⟩, by rintro (⟨_, _, h⟩ | ⟨e', he', h⟩); cases h; cases h; exact he'⟩
      rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rw [Finset.mem_image] at hx1 hx2; obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2; simp at h)]
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      push_cast
      congr 1
      · simp only [hittingCoord_singleton, Finset.sum_boole]
        congr 1
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_filter.mpr ⟨u.2, hu⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro u hu; rw [Finset.mem_filter] at hu; exact ⟨⟨u, hu.1⟩, by simp [hu.2], rfl⟩
      · simp only [hittingCoord, Finset.sum_boole]
        congr 1
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact Finset.mem_filter.mpr ⟨e.2, he⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro e he; rw [Finset.mem_filter] at he; exact ⟨⟨e, he.1⟩, by simp [he.2], rfl⟩
    exact_mod_cast hS1

/-- **Lemma 2(a) (Marked Realization of `b_r g_U` for any monotone predicate `v`):**
    Given any family `Fam` with `∅ ∈ Fam` whose maximal losing sets have cardinality `≤ b`,
    there exist subspaces `(V_u)_{u ∈ U}` and nonzero `v*` realizing `b · g_U(A)` on ALL `A`
    and `v* ∈ ∑_{u ∈ A} V_u ↔ v(A) = 1` on `Fam`. -/
lemma marked_predicate_rep_general (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (U : Finset V) (v : Finset V → ℕ)
    (hv0 : v ∅ = 0) (hvmono : ∀ ⦃A B⦄, A ⊆ B → v A ≤ v B) (hv1 : ∀ A, v A ≤ 1)
    (hvU : ∀ A, v (A ∩ U) = v A)
    (Fam : Finset (Finset V)) (hFamSub : ∀ A ∈ Fam, A ⊆ U) (hEmptyFam : ∅ ∈ Fam)
    (b : ℕ)
    (hLcard : ((Fam.filter fun A => v A = 0).filter fun A =>
      ∀ B ∈ Fam.filter (fun A => v A = 0), A ⊆ B → B = A).card ≤ b) :
    ∃ (d : ℕ) (Vs : V → Submodule F (Fin d → F)) (vstar : Fin d → F),
      vstar ≠ 0 ∧
      (∀ u, u ∉ U → Vs u = ⊥) ∧
      (∀ A : Finset V, Module.finrank F (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) = b * csirmazProfile U A) ∧
      (∀ A ∈ Fam, vstar ∈ (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) ↔ v A = 1) := by
  classical
  set Los := Fam.filter (fun A => v A = 0)
  set MaxLos := Los.filter (fun A => ∀ B ∈ Los, A ⊆ B → B = A)
  have hLosNe : MaxLos.Nonempty := by
    have h0 : (∅ : Finset V) ∈ Los := Finset.mem_filter.mpr ⟨hEmptyFam, hv0⟩
    obtain ⟨L, hL, _⟩ := exists_maximal_superset Los h0
    exact ⟨L, hL⟩
  -- Case 1: U ∈ MaxLos (so v ≡ 0 on Fam)
  by_cases hUin : U ∈ MaxLos
  · obtain ⟨dp, Vp, hVp_out, hVp_rank⟩ := plain_gU_rep F U b
    let W := (Fin dp → F) × F
    let inl : (Fin dp → F) →ₗ[F] W := LinearMap.inl F _ _
    let VsW : V → Submodule F W := fun u => (Vp u).map inl
    let vstarW : W := (0, 1)
    let eW : W ≃ₗ[F] (Fin (Module.finrank F W) → F) := (Module.finBasis F W).equivFun
    refine ⟨Module.finrank F W, fun u => (VsW u).map eW.toLinearMap, eW vstarW, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := eW.injective (by simpa using h)
      exact one_ne_zero (Prod.ext_iff.mp h0).2
    · intro u hu; simp [VsW, hVp_out u hu]
    · intro A
      have hmap : (⨆ u ∈ A, (VsW u).map eW.toLinearMap) = (⨆ u ∈ A, VsW u).map eW.toLinearMap := by
        simp [Submodule.map_iSup]
      rw [hmap, LinearEquiv.finrank_map_eq]
      have hsub : (⨆ u ∈ A, VsW u) = (⨆ u ∈ A, Vp u).map inl := by simp [VsW, Submodule.map_iSup]
      have hinl : Function.Injective inl := fun _ _ h => (Prod.ext_iff.mp h).1
      rw [hsub, finrank_map_of_injective hinl, hVp_rank A]
    · intro A hA
      have hvA0 : v A = 0 := by
        have hAU := hFamSub A hA
        have hU0 : v U = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hUin).1).2
        have := hvmono hAU; omega
      have hnotmem : eW vstarW ∉ (⨆ u ∈ A, (VsW u).map eW.toLinearMap) := by
        have hmap : (⨆ u ∈ A, (VsW u).map eW.toLinearMap) = (⨆ u ∈ A, VsW u).map eW.toLinearMap := by
          simp [Submodule.map_iSup]
        rw [hmap]
        rintro ⟨x, hx, hxe⟩
        rw [eW.injective hxe] at hx
        have hsub : (⨆ u ∈ A, VsW u) = (⨆ u ∈ A, Vp u).map inl := by simp [VsW, Submodule.map_iSup]
        rw [hsub] at hx
        obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hx
        have h2 : (0 : F) = 1 := (Prod.ext_iff.mp hy).2
        exact zero_ne_one h2
      simp [hnotmem, hvA0]
  -- Case 2: U ∉ MaxLos, so E_L := U \ L is nonempty for every L ∈ MaxLos!
  have hEL_ne : ∀ L ∈ MaxLos, (U \ L).Nonempty := by
    intro L hL
    rw [Finset.sdiff_nonempty]
    intro hUL
    have hLU : L ⊆ U := hFamSub L (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1
    exact hUin (Finset.Subset.antisymm hLU hUL ▸ hL)
  have hLrep : ∀ L : MaxLos, ∃ (dL : ℕ) (VsL : V → Submodule F (Fin dL → F)) (vL : Fin dL → F),
      vL ≠ 0 ∧ (∀ u, u ∉ U → VsL u = ⊥) ∧
      (∀ A : Finset V, Module.finrank F (⨆ u ∈ A, VsL u : Submodule F (Fin dL → F)) = csirmazProfile U A ∧
        (vL ∈ (⨆ u ∈ A, VsL u) ↔ (A ∩ (U \ L.1)).Nonempty)) :=
    fun L => marked_gU_rep F U (U \ L.1) Finset.sdiff_subset (hEL_ne L.1 L.2)
  choose dL VsL vL hvL_ne hvL_out hvL_prop using hLrep
  let rem := b - MaxLos.card
  obtain ⟨drem, Vrem, hVrem_out, hVrem_rank⟩ := plain_gU_rep F U rem
  let W := ((L : MaxLos) → (Fin (dL L) → F)) × (Fin drem → F)
  let inl : ((L : MaxLos) → (Fin (dL L) → F)) →ₗ[F] W := LinearMap.inl F _ _
  let inr : (Fin drem → F) →ₗ[F] W := LinearMap.inr F _ _
  let VsW : V → Submodule F W := fun u =>
    (Submodule.pi Set.univ fun L => VsL L u).map inl ⊔ (Vrem u).map inr
  let vstarW : W := (fun L => vL L, 0)
  have hvstar_ne : vstarW ≠ 0 := by
    intro h
    obtain ⟨L₀, hL₀⟩ := hLosNe
    have h1 := congrFun (Prod.ext_iff.mp h).1 ⟨L₀, hL₀⟩
    exact hvL_ne ⟨L₀, hL₀⟩ h1
  let eW : W ≃ₗ[F] (Fin (Module.finrank F W) → F) := (Module.finBasis F W).equivFun
  have hpi_sup_eq : ∀ A : Finset V,
      (⨆ u ∈ A, Submodule.pi Set.univ fun L => VsL L u) =
      Submodule.pi Set.univ fun L => ⨆ u ∈ A, VsL L u := by
    intro A
    apply le_antisymm
    · refine iSup₂_le fun u hu => Submodule.pi_mono fun L _ => le_biSup (fun u => VsL L u) hu
    · intro x hx
      have hdecomp : x = ∑ L : MaxLos, LinearMap.single F (fun L : MaxLos => Fin (dL L) → F) L (x L) := by
        ext L k
        simp only [Finset.sum_apply, LinearMap.coe_single, Pi.single_apply]
        rw [Finset.sum_eq_single L]
        · simp
        · intro L' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ L) h
      rw [hdecomp]
      refine Submodule.sum_mem _ fun L _ => ?_
      have hxL : x L ∈ ⨆ u ∈ A, VsL L u := hx L trivial
      have hmap_le : (⨆ u ∈ A, VsL L u).map (LinearMap.single F (fun L : MaxLos => Fin (dL L) → F) L) ≤
          ⨆ u ∈ A, Submodule.pi Set.univ fun L' => VsL L' u := by
        rw [Submodule.map_iSup]; refine iSup_le fun u => ?_
        rw [Submodule.map_iSup]; refine iSup_le fun hu => ?_
        refine (le_biSup (fun u => Submodule.pi Set.univ fun L' => VsL L' u) hu).trans' ?_
        rintro _ ⟨y, hy, rfl⟩ L' _
        simp only [LinearMap.coe_single]
        by_cases hLL : L' = L
        · subst hLL; simpa using hy
        · simp [Pi.single_apply, hLL]
      exact hmap_le (Submodule.mem_map_of_mem hxL)
  have hVsW_sup : ∀ A : Finset V,
      (⨆ u ∈ A, VsW u) =
      (Submodule.pi Set.univ fun L => ⨆ u ∈ A, VsL L u).map inl ⊔ (⨆ u ∈ A, Vrem u).map inr := by
    intro A
    calc (⨆ u ∈ A, VsW u)
      _ = (⨆ u ∈ A, (Submodule.pi Set.univ fun L => VsL L u).map inl) ⊔
          (⨆ u ∈ A, (Vrem u).map inr) := biSup_sup_eq A _ _
      _ = (⨆ u ∈ A, Submodule.pi Set.univ fun L => VsL L u).map inl ⊔
          (⨆ u ∈ A, Vrem u).map inr := by simp only [Submodule.map_iSup]
      _ = _ := by rw [hpi_sup_eq A]
  refine ⟨Module.finrank F W, fun u => (VsW u).map eW.toLinearMap, eW vstarW, ?_, ?_, ?_, ?_⟩
  · intro h; exact hvstar_ne (eW.injective (by simpa using h))
  · intro u hu
    have hpi0 : (Submodule.pi Set.univ fun L => VsL L u) = ⊥ := by
      rw [eq_bot_iff]; intro x hx; ext L k
      have : x L ∈ VsL L u := hx L trivial
      rw [hvL_out L u hu, Submodule.mem_bot] at this; simp [this]
    simp [VsW, hpi0, hVrem_out u hu]
  · intro A
    have hmap : (⨆ u ∈ A, (VsW u).map eW.toLinearMap) = (⨆ u ∈ A, VsW u).map eW.toLinearMap := by
      simp [Submodule.map_iSup]
    rw [hmap, LinearEquiv.finrank_map_eq, hVsW_sup A]
    have hdisj : (Submodule.pi Set.univ fun L => ⨆ u ∈ A, VsL L u).map inl ⊓
        (⨆ u ∈ A, Vrem u).map inr = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      obtain ⟨_, _, ha⟩ := Submodule.mem_map.mp hx₁
      obtain ⟨_, _, hb⟩ := Submodule.mem_map.mp hx₂
      exact Prod.ext (Prod.ext_iff.mp hb).1.symm (Prod.ext_iff.mp ha).2.symm
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq
      ((Submodule.pi Set.univ fun L => ⨆ u ∈ A, VsL L u).map inl) ((⨆ u ∈ A, Vrem u).map inr)
    rw [hdisj, finrank_bot, add_zero] at hfr
    have hinl : Function.Injective inl := fun _ _ h => (Prod.ext_iff.mp h).1
    have hinr : Function.Injective inr := fun _ _ h => (Prod.ext_iff.mp h).2
    rw [hfr, finrank_map_of_injective hinl, finrank_map_of_injective hinr, hVrem_rank A]
    have hpi_fr : Module.finrank F (Submodule.pi Set.univ fun L => ⨆ u ∈ A, VsL L u) =
        MaxLos.card * csirmazProfile U A := by
      let ePi : (Submodule.pi Set.univ fun L => ⨆ u ∈ A, VsL L u) ≃ₗ[F]
          ((L : MaxLos) → (⨆ u ∈ A, VsL L u : Submodule F (Fin (dL L) → F))) :=
        { toFun := fun x L => ⟨x.1 L, x.2 L trivial⟩
          invFun := fun f => ⟨fun L => (f L).1, fun L _ => (f L).2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype]
      simp [fun L => (hvL_prop L A).1, Fintype.card_coe]
    rw [hpi_fr, ← add_mul, Nat.add_sub_of_le hLcard]
  · intro A hA
    have hmap : (⨆ u ∈ A, (VsW u).map eW.toLinearMap) = (⨆ u ∈ A, VsW u).map eW.toLinearMap := by
      simp [Submodule.map_iSup]
    rw [hmap]
    have hmem_iff : eW vstarW ∈ (⨆ u ∈ A, VsW u).map eW.toLinearMap ↔ vstarW ∈ (⨆ u ∈ A, VsW u) :=
      ⟨fun ⟨x, hx, hxe⟩ => (eW.injective hxe) ▸ hx, fun h => ⟨vstarW, h, rfl⟩⟩
    rw [hmem_iff, hVsW_sup A]
    have hv_iff : vstarW ∈ (Submodule.pi Set.univ fun L => ⨆ u ∈ A, VsL L u).map inl ⊔
        (⨆ u ∈ A, Vrem u).map inr ↔ ∀ L : MaxLos, (A ∩ (U \ L.1)).Nonempty := by
      constructor
      · intro hmem L
        rw [Submodule.mem_sup] at hmem
        obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := hmem
        obtain ⟨x₁, hx₁, rfl⟩ := Submodule.mem_map.mp hy₁
        obtain ⟨x₂, _, rfl⟩ := Submodule.mem_map.mp hy₂
        have hx1 : x₁ = fun L => vL L := by
          have hfst : x₁ + 0 = fun L => vL L := (Prod.ext_iff.mp hsum).1
          simpa only [add_zero] using hfst
        rw [hx1] at hx₁
        exact (hvL_prop L A).2.mp (hx₁ L trivial)
      · intro hall
        exact Submodule.mem_sup_left (Submodule.mem_map_of_mem fun L _ => (hvL_prop L A).2.mpr (hall L))
    rw [hv_iff]
    constructor
    · intro hall
      by_contra hvne1
      have hv0A : v A = 0 := by have := hv1 A; omega
      have hALos : A ∈ Los := Finset.mem_filter.mpr ⟨hA, hv0A⟩
      obtain ⟨L, hL, hAL⟩ := exists_maximal_superset Los hALos
      obtain ⟨x, hx⟩ := hall ⟨L, hL⟩
      rw [Finset.mem_inter, Finset.mem_sdiff] at hx
      exact hx.2.2 (hAL hx.1)
    · intro hv1A L
      have hnot : ¬ A ⊆ L.1 := by
        intro hAL
        have hL0 : v L.1 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp L.2).1).2
        have := hvmono hAL; omega
      obtain ⟨x, hxA, hxL⟩ := Finset.not_subset.mp hnot
      exact ⟨x, Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨hFamSub A hA hxA, hxL⟩⟩⟩

/-- Sperner bound on maximal losing sets of a union-closed family `𝓕_U = {⋃_{i ∈ I} B_i}`. -/
lemma card_maximal_losing_le_centralBinom {V : Type*} [DecidableEq V] {r : ℕ}
    (B : Fin r → Finset V) (v : Finset V → ℕ) :
    let Fam := Finset.univ.image (fun I : Finset (Fin r) => I.biUnion B)
    let Los := Fam.filter (fun A => v A = 0)
    (Los.filter fun A => ∀ X ∈ Los, A ⊆ X → X = A).card ≤ centralBinom r := by
  classical
  intro Fam Los
  set MaxLos := Los.filter (fun A => ∀ X ∈ Los, A ⊆ X → X = A)
  -- Pick one I_L ⊆ Fin r with I_L.biUnion B = L for each L ∈ MaxLos
  have hex : ∀ L ∈ MaxLos, ∃ I : Finset (Fin r), I.biUnion B = L := by
    intro L hL
    have hLF : L ∈ Fam := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1
    obtain ⟨I, _, hI⟩ := Finset.mem_image.mp hLF
    exact ⟨I, hI⟩
  let pickI : MaxLos → Finset (Fin r) := fun L => (hex L.1 L.2).choose
  have hpickI : ∀ L : MaxLos, (pickI L).biUnion B = L.1 := fun L => (hex L.1 L.2).choose_spec
  have hinj : Function.Injective pickI := by
    intro L₁ L₂ heq
    apply Subtype.ext
    rw [← hpickI L₁, ← hpickI L₂, heq]
  let A_idx : Finset (Finset (Fin r)) := Finset.univ.image pickI
  have hAnti : IsAntichain (· ⊆ ·) (SetLike.coe A_idx) := by
    intro I₁ hI₁ I₂ hI₂ hne hsub
    simp only [A_idx, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hI₁ hI₂
    obtain ⟨L₁, rfl⟩ := hI₁
    obtain ⟨L₂, rfl⟩ := hI₂
    have hLsub : L₁.1 ⊆ L₂.1 := by
      rw [← hpickI L₁, ← hpickI L₂]
      exact Finset.biUnion_subset_biUnion_of_subset_left B hsub
    have hEq : L₂.1 = L₁.1 := (Finset.mem_filter.mp L₁.2).2 L₂.1 (Finset.mem_filter.mp L₂.2).1 hLsub
    exact hne (congrArg pickI (Subtype.ext hEq.symm))
  have hsperner := hAnti.sperner
  rw [Fintype.card_fin] at hsperner
  calc MaxLos.card = Fintype.card MaxLos := (Fintype.card_coe MaxLos).symm
    _ = A_idx.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ r.choose (r / 2) := hsperner

/-- **Lemma 2(a) (Official Statement):** Marked realization of `b_r g_U` for `v` on `𝓕_U`. -/
theorem signed_predicate_marked_rep (F : Type*) [Field F] {r : ℕ}
    {V : Type*} [DecidableEq V]
    (U : Finset V) (v : Finset V → ℕ)
    (hv0 : v ∅ = 0) (hvmono : ∀ ⦃A B⦄, A ⊆ B → v A ≤ v B) (hv1 : ∀ A, v A ≤ 1)
    (hvU : ∀ A, v (A ∩ U) = v A)
    (B : Fin r → Finset V) (hBU : ∀ i, B i ⊆ U) :
    let Fam := Finset.univ.image (fun I : Finset (Fin r) => I.biUnion B)
    ∃ (d : ℕ) (Vs : V → Submodule F (Fin d → F)) (vstar : Fin d → F),
      vstar ≠ 0 ∧
      (∀ u, u ∉ U → Vs u = ⊥) ∧
      (∀ A : Finset V, Module.finrank F (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) =
        centralBinom r * csirmazProfile U A) ∧
      (∀ A ∈ Fam, vstar ∈ (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) ↔ v A = 1) := by
  intro Fam
  refine marked_predicate_rep_general F U v hv0 hvmono hv1 hvU Fam ?_ ?_ (centralBinom r)
    (card_maximal_losing_le_centralBinom B v)
  · intro A hA
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.biUnion_subset.mpr fun i _ => hBU i
  · exact Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp⟩

/-- Quotienting by a 1-dimensional line `⟨v*⟩` subtracts `1_{v* ∈ S}` from `finrank S`. -/
lemma finrank_quotient_line {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (vstar : W) (hv : vstar ≠ 0) (S : Submodule F W) [Decidable (vstar ∈ S)] :
    Module.finrank F (S.map (F ∙ vstar).mkQ) =
      Module.finrank F S - (if vstar ∈ S then 1 else 0) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker ((F ∙ vstar).mkQ.domRestrict S)
  have hrange : LinearMap.range ((F ∙ vstar).mkQ.domRestrict S) = S.map (F ∙ vstar).mkQ := by
    ext y; simp [Submodule.mem_map]
  have hker_eq : Module.finrank F (LinearMap.ker ((F ∙ vstar).mkQ.domRestrict S)) =
      Module.finrank F (S ⊓ (F ∙ vstar) : Submodule F W) := by
    let e : LinearMap.ker ((F ∙ vstar).mkQ.domRestrict S) ≃ₗ[F] (S ⊓ (F ∙ vstar) : Submodule F W) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          have := x.2
          rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] at this
          exact this⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
          rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq e
  rw [hrange, hker_eq] at hrn
  have hinf : Module.finrank F (S ⊓ (F ∙ vstar) : Submodule F W) = if vstar ∈ S then 1 else 0 := by
    by_cases hmem : vstar ∈ S
    · have hle : (F ∙ vstar) ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      rw [inf_of_le_right hle, finrank_span_singleton hv]
      simp [hmem]
    · have hbot : S ⊓ (F ∙ vstar) = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxS, hxv⟩
        have hxv' : x ∈ F ∙ vstar := hxv
        rw [Submodule.mem_span_singleton] at hxv'
        obtain ⟨c, rfl⟩ := hxv'
        by_cases hc : c = 0
        · simp [hc]
        · exfalso
          have : vstar ∈ S := by
            have := S.smul_mem c⁻¹ hxS
            simpa [inv_smul_smul₀ hc] using this
          exact hmem this
      rw [hbot, finrank_bot]; simp [hmem]
  rw [hinf] at hrn
  omega

/-- Negative sign (`σ = -1`) case of Lemma 2(b) on any family `Fam` with `|MaxLos| ≤ b`. -/
lemma signed_predicate_neg_rep_general (F : Type*) [Field F] {V : Type*} [DecidableEq V]
    (U : Finset V) (v : Finset V → ℕ)
    (hv0 : v ∅ = 0) (hvmono : ∀ ⦃A B⦄, A ⊆ B → v A ≤ v B) (hv1 : ∀ A, v A ≤ 1)
    (hvU : ∀ A, v (A ∩ U) = v A)
    (Fam : Finset (Finset V)) (hFamSub : ∀ A ∈ Fam, A ⊆ U) (hEmptyFam : ∅ ∈ Fam)
    (b : ℕ)
    (hLcard : ((Fam.filter fun A => v A = 0).filter fun A =>
      ∀ B ∈ Fam.filter (fun A => v A = 0), A ⊆ B → B = A).card ≤ b) :
    ∃ (d : ℕ) (Vs : V → Submodule F (Fin d → F)),
      (∀ u, u ∉ U → Vs u = ⊥) ∧
      (∀ u ∈ U, Module.finrank F (Vs u) ≤ b * U.card) ∧
      (∀ A ∈ Fam, Module.finrank F (⨆ u ∈ A, Vs u : Submodule F (Fin d → F)) =
        b * csirmazProfile U A - v A) := by
  obtain ⟨d, Vs, vstar, hv_ne, hVout, hVrank, hVmark⟩ :=
    marked_predicate_rep_general F U v hv0 hvmono hv1 hvU Fam hFamSub hEmptyFam b hLcard
  let Q := (Fin d → F) ⧸ (F ∙ vstar)
  let q : (Fin d → F) →ₗ[F] Q := (F ∙ vstar).mkQ
  let eQ : Q ≃ₗ[F] (Fin (Module.finrank F Q) → F) := (Module.finBasis F Q).equivFun
  refine ⟨Module.finrank F Q, fun u => ((Vs u).map q).map eQ.toLinearMap, ?_, ?_, ?_⟩
  · intro u hu; simp [hVout u hu]
  · intro u hu
    classical
    rw [LinearEquiv.finrank_map_eq, finrank_quotient_line vstar hv_ne]
    have h1 := hVrank {u}
    have hsup : (⨆ v ∈ ({u} : Finset V), Vs v) = Vs u := by simp
    rw [hsup, csirmazProfile_singleton hu] at h1
    omega
  · intro A hA
    classical
    have hmap1 : (⨆ u ∈ A, ((Vs u).map q).map eQ.toLinearMap) =
        ((⨆ u ∈ A, Vs u).map q).map eQ.toLinearMap := by
      simp [Submodule.map_iSup]
    rw [hmap1, LinearEquiv.finrank_map_eq, finrank_quotient_line vstar hv_ne, hVrank A]
    congr 1
    by_cases hvA : v A = 1
    · have hm := (hVmark A hA).mpr hvA; simp [hm, hvA]
    · have hvA0 : v A = 0 := by have := hv1 A; omega
      have hm : vstar ∉ (⨆ u ∈ A, Vs u) := fun h => hvA ((hVmark A hA).mp h)
      simp [hm, hvA0]

/-- Quadratic identity used in Lemma 2(b) kernel duality:
    `t |A| - g_U(U) + g_U(U \ A) = g_U(A) - |A|` (in `ℤ`) for `A ⊆ U`. -/
lemma csirmaz_kernel_duality_int {V : Type*} [DecidableEq V] {U A : Finset V} (hAU : A ⊆ U) :
    (U.card : ℤ) * (A.card : ℤ) - (csirmazProfile U U : ℤ) + (csirmazProfile U (U \ A) : ℤ) =
      (csirmazProfile U A : ℤ) - (A.card : ℤ) := by
  have h1 := csirmazProfile_int_cast U U
  have h2 := csirmazProfile_int_cast U (U \ A)
  have h3 := csirmazProfile_int_cast U A
  rw [Finset.inter_self] at h1
  rw [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h2
  rw [Finset.inter_eq_left.mpr hAU] at h3
  have hsdiff : (U \ A).card = U.card - A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAU]
  have hle : A.card ≤ U.card := Finset.card_le_card hAU
  have hcU := two_mul_choose_two_int U.card
  have hcA := two_mul_choose_two_int A.card
  have hcD := two_mul_choose_two_int (U \ A).card
  have hsdiff_z : ((U \ A).card : ℤ) = (U.card : ℤ) - (A.card : ℤ) := by
    rw [hsdiff, Nat.cast_sub hle]
  rw [hsdiff_z] at h2 hcD
  linarith

/-- **Lemma 2(b) (Signed Predicates for both `σ = -1` and `σ = +1`):**
    For any field `F`, `r ≥ 1`, `U ⊆ V`, monotone `v` on `U` with `v(∅) = 0`, and `B₁, ..., Bᵣ ⊆ U`,
    both `b_r g_U(A) - v(A)` and `b_r g_U(A) + v(A)` are linearly representable on `𝓕_U` over `F`. -/
theorem signed_predicate_rep (F : Type*) [Field F] {r : ℕ} (hr : 1 ≤ r)
    {V : Type*} [DecidableEq V]
    (U : Finset V) (σ : ℤ) (hσ : σ = -1 ∨ σ = 1)
    (v : Finset V → ℕ)
    (hv0 : v ∅ = 0) (hvmono : ∀ ⦃A B⦄, A ⊆ B → v A ≤ v B) (hv1 : ∀ A, v A ≤ 1)
    (hvU : ∀ A, v (A ∩ U) = v A)
    (B : Fin r → Finset V) (hBU : ∀ i, B i ⊆ U) :
    let Fam := Finset.univ.image (fun I : Finset (Fin r) => I.biUnion B)
    LinearRepOn F Fam (fun A => (centralBinom r : ℝ) * (csirmazProfile U A : ℝ) + (σ : ℝ) * (v A : ℝ)) := by
  classical
  intro Fam
  have hFamSub : ∀ A ∈ Fam, A ⊆ U := by
    intro A hA; obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.biUnion_subset.mpr fun i _ => hBU i
  have hEmptyFam : ∅ ∈ Fam := Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp⟩
  have hbr_pos : 1 ≤ centralBinom r := Nat.choose_pos (Nat.div_le_self r 2)
  rcases hσ with rfl | rfl
  · -- Negative sign: σ = -1
    obtain ⟨d, Vs, _, _, hrank⟩ := signed_predicate_neg_rep_general F U v hv0 hvmono hv1 hvU
      Fam hFamSub hEmptyFam (centralBinom r) (card_maximal_losing_le_centralBinom B v)
    refine ⟨d, Vs, fun A hA => ?_⟩
    rw [hrank A hA]
    have hv_le_g : v A ≤ centralBinom r * csirmazProfile U A := by
      by_cases hA0 : A = ∅
      · rw [hA0, hv0]; exact Nat.zero_le _
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
        have h1 : 1 ≤ csirmazProfile U A := by
          have hm := csirmazProfile_marginal_ge U (Finset.empty_subset A)
          rw [Finset.empty_inter, Finset.sdiff_empty, csirmazProfile_empty, Nat.sub_zero,
            Finset.inter_eq_left.mpr (hFamSub A hA)] at hm
          exact (Finset.one_le_card.mpr hAne).trans hm
        have hmul : 1 ≤ centralBinom r * csirmazProfile U A := Nat.mul_le_mul hbr_pos h1
        exact (hv1 A).trans hmul
    rw [Nat.cast_sub hv_le_g]
    push_cast; ring
  · -- Positive sign: σ = +1 (Kernel Duality!)
    by_cases hvU0 : v U = 0
    · -- Trivial case v ≡ 0 on U
      have hplain := (LinearRepOn.of_csirmazProfile F Fam U).smul_nat (centralBinom r)
      refine hplain.congr fun A hA => ?_
      have hvA0 : v A = 0 := by have := hvmono (hFamSub A hA); omega
      simp [hvA0]
    · have hvU1 : v U = 1 := by have := hv1 U; omega
      -- Dual predicate v*(X) := 1 - v(U \ (X ∩ U))
      let vstar : Finset V → ℕ := fun X => 1 - v (U \ (X ∩ U))
      have hvs0 : vstar ∅ = 0 := by simp [vstar, hvU1]
      have hvs1 : ∀ X, vstar X ≤ 1 := fun X => by dsimp [vstar]; omega
      have hvs_mono : ∀ ⦃X Y⦄, X ⊆ Y → vstar X ≤ vstar Y := by
        intro X Y hXY
        dsimp [vstar]
        have hsub : U \ (Y ∩ U) ⊆ U \ (X ∩ U) :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.inter_subset_inter_right hXY)
        have := hvmono hsub; omega
      have hvsU : ∀ X, vstar (X ∩ U) = vstar X := by
        intro X; dsimp [vstar]; rw [Finset.inter_assoc, Finset.inter_self]
      let FamC : Finset (Finset V) := insert ∅ (Fam.image (fun A => U \ A))
      have hFamCSub : ∀ X ∈ FamC, X ⊆ U := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hmem
        · exact Finset.empty_subset U
        · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hmem; exact Finset.sdiff_subset
      have hEmptyFamC : ∅ ∈ FamC := Finset.mem_insert_self _ _
      -- Sperner bound on maximal losing sets of (vstar, FamC)
      have hLcardC : ((FamC.filter fun X => vstar X = 0).filter fun X =>
          ∀ Y ∈ FamC.filter (fun X => vstar X = 0), X ⊆ Y → Y = X).card ≤ centralBinom r := by
        set LosC := FamC.filter (fun X => vstar X = 0)
        set MaxLosC := LosC.filter (fun X => ∀ Y ∈ LosC, X ⊆ Y → Y = X)
        by_cases honly0 : MaxLosC ⊆ {∅}
        · exact (Finset.card_le_card honly0).trans (by simpa using hbr_pos)
        · -- Every L ∈ MaxLosC is nonempty (since if ∅ ∈ MaxLosC, it would be the only element)
          have hne_all : ∀ L ∈ MaxLosC, L ≠ ∅ := by
            intro L hL hL0
            apply honly0
            intro M hM
            rw [Finset.mem_singleton]
            by_contra hM0
            have := (Finset.mem_filter.mp hL).2 M (Finset.mem_filter.mp hM).1 (hL0 ▸ Finset.empty_subset M)
            exact hM0 (hL0 ▸ this)
          -- So every L ∈ MaxLosC has the form U \ (I_L.biUnion B) for some I_L ⊆ Fin r
          have hex : ∀ L ∈ MaxLosC, ∃ I : Finset (Fin r), U \ (I.biUnion B) = L := by
            intro L hL
            have hLF : L ∈ FamC := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1
            rcases Finset.mem_insert.mp hLF with rfl | hmem
            · exact absurd rfl (hne_all ∅ hL)
            · obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hmem
              obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hAF
              exact ⟨I, rfl⟩
          let pickI : MaxLosC → Finset (Fin r) := fun L => (hex L.1 L.2).choose
          have hpickI : ∀ L : MaxLosC, U \ (pickI L).biUnion B = L.1 := fun L => (hex L.1 L.2).choose_spec
          have hinj : Function.Injective pickI := by
            intro L₁ L₂ heq
            apply Subtype.ext
            rw [← hpickI L₁, ← hpickI L₂, heq]
          let A_idx : Finset (Finset (Fin r)) := Finset.univ.image pickI
          have hAnti : IsAntichain (· ⊆ ·) (SetLike.coe A_idx) := by
            intro I₁ hI₁ I₂ hI₂ hne hsub
            simp only [A_idx, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hI₁ hI₂
            obtain ⟨L₁, rfl⟩ := hI₁; obtain ⟨L₂, rfl⟩ := hI₂
            have hLsub : L₂.1 ⊆ L₁.1 := by
              rw [← hpickI L₁, ← hpickI L₂]
              exact Finset.sdiff_subset_sdiff Finset.Subset.rfl
                (Finset.biUnion_subset_biUnion_of_subset_left B hsub)
            have hEq : L₁.1 = L₂.1 := (Finset.mem_filter.mp L₂.2).2 L₁.1 (Finset.mem_filter.mp L₁.2).1 hLsub
            exact hne (congrArg pickI (Subtype.ext hEq))
          have hsperner := hAnti.sperner
          rw [Fintype.card_fin] at hsperner
          calc MaxLosC.card = Fintype.card MaxLosC := (Fintype.card_coe MaxLosC).symm
            _ = A_idx.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
            _ ≤ r.choose (r / 2) := hsperner
      -- Apply negative-sign construction to (vstar, FamC)
      obtain ⟨dbar, Vbar, hVbar_out, hVbar_le, hVbar_rank⟩ :=
        signed_predicate_neg_rep_general F U vstar hvs0 hvs_mono hvs1 hvsU
          FamC hFamCSub hEmptyFamC (centralBinom r) hLcardC
      -- Coordinate-free kernel duality!
      set m := centralBinom r * U.card
      -- For each u ∈ U, pick a surjective map ψ_u : (Fin m → F) →ₗ[F] (Fin dbar → F) with range = Vbar u
      have hsurj : ∀ u : U, ∃ ψ : (Fin m → F) →ₗ[F] (Fin dbar → F), LinearMap.range ψ = Vbar u.1 := by
        intro u
        have hle : Module.finrank F (Vbar u.1) ≤ m := hVbar_le u.1 u.2
        let bV := Module.finBasis F (Vbar u.1)
        let proj : (Fin m → F) →ₗ[F] (Fin (Module.finrank F (Vbar u.1)) → F) :=
          { toFun := fun f i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let ψ : (Fin m → F) →ₗ[F] (Fin dbar → F) :=
          (Vbar u.1).subtype.comp (bV.equivFun.symm.toLinearMap.comp proj)
        refine ⟨ψ, ?_⟩
        apply le_antisymm
        · rintro _ ⟨f, rfl⟩; exact (bV.equivFun.symm _).2
        · intro y hy
          let g : Fin m → F := fun j =>
            if hj : j.1 < Module.finrank F (Vbar u.1) then bV.equivFun ⟨y, hy⟩ ⟨j.1, hj⟩ else 0
          refine ⟨g, ?_⟩
          have hg : (fun i : Fin (Module.finrank F (Vbar u.1)) => g ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) =
              bV.equivFun ⟨y, hy⟩ := by
            ext i; simp [g, i.2]
          change (bV.equivFun.symm (fun i => g ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)).1 = y
          rw [hg, LinearEquiv.symm_apply_apply]
      choose ψ hψ_range using hsurj
      -- Assemble Ψ : (U → Fin m → F) →ₗ[F] (Fin dbar → F)
      let E_dom := (u : U) → (Fin m → F)
      let Ψ : E_dom →ₗ[F] (Fin dbar → F) :=
        { toFun := fun x => ∑ u : U, ψ u (x u)
          map_add' := fun x y => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => map_add (ψ u) (x u) (y u)
          map_smul' := fun c x => by
            dsimp only [RingHom.id_apply]
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun u _ => map_smul (ψ u) c (x u) }
      let K : Submodule F E_dom := LinearMap.ker Ψ
      -- Projection π_u : K →ₗ[F] (Fin m → F) and its dual π_u.dualMap : Dual F (Fin m → F) →ₗ[F] Dual F K
      let π : (u : U) → K →ₗ[F] (Fin m → F) := fun u =>
        { toFun := fun x => x.1 u
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let Vdual : V → Submodule F (Module.Dual F K) := fun v =>
        if hv : v ∈ U then LinearMap.range (π ⟨v, hv⟩).dualMap else ⊥
      -- Compute finrank of ⨆ u ∈ A, Vdual u for any A ∈ Fam!
      have hdual_rep : LinearRepOn F Fam (fun A =>
          (centralBinom r : ℝ) * (csirmazProfile U A : ℝ) - (centralBinom r : ℝ) * (A.card : ℝ) + (v A : ℝ)) := by
        refine LinearRepOn.of_module (W := Module.Dual F K) Vdual fun A hA => ?_
        have hAU : A ⊆ U := hFamSub A hA
        -- Define π_A : K →ₗ[F] ((u : A) → Fin m → F)
        let πA : K →ₗ[F] ((u : A) → Fin m → F) :=
          { toFun := fun x u => x.1 ⟨u.1, hAU u.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        -- Step 1: ⨆ u ∈ A, Vdual u = LinearMap.range πA.dualMap
        have hsup_dual : (⨆ u ∈ A, Vdual u) = LinearMap.range πA.dualMap := by
          apply le_antisymm
          · refine iSup₂_le fun u hu => ?_
            have huU : u ∈ U := hAU hu
            simp only [Vdual, huU, ↓reduceDIte]
            rintro _ ⟨φ, rfl⟩
            let φA : Module.Dual F ((w : A) → Fin m → F) :=
              φ.comp (LinearMap.proj ⟨u, hu⟩)
            refine ⟨φA, ?_⟩
            ext x; rfl
          · rintro _ ⟨φA, rfl⟩
            -- Decompose φA as ∑ u : A, (φA ∘ single u) ∘ proj u
            have hdecomp : πA.dualMap φA =
                ∑ u : A, (π ⟨u.1, hAU u.2⟩).dualMap (φA.comp (LinearMap.single F (fun _ : A => Fin m → F) u)) := by
              ext x
              simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.comp_apply,
                ← map_sum]
              congr 1
              ext w j
              simp only [πA, π, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
                LinearMap.single_apply, Pi.single_apply]
              rw [Finset.sum_eq_single w]
              · simp
              · intro c _ hcw; simp [hcw.symm]
              · intro hw; exact absurd (Finset.mem_univ w) hw
            rw [hdecomp]
            refine Submodule.sum_mem _ fun u _ => ?_
            have hmem : (π ⟨u.1, hAU u.2⟩).dualMap (φA.comp (LinearMap.single F (fun _ : A => Fin m → F) u)) ∈
                Vdual u.1 := by
              simp only [Vdual, hAU u.2, ↓reduceDIte]
              exact LinearMap.mem_range_self _ _
            exact Submodule.mem_iSup_of_mem u.1 (Submodule.mem_iSup_of_mem u.2 hmem)
        rw [hsup_dual]
        -- Step 2: finrank (range πA.dualMap) = finrank (range πA)
        have hrank_dual : Module.finrank F (LinearMap.range πA.dualMap) =
            Module.finrank F (LinearMap.range πA) := by
          have hrn1 := LinearMap.finrank_range_add_finrank_ker πA.dualMap
          have hrn2 := LinearMap.finrank_range_add_finrank_ker πA
          -- ker (πA.dualMap) ≃ Dual F (codomain / range πA)
          have hker_dual : Module.finrank F (LinearMap.ker πA.dualMap) +
              Module.finrank F (LinearMap.range πA) =
              Module.finrank F ((u : A) → Fin m → F) := by
            have hker_eq : LinearMap.ker πA.dualMap = Submodule.dualAnnihilator (LinearMap.range πA) := by
              ext φ
              simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range]
              constructor
              · rintro hφ _ ⟨x, rfl⟩; exact DFunLike.congr_fun hφ x
              · intro hφ; ext x; exact hφ (πA x) ⟨x, rfl⟩
            rw [hker_eq, add_comm]
            exact Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range πA)
          rw [Subspace.dual_finrank_eq] at hrn1
          omega
        rw [hrank_dual]
        -- Step 3: finrank (range πA) = finrank K - finrank (ker πA)
        have hrnA := LinearMap.finrank_range_add_finrank_ker πA
        -- Step 4: finrank K = U.card * m - f(U)
        have hrnΨ := LinearMap.finrank_range_add_finrank_ker Ψ
        have hrangeΨ : LinearMap.range Ψ = ⨆ u ∈ U, Vbar u := by
          apply le_antisymm
          · rintro _ ⟨x, rfl⟩
            refine Submodule.sum_mem _ fun u _ => ?_
            have : ψ u (x u) ∈ Vbar u.1 := hψ_range u ▸ LinearMap.mem_range_self (ψ u) (x u)
            exact Submodule.mem_iSup_of_mem u.1 (Submodule.mem_iSup_of_mem u.2 this)
          · refine iSup₂_le fun u hu => ?_
            rw [← hψ_range ⟨u, hu⟩]
            rintro _ ⟨y, rfl⟩
            let x0 : E_dom := Pi.single (⟨u, hu⟩ : U) y
            refine ⟨x0, ?_⟩
            change (∑ w : U, ψ w (x0 w)) = ψ ⟨u, hu⟩ y
            rw [Finset.sum_eq_single ⟨u, hu⟩]
            · simp [x0]
            · intro w _ hne; simp [x0, Pi.single_apply, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hU_in_FamC : U ∈ FamC := by
          have : U = U \ ∅ := by simp
          rw [this]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hEmptyFam)
        have hfr_rangeΨ : Module.finrank F (LinearMap.range Ψ) =
            centralBinom r * csirmazProfile U U - vstar U := by
          rw [hrangeΨ, hVbar_rank U hU_in_FamC]
        have hfr_E : Module.finrank F E_dom = U.card * m := by
          simp [E_dom, Module.finrank_pi_fintype, Fintype.card_coe]
        -- Step 5: ker πA ≃ ker (Ψ restricted to U \ A)
        let E_c := (u : {x : V // x ∈ U \ A}) → (Fin m → F)
        let Ψc : E_c →ₗ[F] (Fin dbar → F) :=
          { toFun := fun x => ∑ u : {x : V // x ∈ U \ A}, ψ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩ (x u)
            map_add' := fun x y => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ => map_add (ψ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩) (x u) (y u)
            map_smul' := fun c x => by
              dsimp only [RingHom.id_apply]
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun u _ => map_smul (ψ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩) c (x u) }
        have hkerA_eq : Module.finrank F (LinearMap.ker πA) = Module.finrank F (LinearMap.ker Ψc) := by
          let eKer : LinearMap.ker πA ≃ₗ[F] LinearMap.ker Ψc :=
            { toFun := fun x => ⟨fun u => x.1.1 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩, by
                rw [LinearMap.mem_ker]
                have hxK : Ψ x.1.1 = 0 := x.1.2
                have hxA : ∀ (u : V) (hu : u ∈ A), x.1.1 ⟨u, hAU hu⟩ = 0 := fun u hu =>
                  congrFun x.2 ⟨u, hu⟩
                dsimp [Ψc]
                rw [← hxK]; dsimp [Ψ]
                symm
                refine Finset.sum_bij_ne_zero (fun u _ hnz => ⟨u.1,
                  Finset.mem_sdiff.mpr ⟨u.2, fun huA => hnz (by rw [hxA u.1 huA, map_zero])⟩⟩) ?_ ?_ ?_ ?_
                · intro _ _ _; exact Finset.mem_univ _
                · intro u₁ _ _ u₂ _ _ h; exact Subtype.ext (congrArg (Subtype.val (p := fun x => x ∈ U \ A)) h)
                · intro w _ hnz
                  refine ⟨⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩, Finset.mem_univ _, hnz, Subtype.ext rfl⟩
                · intro _ _ _; rfl⟩
              invFun := fun y => ⟨⟨fun u => if hu : u.1 ∈ A then 0 else y.1 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩, by
                rw [LinearMap.mem_ker]; dsimp [Ψ]
                rw [← y.2]; dsimp [Ψc]
                refine Finset.sum_bij_ne_zero (fun u _ hnz => ⟨u.1,
                  Finset.mem_sdiff.mpr ⟨u.2, fun huA => hnz (by simp [huA])⟩⟩) ?_ ?_ ?_ ?_
                · intro _ _ _; exact Finset.mem_univ _
                · intro u₁ _ _ u₂ _ _ h; exact Subtype.ext (congrArg (Subtype.val (p := fun x => x ∈ U \ A)) h)
                · intro w _ hnz
                  have hwA : w.1 ∉ A := (Finset.mem_sdiff.mp w.2).2
                  refine ⟨⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩, Finset.mem_univ _, by simpa [hwA] using hnz, Subtype.ext rfl⟩
                · intro u _ hnz
                  have huA : u.1 ∉ A := fun h => hnz (by simp [h])
                  simp [huA]⟩, by
                rw [LinearMap.mem_ker]; ext w j; simp [πA, w.2]⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun x => by
                apply Subtype.ext; apply Subtype.ext; ext u j
                by_cases huA : u.1 ∈ A
                · have h0 : x.1.1 u j = 0 := congrFun (congrFun x.2 ⟨u.1, huA⟩) j
                  simp [huA, h0]
                · simp [huA]
              right_inv := fun y => by
                apply Subtype.ext; ext u j
                have huA : u.1 ∉ A := (Finset.mem_sdiff.mp u.2).2
                simp [huA] }
          exact LinearEquiv.finrank_eq eKer
        have hrnΨc := LinearMap.finrank_range_add_finrank_ker Ψc
        have hrangeΨc : LinearMap.range Ψc = ⨆ u ∈ U \ A, Vbar u := by
          apply le_antisymm
          · rintro _ ⟨x, rfl⟩
            refine Submodule.sum_mem _ fun u _ => ?_
            have : ψ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩ (x u) ∈ Vbar u.1 :=
              hψ_range ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩ ▸ LinearMap.mem_range_self _ (x u)
            exact Submodule.mem_iSup_of_mem u.1 (Submodule.mem_iSup_of_mem u.2 this)
          · refine iSup₂_le fun u hu => ?_
            rw [← hψ_range ⟨u, (Finset.mem_sdiff.mp hu).1⟩]
            rintro _ ⟨y, rfl⟩
            let x0 : E_c := Pi.single (⟨u, hu⟩ : {x : V // x ∈ U \ A}) y
            refine ⟨x0, ?_⟩
            change (∑ w : {x : V // x ∈ U \ A}, ψ ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ (x0 w)) =
              ψ ⟨u, (Finset.mem_sdiff.mp hu).1⟩ y
            rw [Finset.sum_eq_single ⟨u, hu⟩]
            · simp [x0]
            · intro w _ hne; simp [x0, Pi.single_apply, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hUA_in_FamC : U \ A ∈ FamC :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA)
        have hfr_rangeΨc : Module.finrank F (LinearMap.range Ψc) =
            centralBinom r * csirmazProfile U (U \ A) - vstar (U \ A) := by
          rw [hrangeΨc, hVbar_rank (U \ A) hUA_in_FamC]
        have hfr_Ec : Module.finrank F E_c = (U \ A).card * m := by
          simp [E_c, Module.finrank_pi_fintype, Fintype.card_coe]
        -- Step 6: Combine all finrank equations in ℤ!
        have hvsU_val : vstar U = 1 := by simp [vstar, hv0]
        have hvsUA_val : vstar (U \ A) = 1 - v A := by
          dsimp [vstar]
          rw [Finset.inter_eq_left.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hAU]
        have hle1 : vstar U ≤ centralBinom r * csirmazProfile U U := by
          rw [hvsU_val]
          have hUne : U.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty.mp h] at hvU1
            rw [hv0] at hvU1; omega
          have h1 : 1 ≤ csirmazProfile U U := by
            have hm := csirmazProfile_marginal_ge U (Finset.empty_subset U)
            rw [Finset.empty_inter, Finset.sdiff_empty, csirmazProfile_empty, Nat.sub_zero,
              Finset.inter_self] at hm
            exact (Finset.one_le_card.mpr hUne).trans hm
          exact Nat.mul_le_mul hbr_pos h1
        have hle2 : vstar (U \ A) ≤ centralBinom r * csirmazProfile U (U \ A) := by
          by_cases hUA0 : U \ A = ∅
          · rw [hUA0, hvs0]; exact Nat.zero_le _
          · have hne : (U \ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hUA0
            have h1 : 1 ≤ csirmazProfile U (U \ A) := by
              have hm := csirmazProfile_marginal_ge U (Finset.empty_subset (U \ A))
              rw [Finset.empty_inter, Finset.sdiff_empty, csirmazProfile_empty, Nat.sub_zero,
                Finset.inter_eq_left.mpr Finset.sdiff_subset] at hm
              exact (Finset.one_le_card.mpr hne).trans hm
            exact (hvs1 _).trans (Nat.mul_le_mul hbr_pos h1)
        have hcard_split : (U \ A).card + A.card = U.card := Finset.card_sdiff_add_card_eq_card hAU
        have hquad := csirmaz_kernel_duality_int hAU
        -- Cast everything to ℝ and close with linarith/nlinarith!
        have h1R : (Module.finrank F (LinearMap.range πA) : ℝ) + (Module.finrank F (LinearMap.ker Ψc) : ℝ) =
            (Module.finrank F K : ℝ) := by exact_mod_cast (hkerA_eq ▸ hrnA)
        have h2R : ((centralBinom r * csirmazProfile U U - vstar U : ℕ) : ℝ) + (Module.finrank F K : ℝ) =
            ((U.card * m : ℕ) : ℝ) := by
          have : Module.finrank F (LinearMap.range Ψ) + Module.finrank F K = Module.finrank F E_dom := hrnΨ
          rw [hfr_rangeΨ, hfr_E] at this; exact_mod_cast this
        have h3R : ((centralBinom r * csirmazProfile U (U \ A) - vstar (U \ A) : ℕ) : ℝ) +
            (Module.finrank F (LinearMap.ker Ψc) : ℝ) = (((U \ A).card * m : ℕ) : ℝ) := by
          rw [hfr_rangeΨc, hfr_Ec] at hrnΨc; exact_mod_cast hrnΨc
        rw [Nat.cast_sub hle1, hvsU_val] at h2R
        rw [Nat.cast_sub hle2, hvsUA_val, Nat.cast_sub (hv1 A)] at h3R
        have hquadR : (U.card : ℝ) * (A.card : ℝ) - (csirmazProfile U U : ℝ) + (csirmazProfile U (U \ A) : ℝ) =
            (csirmazProfile U A : ℝ) - (A.card : ℝ) := by exact_mod_cast hquad
        have hcardR : ((U \ A).card : ℝ) + (A.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcard_split
        have hmR : (m : ℝ) = (centralBinom r : ℝ) * (U.card : ℝ) := by push_cast [m]; ring
        push_cast at h2R h3R ⊢
        rw [hmR] at h2R h3R
        nlinarith
      -- Finally add b_r singletons on U to cancel -b_r |A|!
      have hsing : LinearRepOn F Fam (fun A => (centralBinom r : ℝ) * (A.card : ℝ)) := by
        have h1 := (LinearRepOn.sum_finset (F := F) (Fam := Fam) U (fun u => hittingCoord {u})
          (fun u _ => LinearRepOn.of_hittingCoord F Fam {u})).smul_nat (centralBinom r)
        refine h1.congr fun A hA => ?_
        have hsum : ∑ u ∈ U, hittingCoord {u} A = (A.card : ℝ) := by
          simp only [hittingCoord_singleton, Finset.sum_boole]
          congr 1
          have : U.filter (· ∈ A) = A := by
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hFamSub A hA h, h⟩⟩
          rw [this]
        rw [hsum]
      exact (hdual_rep.add hsing).congr fun A _ => by push_cast; ring

/-! ### 4. Dealer-Class Marked-Line Identification & Theorem 2 -/

set_option maxHeartbeats 800000 in
/-- Dealer-class block linear realization over any field `F` (Theorem 2, Item 3):
    realizes `q_c(X) + ∑_{ℓ ∈ c} (b_r g_{P_ℓ}(X) - v_ℓ(X))` on `Fam`. -/
lemma dealerClass_linearRepOn (F : Type*) [Field F] {r : ℕ}
    {V : Type*} [DecidableEq V]
    (c : DealerClass V) (A_grp : Fin r → Finset V) :
    let Fam := Finset.univ.image (fun I : Finset (Fin r) => I.biUnion A_grp)
    LinearRepOn F Fam (fun X =>
      (c.q X : ℝ) +
      (c.leaves.map fun ℓ => (centralBinom r : ℝ) * (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)).sum) := by
  classical
  intro Fam
  set nL := c.leaves.length
  have hnL_pos : 0 < nL := List.length_pos_of_ne_nil c.nonempty
  -- For each leaf i : Fin nL, apply Lemma 2(a) to (P_i, v_i, {A_j ∩ P_i})
  have hleaf_rep : ∀ i : Fin nL,
      let ℓ := c.leaves[i]
      ∃ (di : ℕ) (Vi : V → Submodule F (Fin di → F)) (vsi : Fin di → F),
        vsi ≠ 0 ∧
        (∀ u, u ∉ ℓ.partSet → Vi u = ⊥) ∧
        (∀ X : Finset V, Module.finrank F (⨆ u ∈ X, Vi u : Submodule F (Fin di → F)) =
          centralBinom r * csirmazProfile ℓ.partSet X) ∧
        (∀ X ∈ Fam, vsi ∈ (⨆ u ∈ X, Vi u) ↔ ℓ.v X = 1) := by
    intro i
    let ℓ := c.leaves[i]
    obtain ⟨di, Vi, vsi, hvne, hvout, hvrank, hvmark⟩ :=
      signed_predicate_marked_rep F ℓ.partSet ℓ.v ℓ.v_empty ℓ.v_mono ℓ.v_le_one ℓ.v_inter
        (fun j => A_grp j ∩ ℓ.partSet) (fun j => Finset.inter_subset_right)
    refine ⟨di, Vi, vsi, hvne, hvout, hvrank, fun X hX => ?_⟩
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hX
    have hbi : I.biUnion (fun j => A_grp j ∩ ℓ.partSet) = (I.biUnion A_grp) ∩ ℓ.partSet := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]; aesop
    have hsup_eq : (⨆ u ∈ I.biUnion A_grp, Vi u) = ⨆ u ∈ (I.biUnion A_grp) ∩ ℓ.partSet, Vi u := by
      apply le_antisymm
      · refine iSup₂_le fun u hu => ?_
        by_cases huP : u ∈ ℓ.partSet
        · exact le_biSup Vi (Finset.mem_inter.mpr ⟨hu, huP⟩)
        · simp [hvout u huP]
      · exact iSup₂_le fun u hu => le_biSup Vi (Finset.mem_inter.mp hu).1
    rw [hsup_eq, ← hbi, hvmark _ (Finset.mem_image_of_mem _ (Finset.mem_univ I)), hbi, ℓ.v_inter]
  choose dL VL vL hvL_ne hvL_out hvL_rank hvL_mark using hleaf_rep
  -- Direct sum Wc = ∀ i : Fin nL, (Fin (dL i) → F)
  let Wc := (i : Fin nL) → (Fin (dL i) → F)
  let ι : (i : Fin nL) → (Fin (dL i) → F) →ₗ[F] Wc :=
    fun i => LinearMap.single F (fun i : Fin nL => Fin (dL i) → F) i
  -- Marked-line identification subspace Rc = span {ι i (vL i) - ι 0 (vL 0) | i : Fin nL}
  let i₀ : Fin nL := ⟨0, hnL_pos⟩
  let Rc : Submodule F Wc :=
    Submodule.span F (Set.range fun i : Fin nL => ι i (vL i) - ι i₀ (vL i₀))
  let Q := Wc ⧸ Rc
  let q : Wc →ₗ[F] Q := Rc.mkQ
  let vbar : Q := q (ι i₀ (vL i₀))
  -- Assign each x ∈ V the sum of participant subspaces (mod Rc) plus ⟨vbar⟩ if x is a dealer of c
  let VsQ : V → Submodule F Q := fun x =>
    (⨆ i : Fin nL, (VL i x).map (q.comp (ι i))) ⊔
    (if ∃ i : Fin nL, c.leaves[i].dealer = x then F ∙ vbar else ⊥)
  refine LinearRepOn.of_module (W := Q) VsQ fun X hX => ?_
  -- Define U(X) = Submodule.pi Set.univ (fun i => ⨆ u ∈ X, VL i u) ≤ Wc
  let UX : Submodule F Wc := Submodule.pi Set.univ fun i => ⨆ u ∈ X, VL i u
  -- Triggering leaves S(X) = {i : Fin nL | c.leaves[i].v X = 1}
  let SX : Finset (Fin nL) := Finset.univ.filter fun i => c.leaves[i].v X = 1
  -- Show ⨆ x ∈ X, VsQ x = UX.map q ⊔ (if ∃ i, dealer ∈ X then F ∙ vbar else ⊥)
  have hsup_Q : (⨆ x ∈ X, VsQ x) =
      UX.map q ⊔ (if ∃ i : Fin nL, c.leaves[i].dealer ∈ X then F ∙ vbar else ⊥) := by
    have hι : ∀ (i : Fin nL) (y : Fin (dL i) → F), ι i y = Pi.single i y := fun _ _ => rfl
    have hUX_eq : UX = ⨆ x ∈ X, ⨆ i : Fin nL, (VL i x).map (ι i) := by
      apply le_antisymm
      · intro w hw
        have hdec : w = ∑ i : Fin nL, ι i (w i) := by
          ext i k
          rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
          · rw [hι, Pi.single_eq_same]
          · intro j _ hji
            rw [hι, Pi.single_eq_of_ne hji.symm]; rfl
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hdec]
        refine Submodule.sum_mem _ fun i _ => ?_
        have hwi : w i ∈ ⨆ u ∈ X, VL i u := hw i trivial
        have hle : (⨆ u ∈ X, VL i u).map (ι i) ≤ ⨆ x ∈ X, ⨆ j : Fin nL, (VL j x).map (ι j) := by
          rw [Submodule.map_iSup]; refine iSup_le fun x => ?_
          rw [Submodule.map_iSup]; refine iSup_le fun hx => ?_
          exact (le_iSup (fun j => (VL j x).map (ι j)) i).trans
            (le_biSup (fun x => ⨆ j : Fin nL, (VL j x).map (ι j)) hx)
        exact hle (Submodule.mem_map_of_mem hwi)
      · refine iSup₂_le fun x hx => iSup_le fun i => ?_
        rintro _ ⟨y, hy, rfl⟩ j _
        rw [hι]
        by_cases hji : j = i
        · subst hji; simpa using Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx hy)
        · simp [Pi.single_apply, hji]
    have hpart : (⨆ x ∈ X, ⨆ i : Fin nL, (VL i x).map (q.comp (ι i))) = UX.map q := by
      rw [hUX_eq, Submodule.map_iSup]
      refine iSup_congr fun x => ?_
      rw [Submodule.map_iSup]; refine iSup_congr fun hx => ?_
      rw [Submodule.map_iSup]; refine iSup_congr fun i => ?_
      exact Submodule.map_comp (ι i) q (VL i x)
    have hdeal : (⨆ x ∈ X, if ∃ i : Fin nL, c.leaves[i].dealer = x then (F ∙ vbar) else ⊥) =
        if ∃ i : Fin nL, c.leaves[i].dealer ∈ X then F ∙ vbar else ⊥ := by
      by_cases hd : ∃ i : Fin nL, c.leaves[i].dealer ∈ X
      · simp only [hd, ↓reduceIte]
        obtain ⟨i, hi⟩ := hd
        apply le_antisymm
        · refine iSup₂_le fun x _ => ?_
          by_cases h : ∃ j : Fin nL, c.leaves[j].dealer = x
          · simp only [h, ↓reduceIte]; exact le_rfl
          · simp only [h, ↓reduceIte]; exact bot_le
        · have hle : (if ∃ j : Fin nL, c.leaves[j].dealer = c.leaves[i].dealer then (F ∙ vbar) else ⊥) ≤
              ⨆ x ∈ X, if ∃ j : Fin nL, c.leaves[j].dealer = x then F ∙ vbar else ⊥ :=
            le_biSup (fun x => if ∃ j : Fin nL, c.leaves[j].dealer = x then F ∙ vbar else ⊥) hi
          have hex : ∃ j : Fin nL, c.leaves[j].dealer = c.leaves[i].dealer := ⟨i, rfl⟩
          simpa only [hex, ↓reduceIte] using hle
      · simp only [hd, ↓reduceIte]
        rw [iSup₂_eq_bot]; intro x hx
        have hno : ¬ ∃ i : Fin nL, c.leaves[i].dealer = x := fun ⟨i, hi⟩ => hd ⟨i, hi ▸ hx⟩
        simp only [hno, ↓reduceIte]
    calc (⨆ x ∈ X, VsQ x)
      _ = (⨆ x ∈ X, ⨆ i : Fin nL, (VL i x).map (q.comp (ι i))) ⊔
          (⨆ x ∈ X, if ∃ i : Fin nL, c.leaves[i].dealer = x then F ∙ vbar else ⊥) :=
          biSup_sup_eq X _ _
      _ = UX.map q ⊔ (if ∃ i : Fin nL, c.leaves[i].dealer ∈ X then F ∙ vbar else ⊥) := by
          rw [hpart, hdeal]
  rw [hsup_Q]
  have hι : ∀ (i : Fin nL) (y : Fin (dL i) → F), ι i y = Pi.single i y := fun _ _ => rfl
  -- Helper: characterize Rc = {∑ i, c_i • ι i (vL i) | ∑ i, c_i = 0}
  have hRc_mem : ∀ w : Wc, w ∈ Rc ↔ ∃ coeff : Fin nL → F,
      (∑ i : Fin nL, coeff i = 0) ∧ w = ∑ i : Fin nL, coeff i • ι i (vL i) := by
    intro w
    constructor
    · intro hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        by_cases hi : i = i₀
        · subst hi; refine ⟨0, by simp, by simp⟩
        · refine ⟨Pi.single i 1 - Pi.single i₀ 1, ?_, ?_⟩
          · simp [Finset.sum_sub_distrib]
          · simp [sub_smul, Finset.sum_sub_distrib, Finset.sum_eq_single i, Finset.sum_eq_single i₀]
      · exact ⟨0, by simp, by simp⟩
      · rintro _ _ _ _ ⟨c₁, hs₁, rfl⟩ ⟨c₂, hs₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [Finset.sum_add_distrib, hs₁, hs₂], by simp [add_smul, Finset.sum_add_distrib]⟩
      · rintro a _ _ ⟨c, hs, rfl⟩
        exact ⟨a • c, by simp [← Finset.mul_sum, hs], by simp [mul_smul, Finset.smul_sum]⟩
    · rintro ⟨coeff, hsum0, rfl⟩
      have heq : ∑ i : Fin nL, coeff i • ι i (vL i) =
          ∑ i : Fin nL, coeff i • (ι i (vL i) - ι i₀ (vL i₀)) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Helper: w ∈ UX ⊓ Rc ↔ ∃ coeff supported on SX with ∑ coeff = 0 and w = ∑ coeff_i • ι_i(vL i)
  have hUX_inf_Rc : Module.finrank F (UX ⊓ Rc : Submodule F Wc) =
      SX.card - (if SX.Nonempty then 1 else 0) := by
    by_cases hSne : SX.Nonempty
    · have ⟨j₀, hj₀⟩ := hSne
      -- Basis of UX ⊓ Rc is {ι j (vL j) - ι j₀ (vL j₀) | j ∈ SX.erase j₀}
      let B : {j : Fin nL // j ∈ SX.erase j₀} → Wc := fun j => ι j.1 (vL j.1) - ι j₀ (vL j₀)
      have hspan : (UX ⊓ Rc : Submodule F Wc) = Submodule.span F (Set.range B) := by
        apply le_antisymm
        · rintro w ⟨hwU, hwR⟩
          obtain ⟨coeff, hsum0, rfl⟩ := (hRc_mem w).mp hwR
          have hsupp : ∀ i : Fin nL, i ∉ SX → coeff i = 0 := by
            intro i hi
            have hwi : (∑ j : Fin nL, coeff j • ι j (vL j)) i = coeff i • vL i := by
              rw [Finset.sum_apply, Finset.sum_eq_single i]
              · rw [Pi.smul_apply, hι, Pi.single_eq_same]
              · intro j _ hji
                change coeff j • (Pi.single j (vL j) : (k : Fin nL) → Fin (dL k) → F) i = 0
                rw [Pi.single_eq_of_ne hji.symm, smul_zero]
              · intro hi'; exact absurd (Finset.mem_univ i) hi'
            have hmem : coeff i • vL i ∈ ⨆ u ∈ X, VL i u := hwi ▸ hwU i trivial
            by_contra hc0
            have hvmem : vL i ∈ ⨆ u ∈ X, VL i u := by
              have := Submodule.smul_mem _ (coeff i)⁻¹ hmem
              simpa [inv_smul_smul₀ hc0] using this
            have hv1 : c.leaves[i].v X = 1 := (hvL_mark i X hX).mp hvmem
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩)
          have hsum_SX : ∑ i ∈ SX, coeff i = 0 := by
            rw [← hsum0]
            exact Finset.sum_subset (Finset.subset_univ SX) fun i _ hi => hsupp i hi
          have hw_eq : ∑ i : Fin nL, coeff i • ι i (vL i) =
              ∑ j ∈ SX.erase j₀, coeff j • (ι j (vL j) - ι j₀ (vL j₀)) := by
            have h1 : ∑ i : Fin nL, coeff i • ι i (vL i) = ∑ i ∈ SX, coeff i • ι i (vL i) := by
              symm; exact Finset.sum_subset (Finset.subset_univ SX) fun i _ hi => by simp [hsupp i hi]
            rw [h1, ← Finset.add_sum_erase _ _ hj₀]
            have hcj0 : coeff j₀ = - ∑ j ∈ SX.erase j₀, coeff j :=
              eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase SX coeff hj₀).trans hsum_SX)
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcj0, neg_smul]
            abel
          rw [hw_eq]
          refine Submodule.sum_mem _ fun j hj =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          refine ⟨?_, ?_⟩
          · intro k _
            have hjS : j.1 ∈ SX := Finset.mem_of_mem_erase j.2
            have hj_mem : vL j.1 ∈ ⨆ u ∈ X, VL j.1 u :=
              (hvL_mark j.1 X hX).mpr (Finset.mem_filter.mp hjS).2
            have hj0_mem : vL j₀ ∈ ⨆ u ∈ X, VL j₀ u :=
              (hvL_mark j₀ X hX).mpr (Finset.mem_filter.mp hj₀).2
            change (ι j.1 (vL j.1) - ι j₀ (vL j₀)) k ∈ ⨆ u ∈ X, VL k u
            rw [Pi.sub_apply, hι, hι]
            by_cases hkj : k = j.1
            · subst hkj
              have hne : j.1 ≠ j₀ := (Finset.mem_erase.mp j.2).1
              simpa [Pi.single_apply, hne] using hj_mem
            · by_cases hkj0 : k = j₀
              · subst hkj0; simpa [Pi.single_apply, hkj] using Submodule.neg_mem _ hj0_mem
              · simp [Pi.single_apply, hkj, hkj0]
          · change B j ∈ Rc
            rw [hRc_mem]
            refine ⟨Pi.single j.1 1 - Pi.single j₀ 1, by simp [Finset.sum_sub_distrib], ?_⟩
            simp [B, sub_smul, Finset.sum_sub_distrib, Finset.sum_eq_single j.1, Finset.sum_eq_single j₀]
      have hli : LinearIndependent F B := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have hjne : j.1 ≠ j₀ := (Finset.mem_erase.mp j.2).1
        have hcoord := congrFun hg j.1
        rw [Finset.sum_apply, Finset.sum_eq_single j] at hcoord
        · have h0 : g j • vL j.1 = 0 := by
            change g j • ((Pi.single j.1 (vL j.1) : (k : Fin nL) → Fin (dL k) → F) j.1 -
              (Pi.single j₀ (vL j₀) : (k : Fin nL) → Fin (dL k) → F) j.1) = 0 at hcoord
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hjne, sub_zero] at hcoord
            exact hcoord
          exact (smul_eq_zero.mp h0).resolve_right (hvL_ne j.1)
        · intro j' _ hne
          have h1 : j.1 ≠ j'.1 := fun h => hne (Subtype.ext h.symm)
          change g j' • ((Pi.single j'.1 (vL j'.1) : (k : Fin nL) → Fin (dL k) → F) j.1 -
            (Pi.single j₀ (vL j₀) : (k : Fin nL) → Fin (dL k) → F) j.1) = 0
          rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hjne, sub_self, smul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, Finset.card_erase_of_mem hj₀]
      simp [hSne]
    · -- SX = ∅: UX ⊓ Rc = ⊥
      have hbot : (UX ⊓ Rc : Submodule F Wc) = ⊥ := by
        rw [eq_bot_iff]
        rintro w ⟨hwU, hwR⟩
        obtain ⟨coeff, _, rfl⟩ := (hRc_mem w).mp hwR
        have hzero : ∀ i : Fin nL, coeff i = 0 := by
          intro i
          have hwi : (∑ j : Fin nL, coeff j • ι j (vL j)) i = coeff i • vL i := by
            rw [Finset.sum_apply, Finset.sum_eq_single i]
            · rw [Pi.smul_apply, hι, Pi.single_eq_same]
            · intro j _ hji
              change coeff j • (Pi.single j (vL j) : (k : Fin nL) → Fin (dL k) → F) i = 0
              rw [Pi.single_eq_of_ne hji.symm, smul_zero]
            · intro hi'; exact absurd (Finset.mem_univ i) hi'
          have hmem : coeff i • vL i ∈ ⨆ u ∈ X, VL i u := hwi ▸ hwU i trivial
          by_contra hc0
          have hvmem : vL i ∈ ⨆ u ∈ X, VL i u := by
            have := Submodule.smul_mem _ (coeff i)⁻¹ hmem
            simpa [inv_smul_smul₀ hc0] using this
          have hv1 : c.leaves[i].v X = 1 := (hvL_mark i X hX).mp hvmem
          exact hSne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩⟩
        simp [hzero]
      have hS0 : SX.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
      rw [hbot, finrank_bot, hS0]; simp
  -- Step 1: finrank (UX.map q) = finrank UX - (SX.card - 1_{SX ≠ ∅})
  have hfr_UX : Module.finrank F UX =
      ∑ i : Fin nL, centralBinom r * csirmazProfile c.leaves[i].partSet X := by
    let ePi : UX ≃ₗ[F] ((i : Fin nL) → (⨆ u ∈ X, VL i u : Submodule F (Fin (dL i) → F))) :=
      { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => hvL_rank i X
  have hfr_UXq : Module.finrank F (UX.map q) + (SX.card - (if SX.Nonempty then 1 else 0)) =
      Module.finrank F UX := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (q.domRestrict UX)
    have hrange : LinearMap.range (q.domRestrict UX) = UX.map q := by
      ext y; simp [Submodule.mem_map]
    have hker : Module.finrank F (LinearMap.ker (q.domRestrict UX)) =
        Module.finrank F (UX ⊓ Rc : Submodule F Wc) := by
      let e : LinearMap.ker (q.domRestrict UX) ≃ₗ[F] (UX ⊓ Rc : Submodule F Wc) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, by
            have := x.2
            rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero] at this
            exact this⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
            rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            exact x.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq e
    rw [hrange, hker, hUX_inf_Rc] at hrn
    exact hrn
  -- Step 2: vbar ≠ 0 and (vbar ∈ UX.map q ↔ SX.Nonempty)
  have hvbar_ne : vbar ≠ 0 := by
    intro h0
    dsimp only [vbar, q] at h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨coeff, hsum0, heq⟩ := (hRc_mem _).mp h0
    have h1 : ∀ i : Fin nL, coeff i = if i = i₀ then 1 else 0 := by
      intro i
      have hi := congrFun heq i
      rw [Finset.sum_apply, Finset.sum_eq_single i] at hi
      · rw [Pi.smul_apply, hι, hι, Pi.single_eq_same] at hi
        by_cases hii : i = i₀
        · subst hii
          rw [Pi.single_eq_same] at hi
          have : (1 - coeff i₀) • vL i₀ = 0 := by
            rw [sub_smul, one_smul, sub_eq_zero]; exact hi
          have hsub := (smul_eq_zero.mp this).resolve_right (hvL_ne i₀)
          simp [sub_eq_zero.mp hsub]
        · rw [Pi.single_eq_of_ne hii] at hi
          simp [hii, (smul_eq_zero.mp hi.symm).resolve_right (hvL_ne i)]
      · intro j _ hji; rw [Pi.smul_apply, hι, Pi.single_eq_of_ne hji.symm, smul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
    exact one_ne_zero hsum0
  have hvbar_mem : vbar ∈ UX.map q ↔ SX.Nonempty := by
    constructor
    · rintro ⟨w, hwU, hwq⟩
      have hdiff : ι i₀ (vL i₀) - w ∈ Rc := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
        exact sub_eq_zero.mpr hwq.symm
      obtain ⟨coeff, hsum0, hdeq⟩ := (hRc_mem _).mp hdiff
      -- w = ∑ i, (δ_{i,i₀} - coeff i) • ι i (vL i), and ∑ (δ - coeff) = 1 ≠ 0, so some coeff' j ≠ 0
      have hex : ∃ j : Fin nL, (if j = i₀ then (1 : F) else 0) - coeff j ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hsum1 : ∑ j : Fin nL, ((if j = i₀ then (1 : F) else 0) - coeff j) = 0 :=
          Finset.sum_eq_zero fun j _ => hall j
        simp [Finset.sum_sub_distrib, hsum0] at hsum1
      obtain ⟨j, hj⟩ := hex
      have hwj : w j = ((if j = i₀ then (1 : F) else 0) - coeff j) • vL j := by
        have h := congrFun hdeq j
        rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single j] at h
        · rw [Pi.smul_apply, hι, hι, Pi.single_eq_same] at h
          rw [sub_smul]
          by_cases hji : j = i₀
          · subst hji
            rw [Pi.single_eq_same] at h
            simp only [↓reduceIte, one_smul]
            exact eq_sub_of_add_eq' (by rw [← h]; abel)
          · rw [Pi.single_eq_of_ne hji] at h
            simp only [hji, ↓reduceIte, zero_smul, zero_sub]
            exact eq_neg_of_add_eq_zero_right (by rw [← h]; abel)
        · intro k _ hkj; rw [Pi.smul_apply, hι, Pi.single_eq_of_ne hkj.symm, smul_zero]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      have hvj : vL j ∈ ⨆ u ∈ X, VL j u := by
        have := Submodule.smul_mem _ (((if j = i₀ then (1 : F) else 0) - coeff j)⁻¹) (hwj ▸ hwU j trivial)
        simpa [inv_smul_smul₀ hj] using this
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hvL_mark j X hX).mp hvj⟩⟩
    · rintro ⟨j, hj⟩
      have hvj : vL j ∈ ⨆ u ∈ X, VL j u := (hvL_mark j X hX).mpr (Finset.mem_filter.mp hj).2
      have hιj : ι j (vL j) ∈ UX := by
        intro k _; rw [hι]
        by_cases hkj : k = j
        · subst hkj; simpa using hvj
        · simp [Pi.single_apply, hkj]
      refine ⟨ι j (vL j), hιj, ?_⟩
      change q (ι j (vL j)) = q (ι i₀ (vL i₀))
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨j, rfl⟩
  -- Step 2b: Bound SX.card ≤ finrank UX
  have hSX_le : SX.card ≤ Module.finrank F UX := by
    rw [hfr_UX]
    have hbr1 : 1 ≤ centralBinom r := Nat.choose_pos (Nat.div_le_self r 2)
    have hterm : ∀ i ∈ SX, 1 ≤ centralBinom r * csirmazProfile c.leaves[i].partSet X := by
      intro i hi
      have hv1 : c.leaves[i].v X = 1 := (Finset.mem_filter.mp hi).2
      have hne : (X ∩ c.leaves[i].partSet).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hvi := c.leaves[i].v_inter X
        rw [h, c.leaves[i].v_empty] at hvi
        omega
      have h1 : 1 ≤ csirmazProfile c.leaves[i].partSet X := by
        have hm := csirmazProfile_marginal_ge c.leaves[i].partSet (Finset.empty_subset X)
        rw [Finset.empty_inter, Finset.sdiff_empty, csirmazProfile_empty, Nat.sub_zero] at hm
        exact (Finset.one_le_card.mpr hne).trans hm
      exact Nat.mul_le_mul hbr1 h1
    calc SX.card = ∑ _i ∈ SX, 1 := by simp
      _ ≤ ∑ i ∈ SX, centralBinom r * csirmazProfile c.leaves[i].partSet X := Finset.sum_le_sum hterm
      _ ≤ ∑ i : Fin nL, centralBinom r * csirmazProfile c.leaves[i].partSet X :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ SX)
  -- Step 3: Compute finrank (UX.map q ⊔ dealer_line) = finrank UX - SX.card + q_c(X)
  have hfr_tot : Module.finrank F (UX.map q ⊔
      (if ∃ i : Fin nL, c.leaves[i].dealer ∈ X then F ∙ vbar else ⊥) : Submodule F Q) =
      Module.finrank F UX - SX.card + c.q X := by
    have hq_iff : c.q X = 1 ↔ (∃ i : Fin nL, c.leaves[i].dealer ∈ X) ∨ SX.Nonempty := by
      rw [DealerClass.q_eq_one_iff]
      constructor
      · rintro ⟨ℓ, hℓ, htrig⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hℓ
        rcases htrig with hd | hv
        · exact Or.inl ⟨⟨i, hi⟩, hd⟩
        · exact Or.inr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨c.leaves[i], List.getElem_mem i.2, Or.inl hi⟩
        · exact ⟨c.leaves[i], List.getElem_mem i.2, Or.inr (Finset.mem_filter.mp hi).2⟩
    have hq01 : c.q X = 0 ∨ c.q X = 1 := by
      unfold DealerClass.q; split_ifs <;> simp
    by_cases hd : ∃ i : Fin nL, c.leaves[i].dealer ∈ X
    · rw [if_pos hd]
      have hq1 : c.q X = 1 := hq_iff.mpr (Or.inl hd)
      rw [hq1]
      have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (UX.map q) (F ∙ vbar)
      rw [finrank_span_singleton hvbar_ne] at hsup_inf
      by_cases hSne : SX.Nonempty
      · have hle : (F ∙ vbar) ≤ UX.map q :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hvbar_mem.mpr hSne))
        rw [inf_of_le_right hle, finrank_span_singleton hvbar_ne] at hsup_inf
        have hSne1 : 1 ≤ SX.card := Finset.one_le_card.mpr hSne
        simp only [hSne, ↓reduceIte] at hfr_UXq
        omega
      · have hbot : UX.map q ⊓ (F ∙ vbar) = ⊥ := by
          rw [eq_bot_iff]; rintro y ⟨hyU, hyV⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hyV
          by_cases ha : a = 0
          · simp [ha]
          · exfalso
            have : vbar ∈ UX.map q := by
              have := Submodule.smul_mem _ a⁻¹ hyU
              simpa [inv_smul_smul₀ ha] using this
            exact hSne (hvbar_mem.mp this)
        rw [hbot, finrank_bot] at hsup_inf
        have hS0 : SX.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
        simp only [hSne, ↓reduceIte] at hfr_UXq
        omega
    · rw [if_neg hd, sup_bot_eq]
      by_cases hSne : SX.Nonempty
      · have hq1 : c.q X = 1 := hq_iff.mpr (Or.inr hSne)
        rw [hq1]
        have hSne1 : 1 ≤ SX.card := Finset.one_le_card.mpr hSne
        simp only [hSne, ↓reduceIte] at hfr_UXq
        omega
      · have hq0 : c.q X = 0 := by
          rcases hq01 with h | h
          · exact h
          · exfalso; rcases hq_iff.mp h with h1 | h2
            · exact hd h1
            · exact hSne h2
        rw [hq0]
        have hS0 : SX.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
        simp only [hSne, ↓reduceIte] at hfr_UXq
        omega
  rw [hfr_tot, hfr_UX]
  -- Match ∑_{i : Fin nL} (b_r g_{P_i}(X)) - SX.card + q_c(X) with the List.map sum
  have hSX_sum : (SX.card : ℝ) = (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum := by
    have hfin : (SX.card : ℝ) = ∑ i : Fin nL, (c.leaves[i].v X : ℝ) := by
      have h1 : ∀ i : Fin nL, (c.leaves[i].v X : ℝ) = if c.leaves[i].v X = 1 then 1 else 0 := by
        intro i; have := c.leaves[i].v_le_one X
        by_cases hv : c.leaves[i].v X = 1
        · rw [if_pos hv, hv]; norm_num
        · have hv0 : c.leaves[i].v X = 0 := by omega
          rw [if_neg hv, hv0]; norm_num
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_boole]
    rw [hfin, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [nL]
    · intro i hi _
      simp
  have hg_sum : (∑ i : Fin nL, (centralBinom r : ℝ) * (csirmazProfile c.leaves[i].partSet X : ℝ)) =
      (c.leaves.map fun ℓ => (centralBinom r : ℝ) * (csirmazProfile ℓ.partSet X : ℝ)).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [nL]
    · intro i hi _
      simp
  have hSX_le' : SX.card ≤ ∑ i : Fin nL, centralBinom r * csirmazProfile c.leaves[i].partSet X :=
    hfr_UX ▸ hSX_le
  have hlist_sub : (c.leaves.map fun ℓ => (centralBinom r : ℝ) * (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)).sum =
      (c.leaves.map fun ℓ => (centralBinom r : ℝ) * (csirmazProfile ℓ.partSet X : ℝ)).sum -
      (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum := by
    clear * -
    induction c.leaves with
    | nil => simp
    | cons ℓ rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [Nat.cast_add, Nat.cast_sub hSX_le', Nat.cast_sum]
  push_cast
  rw [hg_sum, hSX_sum, hlist_sub]
  ring

/-- Every `CopyState` evaluated at `b = b_r` (`D ≥ 1`) is locally `r`-group linearly representable
    over every field `F` (for `r ≥ 1`). -/
lemma CopyState.isLocallyRGroupLinearRep_eval {V : Type*} [DecidableEq V]
    {r D l : ℕ} (hr : 1 ≤ r) (hD : 1 ≤ D) (st : CopyState V)
    (F : Type*) [Field F] :
    IsLocallyRGroupLinearRep F r (st.eval (centralBinom r) D l) := by
  refine isLocallyRGroupLinearRep_of_linearRepOn fun A => ?_
  set Fam := Finset.univ.image (fun I : Finset (Fin r) => I.biUnion A)
  -- Block 1: b_r * leftoverEval
  have hleft : LinearRepOn F Fam (fun X => (centralBinom r : ℝ) * leftoverEval st.leftover X) := by
    have hL : LinearRepOn F Fam (leftoverEval st.leftover) :=
      LinearRepOn.sum_list st.leftover (fun p X => (p.1 : ℝ) * hittingCoord p.2 X)
        fun p _ => (LinearRepOn.of_hittingCoord F Fam p.2).smul_nat p.1
    exact hL.smul_nat (centralBinom r)
  -- Excess budget helper: b_r * predBudget D l U X - b_r * g_U(X) is a nonnegative sum of hitting coords
  have hexcess : ∀ U : Finset V,
      LinearRepOn F Fam (fun X => (centralBinom r : ℝ) * predBudget D l U X -
        (centralBinom r : ℝ) * (csirmazProfile U X : ℝ)) := by
    intro U
    have h1 := (LinearRepOn.of_csirmazProfile F Fam U).smul_nat (centralBinom r * (D - 1))
    have h2 := (LinearRepOn.sum_finset (F := F) (Fam := Fam) (U.powersetCard 2)
      (fun e X => ∑ u ∈ e, hittingCoord {u} X)
      (fun e _ => LinearRepOn.sum_finset (F := F) (Fam := Fam) e (fun u => hittingCoord {u})
        (fun u _ => LinearRepOn.of_hittingCoord F Fam {u}))).smul_nat (centralBinom r * l)
    exact (h1.add h2).congr fun X _ => by
      rw [predBudget_eq_csirmaz_add]
      push_cast [Nat.cast_sub hD]
      ring
  -- Block 2: undesignated signed predicates
  have hundesig : LinearRepOn F Fam (fun X =>
      (st.undesig.map fun α =>
        (centralBinom r : ℝ) * predBudget D l α.support X + (α.sign : ℝ) * (α.v X : ℝ)).sum) := by
    refine LinearRepOn.sum_list st.undesig _ fun α _ => ?_
    have h1 := hexcess α.support
    have h2_on := signed_predicate_rep F hr α.support α.sign α.sign_valid α.v
      α.v_empty α.v_mono α.v_le_one α.v_inter (fun i => A i ∩ α.support) (fun _ => Finset.inter_subset_right)
    obtain ⟨d, Vs, hVs⟩ := h2_on
    have h2 : LinearRepOn F Fam (fun X => (centralBinom r : ℝ) * (csirmazProfile α.support X : ℝ) +
        (α.sign : ℝ) * (α.v X : ℝ)) := by
      refine ⟨d, fun u => if u ∈ α.support then Vs u else ⊥, fun X hX => ?_⟩
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hX
      have hbi : I.biUnion (fun i => A i ∩ α.support) = (I.biUnion A) ∩ α.support := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]; aesop
      have hsup : (⨆ u ∈ I.biUnion A, if u ∈ α.support then Vs u else ⊥) =
          ⨆ u ∈ (I.biUnion A) ∩ α.support, Vs u := by
        apply le_antisymm
        · refine iSup₂_le fun u hu => ?_
          by_cases huS : u ∈ α.support
          · simp only [huS, ↓reduceIte]; exact le_biSup Vs (Finset.mem_inter.mpr ⟨hu, huS⟩)
          · simp [huS]
        · refine iSup₂_le fun u hu => ?_
          have huA := (Finset.mem_inter.mp hu).1
          have huS := (Finset.mem_inter.mp hu).2
          calc Vs u = (if u ∈ α.support then Vs u else ⊥) := by simp [huS]
            _ ≤ _ := le_biSup (fun u => if u ∈ α.support then Vs u else ⊥) huA
      rw [hsup, ← hbi, hVs _ (Finset.mem_image_of_mem _ (Finset.mem_univ I)), hbi]
      have hg_inter : csirmazProfile α.support (I.biUnion A ∩ α.support) =
          csirmazProfile α.support (I.biUnion A) := by
        simp [csirmazProfile]
      dsimp only
      rw [hg_inter, α.v_inter]
    exact (h1.add h2).congr fun X _ => by ring
  -- Block 3: dealer classes
  have hclasses : LinearRepOn F Fam (fun X =>
      (st.classes.map fun c =>
        (c.leaves.map fun ℓ => (centralBinom r : ℝ) * predBudget D l ℓ.partSet X).sum -
        (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum + (c.q X : ℝ)).sum) := by
    refine LinearRepOn.sum_list st.classes _ fun c _ => ?_
    have hc1 : LinearRepOn F Fam (fun X =>
        (c.leaves.map fun ℓ => (centralBinom r : ℝ) * predBudget D l ℓ.partSet X -
          (centralBinom r : ℝ) * (csirmazProfile ℓ.partSet X : ℝ)).sum) :=
      LinearRepOn.sum_list c.leaves _ fun ℓ _ => hexcess ℓ.partSet
    have hc2 := dealerClass_linearRepOn F c A
    refine (hc1.add hc2).congr fun X _ => ?_
    have hls : ∀ L : List (CopyLeaf V),
        (L.map fun ℓ => (centralBinom r : ℝ) * predBudget D l ℓ.partSet X -
          (centralBinom r : ℝ) * (csirmazProfile ℓ.partSet X : ℝ)).sum +
        (L.map fun ℓ => (centralBinom r : ℝ) * (csirmazProfile ℓ.partSet X : ℝ) - (ℓ.v X : ℝ)).sum =
        (L.map fun ℓ => (centralBinom r : ℝ) * predBudget D l ℓ.partSet X).sum -
        (L.map fun ℓ => (ℓ.v X : ℝ)).sum := by
      intro L; induction L with
      | nil => simp
      | cons ℓ rest ih => simp only [List.map_cons, List.sum_cons]; linarith
    linarith [hls c.leaves]
  -- Combine all 3 blocks and match st.eval
  refine ((hleft.add hclasses).add hundesig).congr fun X _ => ?_
  unfold CopyState.eval CopyState.B_eval CopyState.F_eval CopyState.Q_eval
  have hc_split : ∀ (C : List (DealerClass V)),
      (C.map fun c =>
        (c.leaves.map fun ℓ => (centralBinom r : ℝ) * predBudget D l ℓ.partSet X).sum -
        (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum + (c.q X : ℝ)).sum =
      (centralBinom r : ℝ) * (C.map fun c => (c.leaves.map fun ℓ => predBudget D l ℓ.partSet X).sum).sum -
      (C.map fun c => (c.leaves.map fun ℓ => (ℓ.v X : ℝ)).sum).sum +
      (C.map fun c => (c.q X : ℝ)).sum := by
    intro C; induction C with
    | nil => simp
    | cons c cs ihC =>
      have hmul : (c.leaves.map fun ℓ => (centralBinom r : ℝ) * predBudget D l ℓ.partSet X).sum =
          (centralBinom r : ℝ) * (c.leaves.map fun ℓ => predBudget D l ℓ.partSet X).sum := by
        induction c.leaves with
        | nil => simp
        | cons ℓ ls ihL => simp only [List.map_cons, List.sum_cons, ihL]; ring
      simp only [List.map_cons, List.sum_cons, hmul, ihC]; ring
  have hu_split : ∀ (U : List (SignedPred V)),
      (U.map fun α => (centralBinom r : ℝ) * predBudget D l α.support X + (α.sign : ℝ) * (α.v X : ℝ)).sum =
      (centralBinom r : ℝ) * (U.map fun α => predBudget D l α.support X).sum +
      (U.map fun α => (α.sign : ℝ) * (α.v X : ℝ)).sum := by
    intro U; induction U with
    | nil => simp
    | cons α us ihU => simp only [List.map_cons, List.sum_cons, ihU]; ring
  rw [hc_split, hu_split]; ring

/-- Inductive chain with universal-field local `r`-group linear representability at every stage. -/
lemma CopyState.extends_all_histories_linearRep.{u} {V : Type} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ {ms : List ℕ}, (∀ m ∈ ms, 2 ≤ m) →
      ∀ (H : CopyHistory V ms) (st : CopyState V),
        CopyExtensionChainLinearRep.{u} r H (st.eval (centralBinom r) (DParam ms) (lParam ms))
  | [], _, .nil, st =>
      ⟨CopyState.isPolymatroid_eval (Nat.choose_pos (Nat.div_le_self r 2)) (by simp [DParam]) st,
       fun F _ => st.isLocallyRGroupLinearRep_eval hr (by simp [DParam]) F⟩
  | m :: ms, hms, .cons Z rest, st => by
      have hm : 2 ≤ m := hms m (by simp)
      have hms' : ∀ x ∈ ms, 2 ≤ x := fun x hx => hms x (by simp [hx])
      have hbr1 : 1 ≤ centralBinom r := Nat.choose_pos (Nat.div_le_self r 2)
      refine ⟨CopyState.isPolymatroid_eval hbr1 (DParam_pos hms) st,
        fun F _ => st.isLocallyRGroupLinearRep_eval hr (DParam_pos hms) F,
        (st.step Z hm (DParam ms) (lParam ms) (DParam (m :: ms)) (lParam (m :: ms))).eval
          (centralBinom r) (DParam ms) (lParam ms),
        st.step_isMultiPageCopyExtension Z hbr1 hm hms',
        CopyState.extends_all_histories_linearRep hr hms' rest _⟩

/-- **Theorem 2 (Joint Depth-`k` Copy-Lemma and Arity-`r` Linear-Rank Ceiling):**
    For every monotone access structure `Γ` on `n` participants, page counts `m₁, ..., mₖ ≥ 2`,
    and arity `r ≥ 1`, there exists a single normalized `Γ`-polymatroid `h₀^(r)` with uniform
    share value `b_r · S(n; m₁, ..., mₖ)` that extends along every depth-`k` changing-spine
    copy history and is locally `r`-group linearly representable over every field `F` at every stage. -/
theorem joint_copy_arity_ceiling.{u} {P : Type} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ h₀ : Finset (Option P) → ℝ,
      IsNormalizedGammaPolymatroid Γ h₀ ∧
      (∀ p : P, h₀ {some p} = (centralBinom r : ℝ) * (copyCeilingShare (Fintype.card P) ms : ℝ)) ∧
      (∀ H : CopyHistory (Option P) ms, CopyExtensionChainLinearRep.{u} r H h₀) := by
  have hbr1 : 1 ≤ centralBinom r := Nat.choose_pos (Nat.div_le_self r 2)
  refine ⟨(initCopyState Γ).eval (centralBinom r) (DParam ms) (lParam ms),
    initCopyState_isNormalizedGammaPolymatroid Γ hbr1 hms,
    fun p => initCopyState_singleton_share Γ (centralBinom r) ms p,
    fun H => CopyState.extends_all_histories_linearRep.{u} hr hms H (initCopyState Γ)⟩

/-! ### 5. Corollary 1: Joint Depth-Arity Barrier for Superlinear Proofs -/

/-- `C(r, ⌊r/2⌋) ≤ 2^(r - 1)` for all `r ≥ 1`. -/
lemma centralBinom_le_two_pow_pred {r : ℕ} (hr : 1 ≤ r) :
    centralBinom r ≤ 2 ^ (r - 1) := by
  unfold centralBinom
  cases r with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hsum : ∑ i ∈ Finset.range (m + 2), (m + 1).choose i = 2 ^ (m + 1) :=
      Nat.sum_range_choose (m + 1)
    by_cases hm : m = 0
    · subst hm; norm_num
    · have h1 : (m + 1) / 2 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
      have h2 : (m + 1) - (m + 1) / 2 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
      by_cases heq : (m + 1) / 2 = (m + 1) - (m + 1) / 2
      · -- m + 1 is even, say m + 1 = 2t, t ≥ 1: C(2t, t) = 2 * C(2t - 1, t - 1) ≤ 2 * 2^(2t - 2)?
        -- Better: C(m+1, k) = C(m, k-1) + C(m, k) ≤ ∑_{i ≤ m} C(m, i) = 2^m!
        have hpos : 1 ≤ (m + 1) / 2 := by omega
        have hk : ((m + 1) / 2 - 1).succ = (m + 1) / 2 := by omega
        have hpascal : (m + 1).choose ((m + 1) / 2) =
            m.choose ((m + 1) / 2 - 1) + m.choose ((m + 1) / 2) := by
          conv_lhs => rw [← hk]
          rw [Nat.choose_succ_succ, hk]
        rw [hpascal]
        have hmem1 : (m + 1) / 2 - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hmem2 : (m + 1) / 2 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hne12 : (m + 1) / 2 - 1 ≠ (m + 1) / 2 := by omega
        have hpair : m.choose ((m + 1) / 2 - 1) + m.choose ((m + 1) / 2) =
            ∑ i ∈ ({(m + 1) / 2 - 1, (m + 1) / 2} : Finset ℕ), m.choose i := by
          rw [Finset.sum_pair hne12]
        rw [hpair, ← Nat.sum_range_choose m]
        exact Finset.sum_le_sum_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      · -- Two distinct equal terms C(m+1, k) = C(m+1, m+1-k) in the sum 2^(m+1)
        have hsymm : (m + 1).choose ((m + 1) - (m + 1) / 2) = (m + 1).choose ((m + 1) / 2) :=
          Nat.choose_symm (by omega)
        have hpair : 2 * (m + 1).choose ((m + 1) / 2) =
            ∑ i ∈ ({(m + 1) / 2, (m + 1) - (m + 1) / 2} : Finset ℕ), (m + 1).choose i := by
          rw [Finset.sum_pair heq, hsymm, two_mul]
        have hle : 2 * (m + 1).choose ((m + 1) / 2) ≤ 2 ^ (m + 1) := by
          rw [hpair, ← hsum]
          exact Finset.sum_le_sum_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        rw [pow_succ'] at hle
        omega

/-- `S_bin(k, n) ≤ 2 · 3^k · n`. -/
lemma binary_copy_ceiling_le (k n : ℕ) :
    (copyCeilingShare n (List.replicate k 2) : ℝ) ≤ 2 * (3 : ℝ) ^ k * (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp [copyCeilingShare]
  · have hn1 : 1 ≤ n := by omega
    rw [binary_copy_ceiling_formula hn1 k]
    have h2le3 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith

/-- **Corollary 1 (Joint Depth-Arity Barrier for Superlinear Proofs):**
    If `n ≥ 1`, `r ≥ 1`, `ε > 0`, and `n^(1 + ε) ≤ b_r · S_bin(k, n)`, then
    `k log₂ 3 + r ≥ ε log₂ n`. -/
theorem joint_depth_arity_barrier {n k r : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hbound : (n : ℝ) ^ (1 + ε) ≤
      (centralBinom r : ℝ) * (copyCeilingShare n (List.replicate k 2) : ℝ)) :
    ε * Real.logb 2 (n : ℝ) ≤ (k : ℝ) * Real.logb 2 3 + (r : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbr_le : (centralBinom r : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
    exact_mod_cast centralBinom_le_two_pow_pred hr
  have hS_le : (copyCeilingShare n (List.replicate k 2) : ℝ) ≤ 2 * (3 : ℝ) ^ k * (n : ℝ) :=
    binary_copy_ceiling_le k n
  have hprod : (n : ℝ) ^ (1 + ε) ≤ (2 : ℝ) ^ r * (3 : ℝ) ^ k * (n : ℝ) := by
    have h1 : (centralBinom r : ℝ) * (copyCeilingShare n (List.replicate k 2) : ℝ) ≤
        (2 : ℝ) ^ (r - 1) * (2 * (3 : ℝ) ^ k * (n : ℝ)) :=
      mul_le_mul hbr_le hS_le (Nat.cast_nonneg _) (by positivity)
    have h2r : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    linarith [hbound.trans h1, (by rw [← h2r]; ring : (2 : ℝ) ^ (r - 1) * (2 * (3 : ℝ) ^ k * (n : ℝ)) = (2 : ℝ) ^ r * (3 : ℝ) ^ k * (n : ℝ))]
  -- Divide by n > 0: n^ε ≤ 2^r * 3^k
  have hdiv : (n : ℝ) ^ ε ≤ (2 : ℝ) ^ r * (3 : ℝ) ^ k := by
    have hsplit : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [hsplit] at hprod
    nlinarith
  -- Take logb 2 of both sides
  have hlog_le : Real.logb 2 ((n : ℝ) ^ ε) ≤ Real.logb 2 ((2 : ℝ) ^ r * (3 : ℝ) ^ k) :=
    Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hn_pos ε) hdiv
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog_le
  linarith

end InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings
