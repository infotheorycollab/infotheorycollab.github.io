import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Codimension-r Subcode Second-Moment Barrier (Theorem 5)

Formalizes Theorem 5 (`thm:subcode-barrier`), Parts (a), (b), and (c) (both the finite-length
inequality and the asymptotic `(1 + o(1)) 2^{-r} μ` limit).
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset

section SubcodeBarrier

variable {m n : ℕ}

/-- Uniform linear map space `𝔽_2^m →ₗ 𝔽_2^n`. -/
abbrev BinGen (m n : ℕ) := (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable local instance instFintypeLinearMap {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] :
    Fintype (V →ₗ[ZMod 2] W) :=
  haveI : Finite (V →ₗ[ZMod 2] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Fintype.ofFinite _

noncomputable local instance instFintypeSubmodule {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Fintype (Submodule (ZMod 2) V) :=
  haveI : Finite (Submodule (ZMod 2) V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  Fintype.ofFinite _

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma card_submodule_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (U : Submodule (ZMod 2) V) [Fintype U] :
    Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
  let e : ↥U ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) U) → ZMod 2) :=
    LinearEquiv.ofFinrankEq ↥U _ (by simp)
  rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma linearIndependent_fin_cons_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {k : ℕ} {x : V} {w : Fin k → V} :
    LinearIndependent (ZMod 2) (Fin.cons x w : Fin (k + 1) → V) ↔
    LinearIndependent (ZMod 2) w ∧ x ∉ Submodule.span (ZMod 2) (Set.range w) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h
    refine ⟨fun c hc i => ?_, fun hx => ?_⟩
    · have h0 := h (Fin.cons 0 c) (by simpa [Fin.sum_univ_succ] using hc) i.succ
      simpa using h0
    · rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, hc⟩
      have hsum : ∑ i : Fin (k + 1),
          ((Fin.cons (1 : ZMod 2) c : Fin (k + 1) → ZMod 2) i) •
          ((Fin.cons x w : Fin (k + 1) → V) i) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, one_smul, hc]
        have h2 : x + x = (2 : ZMod 2) • x := by rw [two_smul]
        rw [h2, show (2 : ZMod 2) = 0 by decide, zero_smul]
      have h10 := h (Fin.cons (1 : ZMod 2) c) hsum 0
      simp at h10
  · rintro ⟨hw, hx⟩ c hc i
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0
    · rw [hc0, zero_smul, zero_add] at hc
      refine Fin.cases hc0 (fun j => hw (fun r => c r.succ) hc j) i
    · rw [hc0, one_smul] at hc
      have hxmem : x ∈ Submodule.span (ZMod 2) (Set.range w) := by
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun j => c j.succ, ?_⟩
        have h1 : ∑ j : Fin k, c j.succ • w j = -x := eq_neg_of_add_eq_zero_right hc
        have hneg : -x = x := by
          have : (-1 : ZMod 2) = 1 := by decide
          calc -x = (-1 : ZMod 2) • x := (neg_one_smul (ZMod 2) x).symm
            _ = (1 : ZMod 2) • x := by rw [this]
            _ = x := one_smul _ _
        rw [h1, hneg]
      exact absurd hxmem hx

/-- Avoiding event `E_W(G)`: no nonzero vector in `W` maps into `K`. -/
def avoidsSet (K : Finset (Fin n → ZMod 2)) (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (G : BinGen m n) : Prop :=
  ∀ x ∈ W, x ≠ 0 → G x ∉ K

/-- Probability of `E_W` under uniform `G : 𝔽_2^m →ₗ 𝔽_2^n`. -/
noncomputable def probAvoid (K : Finset (Fin n → ZMod 2))
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) : ℝ :=
  ((Finset.univ.filter (fun G : BinGen m n => avoidsSet K W G)).card : ℝ) /
    (Fintype.card (BinGen m n) : ℝ)

/-- Joint probability `Pr(E_{W₁} ∩ E_{W₂})`. -/
noncomputable def probAvoidInter (K : Finset (Fin n → ZMod 2))
    (W₁ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2)) : ℝ :=
  ((Finset.univ.filter (fun G : BinGen m n => avoidsSet K W₁ G ∧ avoidsSet K W₂ G)).card : ℝ) /
    (Fintype.card (BinGen m n) : ℝ)

/-- Number of codimension-`r` subspaces (dimension `m - r`) avoided by `G`. -/
noncomputable def avoidingSubcodeCount (K : Finset (Fin n → ZMod 2)) (r : ℕ)
    (G : BinGen m n) : ℕ :=
  (Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) =>
    Module.finrank (ZMod 2) W = m - r ∧ avoidsSet K W G)).card

/-- Expected number `E[Z_r]` of avoiding codimension-`r` subspaces. -/
noncomputable def expectedAvoidingSubcodes (K : Finset (Fin n → ZMod 2)) (r : ℕ) : ℝ :=
  (∑ G : BinGen m n, (avoidingSubcodeCount K r G : ℝ)) / (Fintype.card (BinGen m n) : ℝ)

/-- Second moment `E[Z_r^2]` of the number of avoiding codimension-`r` subspaces. -/
noncomputable def secondMomentAvoidingSubcodes (K : Finset (Fin n → ZMod 2)) (r : ℕ) : ℝ :=
  (∑ G : BinGen m n, (avoidingSubcodeCount K r G : ℝ) ^ 2) / (Fintype.card (BinGen m n) : ℝ)

lemma card_binGen_pos (m n : ℕ) : (0 : ℝ) < (Fintype.card (BinGen m n) : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma avoidsSet_mono {K : Finset (Fin n → ZMod 2)}
    {U W : Submodule (ZMod 2) (Fin m → ZMod 2)} (hUW : U ≤ W) {G : BinGen m n}
    (hG : avoidsSet K W G) : avoidsSet K U G :=
  fun x hxU hx0 => hG x (hUW hxU) hx0

lemma probAvoid_mono {K : Finset (Fin n → ZMod 2)}
    {U W : Submodule (ZMod 2) (Fin m → ZMod 2)} (hUW : U ≤ W) :
    probAvoid K W ≤ probAvoid K U := by
  unfold probAvoid
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (card_binGen_pos m n))
  exact_mod_cast card_le_card (fun G hG =>
    mem_filter.mpr ⟨mem_univ G, avoidsSet_mono hUW (mem_filter.mp hG).2⟩)

lemma probAvoid_le_one (K : Finset (Fin n → ZMod 2))
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) : probAvoid K W ≤ 1 := by
  unfold probAvoid
  rw [div_le_one (card_binGen_pos m n)]
  exact_mod_cast card_filter_le _ _

lemma probAvoid_nonneg (K : Finset (Fin n → ZMod 2))
    (W : Submodule (ZMod 2) (Fin m → ZMod 2)) : 0 ≤ probAvoid K W := by
  unfold probAvoid
  positivity

/-- Linear automorphisms of `𝔽_2^m` preserve `probAvoid`. -/
lemma probAvoid_map_equiv (K : Finset (Fin n → ZMod 2))
    (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (Φ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    probAvoid K (W.map Φ.toLinearMap) = probAvoid K W := by
  unfold probAvoid
  congr 1
  norm_cast
  refine Finset.card_bij (fun G _ => G.comp Φ.toLinearMap) ?_ ?_ ?_
  · intro G hG
    refine mem_filter.mpr ⟨mem_univ _, fun x hx hx0 => ?_⟩
    have hmem : Φ x ∈ W.map Φ.toLinearMap := ⟨x, hx, rfl⟩
    have hne : Φ x ≠ 0 := fun h => hx0 (Φ.injective (by simpa using h))
    exact (mem_filter.mp hG).2 (Φ x) hmem hne
  · intro G₁ _ G₂ _ h
    apply LinearMap.ext
    intro x
    have := congrArg (fun f : BinGen m n => f (Φ.symm x)) h
    simpa using this
  · intro H hH
    refine ⟨H.comp Φ.symm.toLinearMap, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro y hy hy0
      rcases hy with ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := fun h => hy0 (by simp [h])
      simpa using (mem_filter.mp hH).2 x hx hx0
    · ext x; simp

/-- Any two subspaces of equal dimension have equal `probAvoid`. -/
lemma probAvoid_eq_of_finrank_eq (K : Finset (Fin n → ZMod 2))
    {W₁ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂) :
    probAvoid K W₁ = probAvoid K W₂ := by
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl W₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl W₂
  have hdimC : Module.finrank (ZMod 2) C₁ = Module.finrank (ZMod 2) C₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hC₂
    omega
  let eW : ↥W₁ ≃ₗ[ZMod 2] ↥W₂ := LinearEquiv.ofFinrankEq ↥W₁ ↥W₂ hdim
  let eC : ↥C₁ ≃ₗ[ZMod 2] ↥C₂ := LinearEquiv.ofFinrankEq ↥C₁ ↥C₂ hdimC
  let e1 : (W₁ × C₁) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := Submodule.prodEquivOfIsCompl W₁ C₁ hC₁
  let e2 : (W₂ × C₂) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := Submodule.prodEquivOfIsCompl W₂ C₂ hC₂
  let Φ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    e1.symm.trans ((eW.prodCongr eC).trans e2)
  have hmap : W₁.map Φ.toLinearMap = W₂ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : e1.symm x = (⟨x, hx⟩, 0) := by
        apply e1.injective
        change e1 (e1.symm x) = (⟨x, hx⟩ : W₁).1 + (0 : C₁).1
        rw [LinearEquiv.apply_symm_apply]; simp
      have h2 : Φ x = (eW ⟨x, hx⟩).1 := by
        dsimp [Φ]
        rw [h1]
        change (eW ⟨x, hx⟩).1 + (eC 0).1 = (eW ⟨x, hx⟩).1
        simp
      show Φ x ∈ W₂
      rw [h2]
      exact (eW ⟨x, hx⟩).2
    · intro hy
      refine ⟨(eW.symm ⟨y, hy⟩).1, (eW.symm ⟨y, hy⟩).2, ?_⟩
      have h1 : e1.symm (eW.symm ⟨y, hy⟩).1 = (eW.symm ⟨y, hy⟩, 0) := by
        apply e1.injective
        change e1 (e1.symm (eW.symm ⟨y, hy⟩).1) = (eW.symm ⟨y, hy⟩).1 + (0 : C₁).1
        rw [LinearEquiv.apply_symm_apply]; simp
      dsimp [Φ]
      rw [h1]
      change (eW (eW.symm ⟨y, hy⟩)).1 + (eC 0).1 = y
      simp
  rw [← hmap, probAvoid_map_equiv]

/-- **Theorem 5(a) (`eq:subcode-corr`):** Positive correlation and conditional Cauchy–Schwarz lower
bound for equal-dimension subspaces `W₁, W₂` with intersection `U = W₁ ⊓ W₂`. -/
theorem subcode_barrier_part_a (K : Finset (Fin n → ZMod 2))
    (W₁ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hdim : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂)
    (hpos : 0 < probAvoid K W₁) :
    probAvoid K W₁ * probAvoid K W₂ / probAvoid K (W₁ ⊓ W₂) ≤ probAvoidInter K W₁ W₂ ∧
    probAvoid K W₁ * probAvoid K W₂ ≤ probAvoid K W₁ * probAvoid K W₂ / probAvoid K (W₁ ⊓ W₂) := by
  let U := W₁ ⊓ W₂
  have hU_le_W1 : U ≤ W₁ := inf_le_left
  have hU_le_W2 : U ≤ W₂ := inf_le_right
  have hU_pos : 0 < probAvoid K U := lt_of_lt_of_le hpos (probAvoid_mono hU_le_W1)
  have hp_eq : probAvoid K W₁ = probAvoid K W₂ := probAvoid_eq_of_finrank_eq K hdim
  obtain ⟨C₁', hC₁'⟩ := Submodule.exists_isCompl (Submodule.comap W₁.subtype U)
  obtain ⟨C₂', hC₂'⟩ := Submodule.exists_isCompl (Submodule.comap W₂.subtype U)
  let C₁ : Submodule (ZMod 2) (Fin m → ZMod 2) := C₁'.map W₁.subtype
  let C₂ : Submodule (ZMod 2) (Fin m → ZMod 2) := C₂'.map W₂.subtype
  have hC₁_le : C₁ ≤ W₁ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hC₂_le : C₂ ≤ W₂ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hUC1_disj : Disjoint U C₁ := by
    rw [Submodule.disjoint_def]
    rintro x hxU ⟨y, hyC, rfl⟩
    have hyU : y ∈ U.comap W₁.subtype := hxU
    have hy0 : y = 0 := Submodule.disjoint_def.mp hC₁'.disjoint y hyU hyC
    simp [hy0]
  have hUC2_disj : Disjoint U C₂ := by
    rw [Submodule.disjoint_def]
    rintro x hxU ⟨y, hyC, rfl⟩
    have hyU : y ∈ U.comap W₂.subtype := hxU
    have hy0 : y = 0 := Submodule.disjoint_def.mp hC₂'.disjoint y hyU hyC
    simp [hy0]
  have hW1_eq : U ⊔ C₁ = W₁ := by
    apply le_antisymm (sup_le hU_le_W1 hC₁_le)
    intro x hx
    have hmem : (⟨x, hx⟩ : W₁) ∈ (U.comap W₁.subtype) ⊔ C₁' := by
      rw [hC₁'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hx_eq : x = a.1 + b.1 := congrArg Subtype.val hab.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hW2_eq : U ⊔ C₂ = W₂ := by
    apply le_antisymm (sup_le hU_le_W2 hC₂_le)
    intro x hx
    have hmem : (⟨x, hx⟩ : W₂) ∈ (U.comap W₂.subtype) ⊔ C₂' := by
      rw [hC₂'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hx_eq : x = a.1 + b.1 := congrArg Subtype.val hab.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hW1C2_disj : Disjoint W₁ C₂ := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hxU : x ∈ U := ⟨hx1, hC₂_le hx2⟩
    exact Submodule.disjoint_def.mp hUC2_disj x hxU hx2
  obtain ⟨C₃, hC₃⟩ := Submodule.exists_isCompl (W₁ ⊔ W₂)
  have hdimC : Module.finrank (ZMod 2) C₁ = Module.finrank (ZMod 2) C₂ := by
    have h1 : Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) C₁ = Module.finrank (ZMod 2) W₁ := by
      have := Submodule.finrank_sup_add_finrank_inf_eq U C₁
      rw [hW1_eq, hUC1_disj.eq_bot, finrank_bot, add_zero] at this
      exact this.symm
    have h2 : Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) C₂ = Module.finrank (ZMod 2) W₂ := by
      have := Submodule.finrank_sup_add_finrank_inf_eq U C₂
      rw [hW2_eq, hUC2_disj.eq_bot, finrank_bot, add_zero] at this
      exact this.symm
    omega
  let eUC1 : (U × C₁) ≃ₗ[ZMod 2] W₁ :=
    LinearEquiv.ofBijective
      ((Submodule.inclusion hU_le_W1).coprod (Submodule.inclusion hC₁_le))
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨a, b⟩ hab
        have h0 : a.1 + b.1 = 0 := congrArg Subtype.val hab
        have ha : a.1 = -b.1 := eq_neg_of_add_eq_zero_left h0
        have hbU : b.1 ∈ U := by rw [← neg_neg b.1, ← ha]; exact U.neg_mem a.2
        have hb0 : b.1 = 0 := Submodule.disjoint_def.mp hUC1_disj b.1 hbU b.2
        have ha0 : a.1 = 0 := by simp [ha, hb0]
        exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0),
      by
        rintro ⟨x, hx⟩
        rw [← hW1_eq] at hx
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩⟩
  have hW12_eq : W₁ ⊔ C₂ = W₁ ⊔ W₂ := by
    rw [← hW2_eq, ← sup_assoc, sup_eq_left.mpr hU_le_W1]
  let eW1C2 : (W₁ × C₂) ≃ₗ[ZMod 2] (W₁ ⊔ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2)) :=
    LinearEquiv.ofBijective
      ((Submodule.inclusion le_sup_left).coprod (Submodule.inclusion (hC₂_le.trans le_sup_right)))
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨a, b⟩ hab
        have h0 : a.1 + b.1 = 0 := congrArg Subtype.val hab
        have ha : a.1 = -b.1 := eq_neg_of_add_eq_zero_left h0
        have hbW1 : b.1 ∈ W₁ := by rw [← neg_neg b.1, ← ha]; exact W₁.neg_mem a.2
        have hb0 : b.1 = 0 := Submodule.disjoint_def.mp hW1C2_disj b.1 hbW1 b.2
        have ha0 : a.1 = 0 := by simp [ha, hb0]
        exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0),
      by
        rintro ⟨x, hx⟩
        rw [← hW12_eq] at hx
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩⟩
  let eTop : ((W₁ ⊔ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2)) × C₃) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    Submodule.prodEquivOfIsCompl (W₁ ⊔ W₂) C₃ hC₃
  let E : (U × C₁ × C₂ × C₃) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun p => p.1.1 + p.2.1.1 + p.2.2.1.1 + p.2.2.2.1
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add, RingHom.id_apply]
      invFun := fun x =>
        let p3 := eTop.symm x
        let p2 := eW1C2.symm p3.1
        let p1 := eUC1.symm p2.1
        (p1.1, p1.2, p2.2, p3.2)
      left_inv := fun ⟨u, c1, c2, c3⟩ => by
        have h3 : eTop ((eW1C2 ((eUC1 (u, c1)), c2)), c3) = u.1 + c1.1 + c2.1 + c3.1 := by
          change (u.1 + c1.1 + c2.1) + c3.1 = u.1 + c1.1 + c2.1 + c3.1; rfl
        have hp3 : eTop.symm (u.1 + c1.1 + c2.1 + c3.1) = ((eW1C2 ((eUC1 (u, c1)), c2)), c3) := by
          rw [← h3, LinearEquiv.symm_apply_apply]
        simp [hp3]
      right_inv := fun x => by
        have h1 : (eUC1 (eUC1.symm (eW1C2.symm (eTop.symm x).1).1)).1 = (eW1C2.symm (eTop.symm x).1).1.1 := by
          simp
        have h2 : (eW1C2 (eW1C2.symm (eTop.symm x).1)).1 = (eTop.symm x).1.1 := by
          simp
        have h3 : eTop (eTop.symm x) = x := LinearEquiv.apply_symm_apply eTop x
        change (eUC1.symm (eW1C2.symm (eTop.symm x).1).1).1.1 +
               (eUC1.symm (eW1C2.symm (eTop.symm x).1).1).2.1 +
               (eW1C2.symm (eTop.symm x).1).2.1 +
               (eTop.symm x).2.1 = x
        have h1' : (eUC1.symm (eW1C2.symm (eTop.symm x).1).1).1.1 +
                   (eUC1.symm (eW1C2.symm (eTop.symm x).1).1).2.1 =
                   (eW1C2.symm (eTop.symm x).1).1.1 := h1
        have h2' : (eW1C2.symm (eTop.symm x).1).1.1 + (eW1C2.symm (eTop.symm x).1).2.1 =
                   (eTop.symm x).1.1 := h2
        have h3' : (eTop.symm x).1.1 + (eTop.symm x).2.1 = x := h3
        rw [h1', h2', h3'] }
  let Y := Fin n → ZMod 2
  let Tup := (U →ₗ[ZMod 2] Y) × (C₁ →ₗ[ZMod 2] Y) × (C₂ →ₗ[ZMod 2] Y) × (C₃ →ₗ[ZMod 2] Y)
  let mkG : Tup ≃ BinGen m n :=
    { toFun := fun t =>
        ((t.1.coprod (t.2.1.coprod (t.2.2.1.coprod t.2.2.2)))).comp E.symm.toLinearMap
      invFun := fun G =>
        (G.comp U.subtype, G.comp C₁.subtype, G.comp C₂.subtype, G.comp C₃.subtype)
      left_inv := fun ⟨gU, g1, g2, g3⟩ => by
        have hU : ∀ u : U, E (u, 0, 0, 0) = u.1 := fun u => by simp [E]
        have h1 : ∀ c1 : C₁, E (0, c1, 0, 0) = c1.1 := fun c1 => by simp [E]
        have h2 : ∀ c2 : C₂, E (0, 0, c2, 0) = c2.1 := fun c2 => by simp [E]
        have h3 : ∀ c3 : C₃, E (0, 0, 0, c3) = c3.1 := fun c3 => by simp [E]
        ext u <;> simp [← hU, ← h1, ← h2, ← h3]
      right_inv := fun G => by
        apply LinearMap.ext; intro x
        have hx := E.apply_symm_apply x
        rcases hx_symm : E.symm x with ⟨u, c1, c2, c3⟩
        rw [hx_symm] at hx
        have hx' : u.1 + c1.1 + c2.1 + c3.1 = x := hx
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [hx_symm]
        simp only [LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.coe_subtype, ← hx', map_add]
        abel }
  let P_U : (U →ₗ[ZMod 2] Y) → Prop := fun gU => ∀ u : U, u ≠ 0 → gU u ∉ K
  let P_1 : (U →ₗ[ZMod 2] Y) → (C₁ →ₗ[ZMod 2] Y) → Prop :=
    fun gU g1 => ∀ (u : U) (c1 : C₁), (u ≠ 0 ∨ c1 ≠ 0) → gU u + g1 c1 ∉ K
  let P_2 : (U →ₗ[ZMod 2] Y) → (C₂ →ₗ[ZMod 2] Y) → Prop :=
    fun gU g2 => ∀ (u : U) (c2 : C₂), (u ≠ 0 ∨ c2 ≠ 0) → gU u + g2 c2 ∉ K
  have hmkU : ∀ t : Tup, avoidsSet K U (mkG t) ↔ P_U t.1 := by
    rintro ⟨gU, g1, g2, g3⟩
    constructor
    · intro h u hu0
      have hE : E (u, 0, 0, 0) = u.1 := by simp [E]
      have := h u.1 u.2 (fun h0 => hu0 (Subtype.ext h0))
      change gU u ∉ K
      have hval : mkG (gU, g1, g2, g3) u.1 = gU u := by
        dsimp only [mkG, Equiv.coe_fn_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [← hE, LinearEquiv.symm_apply_apply]; simp
      rwa [← hval]
    · intro h x hxU hx0
      have hE : E (⟨x, hxU⟩, 0, 0, 0) = x := by simp [E]
      have := h ⟨x, hxU⟩ (fun h0 => hx0 (congrArg Subtype.val h0))
      have hval : mkG (gU, g1, g2, g3) x = gU ⟨x, hxU⟩ := by
        dsimp only [mkG, Equiv.coe_fn_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hsymm : E.symm x = (⟨x, hxU⟩, 0, 0, 0) := E.symm_apply_eq.mpr hE.symm
        rw [hsymm]; simp
      rwa [hval]
  have hmk1 : ∀ t : Tup, avoidsSet K W₁ (mkG t) ↔ P_1 t.1 t.2.1 := by
    rintro ⟨gU, g1, g2, g3⟩
    constructor
    · intro h u c1 hne
      have hE : E (u, c1, 0, 0) = u.1 + c1.1 := by simp [E]
      have hmem : u.1 + c1.1 ∈ W₁ := W₁.add_mem (hU_le_W1 u.2) (hC₁_le c1.2)
      have hsum0 : u.1 + c1.1 ≠ 0 := by
        intro h0
        have hu : u.1 = -c1.1 := eq_neg_of_add_eq_zero_left h0
        have hcU : c1.1 ∈ U := by rw [← neg_neg c1.1, ← hu]; exact U.neg_mem u.2
        have hc0 : c1.1 = 0 := Submodule.disjoint_def.mp hUC1_disj c1.1 hcU c1.2
        have hu0 : u.1 = 0 := by simp [hu, hc0]
        rcases hne with h1 | h2
        · exact h1 (Subtype.ext hu0)
        · exact h2 (Subtype.ext hc0)
      have := h (u.1 + c1.1) hmem hsum0
      simpa [mkG, ← hE] using this
    · intro h x hxW1 hx0
      rw [← hW1_eq] at hxW1
      rcases Submodule.mem_sup.mp hxW1 with ⟨a, ha, b, hb, rfl⟩
      have hE : E (⟨a, ha⟩, ⟨b, hb⟩, 0, 0) = a + b := by simp [E]
      have hne : (⟨a, ha⟩ : U) ≠ 0 ∨ (⟨b, hb⟩ : C₁) ≠ 0 := by
        by_contra hboth
        push_neg at hboth
        have ha0 : a = 0 := congrArg Subtype.val hboth.1
        have hb0 : b = 0 := congrArg Subtype.val hboth.2
        exact hx0 (by simp [ha0, hb0])
      have := h ⟨a, ha⟩ ⟨b, hb⟩ hne
      simpa [mkG, ← hE] using this
  have hmk2 : ∀ t : Tup, avoidsSet K W₂ (mkG t) ↔ P_2 t.1 t.2.2.1 := by
    rintro ⟨gU, g1, g2, g3⟩
    constructor
    · intro h u c2 hne
      have hE : E (u, 0, c2, 0) = u.1 + c2.1 := by simp [E]
      have hmem : u.1 + c2.1 ∈ W₂ := W₂.add_mem (hU_le_W2 u.2) (hC₂_le c2.2)
      have hsum0 : u.1 + c2.1 ≠ 0 := by
        intro h0
        have hu : u.1 = -c2.1 := eq_neg_of_add_eq_zero_left h0
        have hcU : c2.1 ∈ U := by rw [← neg_neg c2.1, ← hu]; exact U.neg_mem u.2
        have hc0 : c2.1 = 0 := Submodule.disjoint_def.mp hUC2_disj c2.1 hcU c2.2
        have hu0 : u.1 = 0 := by simp [hu, hc0]
        rcases hne with h1 | h2
        · exact h1 (Subtype.ext hu0)
        · exact h2 (Subtype.ext hc0)
      have := h (u.1 + c2.1) hmem hsum0
      simpa [mkG, ← hE] using this
    · intro h x hxW2 hx0
      rw [← hW2_eq] at hxW2
      rcases Submodule.mem_sup.mp hxW2 with ⟨a, ha, b, hb, rfl⟩
      have hE : E (⟨a, ha⟩, 0, ⟨b, hb⟩, 0) = a + b := by simp [E]
      have hne : (⟨a, ha⟩ : U) ≠ 0 ∨ (⟨b, hb⟩ : C₂) ≠ 0 := by
        by_contra hboth
        push_neg at hboth
        have ha0 : a = 0 := congrArg Subtype.val hboth.1
        have hb0 : b = 0 := congrArg Subtype.val hboth.2
        exact hx0 (by simp [ha0, hb0])
      have := h ⟨a, ha⟩ ⟨b, hb⟩ hne
      simpa [mkG, ← hE] using this
  let eC : C₁ ≃ₗ[ZMod 2] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ hdimC
  let c1 (gU : U →ₗ[ZMod 2] Y) : ℕ := (Finset.univ.filter (fun g1 => P_1 gU g1)).card
  let c2 (gU : U →ₗ[ZMod 2] Y) : ℕ := (Finset.univ.filter (fun g2 => P_2 gU g2)).card
  have hc_eq : ∀ gU, c1 gU = c2 gU := by
    intro gU
    refine Finset.card_bij (fun g1 _ => g1.comp eC.symm.toLinearMap) ?_ ?_ ?_
    · intro g1 hg1
      refine mem_filter.mpr ⟨mem_univ _, fun u x hne => ?_⟩
      have hne' : u ≠ 0 ∨ eC.symm x ≠ 0 := hne.imp_right (fun hx h0 => hx (by
        have := congrArg eC h0; simpa using this))
      exact (mem_filter.mp hg1).2 u (eC.symm x) hne'
    · intro a _ b _ h
      apply LinearMap.ext; intro x
      have := congrArg (fun f : C₂ →ₗ[ZMod 2] Y => f (eC x)) h
      simpa using this
    · intro g2 hg2
      refine ⟨g2.comp eC.toLinearMap, mem_filter.mpr ⟨mem_univ _, fun u x hne => ?_⟩, ?_⟩
      · have hne' : u ≠ 0 ∨ eC x ≠ 0 := hne.imp_right (fun hx h0 => hx (eC.injective (by simpa using h0)))
        exact (mem_filter.mp hg2).2 u (eC x) hne'
      · ext x; simp
  have hc1_zero : ∀ gU, ¬ P_U gU → c1 gU = 0 := by
    intro gU hnot
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g1 _ hP1
    apply hnot
    intro u hu0
    have := hP1 u 0 (Or.inl hu0)
    simpa using this
  let N_U : ℝ := (Fintype.card (U →ₗ[ZMod 2] Y) : ℝ)
  let N_1 : ℝ := (Fintype.card (C₁ →ₗ[ZMod 2] Y) : ℝ)
  let N_2 : ℝ := (Fintype.card (C₂ →ₗ[ZMod 2] Y) : ℝ)
  let N_3 : ℝ := (Fintype.card (C₃ →ₗ[ZMod 2] Y) : ℝ)
  have hN1_eq_N2 : N_1 = N_2 := by
    dsimp [N_1, N_2]
    norm_cast
    exact Fintype.card_congr
      { toFun := fun f => f.comp eC.symm.toLinearMap
        invFun := fun g => g.comp eC.toLinearMap
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp }
  have hcardG : (Fintype.card (BinGen m n) : ℝ) = N_U * N_1 * N_2 * N_3 := by
    have h := Fintype.card_congr mkG.symm
    simp only [Tup, Fintype.card_prod] at h
    rw [h]
    push_cast
    ring
  have hN_pos : 0 < N_U ∧ 0 < N_1 ∧ 0 < N_2 ∧ 0 < N_3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.cast_pos.mpr Fintype.card_pos
    · exact Nat.cast_pos.mpr Fintype.card_pos
    · exact Nat.cast_pos.mpr Fintype.card_pos
    · exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardU :
      ((Finset.univ.filter (fun G : BinGen m n => avoidsSet K U G)).card : ℝ) =
      ((Finset.univ.filter P_U).card : ℝ) * N_1 * N_2 * N_3 := by
    have hbij : (Finset.univ.filter (fun G : BinGen m n => avoidsSet K U G)).card =
        (Finset.univ.filter (fun t : Tup => P_U t.1)).card := by
      refine Finset.card_bij (fun G _ => mkG.symm G) ?_ ?_ ?_
      · intro G hG
        exact mem_filter.mpr ⟨mem_univ _, (hmkU (mkG.symm G)).mp (by simpa using (mem_filter.mp hG).2)⟩
      · intro G₁ _ G₂ _ h; exact mkG.symm.injective h
      · intro t ht
        exact ⟨mkG t, mem_filter.mpr ⟨mem_univ _, (hmkU t).mpr (mem_filter.mp ht).2⟩, by simp⟩
    rw [hbij]
    have hprod_card : (Finset.univ.filter (fun t : Tup => P_U t.1)).card =
        (Finset.univ.filter P_U).card * Fintype.card (C₁ →ₗ[ZMod 2] Y) *
        Fintype.card (C₂ →ₗ[ZMod 2] Y) * Fintype.card (C₃ →ₗ[ZMod 2] Y) := by
      have h1 : (Finset.univ.filter (fun t : Tup => P_U t.1)).card =
          ((Finset.univ.filter P_U) ×ˢ (Finset.univ : Finset ((C₁ →ₗ[ZMod 2] Y) × (C₂ →ₗ[ZMod 2] Y) × (C₃ →ₗ[ZMod 2] Y)))).card := by
        refine Finset.card_bij (fun t _ => (t.1, t.2))
          (fun t ht => Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, mem_univ _⟩)
          (fun t₁ _ t₂ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
          (fun p hp => ⟨p, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (Finset.mem_product.mp hp).1).2⟩, rfl⟩)
      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      ring
    rw [hprod_card]
    push_cast [N_1, N_2, N_3]
    ring
  have hcardW1 :
      ((Finset.univ.filter (fun G : BinGen m n => avoidsSet K W₁ G)).card : ℝ) =
      (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ)) * N_2 * N_3 := by
    have hbij : (Finset.univ.filter (fun G : BinGen m n => avoidsSet K W₁ G)).card =
        (Finset.univ.filter (fun t : Tup => P_1 t.1 t.2.1)).card := by
      refine Finset.card_bij (fun G _ => mkG.symm G) ?_ ?_ ?_
      · intro G hG
        exact mem_filter.mpr ⟨mem_univ _, (hmk1 (mkG.symm G)).mp (by simpa using (mem_filter.mp hG).2)⟩
      · intro G₁ _ G₂ _ h; exact mkG.symm.injective h
      · intro t ht
        exact ⟨mkG t, mem_filter.mpr ⟨mem_univ _, (hmk1 t).mpr (mem_filter.mp ht).2⟩, by simp⟩
    rw [hbij]
    have hsum : (Finset.univ.filter (fun t : Tup => P_1 t.1 t.2.1)).card =
        (∑ gU : U →ₗ[ZMod 2] Y, c1 gU) *
        Fintype.card (C₂ →ₗ[ZMod 2] Y) * Fintype.card (C₃ →ₗ[ZMod 2] Y) := by
      have hfib : (Finset.univ.filter (fun t : Tup => P_1 t.1 t.2.1)).card =
          ∑ gU : U →ₗ[ZMod 2] Y,
            ((Finset.univ.filter (fun g1 => P_1 gU g1)) ×ˢ
             ((Finset.univ : Finset (C₂ →ₗ[ZMod 2] Y)) ×ˢ
              (Finset.univ : Finset (C₃ →ₗ[ZMod 2] Y)))).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun gU _ => ?_
        rw [card_product, card_product, Finset.card_filter]
        simp only [Fintype.sum_prod_type, Finset.card_univ]
        rw [Finset.sum_mul]
        refine sum_congr rfl fun g1 _ => ?_
        by_cases h1 : P_1 gU g1 <;> simp [h1, mul_assoc]
      rw [hfib]
      simp only [card_product, card_univ, c1]
      rw [← sum_mul, mul_assoc]
    rw [hsum]
    have hrestrict : ∑ gU : U →ₗ[ZMod 2] Y, c1 gU = ∑ gU ∈ Finset.univ.filter P_U, c1 gU := by
      rw [← sum_filter_add_sum_filter_not Finset.univ P_U]
      have h0 : ∑ gU ∈ Finset.univ.filter (fun gU => ¬ P_U gU), c1 gU = 0 :=
        sum_eq_zero fun gU hgU => hc1_zero gU (mem_filter.mp hgU).2
      rw [h0, add_zero]
    rw [hrestrict]
    push_cast [N_2, N_3]
    ring
  have hcardInter :
      ((Finset.univ.filter (fun G : BinGen m n => avoidsSet K W₁ G ∧ avoidsSet K W₂ G)).card : ℝ) =
      (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ) ^ 2) * N_3 := by
    have hbij : (Finset.univ.filter (fun G : BinGen m n => avoidsSet K W₁ G ∧ avoidsSet K W₂ G)).card =
        (Finset.univ.filter (fun t : Tup => P_1 t.1 t.2.1 ∧ P_2 t.1 t.2.2.1)).card := by
      refine Finset.card_bij (fun G _ => mkG.symm G) ?_ ?_ ?_
      · intro G hG
        have h := (mem_filter.mp hG).2
        exact mem_filter.mpr ⟨mem_univ _,
          (hmk1 (mkG.symm G)).mp (by simpa using h.1),
          (hmk2 (mkG.symm G)).mp (by simpa using h.2)⟩
      · intro G₁ _ G₂ _ h; exact mkG.symm.injective h
      · intro t ht
        have h := (mem_filter.mp ht).2
        exact ⟨mkG t, mem_filter.mpr ⟨mem_univ _, (hmk1 t).mpr h.1, (hmk2 t).mpr h.2⟩, by simp⟩
    rw [hbij]
    have hsum : (Finset.univ.filter (fun t : Tup => P_1 t.1 t.2.1 ∧ P_2 t.1 t.2.2.1)).card =
        (∑ gU : U →ₗ[ZMod 2] Y, c1 gU * c2 gU) * Fintype.card (C₃ →ₗ[ZMod 2] Y) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine sum_congr rfl fun gU _ => ?_
      simp only [Fintype.sum_prod_type, c1, c2, Finset.card_filter]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine sum_congr rfl fun g1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun g2 _ => ?_
      by_cases h1 : P_1 gU g1 <;> by_cases h2 : P_2 gU g2 <;> simp [h1, h2]
    rw [hsum]
    have hrestrict : ∑ gU : U →ₗ[ZMod 2] Y, c1 gU * c2 gU =
        ∑ gU ∈ Finset.univ.filter P_U, c1 gU * c1 gU := by
      rw [← sum_filter_add_sum_filter_not Finset.univ P_U]
      have h0 : ∑ gU ∈ Finset.univ.filter (fun gU => ¬ P_U gU), c1 gU * c2 gU = 0 :=
        sum_eq_zero fun gU hgU => by rw [hc1_zero gU (mem_filter.mp hgU).2, zero_mul]
      rw [h0, add_zero]
      exact sum_congr rfl fun gU _ => by rw [hc_eq gU]
    rw [hrestrict]
    push_cast [N_3]
    simp_rw [sq]
  have hCS : (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ)) ^ 2 ≤
      ((Finset.univ.filter P_U).card : ℝ) * (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter P_U) (fun _ => (1 : ℝ)) (fun gU => (c1 gU : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hmain : probAvoid K W₁ * probAvoid K W₂ / probAvoid K U ≤ probAvoidInter K W₁ W₂ := by
    rw [← hp_eq, div_le_iff₀ hU_pos]
    unfold probAvoid probAvoidInter
    rw [hcardU, hcardW1, hcardInter, hcardG, hN1_eq_N2]
    have hNU : N_U ≠ 0 := ne_of_gt hN_pos.1
    have hN2 : N_2 ≠ 0 := ne_of_gt hN_pos.2.2.1
    have hN3 : N_3 ≠ 0 := ne_of_gt hN_pos.2.2.2
    have hden_pos : 0 < N_2 ^ 2 * N_3 * N_U ^ 2 := by positivity
    have hL : (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ)) * N_2 * N_3 / (N_U * N_2 * N_2 * N_3) *
        ((∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ)) * N_2 * N_3 / (N_U * N_2 * N_2 * N_3)) =
        (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ)) ^ 2 / (N_U ^ 2 * N_2 ^ 2) := by
      field_simp [hNU, hN2, hN3]
    have hR : (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ) ^ 2) * N_3 / (N_U * N_2 * N_2 * N_3) *
        (((Finset.univ.filter P_U).card : ℝ) * N_2 * N_2 * N_3 / (N_U * N_2 * N_2 * N_3)) =
        ((Finset.univ.filter P_U).card : ℝ) * (∑ gU ∈ Finset.univ.filter P_U, (c1 gU : ℝ) ^ 2) / (N_U ^ 2 * N_2 ^ 2) := by
      field_simp [hNU, hN2, hN3]
    rw [hL, hR]
    exact div_le_div_of_nonneg_right hCS (by positivity)
  refine ⟨hmain, ?_⟩
  have h1 : probAvoid K U ≤ 1 := probAvoid_le_one K U
  have hprod_nonneg : 0 ≤ probAvoid K W₁ * probAvoid K W₂ :=
    mul_nonneg (probAvoid_nonneg K W₁) (probAvoid_nonneg K W₂)
  rw [le_div_iff₀ hU_pos]
  nlinarith

/-- For a nonzero `x ∈ 𝔽_2^m`, the evaluation map `G ↦ G x` is uniform onto `𝔽_2^n`. -/
lemma card_eval_mem (K : Finset (Fin n → ZMod 2)) {x : Fin m → ZMod 2} (hx : x ≠ 0) :
    ((Finset.univ.filter (fun G : BinGen m n => G x ∈ K)).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) = (K.card : ℝ) / (2 : ℝ) ^ n := by
  let L : BinGen m n →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun G => G x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    have hi1 : x i = 1 := by
      rcases zmod2_eq_zero_or_one (x i) with hxi | hxi
      · exact absurd hxi hi
      · exact hxi
    refine ⟨{ toFun := fun v => (v i) • y
              map_add' := fun u v => by simp [add_smul]
              map_smul' := fun c v => by simp [mul_smul] }, ?_⟩
    simp [L, hi1]
  have hker : ∀ y : Fin n → ZMod 2,
      (Finset.univ.filter (fun G : BinGen m n => L G = y)).card =
      Fintype.card (LinearMap.ker L) := by
    intro y
    obtain ⟨G₀, rfl⟩ := hsurj y
    refine Finset.card_bij (fun G hG => (⟨G - G₀, by
      simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (mem_filter.mp hG).2⟩ : LinearMap.ker L))
      (fun _ _ => mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by simp [H.2]⟩, by ext v; simp⟩)
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * 2 ^ n := by
    have h1 : Fintype.card (BinGen m n) =
        ∑ y : Fin n → ZMod 2, (Finset.univ.filter (fun G : BinGen m n => L G = y)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext G; simp
      · intro y₁ _ y₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro G h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [h1]
    simp_rw [hker, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    ring
  have hnum : (Finset.univ.filter (fun G : BinGen m n => G x ∈ K)).card =
      K.card * Fintype.card (LinearMap.ker L) := by
    have h1 : Finset.univ.filter (fun G : BinGen m n => G x ∈ K) =
        K.biUnion (fun y => Finset.univ.filter (fun G : BinGen m n => L G = y)) := by
      ext G; simp [L]
    rw [h1, Finset.card_biUnion]
    · simp_rw [hker, Finset.sum_const, smul_eq_mul]
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro G h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hnum, htot]
  push_cast
  have hker_pos : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hker_pos]

/-- For distinct nonzero `x, y ∈ 𝔽_2^m`, `(G x, G y)` is uniform onto `𝔽_2^n × 𝔽_2^n`. -/
lemma card_eval_pair_mem (K : Finset (Fin n → ZMod 2)) {x y : Fin m → ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ((Finset.univ.filter (fun G : BinGen m n => G x ∈ K ∧ G y ∈ K)).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) = ((K.card : ℝ) / (2 : ℝ) ^ n) ^ 2 := by
  let L : BinGen m n →ₗ[ZMod 2] (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    { toFun := fun G => (G x, G y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hind : LinearIndependent (ZMod 2) ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • x + c 1 • y = 0 := by
      simpa [Fin.sum_univ_two] using hc
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
    · fin_cases i <;> simp [hc0, hc1]
    · simp [hc0, hc1] at hsum; exact absurd hsum hy
    · simp [hc0, hc1] at hsum; exact absurd hsum hx
    · simp [hc0, hc1] at hsum
      have : x = y := by
        have h2 := eq_neg_of_add_eq_zero_left hsum
        funext j
        have hj := congrFun h2 j
        rcases zmod2_eq_zero_or_one (x j) with hxj | hxj <;>
        rcases zmod2_eq_zero_or_one (y j) with hyj | hyj <;> simp_all
      exact absurd this hxy
  have hsurj : Function.Surjective L := by
    rintro ⟨u, v⟩
    let f : Submodule.span (ZMod 2) (Set.range ![x, y]) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      (Module.Basis.span hind).constr (ZMod 2) ![u, v]
    obtain ⟨G, hG⟩ := f.exists_extend
    refine ⟨G, Prod.ext ?_ ?_⟩
    · have hxmem : x ∈ Submodule.span (ZMod 2) (Set.range ![x, y]) :=
        Submodule.subset_span ⟨0, rfl⟩
      change G x = u
      have h1 : G x = f ⟨x, hxmem⟩ := by
        simpa using LinearMap.congr_fun hG ⟨x, hxmem⟩
      rw [h1]
      have hbx : (⟨x, hxmem⟩ : Submodule.span (ZMod 2) (Set.range ![x, y])) = Module.Basis.span hind 0 := by
        ext; simp [Module.Basis.span_apply]
      rw [hbx, Module.Basis.constr_basis]; rfl
    · have hymem : y ∈ Submodule.span (ZMod 2) (Set.range ![x, y]) :=
        Submodule.subset_span ⟨1, rfl⟩
      change G y = v
      have h1 : G y = f ⟨y, hymem⟩ := by
        simpa using LinearMap.congr_fun hG ⟨y, hymem⟩
      rw [h1]
      have hby : (⟨y, hymem⟩ : Submodule.span (ZMod 2) (Set.range ![x, y])) = Module.Basis.span hind 1 := by
        ext; simp [Module.Basis.span_apply]
      rw [hby, Module.Basis.constr_basis]; rfl
  have hker : ∀ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      (Finset.univ.filter (fun G : BinGen m n => L G = p)).card =
      Fintype.card (LinearMap.ker L) := by
    intro p
    obtain ⟨G₀, rfl⟩ := hsurj p
    refine Finset.card_bij (fun G hG => (⟨G - G₀, by
      simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (mem_filter.mp hG).2⟩ : LinearMap.ker L))
      (fun _ _ => mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by simp [H.2]⟩, by ext v; simp⟩)
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * (2 ^ n) ^ 2 := by
    have h1 : Fintype.card (BinGen m n) =
        ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          (Finset.univ.filter (fun G : BinGen m n => L G = p)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext G; simp
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro G h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [h1]
    simp_rw [hker, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    ring
  have hnum : (Finset.univ.filter (fun G : BinGen m n => G x ∈ K ∧ G y ∈ K)).card =
      (K.card) ^ 2 * Fintype.card (LinearMap.ker L) := by
    have h1 : Finset.univ.filter (fun G : BinGen m n => G x ∈ K ∧ G y ∈ K) =
        (K ×ˢ K).biUnion (fun p => Finset.univ.filter (fun G : BinGen m n => L G = p)) := by
      ext G; simp [L]
    rw [h1, Finset.card_biUnion]
    · simp_rw [hker, Finset.sum_const, card_product, smul_eq_mul, sq]
    · intro p₁ _ p₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro G h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hnum, htot]
  push_cast
  have hker_pos : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hker_pos]

/-- **Theorem 5(b):** Chebyshev upper bound `Pr(E_U) ≤ (1 - a) / ((2^j - 1) a)` for any subspace `U`
of dimension `j ≥ 1` and `a = |K| / 2^n > 0`. -/
theorem subcode_barrier_part_b (K : Finset (Fin n → ZMod 2))
    (hKpos : 0 < K.card)
    (U : Submodule (ZMod 2) (Fin m → ZMod 2))
    (j : ℕ) (hj : 1 ≤ j) (hdim : Module.finrank (ZMod 2) U = j) :
    let a : ℝ := (K.card : ℝ) / (2 : ℝ) ^ n
    probAvoid K U ≤ (1 - a) / (((2 : ℝ) ^ j - 1) * a) := by
  intro a
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let U0 : Finset (Fin m → ZMod 2) := (Finset.univ.filter (fun x => x ∈ U ∧ x ≠ 0))
  have hU0_card : U0.card = 2 ^ j - 1 := by
    have hcardU : (Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∈ U)).card = 2 ^ j := by
      have h1 : (Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∈ U)).card = Fintype.card U := by
        refine Finset.card_bij (fun x hx => (⟨x, (mem_filter.mp hx).2⟩ : U))
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, mem_filter.mpr ⟨mem_univ _, u.2⟩, rfl⟩)
      rw [h1, card_submodule_zmod2, hdim]
    have h0mem : (0 : Fin m → ZMod 2) ∈ Finset.univ.filter (fun x => x ∈ U) :=
      mem_filter.mpr ⟨mem_univ _, U.zero_mem⟩
    have hU0_eq : U0 = (Finset.univ.filter (fun x => x ∈ U)).erase 0 := by
      ext x; simp [U0, and_comm]
    rw [hU0_eq, Finset.card_erase_of_mem h0mem, hcardU]
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ j - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
    linarith
  let N_G (G : BinGen m n) : ℝ := ∑ x ∈ U0, if G x ∈ K then (1 : ℝ) else 0
  let μ : ℝ := ((2 : ℝ) ^ j - 1) * a
  have hμ_pos : 0 < μ := mul_pos hM_pos ha_pos
  have hU0_cast : (U0.card : ℝ) = (2 : ℝ) ^ j - 1 := by
    rw [hU0_card]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    rw [Nat.cast_sub h1]; push_cast; rfl
  have hE1 : (∑ G : BinGen m n, N_G G) / (Fintype.card (BinGen m n) : ℝ) = μ := by
    simp_rw [N_G]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ x ∈ U0,
        (∑ G : BinGen m n, if G x ∈ K then (1 : ℝ) else 0) / (Fintype.card (BinGen m n) : ℝ) = a := by
      intro x hx
      have hx0 : x ≠ 0 := (mem_filter.mp hx).2.2
      have h1 : (∑ G : BinGen m n, if G x ∈ K then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun G : BinGen m n => G x ∈ K)).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [h1]
      exact card_eval_mem K hx0
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hU0_cast]
  have hE2 : (∑ G : BinGen m n, (N_G G) ^ 2) / (Fintype.card (BinGen m n) : ℝ) =
      μ + ((2 : ℝ) ^ j - 1) * ((2 : ℝ) ^ j - 2) * a ^ 2 := by
    have hsq : ∀ G : BinGen m n, (N_G G) ^ 2 =
        ∑ x ∈ U0, ∑ y ∈ U0, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0 := by
      intro G
      simp_rw [N_G, sq, Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : G x ∈ K <;> by_cases hy : G y ∈ K <;> simp [hx, hy]
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    have hinner : ∀ x ∈ U0,
        (∑ G : BinGen m n, ∑ y ∈ U0, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) /
          (Fintype.card (BinGen m n) : ℝ) =
        a + ((2 : ℝ) ^ j - 2) * a ^ 2 := by
      intro x hx
      rw [Finset.sum_comm, Finset.sum_div]
      rw [← Finset.add_sum_erase _ _ hx]
      have hx0 : x ≠ 0 := (mem_filter.mp hx).2.2
      have hdiag : (∑ G : BinGen m n, if G x ∈ K ∧ G x ∈ K then (1 : ℝ) else 0) /
          (Fintype.card (BinGen m n) : ℝ) = a := by
        have h1 : (∑ G : BinGen m n, if G x ∈ K ∧ G x ∈ K then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun G : BinGen m n => G x ∈ K)).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [h1]
        exact card_eval_mem K hx0
      have hoff : ∀ y ∈ U0.erase x,
          (∑ G : BinGen m n, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) /
            (Fintype.card (BinGen m n) : ℝ) = a ^ 2 := by
        intro y hy
        have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        have hy0 : y ≠ 0 := (mem_filter.mp (Finset.mem_of_mem_erase hy)).2.2
        have h1 : (∑ G : BinGen m n, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun G : BinGen m n => G x ∈ K ∧ G y ∈ K)).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [h1]
        exact card_eval_pair_mem K hx0 hy0 hxy
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hx]
      have hge1 : 1 ≤ U0.card := Finset.one_le_card.mpr ⟨x, hx⟩
      rw [Nat.cast_sub hge1, hU0_cast]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hU0_cast]
    dsimp [μ]
    ring
  have hvar : (∑ G : BinGen m n, (N_G G - μ) ^ 2) / (Fintype.card (BinGen m n) : ℝ) =
      μ * (1 - a) := by
    have hexp : ∀ G, (N_G G - μ) ^ 2 = (N_G G) ^ 2 - 2 * μ * N_G G + μ ^ 2 := fun G => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_div, sub_div, mul_div_assoc, hE2, hE1, mul_div_cancel_left₀ _ (ne_of_gt (card_binGen_pos m n))]
    dsimp [μ]
    ring
  have hcheb : probAvoid K U * μ ^ 2 ≤
      (∑ G : BinGen m n, (N_G G - μ) ^ 2) / (Fintype.card (BinGen m n) : ℝ) := by
    unfold probAvoid
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (card_binGen_pos m n))
    have hle : ((Finset.univ.filter (fun G : BinGen m n => avoidsSet K U G)).card : ℝ) * μ ^ 2 =
        ∑ G ∈ Finset.univ.filter (fun G : BinGen m n => avoidsSet K U G), (N_G G - μ) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine sum_congr rfl fun G hG => ?_
      have hN0 : N_G G = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hxU := (mem_filter.mp hx).2
        have hnot : G x ∉ K := (mem_filter.mp hG).2 x hxU.1 hxU.2
        simp [hnot]
      rw [hN0]; ring
    rw [hle]
    exact Finset.sum_le_univ_sum_of_nonneg fun G => sq_nonneg _
  rw [hvar] at hcheb
  rw [le_div_iff₀ hμ_pos]
  nlinarith

/-- Union-type product inequality: `∏ i ∈ s, (1 - x i) ≥ 1 - ∑ i ∈ s, x i` for `x i ∈ [0, 1]`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ x a := hx0 a (mem_insert_self a t)
    have ha1 : x a ≤ 1 := hx1 a (mem_insert_self a t)
    have hih := ih (fun i hi => hx0 i (mem_insert_of_mem hi)) (fun i hi => hx1 i (mem_insert_of_mem hi))
    have hprod_nonneg : 0 ≤ ∏ i ∈ t, (1 - x i) :=
      Finset.prod_nonneg fun i hi => by linarith [hx1 i (mem_insert_of_mem hi)]
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, x i :=
      Finset.sum_nonneg fun i hi => hx0 i (mem_insert_of_mem hi)
    nlinarith

/-- Lower bound on the fraction of `r`-dimensional subspaces of `𝔽_2^m` meeting a fixed
`r`-dimensional subspace trivially: at least `1 - 2^{2r - m}`. -/
lemma disjoint_subspace_fraction_ge (m r : ℕ) (hmr : 2 * r ≤ m) :
    let S_r := (Finset.univ : Finset (Submodule (ZMod 2) (Fin m → ZMod 2))).filter
      (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) => Module.finrank (ZMod 2) ↥W = r)
    ∀ A₁ ∈ S_r,
      (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (S_r.card : ℝ) ≤
      ((S_r.filter (fun A₂ => Disjoint A₁ A₂)).card : ℝ) := by
  intro S_r A₁ hA₁
  have hA₁_dim : Module.finrank (ZMod 2) A₁ = r := (mem_filter.mp hA₁).2
  let Bases (W : Submodule (ZMod 2) (Fin m → ZMod 2)) : Finset (Fin r → Fin m → ZMod 2) :=
    Finset.univ.filter (fun v => LinearIndependent (ZMod 2) v ∧ Submodule.span (ZMod 2) (Set.range v) = W)
  have hcount : ∀ (k : ℕ) (D : Submodule (ZMod 2) (Fin m → ZMod 2)),
      (Finset.univ.filter (fun v : Fin k → Fin m → ZMod 2 =>
        LinearIndependent (ZMod 2) v ∧ Disjoint D (Submodule.span (ZMod 2) (Set.range v)))).card =
      ∏ i ∈ Finset.range k, (2 ^ m - 2 ^ (Module.finrank (ZMod 2) D + i)) := by
    intro k
    induction k with
    | zero =>
      intro D
      simp only [Finset.prod_range_zero]
      have h1 : Finset.univ.filter (fun v : Fin 0 → Fin m → ZMod 2 =>
          LinearIndependent (ZMod 2) v ∧ Disjoint D (Submodule.span (ZMod 2) (Set.range v))) =
          Finset.univ := by
        ext v
        simp only [mem_filter, mem_univ, true_and, iff_true]
        exact ⟨linearIndependent_empty_type, by simp⟩
      rw [h1, Finset.card_univ, Fintype.card_unique]
    | succ k ih =>
      intro D
      let e : (Fin (k + 1) → Fin m → ZMod 2) ≃ (Fin m → ZMod 2) × (Fin k → Fin m → ZMod 2) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun v => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨x, w⟩ => by ext <;> simp }
      have hbij : (Finset.univ.filter (fun v : Fin (k + 1) → Fin m → ZMod 2 =>
            LinearIndependent (ZMod 2) v ∧ Disjoint D (Submodule.span (ZMod 2) (Set.range v)))).card =
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∉ D),
            (Finset.univ.filter (fun w : Fin k → Fin m → ZMod 2 =>
              LinearIndependent (ZMod 2) w ∧
              Disjoint (D ⊔ Submodule.span (ZMod 2) {x}) (Submodule.span (ZMod 2) (Set.range w)))).card := by
        rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        have hzero : ∀ x : Fin m → ZMod 2, x ∈ D →
            ∑ w : Fin k → Fin m → ZMod 2,
              (if LinearIndependent (ZMod 2) (e.symm (x, w)) ∧
                  Disjoint D (Submodule.span (ZMod 2) (Set.range (e.symm (x, w))))
               then 1 else 0) = 0 := by
          intro x hxD
          refine sum_eq_zero fun w _ => ?_
          rw [if_neg]
          rintro ⟨hind, hdisj⟩
          have hx0 : x ≠ 0 := by
            have := hind.ne_zero 0
            simpa [e] using this
          have hxsp : x ∈ Submodule.span (ZMod 2) (Set.range (e.symm (x, w))) :=
            Submodule.subset_span ⟨0, by simp [e]⟩
          exact hx0 (Submodule.disjoint_def.mp hdisj x hxD hxsp)
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∉ D)]
        have hdrop : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∉ D),
            ∑ w : Fin k → Fin m → ZMod 2,
              (if LinearIndependent (ZMod 2) (e.symm (x, w)) ∧
                  Disjoint D (Submodule.span (ZMod 2) (Set.range (e.symm (x, w))))
               then 1 else 0) = 0 :=
          sum_eq_zero fun x hx => hzero x (by simpa using (mem_filter.mp hx).2)
        rw [hdrop, add_zero]
        refine sum_congr rfl fun x hx => ?_
        have hxD : x ∉ D := (mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
        rw [Finset.card_filter]
        refine sum_congr rfl fun w _ => ?_
        congr 1
        refine propext ?_
        have hrange : Set.range (e.symm (x, w)) = insert x (Set.range w) := by
          ext z; simp [e, Fin.exists_fin_succ]
        constructor
        · rintro ⟨hind, hdisj⟩
          have hind_w : LinearIndependent (ZMod 2) w :=
            hind.comp Fin.succ (Fin.succ_injective k)
          refine ⟨hind_w, ?_⟩
          rw [Submodule.disjoint_def]
          intro y hy1 hy2
          rcases Submodule.mem_sup.mp hy1 with ⟨d, hd, s, hs, rfl⟩
          rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
          rcases zmod2_eq_zero_or_one c with hc | hc
          · simp only [hc, zero_smul, add_zero] at hy2 ⊢
            exact Submodule.disjoint_def.mp hdisj d hd
              (Submodule.span_mono (by rw [hrange]; exact Set.subset_insert _ _) hy2)
          · simp only [hc, one_smul] at hy2 ⊢
            have hd_in : d ∈ Submodule.span (ZMod 2) (Set.range (e.symm (x, w))) := by
              have hxsp : x ∈ Submodule.span (ZMod 2) (Set.range (e.symm (x, w))) :=
                Submodule.subset_span ⟨0, by simp [e]⟩
              have hdx : d + x ∈ Submodule.span (ZMod 2) (Set.range (e.symm (x, w))) :=
                Submodule.span_mono (by rw [hrange]; exact Set.subset_insert _ _) hy2
              have := Submodule.sub_mem _ hdx hxsp
              simpa using this
            have hd0 : d = 0 := Submodule.disjoint_def.mp hdisj d hd hd_in
            rw [hd0, zero_add] at hy2 ⊢
            have hnot : x ∉ Submodule.span (ZMod 2) (Set.range w) :=
              (linearIndependent_fin_cons_iff.mp hind).2
            exact absurd hy2 hnot
        · rintro ⟨hind_w, hdisj⟩
          have hxnot : x ∉ Submodule.span (ZMod 2) (Set.range w) := by
            intro hmem
            have hx1 : x ∈ D ⊔ Submodule.span (ZMod 2) {x} :=
              Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
            exact hx0 (Submodule.disjoint_def.mp hdisj x hx1 hmem)
          have hind : LinearIndependent (ZMod 2) (e.symm (x, w)) :=
            linearIndependent_fin_cons_iff.mpr ⟨hind_w, hxnot⟩
          refine ⟨hind, ?_⟩
          rw [Submodule.disjoint_def]
          intro d hd hdsp
          rw [hrange, Submodule.span_insert] at hdsp
          rcases Submodule.mem_sup.mp hdsp with ⟨s, hs, y, hy, hsy⟩
          rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
          have hy_eq : y = d - c • x := eq_sub_of_add_eq' hsy
          have hy_in : y ∈ D ⊔ Submodule.span (ZMod 2) {x} := by
            rw [hy_eq]
            exact Submodule.sub_mem _ (Submodule.mem_sup_left hd)
              (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))))
          have hy0 : y = 0 := Submodule.disjoint_def.mp hdisj y hy_in hy
          rw [hy0, add_zero] at hsy
          rcases zmod2_eq_zero_or_one c with hc | hc
          · simp [hc] at hsy; exact hsy.symm
          · simp [hc] at hsy; exact absurd (hsy ▸ hd) hxD
      rw [hbij]
      have hdim_step : ∀ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∉ D),
          Module.finrank (ZMod 2) ↥(D ⊔ Submodule.span (ZMod 2) {x}) =
          Module.finrank (ZMod 2) ↥D + 1 := by
        intro x hx
        have hxD : x ∉ D := (mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
        have hdisj : Disjoint D (Submodule.span (ZMod 2) {x}) := by
          rw [Submodule.disjoint_def]
          intro y hyD hysp
          rcases Submodule.mem_span_singleton.mp hysp with ⟨c, rfl⟩
          rcases zmod2_eq_zero_or_one c with hc | hc
          · simp [hc]
          · simp [hc] at hyD ⊢; exact absurd hyD hxD
        have h := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span (ZMod 2) {x})
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx0] at h
        exact h
      have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∉ D),
          (Finset.univ.filter (fun w : Fin k → Fin m → ZMod 2 =>
            LinearIndependent (ZMod 2) w ∧
            Disjoint (D ⊔ Submodule.span (ZMod 2) {x}) (Submodule.span (ZMod 2) (Set.range w)))).card =
          ∏ i ∈ Finset.range k, (2 ^ m - 2 ^ (Module.finrank (ZMod 2) D + (i + 1))) := by
        intro x hx
        rw [ih, hdim_step x hx]
        refine Finset.prod_congr rfl fun i _ => by ring_nf
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hcard_notD : (Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∉ D)).card =
          2 ^ m - 2 ^ Module.finrank (ZMod 2) D := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m → ZMod 2))) (p := fun x => x ∈ D)
        have hD : (Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∈ D)).card =
            2 ^ Module.finrank (ZMod 2) D := by
          have h2 : (Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∈ D)).card = Fintype.card D := by
            refine Finset.card_bij (fun x hx => (⟨x, (mem_filter.mp hx).2⟩ : D))
              (fun _ _ => mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun d _ => ⟨d.1, mem_filter.mpr ⟨mem_univ _, d.2⟩, rfl⟩)
          rw [h2, card_submodule_zmod2]
        have htot : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 ^ m := by
          simp [Fintype.card_fun, ZMod.card]
        omega
      rw [hcard_notD, Finset.prod_range_succ']
      simp only [add_zero]
      ring
  -- Every `W ∈ S_r` has the same positive number `G_r` of ordered bases.
  let G_r : ℕ :=
    (Finset.univ.filter (fun u : Fin r → Fin r → ZMod 2 => LinearIndependent (ZMod 2) u)).card
  have hGr_pos : 0 < G_r :=
    Finset.card_pos.mpr ⟨⇑(Pi.basisFun (ZMod 2) (Fin r)),
      mem_filter.mpr ⟨mem_univ _, (Pi.basisFun (ZMod 2) (Fin r)).linearIndependent⟩⟩
  have hbases_card : ∀ W ∈ S_r, (Bases W).card = G_r := by
    intro W hW
    have hWdim : Module.finrank (ZMod 2) W = r := (mem_filter.mp hW).2
    let eW : (Fin r → ZMod 2) ≃ₗ[ZMod 2] W :=
      LinearEquiv.ofFinrankEq (Fin r → ZMod 2) W (by simp [hWdim])
    refine Finset.card_bij (fun v hv => fun i => eW.symm ⟨v i, by
      rw [← (mem_filter.mp hv).2.2]; exact Submodule.subset_span ⟨i, rfl⟩⟩) ?_ ?_ ?_
    · intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hind_sub : LinearIndependent (ZMod 2) (fun i => (⟨v i, by
          rw [← (mem_filter.mp hv).2.2]; exact Submodule.subset_span ⟨i, rfl⟩⟩ : W)) :=
        LinearIndependent.of_comp W.subtype (mem_filter.mp hv).2.1
      exact (eW.symm.linearIndependent_iff (LinearEquiv.ker eW.symm)).mpr hind_sub
    · intro v₁ _ v₂ _ h
      funext i
      have hi := congrArg (fun z => (eW z).1) (congrFun h i)
      simpa using hi
    · intro u hu
      refine ⟨fun i => (eW (u i)).1, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · exact LinearIndependent.map' ((eW.linearIndependent_iff (LinearEquiv.ker eW)).mpr (mem_filter.mp hu).2)
          W.subtype (Submodule.ker_subtype W)
      · apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (eW (u i)).2
        · have hspan_u : Submodule.span (ZMod 2) (Set.range u) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_eq_card (mem_filter.mp hu).2, Fintype.card_fin, Module.finrank_fin_fun]
          intro x hx
          have hx' : eW.symm ⟨x, hx⟩ ∈ Submodule.span (ZMod 2) (Set.range u) := by
            rw [hspan_u]; trivial
          have hmap := Submodule.mem_map_of_mem (f := W.subtype.comp eW.toLinearMap) hx'
          rw [Submodule.map_span] at hmap
          have hrange_eq : (W.subtype.comp eW.toLinearMap) '' Set.range u = Set.range (fun i => (eW (u i)).1) := by
            ext z; simp
          rw [hrange_eq] at hmap
          simpa using hmap
      · funext i; simp
  -- Partition ordered `r`-tuples by their span `W ∈ S_r`:
  have hpart_all : S_r.card * G_r = ∏ i ∈ Finset.range r, (2 ^ m - 2 ^ i) := by
    have hbi : Finset.univ.filter (fun v : Fin r → Fin m → ZMod 2 =>
          LinearIndependent (ZMod 2) v ∧ Disjoint (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2))
            (Submodule.span (ZMod 2) (Set.range v))) =
        S_r.biUnion Bases := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, Bases, S_r, disjoint_bot_left]
      constructor
      · intro hv
        refine ⟨Submodule.span (ZMod 2) (Set.range v), ?_, hv.1, rfl⟩
        rw [finrank_span_eq_card hv.1, Fintype.card_fin]
      · rintro ⟨W, _, hv, _⟩; exact ⟨hv, trivial⟩
    have hdisj : Set.PairwiseDisjoint (S_r : Set _) Bases := by
      intro W₁ _ W₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((mem_filter.mp hv1).2.2.symm.trans (mem_filter.mp hv2).2.2)
    have h1 := hcount r ⊥
    rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hbases_card, Finset.sum_const,
      smul_eq_mul, finrank_bot] at h1
    simpa only [zero_add] using h1
  have hpart_disj : (S_r.filter (fun A₂ => Disjoint A₁ A₂)).card * G_r =
      ∏ i ∈ Finset.range r, (2 ^ m - 2 ^ (r + i)) := by
    have hbi : Finset.univ.filter (fun v : Fin r → Fin m → ZMod 2 =>
          LinearIndependent (ZMod 2) v ∧ Disjoint A₁ (Submodule.span (ZMod 2) (Set.range v))) =
        (S_r.filter (fun A₂ => Disjoint A₁ A₂)).biUnion Bases := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, Bases, S_r]
      constructor
      · rintro ⟨hv, hdisj⟩
        refine ⟨Submodule.span (ZMod 2) (Set.range v), ⟨?_, hdisj⟩, hv, rfl⟩
        rw [finrank_span_eq_card hv, Fintype.card_fin]
      · rintro ⟨W, ⟨_, hdisj⟩, hv, rfl⟩; exact ⟨hv, hdisj⟩
    have hdisj : Set.PairwiseDisjoint ((S_r.filter (fun A₂ => Disjoint A₁ A₂)) : Set _) Bases := by
      intro W₁ _ W₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((mem_filter.mp hv1).2.2.symm.trans (mem_filter.mp hv2).2.2)
    have h1 := hcount r A₁
    rw [hbi, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl (fun W hW => hbases_card W (mem_filter.mp hW).1),
      Finset.sum_const, smul_eq_mul, hA₁_dim] at h1
    exact h1
  -- Now compare the two products in `ℝ`!
  have hprod_pos : (0 : ℝ) < (∏ i ∈ Finset.range r, (2 ^ m - 2 ^ i) : ℕ) := by
    exact_mod_cast Finset.prod_pos fun i hi => by
      have hi' : i < r := Finset.mem_range.mp hi
      exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hGr_pos' : (0 : ℝ) < (G_r : ℝ) := by exact_mod_cast hGr_pos
  have hSr_pos : (0 : ℝ) < (S_r.card : ℝ) := by
    have : (S_r.card : ℝ) * (G_r : ℝ) = ((∏ i ∈ Finset.range r, (2 ^ m - 2 ^ i) : ℕ) : ℝ) := by
      exact_mod_cast hpart_all
    nlinarith
  have hratio : ((S_r.filter (fun A₂ => Disjoint A₁ A₂)).card : ℝ) / (S_r.card : ℝ) =
      ∏ i ∈ Finset.range r, (((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ i)) := by
    have h1 : ((S_r.filter (fun A₂ => Disjoint A₁ A₂)).card : ℝ) * (G_r : ℝ) =
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) := by
      have hc : (((S_r.filter (fun A₂ => Disjoint A₁ A₂)).card * G_r : ℕ) : ℝ) =
          ((∏ i ∈ Finset.range r, (2 ^ m - 2 ^ (r + i)) : ℕ) : ℝ) := by exact_mod_cast hpart_disj
      rw [Nat.cast_mul, Nat.cast_prod] at hc
      rw [hc]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i < r := Finset.mem_range.mp hi
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
      push_cast; rfl
    have h2 : (S_r.card : ℝ) * (G_r : ℝ) =
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
      have hc : ((S_r.card * G_r : ℕ) : ℝ) =
          ((∏ i ∈ Finset.range r, (2 ^ m - 2 ^ i) : ℕ) : ℝ) := by exact_mod_cast hpart_all
      rw [Nat.cast_mul, Nat.cast_prod] at hc
      rw [hc]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i < r := Finset.mem_range.mp hi
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
      push_cast; rfl
    rw [Finset.prod_div_distrib, ← h1, ← h2]
    field_simp [ne_of_gt hGr_pos', ne_of_gt hSr_pos]
  rw [← le_div_iff₀ hSr_pos, hratio]
  have hterm_ge : ∀ i ∈ Finset.range r,
      1 - (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ)) ≤
      ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
    intro i hi
    have hi' : i < r := Finset.mem_range.mp hi
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ m - (2 : ℝ) ^ i := by
      have : (2 : ℝ) ^ i < (2 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    have hnum_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m - (2 : ℝ) ^ (r + i) := by
      have : (2 : ℝ) ^ (r + i) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hstep1 : ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) / (2 : ℝ) ^ m ≤
        ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
      refine div_le_div_of_nonneg_left hnum_nonneg hden_pos ?_
      have : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      linarith
    have hstep2 : 1 - (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ)) =
        ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) / (2 : ℝ) ^ m := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (r : ℤ) + (i : ℤ) = ((r + i : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, zpow_natCast, sub_div, div_self (ne_of_gt h2m_pos)]
    linarith
  have hprod_ge : ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ))) ≤
      ∏ i ∈ Finset.range r, (((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ i)) := by
    have hstep : ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ Finset.range r) →
        ∏ i ∈ s, (1 - (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ))) ≤
        ∏ i ∈ s, (((2 : ℝ) ^ m - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t hat ih =>
        intro hs
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        have ha : a ∈ Finset.range r := hs a (mem_insert_self a t)
        have ha' : a < r := Finset.mem_range.mp ha
        have hle1 : 0 ≤ 1 - (2 : ℝ) ^ ((r + a : ℤ) - (m : ℤ)) := by
          have : (2 : ℝ) ^ ((r + a : ℤ) - (m : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          simp only [zpow_zero] at this; linarith
        have hle2 : 0 ≤ ∏ i ∈ t, (1 - (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ))) := by
          refine Finset.prod_nonneg fun i hi => ?_
          have hi' : i < r := Finset.mem_range.mp (hs i (mem_insert_of_mem hi))
          have : (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          simp only [zpow_zero] at this; linarith
        have hle3 : 0 ≤ ((2 : ℝ) ^ m - (2 : ℝ) ^ (r + a)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ a) :=
          le_trans hle1 (hterm_ge a ha)
        exact mul_le_mul (hterm_ge a ha) (ih fun i hi => hs i (mem_insert_of_mem hi)) hle2 hle3
    exact hstep (Finset.range r) (fun _ h => h)
  have hbern : 1 - ∑ i ∈ Finset.range r, (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ)) ≤
      ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ))) := by
    refine one_sub_sum_le_prod_one_sub _ _ (fun i _ => by positivity) (fun i hi => ?_)
    have hi' : i < r := Finset.mem_range.mp hi
    calc (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by simp
  have hgeom : ∑ i ∈ Finset.range r, (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ)) ≤
      (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ)) := by
    have hfact : ∑ i ∈ Finset.range r, (2 : ℝ) ^ ((r + i : ℤ) - (m : ℤ)) =
        (2 : ℝ) ^ ((r : ℤ) - (m : ℤ)) * ∑ i ∈ Finset.range r, (2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zpow_natCast (2 : ℝ) i, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have hsum2 : ∑ i ∈ Finset.range r, (2 : ℝ) ^ i = (2 : ℝ) ^ r - 1 := by
      have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) r
      linarith
    rw [hfact, hsum2]
    have h2r : (2 : ℝ) ^ ((r : ℤ) - (m : ℤ)) * (2 : ℝ) ^ r = (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) r, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℤ) - (m : ℤ)) := by positivity
    nlinarith
  linarith

/-- **Theorem 5(c) (`eq:subcode-2m`):** Finite-length second-moment lower bound for codimension-`r`
avoiding subcodes. -/
theorem subcode_barrier_part_c (K : Finset (Fin n → ZMod 2))
    (hKpos : 0 < K.card) (hKlt : K.card < 2 ^ n)
    (r : ℕ) (hr : 1 ≤ r) (hmr : 2 * r + 1 ≤ m)
    (hEpos : 0 < expectedAvoidingSubcodes (m := m) K r) :
    let a : ℝ := (K.card : ℝ) / (2 : ℝ) ^ n
    (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (((2 : ℝ) ^ (m - 2 * r) - 1) * a / (1 - a)) ≤
      secondMomentAvoidingSubcodes (m := m) K r / (expectedAvoidingSubcodes (m := m) K r) ^ 2 := by
  intro a
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hKlt
  let S_codim := (Finset.univ : Finset (Submodule (ZMod 2) (Fin m → ZMod 2))).filter
    (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) => Module.finrank (ZMod 2) ↥W = m - r)
  -- Express `E[Z_r]` and `E[Z_r^2]` as sums over `S_codim`.
  have hEZ : expectedAvoidingSubcodes (m := m) K r = ∑ W ∈ S_codim, probAvoid K W := by
    unfold expectedAvoidingSubcodes avoidingSubcodeCount probAvoid
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm, Finset.sum_div]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) => Module.finrank (ZMod 2) ↥W = m - r)]
    have hzero : ∑ W ∈ Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) => ¬ Module.finrank (ZMod 2) ↥W = m - r),
        (∑ G : BinGen m n, if Module.finrank (ZMod 2) ↥W = m - r ∧ avoidsSet K W G then (1 : ℝ) else 0) /
          (Fintype.card (BinGen m n) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun W hW => ?_
      have hne : ¬ Module.finrank (ZMod 2) ↥W = m - r := (mem_filter.mp hW).2
      simp [hne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hdim : Module.finrank (ZMod 2) ↥W = m - r := (mem_filter.mp hW).2
    congr 1
    refine Finset.sum_congr rfl fun G _ => ?_
    simp [hdim]
  have hEZ2 : secondMomentAvoidingSubcodes (m := m) K r =
      ∑ W₁ ∈ S_codim, ∑ W₂ ∈ S_codim, probAvoidInter K W₁ W₂ := by
    unfold secondMomentAvoidingSubcodes probAvoidInter
    have hsq : ∀ G : BinGen m n, (avoidingSubcodeCount K r G : ℝ) ^ 2 =
        ∑ W₁ ∈ S_codim, ∑ W₂ ∈ S_codim, if avoidsSet K W₁ G ∧ avoidsSet K W₂ G then (1 : ℝ) else 0 := by
      intro G
      have h1 : (avoidingSubcodeCount K r G : ℝ) = ∑ W ∈ S_codim, if avoidsSet K W G then (1 : ℝ) else 0 := by
        unfold avoidingSubcodeCount
        rw [Finset.card_filter, Nat.cast_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) => Module.finrank (ZMod 2) ↥W = m - r)]
        have h0 : ∑ W ∈ Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) => ¬ Module.finrank (ZMod 2) ↥W = m - r),
            ((if Module.finrank (ZMod 2) ↥W = m - r ∧ avoidsSet K W G then 1 else 0 : ℕ) : ℝ) = 0 :=
          Finset.sum_eq_zero fun W hW => by simp [(mem_filter.mp hW).2]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun W hW => by simp [(mem_filter.mp hW).2]
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W₂ _ => ?_
      by_cases h1 : avoidsSet K W₁ G <;> by_cases h2 : avoidsSet K W₂ G <;> simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun W₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun W₂ _ => ?_
    rw [Finset.sum_boole]
  -- Pick a representative `W₀ ∈ S_codim` and let `p = probAvoid K W₀`.
  have hS_nonempty : S_codim.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hEZ
    linarith
  obtain ⟨W₀, hW₀⟩ := hS_nonempty
  let p := probAvoid K W₀
  have hp_all : ∀ W ∈ S_codim, probAvoid K W = p := fun W hW =>
    probAvoid_eq_of_finrank_eq K ((mem_filter.mp hW).2.trans (mem_filter.mp hW₀).2.symm)
  have hEZ_eq : expectedAvoidingSubcodes (m := m) K r = (S_codim.card : ℝ) * p := by
    rw [hEZ, Finset.sum_congr rfl hp_all, Finset.sum_const, nsmul_eq_mul]
  have hp_pos : 0 < p := by
    have hS_pos : (0 : ℝ) < (S_codim.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨W₀, hW₀⟩
    nlinarith
  -- Use dual annihilator bijection to transfer `disjoint_subspace_fraction_ge` to `S_codim`!
  let S_r := (Finset.univ : Finset (Submodule (ZMod 2) (Fin m → ZMod 2))).filter
    (fun W : Submodule (ZMod 2) (Fin m → ZMod 2) => Module.finrank (ZMod 2) ↥W = r)
  let eDual : Module.Dual (ZMod 2) (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    (Pi.basisFun (ZMod 2) (Fin m)).dualBasis.equiv (Pi.basisFun (ZMod 2) (Fin m)) (Equiv.refl _)
  let ann (W : Submodule (ZMod 2) (Fin m → ZMod 2)) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    W.dualAnnihilator.map eDual.toLinearMap
  have hann_dim : ∀ W, Module.finrank (ZMod 2) (ann W) = m - Module.finrank (ZMod 2) W := by
    intro W
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    have h2 : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := Module.finrank_fin_fun (ZMod 2)
    have h3 : Module.finrank (ZMod 2) (ann W) = Module.finrank (ZMod 2) W.dualAnnihilator :=
      LinearEquiv.finrank_map_eq eDual W.dualAnnihilator
    omega
  have hann_inj : Function.Injective ann := by
    intro W₁ W₂ h
    have h1 : W₁.dualAnnihilator = W₂.dualAnnihilator :=
      Submodule.map_injective_of_injective eDual.injective h
    exact Subspace.dualAnnihilator_inj.mp h1
  have hann_surj : ∀ A : Submodule (ZMod 2) (Fin m → ZMod 2), ∃ W, ann W = A := by
    intro A
    let A' := A.comap eDual.toLinearMap
    refine ⟨A'.dualCoannihilator, ?_⟩
    dsimp [ann]
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
    ext x
    simp [A']
  have hann_mem : ∀ W ∈ S_codim, ann W ∈ S_r := by
    intro W hW
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hann_dim, (mem_filter.mp hW).2]; omega
  have hcard_eq : S_codim.card = S_r.card := by
    refine Finset.card_bij (fun W _ => ann W) hann_mem (fun _ _ _ _ h => hann_inj h) ?_
    intro A hA
    obtain ⟨W, rfl⟩ := hann_surj A
    refine ⟨W, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hAd := (mem_filter.mp hA).2
    have hWle : Module.finrank (ZMod 2) W ≤ m := by
      have := Submodule.finrank_le W
      rwa [Module.finrank_fin_fun] at this
    have h1 := hann_dim W
    omega
  have hdisj_iff : ∀ W₁ ∈ S_codim, ∀ W₂ ∈ S_codim,
      Disjoint (ann W₁) (ann W₂) ↔ Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r := by
    intro W₁ hW₁ W₂ hW₂
    have h1 : Module.finrank (ZMod 2) ↥W₁ = m - r := (mem_filter.mp hW₁).2
    have h2 : Module.finrank (ZMod 2) ↥W₂ = m - r := (mem_filter.mp hW₂).2
    have hsup : ann (W₁ ⊓ W₂) = ann W₁ ⊔ ann W₂ := by
      dsimp [ann]
      rw [Subspace.dualAnnihilator_inf_eq, Submodule.map_sup]
    have hdim_inf := hann_dim (W₁ ⊓ W₂)
    have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (ann W₁) (ann W₂)
    have ha1 : Module.finrank (ZMod 2) ↥(ann W₁) = r := by rw [hann_dim, h1]; omega
    have ha2 : Module.finrank (ZMod 2) ↥(ann W₂) = r := by rw [hann_dim, h2]; omega
    have hW12_le : Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) ≤ m := by
      have := Submodule.finrank_le (W₁ ⊓ W₂)
      rwa [Module.finrank_fin_fun] at this
    rw [← hsup, hdim_inf, ha1, ha2] at hdim_sup
    constructor
    · intro hdisj
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim_sup
      omega
    · intro hdim
      have hbot : Module.finrank (ZMod 2) ↥(ann W₁ ⊓ ann W₂) = 0 := by omega
      rw [disjoint_iff]
      exact Submodule.finrank_eq_zero.mp hbot
  -- Lower bound `E[Z_r^2]` by summing over generic pairs `(W₁, W₂)`.
  have hgen_count : ∀ W₁ ∈ S_codim,
      (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (S_codim.card : ℝ) ≤
      ((S_codim.filter (fun W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) =>
        Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r)).card : ℝ) := by
    intro W₁ hW₁
    have hbij : (S_codim.filter (fun W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) =>
          Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r)).card =
        (S_r.filter (fun A₂ => Disjoint (ann W₁) A₂)).card := by
      refine Finset.card_bij (fun W₂ _ => ann W₂) ?_ (fun _ _ _ _ h => hann_inj h) ?_
      · intro W₂ hW₂
        have hW2' := mem_filter.mp hW₂
        exact mem_filter.mpr ⟨hann_mem W₂ hW2'.1, (hdisj_iff W₁ hW₁ W₂ hW2'.1).mpr hW2'.2⟩
      · intro A₂ hA₂
        have hA2' := mem_filter.mp hA₂
        obtain ⟨W₂, rfl⟩ := hann_surj A₂
        have hW₂_mem : W₂ ∈ S_codim := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have h1 := hann_dim W₂
          have h2 := (mem_filter.mp hA2'.1).2
          have hWle : Module.finrank (ZMod 2) W₂ ≤ m := by
            have := Submodule.finrank_le W₂
            rwa [Module.finrank_fin_fun] at this
          omega
        exact ⟨W₂, mem_filter.mpr ⟨hW₂_mem, (hdisj_iff W₁ hW₁ W₂ hW₂_mem).mp hA2'.2⟩, rfl⟩
    rw [hbij, hcard_eq]
    exact disjoint_subspace_fraction_ge m r (by omega) (ann W₁) (hann_mem W₁ hW₁)
  -- Put everything together!
  let c_gen : ℝ := ((2 : ℝ) ^ (m - 2 * r) - 1) * a / (1 - a)
  have hc_gen_nonneg : 0 ≤ c_gen := by
    dsimp [c_gen]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 2 * r) := by
      have : 1 ≤ m - 2 * r := by omega
      exact one_le_pow₀ (by norm_num)
    have : 0 < 1 - a := by linarith
    positivity
  have hEZ2_ge : (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * c_gen * ((S_codim.card : ℝ) * p) ^ 2 ≤
      secondMomentAvoidingSubcodes (m := m) K r := by
    rw [hEZ2]
    have hinner : ∀ W₁ ∈ S_codim,
        (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (S_codim.card : ℝ) * (p ^ 2 * c_gen) ≤
        ∑ W₂ ∈ S_codim, probAvoidInter K W₁ W₂ := by
      intro W₁ hW₁
      have hdrop : ∑ W₂ ∈ S_codim.filter (fun W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) =>
              Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r),
            probAvoidInter K W₁ W₂ ≤ ∑ W₂ ∈ S_codim, probAvoidInter K W₁ W₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun W₂ _ _ => by
          unfold probAvoidInter; positivity)
      have hterm : ∀ W₂ ∈ S_codim.filter (fun W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) =>
            Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r),
          p ^ 2 * c_gen ≤ probAvoidInter K W₁ W₂ := by
        intro W₂ hW₂
        have hW2' := mem_filter.mp hW₂
        have hdim_eq : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂ :=
          (mem_filter.mp hW₁).2.trans (mem_filter.mp hW2'.1).2.symm
        have hp1 : probAvoid K W₁ = p := hp_all W₁ hW₁
        have hp2 : probAvoid K W₂ = p := hp_all W₂ hW2'.1
        have ha_part := (subcode_barrier_part_a K W₁ W₂ hdim_eq (by rw [hp1]; exact hp_pos)).1
        have hb_part := subcode_barrier_part_b K hKpos (W₁ ⊓ W₂) (m - 2 * r) (by omega) hW2'.2
        have hU_pos : 0 < probAvoid K (W₁ ⊓ W₂) :=
          lt_of_lt_of_le (by rw [hp1]; exact hp_pos) (probAvoid_mono inf_le_left)
        have hM_pos : 0 < ((2 : ℝ) ^ (m - 2 * r) - 1) * a := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m - 2 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        have h1a_pos : 0 < 1 - a := by linarith
        have hinv : c_gen ≤ 1 / probAvoid K (W₁ ⊓ W₂) := by
          dsimp [c_gen]
          rw [div_le_div_iff₀ h1a_pos hU_pos, one_mul]
          rw [le_div_iff₀ hM_pos] at hb_part
          linarith
        rw [hp1, hp2, ← sq] at ha_part
        calc p ^ 2 * c_gen ≤ p ^ 2 * (1 / probAvoid K (W₁ ⊓ W₂)) :=
              mul_le_mul_of_nonneg_left hinv (sq_nonneg p)
          _ = p ^ 2 / probAvoid K (W₁ ⊓ W₂) := by ring
          _ ≤ probAvoidInter K W₁ W₂ := ha_part
      calc (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (S_codim.card : ℝ) * (p ^ 2 * c_gen)
          ≤ ((S_codim.filter (fun W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) =>
              Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r)).card : ℝ) *
              (p ^ 2 * c_gen) :=
            mul_le_mul_of_nonneg_right (hgen_count W₁ hW₁) (mul_nonneg (sq_nonneg p) hc_gen_nonneg)
        _ = ∑ _W₂ ∈ S_codim.filter (fun W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) =>
              Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r),
              (p ^ 2 * c_gen) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ W₂ ∈ S_codim.filter (fun W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) =>
              Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = m - 2 * r),
              probAvoidInter K W₁ W₂ := Finset.sum_le_sum hterm
        _ ≤ ∑ W₂ ∈ S_codim, probAvoidInter K W₁ W₂ := hdrop
    calc (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * c_gen * ((S_codim.card : ℝ) * p) ^ 2
        = (S_codim.card : ℝ) * ((1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (S_codim.card : ℝ) * (p ^ 2 * c_gen)) := by
          ring
      _ = ∑ _W₁ ∈ S_codim, ((1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (S_codim.card : ℝ) * (p ^ 2 * c_gen)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ W₁ ∈ S_codim, ∑ W₂ ∈ S_codim, probAvoidInter K W₁ W₂ := Finset.sum_le_sum hinner
  rw [le_div_iff₀ (sq_pos_of_pos hEpos), hEZ_eq]
  exact hEZ2_ge

/-- **Theorem 5(c), asymptotic ratio:** As `m → ∞` with `r` fixed and `a → 0`,
the lower bound `(1 - 2^{2r-m}) * (2^{m-2r} - 1) a / (1 - a)` is `(1 + o(1)) 2^{-r} μ`
where `μ = (2^{m-r} - 1) a`. -/
theorem subcode_barrier_part_c_asymptotic (r : ℕ) (a : ℕ → ℝ)
    (ha_pos : ∀ m, 0 < a m) (ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m : ℕ =>
        ((1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (((2 : ℝ) ^ (m - 2 * r) - 1) * a m / (1 - a m))) /
        ((2 : ℝ) ^ (-(r : ℤ)) * (((2 : ℝ) ^ (m - r) - 1) * a m)))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun m : ℕ => 1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) Filter.atTop (nhds 0) := by
      have hrew : (fun m : ℕ => (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) =
          (fun m : ℕ => (2 : ℝ) ^ (2 * r) * ((1 / 2 : ℝ) ^ m)) := by
        funext m
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
      rw [hrew]
      have h0 : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h0.const_mul ((2 : ℝ) ^ (2 * r))
    simpa using tendsto_const_nhds.sub hpow
  have h2 : Filter.Tendsto (fun m : ℕ => (1 - a m)⁻¹) Filter.atTop (nhds 1) := by
    have h1a : Filter.Tendsto (fun m : ℕ => 1 - a m) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub ha_tendsto
    simpa using h1a.inv₀ (by norm_num)
  have h3 : Filter.Tendsto
      (fun m : ℕ => ((2 : ℝ) ^ (m - 2 * r) - 1) / ((2 : ℝ) ^ (-(r : ℤ)) * ((2 : ℝ) ^ (m - r) - 1)))
      Filter.atTop (nhds 1) := by
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        ((2 : ℝ) ^ (m - 2 * r) - 1) / ((2 : ℝ) ^ (-(r : ℤ)) * ((2 : ℝ) ^ (m - r) - 1)) =
        (1 - (1 / 2 : ℝ) ^ (m - 2 * r)) / (1 - (1 / 2 : ℝ) ^ (m - r)) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * r)] with m hm
      have h2mr : (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (m - r) = (2 : ℝ) ^ (m - 2 * r) := by
        rw [← zpow_natCast (2 : ℝ) (m - r), ← zpow_natCast (2 : ℝ) (m - 2 * r),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      have hpos : (2 : ℝ) ^ (m - 2 * r) ≠ 0 := by positivity
      have h1 : (2 : ℝ) ^ (m - 2 * r) - 1 = (2 : ℝ) ^ (m - 2 * r) * (1 - (1 / 2 : ℝ) ^ (m - 2 * r)) := by
        rw [one_div, inv_pow, mul_sub, mul_one, mul_inv_cancel₀ hpos]
      have h2' : (2 : ℝ) ^ (-(r : ℤ)) * ((2 : ℝ) ^ (m - r) - 1) =
          (2 : ℝ) ^ (m - 2 * r) * (1 - (1 / 2 : ℝ) ^ (m - r)) := by
        rw [mul_sub, mul_one, h2mr, one_div, inv_pow, mul_sub, mul_one]
        congr 1
        rw [← zpow_natCast (2 : ℝ) (m - 2 * r), ← zpow_natCast (2 : ℝ) (m - r),
          ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [h1, h2', mul_div_mul_left _ _ hpos]
    refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hnum : Filter.Tendsto (fun m : ℕ => 1 - (1 / 2 : ℝ) ^ (m - 2 * r)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m - 2 * r)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_sub_atTop_nat (2 * r))
      simpa using tendsto_const_nhds.sub h0
    have hden : Filter.Tendsto (fun m : ℕ => 1 - (1 / 2 : ℝ) ^ (m - r)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m - r)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_sub_atTop_nat r)
      simpa using tendsto_const_nhds.sub h0
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  have hprod : Filter.Tendsto
      (fun m : ℕ =>
        (1 - (2 : ℝ) ^ ((2 * r : ℤ) - (m : ℤ))) * (1 - a m)⁻¹ *
        (((2 : ℝ) ^ (m - 2 * r) - 1) / ((2 : ℝ) ^ (-(r : ℤ)) * ((2 : ℝ) ^ (m - r) - 1))))
      Filter.atTop (nhds 1) := by
    simpa using (h1.mul h2).mul h3
  refine Filter.Tendsto.congr' ?_ hprod
  filter_upwards [Filter.eventually_ge_atTop (2 * r + 1)] with m hm
  have ha0 : a m ≠ 0 := ne_of_gt (ha_pos m)
  field_simp [ha0]

end SubcodeBarrier

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
