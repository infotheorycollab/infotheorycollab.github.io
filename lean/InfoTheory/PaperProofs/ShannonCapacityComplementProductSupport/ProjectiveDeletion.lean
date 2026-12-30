import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockFit
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Theorems 4 & 5: Projective-Plane Clique Unions, Deletion Barriers, and Alon's Canonical Layers

Contains:
- Explicit construction of the Desarguesian projective plane `PG(2, p)` for every prime `p`.
- **Theorem 4(a)** (`thm:proj-deletion`): Exact joint projective-plane + free-point + `p`-block
  clique-union witness and `S_r`-averaging single-density deletion bound.
- **Theorem 4(b)** (`thm:proj-deletion`): Uniform `(√2 - o(1)) T_2(N) - ln(1/δ)` deletion barrier
  across all integer moduli `p ≥ 2`, `1 ≤ k ≤ r / 2`.
- **Theorem 5** (`thm:alon-exact`): Exact `(2 + o(1)) p ln p` capacities and
  `(2√2 + o(1)) T_2(N)` product & deletion barrier on Alon's canonical layers.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-! ## Explicit Desarguesian Projective Plane `PG(2, p)` -/

/-- Combinatorial projective plane of order `p`: `p^2 + p + 1` points and `p^2 + p + 1` lines,
each line of size `p + 1`, with any two distinct lines intersecting in a unique point. -/
structure ProjectivePlane (p : ℕ) where
  Point : Type
  Line : Type
  [fintypePoint : Fintype Point]
  [fintypeLine : Fintype Line]
  [decEqPoint : DecidableEq Point]
  [decEqLine : DecidableEq Line]
  card_point : Fintype.card Point = p ^ 2 + p + 1
  card_line : Fintype.card Line = p ^ 2 + p + 1
  pts : Line → Finset Point
  line_card : ∀ L : Line, (pts L).card = p + 1
  line_inter : ∀ L₁ L₂ : Line, L₁ ≠ L₂ → (pts L₁ ∩ pts L₂).card = 1

attribute [instance] ProjectivePlane.fintypePoint ProjectivePlane.fintypeLine
  ProjectivePlane.decEqPoint ProjectivePlane.decEqLine

/-- Explicit construction of the Desarguesian projective plane `PG(2, p)` for every prime `p`. -/
noncomputable def desarguesianPlane (p : ℕ) [Fact (Nat.Prime p)] : ProjectivePlane p where
  Point := (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit
  Line := (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit
  card_point := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    ring
  card_line := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    ring
  pts := fun L =>
    match L with
    | Sum.inl (m, b) =>
      (Finset.univ.image (fun x : ZMod p => Sum.inl (x, m * x + b))) ∪ {Sum.inr (Sum.inl m)}
    | Sum.inr (Sum.inl x₀) =>
      (Finset.univ.image (fun y : ZMod p => Sum.inl (x₀, y))) ∪ {Sum.inr (Sum.inr ())}
    | Sum.inr (Sum.inr ()) =>
      (Finset.univ.image (fun m : ZMod p => Sum.inr (Sum.inl m))) ∪ {Sum.inr (Sum.inr ())}
  line_card := fun L => by
    cases L with
    | inl mb =>
      rcases mb with ⟨m, b⟩
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => by cases h; rfl),
          Finset.card_univ, ZMod.card, Finset.card_singleton]
      · rw [Finset.disjoint_singleton_right]; simp
    | inr L' =>
      cases L' with
      | inl x₀ =>
        rw [Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by cases h; rfl),
            Finset.card_univ, ZMod.card, Finset.card_singleton]
        · rw [Finset.disjoint_singleton_right]; simp
      | inr u =>
        cases u
        rw [Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => by cases h; rfl),
            Finset.card_univ, ZMod.card, Finset.card_singleton]
        · rw [Finset.disjoint_singleton_right]; simp
  line_inter := fun L₁ L₂ hne => by
    cases L₁ with
    | inl mb₁ =>
      rcases mb₁ with ⟨m₁, b₁⟩
      cases L₂ with
      | inl mb₂ =>
        rcases mb₂ with ⟨m₂, b₂⟩
        by_cases hm : m₁ = m₂
        · subst hm
          have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
          have heq : (((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₁ * x + b₁))) ∪ {Sum.inr (Sum.inl m₁)}) ∩
              ((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₁ * x + b₂))) ∪ {Sum.inr (Sum.inl m₁)}) :
              Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inr (Sum.inl m₁)} := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨x₁, rfl⟩ | rfl, ⟨x₂, hx₂⟩ | h2⟩
              · simp only [Sum.inl.injEq, Prod.mk.injEq] at hx₂
                rcases hx₂ with ⟨rfl, hy⟩
                exact absurd (add_left_cancel hy.symm) hb
              · cases h2
              · cases hx₂
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
          rw [heq, Finset.card_singleton]
        · set x₀ : ZMod p := (b₂ - b₁) / (m₁ - m₂)
          have hsub_ne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
          have hy_eq : m₁ * x₀ + b₁ = m₂ * x₀ + b₂ := by
            dsimp only [x₀]; field_simp [hsub_ne]; ring
          have heq : (((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₁ * x + b₁))) ∪ {Sum.inr (Sum.inl m₁)}) ∩
              ((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₂ * x + b₂))) ∪ {Sum.inr (Sum.inl m₂)}) :
              Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inl (x₀, m₁ * x₀ + b₁)} := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨x₁, rfl⟩ | rfl, ⟨x₂, hx₂⟩ | h2⟩
              · simp only [Sum.inl.injEq, Prod.mk.injEq] at hx₂
                rcases hx₂ with ⟨rfl, hy⟩
                have hx_eq : x₂ = x₀ := by
                  dsimp only [x₀]; rw [eq_div_iff hsub_ne]; linear_combination -hy
                rw [hx_eq]
              · cases h2
              · cases hx₂
              · simp only [Sum.inr.injEq, Sum.inl.injEq] at h2; exact absurd h2 hm
            · rintro rfl
              exact ⟨Or.inl ⟨x₀, rfl⟩, Or.inl ⟨x₀, by rw [hy_eq]⟩⟩
          rw [heq, Finset.card_singleton]
      | inr L₂' =>
        cases L₂' with
        | inl x₀ =>
          have heq : (((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₁ * x + b₁))) ∪ {Sum.inr (Sum.inl m₁)}) ∩
              ((Finset.univ.image (fun y : ZMod p => Sum.inl (x₀, y))) ∪ {Sum.inr (Sum.inr ())}) :
              Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inl (x₀, m₁ * x₀ + b₁)} := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨x, rfl⟩ | rfl, ⟨y, hy⟩ | h2⟩
              · simp only [Sum.inl.injEq, Prod.mk.injEq] at hy
                rcases hy with ⟨rfl, _⟩; rfl
              · cases h2
              · cases hy
              · cases h2
            · rintro rfl; exact ⟨Or.inl ⟨x₀, rfl⟩, Or.inl ⟨m₁ * x₀ + b₁, rfl⟩⟩
          rw [heq, Finset.card_singleton]
        | inr u =>
          cases u
          have heq : (((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₁ * x + b₁))) ∪ {Sum.inr (Sum.inl m₁)}) ∩
              ((Finset.univ.image (fun m : ZMod p => Sum.inr (Sum.inl m))) ∪ {Sum.inr (Sum.inr ())}) :
              Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inr (Sum.inl m₁)} := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨x, rfl⟩ | rfl, ⟨m, hm⟩ | h2⟩ <;> first | rfl | cases hm | cases h2
            · rintro rfl; exact ⟨Or.inr rfl, Or.inl ⟨m₁, rfl⟩⟩
          rw [heq, Finset.card_singleton]
    | inr L₁' =>
      cases L₁' with
      | inl x₀ =>
        cases L₂ with
        | inl mb₂ =>
          rcases mb₂ with ⟨m₂, b₂⟩
          have heq : (((Finset.univ.image (fun y : ZMod p => Sum.inl (x₀, y))) ∪ {Sum.inr (Sum.inr ())}) ∩
              ((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₂ * x + b₂))) ∪ {Sum.inr (Sum.inl m₂)}) :
              Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inl (x₀, m₂ * x₀ + b₂)} := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨y, rfl⟩ | rfl, ⟨x, hx⟩ | h2⟩
              · simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
                rcases hx with ⟨rfl, rfl⟩; rfl
              · cases h2
              · cases hx
              · cases h2
            · rintro rfl; exact ⟨Or.inl ⟨m₂ * x₀ + b₂, rfl⟩, Or.inl ⟨x₀, rfl⟩⟩
          rw [heq, Finset.card_singleton]
        | inr L₂' =>
          cases L₂' with
          | inl x₁ =>
            have hxne : x₀ ≠ x₁ := fun h => hne (by rw [h])
            have heq : (((Finset.univ.image (fun y : ZMod p => Sum.inl (x₀, y))) ∪ {Sum.inr (Sum.inr ())}) ∩
                ((Finset.univ.image (fun y : ZMod p => Sum.inl (x₁, y))) ∪ {Sum.inr (Sum.inr ())}) :
                Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inr (Sum.inr ())} := by
              ext z
              simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨y₁, rfl⟩ | rfl, ⟨y₂, hy₂⟩ | h2⟩
                · simp only [Sum.inl.injEq, Prod.mk.injEq] at hy₂; exact absurd hy₂.1.symm hxne
                · cases h2
                · cases hy₂
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
            rw [heq, Finset.card_singleton]
          | inr u =>
            cases u
            have heq : (((Finset.univ.image (fun y : ZMod p => Sum.inl (x₀, y))) ∪ {Sum.inr (Sum.inr ())}) ∩
                ((Finset.univ.image (fun m : ZMod p => Sum.inr (Sum.inl m))) ∪ {Sum.inr (Sum.inr ())}) :
                Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inr (Sum.inr ())} := by
              ext z
              simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨y, rfl⟩ | rfl, ⟨m, hm⟩ | h2⟩ <;> first | rfl | cases hm | cases h2
              · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
            rw [heq, Finset.card_singleton]
      | inr u₁ =>
        cases u₁
        cases L₂ with
        | inl mb₂ =>
          rcases mb₂ with ⟨m₂, b₂⟩
          have heq : (((Finset.univ.image (fun m : ZMod p => Sum.inr (Sum.inl m))) ∪ {Sum.inr (Sum.inr ())}) ∩
              ((Finset.univ.image (fun x : ZMod p => Sum.inl (x, m₂ * x + b₂))) ∪ {Sum.inr (Sum.inl m₂)}) :
              Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inr (Sum.inl m₂)} := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨m, rfl⟩ | rfl, ⟨x, hx⟩ | h2⟩ <;> first | exact h2 | cases hx | cases h2
            · rintro rfl; exact ⟨Or.inl ⟨m₂, rfl⟩, Or.inr rfl⟩
          rw [heq, Finset.card_singleton]
        | inr L₂' =>
          cases L₂' with
          | inl x₁ =>
            have heq : (((Finset.univ.image (fun m : ZMod p => Sum.inr (Sum.inl m))) ∪ {Sum.inr (Sum.inr ())}) ∩
                ((Finset.univ.image (fun y : ZMod p => Sum.inl (x₁, y))) ∪ {Sum.inr (Sum.inr ())}) :
                Finset ((ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit)) = {Sum.inr (Sum.inr ())} := by
              ext z
              simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨m, rfl⟩ | rfl, ⟨y, hy⟩ | h2⟩ <;> first | rfl | cases hy | cases h2
              · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
            rw [heq, Finset.card_singleton]
          | inr u₂ => cases u₂; exact absurd rfl hne

/-! ## Theorem 4(a): Exact Joint Clique-Union Witness & `S_r`-Averaging -/

/-- `S_r`-averaging lemma on `JohnsonVertex r k`: for any family `F` and subset `W` of
`JohnsonVertex r k`, there exists a permutation `σ : Equiv.Perm (Fin r)` such that
`|σ(F) ∩ W| * choose r k ≥ |F| * |W|`. -/
lemma exists_perm_inter_card_ge {r k : ℕ} (F W : Finset (JohnsonVertex r k)) :
    ∃ σ : Equiv.Perm (Fin r),
      F.card * W.card ≤
        ((F.image (fun U : JohnsonVertex r k =>
          (⟨U.1.map σ.toEmbedding, by simp [U.2]⟩ : JohnsonVertex r k))) ∩ W).card *
        Nat.choose r k := by
  classical
  let act : Equiv.Perm (Fin r) → JohnsonVertex r k → JohnsonVertex r k :=
    fun σ U => ⟨U.1.map σ.toEmbedding, by simp [U.2]⟩
  have hact_inj : ∀ σ : Equiv.Perm (Fin r), Function.Injective (act σ) := by
    intro σ U V h
    apply Subtype.ext
    have hset : U.1.map σ.toEmbedding = V.1.map σ.toEmbedding := congrArg Subtype.val h
    ext x
    have := Finset.ext_iff.mp hset (σ x)
    simpa using this
  -- Transitivity count: for any fixed U, V ∈ JohnsonVertex r k,
  -- #{σ : Perm (Fin r) | act σ U = V} * choose r k = r!
  have horbit : ∀ U V : JohnsonVertex r k,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V)).card * Nat.choose r k =
        Nat.factorial r := by
    intro U V
    -- Show every V has the same fiber size as U (by composing with a permutation sending U to V)
    have hsame : ∀ V₁ V₂ : JohnsonVertex r k,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V₁)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V₂)).card := by
      intro V₁ V₂
      -- Construct τ : Perm (Fin r) sending V₁ to V₂
      have hcard1 : Fintype.card V₁.1 = Fintype.card V₂.1 := by simp [V₁.2, V₂.2]
      have hcard2 : Fintype.card (Finset.univ \ V₁.1 : Finset (Fin r)) =
          Fintype.card (Finset.univ \ V₂.1 : Finset (Fin r)) := by
        simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), V₁.2, V₂.2]
      let e1 : V₁.1 ≃ V₂.1 := Fintype.equivOfCardEq hcard1
      let e2 : (Finset.univ \ V₁.1 : Finset (Fin r)) ≃ (Finset.univ \ V₂.1 : Finset (Fin r)) :=
        Fintype.equivOfCardEq hcard2
      let τ : Equiv.Perm (Fin r) :=
        { toFun := fun x => if h : x ∈ V₁.1 then (e1 ⟨x, h⟩).1 else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
          invFun := fun y => if h : y ∈ V₂.1 then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
          left_inv := fun x => by
            by_cases h : x ∈ V₁.1
            · simp [h, (e1 ⟨x, h⟩).2]
            · have hnot : (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1 ∉ V₂.1 :=
                (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2
              simp [h, hnot]
          right_inv := fun y => by
            by_cases h : y ∈ V₂.1
            · simp [h, (e1.symm ⟨y, h⟩).2]
            · have hnot : (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1 ∉ V₁.1 :=
                (Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2
              simp [h, hnot] }
      have hτ : act τ V₁ = V₂ := by
        apply Subtype.ext; ext y
        simp only [act, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩; simp [τ, hx, (e1 ⟨x, hx⟩).2]
        · intro hy; refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
          simp [τ, (e1.symm ⟨y, hy⟩).2]
      refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
      · intro σ hσ
        have h1 : act σ U = V₁ := (Finset.mem_filter.mp hσ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomp : act (τ * σ) U = act τ (act σ U) := by
          apply Subtype.ext; ext z; simp only [act, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨σ x, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        rw [hcomp, h1, hτ]
      · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
      · intro σ hσ
        have h1 : act σ U = V₂ := (Finset.mem_filter.mp hσ).2
        refine ⟨τ⁻¹ * σ, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomp : act (τ⁻¹ * σ) U = act τ⁻¹ (act σ U) := by
          apply Subtype.ext; ext z; simp only [act, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨σ x, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        rw [hcomp, h1, ← hτ]
        apply Subtype.ext; ext z; simp only [act, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
        · intro hz; exact ⟨τ z, ⟨z, hz, rfl⟩, by simp⟩
    have htot : ∑ V' : JohnsonVertex r k,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V')).card = Nat.factorial r := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin r) => act σ U)
        (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hconst : ∑ V' : JohnsonVertex r k,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V')).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V)).card * Nat.choose r k := by
      have : ∀ V' : JohnsonVertex r k,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V')).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V)).card := fun V' => hsame V' V
      simp_rw [this, Finset.sum_const, Finset.card_univ, card_johnsonVertex, smul_eq_mul, mul_comm]
    rw [← hconst, htot]
  -- Double count ∑ σ, |(F.image (act σ)) ∩ W| * choose r k = r! * F.card * W.card
  have hsum : (∑ σ : Equiv.Perm (Fin r), (F.image (act σ) ∩ W).card) * Nat.choose r k =
      Nat.factorial r * (F.card * W.card) := by
    have h1 : ∑ σ : Equiv.Perm (Fin r), (F.image (act σ) ∩ W).card =
        ∑ U ∈ F, ∑ V ∈ W, (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => act σ U = V)).card := by
      have hcard_eq : ∀ σ : Equiv.Perm (Fin r),
          (F.image (act σ) ∩ W).card = ∑ U ∈ F, ∑ V ∈ W, if act σ U = V then 1 else 0 := by
        intro σ
        have hstep : (F.image (act σ) ∩ W).card = ∑ U ∈ F, if act σ U ∈ W then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          refine Finset.card_bij (fun x _ => act σ⁻¹ x) ?_ ?_ ?_
          · intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            obtain ⟨U, hUF, rfl⟩ := Finset.mem_image.mp hx1
            have hinv : act σ⁻¹ (act σ U) = U := by
              apply Subtype.ext; ext z; simp only [act, Finset.mem_map, Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
              · intro hz; exact ⟨σ z, ⟨z, hz, rfl⟩, by simp⟩
            rw [hinv]; exact Finset.mem_filter.mpr ⟨hUF, hx2⟩
          · intro x₁ _ x₂ _ h; exact hact_inj σ⁻¹ h
          · intro U hU
            obtain ⟨hUF, hUW⟩ := Finset.mem_filter.mp hU
            refine ⟨act σ U, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hUF, hUW⟩, ?_⟩
            apply Subtype.ext; ext z; simp only [act, Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
            · intro hz; exact ⟨σ z, ⟨z, hz, rfl⟩, by simp⟩
        rw [hstep]
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases h : act σ U ∈ W
        · simp [h, Finset.sum_ite_eq']
        · simp [h, Finset.sum_ite_eq']
      simp_rw [hcard_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun V _ => ?_
      simp [Finset.sum_boole]
    rw [h1, Finset.sum_mul]
    simp_rw [Finset.sum_mul, horbit, Finset.sum_const, smul_eq_mul]
    ring
  -- By pigeonhole, some σ achieves the average!
  obtain ⟨σ, -, hσ_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin r)))
    (fun σ => (F.image (act σ) ∩ W).card) Finset.univ_nonempty
  have hle : ∑ τ : Equiv.Perm (Fin r), (F.image (act τ) ∩ W).card ≤
      Nat.factorial r * (F.image (act σ) ∩ W).card := by
    calc ∑ τ : Equiv.Perm (Fin r), (F.image (act τ) ∩ W).card
        ≤ ∑ _τ : Equiv.Perm (Fin r), (F.image (act σ) ∩ W).card :=
          Finset.sum_le_sum fun τ _ => hσ_max τ (Finset.mem_univ τ)
      _ = Nat.factorial r * (F.image (act σ) ∩ W).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  refine ⟨σ, ?_⟩
  have hfac_pos : 0 < Nat.factorial r := Nat.factorial_pos r
  have hmul : Nat.factorial r * (F.card * W.card) ≤
      Nat.factorial r * ((F.image (act σ) ∩ W).card * Nat.choose r k) := by
    rw [← hsum, ← mul_assoc]
    exact Nat.mul_le_mul_right (Nat.choose r k) hle
  exact Nat.le_of_mul_le_mul_left hmul hfac_pos


/-- An induced union of (a) cliques, each of order (b). -/
def ContainsEqualCliqueUnion {V : Type*} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ f : Fin a × Fin b → V, Function.Injective f ∧
    ∀ x y, x ≠ y → (G.Adj (f x) (f y) ↔ x.1 = y.1)

private theorem containsEqualCliqueUnion_of_indexed {V A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph V) (a b : ℕ) (f : A × B → V) (hf : Function.Injective f)
    (hadj : ∀ x y, x ≠ y → (G.Adj (f x) (f y) ↔ x.1 = y.1))
    (ha : Fintype.card A = a) (hb : Fintype.card B = b) : ContainsEqualCliqueUnion G a b := by
  let ea := (Fintype.equivFinOfCardEq ha).symm
  let eb := (Fintype.equivFinOfCardEq hb).symm
  let e := ea.prodCongr eb
  refine ⟨f ∘ e, hf.comp e.injective, fun x y hne => ?_⟩
  exact (hadj (e x) (e y) (e.injective.ne hne)).trans ea.injective.eq_iff

set_option maxHeartbeats 800000 in
/-- **Theorem 4(a) (`thm:proj-deletion` part a)**:
For `G = G(r, k, p)` with `2 ≤ p ≤ k`, `2 * k ≤ r`, `a = p - 1`, `u, t ≥ 0` with
`a + t * (p + 1) ≤ k` and `u + t * p^2 ≤ r - k`, assuming a projective plane of order `p`
exists when `t > 0`, put `j = (k - a - t * (p + 1)) / p` and `d = j + (r - k - u - t * p^2) / p`.
Then the graph contains the stated induced clique union, and for every nonempty `W ⊆ V(G)`,
`(W.card / choose r k) * choose (a + u) a * (p^2 + p + 1)^t * choose d j ≤ α(G[W]) * α(G[W]ᶜ)`. -/
theorem projective_clique_union_deletion_complete
    (r k p u t : ℕ) (hp : 2 ≤ p) (hpk : p ≤ k) (hr : 2 * k ≤ r)
    (hk_alloc : (p - 1) + t * (p + 1) ≤ k)
    (hr_alloc : u + t * p ^ 2 ≤ r - k)
    (hplane : 0 < t → Nonempty (ProjectivePlane p))
    (W : Finset (JohnsonVertex r k)) (hW : W.Nonempty) :
    let a := p - 1
    let j := (k - a - t * (p + 1)) / p
    let d := j + (r - k - u - t * p ^ 2) / p
    let N := Nat.choose r k
    ContainsEqualCliqueUnion (modIntGraph r k p) (Nat.choose (a + u) a)
      ((p ^ 2 + p + 1) ^ t * Nat.choose d j) ∧
    ((W.card : ℝ) / (N : ℝ)) *
        (Nat.choose (a + u) a : ℝ) * ((p ^ 2 + p + 1 : ℕ) : ℝ) ^ t * (Nat.choose d j : ℝ) ≤
      (indepNumber (inducedSubgraph (modIntGraph r k p) W) : ℝ) *
        (indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ : ℝ) := by
  classical
  intro a j d N
  set s := k - a - t * (p + 1) - p * j
  have hs_lt : s < p := by
    have := Nat.mod_lt (k - a - t * (p + 1)) (by omega : 0 < p)
    have hdiv := Nat.div_add_mod (k - a - t * (p + 1)) p
    dsimp only [s, j]
    omega
  have hk_sum : a + t * (p + 1) + p * j + s = k := by
    have h1 : p * j ≤ k - a - t * (p + 1) := Nat.mul_div_le _ p
    omega
  have hfit : (a + u) + t * (p ^ 2 + p + 1) + p * d + s ≤ r := by
    have h1 : p * ((r - k - u - t * p ^ 2) / p) ≤ r - k - u - t * p ^ 2 := Nat.mul_div_le _ p
    have h2 : p * d = p * j + p * ((r - k - u - t * p ^ 2) / p) := by dsimp only [d]; ring
    have h3 : t * (p ^ 2 + p + 1) = t * p ^ 2 + t * (p + 1) := by ring
    omega
  -- Index offsets in Fin r:
  -- [0, a+u): free points
  -- [a+u, a+u + t*(p^2+p+1)): t projective planes
  -- [a+u + t*(p^2+p+1), a+u + t*(p^2+p+1) + p*d): d blocks of size p
  -- [a+u + t*(p^2+p+1) + p*d, ... + s): fixed core of size s
  let off1 := a + u
  let off2 := off1 + t * (p ^ 2 + p + 1)
  let off3 := off2 + p * d
  -- Choose a plane type (dummy PUnit when t = 0)
  by_cases ht0 : t = 0
  · -- t = 0 case (no projective plane needed!)
    subst ht0
    simp only [zero_mul, Nat.sub_zero, pow_zero, mul_one, one_mul] at hk_sum hfit ⊢
    -- Build clique-union witness indexed by (A : powersetCard a (Fin (a+u)), B : powersetCard j (Fin d))
    let mkVert : { A : Finset (Fin (a + u)) // A.card = a } →
        { B : Finset (Fin d) // B.card = j } → JohnsonVertex r k := fun A B =>
      let S_free : Finset (Fin r) := A.1.image (fun x => ⟨x.1, by omega⟩)
      let S_blk' : Finset (Fin r) := B.1.biUnion (fun b => Finset.univ.image (fun c : Fin p =>
        ⟨off2 + b.1 * p + c.1, by
          have h1 : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (b.1 + 1) * p ≤ d * p := Nat.mul_le_mul_right p b.2
          have h3 : d * p = p * d := mul_comm d p
          omega⟩))
      let S_core : Finset (Fin r) := Finset.univ.image (fun c : Fin s => ⟨off3 + c.1, by omega⟩)
      ⟨S_free ∪ (S_blk' ∪ S_core), by
        have hfree_card : S_free.card = a := by
          dsimp only [S_free]
          rw [Finset.card_image_of_injective A.1 (fun x₁ x₂ h => Fin.ext (congrArg (Fin.val (n := r)) h)), A.2]
        have hcore_card : S_core.card = s := by
          rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
            Finset.card_univ, Fintype.card_fin]
        have hblk_card : S_blk'.card = p * j := by
          rw [Finset.card_biUnion]
          · have h1 : ∀ b ∈ B.1, (Finset.univ.image (fun c : Fin p =>
                (⟨off2 + b.1 * p + c.1, by
                  have h1' : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
                  have h2' : (b.1 + 1) * p ≤ d * p := Nat.mul_le_mul_right p b.2
                  have h3' : d * p = p * d := mul_comm d p
                  omega⟩ : Fin r))).card = p := fun b _ => by
              rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
                Finset.card_univ, Fintype.card_fin]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, B.2, smul_eq_mul, mul_comm]
          · intro b₁ _ b₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hz1
            obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
            have hval : off2 + b₂.1 * p + c₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hc2
            have hdiv1 : (b₁.1 * p + c₁.1) / p = b₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₁.2, zero_add]
            have hdiv2 : (b₂.1 * p + c₂.1) / p = b₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₂.2, zero_add]
            exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega))
        have hdisj_bc : Disjoint S_blk' S_core := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨b, -, hzb⟩ := Finset.mem_biUnion.mp hz1
          obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hzb
          obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
          have hval : off3 + c₂.1 = off2 + b.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hc2
          have h1 : b.1 * p + c₁.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
          omega
        have hdisj_f : Disjoint S_free (S_blk' ∪ S_core) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz1
          rcases Finset.mem_union.mp hz2 with hzb | hzc
          · obtain ⟨b, -, hzb'⟩ := Finset.mem_biUnion.mp hzb
            obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzb'
            have hval : off2 + b.1 * p + c.1 = x.1 := congrArg (Fin.val (n := r)) hc
            omega
          · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzc
            have hval : off3 + c.1 = x.1 := congrArg (Fin.val (n := r)) hc
            omega
        rw [Finset.card_union_of_disjoint hdisj_f, Finset.card_union_of_disjoint hdisj_bc,
          hfree_card, hblk_card, hcore_card]
        omega⟩
    -- Prove adjacency characterization: mkVert A₁ B₁ and mkVert A₂ B₂ (distinct) are adjacent iff A₁ = A₂!
    have hmk_inj : Function.Injective (fun p : { A : Finset (Fin (a + u)) // A.card = a } ×
        { B : Finset (Fin d) // B.card = j } => mkVert p.1 p.2) := by
      rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
      have hset : (mkVert A₁ B₁).1 = (mkVert A₂ B₂).1 := congrArg Subtype.val h
      have hA : A₁ = A₂ := by
        apply Subtype.ext; ext x
        have hmem := Finset.ext_iff.mp hset ⟨x.1, by omega⟩
        simp only [mkVert, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Fin.mk.injEq] at hmem
        constructor
        · intro hx
          rcases hmem.mp (Or.inl ⟨x, hx, rfl⟩) with ⟨x', hx', hxx⟩ | ⟨b, -, c, -, hbc⟩ | ⟨c, -, hc⟩
          · exact (Fin.ext hxx) ▸ hx'
          · omega
          · omega
        · intro hx
          rcases hmem.mpr (Or.inl ⟨x, hx, rfl⟩) with ⟨x', hx', hxx⟩ | ⟨b, -, c, -, hbc⟩ | ⟨c, -, hc⟩
          · exact (Fin.ext hxx) ▸ hx'
          · omega
          · omega
      have hB : B₁ = B₂ := by
        apply Subtype.ext; ext b
        have hmem := Finset.ext_iff.mp hset ⟨off2 + b.1 * p, by
          have h1 : b.1 * p < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
          omega⟩
        simp only [mkVert, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Fin.mk.injEq] at hmem
        constructor
        · intro hb
          have h1 := hmem.mp (Or.inr (Or.inl ⟨b, hb, ⟨0, by omega⟩, Finset.mem_univ _, by simp⟩))
          rcases h1 with ⟨x, -, hx⟩ | ⟨b', hb', c, -, hbc⟩ | ⟨c, -, hc⟩
          · omega
          · have hdiv1 : (b'.1 * p + c.1) / p = b'.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c.2, zero_add]
            have hdiv2 : (b.1 * p) / p = b.1 := Nat.mul_div_cancel b.1 (by omega)
            have hbe : b' = b := Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega)
            exact hbe ▸ hb'
          · have h1' : b.1 * p < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
            have h2' : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
            omega
        · intro hb
          have h1 := hmem.mpr (Or.inr (Or.inl ⟨b, hb, ⟨0, by omega⟩, Finset.mem_univ _, by simp⟩))
          rcases h1 with ⟨x, -, hx⟩ | ⟨b', hb', c, -, hbc⟩ | ⟨c, -, hc⟩
          · omega
          · have hdiv1 : (b'.1 * p + c.1) / p = b'.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c.2, zero_add]
            have hdiv2 : (b.1 * p) / p = b.1 := Nat.mul_div_cancel b.1 (by omega)
            have hbe : b' = b := Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega)
            exact hbe ▸ hb'
          · have h1' : b.1 * p < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
            have h2' : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
            omega
      exact Prod.ext hA hB
    have hmk_inter : ∀ A₁ A₂ B₁ B₂,
        ((mkVert A₁ B₁).1 ∩ (mkVert A₂ B₂).1).card = (A₁.1 ∩ A₂.1).card + p * (B₁.1 ∩ B₂.1).card + s := by
      intro A₁ A₂ B₁ B₂
      -- Intersection splits cleanly across the 3 disjoint regions [0, off1), [off2, off3), [off3, off3+s)
      let I_free : Finset (Fin r) := (A₁.1 ∩ A₂.1).image (fun x => ⟨x.1, by omega⟩)
      let I_blk : Finset (Fin r) := (B₁.1 ∩ B₂.1).biUnion (fun b => Finset.univ.image (fun c : Fin p =>
        ⟨off2 + b.1 * p + c.1, by
          have h1 : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
          omega⟩))
      let I_core : Finset (Fin r) := Finset.univ.image (fun c : Fin s => ⟨off3 + c.1, by omega⟩)
      have heq : (mkVert A₁ B₁).1 ∩ (mkVert A₂ B₂).1 = I_free ∪ (I_blk ∪ I_core) := by
        ext z
        simp only [mkVert, I_free, I_blk, I_core, Finset.mem_inter, Finset.mem_union,
          Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨x₁, hx₁, rfl⟩ | ⟨b₁, hb₁, c₁, rfl⟩ | ⟨c₁, rfl⟩,
                  ⟨x₂, hx₂, hx₂e⟩ | ⟨b₂, hb₂, c₂, hbc₂⟩ | ⟨c₂, hc₂⟩⟩
          · have hxe : x₂ = x₁ := Fin.ext (congrArg (Fin.val (n := r)) hx₂e)
            exact Or.inl ⟨x₁, ⟨hx₁, hxe ▸ hx₂⟩, rfl⟩
          · have hval : off2 + b₂.1 * p + c₂.1 = x₁.1 := congrArg (Fin.val (n := r)) hbc₂
            dsimp only [off2, off1] at hval; omega
          · have hval : off3 + c₂.1 = x₁.1 := congrArg (Fin.val (n := r)) hc₂
            dsimp only [off3, off2, off1] at hval; omega
          · have hval : x₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hx₂e
            dsimp only [off2, off1] at hval; omega
          · have hval : off2 + b₂.1 * p + c₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hbc₂
            have hdiv1 : (b₁.1 * p + c₁.1) / p = b₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₁.2, zero_add]
            have hdiv2 : (b₂.1 * p + c₂.1) / p = b₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₂.2, zero_add]
            have hbe : b₂ = b₁ := Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega)
            exact Or.inr (Or.inl ⟨b₁, ⟨hb₁, hbe ▸ hb₂⟩, c₁, rfl⟩)
          · have hval : off3 + c₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hc₂
            have h1 : b₁.1 * p + c₁.1 < (b₁.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
            have h2 : (b₁.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b₁.2
            dsimp only [off3, off2] at hval; omega
          · have hval : x₂.1 = off3 + c₁.1 := congrArg (Fin.val (n := r)) hx₂e
            dsimp only [off3, off2, off1] at hval; omega
          · have hval : off2 + b₂.1 * p + c₂.1 = off3 + c₁.1 := congrArg (Fin.val (n := r)) hbc₂
            have h1 : b₂.1 * p + c₂.1 < (b₂.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
            have h2 : (b₂.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b₂.2
            dsimp only [off3, off2] at hval; omega
          · exact Or.inr (Or.inr ⟨c₁, rfl⟩)
        · rintro (⟨x, ⟨hx₁, hx₂⟩, rfl⟩ | ⟨b, ⟨hb₁, hb₂⟩, c, rfl⟩ | ⟨c, rfl⟩)
          · exact ⟨Or.inl ⟨x, hx₁, rfl⟩, Or.inl ⟨x, hx₂, rfl⟩⟩
          · exact ⟨Or.inr (Or.inl ⟨b, hb₁, c, rfl⟩), Or.inr (Or.inl ⟨b, hb₂, c, rfl⟩)⟩
          · exact ⟨Or.inr (Or.inr ⟨c, rfl⟩), Or.inr (Or.inr ⟨c, rfl⟩)⟩
      rw [heq]
      have hdisj_bc : Disjoint I_blk I_core := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨b, -, hzb⟩ := Finset.mem_biUnion.mp hz1
        obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hzb
        obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
        have hval : off3 + c₂.1 = off2 + b.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hc2
        have h1 : b.1 * p + c₁.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
        have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
        omega
      have hdisj_f : Disjoint I_free (I_blk ∪ I_core) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz1
        rcases Finset.mem_union.mp hz2 with hzb | hzc
        · obtain ⟨b, -, hzb'⟩ := Finset.mem_biUnion.mp hzb
          obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzb'
          have hval : off2 + b.1 * p + c.1 = x.1 := congrArg (Fin.val (n := r)) hc
          dsimp only [off2, off1] at hval; omega
        · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzc
          have hval : off3 + c.1 = x.1 := congrArg (Fin.val (n := r)) hc
          dsimp only [off3, off2, off1] at hval; omega
      rw [Finset.card_union_of_disjoint hdisj_f, Finset.card_union_of_disjoint hdisj_bc]
      have hc1 : I_free.card = (A₁.1 ∩ A₂.1).card :=
        Finset.card_image_of_injective _ (fun x₁ x₂ h => Fin.ext (congrArg (Fin.val (n := r)) h))
      have hc3 : I_core.card = s := by
        rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      have hc2 : I_blk.card = p * (B₁.1 ∩ B₂.1).card := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ b ∈ B₁.1 ∩ B₂.1, (Finset.univ.image (fun c : Fin p =>
              (⟨off2 + b.1 * p + c.1, by
                have h1' : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
                have h2' : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
                omega⟩ : Fin r))).card = p := fun b _ => by
            rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
              Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
          have hval : off2 + b₂.1 * p + c₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hc2
          have hdiv1 : (b₁.1 * p + c₁.1) / p = b₁.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₁.2, zero_add]
          have hdiv2 : (b₂.1 * p + c₂.1) / p = b₂.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₂.2, zero_add]
          exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega))
      rw [hc1, hc2, hc3]; ring
    have hmk_adj : ∀ A₁ A₂ B₁ B₂, (A₁, B₁) ≠ (A₂, B₂) →
        ((modIntGraph r k p).Adj (mkVert A₁ B₁) (mkVert A₂ B₂) ↔ A₁ = A₂) := by
      intro A₁ A₂ B₁ B₂ hne
      have hne_v : mkVert A₁ B₁ ≠ mkVert A₂ B₂ := fun h => hne (hmk_inj h)
      simp only [modIntGraph, johnsonGraph, modDistSet, Finset.mem_filter, Finset.mem_Icc, hmk_inter]
      have hdiff : k - ((A₁.1 ∩ A₂.1).card + p * (B₁.1 ∩ B₂.1).card + s) =
          (a - (A₁.1 ∩ A₂.1).card) + p * (j - (B₁.1 ∩ B₂.1).card) := by
        have h1 : (A₁.1 ∩ A₂.1).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans A₁.2.le
        have h2 : (B₁.1 ∩ B₂.1).card ≤ j := (Finset.card_le_card Finset.inter_subset_left).trans B₁.2.le
        have h3 : p * (B₁.1 ∩ B₂.1).card + p * (j - (B₁.1 ∩ B₂.1).card) = p * j := by
          rw [← Nat.mul_add, Nat.add_sub_of_le h2]
        omega
      rw [hdiff]
      constructor
      · rintro ⟨-, -, hdvd⟩
        have h1 : p ∣ (a - (A₁.1 ∩ A₂.1).card) := (Nat.dvd_add_left (dvd_mul_right p _)).mp hdvd
        have h2 : a - (A₁.1 ∩ A₂.1).card < p := by omega
        have h3 : a - (A₁.1 ∩ A₂.1).card = 0 := Nat.eq_zero_of_dvd_of_lt h1 h2
        have h4 : (A₁.1 ∩ A₂.1).card = a := by
          have : (A₁.1 ∩ A₂.1).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans A₁.2.le; omega
        have hsub : A₁.1 = A₁.1 ∩ A₂.1 := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4, A₁.2])).symm
        have hle : A₁.1 ⊆ A₂.1 := hsub ▸ Finset.inter_subset_right
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hle (by rw [A₁.2, A₂.2]))
      · rintro rfl
        have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
        have hA_self : (A₁.1 ∩ A₁.1).card = a := by rw [Finset.inter_self, A₁.2]
        have hB_lt : (B₁.1 ∩ B₂.1).card < j := by
          by_contra hc; push_neg at hc
          have h1 : (B₁.1 ∩ B₂.1).card = j := le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans B₁.2.le) hc
          have hsub : B₁.1 = B₁.1 ∩ B₂.1 := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h1, B₁.2])).symm
          exact hBne (Subtype.ext (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right) (by rw [B₁.2, B₂.2])))
        rw [hA_self, Nat.sub_self, zero_add]
        refine ⟨hne_v, ⟨⟨Nat.mul_pos (by omega) (by omega), ?_⟩, dvd_mul_right p _⟩⟩
        have : j - (B₁.1 ∩ B₂.1).card ≤ j := Nat.sub_le _ _
        have : p * (j - (B₁.1 ∩ B₂.1).card) ≤ p * j := Nat.mul_le_mul_left p this
        omega
    have hUnion : ContainsEqualCliqueUnion (modIntGraph r k p) (Nat.choose (a + u) a)
        (Nat.choose d j) :=
      containsEqualCliqueUnion_of_indexed _ _ _ (fun x => mkVert x.1 x.2) hmk_inj
        (fun x y h => hmk_adj x.1 y.1 x.2 y.2 h) (card_johnsonVertex (a + u) a)
        (card_johnsonVertex d j)
    refine ⟨hUnion, ?_⟩
    -- Apply S_r averaging to the image of mkVert.
    let Fam : Finset (JohnsonVertex r k) :=
      (Finset.univ : Finset ({ A : Finset (Fin (a + u)) // A.card = a } ×
        { B : Finset (Fin d) // B.card = j })).image (fun p => mkVert p.1 p.2)
    have hFam_card : Fam.card = Nat.choose (a + u) a * Nat.choose d j := by
      rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_prod,
        card_johnsonVertex (a + u) a, card_johnsonVertex d j]
    obtain ⟨σ, hσ⟩ := exists_perm_inter_card_ge Fam W
    rw [hFam_card] at hσ
    let act : JohnsonVertex r k → JohnsonVertex r k := fun U => ⟨U.1.map σ.toEmbedding, by simp [U.2]⟩
    have hact_adj : ∀ U V, (modIntGraph r k p).Adj (act U) (act V) ↔ (modIntGraph r k p).Adj U V := by
      intro U V
      have hcard : ((act U).1 ∩ (act V).1).card = (U.1 ∩ V.1).card := by
        have : (U.1 ∩ V.1).map σ.toEmbedding = (act U).1 ∩ (act V).1 := by
          ext x; simp [act, Finset.mem_inter, Finset.mem_map]
        rw [← this, Finset.card_map]
      have hne_iff : act U ≠ act V ↔ U ≠ V := by
        constructor
        · intro h h'; exact h (by rw [h'])
        · intro h h'; apply h; apply Subtype.ext
          have hset := congrArg Subtype.val h'
          ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
      simp [modIntGraph, johnsonGraph, hcard, hne_iff]
    -- Group (Fam.image act) ∩ W by A-clique
    let S_hit : Finset ({ A : Finset (Fin (a + u)) // A.card = a } ×
        { B : Finset (Fin d) // B.card = j }) :=
      Finset.univ.filter (fun p => act (mkVert p.1 p.2) ∈ W)
    have hShit_card : S_hit.card = (Fam.image act ∩ W).card := by
      refine Finset.card_bij (fun p _ => act (mkVert p.1 p.2)) ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)), hp'⟩
      · intro p₁ _ p₂ _ h
        apply hmk_inj
        apply Subtype.ext
        have hset := congrArg Subtype.val h
        ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
      · intro v hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu'
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv2⟩, rfl⟩
    let nonEmptyA := S_hit.image Prod.fst
    let fiber : { A : Finset (Fin (a + u)) // A.card = a } →
        Finset ({ A : Finset (Fin (a + u)) // A.card = a } × { B : Finset (Fin d) // B.card = j }) :=
      fun A => S_hit.filter (fun p => p.1 = A)
    have hS_hit_sum : S_hit.card = ∑ A ∈ nonEmptyA, (fiber A).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S_hit) (t := nonEmptyA)
        (fun p hp => Finset.mem_image_of_mem _ hp)
      exact this
    -- Pick one vertex from each A ∈ nonEmptyA → independent set in G[W] of size nonEmptyA.card!
    have halpha_ge : nonEmptyA.card ≤ indepNumber (inducedSubgraph (modIntGraph r k p) W) := by
      have hex : ∀ A ∈ nonEmptyA, ∃ p ∈ S_hit, p.1 = A := fun A hA => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA; exact ⟨p, hp, rfl⟩
      let pick : { A // A ∈ nonEmptyA } → { v : JohnsonVertex r k // v ∈ W } := fun ⟨A, hA⟩ =>
        let p := (hex A hA).choose
        ⟨act (mkVert p.1 p.2), (Finset.mem_filter.mp (hex A hA).choose_spec.1).2⟩
      have hpick_inj : Function.Injective pick := by
        rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ h
        have hv : act (mkVert (hex A₁ hA₁).choose.1 (hex A₁ hA₁).choose.2) =
            act (mkVert (hex A₂ hA₂).choose.1 (hex A₂ hA₂).choose.2) := congrArg Subtype.val h
        have hp_eq : (hex A₁ hA₁).choose = (hex A₂ hA₂).choose := by
          apply hmk_inj; apply Subtype.ext
          have hset := congrArg Subtype.val hv
          ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
        have hA_eq : A₁ = A₂ := by
          rw [← (hex A₁ hA₁).choose_spec.2, hp_eq, (hex A₂ hA₂).choose_spec.2]
        exact Subtype.ext hA_eq
      have hpick_indep : IsIndepSet (inducedSubgraph (modIntGraph r k p) W) (Finset.univ.image pick) := by
        intro x hx y hy hadj
        obtain ⟨⟨A₁, hA₁⟩, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨A₂, hA₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
        change (modIntGraph r k p).Adj _ _ at hadj
        rw [hact_adj] at hadj
        have hne : (hex A₁ hA₁).choose ≠ (hex A₂ hA₂).choose := by
          intro h; rw [h] at hadj; exact (modIntGraph r k p).loopless.irrefl _ hadj
        have hA_eq : (hex A₁ hA₁).choose.1 = (hex A₂ hA₂).choose.1 :=
          (hmk_adj _ _ _ _ hne).mp hadj
        have hA12 : A₁ = A₂ := by
          rw [← (hex A₁ hA₁).choose_spec.2, hA_eq, (hex A₂ hA₂).choose_spec.2]
        subst hA12
        exact hne rfl
      have hcard : (Finset.univ.image pick).card = nonEmptyA.card := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
      rw [← hcard]
      exact card_le_indepNumber hpick_indep
    -- Every fiber A is a clique in G[W], hence independent set in G[W]ᶜ of size (fiber A).card!
    have hclique_ge : ∀ A ∈ nonEmptyA, (fiber A).card ≤ indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ := by
      intro A _
      let embF : { p // p ∈ fiber A } → { v : JohnsonVertex r k // v ∈ W } := fun ⟨p, hp⟩ =>
        ⟨act (mkVert p.1 p.2), (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
      have hemb_inj : Function.Injective embF := by
        rintro ⟨p₁, _⟩ ⟨p₂, _⟩ h
        have hv : act (mkVert p₁.1 p₁.2) = act (mkVert p₂.1 p₂.2) := congrArg Subtype.val h
        apply Subtype.ext; apply hmk_inj; apply Subtype.ext
        have hset : (act (mkVert p₁.1 p₁.2)).1 = (act (mkVert p₂.1 p₂.2)).1 := congrArg Subtype.val hv
        ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
      have hindep : IsIndepSet (inducedSubgraph (modIntGraph r k p) W)ᶜ (Finset.univ.image embF) := by
        intro x hx y hy hadj
        obtain ⟨⟨p₁, hp₁⟩, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨p₂, hp₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
        simp only [SimpleGraph.compl_adj] at hadj
        have hne : p₁ ≠ p₂ := fun h => hadj.1 (by subst h; rfl)
        have hAeq : p₁.1 = p₂.1 := by
          rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
        have hGadj : (modIntGraph r k p).Adj (act (mkVert p₁.1 p₁.2)) (act (mkVert p₂.1 p₂.2)) :=
          (hact_adj _ _).mpr ((hmk_adj _ _ _ _ hne).mpr hAeq)
        exact hadj.2 hGadj
      have hcard : (Finset.univ.image embF).card = (fiber A).card := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]
      rw [← hcard]
      exact card_le_indepNumber hindep
    -- Multiply: S_hit.card = ∑_{A ∈ nonEmptyA} (fiber A).card ≤ α(G[W]) * α(G[W]ᶜ)!
    have hprod_nat : S_hit.card ≤
        indepNumber (inducedSubgraph (modIntGraph r k p) W) *
        indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ := by
      calc S_hit.card = ∑ A ∈ nonEmptyA, (fiber A).card := hS_hit_sum
        _ ≤ ∑ _A ∈ nonEmptyA, indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ :=
            Finset.sum_le_sum hclique_ge
        _ = nonEmptyA.card * indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ := by simp
        _ ≤ indepNumber (inducedSubgraph (modIntGraph r k p) W) *
            indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ :=
            Nat.mul_le_mul_right _ halpha_ge
    rw [hShit_card] at hprod_nat
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hnat_comb : Nat.choose (a + u) a * Nat.choose d j * W.card ≤
        indepNumber (inducedSubgraph (modIntGraph r k p) W) *
        indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ * N :=
      hσ.trans (Nat.mul_le_mul_right N hprod_nat)
    have hR : ((W.card : ℝ) * (Nat.choose (a + u) a : ℝ) * (Nat.choose d j : ℝ)) ≤
        (indepNumber (inducedSubgraph (modIntGraph r k p) W) : ℝ) *
        (indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ : ℝ) * (N : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hnat_comb
      push_cast at this ⊢; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    exact hR
  · -- t > 0 case: use the projective plane P of order p!
    have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    obtain ⟨P⟩ := hplane ht_pos
    let ePt : P.Point ≃ Fin (p ^ 2 + p + 1) := Fintype.equivFinOfCardEq P.card_point
    -- Build clique-union witness indexed by (A : a-subset of free, L : Fin t → P.Line, B : j-subset of Fin d)
    let mkVert : { A : Finset (Fin (a + u)) // A.card = a } →
        ((Fin t → P.Line) × { B : Finset (Fin d) // B.card = j }) → JohnsonVertex r k := fun A LB =>
      let L := LB.1
      let B := LB.2
      let S_free : Finset (Fin r) := A.1.image (fun x => ⟨x.1, by omega⟩)
      let S_plane : Finset (Fin r) := (Finset.univ : Finset (Fin t)).biUnion fun q =>
        (P.pts (L q)).image fun pt =>
          ⟨off1 + q.1 * (p ^ 2 + p + 1) + (ePt pt).1, by
            have h1 : q.1 * (p ^ 2 + p + 1) + (ePt pt).1 < (q.1 + 1) * (p ^ 2 + p + 1) := by
              rw [Nat.add_mul, one_mul]; omega
            have h2 : (q.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) :=
              Nat.mul_le_mul_right _ q.2
            omega⟩
      let S_blk : Finset (Fin r) := B.1.biUnion fun b => Finset.univ.image fun c : Fin p =>
        ⟨off2 + b.1 * p + c.1, by
          have h1 : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
          omega⟩
      let S_core : Finset (Fin r) := Finset.univ.image fun c : Fin s => ⟨off3 + c.1, by omega⟩
      ⟨S_free ∪ (S_plane ∪ (S_blk ∪ S_core)), by
        have hfree_card : S_free.card = a := by
          dsimp only [S_free]
          rw [Finset.card_image_of_injective A.1 (fun x₁ x₂ h => Fin.ext (congrArg (Fin.val (n := r)) h)), A.2]
        have hplane_card : S_plane.card = t * (p + 1) := by
          rw [Finset.card_biUnion]
          · have h1 : ∀ q : Fin t, ((P.pts (L q)).image fun pt =>
                (⟨off1 + q.1 * (p ^ 2 + p + 1) + (ePt pt).1, by
                  have h1' : q.1 * (p ^ 2 + p + 1) + (ePt pt).1 < (q.1 + 1) * (p ^ 2 + p + 1) := by
                    rw [Nat.add_mul, one_mul]; omega
                  have h2' : (q.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) :=
                    Nat.mul_le_mul_right _ q.2
                  omega⟩ : Fin r)).card = p + 1 := fun q => by
              rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => ePt.injective (Fin.ext (by
                have := congrArg (Fin.val (n := r)) h; simp at this; omega))), P.line_card]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          · intro q₁ _ q₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨pt₁, -, rfl⟩ := Finset.mem_image.mp hz1
            obtain ⟨pt₂, -, hpt2⟩ := Finset.mem_image.mp hz2
            have hval : off1 + q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1 =
                off1 + q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1 := congrArg (Fin.val (n := r)) hpt2
            have hM : 0 < p ^ 2 + p + 1 := by omega
            have hdiv1 : (q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1) / (p ^ 2 + p + 1) = q₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (ePt pt₁).2, zero_add]
            have hdiv2 : (q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1) / (p ^ 2 + p + 1) = q₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (ePt pt₂).2, zero_add]
            exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega))
        have hblk_card : S_blk.card = p * j := by
          rw [Finset.card_biUnion]
          · have h1 : ∀ b ∈ B.1, (Finset.univ.image fun c : Fin p =>
                (⟨off2 + b.1 * p + c.1, by
                  have h1' : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
                  have h2' : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
                  omega⟩ : Fin r)).card = p := fun b _ => by
              rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
                Finset.card_univ, Fintype.card_fin]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, B.2, smul_eq_mul, mul_comm]
          · intro b₁ _ b₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hz1
            obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
            have hval : off2 + b₂.1 * p + c₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hc2
            have hdiv1 : (b₁.1 * p + c₁.1) / p = b₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₁.2, zero_add]
            have hdiv2 : (b₂.1 * p + c₂.1) / p = b₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₂.2, zero_add]
            exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega))
        have hcore_card : S_core.card = s := by
          rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
            Finset.card_univ, Fintype.card_fin]
        have hdisj_bc : Disjoint S_blk S_core := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨b, -, hzb⟩ := Finset.mem_biUnion.mp hz1
          obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hzb
          obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
          have hval := congrArg (Fin.val (n := r)) hc2; dsimp only [off3, off2] at hval
          have h1 : b.1 * p + c₁.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
          omega
        have hdisj_pbc : Disjoint S_plane (S_blk ∪ S_core) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨q, -, hzq⟩ := Finset.mem_biUnion.mp hz1
          obtain ⟨pt, -, rfl⟩ := Finset.mem_image.mp hzq
          have h1 : q.1 * (p ^ 2 + p + 1) + (ePt pt).1 < (q.1 + 1) * (p ^ 2 + p + 1) := by
            rw [Nat.add_mul, one_mul]; omega
          have h2 : (q.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ q.2
          rcases Finset.mem_union.mp hz2 with hzb | hzc
          · obtain ⟨b, -, hzb'⟩ := Finset.mem_biUnion.mp hzb
            obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzb'
            have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off2, off1] at hval; omega
          · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzc
            have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off3, off2, off1] at hval; omega
        have hdisj_f : Disjoint S_free (S_plane ∪ (S_blk ∪ S_core)) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz1
          rcases Finset.mem_union.mp hz2 with hzp | hzbc
          · obtain ⟨q, -, hzq⟩ := Finset.mem_biUnion.mp hzp
            obtain ⟨pt, -, hpt⟩ := Finset.mem_image.mp hzq
            have hval := congrArg (Fin.val (n := r)) hpt; dsimp only [off1] at hval; omega
          · rcases Finset.mem_union.mp hzbc with hzb | hzc
            · obtain ⟨b, -, hzb'⟩ := Finset.mem_biUnion.mp hzb
              obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzb'
              have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off2, off1] at hval; omega
            · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzc
              have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off3, off2, off1] at hval; omega
        rw [Finset.card_union_of_disjoint hdisj_f, Finset.card_union_of_disjoint hdisj_pbc,
          Finset.card_union_of_disjoint hdisj_bc, hfree_card, hplane_card, hblk_card, hcore_card]
        omega⟩
    -- Intersection formula:
    -- |(mkVert A₁ (L₁, B₁)) ∩ (mkVert A₂ (L₂, B₂))| =
    --   |A₁ ∩ A₂| + (∑ q, if L₁ q = L₂ q then p + 1 else 1) + p * |B₁ ∩ B₂| + s
    have hmk_inter : ∀ A₁ A₂ L₁ L₂ B₁ B₂,
        ((mkVert A₁ (L₁, B₁)).1 ∩ (mkVert A₂ (L₂, B₂)).1).card =
          (A₁.1 ∩ A₂.1).card +
          (∑ q : Fin t, if L₁ q = L₂ q then p + 1 else 1) +
          p * (B₁.1 ∩ B₂.1).card + s := by
      intro A₁ A₂ L₁ L₂ B₁ B₂
      let I_free : Finset (Fin r) := (A₁.1 ∩ A₂.1).image (fun x => ⟨x.1, by omega⟩)
      let I_plane : Finset (Fin r) := (Finset.univ : Finset (Fin t)).biUnion fun q =>
        (P.pts (L₁ q) ∩ P.pts (L₂ q)).image fun pt =>
          ⟨off1 + q.1 * (p ^ 2 + p + 1) + (ePt pt).1, by
            have h1 : q.1 * (p ^ 2 + p + 1) + (ePt pt).1 < (q.1 + 1) * (p ^ 2 + p + 1) := by
              rw [Nat.add_mul, one_mul]; omega
            have h2 : (q.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ q.2
            omega⟩
      let I_blk : Finset (Fin r) := (B₁.1 ∩ B₂.1).biUnion fun b => Finset.univ.image fun c : Fin p =>
        ⟨off2 + b.1 * p + c.1, by
          have h1 : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
          omega⟩
      let I_core : Finset (Fin r) := Finset.univ.image fun c : Fin s => ⟨off3 + c.1, by omega⟩
      have heq : (mkVert A₁ (L₁, B₁)).1 ∩ (mkVert A₂ (L₂, B₂)).1 = I_free ∪ (I_plane ∪ (I_blk ∪ I_core)) := by
        ext z
        simp only [mkVert, I_free, I_plane, I_blk, I_core, Finset.mem_inter, Finset.mem_union,
          Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨x₁, hx₁, rfl⟩ | ⟨q₁, pt₁, hpt₁, rfl⟩ | ⟨b₁, hb₁, c₁, rfl⟩ | ⟨c₁, rfl⟩,
                  ⟨x₂, hx₂, hx₂e⟩ | ⟨q₂, pt₂, hpt₂, hq₂e⟩ | ⟨b₂, hb₂, c₂, hbc₂⟩ | ⟨c₂, hc₂⟩⟩
          · have hxe : x₂ = x₁ := Fin.ext (congrArg (Fin.val (n := r)) hx₂e)
            exact Or.inl ⟨x₁, ⟨hx₁, hxe ▸ hx₂⟩, rfl⟩
          · have hval := congrArg (Fin.val (n := r)) hq₂e; dsimp only [off1] at hval; omega
          · have hval := congrArg (Fin.val (n := r)) hbc₂; dsimp only [off2, off1] at hval; omega
          · have hval := congrArg (Fin.val (n := r)) hc₂; dsimp only [off3, off2, off1] at hval; omega
          · have hval := congrArg (Fin.val (n := r)) hx₂e; dsimp only [off1] at hval; omega
          · have hval : off1 + q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1 =
                off1 + q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1 := congrArg (Fin.val (n := r)) hq₂e
            have hM : 0 < p ^ 2 + p + 1 := by omega
            have hdiv1 : (q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1) / (p ^ 2 + p + 1) = q₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (ePt pt₁).2, zero_add]
            have hdiv2 : (q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1) / (p ^ 2 + p + 1) = q₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (ePt pt₂).2, zero_add]
            have hqe : q₂ = q₁ := Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega)
            subst hqe
            have hpte : pt₂ = pt₁ := ePt.injective (Fin.ext (by omega))
            exact Or.inr (Or.inl ⟨q₂, pt₁, ⟨hpt₁, hpte ▸ hpt₂⟩, rfl⟩)
          · have hval := congrArg (Fin.val (n := r)) hbc₂; dsimp only [off2, off1] at hval
            have h1 : q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1 < (q₁.1 + 1) * (p ^ 2 + p + 1) := by
              rw [Nat.add_mul, one_mul]; omega
            have h2 : (q₁.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ q₁.2
            omega
          · have hval := congrArg (Fin.val (n := r)) hc₂; dsimp only [off3, off2, off1] at hval
            have h1 : q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1 < (q₁.1 + 1) * (p ^ 2 + p + 1) := by
              rw [Nat.add_mul, one_mul]; omega
            have h2 : (q₁.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ q₁.2
            omega
          · have hval := congrArg (Fin.val (n := r)) hx₂e; dsimp only [off2, off1] at hval; omega
          · have hval := congrArg (Fin.val (n := r)) hq₂e; dsimp only [off2, off1] at hval
            have h1 : q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1 < (q₂.1 + 1) * (p ^ 2 + p + 1) := by
              rw [Nat.add_mul, one_mul]; omega
            have h2 : (q₂.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ q₂.2
            omega
          · have hval : off2 + b₂.1 * p + c₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hbc₂
            have hdiv1 : (b₁.1 * p + c₁.1) / p = b₁.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₁.2, zero_add]
            have hdiv2 : (b₂.1 * p + c₂.1) / p = b₂.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₂.2, zero_add]
            have hbe : b₂ = b₁ := Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega)
            exact Or.inr (Or.inr (Or.inl ⟨b₁, ⟨hb₁, hbe ▸ hb₂⟩, c₁, rfl⟩))
          · have hval := congrArg (Fin.val (n := r)) hc₂; dsimp only [off3, off2] at hval
            have h1 : b₁.1 * p + c₁.1 < (b₁.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
            have h2 : (b₁.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b₁.2
            omega
          · have hval := congrArg (Fin.val (n := r)) hx₂e; dsimp only [off3, off2, off1] at hval; omega
          · have hval := congrArg (Fin.val (n := r)) hq₂e; dsimp only [off3, off2, off1] at hval
            have h1 : q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1 < (q₂.1 + 1) * (p ^ 2 + p + 1) := by
              rw [Nat.add_mul, one_mul]; omega
            have h2 : (q₂.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ q₂.2
            omega
          · have hval := congrArg (Fin.val (n := r)) hbc₂; dsimp only [off3, off2] at hval
            have h1 : b₂.1 * p + c₂.1 < (b₂.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
            have h2 : (b₂.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b₂.2
            omega
          · exact Or.inr (Or.inr (Or.inr ⟨c₁, rfl⟩))
        · rintro (⟨x, ⟨hx₁, hx₂⟩, rfl⟩ | ⟨q, pt, ⟨hpt₁, hpt₂⟩, rfl⟩ | ⟨b, ⟨hb₁, hb₂⟩, c, rfl⟩ | ⟨c, rfl⟩)
          · exact ⟨Or.inl ⟨x, hx₁, rfl⟩, Or.inl ⟨x, hx₂, rfl⟩⟩
          · exact ⟨Or.inr (Or.inl ⟨q, pt, hpt₁, rfl⟩), Or.inr (Or.inl ⟨q, pt, hpt₂, rfl⟩)⟩
          · exact ⟨Or.inr (Or.inr (Or.inl ⟨b, hb₁, c, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨b, hb₂, c, rfl⟩))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨c, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨c, rfl⟩))⟩
      rw [heq]
      -- Compute cardinalities of the 4 pairwise disjoint pieces
      have hc1 : I_free.card = (A₁.1 ∩ A₂.1).card :=
        Finset.card_image_of_injective _ (fun x₁ x₂ h => Fin.ext (congrArg (Fin.val (n := r)) h))
      have hc2 : I_plane.card = ∑ q : Fin t, if L₁ q = L₂ q then p + 1 else 1 := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => ePt.injective (Fin.ext (by
            have := congrArg (Fin.val (n := r)) h; simp at this; omega)))]
          by_cases hL : L₁ q = L₂ q
          · rw [hL, Finset.inter_self, P.line_card, if_pos rfl]
          · rw [P.line_inter _ _ hL, if_neg hL]
        · intro q₁ _ q₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨pt₁, -, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨pt₂, -, hpt2⟩ := Finset.mem_image.mp hz2
          have hval : off1 + q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1 =
              off1 + q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1 := congrArg (Fin.val (n := r)) hpt2
          have hM : 0 < p ^ 2 + p + 1 := by omega
          have hdiv1 : (q₁.1 * (p ^ 2 + p + 1) + (ePt pt₁).1) / (p ^ 2 + p + 1) = q₁.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (ePt pt₁).2, zero_add]
          have hdiv2 : (q₂.1 * (p ^ 2 + p + 1) + (ePt pt₂).1) / (p ^ 2 + p + 1) = q₂.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (ePt pt₂).2, zero_add]
          exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega))
      have hc3 : I_blk.card = p * (B₁.1 ∩ B₂.1).card := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ b ∈ B₁.1 ∩ B₂.1, (Finset.univ.image fun c : Fin p =>
              (⟨off2 + b.1 * p + c.1, by
                have h1' : b.1 * p + c.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
                have h2' : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
                omega⟩ : Fin r)).card = p := fun b _ => by
            rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
              Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
          have hval : off2 + b₂.1 * p + c₂.1 = off2 + b₁.1 * p + c₁.1 := congrArg (Fin.val (n := r)) hc2
          have hdiv1 : (b₁.1 * p + c₁.1) / p = b₁.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₁.2, zero_add]
          have hdiv2 : (b₂.1 * p + c₂.1) / p = b₂.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt c₂.2, zero_add]
          exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2]; congr 1; omega))
      have hc4 : I_core.card = s := by
        rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by have := congrArg (Fin.val (n := r)) h; simp at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      have hdisj_bc : Disjoint I_blk I_core := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨b, -, hzb⟩ := Finset.mem_biUnion.mp hz1
        obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hzb
        obtain ⟨c₂, -, hc2⟩ := Finset.mem_image.mp hz2
        have hval := congrArg (Fin.val (n := r)) hc2; dsimp only [off3, off2] at hval
        have h1 : b.1 * p + c₁.1 < (b.1 + 1) * p := by rw [Nat.add_mul, one_mul]; omega
        have h2 : (b.1 + 1) * p ≤ p * d := by rw [mul_comm p d]; exact Nat.mul_le_mul_right p b.2
        omega
      have hdisj_pbc : Disjoint I_plane (I_blk ∪ I_core) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨q, -, hzq⟩ := Finset.mem_biUnion.mp hz1
        obtain ⟨pt, -, rfl⟩ := Finset.mem_image.mp hzq
        have h1 : q.1 * (p ^ 2 + p + 1) + (ePt pt).1 < (q.1 + 1) * (p ^ 2 + p + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have h2 : (q.1 + 1) * (p ^ 2 + p + 1) ≤ t * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ q.2
        rcases Finset.mem_union.mp hz2 with hzb | hzc
        · obtain ⟨b, -, hzb'⟩ := Finset.mem_biUnion.mp hzb
          obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzb'
          have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off2, off1] at hval; omega
        · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzc
          have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off3, off2, off1] at hval; omega
      have hdisj_f : Disjoint I_free (I_plane ∪ (I_blk ∪ I_core)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz1
        rcases Finset.mem_union.mp hz2 with hzp | hzbc
        · obtain ⟨q, -, hzq⟩ := Finset.mem_biUnion.mp hzp
          obtain ⟨pt, -, hpt⟩ := Finset.mem_image.mp hzq
          have hval := congrArg (Fin.val (n := r)) hpt; dsimp only [off1] at hval; omega
        · rcases Finset.mem_union.mp hzbc with hzb | hzc
          · obtain ⟨b, -, hzb'⟩ := Finset.mem_biUnion.mp hzb
            obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzb'
            have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off2, off1] at hval; omega
          · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hzc
            have hval := congrArg (Fin.val (n := r)) hc; dsimp only [off3, off2, off1] at hval; omega
      rw [Finset.card_union_of_disjoint hdisj_f, Finset.card_union_of_disjoint hdisj_pbc,
        Finset.card_union_of_disjoint hdisj_bc, hc1, hc2, hc3, hc4]; ring
    -- Injectivity of mkVert follows immediately from hmk_inter = k iff A₁ = A₂, L₁ = L₂, B₁ = B₂!
    have hmk_inj : Function.Injective (fun p : { A : Finset (Fin (a + u)) // A.card = a } ×
        ((Fin t → P.Line) × { B : Finset (Fin d) // B.card = j }) => mkVert p.1 p.2) := by
      rintro ⟨A₁, L₁, B₁⟩ ⟨A₂, L₂, B₂⟩ h
      dsimp only at h
      have hinter_k : ((mkVert A₁ (L₁, B₁)).1 ∩ (mkVert A₂ (L₂, B₂)).1).card = k := by
        rw [h, Finset.inter_self, (mkVert A₂ (L₂, B₂)).2]
      rw [hmk_inter] at hinter_k
      have hA_le : (A₁.1 ∩ A₂.1).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans A₁.2.le
      have hB_le : (B₁.1 ∩ B₂.1).card ≤ j := (Finset.card_le_card Finset.inter_subset_left).trans B₁.2.le
      have hBp_le : p * (B₁.1 ∩ B₂.1).card ≤ p * j := Nat.mul_le_mul_left p hB_le
      have hL_le : (∑ q : Fin t, if L₁ q = L₂ q then p + 1 else 1) ≤ t * (p + 1) := by
        calc ∑ q : Fin t, (if L₁ q = L₂ q then p + 1 else 1)
            ≤ ∑ _q : Fin t, (p + 1) := Finset.sum_le_sum fun q _ => by split_ifs <;> omega
          _ = t * (p + 1) := by simp
      have hA_eq_c : (A₁.1 ∩ A₂.1).card = a := by omega
      have hB_eq_c : (B₁.1 ∩ B₂.1).card = j := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by omega)
      have hL_eq_c : (∑ q : Fin t, if L₁ q = L₂ q then p + 1 else 1) = t * (p + 1) := by omega
      have hA : A₁ = A₂ := by
        have hsub : A₁.1 = A₁.1 ∩ A₂.1 := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hA_eq_c, A₁.2])).symm
        exact Subtype.ext (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right) (by rw [A₁.2, A₂.2]))
      have hB : B₁ = B₂ := by
        have hsub : B₁.1 = B₁.1 ∩ B₂.1 := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hB_eq_c, B₁.2])).symm
        exact Subtype.ext (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right) (by rw [B₁.2, B₂.2]))
      have hL : L₁ = L₂ := by
        ext q
        by_contra hne
        have hlt : (∑ q' : Fin t, if L₁ q' = L₂ q' then p + 1 else 1) < ∑ _q' : Fin t, (p + 1) :=
          Finset.sum_lt_sum (fun q' _ => by split_ifs <;> omega) ⟨q, Finset.mem_univ q, by simp [hne]; omega⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
        omega
      rw [hA, hL, hB]
    -- Adjacency characterization: distinct mkVert A₁ LB₁ and mkVert A₂ LB₂ are adjacent iff A₁ = A₂!
    have hmk_adj : ∀ A₁ A₂ LB₁ LB₂, (A₁, LB₁) ≠ (A₂, LB₂) →
        ((modIntGraph r k p).Adj (mkVert A₁ LB₁) (mkVert A₂ LB₂) ↔ A₁ = A₂) := by
      intro A₁ A₂ ⟨L₁, B₁⟩ ⟨L₂, B₂⟩ hne
      have hne_v : mkVert A₁ (L₁, B₁) ≠ mkVert A₂ (L₂, B₂) := fun h => hne (hmk_inj h)
      simp only [modIntGraph, johnsonGraph, modDistSet, Finset.mem_filter, Finset.mem_Icc, hmk_inter]
      -- Note: t*(p+1) - ∑ q, (if L₁ q = L₂ q then p+1 else 1) = p * #{q | L₁ q ≠ L₂ q}!
      let diffL := (Finset.univ.filter (fun q : Fin t => L₁ q ≠ L₂ q)).card
      have hL_diff : (∑ q : Fin t, if L₁ q = L₂ q then p + 1 else 1) + p * diffL = t * (p + 1) := by
        have h1 : ∀ q : Fin t, (if L₁ q = L₂ q then p + 1 else 1) + (if L₁ q ≠ L₂ q then p else 0) = p + 1 := by
          intro q; by_cases h : L₁ q = L₂ q <;> simp [h]; ring
        have h2 : ∑ q : Fin t, ((if L₁ q = L₂ q then p + 1 else 1) + (if L₁ q ≠ L₂ q then p else 0)) = t * (p + 1) := by
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [Finset.sum_add_distrib] at h2
        have h3 : ∑ q : Fin t, (if L₁ q ≠ L₂ q then p else 0) = p * diffL := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      have hdiff : k - ((A₁.1 ∩ A₂.1).card + (∑ q : Fin t, if L₁ q = L₂ q then p + 1 else 1) +
            p * (B₁.1 ∩ B₂.1).card + s) =
          (a - (A₁.1 ∩ A₂.1).card) + p * (diffL + (j - (B₁.1 ∩ B₂.1).card)) := by
        have h1 : (A₁.1 ∩ A₂.1).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans A₁.2.le
        have h2 : (B₁.1 ∩ B₂.1).card ≤ j := (Finset.card_le_card Finset.inter_subset_left).trans B₁.2.le
        have h3 : p * (B₁.1 ∩ B₂.1).card + p * (j - (B₁.1 ∩ B₂.1).card) = p * j := by
          rw [← Nat.mul_add, Nat.add_sub_of_le h2]
        have h4 : p * (diffL + (j - (B₁.1 ∩ B₂.1).card)) = p * diffL + p * (j - (B₁.1 ∩ B₂.1).card) := by ring
        omega
      rw [hdiff]
      constructor
      · rintro ⟨-, -, hdvd⟩
        have h1 : p ∣ (a - (A₁.1 ∩ A₂.1).card) := (Nat.dvd_add_left (dvd_mul_right p _)).mp hdvd
        have h2 : a - (A₁.1 ∩ A₂.1).card < p := by omega
        have h3 : a - (A₁.1 ∩ A₂.1).card = 0 := Nat.eq_zero_of_dvd_of_lt h1 h2
        have h4 : (A₁.1 ∩ A₂.1).card = a := by
          have : (A₁.1 ∩ A₂.1).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans A₁.2.le; omega
        have hsub : A₁.1 = A₁.1 ∩ A₂.1 := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4, A₁.2])).symm
        exact Subtype.ext (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right) (by rw [A₁.2, A₂.2]))
      · rintro rfl
        have hA_self : (A₁.1 ∩ A₁.1).card = a := by rw [Finset.inter_self, A₁.2]
        rw [hA_self, Nat.sub_self, zero_add]
        have hpos_sum : 1 ≤ diffL + (j - (B₁.1 ∩ B₂.1).card) := by
          by_contra hc; push_neg at hc
          have hd0 : diffL = 0 := by omega
          have hj0 : j - (B₁.1 ∩ B₂.1).card = 0 := by omega
          have hL : L₁ = L₂ := by
            ext q; by_contra hq
            have : q ∈ Finset.univ.filter (fun q : Fin t => L₁ q ≠ L₂ q) := by simp [hq]
            have : 0 < diffL := Finset.card_pos.mpr ⟨q, this⟩
            omega
          have hB_eq : (B₁.1 ∩ B₂.1).card = j :=
            le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans B₁.2.le) (by omega)
          have hsub : B₁.1 = B₁.1 ∩ B₂.1 := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hB_eq, B₁.2])).symm
          have hB : B₁ = B₂ := Subtype.ext (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right) (by rw [B₁.2, B₂.2]))
          exact hne (by rw [hL, hB])
        refine ⟨hne_v, ⟨⟨Nat.mul_pos (by omega) hpos_sum, ?_⟩, dvd_mul_right p _⟩⟩
        have hle1 : p * diffL ≤ t * (p + 1) := by omega
        have hle2 : p * (j - (B₁.1 ∩ B₂.1).card) ≤ p * j := Nat.mul_le_mul_left p (Nat.sub_le _ _)
        have hmul_add : p * (diffL + (j - (B₁.1 ∩ B₂.1).card)) = p * diffL + p * (j - (B₁.1 ∩ B₂.1).card) := by ring
        omega
    have hUnion : ContainsEqualCliqueUnion (modIntGraph r k p) (Nat.choose (a + u) a)
        ((p ^ 2 + p + 1) ^ t * Nat.choose d j) := by
      refine containsEqualCliqueUnion_of_indexed _ _ _ (fun x => mkVert x.1 x.2) hmk_inj
        (fun x y h => hmk_adj x.1 y.1 x.2 y.2 h) (card_johnsonVertex (a + u) a) ?_
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, P.card_line, card_johnsonVertex d j]
    refine ⟨hUnion, ?_⟩
    -- Average over ground-set permutations and their surviving clique fibers.
    let Fam : Finset (JohnsonVertex r k) :=
      (Finset.univ : Finset ({ A : Finset (Fin (a + u)) // A.card = a } ×
        ((Fin t → P.Line) × { B : Finset (Fin d) // B.card = j }))).image (fun p => mkVert p.1 p.2)
    have hFam_card : Fam.card = Nat.choose (a + u) a * ((p ^ 2 + p + 1) ^ t * Nat.choose d j) := by
      rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, P.card_line,
        card_johnsonVertex (a + u) a, card_johnsonVertex d j]
    obtain ⟨σ, hσ⟩ := exists_perm_inter_card_ge Fam W
    rw [hFam_card] at hσ
    let act : JohnsonVertex r k → JohnsonVertex r k := fun U => ⟨U.1.map σ.toEmbedding, by simp [U.2]⟩
    have hact_adj : ∀ U V, (modIntGraph r k p).Adj (act U) (act V) ↔ (modIntGraph r k p).Adj U V := by
      intro U V
      have hcard : ((act U).1 ∩ (act V).1).card = (U.1 ∩ V.1).card := by
        have : (U.1 ∩ V.1).map σ.toEmbedding = (act U).1 ∩ (act V).1 := by
          ext x; simp [act, Finset.mem_inter, Finset.mem_map]
        rw [← this, Finset.card_map]
      have hne_iff : act U ≠ act V ↔ U ≠ V := by
        constructor
        · intro h h'; exact h (by rw [h'])
        · intro h h'; apply h; apply Subtype.ext
          have hset := congrArg Subtype.val h'
          ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
      simp [modIntGraph, johnsonGraph, hcard, hne_iff]
    let S_hit := (Finset.univ : Finset ({ A : Finset (Fin (a + u)) // A.card = a } ×
        ((Fin t → P.Line) × { B : Finset (Fin d) // B.card = j }))).filter (fun p => act (mkVert p.1 p.2) ∈ W)
    have hShit_card : S_hit.card = (Fam.image act ∩ W).card := by
      refine Finset.card_bij (fun p _ => act (mkVert p.1 p.2)) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)),
          (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h
        apply hmk_inj; apply Subtype.ext
        have hset := congrArg Subtype.val h
        ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
      · intro v hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu'
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv2⟩, rfl⟩
    let nonEmptyA := S_hit.image Prod.fst
    let fiber := fun A => S_hit.filter (fun p => p.1 = A)
    have hS_hit_sum : S_hit.card = ∑ A ∈ nonEmptyA, (fiber A).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S_hit) (t := nonEmptyA)
        (fun p hp => Finset.mem_image_of_mem _ hp)
    have halpha_ge : nonEmptyA.card ≤ indepNumber (inducedSubgraph (modIntGraph r k p) W) := by
      have hex : ∀ A ∈ nonEmptyA, ∃ p ∈ S_hit, p.1 = A := fun A hA => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA; exact ⟨p, hp, rfl⟩
      let pick : { A // A ∈ nonEmptyA } → { v : JohnsonVertex r k // v ∈ W } := fun ⟨A, hA⟩ =>
        let p := (hex A hA).choose
        ⟨act (mkVert p.1 p.2), (Finset.mem_filter.mp (hex A hA).choose_spec.1).2⟩
      have hpick_inj : Function.Injective pick := by
        rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ h
        have hv : act (mkVert (hex A₁ hA₁).choose.1 (hex A₁ hA₁).choose.2) =
            act (mkVert (hex A₂ hA₂).choose.1 (hex A₂ hA₂).choose.2) := congrArg Subtype.val h
        have hp_eq : (hex A₁ hA₁).choose = (hex A₂ hA₂).choose := by
          apply hmk_inj; apply Subtype.ext
          have hset : (act (mkVert (hex A₁ hA₁).choose.1 (hex A₁ hA₁).choose.2)).1 =
              (act (mkVert (hex A₂ hA₂).choose.1 (hex A₂ hA₂).choose.2)).1 := congrArg Subtype.val hv
          ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
        have hA_eq : A₁ = A₂ := by
          rw [← (hex A₁ hA₁).choose_spec.2, hp_eq, (hex A₂ hA₂).choose_spec.2]
        exact Subtype.ext hA_eq
      have hpick_indep : IsIndepSet (inducedSubgraph (modIntGraph r k p) W) (Finset.univ.image pick) := by
        intro x hx y hy hadj
        obtain ⟨⟨A₁, hA₁⟩, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨A₂, hA₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
        change (modIntGraph r k p).Adj _ _ at hadj
        rw [hact_adj] at hadj
        have hne : (hex A₁ hA₁).choose ≠ (hex A₂ hA₂).choose := fun h => by
          rw [h] at hadj; exact (modIntGraph r k p).loopless.irrefl _ hadj
        have hA_eq : (hex A₁ hA₁).choose.1 = (hex A₂ hA₂).choose.1 := (hmk_adj _ _ _ _ hne).mp hadj
        have hA12 : A₁ = A₂ := by rw [← (hex A₁ hA₁).choose_spec.2, hA_eq, (hex A₂ hA₂).choose_spec.2]
        subst hA12; exact hne rfl
      have hcard : (Finset.univ.image pick).card = nonEmptyA.card := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
      rw [← hcard]; exact card_le_indepNumber hpick_indep
    have hclique_ge : ∀ A ∈ nonEmptyA, (fiber A).card ≤ indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ := by
      intro A _
      let embF : { p // p ∈ fiber A } → { v : JohnsonVertex r k // v ∈ W } := fun ⟨p, hp⟩ =>
        ⟨act (mkVert p.1 p.2), (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
      have hemb_inj : Function.Injective embF := by
        rintro ⟨p₁, _⟩ ⟨p₂, _⟩ h
        have hv : act (mkVert p₁.1 p₁.2) = act (mkVert p₂.1 p₂.2) := congrArg Subtype.val h
        apply Subtype.ext; apply hmk_inj; apply Subtype.ext
        have hset : (act (mkVert p₁.1 p₁.2)).1 = (act (mkVert p₂.1 p₂.2)).1 := congrArg Subtype.val hv
        ext x; have := Finset.ext_iff.mp hset (σ x); simpa [act] using this
      have hindep : IsIndepSet (inducedSubgraph (modIntGraph r k p) W)ᶜ (Finset.univ.image embF) := by
        intro x hx y hy hadj
        obtain ⟨⟨p₁, hp₁⟩, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨p₂, hp₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
        simp only [SimpleGraph.compl_adj] at hadj
        have hne : p₁ ≠ p₂ := fun h => hadj.1 (by subst h; rfl)
        have hAeq : p₁.1 = p₂.1 := by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
        exact hadj.2 ((hact_adj _ _).mpr ((hmk_adj _ _ _ _ hne).mpr hAeq))
      have hcard : (Finset.univ.image embF).card = (fiber A).card := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]
      rw [← hcard]; exact card_le_indepNumber hindep
    have hprod_nat : S_hit.card ≤
        indepNumber (inducedSubgraph (modIntGraph r k p) W) *
        indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ := by
      calc S_hit.card = ∑ A ∈ nonEmptyA, (fiber A).card := hS_hit_sum
        _ ≤ ∑ _A ∈ nonEmptyA, indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ :=
            Finset.sum_le_sum hclique_ge
        _ = nonEmptyA.card * indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ halpha_ge
    rw [hShit_card] at hprod_nat
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hnat_comb : Nat.choose (a + u) a * ((p ^ 2 + p + 1) ^ t * Nat.choose d j) * W.card ≤
        indepNumber (inducedSubgraph (modIntGraph r k p) W) *
        indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ * N :=
      hσ.trans (Nat.mul_le_mul_right N hprod_nat)
    have hR : ((W.card : ℝ) * (Nat.choose (a + u) a : ℝ) * ((p ^ 2 + p + 1 : ℕ) : ℝ) ^ t * (Nat.choose d j : ℝ)) ≤
        (indepNumber (inducedSubgraph (modIntGraph r k p) W) : ℝ) *
        (indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ : ℝ) * (N : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hnat_comb
      push_cast at this ⊢; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    exact hR


/-- The density conclusion of the clique-union witness. -/
theorem projective_clique_union_deletion
    (r k p u t : ℕ) (hp : 2 ≤ p) (hpk : p ≤ k) (hr : 2 * k ≤ r)
    (hk_alloc : (p - 1) + t * (p + 1) ≤ k)
    (hr_alloc : u + t * p ^ 2 ≤ r - k)
    (hplane : 0 < t → Nonempty (ProjectivePlane p))
    (W : Finset (JohnsonVertex r k)) (hW : W.Nonempty) :
    let a := p - 1
    let j := (k - a - t * (p + 1)) / p
    let d := j + (r - k - u - t * p ^ 2) / p
    let N := Nat.choose r k
    ((W.card : ℝ) / (N : ℝ)) *
        (Nat.choose (a + u) a : ℝ) * ((p ^ 2 + p + 1 : ℕ) : ℝ) ^ t * (Nat.choose d j : ℝ) ≤
      (indepNumber (inducedSubgraph (modIntGraph r k p) W) : ℝ) *
        (indepNumber (inducedSubgraph (modIntGraph r k p) W)ᶜ : ℝ) :=
  (projective_clique_union_deletion_complete r k p u t hp hpk hr hk_alloc hr_alloc hplane W hW).2

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct
