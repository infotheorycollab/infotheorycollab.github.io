import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.QuadricHull
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-!
# Lemma 1: Secant-Avoidance Projection Lemma (Unconditional)

Over any field `F` of arbitrary characteristic, if `T ∪ {Q}` is a `(b + 1)`-arc in `PG(r - 1, F)`
with `T ⊆ R_{r-1}(F)` of size `b ≥ r - 2` (`r ≥ 4`) and `Q ∉ R_{r-1}`, then there exists an
`(r - 4)`-element subset `S ⊆ T` such that linear projection from `⟨S⟩` maps `T \ S` to a
`(b - r + 4)`-subset of `R_3(F)` and `Q` to an off-curve point `Q' ∉ R_3` forming an arc in `PG(3, F)`.
-/

open Polynomial
open scoped BigOperators

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

/-- Standard affine/infinity parametrization of the split rational normal curve `R_{r-1} ⊂ PG(r-1, F)`. -/
def rncPoint (F : Type*) [Field F] (r : ℕ) : Option F → (Fin r → F)
  | some t => fun i => t ^ (i : ℕ)
  | none => fun i => if (i : ℕ) + 1 = r then 1 else 0

/-- Every parameterized point of `R_d` lies on the affine cone `rationalNormalCone d`. -/
theorem rncPoint_mem_rationalNormalCone {F : Type*} [Field F] (d : ℕ) (x : Option F) :
    rncPoint F (d + 1) x ∈ rationalNormalCone d := by
  cases x with
  | some t =>
    left
    exact ⟨1, t, fun i => by simp [rncPoint]⟩
  | none =>
    right
    intro i hi
    simp only [rncPoint]
    rw [if_neg (by omega)]

/-- For `r ≥ 2`, the parametrization `Option F → (Fin r → F)` is injective. -/
theorem rncPoint_injective {F : Type*} [Field F] {r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (rncPoint F r) := by
  intro x y hxy
  cases x with
  | some t₁ =>
    cases y with
    | some t₂ =>
      have h1 := congrFun hxy ⟨1, by omega⟩
      simp [rncPoint] at h1
      exact congrArg some h1
    | none =>
      have h0 := congrFun hxy ⟨0, by omega⟩
      simp [rncPoint, show (0 : ℕ) + 1 ≠ r by omega] at h0
  | none =>
    cases y with
    | some t₂ =>
      have h0 := congrFun hxy ⟨0, by omega⟩
      simp [rncPoint, show (0 : ℕ) + 1 ≠ r by omega] at h0
    | none => rfl

/-- A finite set of vector representatives in `F^r` forms an arc in `PG(r-1, F)` if every
subset of size at most `r` is linearly independent over `F`. -/
def IsArc (F : Type*) [Field F] {r : ℕ} (S : Finset (Fin r → F)) : Prop :=
  ∀ U : Finset (Fin r → F), U ⊆ S → U.card ≤ r →
    LinearIndependent F (fun x : U => (x : Fin r → F))

/-- Explicit linear projection `π_P : F^{r+1} → F^r` from `P ∈ R_r(F)` mapping `R_r \ {P}` onto `R_{r-1}`. -/
def projFromPoint (F : Type*) [Field F] {r : ℕ} : Option F → ((Fin (r + 1) → F) →ₗ[F] (Fin r → F))
  | none =>
    { toFun := fun v i => v i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | some t₀ =>
    { toFun := fun v i => v i.succ - t₀ * v i.castSucc
      map_add' := fun u v => by funext i; simp; ring
      map_smul' := fun c v => by funext i; simp; ring }

/-- The kernel of `projFromPoint F P` is precisely the line spanned by `rncPoint F (r + 1) P`. -/
theorem mem_ker_projFromPoint_iff {F : Type*} [Field F] {r : ℕ} (P : Option F)
    (v : Fin (r + 1) → F) :
    v ∈ (projFromPoint F P).ker ↔ ∃ c : F, v = c • rncPoint F (r + 1) P := by
  cases P with
  | none =>
    constructor
    · intro hv
      refine ⟨v (Fin.last r), ?_⟩
      funext i
      by_cases hi : (i : ℕ) = r
      · have hi' : i = Fin.last r := Fin.ext hi
        subst hi'
        simp [rncPoint]
      · have hlt : (i : ℕ) < r := by omega
        have h0 := congrFun (LinearMap.mem_ker.mp hv) ⟨i, hlt⟩
        simp [projFromPoint, Fin.castSucc] at h0
        simp only [rncPoint, Pi.smul_apply, smul_eq_mul]
        rw [if_neg (by omega), mul_zero, h0]
    · rintro ⟨c, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      simp only [projFromPoint, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        rncPoint, Fin.val_castSucc, Pi.zero_apply]
      rw [ite_eq_right (fun h => by have := i.isLt; omega), mul_zero]
  | some t₀ =>
    constructor
    · intro hv
      refine ⟨v 0, ?_⟩
      have hstep (m : ℕ) (hm : m < r + 1) : v ⟨m, hm⟩ = v 0 * t₀ ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          have h0 := congrFun (LinearMap.mem_ker.mp hv) ⟨m, by omega⟩
          simp [projFromPoint] at h0
          have heq : v ⟨m + 1, hm⟩ = t₀ * v ⟨m, by omega⟩ := sub_eq_zero.mp h0
          rw [heq, ih (by omega), pow_succ]
          ring
      funext i
      simpa [rncPoint] using hstep i i.isLt
    · rintro ⟨c, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      simp only [projFromPoint, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        rncPoint, Fin.val_succ, Fin.val_castSucc, pow_succ, Pi.zero_apply]
      ring

/-- Action of `projFromPoint F P` on `rncPoint F (r + 1) x` for `x ≠ P`. -/
theorem projFromPoint_rncPoint_eq_smul {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    {P x : Option F} (hPx : x ≠ P) :
    ∃ α : F, α ≠ 0 ∧ projFromPoint F P (rncPoint F (r + 1) x) = α • rncPoint F r x := by
  cases P with
  | none =>
    cases x with
    | none => exact (hPx rfl).elim
    | some t =>
      refine ⟨1, one_ne_zero, ?_⟩
      funext i
      simp [projFromPoint, rncPoint]
  | some t₀ =>
    cases x with
    | none =>
      refine ⟨1, one_ne_zero, ?_⟩
      funext i
      simp only [projFromPoint, LinearMap.coe_mk, AddHom.coe_mk, rncPoint, one_smul]
      by_cases hi : (i : ℕ) + 1 = r
      · simp [Fin.val_succ, Fin.val_castSucc, hi]
      · simp only [Fin.val_succ, Fin.val_castSucc]
        rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by have := i.isLt; omega),
          ite_eq_right hi]
        ring
    | some t =>
      have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr (fun h => hPx (congrArg some h))
      refine ⟨t - t₀, hne, ?_⟩
      funext i
      simp [projFromPoint, rncPoint, pow_succ]
      ring

/-- Projecting an arc `T ∪ {Q}` from a curve point `P ∈ T` produces an arc `(T \ {P})' ∪ {π_P(Q)}`. -/
theorem projFromPoint_preserves_arc {F : Type*} [Field F] [DecidableEq F] {r : ℕ} (hr : 2 ≤ r)
    (T : Finset (Option F)) {P : Option F} (hP : P ∈ T)
    {Q : Fin (r + 1) → F} (hQ : Q ∉ rationalNormalCone r)
    (harc : IsArc F (T.image (rncPoint F (r + 1)) ∪ {Q})) :
    IsArc F ((T.erase P).image (rncPoint F r) ∪ {projFromPoint F P Q}) := by
  classical
  intro U hU hUcard
  -- For each u ∈ U, pick a preimage lift(u) ∈ T.image (rncPoint F (r+1)) ∪ {Q}
  -- distinct from rncPoint F (r+1) P with projFromPoint F P (lift u) = α u • u, α u ≠ 0.
  have hpre : ∀ u ∈ U, ∃ w : Fin (r + 1) → F, ∃ α : F,
      w ∈ T.image (rncPoint F (r + 1)) ∪ {Q} ∧
      w ≠ rncPoint F (r + 1) P ∧
      α ≠ 0 ∧
      projFromPoint F P w = α • u := by
    intro u hu
    rcases Finset.mem_union.mp (hU hu) with huT | huQ
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp huT
      have hxP : x ≠ P := (Finset.mem_erase.mp hx).1
      have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
      obtain ⟨α, hα, hproj⟩ := projFromPoint_rncPoint_eq_smul (F := F) (r := r) (by omega) hxP
      refine ⟨rncPoint F (r + 1) x, α,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxT, rfl⟩),
        fun h => hxP (rncPoint_injective (r := r + 1) (by omega) h), hα, hproj⟩
    · rw [Finset.mem_singleton] at huQ
      subst huQ
      refine ⟨Q, 1, Finset.mem_union_right _ (Finset.mem_singleton_self Q),
        fun h => hQ (h ▸ rncPoint_mem_rationalNormalCone r P), one_ne_zero, by simp⟩
  -- Build the lift map on the subtype U
  choose lift α hmem hneP hα hproj using fun u : U => hpre u.1 u.2
  -- Show lift is injective on U: otherwise two distinct u₁, u₂ ∈ U have the same lift,
  -- giving α u₁ • u₁ = α u₂ • u₂, so u₁, u₂ are proportional; wait: we need α u₁ • u₁ ≠ α u₂ • u₂
  -- Actually, if lift u₁ = lift u₂, then α u₁ • u₁ = α u₂ • u₂.
  -- Since u₁ ≠ u₂, we only need that two distinct elements of U aren't proportional!
  -- Wait: if u₁ = c • u₂, could that happen?
  -- No! If u₁, u₂ ∈ (T.erase P).image (rncPoint F r) ∪ {π_P Q} and u₁ = c • u₂ with u₁ ≠ u₂:
  -- Actually, lift u₁ and lift u₂ are ONLY equal if lift u₁ = lift u₂, which means
  -- proj (lift u₁) = α u₁ • u₁ and proj (lift u₂) = α u₂ • u₂.
  -- Wait: if we just prove linear independence directly via Fintype.linearIndependent_iff:
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Consider v := ∑ u : U, (g u / α u) • lift u.
  -- Its projection is ∑ u : U, (g u / α u) • (α u • u.1) = ∑ u : U, g u • u.1 = 0.
  have hker : (∑ u : U, (g u / α u) • lift u) ∈ (projFromPoint F P).ker := by
    rw [LinearMap.mem_ker, map_sum]
    have hterm : ∀ u : U, projFromPoint F P ((g u / α u) • lift u) = g u • (u : Fin r → F) := by
      intro u
      rw [map_smul, hproj u, smul_smul, div_mul_cancel₀ _ (hα u)]
    simp_rw [hterm]
    exact hg
  obtain ⟨c, hc⟩ := (mem_ker_projFromPoint_iff P _).mp hker
  -- Now we have ∑ u : U, (g u / α u) • lift u - c • rncPoint F (r+1) P = 0.
  -- To apply harc, we need lift to be injective on U!
  have hlift_inj : Function.Injective lift := by
    intro u₁ u₂ heq
    -- Wait: if lift u₁ = lift u₂, then α u₁ • u₁.1 = α u₂ • u₂.1.
    -- Could two distinct elements of (T.erase P).image (rncPoint F r) ∪ {π_P Q} be nonzero scalar multiples?
    -- Case 1: both in (T.erase P).image (rncPoint F r). Two distinct rncPoints are NOT proportional (since r ≥ 2)!
    -- Case 2: one is rncPoint F r x and the other is π_P Q.
    -- If π_P Q = β • rncPoint F r x, then Q - (β / γ) • rncPoint F (r+1) x ∈ ker π_P = F ∙ rncPoint F (r+1) P,
    -- which gives a linear dependence among {Q, rncPoint (r+1) x, rncPoint (r+1) P} (size 3 ≤ r + 1), contradicting harc!
    by_contra hne
    have hsmul : α u₁ • (u₁ : Fin r → F) = α u₂ • (u₂ : Fin r → F) := by
      rw [← hproj u₁, ← hproj u₂, heq]
    have hu1_eq : (u₁ : Fin r → F) = (α u₂ / α u₁) • (u₂ : Fin r → F) := by
      rw [div_eq_inv_mul, mul_smul, ← hsmul, inv_smul_smul₀ (hα u₁)]
    have hne_val : (u₁ : Fin r → F) ≠ (u₂ : Fin r → F) := fun h => hne (Subtype.ext h)
    -- Show any two distinct elements of the projected set are not scalar multiples:
    have hnot_prop : ∀ a b : Fin r → F,
        a ∈ (T.erase P).image (rncPoint F r) ∪ {projFromPoint F P Q} →
        b ∈ (T.erase P).image (rncPoint F r) ∪ {projFromPoint F P Q} →
        a ≠ b → ∀ β : F, a ≠ β • b := by
      intro a b ha hb hab β hβ
      -- First check: if a = rncPoint F r x₁ and b = rncPoint F r x₂ with x₁ ≠ x₂
      rcases Finset.mem_union.mp ha with haT | haQ <;> rcases Finset.mem_union.mp hb with hbT | hbQ
      · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp haT
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hbT
        cases x₁ with
        | some t₁ =>
          cases x₂ with
          | some t₂ =>
            have h0 := congrFun hβ ⟨0, by omega⟩
            have h1 := congrFun hβ ⟨1, by omega⟩
            simp [rncPoint] at h0 h1
            subst h0
            simp at h1
            exact hab (by rw [h1])
          | none =>
            have h0 := congrFun hβ ⟨0, by omega⟩
            simp [rncPoint, show (0 : ℕ) + 1 ≠ r by omega] at h0
        | none =>
          cases x₂ with
          | some t₂ =>
            have h0 := congrFun hβ ⟨0, by omega⟩
            simp [rncPoint, show (0 : ℕ) + 1 ≠ r by omega] at h0
            have hlast := congrFun hβ ⟨r - 1, by omega⟩
            simp [rncPoint, show r - 1 + 1 = r by omega, h0.symm] at hlast
          | none => exact hab rfl
      · -- a = rncPoint F r x, b = projFromPoint F P Q
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp haT
        rw [Finset.mem_singleton] at hbQ; subst hbQ
        have hxP : x ≠ P := (Finset.mem_erase.mp hx).1
        have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
        obtain ⟨γ, hγ, hpx⟩ := projFromPoint_rncPoint_eq_smul (F := F) (r := r) (by omega) hxP
        have hker2 : (rncPoint F (r + 1) x - (γ * β) • Q) ∈ (projFromPoint F P).ker := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hpx, hβ, smul_smul]
          simp
        obtain ⟨δ, hδ⟩ := (mem_ker_projFromPoint_iff P _).mp hker2
        -- Now {rncPoint (r+1) x, Q, rncPoint (r+1) P} is a subset of the arc of size ≤ 3 ≤ r+1!
        let W : Finset (Fin (r + 1) → F) := {rncPoint F (r + 1) x, Q, rncPoint F (r + 1) P}
        have hWsub : W ⊆ T.image (rncPoint F (r + 1)) ∪ {Q} := by
          intro y hy
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxT, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨P, hP, rfl⟩)
        have hWcard : W.card ≤ r + 1 := by
          have : W.card ≤ 3 := Finset.card_le_three
          omega
        have hli := harc W hWsub hWcard
        have hxQ : rncPoint F (r + 1) x ≠ Q := fun h => hQ (h ▸ rncPoint_mem_rationalNormalCone r x)
        have hPQ : rncPoint F (r + 1) P ≠ Q := fun h => hQ (h ▸ rncPoint_mem_rationalNormalCone r P)
        have hxP' : rncPoint F (r + 1) x ≠ rncPoint F (r + 1) P :=
          fun h => hxP (rncPoint_injective (r := r + 1) (by omega) h)
        let f : W → F := fun w =>
          if w.1 = rncPoint F (r + 1) x then 1
          else if w.1 = Q then -(γ * β)
          else -δ
        have hsum : ∑ w : W, f w • (w : Fin (r + 1) → F) = 0 := by
          rw [Finset.univ_eq_attach]
          have hW_eq : W = insert (rncPoint F (r + 1) x) (insert Q {rncPoint F (r + 1) P}) := rfl
          have h1 : rncPoint F (r + 1) x ∉ insert Q ({rncPoint F (r + 1) P} : Finset _) := by
            simp [hxQ, hxP']
          have h2 : Q ∉ ({rncPoint F (r + 1) P} : Finset _) := by
            simp [Ne.symm hPQ]
          calc ∑ w ∈ W.attach, f w • (w : Fin (r + 1) → F)
              = ∑ w ∈ W, (if w = rncPoint F (r + 1) x then (1 : F)
                  else if w = Q then -(γ * β) else -δ) • w := by
                exact Finset.sum_attach W (fun w => (if w = rncPoint F (r + 1) x then (1 : F)
                  else if w = Q then -(γ * β) else -δ) • w)
            _ = (1 : F) • rncPoint F (r + 1) x +
                (-(γ * β)) • Q + (-δ) • rncPoint F (r + 1) P := by
                rw [hW_eq, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
                simp [Ne.symm hxQ, Ne.symm hxP', hPQ, add_assoc]
            _ = 0 := by
                have := sub_eq_zero.mpr hδ
                simpa [sub_eq_add_neg, add_assoc, neg_smul] using this
        have hf0 := Fintype.linearIndependent_iff.mp hli f hsum
          ⟨rncPoint F (r + 1) x, by simp [W]⟩
        simp [f] at hf0
      · -- a = projFromPoint F P Q, b = rncPoint F r x
        rw [Finset.mem_singleton] at haQ; subst haQ
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbT
        have hxP : x ≠ P := (Finset.mem_erase.mp hx).1
        have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
        obtain ⟨γ, hγ, hpx⟩ := projFromPoint_rncPoint_eq_smul (F := F) (r := r) (by omega) hxP
        have hker2 : (Q - (β / γ) • rncPoint F (r + 1) x) ∈ (projFromPoint F P).ker := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hpx, hβ, smul_smul, div_mul_cancel₀ _ hγ, sub_self]
        obtain ⟨δ, hδ⟩ := (mem_ker_projFromPoint_iff P _).mp hker2
        let W : Finset (Fin (r + 1) → F) := {Q, rncPoint F (r + 1) x, rncPoint F (r + 1) P}
        have hWsub : W ⊆ T.image (rncPoint F (r + 1)) ∪ {Q} := by
          intro y hy
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxT, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨P, hP, rfl⟩)
        have hWcard : W.card ≤ r + 1 := by
          have : W.card ≤ 3 := Finset.card_le_three
          omega
        have hli := harc W hWsub hWcard
        have hxQ : Q ≠ rncPoint F (r + 1) x := fun h => hQ (h ▸ rncPoint_mem_rationalNormalCone r x)
        have hPQ : Q ≠ rncPoint F (r + 1) P := fun h => hQ (h ▸ rncPoint_mem_rationalNormalCone r P)
        have hxP' : rncPoint F (r + 1) x ≠ rncPoint F (r + 1) P :=
          fun h => hxP (rncPoint_injective (r := r + 1) (by omega) h)
        let f : W → F := fun w =>
          if w.1 = Q then 1
          else if w.1 = rncPoint F (r + 1) x then -(β / γ)
          else -δ
        have hsum : ∑ w : W, f w • (w : Fin (r + 1) → F) = 0 := by
          rw [Finset.univ_eq_attach]
          have hW_eq : W = insert Q (insert (rncPoint F (r + 1) x) {rncPoint F (r + 1) P}) := rfl
          have h1 : Q ∉ insert (rncPoint F (r + 1) x) ({rncPoint F (r + 1) P} : Finset _) := by
            simp [hxQ, hPQ]
          have h2 : rncPoint F (r + 1) x ∉ ({rncPoint F (r + 1) P} : Finset _) := by
            simp [hxP']
          calc ∑ w ∈ W.attach, f w • (w : Fin (r + 1) → F)
              = ∑ w ∈ W, (if w = Q then (1 : F)
                  else if w = rncPoint F (r + 1) x then -(β / γ) else -δ) • w := by
                exact Finset.sum_attach W (fun w => (if w = Q then (1 : F)
                  else if w = rncPoint F (r + 1) x then -(β / γ) else -δ) • w)
            _ = (1 : F) • Q + (-(β / γ)) • rncPoint F (r + 1) x +
                (-δ) • rncPoint F (r + 1) P := by
                rw [hW_eq, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
                simp [Ne.symm hxQ, Ne.symm hPQ, Ne.symm hxP', add_assoc]
            _ = 0 := by
                have := sub_eq_zero.mpr hδ
                simpa [sub_eq_add_neg, add_assoc, neg_smul] using this
        have hf0 := Fintype.linearIndependent_iff.mp hli f hsum ⟨Q, by simp [W]⟩
        simp [f] at hf0
      · rw [Finset.mem_singleton] at haQ hbQ
        exact hab (haQ.trans hbQ.symm)
    exact hnot_prop u₁.1 u₂.1 (hU u₁.2) (hU u₂.2) hne_val (α u₂ / α u₁) hu1_eq
  -- Now apply harc to W := (Finset.univ.image lift) ∪ {rncPoint F (r+1) P}
  let W : Finset (Fin (r + 1) → F) := insert (rncPoint F (r + 1) P) (Finset.univ.image lift)
  have hWsub : W ⊆ T.image (rncPoint F (r + 1)) ∪ {Q} := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨P, hP, rfl⟩)
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy'
      exact hmem u
  have hWcard : W.card ≤ r + 1 := by
    calc W.card ≤ (Finset.univ.image lift).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset U).card + 1 := by gcongr; exact Finset.card_image_le
      _ = U.card + 1 := by simp
      _ ≤ r + 1 := by omega
  have hli := harc W hWsub hWcard
  have hPnotmem : rncPoint F (r + 1) P ∉ Finset.univ.image lift := by
    intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
    exact hneP u hu
  let f : W → F := fun w =>
    if h : ∃ u : U, lift u = w.1 then g (Classical.choose h) / α (Classical.choose h)
    else -c
  have hsum : ∑ w : W, f w • (w : Fin (r + 1) → F) = 0 := by
    rw [Finset.univ_eq_attach]
    have h1 : ∑ w ∈ W.attach, f w • (w : Fin (r + 1) → F) =
        ∑ w ∈ W, (if h : ∃ u : U, lift u = w then g (Classical.choose h) / α (Classical.choose h)
          else -c) • w := by
      rw [← Finset.sum_attach W]
    rw [h1, Finset.sum_insert hPnotmem]
    have hP_no : ¬ ∃ u : U, lift u = rncPoint F (r + 1) P := by
      rintro ⟨u, hu⟩; exact hneP u hu
    rw [dite_eq_right (fun h => (hP_no h).elim)]
    have h2 : ∑ w ∈ Finset.univ.image lift,
        (if h : ∃ u : U, lift u = w then g (Classical.choose h) / α (Classical.choose h)
          else -c) • w = ∑ u : U, (g u / α u) • lift u := by
      rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
      apply Finset.sum_congr rfl
      intro u _
      have hex : ∃ u' : U, lift u' = lift u := ⟨u, rfl⟩
      rw [dite_eq_left hex, hlift_inj (Classical.choose_spec hex)]
    rw [h2, hc, neg_smul, neg_add_cancel]
  intro u
  have huW : lift u ∈ W := Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift (Finset.mem_univ u))
  have hf0 := Fintype.linearIndependent_iff.mp hli f hsum ⟨lift u, huW⟩
  have hex : ∃ u' : U, lift u' = lift u := ⟨u, rfl⟩
  simp only [f, dite_eq_left hex] at hf0
  rw [hlift_inj (Classical.choose_spec hex)] at hf0
  exact (div_eq_zero_iff.mp hf0).resolve_right (hα u)

/-- A degree-`≤ 2` linear recurrence `(c₀, c₁, c₂)` annihilates `Q ∈ F^{d+2}`. -/
private def annihilates2 {F : Type*} [Field F] {d : ℕ} (c₀ c₁ c₂ : F) (Q : Fin (d + 2) → F) : Prop :=
  ∀ j : ℕ, (hj : j + 2 < d + 2) →
    c₀ * Q ⟨j, by omega⟩ + c₁ * Q ⟨j + 1, by omega⟩ + c₂ * Q ⟨j + 2, by omega⟩ = 0

/-- Evaluation of the homogeneous binary quadratic form `c₀ Y² + c₁ X Y + c₂ X²` on `Option F`. -/
private def evalBinaryQuad {F : Type*} [Field F] (c₀ c₁ c₂ : F) : Option F → F
  | some t => c₀ + c₁ * t + c₂ * t ^ 2
  | none => c₂

/-- If `projFromPoint F P Q` falls onto `R_d`, then `Q ∈ F^{d+2}` is annihilated by a nonzero
degree-`≤ 2` binary form vanishing at `P`. -/
private theorem annihilates2_of_proj_mem_cone {F : Type*} [Field F] {d : ℕ}
    (P : Option F) (Q : Fin (d + 2) → F)
    (hmem : projFromPoint F P Q ∈ rationalNormalCone d) :
    ∃ c₀ c₁ c₂ : F, (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      annihilates2 c₀ c₁ c₂ Q ∧ evalBinaryQuad c₀ c₁ c₂ P = 0 := by
  cases P with
  | none =>
    rcases hmem with ⟨a, s, ha⟩ | hinf
    · refine ⟨-s, 1, 0, Or.inr (Or.inl one_ne_zero), ?_, rfl⟩
      intro j hj
      have h1 : Q ⟨j, by omega⟩ = a * s ^ j := ha ⟨j, by omega⟩
      have h2 : Q ⟨j + 1, by omega⟩ = a * s ^ (j + 1) := ha ⟨j + 1, by omega⟩
      rw [h1, h2, pow_succ]
      ring
    · refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_, rfl⟩
      intro j hj
      have h1 : Q ⟨j, by omega⟩ = 0 := hinf ⟨j, by omega⟩ (show (⟨j, by omega⟩ : Fin (d + 1)).val < d by dsimp; omega)
      rw [h1]
      ring
  | some t₀ =>
    rcases hmem with ⟨a, s, ha⟩ | hinf
    · refine ⟨t₀ * s, -(t₀ + s), 1, Or.inr (Or.inr one_ne_zero), ?_, by simp [evalBinaryQuad]; ring⟩
      intro j hj
      have h1 : Q ⟨j + 1, by omega⟩ - t₀ * Q ⟨j, by omega⟩ = a * s ^ j := ha ⟨j, by omega⟩
      have h2 : Q ⟨j + 2, by omega⟩ - t₀ * Q ⟨j + 1, by omega⟩ = a * s ^ (j + 1) := ha ⟨j + 1, by omega⟩
      have hcomb : (Q ⟨j + 2, by omega⟩ - t₀ * Q ⟨j + 1, by omega⟩) -
          s * (Q ⟨j + 1, by omega⟩ - t₀ * Q ⟨j, by omega⟩) = 0 := by
        rw [h1, h2, pow_succ]
        ring
      linear_combination hcomb
    · refine ⟨-t₀, 1, 0, Or.inr (Or.inl one_ne_zero), ?_, by simp [evalBinaryQuad]⟩
      intro j hj
      have h1 : Q ⟨j + 1, by omega⟩ - t₀ * Q ⟨j, by omega⟩ = 0 :=
        hinf ⟨j, by omega⟩ (show (⟨j, by omega⟩ : Fin (d + 1)).val < d by dsimp; omega)
      linear_combination h1

/-- Key characteristic-free uniqueness lemma: if `d ≥ 3` (so `d + 2 ≥ 5`) and `Q ∉ R_{d+1}`,
then the space of degree-`≤ 2` recurrences annihilating `Q` has dimension at most `1`. -/
private theorem annihilates2_proportional {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {Q : Fin (d + 2) → F} (hQ : Q ∉ rationalNormalCone (d + 1))
    {c₀ c₁ c₂ d₀ d₁ d₂ : F}
    (hc : annihilates2 c₀ c₁ c₂ Q) (hd_ann : annihilates2 d₀ d₁ d₂ Q)
    (hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ∃ μ : F, d₀ = μ * c₀ ∧ d₁ = μ * c₁ ∧ d₂ = μ * c₂ := by
  -- Helper: any nonzero recurrence (a₀, a₁, 0) together with another linearly independent one forces Q ∈ R_{d+1}.
  have hlin_zero : ∀ a₀ a₁ b₀ b₁ b₂ : F,
      annihilates2 a₀ a₁ 0 Q → annihilates2 b₀ b₁ b₂ Q →
      (a₀ ≠ 0 ∨ a₁ ≠ 0) →
      (∀ μ : F, ¬ (b₀ = μ * a₀ ∧ b₁ = μ * a₁ ∧ b₂ = 0)) → False := by
    intro a₀ a₁ b₀ b₁ b₂ ha hb ha_ne hnot
    by_cases ha1 : a₁ = 0
    · have ha0 : a₀ ≠ 0 := ha_ne.resolve_right (not_not.mpr ha1)
      have hQz : ∀ j : ℕ, (hj : j < d) → Q ⟨j, by omega⟩ = 0 := by
        intro j hj
        have h := ha j (by omega)
        rw [ha1, zero_mul, add_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left ha0
      by_cases hb2 : b₂ = 0
      · by_cases hb1 : b₁ = 0
        · exact hnot (b₀ / a₀) ⟨by rw [div_mul_cancel₀ _ ha0], by simp [ha1, hb1], hb2⟩
        · apply hQ
          right
          intro i hi
          by_cases hil : (i : ℕ) < d
          · exact hQz i hil
          · have hi_eq : (i : ℕ) = d := by omega
            have h := hb (d - 1) (by omega)
            rw [hb2, zero_mul, add_zero, hQz (d - 1) (by omega), mul_zero, zero_add] at h
            have : Q ⟨d - 1 + 1, by omega⟩ = 0 := (mul_eq_zero.mp h).resolve_left hb1
            convert this using 2
            ext; dsimp; omega
      · apply hQ
        right
        intro i hi
        by_cases hil : (i : ℕ) < d
        · exact hQz i hil
        · have hi_eq : (i : ℕ) = d := by omega
          have h := hb (d - 2) (by omega)
          have h1 : Q ⟨d - 2 + 1, by omega⟩ = 0 := by
            convert hQz (d - 1) (by omega) using 2
            ext; dsimp; omega
          rw [hQz (d - 2) (by omega), h1, mul_zero, mul_zero, add_zero, zero_add] at h
          have : Q ⟨d - 2 + 2, by omega⟩ = 0 := (mul_eq_zero.mp h).resolve_left hb2
          convert this using 2
          ext; dsimp; omega
    · -- a₁ ≠ 0: Q_{j+1} = t * Q_j for all j < d, hence Q_j = Q_0 * t^j for all j ≤ d
      let t : F := -a₀ / a₁
      have hstep : ∀ j : ℕ, (hj : j < d) → Q ⟨j + 1, by omega⟩ = t * Q ⟨j, by omega⟩ := by
        intro j hj
        have h := ha j (by omega)
        rw [zero_mul, add_zero] at h
        apply mul_left_cancel₀ ha1
        have ht : a₁ * t = -a₀ := by dsimp [t]; field_simp
        linear_combination h - Q ⟨j, by omega⟩ * ht
      have hpow : ∀ j : ℕ, (hj : j ≤ d) → Q ⟨j, by omega⟩ = Q 0 * t ^ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [hstep j (by omega), ih (by omega), pow_succ]
          ring
      by_cases hQ0 : Q 0 = 0
      · apply hQ
        right
        intro i hi
        rw [hpow i (by omega), hQ0, zero_mul]
      · by_cases hb2 : b₂ = 0
        · -- b₀ Q_0 + b₁ Q_1 = 0 → Q_0 * (b₀ + b₁ t) = 0 → b₀ = -b₁ t = (b₁/a₁) a₀
          have h0 := hb 0 (by omega)
          rw [hb2, zero_mul, add_zero, hpow 0 (by omega), hpow 1 (by omega)] at h0
          simp only [pow_zero, mul_one, pow_one] at h0
          have hrel : b₀ + b₁ * t = 0 := by
            apply mul_left_cancel₀ hQ0
            linear_combination h0
          refine hnot (b₁ / a₁) ⟨?_, by rw [div_mul_cancel₀ _ ha1], hb2⟩
          apply mul_left_cancel₀ ha1
          have ht : a₁ * t = -a₀ := by dsimp [t]; field_simp
          have hd : a₁ * (b₁ / a₁ * a₀) = b₁ * a₀ := by field_simp
          linear_combination a₁ * hrel - b₁ * ht - hd
        · -- b₂ ≠ 0: evaluate at j = 0 (since d ≥ 3, 2 ≤ d) to get b₀ + b₁ t + b₂ t² = 0,
          -- then evaluate at j = d - 1 to get Q_{d+1} = Q_0 * t^{d+1}!
          have h0 := hb 0 (by omega)
          rw [hpow 0 (by omega), hpow 1 (by omega), hpow 2 (by omega)] at h0
          simp only [pow_zero, mul_one, pow_one] at h0
          have hquad : b₀ + b₁ * t + b₂ * t ^ 2 = 0 := by
            apply mul_left_cancel₀ hQ0
            linear_combination h0
          have hlast := hb (d - 1) (by omega)
          have hdm1 : Q ⟨d - 1, by omega⟩ = Q 0 * t ^ (d - 1) := hpow (d - 1) (by omega)
          have hd0 : Q ⟨d - 1 + 1, by omega⟩ = Q 0 * t ^ d := by
            convert hpow d (le_refl d) using 2
            ext; dsimp; omega
          rw [hdm1, hd0] at hlast
          have hQd1 : Q ⟨d + 1, by omega⟩ = Q 0 * t ^ (d + 1) := by
            apply mul_left_cancel₀ hb2
            have heq_idx : Q ⟨d - 1 + 2, by omega⟩ = Q ⟨d + 1, by omega⟩ := by
              congr 1; ext; dsimp; omega
            rw [heq_idx] at hlast
            have hpow1 : t ^ d = t ^ (d - 1) * t := by
              rw [← pow_succ]; congr 1; omega
            have hpow2 : t ^ (d + 1) = t ^ (d - 1) * t ^ 2 := by
              rw [← pow_add]; congr 1; omega
            rw [hpow1] at hlast
            rw [hpow2]
            linear_combination hlast - Q 0 * t ^ (d - 1) * hquad
          apply hQ
          left
          refine ⟨Q 0, t, fun i => ?_⟩
          by_cases hi : (i : ℕ) ≤ d
          · exact hpow i hi
          · have hi_eq : (i : ℕ) = d + 1 := by omega
            convert hQd1 using 1
            · congr 1; ext; exact hi_eq
            · rw [hi_eq]
  -- Now prove proportionality by eliminating the 2nd coordinate!
  by_contra hnot
  push_neg at hnot
  by_cases hc2 : c₂ = 0
  · exact hlin_zero c₀ c₁ d₀ d₁ d₂ (hc2 ▸ hc) hd_ann (hc_ne.imp_right (·.resolve_right (not_not.mpr hc2)))
      (fun μ h => hnot μ h.1 h.2.1 (by rw [hc2, mul_zero]; exact h.2.2))
  · -- Eliminate the 3rd coordinate: (a₀, a₁, 0) = c₂ * d - d₂ * c
    let a₀ := c₂ * d₀ - d₂ * c₀
    let a₁ := c₂ * d₁ - d₂ * c₁
    have ha : annihilates2 a₀ a₁ 0 Q := by
      intro j hj
      have h1 := hc j hj
      have h2 := hd_ann j hj
      dsimp [a₀, a₁]
      linear_combination c₂ * h2 - d₂ * h1
    have ha_ne : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      obtain ⟨h0, h1⟩ := hboth
      have hd0 : d₀ = (d₂ / c₂) * c₀ := by
        apply mul_left_cancel₀ hc2
        have : c₂ * (d₂ / c₂ * c₀) = d₂ * c₀ := by field_simp
        linear_combination h0 - this
      have hd1 : d₁ = (d₂ / c₂) * c₁ := by
        apply mul_left_cancel₀ hc2
        have : c₂ * (d₂ / c₂ * c₁) = d₂ * c₁ := by field_simp
        linear_combination h1 - this
      have hd2 : d₂ = (d₂ / c₂) * c₂ := by rw [div_mul_cancel₀ _ hc2]
      exact hnot (d₂ / c₂) hd0 hd1 hd2
    exact hlin_zero a₀ a₁ c₀ c₁ c₂ ha hc ha_ne (fun _ h => hc2 h.2.2)

/-- A nonzero binary quadratic form has at most 2 roots in `Option F`. -/
private theorem binaryQuad_roots_card_le_two {F : Type*} [Field F] [DecidableEq F]
    {c₀ c₁ c₂ : F} (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) (T : Finset (Option F)) :
    (T.filter (fun P => evalBinaryQuad c₀ c₁ c₂ P = 0)).card ≤ 2 := by
  let p : F[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2
  have hp_deg : p.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hp_eval : ∀ t : F, p.eval t = evalBinaryQuad c₀ c₁ c₂ (some t) := by
    intro t; simp [p, evalBinaryQuad]
  have hp_coeff0 : p.coeff 0 = c₀ := by simp [p]
  have hp_coeff1 : p.coeff 1 = c₁ := by simp [p]
  have hp_coeff2 : p.coeff 2 = c₂ := by simp [p]
  have hp_ne : p ≠ 0 := by
    intro h0
    rcases hne with h | h | h
    · exact h (by rw [← hp_coeff0, h0, coeff_zero])
    · exact h (by rw [← hp_coeff1, h0, coeff_zero])
    · exact h (by rw [← hp_coeff2, h0, coeff_zero])
  let S := T.filter (fun P => evalBinaryQuad c₀ c₁ c₂ P = 0)
  by_cases hnone : none ∈ S
  · -- none is a root, so c₂ = 0 and p has degree ≤ 1!
    have hc2 : c₂ = 0 := (Finset.mem_filter.mp hnone).2
    have hp_deg1 : p.natDegree ≤ 1 := by
      have hp' : p = C c₀ + C c₁ * X := by simp [p, hc2]
      rw [hp']
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have hsub : (S.erase none).image (Option.getD · 0) ⊆ p.roots.toFinset := by
      intro t ht
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ht
      cases P with
      | none => exact ((Finset.mem_erase.mp hP).1 rfl).elim
      | some a =>
        rw [Multiset.mem_toFinset, mem_roots hp_ne, Polynomial.IsRoot.def, Option.getD_some, hp_eval]
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).2
    have hinj : Set.InjOn (Option.getD · (0 : F)) (S.erase none : Set (Option F)) := by
      intro x hx y hy hxy
      cases x with
      | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
      | some a =>
        cases y with
        | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
        | some b => exact congrArg some hxy
    have hcard_erase : (S.erase none).card ≤ 1 := by
      calc (S.erase none).card
          = ((S.erase none).image (Option.getD · 0)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := card_roots' _
        _ ≤ 1 := hp_deg1
    have hS : (S.erase none).card + 1 = S.card := Finset.card_erase_add_one hnone
    change S.card ≤ 2
    omega
  · -- none ∉ S, so all elements of S are `some t` and map injectively into `p.roots.toFinset`
    have hsub : S.image (Option.getD · 0) ⊆ p.roots.toFinset := by
      intro t ht
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ht
      cases P with
      | none => exact (hnone hP).elim
      | some a =>
        rw [Multiset.mem_toFinset, mem_roots hp_ne, Polynomial.IsRoot.def, Option.getD_some, hp_eval]
        exact (Finset.mem_filter.mp hP).2
    have hinj : Set.InjOn (Option.getD · (0 : F)) (S : Set (Option F)) := by
      intro x hx y hy hxy
      cases x with
      | none => exact (hnone hx).elim
      | some a =>
        cases y with
        | none => exact (hnone hy).elim
        | some b => exact congrArg some hxy
    calc S.card
        = (S.image (Option.getD · 0)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' _
      _ ≤ 2 := hp_deg

section ClassicalProjections
open Classical

/-- At most 2 points `P ∈ T` can cause `projFromPoint F P Q` to fall onto `R_d` when `d ≥ 3`
and `Q ∉ R_{d+1}`. -/
theorem bad_projections_card_le_two {F : Type*} [Field F] [DecidableEq F] {d : ℕ} (hd : 3 ≤ d)
    (T : Finset (Option F)) {Q : Fin (d + 2) → F} (hQ : Q ∉ rationalNormalCone (d + 1)) :
    (T.filter (fun P => projFromPoint F P Q ∈ rationalNormalCone d)).card ≤ 2 := by
  let bad := T.filter (fun P => projFromPoint F P Q ∈ rationalNormalCone d)
  by_cases hemp : bad = ∅
  · change bad.card ≤ 2
    simp [hemp]
  · obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hP₀_mem : projFromPoint F P₀ Q ∈ rationalNormalCone d := (Finset.mem_filter.mp hP₀).2
    obtain ⟨c₀, c₁, c₂, hc_ne, hc_ann, _⟩ := annihilates2_of_proj_mem_cone P₀ Q hP₀_mem
    have hsub : bad ⊆ T.filter (fun P => evalBinaryQuad c₀ c₁ c₂ P = 0) := by
      intro P hP
      have ⟨hPT, hPmem⟩ := Finset.mem_filter.mp hP
      refine Finset.mem_filter.mpr ⟨hPT, ?_⟩
      obtain ⟨d₀, d₁, d₂, hd_ne, hd_ann, hd_eval⟩ := annihilates2_of_proj_mem_cone P Q hPmem
      obtain ⟨μ, rfl, rfl, rfl⟩ := annihilates2_proportional hd hQ hc_ann hd_ann hc_ne
      have hμ : μ ≠ 0 := by
        intro h0
        subst h0
        simp at hd_ne
      cases P with
      | none =>
        simp only [evalBinaryQuad] at hd_eval ⊢
        exact (mul_eq_zero.mp hd_eval).resolve_left hμ
      | some t =>
        simp only [evalBinaryQuad] at hd_eval ⊢
        have : μ * (c₀ + c₁ * t + c₂ * t ^ 2) = 0 := by linear_combination hd_eval
        exact (mul_eq_zero.mp this).resolve_left hμ
    exact (Finset.card_le_card hsub).trans (binaryQuad_roots_card_le_two hc_ne T)

/-- Inductive core of Lemma 1 parameterized by `m = r - 4`. -/
private theorem secant_avoidance_induction {F : Type*} [Field F] [DecidableEq F] (m : ℕ) :
    ∀ (T : Finset (Option F)) (Q : Fin (m + 4) → F),
      m + 2 ≤ T.card →
      Q ∉ rationalNormalCone (m + 3) →
      IsArc F (T.image (rncPoint F (m + 4)) ∪ {Q}) →
      ∃ (S : Finset (Option F)) (Q' : Fin 4 → F),
        S ⊆ T ∧ S.card = m ∧ Q' ∉ rationalNormalCone 3 ∧
        IsArc F ((T \ S).image (rncPoint F 4) ∪ {Q'}) := by
  induction m with
  | zero =>
    intro T Q _ hQ harc
    refine ⟨∅, Q, Finset.empty_subset T, rfl, hQ, ?_⟩
    simpa using harc
  | succ m ih =>
    intro T Q hT hQ harc
    have hbad := bad_projections_card_le_two (d := m + 3) (by omega) T hQ
    have hlt : (T.filter (fun P => projFromPoint F P Q ∈ rationalNormalCone (m + 3))).card < T.card := by
      omega
    have hex : ∃ P ∈ T, projFromPoint F P Q ∉ rationalNormalCone (m + 3) := by
      by_contra hall
      push Not at hall
      have heq : T.filter (fun P => projFromPoint F P Q ∈ rationalNormalCone (m + 3)) = T :=
        Finset.filter_true_of_mem (fun P hP => hall P hP)
      have hcard := congrArg Finset.card heq
      omega
    obtain ⟨P, hPT, hPgood⟩ := hex
    have harc1 := projFromPoint_preserves_arc (r := m + 4) (by omega) T hPT hQ harc
    have hT1 : m + 2 ≤ (T.erase P).card := by
      rw [Finset.card_erase_of_mem hPT]
      omega
    obtain ⟨S₁, Q', hS₁sub, hS₁card, hQ', harc'⟩ := ih (T.erase P) (projFromPoint F P Q) hT1 hPgood harc1
    have hPnotS₁ : P ∉ S₁ := fun h => (Finset.mem_erase.mp (hS₁sub h)).1 rfl
    refine ⟨insert P S₁, Q', Finset.insert_subset hPT (hS₁sub.trans (Finset.erase_subset P T)),
      by rw [Finset.card_insert_of_notMem hPnotS₁, hS₁card], hQ', ?_⟩
    have hsdiff : T \ insert P S₁ = T.erase P \ S₁ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rwa [hsdiff]

end ClassicalProjections

/-- **Lemma 1 (Secant-Avoidance Projection Lemma; Unconditional).**
Over any field `F`, if `r = d + 1 ≥ 4` (i.e. `d ≥ 3`), `T ⊆ R_d(F)` has size `b ≥ d - 1 = r - 2`,
`Q ∉ R_d`, and `T ∪ {Q}` is an arc in `PG(d, F)`, then there exists an `(r - 4)`-subset `S ⊆ T`
and an off-curve point `Q' ∉ R_3` such that `(T \ S) ∪ {Q'}` is a `(b - r + 5)`-arc in `PG(3, F)`. -/
theorem secant_avoidance_projection {F : Type*} [Field F] [DecidableEq F] {d : ℕ} (hd : 3 ≤ d)
    (T : Finset (Option F)) (Q : Fin (d + 1) → F)
    (hT : d - 1 ≤ T.card)
    (hQ : Q ∉ rationalNormalCone d)
    (harc : IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q})) :
    ∃ (S : Finset (Option F)) (Q' : Fin 4 → F),
      S ⊆ T ∧ S.card = d - 3 ∧ (T \ S).card = T.card - (d - 3) ∧
      Q' ∉ rationalNormalCone 3 ∧
      IsArc F ((T \ S).image (rncPoint F 4) ∪ {Q'}) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have hT' : m + 2 ≤ T.card := by omega
  obtain ⟨S, Q', hSsub, hScard, hQ'cone, harc'⟩ := secant_avoidance_induction m T Q hT' hQ harc
  refine ⟨S, Q', hSsub, by omega, ?_, hQ'cone, harc'⟩
  rw [Finset.card_sdiff_of_subset hSsub, hScard]
  omega

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
