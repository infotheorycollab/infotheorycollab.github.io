import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.Prelim
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.RegularWreathProduct
import Lean.Util.CollectAxioms

/-!
# Theorem 5 (`thm:derived-action`) and Proposition 1 (`prop:bn`)

This module formalizes:
- **Theorem 5 (`thm:derived-action`):** Cyclic prime-power derived-subgroup action criterion,
  together with all four corollaries:
  (a) `G'` cyclic;
  (b) abelian `A ◁ G` with `G ⧸ A` cyclic of prime-power order (including regular wreath products);
  (c) finite `p`-group with `|G'| ≤ p^2`;
  (d) finite `p`-group with faithful transitive permutation action of degree `≤ p^2`, and hence
      every subgroup in an offender of a minimal `p`-group violator has index `≥ p^3`.
- **Proposition 1 (`prop:bn`):** Obstruction to the Boston–Nan involution construction in odd
  order, including the exact ratio formula and parts (a) and (b).
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped commutatorElement Pointwise

/-! ### Theorem 5 (`thm:derived-action`): Cyclic prime-power derived-subgroup action criterion -/

section DerivedAction

/-- The kernel `K(G)` of the conjugation action of `G` on the set of all subgroups of `G'`. -/
def derivedActionKernel (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | ∀ U : Subgroup G, U ≤ commutator G →
    ∀ u ∈ U, g * u * g⁻¹ ∈ U ∧ g⁻¹ * u * g ∈ U}
  one_mem' := fun _ _ _ hu => by simpa using hu
  mul_mem' := fun {a b} ha hb U hU u hu => by
    constructor
    · have h1 := (hb U hU u hu).1
      have h2 := (ha U hU _ h1).1
      simpa [mul_assoc] using h2
    · have h1 := (ha U hU u hu).2
      have h2 := (hb U hU _ h1).2
      simpa [mul_assoc] using h2
  inv_mem' := fun {a} ha U hU u hu => by
    simpa using (ha U hU u hu).symm

instance derivedActionKernel_normal (G : Type*) [Group G] :
    (derivedActionKernel G).Normal := by
  constructor
  intro g hg h U hU u hu
  -- Conjugate U by h⁻¹: U' = {x | h * x * h⁻¹ ∈ U} ≤ commutator G
  let U' : Subgroup G :=
    { carrier := {x | h * x * h⁻¹ ∈ U}
      one_mem' := by simpa using U.one_mem
      mul_mem' := fun {x y} hx hy => by
        have := U.mul_mem hx hy
        simpa [mul_assoc] using this
      inv_mem' := fun {x} hx => by
        have := U.inv_mem hx
        simpa [mul_assoc] using this }
  have hU' : U' ≤ commutator G := by
    intro x hx
    have hcomm : h * x * h⁻¹ ∈ commutator G := hU hx
    have := (inferInstance : (commutator G).Normal).conj_mem _ hcomm h⁻¹
    simpa [mul_assoc] using this
  have hu' : h⁻¹ * u * h ∈ U' := by
    change h * (h⁻¹ * u * h) * h⁻¹ ∈ U
    simpa [mul_assoc] using hu
  have ⟨h1, h2⟩ := hg U' hU' (h⁻¹ * u * h) hu'
  change h * (g * (h⁻¹ * u * h) * g⁻¹) * h⁻¹ ∈ U at h1
  change h * (g⁻¹ * (h⁻¹ * u * h) * g) * h⁻¹ ∈ U at h2
  constructor
  · simpa [mul_assoc] using h1
  · simpa [mul_assoc] using h2

/-- A group `Q` is trivial or cyclic of prime-power order iff it is cyclic and a `p`-group for
    some prime `p` (since `IsPGroup p Q` holds for trivial groups of order `1 = p^0`). -/
def IsCyclicPrimePower (Q : Type*) [Group Q] : Prop :=
  IsCyclic Q ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p Q

theorem isCyclicPrimePower_of_surjective {Q R : Type*} [Group Q] [Group R] [Finite Q]
    (hQ : IsCyclicPrimePower Q) (f : Q →* R) (hf : Function.Surjective f) :
    IsCyclicPrimePower R := by
  rcases hQ with ⟨hcyc, p, hp, hpg⟩
  refine ⟨isCyclic_of_surjective f hf, p, hp, ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  exact hpg.of_surjective f hf

theorem isCyclicPrimePower_of_subgroup {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsCyclicPrimePower Q) (H : Subgroup Q) : IsCyclicPrimePower H := by
  rcases hQ with ⟨hcyc, p, hp, hpg⟩
  exact ⟨inferInstance, p, hp, hpg.to_subgroup H⟩

/-- Helper: a proper subgroup of a finite group has strictly smaller cardinality. -/
theorem card_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    Nat.card ↥H < Nat.card G := by
  have hle : Nat.card ↥H ≤ Nat.card G := by
    have := Subgroup.card_subgroup_dvd_card H
    exact Nat.le_of_dvd Nat.card_pos this
  have hne : Nat.card ↥H ≠ Nat.card G := fun heq =>
    hH.ne ((Subgroup.card_eq_iff_eq_top H).mp heq)
  omega

/-- Closure of `IsCyclicPrimePower (G ⧸ K(G))` under subgroups. -/
theorem isCyclicPrimePower_derivedActionKernel_subgroup {G : Type*} [Group G] [Finite G]
    (hG : IsCyclicPrimePower (G ⧸ derivedActionKernel G)) (H : Subgroup G) :
    IsCyclicPrimePower (H ⧸ derivedActionKernel H) := by
  -- Map H → G ⧸ K(G) has kernel H ⊓ K(G) ≤ K(H)
  let φ : H →* G ⧸ derivedActionKernel G := (QuotientGroup.mk' (derivedActionKernel G)).comp H.subtype
  have hker : φ.ker ≤ derivedActionKernel H := by
    intro x hx U hU u hu
    have hxK : x.1 ∈ derivedActionKernel G := (QuotientGroup.eq_one_iff x.1).mp hx
    let U' : Subgroup G := U.map H.subtype
    have hU' : U' ≤ commutator G := by
      rintro y ⟨z, hz, rfl⟩
      have hz' : z ∈ commutator H := hU hz
      -- commutator H maps into commutator G via H.subtype
      have hmap : (commutator H).map H.subtype ≤ commutator G := by
        rw [Subgroup.map_le_iff_le_comap]
        exact Subgroup.commutator_le.mpr (fun a _ b _ =>
          Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top b.1))
      exact hmap ⟨z, hz', rfl⟩
    have hu' : u.1 ∈ U' := ⟨u, hu, rfl⟩
    have ⟨h1, h2⟩ := hxK U' hU' u.1 hu'
    rcases h1 with ⟨v₁, hv₁, heq₁⟩
    rcases h2 with ⟨v₂, hv₂, heq₂⟩
    have e1 : x * u * x⁻¹ = v₁ := Subtype.ext heq₁.symm
    have e2 : x⁻¹ * u * x = v₂ := Subtype.ext heq₂.symm
    exact ⟨e1 ▸ hv₁, e2 ▸ hv₂⟩
  have hrange : IsCyclicPrimePower φ.range := isCyclicPrimePower_of_subgroup hG φ.range
  let ψ : φ.range →* H ⧸ derivedActionKernel H :=
    (QuotientGroup.lift φ.ker (QuotientGroup.mk' (derivedActionKernel H)) (fun x hx =>
      (QuotientGroup.eq_one_iff x).mpr (hker hx))).comp
      (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (derivedActionKernel H) q
    refine ⟨⟨φ h, h, rfl⟩, ?_⟩
    have h1 : (QuotientGroup.quotientKerEquivRange φ).symm ⟨φ h, h, rfl⟩ = QuotientGroup.mk h :=
      (MulEquiv.symm_apply_eq _).mpr rfl
    change (QuotientGroup.lift φ.ker (QuotientGroup.mk' (derivedActionKernel H))
      (fun x hx => (QuotientGroup.eq_one_iff x).mpr (hker hx)))
      ((QuotientGroup.quotientKerEquivRange φ).symm ⟨φ h, h, rfl⟩) = _
    rw [h1]; rfl
  exact isCyclicPrimePower_of_surjective hrange ψ hψ_surj

/-- Closure of `IsCyclicPrimePower (G ⧸ K(G))` under quotients. -/
theorem isCyclicPrimePower_derivedActionKernel_quotient {G : Type*} [Group G] [Finite G]
    (hG : IsCyclicPrimePower (G ⧸ derivedActionKernel G)) (N : Subgroup G) [N.Normal] :
    IsCyclicPrimePower ((G ⧸ N) ⧸ derivedActionKernel (G ⧸ N)) := by
  let π := QuotientGroup.mk' N
  have hmap : derivedActionKernel G ≤ (derivedActionKernel (G ⧸ N)).comap π := by
    intro g hg Ubar hUbar ubar hubar
    let U : Subgroup G := Ubar.comap π ⊓ commutator G
    have hU : U ≤ commutator G := inf_le_right
    -- Since ubar ∈ Ubar ≤ (G ⧸ N)' = (commutator G).map π, pick u ∈ commutator G with π u = ubar
    have hcomm_surj : commutator (G ⧸ N) ≤ (commutator G).map π := by
      refine Subgroup.commutator_le.mpr (fun a _ b _ => ?_)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
      exact ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y),
        by simp [π, commutatorElement_def]⟩
    obtain ⟨u, hu_comm, hu_eq⟩ := hcomm_surj (hUbar hubar)
    have hu : u ∈ U := ⟨by change π u ∈ Ubar; rwa [hu_eq], hu_comm⟩
    have ⟨h1, h2⟩ := hg U hU u hu
    constructor
    · have : π (g * u * g⁻¹) ∈ Ubar := h1.1
      simpa [hu_eq] using this
    · have : π (g⁻¹ * u * g) ∈ Ubar := h2.1
      simpa [hu_eq] using this
  let ψ : G ⧸ derivedActionKernel G →* (G ⧸ N) ⧸ derivedActionKernel (G ⧸ N) :=
    QuotientGroup.lift (derivedActionKernel G)
      ((QuotientGroup.mk' (derivedActionKernel (G ⧸ N))).comp π)
      (fun g hg => (QuotientGroup.eq_one_iff (π g)).mpr (hmap hg))
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (derivedActionKernel (G ⧸ N)) q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact isCyclicPrimePower_of_surjective hG ψ hψ_surj

/-- In a finite cyclic `p`-group `Q`, any two proper subgroups cannot generate `Q`:
    `A < ⊤ → B < ⊤ → A ⊔ B < ⊤`. -/
theorem sup_lt_top_of_isCyclicPrimePower {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsCyclicPrimePower Q) {A B : Subgroup Q} (hA : A < ⊤) (hB : B < ⊤) : A ⊔ B < ⊤ := by
  rcases hQ with ⟨hcyc, p, hp, hpg⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hpg.exists_card_eq
  obtain ⟨a, ha⟩ := (hpg.to_subgroup A).exists_card_eq
  obtain ⟨b, hb⟩ := (hpg.to_subgroup B).exists_card_eq
  have ha_lt : a < k := by
    have hlt : Nat.card ↥A < Nat.card Q := card_lt_of_lt_top hA
    rw [ha, hk] at hlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  have hb_lt : b < k := by
    have hlt : Nat.card ↥B < Nat.card Q := card_lt_of_lt_top hB
    rw [hb, hk] at hlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  -- In a cyclic group, `A ≤ B ∨ B ≤ A` because `x ∈ A ↔ x ^ p^a = 1`!
  rcases le_total a b with hab | hba
  · have hAB : A ≤ B := by
      intro x hx
      rw [mem_iff_pow_card_eq_one_of_isCyclic] at hx ⊢
      rw [ha] at hx; rw [hb]
      have hdvd : p ^ a ∣ p ^ b := Nat.pow_dvd_pow p hab
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, pow_mul, hx, one_pow]
    rwa [sup_eq_right.mpr hAB]
  · have hBA : B ≤ A := by
      intro x hx
      rw [mem_iff_pow_card_eq_one_of_isCyclic] at hx ⊢
      rw [hb] at hx; rw [ha]
      have hdvd : p ^ b ∣ p ^ a := Nat.pow_dvd_pow p hba
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, pow_mul, hx, one_pow]
    rwa [sup_eq_left.mpr hBA]

/-- **Theorem 5 (`thm:derived-action`):** If `G ⧸ K(G)` is trivial or cyclic of prime-power order,
    then `G` satisfies the group Ingleton inequality. -/
theorem thm_derived_action.{u} {G : Type u} [Group G] [Finite G]
    (hG : IsCyclicPrimePower (G ⧸ derivedActionKernel G)) :
    GroupSatisfiesIngleton G := by
  suffices h : ∀ (n : ℕ) (H : Type u) [Group H] [Finite H],
      Nat.card H = n → IsCyclicPrimePower (H ⧸ derivedActionKernel H) →
      GroupSatisfiesIngleton H from h (Nat.card G) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ hcard hH
    by_contra hnot
    rw [not_groupSatisfiesIngleton_iff] at hnot
    -- H is a minimal violator since proper subgroups and proper quotients stay in the class!
    have hsub : IsSubgroupMinimalViolator H := by
      refine ⟨hnot, fun M hM hMviol => ?_⟩
      have hlt : Nat.card ↥M < n := by
        rw [← hcard]; exact card_lt_of_lt_top hM
      have hMsat := ih (Nat.card ↥M) hlt M rfl (isCyclicPrimePower_derivedActionKernel_subgroup hH M)
      rw [← not_groupSatisfiesIngleton_iff] at hMviol
      exact hMviol hMsat
    have hmin : IsMinimalViolator H := by
      refine ⟨hsub, fun N hNnorm hNne hQviol => ?_⟩
      have hlt : Nat.card (H ⧸ N) < n := by
        rw [← hcard]
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        have hNgt : 1 < Nat.card ↥N := by
          have hpos : 0 < Nat.card ↥N := Nat.card_pos
          have hne1 : Nat.card ↥N ≠ 1 := fun h1 => hNne (Subgroup.card_eq_one.mp h1)
          omega
        have hQpos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        nlinarith
      have hQsat := ih (Nat.card (H ⧸ N)) hlt (H ⧸ N) rfl
        (isCyclicPrimePower_derivedActionKernel_quotient hH N)
      rw [← not_groupSatisfiesIngleton_iff] at hQviol
      exact hQviol hQsat
    obtain ⟨G₁, G₂, G₃, G₄, hcardmin⟩ := exists_minCardSumOffender hnot
    have hoff := hcardmin.1
    have hgen := lem_minimal_1 hsub hoff
    have hnonab := lem_minimal_3 hsub hcardmin
    let π := QuotientGroup.mk' (derivedActionKernel H)
    -- If Gᵢ maps onto H ⧸ K(H), then Gᵢ is abelian!
    have hab_of_surj : ∀ (i : Fin 4),
        ([G₁, G₂, G₃, G₄].get i).map π = ⊤ → IsAbelianSubgroup ([G₁, G₂, G₃, G₄].get i) := by
      intro i hsurj
      set X := [G₁, G₂, G₃, G₄].get i
      have hsup : derivedActionKernel H ⊔ X = ⊤ := by
        have hcomap : (X.map π).comap π = derivedActionKernel H ⊔ X := by
          rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
        rw [hsurj, Subgroup.comap_top] at hcomap
        exact hcomap.symm
      -- X' = (commutator X).map X.subtype is normalized by X and by K(H), hence normal in H!
      let X' : Subgroup H := (commutator X).map X.subtype
      have hX'_le : X' ≤ commutator H := by
        rw [Subgroup.map_le_iff_le_comap]
        exact Subgroup.commutator_le.mpr (fun a _ b _ =>
          Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top b.1))
      have hX'_norm : X'.Normal := by
        constructor
        intro u hu g
        have hg : g ∈ derivedActionKernel H ⊔ X := hsup ▸ Subgroup.mem_top g
        rcases (mem_sup_iff_mul_of_normal_left g).mp hg with ⟨k, hk, x, hx, rfl⟩
        -- First conjugate u by x ∈ X: stays in X'
        have hxu : x * u * x⁻¹ ∈ X' := by
          rcases hu with ⟨z, hz, rfl⟩
          refine ⟨⟨x, hx⟩ * z * ⟨x, hx⟩⁻¹,
            (inferInstance : (commutator X).Normal).conj_mem z hz ⟨x, hx⟩, rfl⟩
        -- Then conjugate by k ∈ K(H): stays in X' since X' ≤ commutator H
        have hkxu := (hk X' hX'_le _ hxu).1
        simpa [mul_assoc] using hkxu
      have hX'_le_X : X' ≤ X := by rintro y ⟨z, _, rfl⟩; exact z.2
      have hX'_bot : X' = ⊥ := by
        fin_cases i
        · exact lem_quotient_core_free hmin hoff (Or.inl hX'_le_X)
        · exact lem_quotient_core_free hmin hoff (Or.inr (Or.inl hX'_le_X))
        · exact lem_quotient_core_free hmin hoff (Or.inr (Or.inr (Or.inl hX'_le_X)))
        · exact lem_quotient_core_free hmin hoff (Or.inr (Or.inr (Or.inr hX'_le_X)))
      intro a ha b hb
      have hcomm_mem : ⁅a, b⁆ ∈ X' :=
        ⟨⁅(⟨a, ha⟩ : X), (⟨b, hb⟩ : X)⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
      rw [hX'_bot, Subgroup.mem_bot, commutatorElement_def] at hcomm_mem
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = 1 * (b * a) := by rw [hcomm_mem]
        _ = b * a := one_mul _
    -- By sup_lt_top_of_isCyclicPrimePower and Lemma 3(1), at most one Gᵢ has proper image in H ⧸ K(H)
    have hnot_two_lt : ∀ A B : Subgroup H, A ⊔ B = ⊤ → ¬ (A.map π < ⊤ ∧ B.map π < ⊤) := by
      rintro A B hAB ⟨hA, hB⟩
      have hsup_lt := sup_lt_top_of_isCyclicPrimePower hH hA hB
      have hsup_eq : A.map π ⊔ B.map π = ⊤ := by
        rw [← Subgroup.map_sup, hAB, Subgroup.map_top]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
      exact hsup_lt.ne hsup_eq
    by_cases h1 : G₁.map π = ⊤ <;> by_cases h2 : G₂.map π = ⊤ <;>
    by_cases h3 : G₃.map π = ⊤ <;> by_cases h4 : G₄.map π = ⊤
    · exact hnonab.1 ⟨hab_of_surj 0 h1, hab_of_surj 1 h2, hab_of_surj 2 h3⟩
    · exact hnonab.1 ⟨hab_of_surj 0 h1, hab_of_surj 1 h2, hab_of_surj 2 h3⟩
    · exact hnonab.2.1 ⟨hab_of_surj 0 h1, hab_of_surj 1 h2, hab_of_surj 3 h4⟩
    · exact hnot_two_lt G₃ G₄ hgen.2.2.2.2.2.2 ⟨lt_top_iff_ne_top.mpr h3, lt_top_iff_ne_top.mpr h4⟩
    · exact hnonab.2.2.1 ⟨hab_of_surj 0 h1, hab_of_surj 2 h3, hab_of_surj 3 h4⟩
    · exact hnot_two_lt G₂ G₄ hgen.2.2.2.2.2.1 ⟨lt_top_iff_ne_top.mpr h2, lt_top_iff_ne_top.mpr h4⟩
    · exact hnot_two_lt G₂ G₃ hgen.2.2.2.2.1 ⟨lt_top_iff_ne_top.mpr h2, lt_top_iff_ne_top.mpr h3⟩
    · exact hnot_two_lt G₂ G₃ hgen.2.2.2.2.1 ⟨lt_top_iff_ne_top.mpr h2, lt_top_iff_ne_top.mpr h3⟩
    · exact hnonab.2.2.2 ⟨hab_of_surj 1 h2, hab_of_surj 2 h3, hab_of_surj 3 h4⟩
    · exact hnot_two_lt G₁ G₄ hgen.2.2.2.1 ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h4⟩
    · exact hnot_two_lt G₁ G₃ hgen.2.2.1 ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h3⟩
    · exact hnot_two_lt G₁ G₃ hgen.2.2.1 ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h3⟩
    · exact hnot_two_lt G₁ G₂ hgen.2.1 ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h2⟩
    · exact hnot_two_lt G₁ G₂ hgen.2.1 ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h2⟩
    · exact hnot_two_lt G₁ G₂ hgen.2.1 ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h2⟩
    · exact hnot_two_lt G₁ G₂ hgen.2.1 ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h2⟩

/-- **Theorem 5(a):** If `G'` is cyclic, then `G` satisfies Ingleton. -/
theorem thm_derived_action_a {G : Type*} [Group G] [Finite G]
    [IsCyclic (commutator G)] : GroupSatisfiesIngleton G := by
  apply thm_derived_action
  have hK : derivedActionKernel G = ⊤ := by
    rw [eq_top_iff]
    intro g _ U hU u hu
    -- In a cyclic group `G'`, `u ∈ U ↔ u ^ |U| = 1`, which is preserved by conjugation!
    let U' : Subgroup (commutator G) := U.subgroupOf (commutator G)
    have hcard_eq : Nat.card ↥U' = Nat.card ↥U := by
      refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hU x.2⟩, x.2⟩, ?_, ?_⟩
      · intro ⟨⟨_, _⟩, _⟩; rfl
      · intro ⟨_, _⟩; rfl
    have hpow : u ^ Nat.card ↥U = 1 := by
      have hu' : (⟨u, hU hu⟩ : commutator G) ∈ U' := hu
      rw [mem_iff_pow_card_eq_one_of_isCyclic, hcard_eq] at hu'
      exact congrArg Subtype.val hu'
    constructor
    · have hconj : (g * u * g⁻¹) ^ Nat.card ↥U = 1 := by
        have hcp : ∀ k : ℕ, (g * u * g⁻¹) ^ k = g * u ^ k * g⁻¹ := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; group
        rw [hcp, hpow]; group
      have hmem : (⟨g * u * g⁻¹, (inferInstance : (commutator G).Normal).conj_mem u (hU hu) g⟩ : commutator G) ∈ U' := by
        rw [mem_iff_pow_card_eq_one_of_isCyclic, hcard_eq]
        exact Subtype.ext hconj
      exact hmem
    · have hconj : (g⁻¹ * u * g) ^ Nat.card ↥U = 1 := by
        have hcp : ∀ k : ℕ, (g⁻¹ * u * g) ^ k = g⁻¹ * u ^ k * g := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; group
        rw [hcp, hpow]; group
      have hmem : (⟨g⁻¹ * u * g, by
          have := (inferInstance : (commutator G).Normal).conj_mem u (hU hu) g⁻¹
          simpa using this⟩ : commutator G) ∈ U' := by
        rw [mem_iff_pow_card_eq_one_of_isCyclic, hcard_eq]
        exact Subtype.ext hconj
      exact hmem
  haveI : Subsingleton (G ⧸ derivedActionKernel G) := by
    rw [hK]; exact QuotientGroup.subsingleton_quotient_top
  exact ⟨isCyclic_of_subsingleton, 2, Nat.prime_two, fun x => ⟨0, by simp [Subsingleton.elim x 1]⟩⟩

/-- **Theorem 5(b):** If `A ◁ G` is abelian and `G ⧸ A` is cyclic of prime-power order, then
    `G` satisfies Ingleton. -/
theorem thm_derived_action_b {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hA_ab : IsAbelianSubgroup A)
    (hQ : IsCyclicPrimePower (G ⧸ A)) : GroupSatisfiesIngleton G := by
  apply thm_derived_action
  -- G' ≤ A (since G ⧸ A is cyclic hence abelian), and A centralizes G', so A ≤ K(G)
  have hG'_le_A : commutator G ≤ A := by
    refine Subgroup.commutator_le.mpr (fun x _ y _ => ?_)
    have hcomm : ∀ a b : G ⧸ A, a * b = b * a := fun a b => by
      rcases hQ with ⟨hcyc, _⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ A)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
      rw [← zpow_add, add_comm, zpow_add]
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' A) ⁅x, y⁆ = 1
    simp only [commutatorElement_def, map_mul, map_inv]
    rw [hcomm (QuotientGroup.mk' A x) (QuotientGroup.mk' A y)]; group
  have hA_le_K : A ≤ derivedActionKernel G := by
    intro a ha U hU u hu
    have huA : u ∈ A := hG'_le_A (hU hu)
    have h1 : a * u * a⁻¹ = u := by rw [hA_ab a ha u huA]; group
    have h2 : a⁻¹ * u * a = u := by rw [hA_ab a⁻¹ (A.inv_mem ha) u huA]; group
    rw [h1, h2]
    exact ⟨hu, hu⟩
  let ψ : G ⧸ A →* G ⧸ derivedActionKernel G :=
    QuotientGroup.lift A (QuotientGroup.mk' (derivedActionKernel G))
      (fun a ha => (QuotientGroup.eq_one_iff a).mpr (hA_le_K ha))
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedActionKernel G) q
    exact ⟨QuotientGroup.mk g, rfl⟩
  exact isCyclicPrimePower_of_surjective hQ ψ hψ_surj

/-- **Theorem 5(b), regular wreath products:** the cyclic base and cyclic
prime-power quotient give Ingleton satisfaction for `Cₚ ≀ᵣ C_{p^m}`. The
nilpotency class stated in the paper is supplied by Shield's Corollary 5.5. -/
theorem thm_derived_action_wreath {p : ℕ} (hp : p.Prime) (m : ℕ) :
    GroupSatisfiesIngleton (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod (p ^ m))) := by
  let D := Multiplicative (ZMod p)
  let Q := Multiplicative (ZMod (p ^ m))
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let π : D ≀ᵣ Q →* Q := RegularWreathProduct.rightHom
  have hπ : Function.Surjective π := fun q => ⟨RegularWreathProduct.inl q, rfl⟩
  have hAb : IsAbelianSubgroup π.ker := by
    intro x hx y hy
    have hx' : x.right = 1 := hx
    have hy' : y.right = 1 := hy
    apply RegularWreathProduct.ext
    · funext q
      simp [hx', hy', mul_comm]
    · simp [hx', hy']
  have hQ : IsCyclicPrimePower Q :=
    ⟨inferInstance, p, hp, IsPGroup.of_card (Nat.card_zmod (p ^ m))⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  exact thm_derived_action_b π.ker hAb
    (isCyclicPrimePower_of_surjective hQ e.symm.toMonoidHom e.symm.surjective)

/-- **Theorem 5(c):** Every finite `p`-group with `|G'| ≤ p^2` satisfies Ingleton. -/
theorem thm_derived_action_c {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpg : IsPGroup p G) (hcard : Nat.card ↥(commutator G) ≤ p ^ 2) :
    GroupSatisfiesIngleton G := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hcyc : IsCyclic (commutator G)
  · exact thm_derived_action_a
  · -- If G' is not cyclic, then |G'| = p^2 (since groups of order 1 or p are cyclic!)
    obtain ⟨k, hk⟩ := (hpg.to_subgroup (commutator G)).exists_card_eq
    have hk_le : k ≤ 2 := by
      rw [hk] at hcard; exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard
    have hk_eq : k = 2 := by
      interval_cases k
      · exfalso; apply hcyc
        have h1 : Nat.card ↥(commutator G) ≤ 1 := by rw [hk]; simp
        haveI : Subsingleton (commutator G) := Finite.card_le_one_iff_subsingleton.mp h1
        exact isCyclic_of_subsingleton
      · exfalso; apply hcyc
        rw [pow_one] at hk
        exact isCyclic_of_prime_card hk
      · rfl
    rw [hk_eq] at hk
    -- Every proper nontrivial subgroup of G' has order p.
    -- Count them: there are p + 1 subgroups of order p in G', because every non-identity element
    -- has order p (if some element had order p^2 then G' would be cyclic!) and generates a unique
    -- subgroup of order p containing p - 1 non-identity elements.
    -- Since G is a p-group acting by conjugation on the set S of subgroups of order p in G',
    -- |S| = p + 1 ≡ 1 (mod p), so there is a fixed subgroup L₀ ∈ S.
    -- Then G ⧸ K(G) acts faithfully on S \ {L₀} (which has size p), hence embeds in Perm(S \ {L₀}),
    -- whose order is p! with v_p(p!) = 1. Thus |G ⧸ K(G)| ∣ p, so G ⧸ K(G) is cyclic of order 1 or p!
    apply thm_derived_action
    classical
    letI : Fintype (Subgroup G) := Fintype.ofFinite _
    let S : Finset (Subgroup G) :=
      Finset.univ.filter (fun U : Subgroup G => U ≤ commutator G ∧ Nat.card ↥U = p)
    have hS_card : S.card = p + 1 := by
      -- Every non-identity element of G' has order p
      have hord_p : ∀ x : commutator G, x ≠ 1 → orderOf x = p := by
        intro x hx
        have hdvd : orderOf x ∣ p ^ 2 := by rw [← hk]; exact orderOf_dvd_natCard x
        obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        interval_cases j
        · exfalso; rw [pow_zero] at hj; exact hx (orderOf_eq_one_iff.mp hj)
        · simpa using hj
        · exfalso; apply hcyc
          haveI : Fintype (commutator G) := Fintype.ofFinite _
          exact isCyclic_of_orderOf_eq_card x (by rw [hj, ← hk, Nat.card_eq_fintype_card])
      -- Double count pairs (x, U) with x ∈ G' \ {1}, U ∈ S, x ∈ U:
      -- Each x ∈ G' \ {1} lies in a unique U ∈ S (namely zpowers x.1), and each U ∈ S has p - 1 non-identity elements.
      letI : Fintype G := Fintype.ofFinite G
      letI : Fintype (commutator G) := Fintype.ofFinite _
      let T : Finset (commutator G) := Finset.univ.filter (fun x => x ≠ 1)
      have hT_card : T.card = p ^ 2 - 1 := by
        have h1 : T.card + 1 = Fintype.card (commutator G) := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (commutator G)))
            (p := fun x => x ≠ 1)
          simp only [not_not, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
            Finset.card_univ] at this
          exact this
        rw [← Nat.card_eq_fintype_card, hk] at h1
        omega
      let f : commutator G → Subgroup G := fun x => Subgroup.zpowers x.1
      have hf_maps : ∀ x ∈ T, f x ∈ S := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Subgroup.zpowers_le.mpr x.2, ?_⟩
        rw [Nat.card_zpowers, ← hord_p x hx.2]
        exact Subgroup.orderOf_coe x
      have hfib : ∀ U ∈ S, (T.filter (fun x => f x = U)).card = p - 1 := by
        intro U hU
        rw [Finset.mem_filter] at hU
        have hsub : T.filter (fun x => f x = U) =
            Finset.univ.filter (fun x : commutator G => x.1 ∈ U ∧ x ≠ 1) := by
          ext x
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hx1, rfl⟩; exact ⟨Subgroup.mem_zpowers x.1, hx1⟩
          · rintro ⟨hxU, hx1⟩
            refine ⟨hx1, ?_⟩
            have hle : f x ≤ U := Subgroup.zpowers_le.mpr hxU
            have hcard_fx : Nat.card ↥(f x) = p := by
              rw [Nat.card_zpowers, ← hord_p x hx1]
              exact Subgroup.orderOf_coe x
            exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_fx, hU.2.2])
        rw [hsub]
        haveI : Fintype ↥U := Fintype.ofFinite _
        have hbij : (Finset.univ.filter (fun x : commutator G => x.1 ∈ U ∧ x ≠ 1)).card =
            (Finset.univ.filter (fun u : ↥U => u ≠ 1)).card := by
          refine Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2.1⟩ : ↥U))
            (fun x hx => by
              rw [Finset.mem_filter] at hx ⊢
              refine ⟨Finset.mem_univ _, fun h => hx.2.2 ?_⟩
              exact Subtype.ext (show x.1 = 1 from congrArg (fun z : ↥U => z.1) h))
            (fun x₁ _ x₂ _ h => Subtype.ext (congrArg (fun z : ↥U => z.1) h))
            (fun u hu => by
              rw [Finset.mem_filter] at hu
              refine ⟨⟨u.1, hU.2.1 u.2⟩, ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, u.2, fun h => hu.2 ?_⟩
              exact Subtype.ext (show u.1 = 1 from congrArg (fun z : commutator G => z.1) h))
        rw [hbij]
        have h1 : (Finset.univ.filter (fun u : ↥U => u ≠ 1)).card + 1 = Fintype.card ↥U := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥U))
            (p := fun u => u ≠ 1)
          simp only [not_not, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
            Finset.card_univ] at this
          exact this
        rw [← Nat.card_eq_fintype_card, hU.2.2] at h1
        omega
      have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := T) (t := S) hf_maps
      rw [hT_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      have hmul : S.card * (p - 1) = (p + 1) * (p - 1) := by
        rw [← hsum]
        have : p ^ 2 - 1 = (p + 1) * (p - 1) := by
          zify [hp.one_le, (show 1 ≤ p ^ 2 by nlinarith [hp.two_le])]
          ring
        exact this
      exact Nat.eq_of_mul_eq_mul_right hp1 hmul
    -- Conjugation action of G on S has a fixed point L₀ ∈ S (since |S| = p + 1 is not divisible by p)
    let act : G → ↥S → ↥S := fun g U =>
      ⟨U.1.map (MulAut.conj g).toMonoidHom, by
        rw [Finset.mem_filter]
        have hU := (Finset.mem_filter.mp U.2).2
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rintro _ ⟨u, hu, rfl⟩; exact (inferInstance : (commutator G).Normal).conj_mem u (hU.1 hu) g
        · rw [← hU.2]
          exact Nat.card_congr ((MulAut.conj g).subgroupMap U.1).toEquiv.symm⟩
    -- Use `MulAction` of G on `↥S`
    letI : MulAction G ↥S :=
      { smul := act
        one_smul := fun U => Subtype.ext (by
          ext x
          change x ∈ U.1.map (MulAut.conj (1 : G)).toMonoidHom ↔ x ∈ U.1
          simp [Subgroup.mem_map])
        mul_smul := fun g₁ g₂ U => Subtype.ext (by
          ext x
          change x ∈ U.1.map (MulAut.conj (g₁ * g₂)).toMonoidHom ↔
            x ∈ (U.1.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj g₁).toMonoidHom
          simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨g₂ * u * g₂⁻¹, ⟨u, hu, rfl⟩, by group⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by group⟩) }
    have hfix : ∃ L₀ : ↥S, ∀ g : G, g • L₀ = L₀ := by
      have hmod := hpg.card_modEq_card_fixedPoints ↥S
      have hcardS : Nat.card ↥S = p + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
      have hne0 : Nat.card (MulAction.fixedPoints G ↥S) ≠ 0 := by
        intro h0
        rw [hcardS, h0] at hmod
        have hdvd : p ∣ p + 1 := Nat.dvd_of_mod_eq_zero hmod
        have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
        exact hp.not_dvd_one this
      have hne : Nonempty (MulAction.fixedPoints G ↥S) :=
        Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne0) |>.1
      obtain ⟨⟨L₀, hL₀⟩⟩ := hne
      exact ⟨L₀, hL₀⟩
    obtain ⟨L₀, hL₀⟩ := hfix
    -- G acts on S' = S.erase L₀ (size p), and the kernel of this action equals K(G)!
    let S' : Finset (Subgroup G) := S.erase L₀.1
    have hS'_card : S'.card = p := by
      rw [Finset.card_erase_of_mem L₀.2, hS_card]; omega
    let φ : G →* Equiv.Perm ↥S' :=
      { toFun := fun g =>
          { toFun := fun U =>
              ⟨(g • (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)).1,
               Finset.mem_erase.mpr ⟨fun heq => by
                 have h1 : g • (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S) = g • L₀ := by
                   rw [hL₀ g]; exact Subtype.ext heq
                 have h2 := MulAction.injective g h1
                 exact (Finset.mem_erase.mp U.2).1 (congrArg Subtype.val h2),
                 (g • (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)).2⟩⟩
            invFun := fun U =>
              ⟨(g⁻¹ • (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)).1,
               Finset.mem_erase.mpr ⟨fun heq => by
                 have h1 : g⁻¹ • (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S) = g⁻¹ • L₀ := by
                   rw [hL₀ g⁻¹]; exact Subtype.ext heq
                 have h2 := MulAction.injective g⁻¹ h1
                 exact (Finset.mem_erase.mp U.2).1 (congrArg Subtype.val h2),
                 (g⁻¹ • (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)).2⟩⟩
            left_inv := fun U => Subtype.ext (by
              have h := inv_smul_smul g (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)
              exact congrArg (fun x : ↥S => x.1) h)
            right_inv := fun U => Subtype.ext (by
              have h := smul_inv_smul g (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)
              exact congrArg (fun x : ↥S => x.1) h) }
        map_one' := by
          apply Equiv.Perm.ext; intro U; apply Subtype.ext
          have h := one_smul G (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)
          exact congrArg (fun x : ↥S => x.1) h
        map_mul' := fun g₁ g₂ => by
          apply Equiv.Perm.ext; intro U; apply Subtype.ext
          have h := mul_smul g₁ g₂ (⟨U.1, Finset.mem_of_mem_erase U.2⟩ : ↥S)
          exact congrArg (fun x : ↥S => x.1) h }
    -- Show φ.ker ≤ K(G): if g fixes all of S', it fixes all of S (since it fixes L₀), and hence
    -- fixes every subgroup U ≤ G' (since |U| ∈ {1, p, p^2})!
    have hker : φ.ker ≤ derivedActionKernel G := by
      intro g hg U hU
      have hdvd : Nat.card ↥U ∣ p ^ 2 := hk ▸ Subgroup.card_dvd_of_le hU
      obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      interval_cases j
      · have hbot : U = ⊥ := Subgroup.card_eq_one.mp (by simpa using hj)
        rw [hbot]; intro u hu; rw [Subgroup.mem_bot] at hu; subst hu; simp
      · rw [pow_one] at hj
        have hUS : U ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, hj⟩
        have hfixU : g • (⟨U, hUS⟩ : ↥S) = ⟨U, hUS⟩ := by
          by_cases heq : U = L₀.1
          · exact (Subtype.ext heq : (⟨U, hUS⟩ : ↥S) = L₀) ▸ hL₀ g
          · have hmem : U ∈ S' := Finset.mem_erase.mpr ⟨heq, hUS⟩
            have h1 := Equiv.Perm.ext_iff.mp hg ⟨U, hmem⟩
            exact Subtype.ext (congrArg (fun x : ↥S' => x.1) h1)
        have hfixU_inv : g⁻¹ • (⟨U, hUS⟩ : ↥S) = ⟨U, hUS⟩ := by
          have := congrArg (fun x => g⁻¹ • x) hfixU
          simpa using this.symm
        intro u hu
        constructor
        · have : g * u * g⁻¹ ∈ (g • (⟨U, hUS⟩ : ↥S)).1 := ⟨u, hu, rfl⟩
          rwa [hfixU] at this
        · have : g⁻¹ * u * g ∈ (g⁻¹ • (⟨U, hUS⟩ : ↥S)).1 := ⟨u, hu, by simp [MulAut.conj_apply]⟩
          rwa [hfixU_inv] at this
      · have htop : U = commutator G := Subgroup.eq_of_le_of_card_ge hU (by rw [hj, hk])
        rw [htop]; intro u hu
        exact ⟨(inferInstance : (commutator G).Normal).conj_mem u hu g, by
          simpa using (inferInstance : (commutator G).Normal).conj_mem u hu g⁻¹⟩
    -- φ.range is a p-subgroup of Perm(S') (card p!), so |φ.range| ∣ p, hence cyclic p-group!
    have hrange_pg : IsPGroup p φ.range := hpg.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
    obtain ⟨m, hm⟩ := hrange_pg.exists_card_eq
    have hdvd_fact : p ^ m ∣ p.factorial := by
      have h1 : Nat.card ↥φ.range ∣ Nat.card (Equiv.Perm ↥S') := Subgroup.card_subgroup_dvd_card φ.range
      rw [hm, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, hS'_card] at h1
      exact h1
    have hm_le : m ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h2 : p ^ 2 ∣ p.factorial := (Nat.pow_dvd_pow p hgt).trans hdvd_fact
      have hfact : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred hp.ne_zero).symm
      rw [hfact, sq] at h2
      have hdvd_pred : p ∣ (p - 1).factorial := (Nat.mul_dvd_mul_iff_left hp.pos).mp h2
      have hle_pred : p ≤ p - 1 := (hp.dvd_factorial).mp hdvd_pred
      have hp_pos := hp.pos
      omega
    have hrange_cyc : IsCyclicPrimePower φ.range := by
      refine ⟨?_, p, hp, hrange_pg⟩
      interval_cases m
      · have h1 : Nat.card ↥φ.range ≤ 1 := by rw [hm]; simp
        haveI : Subsingleton φ.range := Finite.card_le_one_iff_subsingleton.mp h1
        exact isCyclic_of_subsingleton
      · rw [pow_one] at hm; exact isCyclic_of_prime_card hm
    let ψ : φ.range →* G ⧸ derivedActionKernel G :=
      (QuotientGroup.lift φ.ker (QuotientGroup.mk' (derivedActionKernel G)) (fun x hx =>
        (QuotientGroup.eq_one_iff x).mpr (hker hx))).comp
        (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
    have hψ_surj : Function.Surjective ψ := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedActionKernel G) q
      refine ⟨⟨φ g, g, rfl⟩, ?_⟩
      have h1 : (QuotientGroup.quotientKerEquivRange φ).symm ⟨φ g, g, rfl⟩ = QuotientGroup.mk g :=
        (MulEquiv.symm_apply_eq _).mpr rfl
      change (QuotientGroup.lift φ.ker (QuotientGroup.mk' (derivedActionKernel G))
        (fun x hx => (QuotientGroup.eq_one_iff x).mpr (hker hx)))
        ((QuotientGroup.quotientKerEquivRange φ).symm ⟨φ g, g, rfl⟩) = _
      rw [h1]; rfl
    exact isCyclicPrimePower_of_surjective hrange_cyc ψ hψ_surj

/-- Helper: any finite `p`-group acting faithfully on a set of size `≤ p` is abelian. -/
private theorem comm_of_faithful_card_le_prime {H β : Type*} [Group H] [Finite H] [Finite β]
    [MulAction H β] {p : ℕ} (hp : p.Prime) (hpgH : IsPGroup p H)
    (hfaithH : FaithfulSMul H β) (hle : Nat.card β ≤ p) :
    ∀ x y : H, x * y = y * x := by
  haveI : Fact p.Prime := ⟨hp⟩
  let φ : H →* Equiv.Perm β := MulAction.toPermHom H β
  have hinj : Function.Injective φ := fun x y hxy =>
    hfaithH.eq_of_smul_eq_smul (fun b => Equiv.Perm.ext_iff.mp hxy b)
  obtain ⟨j, hj⟩ := hpgH.exists_card_eq
  have hdvd_fact : p ^ j ∣ (Nat.card β).factorial := by
    have h1 : Nat.card H = Nat.card ↥φ.range :=
      Nat.card_congr (Equiv.ofBijective (fun x => (⟨φ x, x, rfl⟩ : ↥φ.range))
        ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
    have h2 := Subgroup.card_subgroup_dvd_card φ.range
    rw [← h1, hj, Nat.card_perm] at h2
    exact h2
  have hj_le : j ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h2 : p ^ 2 ∣ p.factorial :=
      ((Nat.pow_dvd_pow p hgt).trans hdvd_fact).trans (Nat.factorial_dvd_factorial hle)
    have hfact : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred hp.ne_zero).symm
    rw [hfact, sq] at h2
    have hle_pred : p ≤ p - 1 := (hp.dvd_factorial).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp h2)
    have hp_pos := hp.pos
    omega
  have hcycH : IsCyclic H := by
    interval_cases j
    · have h1 : Nat.card H ≤ 1 := by rw [hj]; simp
      haveI : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp h1
      exact isCyclic_of_subsingleton
    · rw [pow_one] at hj; exact isCyclic_of_prime_card hj
  intro x y
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  rw [← zpow_add, add_comm, zpow_add]

/-- **Theorem 5(d):** Every finite `p`-group admitting a faithful transitive permutation action
    of degree `≤ p^2` satisfies Ingleton. -/
theorem thm_derived_action_d {G α : Type*} [Group G] [Finite G] [Finite α] [Nonempty α]
    [MulAction G α] {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p G)
    (hfaith : FaithfulSMul G α) (htrans : MulAction.IsPretransitive G α)
    (hdeg : Nat.card α ≤ p ^ 2) : GroupSatisfiesIngleton G := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hcard_orb : Nat.card α ∣ Nat.card G := by
    have h1 : MulAction.orbit G a₀ = Set.univ := Set.eq_univ_iff_forall.mpr (fun b =>
      let ⟨g, hg⟩ := htrans.exists_smul_eq a₀ b; ⟨g, hg⟩)
    have h2 := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G a₀)
    rw [h1, Nat.card_coe_set_eq, Set.ncard_univ] at h2
    rw [h2]
    exact Subgroup.index_dvd_card (MulAction.stabilizer G a₀)
  obtain ⟨m, hm⟩ := hpg.exists_card_eq
  rw [hm] at hcard_orb
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hcard_orb
  have hk_le : k ≤ 2 := by rw [hk] at hdeg; exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hdeg
  interval_cases k
  · have hab := comm_of_faithful_card_le_prime hp hpg hfaith (by rw [hk]; simp [hp.one_le])
    intro G₁ G₂ G₃ G₄
    exact lem_basic_1 G₁ G₂ G₃ G₄ (card_sup_mul_card_inf_le_of_commute (fun a _ b _ => hab a b))
  · have hab := comm_of_faithful_card_le_prime hp hpg hfaith (by rw [hk]; simp)
    intro G₁ G₂ G₃ G₄
    exact lem_basic_1 G₁ G₂ G₃ G₄ (card_sup_mul_card_inf_le_of_commute (fun a _ b _ => hab a b))
  · let S := MulAction.stabilizer G a₀
    have hS_idx : S.index = p ^ 2 := by
      have h1 : MulAction.orbit G a₀ = Set.univ := Set.eq_univ_iff_forall.mpr (fun b =>
        let ⟨g, hg⟩ := htrans.exists_smul_eq a₀ b; ⟨g, hg⟩)
      have h2 := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G a₀)
      rw [h1, Nat.card_coe_set_eq, Set.ncard_univ, hk] at h2
      exact h2.symm
    have hS_lt : S < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop; rw [htop, Subgroup.index_top] at hS_idx
      nlinarith [hp.two_le]
    have hexM : ∃ M : Subgroup G, S ≤ M ∧ M.Normal ∧ M.index = p := by
      classical
      letI : Fintype (Subgroup G) := Fintype.ofFinite _
      let C : Finset (Subgroup G) := Finset.univ.filter (fun K : Subgroup G => S ≤ K ∧ K < ⊤)
      have hCne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hS_lt⟩⟩
      obtain ⟨M, hMC, hMmax⟩ := C.exists_max_image (fun K => Nat.card ↥K) hCne
      have hSM : S ≤ M := (Finset.mem_filter.mp hMC).2.1
      have hMlt : M < ⊤ := (Finset.mem_filter.mp hMC).2.2
      have hMcoat : IsCoatom M := by
        refine ⟨hMlt.ne, fun K hMK => ?_⟩
        by_contra hKne
        have hKC : K ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSM.trans hMK.le, lt_top_iff_ne_top.mpr hKne⟩
        have hle := hMmax K hKC
        have hlt : Nat.card ↥M < Nat.card ↥K := by
          have hdvd := Subgroup.card_dvd_of_le hMK.le
          have hle' := Nat.le_of_dvd Nat.card_pos hdvd
          have hne' : Nat.card ↥M ≠ Nat.card ↥K := fun heq =>
            hMK.ne (Subgroup.eq_of_le_of_card_ge hMK.le heq.ge)
          omega
        omega
      haveI : Group.IsNilpotent G := hpg.isNilpotent
      have hMnorm : M.Normal := (Group.isNilpotent_of_finite_tfae.out 1 3 rfl rfl).mp inferInstance M hMcoat
      have hMidx : M.index = p := by
        -- G ⧸ M is a nontrivial finite p-group with no proper nontrivial subgroup, hence has order p!
        have hQpg : IsPGroup p (G ⧸ M) := hpg.of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
        obtain ⟨j, hj⟩ := hQpg.exists_card_eq
        have hjpos : 0 < j := by
          by_contra h0; push Not at h0
          have hj0 : j = 0 := Nat.le_zero.mp h0
          rw [hj0, pow_zero] at hj
          have : M = ⊤ := Subgroup.index_eq_one.mp hj
          exact hMlt.ne this
        have hj_eq : j = 1 := by
          by_contra hne1
          have hj2 : 2 ≤ j := by omega
          have hdvd_p : p ∣ Nat.card (G ⧸ M) := by rw [hj]; exact dvd_pow_self p (by omega)
          haveI : Fintype (G ⧸ M) := Fintype.ofFinite _
          obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card (G := G ⧸ M) p
            (by rwa [← Nat.card_eq_fintype_card])
          let L : Subgroup (G ⧸ M) := Subgroup.zpowers q
          have hLcard : Nat.card ↥L = p := by rw [Nat.card_zpowers, hq_ord]
          let K : Subgroup G := L.comap (QuotientGroup.mk' M)
          have hMK : M < K := by
            refine lt_of_le_of_ne (fun m hm => by
              change QuotientGroup.mk m ∈ L
              rw [(QuotientGroup.eq_one_iff m).mpr hm]; exact L.one_mem) (fun heq => ?_)
            obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective M q
            have hxK : x ∈ K := by change QuotientGroup.mk' M x ∈ L; rw [hx]; exact Subgroup.mem_zpowers q
            rw [← heq] at hxK
            have hq1 : q = 1 := by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxK
            rw [hq1, orderOf_one] at hq_ord
            exact hp.ne_one hq_ord.symm
          have hKtop : K = ⊤ := hMcoat.2 K hMK
          have hLtop : L = ⊤ := by
            rw [eq_top_iff]; intro y _
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
            exact (hKtop ▸ Subgroup.mem_top x : x ∈ K)
          rw [hLtop, Subgroup.card_top, hj] at hLcard
          have : p ^ j = p ^ 1 := by rw [pow_one]; exact hLcard
          exact hne1 (Nat.pow_right_injective hp.two_le this)
        rw [hj_eq, pow_one] at hj
        exact hj
      exact ⟨M, hSM, hMnorm, hMidx⟩
    obtain ⟨M, hSM, hMnorm, hMidx⟩ := hexM
    have hM_ab : IsAbelianSubgroup M := by
      intro x hx y hy
      apply hfaith.eq_of_smul_eq_smul
      intro b
      let O := MulAction.orbit M b
      obtain ⟨g, rfl⟩ := htrans.exists_smul_eq a₀ b
      have hcardO : Nat.card ↥O = p := by
        have h1 := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer M (g • a₀))
        rw [h1]
        have hstab_card : Nat.card ↥(MulAction.stabilizer M (g • a₀)) = Nat.card ↥S := by
          refine Nat.card_congr
            ⟨fun m => ⟨g⁻¹ * m.1.1 * g, by
                change (g⁻¹ * m.1.1 * g) • a₀ = a₀
                have hm2 : m.1.1 • (g • a₀) = g • a₀ := m.2
                rw [mul_smul, mul_smul, hm2, inv_smul_smul]⟩,
             fun s => ⟨⟨g * s.1 * g⁻¹, hMnorm.conj_mem s.1 (hSM s.2) g⟩, by
                change (g * s.1 * g⁻¹) • (g • a₀) = g • a₀
                have hs2 : s.1 • a₀ = a₀ := s.2
                rw [mul_smul, mul_smul, inv_smul_smul, hs2]⟩, ?_, ?_⟩
          · intro ⟨⟨m, _⟩, _⟩; apply Subtype.ext; apply Subtype.ext; group
          · intro ⟨s, _⟩; apply Subtype.ext; group
        have hM_mul := Subgroup.index_mul_card M
        have hS_mul := Subgroup.index_mul_card S
        have hO_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer M (g • a₀))
        rw [hMidx] at hM_mul
        rw [hS_idx] at hS_mul
        rw [hstab_card] at hO_mul
        have hSpos : 0 < Nat.card ↥S := Nat.card_pos
        have hMpos : Nat.card ↥M = p * Nat.card ↥S := by
          have : p * Nat.card ↥M = p * (p * Nat.card ↥S) := by
            calc p * Nat.card ↥M = Nat.card G := hM_mul
              _ = p ^ 2 * Nat.card ↥S := hS_mul.symm
              _ = p * (p * Nat.card ↥S) := by ring
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        rw [hMpos] at hO_mul
        exact Nat.eq_of_mul_eq_mul_right hSpos hO_mul.symm
      let φO : M →* Equiv.Perm ↥O := MulAction.toPermHom M ↥O
      letI : MulAction φO.range ↥O :=
        { smul := fun f u => f.1 u
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl }
      have hfaithO : FaithfulSMul φO.range ↥O :=
        ⟨fun h => Subtype.ext (Equiv.Perm.ext h)⟩
      have habO := comm_of_faithful_card_le_prime hp
        ((hpg.to_subgroup M).of_surjective φO.rangeRestrict φO.rangeRestrict_surjective) hfaithO hcardO.le
      have hcommO := habO ⟨φO ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩ ⟨φO ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩
      have hact := Equiv.Perm.ext_iff.mp (Subtype.ext_iff.mp hcommO)
        ⟨g • a₀, MulAction.mem_orbit_self (g • a₀)⟩
      rw [mul_smul, mul_smul]
      exact Subtype.ext_iff.mp hact
    have hQ_card : Nat.card (G ⧸ M) = p := hMidx
    have hQ_cp : IsCyclicPrimePower (G ⧸ M) :=
      ⟨isCyclic_of_prime_card hQ_card, p, hp,
        hpg.of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)⟩
    exact thm_derived_action_b M hM_ab hQ_cp

/-- Corollary of Theorem 5(d): in any minimal `p`-group violator, every subgroup `Gᵢ` in an
    offender has index at least `p^3`. -/
theorem thm_derived_action_d_index {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpg : IsPGroup p G) (hmin : IsMinimalViolator G)
    {G₁ G₂ G₃ G₄ : Subgroup G} (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    p ^ 3 ≤ G₁.index ∧ p ^ 3 ≤ G₂.index ∧ p ^ 3 ≤ G₃.index ∧ p ^ 3 ≤ G₄.index := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hidx : ∀ (i : Fin 4), p ^ 3 ≤ ([G₁, G₂, G₃, G₄].get i).index := by
    intro i
    set X := [G₁, G₂, G₃, G₄].get i
    obtain ⟨m, hm⟩ := hpg.exists_card_eq
    have hdvd : X.index ∣ p ^ m := hm ▸ Subgroup.index_dvd_card X
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    by_contra hlt; push Not at hlt
    have hk_le : k ≤ 2 := by
      have : p ^ k < p ^ 3 := hk ▸ hlt
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp this
      omega
    -- G acts transitively on G ⧸ X, and the kernel of this action is core(X) ≤ X, which is normal
    -- in G, hence trivial by Lemma 2! Thus the action is faithful of degree ≤ p^2!
    let φ := MulAction.toPermHom G (G ⧸ X)
    have hker_le : φ.ker ≤ X := by
      intro g hg
      have h1 := Equiv.Perm.ext_iff.mp hg (QuotientGroup.mk (1 : G))
      change (QuotientGroup.mk (g * 1) : G ⧸ X) = QuotientGroup.mk (1 : G) at h1
      rw [mul_one, QuotientGroup.eq] at h1
      simpa using h1
    have hker_bot : φ.ker = ⊥ := by
      fin_cases i
      · exact lem_quotient_core_free hmin hoff (Or.inl hker_le)
      · exact lem_quotient_core_free hmin hoff (Or.inr (Or.inl hker_le))
      · exact lem_quotient_core_free hmin hoff (Or.inr (Or.inr (Or.inl hker_le)))
      · exact lem_quotient_core_free hmin hoff (Or.inr (Or.inr (Or.inr hker_le)))
    have hfaith : FaithfulSMul G (G ⧸ X) := by
      constructor
      intro g₁ g₂ h
      have hmem : g₁ * g₂⁻¹ ∈ φ.ker := by
        ext q
        change (g₁ * g₂⁻¹) • q = q
        rw [mul_smul, h (g₂⁻¹ • q), smul_inv_smul]
      rw [hker_bot, Subgroup.mem_bot] at hmem
      exact eq_of_mul_inv_eq_one hmem
    have hdeg : Nat.card (G ⧸ X) ≤ p ^ 2 := by
      change X.index ≤ p ^ 2
      rw [hk]; exact Nat.pow_le_pow_right hp.pos hk_le
    exact hoff (thm_derived_action_d hp hpg hfaith inferInstance hdeg G₁ G₂ G₃ G₄)
  exact ⟨hidx 0, hidx 1, hidx 2, hidx 3⟩

end DerivedAction

/-! ### Proposition 1 (`prop:bn`): Boston–Nan involution construction obstruction -/

section BostonNan

variable {H : Type*} [Group H] [Finite H]

/-- The fixed-point subgroup `F = Fix(φ) = {h ∈ H | φ h = h}`. -/
def fixSubgroup (φ : H ≃* H) : Subgroup H where
  carrier := {h | φ h = h}
  one_mem' := map_one φ
  mul_mem' := fun {a b} ha hb => by
    change φ (a * b) = a * b; rw [map_mul]; exact congrArg₂ (· * ·) ha hb
  inv_mem' := fun {a} ha => by
    change φ a⁻¹ = a⁻¹; rw [map_inv]; exact congrArg Inv.inv ha

/-- The Boston–Nan quadruple inside `H × H`. -/
def bnG1 (H : Type*) [Group H] : Subgroup (H × H) where
  carrier := {p | p.1 = p.2}
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by
    change a.1 * b.1 = a.2 * b.2; exact congrArg₂ (· * ·) ha hb
  inv_mem' := fun {a} ha => by
    change a.1⁻¹ = a.2⁻¹; exact congrArg Inv.inv ha

def bnG2 (φ : H ≃* H) : Subgroup (H × H) where
  carrier := {p | p.2 = φ p.1}
  one_mem' := (map_one φ).symm
  mul_mem' := fun {a b} ha hb => by
    change a.2 * b.2 = φ (a.1 * b.1); rw [map_mul]; exact congrArg₂ (· * ·) ha hb
  inv_mem' := fun {a} ha => by
    change a.2⁻¹ = φ a.1⁻¹; rw [map_inv]; exact congrArg Inv.inv ha

def bnG3 (K₁ : Subgroup H) : Subgroup (H × H) := K₁.prod K₁
def bnG4 (K₂ : Subgroup H) : Subgroup (H × H) := K₂.prod K₂

/-- **Proposition 1 (ratio formula):** The Boston–Nan quadruple `(G₁, G₂, G₃, G₄)` in `H × H`
    has exact Ingleton ratio `((|K₁ K₂| / |H|)^2) * |F| / (|F ∩ K₁| * |F ∩ K₂|)`. -/
theorem prop_bn_ratio (φ : H ≃* H) (K₁ K₂ : Subgroup H)
    (hK1 : ∀ k ∈ K₁, φ k ∈ K₁) (hK2 : ∀ k ∈ K₂, φ k ∈ K₂) :
    let F := fixSubgroup φ
    ingletonRatio (bnG1 H) (bnG2 φ) (bnG3 K₁) (bnG4 K₂) =
      (((Nat.card ↥K₁ * Nat.card ↥K₂ : ℕ) : ℚ) /
        ((Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) : ℚ)) ^ 2 *
      ((Nat.card ↥F : ℚ) / ((Nat.card ↥(F ⊓ K₁) * Nat.card ↥(F ⊓ K₂) : ℕ) : ℚ)) := by
  intro F
  have c1 : Nat.card ↥(bnG1 H) = Nat.card H :=
    Nat.card_congr ⟨fun x => x.1.1, fun h => ⟨(h, h), rfl⟩,
      fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl h), fun _ => rfl⟩
  have c2 : Nat.card ↥(bnG2 φ) = Nat.card H :=
    Nat.card_congr ⟨fun x => x.1.1, fun h => ⟨(h, φ h), rfl⟩,
      fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl h.symm), fun _ => rfl⟩
  have c12 : Nat.card ↥(bnG1 H ⊓ bnG2 φ) = Nat.card ↥F :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, by have h1 : x.1.1 = x.1.2 := x.2.1; have h2 : x.1.2 = φ x.1.1 := x.2.2; exact (h1.trans h2).symm⟩,
      fun f => ⟨(f.1, f.1), rfl, f.2.symm⟩,
      fun ⟨⟨a, b⟩, h1, _⟩ => Subtype.ext (Prod.ext rfl h1), fun ⟨_, _⟩ => rfl⟩
  have c13 : Nat.card ↥(bnG1 H ⊓ bnG3 K₁) = Nat.card ↥K₁ :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, x.2.2.1⟩, fun k => ⟨(k.1, k.1), rfl, k.2, k.2⟩,
      fun ⟨⟨a, b⟩, h1, _⟩ => Subtype.ext (Prod.ext rfl h1), fun ⟨_, _⟩ => rfl⟩
  have c14 : Nat.card ↥(bnG1 H ⊓ bnG4 K₂) = Nat.card ↥K₂ :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, x.2.2.1⟩, fun k => ⟨(k.1, k.1), rfl, k.2, k.2⟩,
      fun ⟨⟨a, b⟩, h1, _⟩ => Subtype.ext (Prod.ext rfl h1), fun ⟨_, _⟩ => rfl⟩
  have c23 : Nat.card ↥(bnG2 φ ⊓ bnG3 K₁) = Nat.card ↥K₁ :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, x.2.2.1⟩, fun k => ⟨(k.1, φ k.1), rfl, k.2, hK1 k.1 k.2⟩,
      fun ⟨⟨a, b⟩, h1, _⟩ => Subtype.ext (Prod.ext rfl h1.symm), fun ⟨_, _⟩ => rfl⟩
  have c24 : Nat.card ↥(bnG2 φ ⊓ bnG4 K₂) = Nat.card ↥K₂ :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, x.2.2.1⟩, fun k => ⟨(k.1, φ k.1), rfl, k.2, hK2 k.1 k.2⟩,
      fun ⟨⟨a, b⟩, h1, _⟩ => Subtype.ext (Prod.ext rfl h1.symm), fun ⟨_, _⟩ => rfl⟩
  have c34 : Nat.card ↥(bnG3 K₁ ⊓ bnG4 K₂) = Nat.card ↥(K₁ ⊓ K₂) * Nat.card ↥(K₁ ⊓ K₂) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ⟨fun x => (⟨x.1.1, x.2.1.1, x.2.2.1⟩, ⟨x.1.2, x.2.1.2, x.2.2.2⟩),
      fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2.1, p.2.2.1⟩, ⟨p.1.2.2, p.2.2.2⟩⟩,
      fun ⟨⟨_, _⟩, _, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  have c123 : Nat.card ↥(bnG1 H ⊓ bnG2 φ ⊓ bnG3 K₁) = Nat.card ↥(F ⊓ K₁) :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, (x.2.1.1.trans x.2.1.2).symm, x.2.2.1⟩,
      fun f => ⟨(f.1, f.1), ⟨rfl, f.2.1.symm⟩, f.2.2, f.2.2⟩,
      fun ⟨⟨a, b⟩, ⟨h1, _⟩, _⟩ => Subtype.ext (Prod.ext rfl h1), fun ⟨_, _⟩ => rfl⟩
  have c124 : Nat.card ↥(bnG1 H ⊓ bnG2 φ ⊓ bnG4 K₂) = Nat.card ↥(F ⊓ K₂) :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, (x.2.1.1.trans x.2.1.2).symm, x.2.2.1⟩,
      fun f => ⟨(f.1, f.1), ⟨rfl, f.2.1.symm⟩, f.2.2, f.2.2⟩,
      fun ⟨⟨a, b⟩, ⟨h1, _⟩, _⟩ => Subtype.ext (Prod.ext rfl h1), fun ⟨_, _⟩ => rfl⟩
  unfold ingletonRatio
  rw [c12, c13, c14, c23, c24, c1, c2, c34, c123, c124]
  push_cast
  have hH0 : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hD0 : (Nat.card ↥(K₁ ⊓ K₂) : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := ↥(K₁ ⊓ K₂))).ne'
  have h10 : (Nat.card ↥(F ⊓ K₁) : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := ↥(F ⊓ K₁))).ne'
  have h20 : (Nat.card ↥(F ⊓ K₂) : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := ↥(F ⊓ K₂))).ne'
  field_simp [hH0, hD0, h10, h20]

/-- **Proposition 1(a):** If `H = K₁ K₂`, then `|F| ≤ |F ∩ K₁| * |F ∩ K₂|` and `R ≤ 1`. -/
theorem prop_bn_a (φ : H ≃* H) (K₁ K₂ : Subgroup H)
    (hK1 : ∀ k ∈ K₁, φ k ∈ K₁) (hK2 : ∀ k ∈ K₂, φ k ∈ K₂)
    (hprod : ∀ h : H, ∃ k₁ ∈ K₁, ∃ k₂ ∈ K₂, h = k₁ * k₂) :
    let F := fixSubgroup φ
    Nat.card ↥F ≤ Nat.card ↥(F ⊓ K₁) * Nat.card ↥(F ⊓ K₂) ∧
    ingletonRatio (bnG1 H) (bnG2 φ) (bnG3 K₁) (bnG4 K₂) ≤ 1 := by
  intro F
  classical
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype ↥K₁ := Fintype.ofFinite _
  letI : Fintype ↥K₂ := Fintype.ofFinite _
  letI : Fintype ↥F := Fintype.ofFinite _
  let D : Subgroup H := K₁ ⊓ K₂
  -- Every f ∈ F factors as f = k₁ * k₂; map f to the left coset k₁ * D in K₁ ⧸ (D.subgroupOf K₁)
  -- Even simpler: map `(f, d) ∈ F × D` to `k₁ * d ∈ S := {x ∈ K₁ | x⁻¹ * φ x ∈ D}`?
  -- Better: count pairs `(k₁, k₂) ∈ K₁ × K₂` with `k₁ * k₂ ∈ F`!
  -- Each `f ∈ F` has `|D|` factorizations `f = k₁ * k₂` (since `k₁ k₂ = k₁' k₂'` iff `k₁⁻¹ k₁' = k₂ k₂'⁻¹ ∈ D`).
  -- On the other hand, if `k₁ * k₂ ∈ F`, then `k₁⁻¹ * φ k₁ = k₂ * (φ k₂)⁻¹ ∈ D`!
  -- Wait: for fixed `k₁ ∈ K₁` with `k₁⁻¹ * φ k₁ ∈ D`, how many `k₂ ∈ K₂` satisfy `k₁ * k₂ ∈ F`?
  -- If `k₁ * k₂ ∈ F` and `k₁ * k₂' ∈ F`, then `k₂⁻¹ * k₂' = (k₁ * k₂)⁻¹ * (k₁ * k₂') ∈ F ⊓ K₂`!
  -- So each such `k₁` has at most `|F ⊓ K₂|` partners `k₂ ∈ K₂`!
  -- And how many `k₁ ∈ K₁` satisfy `k₁⁻¹ * φ k₁ ∈ D`? The map `x ↦ x⁻¹ * φ x` on `K₁` has fibers
  -- equal to right cosets of `F ⊓ K₁` (if `x⁻¹ φ x = y⁻¹ φ y`, then `φ(x y⁻¹) = x y⁻¹ ∈ F ⊓ K₁`),
  -- so at most `|D| * |F ⊓ K₁|` elements `k₁ ∈ K₁` satisfy `k₁⁻¹ * φ k₁ ∈ D`!
  -- Combining: `|F| * |D| = #{(k₁, k₂) : k₁ * k₂ ∈ F} ≤ (|D| * |F ⊓ K₁|) * |F ⊓ K₂|`!
  -- Cancel `|D|` to get `|F| ≤ |F ⊓ K₁| * |F ⊓ K₂|`!!
  -- OMG THAT DOUBLE-COUNTING PROOF AVOIDS QUOTIENT COSETS COMPLETELY!
  let P : Finset (↥K₁ × ↥K₂) := Finset.univ.filter (fun p => p.1.1 * p.2.1 ∈ F)
  -- Lower bound: |P| = |F| * |D|
  have hP_card : P.card = Nat.card ↥F * Nat.card ↥D := by
    letI : Fintype ↥D := Fintype.ofFinite _
    have hfib : ∀ f : ↥F, (P.filter (fun p => p.1.1 * p.2.1 = f.1)).card = Fintype.card ↥D := by
      intro f
      obtain ⟨k₁, hk₁, k₂, hk₂, hf⟩ := hprod f.1
      refine Finset.card_bij
        (fun p hp => (⟨k₁⁻¹ * p.1.1, K₁.mul_mem (K₁.inv_mem hk₁) p.1.2, by
          have heq : p.1.1 * p.2.1 = k₁ * k₂ := by
            rw [← hf]; exact (Finset.mem_filter.mp hp).2
          have h' : k₁⁻¹ * p.1.1 = k₂ * p.2.1⁻¹ := by
            calc k₁⁻¹ * p.1.1 = k₁⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
              _ = k₁⁻¹ * (k₁ * k₂) * p.2.1⁻¹ := by rw [heq]
              _ = k₂ * p.2.1⁻¹ := by group
          rw [h']; exact K₂.mul_mem hk₂ (K₂.inv_mem p.2.2)⟩ : ↥D))
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1.1 * p₁.2.1 = k₁ * k₂ := by rw [← hf]; exact (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1.1 * p₂.2.1 = k₁ * k₂ := by rw [← hf]; exact (Finset.mem_filter.mp hp₂).2
          have ha : p₁.1 = p₂.1 := Subtype.ext (mul_left_cancel (Subtype.ext_iff.mp heq))
          have hb : p₁.2 = p₂.2 := Subtype.ext (mul_left_cancel (a := p₁.1.1) (by rw [h1, ← h2, ha]))
          exact Prod.ext ha hb)
        (fun d _ => ⟨(⟨k₁ * d.1, K₁.mul_mem hk₁ d.2.1⟩, ⟨d.1⁻¹ * k₂, K₂.mul_mem (K₂.inv_mem d.2.2) hk₂⟩),
          by
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have : k₁ * d.1 * (d.1⁻¹ * k₂) = f.1 := by rw [hf]; group
              rw [this]; exact f.2
            · rw [hf]; group,
          Subtype.ext (by group)⟩)
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ↥K₁ × ↥K₂ => if h : p.1.1 * p.2.1 ∈ F then (⟨p.1.1 * p.2.1, h⟩ : ↥F) else 1)
      (s := P) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hfib' : ∀ f ∈ (Finset.univ : Finset ↥F),
        (P.filter (fun p => (if h : p.1.1 * p.2.1 ∈ F then (⟨p.1.1 * p.2.1, h⟩ : ↥F) else 1) = f)).card =
          Fintype.card ↥D := by
      intro f _
      rw [← hfib f]
      congr 1; ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, heq⟩
        have hmem : p.1.1 * p.2.1 ∈ F := (Finset.mem_filter.mp hp).2
        simp only [dif_pos hmem] at heq
        exact ⟨hp, Subtype.ext_iff.mp heq⟩
      · rintro ⟨hp, heq⟩
        have hmem : p.1.1 * p.2.1 ∈ F := (Finset.mem_filter.mp hp).2
        refine ⟨hp, ?_⟩
        rw [dif_pos hmem]
        exact Subtype.ext heq
    rw [hsum, Finset.sum_congr rfl hfib', Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  -- Upper bound: |P| ≤ |S₁| * |F ⊓ K₂| where S₁ = {x : K₁ | x⁻¹ * φ x ∈ D}, and |S₁| ≤ |D| * |F ⊓ K₁|
  let S₁ : Finset ↥K₁ := Finset.univ.filter (fun x => x.1⁻¹ * φ x.1 ∈ D)
  have hP_le : P.card ≤ S₁.card * Nat.card ↥(F ⊓ K₂) := by
    have hmaps : ∀ p ∈ P, p.1 ∈ S₁ := by
      intro p hp
      have hmemF : p.1.1 * p.2.1 ∈ F := (Finset.mem_filter.mp hp).2
      have hφ : φ p.1.1 * φ p.2.1 = p.1.1 * p.2.1 := by simpa [F, fixSubgroup] using hmemF
      have heq : p.1.1⁻¹ * φ p.1.1 = p.2.1 * (φ p.2.1)⁻¹ := by
        calc p.1.1⁻¹ * φ p.1.1 = p.1.1⁻¹ * (φ p.1.1 * φ p.2.1) * (φ p.2.1)⁻¹ := by group
          _ = p.1.1⁻¹ * (p.1.1 * p.2.1) * (φ p.2.1)⁻¹ := by rw [hφ]
          _ = p.2.1 * (φ p.2.1)⁻¹ := by group
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, K₁.mul_mem (K₁.inv_mem p.1.2) (hK1 p.1.1 p.1.2),
        heq ▸ K₂.mul_mem p.2.2 (K₂.inv_mem (hK2 p.2.1 p.2.2))⟩
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P) (t := S₁) hmaps
    rw [hsum]
    have hfib : ∀ x ∈ S₁, (P.filter (fun p => p.1 = x)).card ≤ Nat.card ↥(F ⊓ K₂) := by
      intro x _
      by_cases hne : (P.filter (fun p => p.1 = x)).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hp₀P : p₀ ∈ P := (Finset.mem_filter.mp hp₀).1
        have hp₀1 : p₀.1 = x := (Finset.mem_filter.mp hp₀).2
        letI : Fintype ↥(F ⊓ K₂) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_le_card_of_injOn
          (fun p =>
            if hp : p ∈ P ∧ p.1 = x then
              (⟨p₀.2.1⁻¹ * p.2.1, by
                have h1 : x.1 * p₀.2.1 ∈ F := hp₀1 ▸ (Finset.mem_filter.mp hp₀P).2
                have h2 : x.1 * p.2.1 ∈ F := hp.2 ▸ (Finset.mem_filter.mp hp.1).2
                have hmul : (x.1 * p₀.2.1)⁻¹ * (x.1 * p.2.1) = p₀.2.1⁻¹ * p.2.1 := by group
                exact ⟨hmul ▸ F.mul_mem (F.inv_mem h1) h2, K₂.mul_mem (K₂.inv_mem p₀.2.2) p.2.2⟩⟩ : ↥(F ⊓ K₂))
            else 1)
          (fun _ _ => Finset.mem_univ _) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁ ∈ P ∧ p₁.1 = x := Finset.mem_filter.mp hp₁
        have h2 : p₂ ∈ P ∧ p₂.1 = x := Finset.mem_filter.mp hp₂
        simp only [dif_pos h1, dif_pos h2] at heq
        have heq' : p₀.2.1⁻¹ * p₁.2.1 = p₀.2.1⁻¹ * p₂.2.1 := Subtype.ext_iff.mp heq
        exact Prod.ext (h1.2.trans h2.2.symm) (Subtype.ext (mul_left_cancel heq'))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    calc ∑ x ∈ S₁, (P.filter (fun p => p.1 = x)).card
        ≤ ∑ _x ∈ S₁, Nat.card ↥(F ⊓ K₂) := Finset.sum_le_sum hfib
      _ = S₁.card * Nat.card ↥(F ⊓ K₂) := by rw [Finset.sum_const, smul_eq_mul]
  have hS₁_le : S₁.card ≤ Nat.card ↥D * Nat.card ↥(F ⊓ K₁) := by
    letI : Fintype ↥D := Fintype.ofFinite _
    letI : Fintype ↥(F ⊓ K₁) := Fintype.ofFinite _
    let g : ↥K₁ → ↥D := fun x =>
      if h : x.1⁻¹ * φ x.1 ∈ D then ⟨x.1⁻¹ * φ x.1, h⟩ else 1
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := S₁) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [hsum]
    have hfib : ∀ d ∈ (Finset.univ : Finset ↥D),
        (S₁.filter (fun x => g x = d)).card ≤ Fintype.card ↥(F ⊓ K₁) := by
      intro d _
      by_cases hne : (S₁.filter (fun x => g x = d)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀S : x₀ ∈ S₁ := (Finset.mem_filter.mp hx₀).1
        have hx₀d : x₀.1⁻¹ * φ x₀.1 = d.1 := by
          have h1 := (Finset.mem_filter.mp hx₀).2
          have hmem : x₀.1⁻¹ * φ x₀.1 ∈ D := (Finset.mem_filter.mp hx₀S).2
          simp only [g, dif_pos hmem] at h1
          exact Subtype.ext_iff.mp h1
        rw [← Finset.card_univ]
        refine Finset.card_le_card_of_injOn
          (fun x =>
            if hx : x ∈ S₁ ∧ g x = d then
              (⟨x.1 * x₀.1⁻¹, by
                have hmem : x.1⁻¹ * φ x.1 ∈ D := (Finset.mem_filter.mp hx.1).2
                have hxd : x.1⁻¹ * φ x.1 = d.1 := by
                  have h1 := hx.2; simp only [g, dif_pos hmem] at h1; exact Subtype.ext_iff.mp h1
                have hφeq : φ (x.1 * x₀.1⁻¹) = x.1 * x₀.1⁻¹ := by
                  rw [map_mul, map_inv]
                  have h2 : φ x.1 = x.1 * d.1 := by rw [← hxd]; group
                  have h3 : φ x₀.1 = x₀.1 * d.1 := by rw [← hx₀d]; group
                  rw [h2, h3]; group
                exact ⟨hφeq, K₁.mul_mem x.2 (K₁.inv_mem x₀.2)⟩⟩ : ↥(F ⊓ K₁))
            else 1)
          (fun _ _ => Finset.mem_univ _) ?_
        intro x₁ hx₁ x₂ hx₂ heq
        have h1 := Finset.mem_filter.mp hx₁
        have h2 := Finset.mem_filter.mp hx₂
        simp only [dif_pos h1, dif_pos h2] at heq
        exact Subtype.ext (mul_right_cancel (Subtype.ext_iff.mp heq))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    calc ∑ d : ↥D, (S₁.filter (fun x => g x = d)).card
        ≤ ∑ _d : ↥D, Fintype.card ↥(F ⊓ K₁) := Finset.sum_le_sum hfib
      _ = Fintype.card ↥D * Fintype.card ↥(F ⊓ K₁) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Nat.card ↥D * Nat.card ↥(F ⊓ K₁) := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hF_le : Nat.card ↥F ≤ Nat.card ↥(F ⊓ K₁) * Nat.card ↥(F ⊓ K₂) := by
    have hDpos : 0 < Nat.card ↥D := Nat.card_pos
    have hmul : Nat.card ↥D * Nat.card ↥F ≤ Nat.card ↥D * (Nat.card ↥(F ⊓ K₁) * Nat.card ↥(F ⊓ K₂)) := by
      calc Nat.card ↥D * Nat.card ↥F = P.card := by rw [hP_card, mul_comm]
        _ ≤ S₁.card * Nat.card ↥(F ⊓ K₂) := hP_le
        _ ≤ (Nat.card ↥D * Nat.card ↥(F ⊓ K₁)) * Nat.card ↥(F ⊓ K₂) := Nat.mul_le_mul_right _ hS₁_le
        _ = Nat.card ↥D * (Nat.card ↥(F ⊓ K₁) * Nat.card ↥(F ⊓ K₂)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hDpos
  refine ⟨hF_le, ?_⟩
  rw [prop_bn_ratio φ K₁ K₂ hK1 hK2]
  have hK1K2 : Nat.card ↥K₁ * Nat.card ↥K₂ = Nat.card ↥(K₁ ⊓ K₂) * Nat.card H := by
    have hle := card_mul_card_le_card_mul_card_inf (H := K₁) (K := K₂) (L := ⊤) le_top le_top
    rw [Subgroup.card_top] at hle
    -- Also every h ∈ H is k₁ * k₂, so |H| * |D| ≤ |K₁| * |K₂|!
    have hge : Nat.card H * Nat.card ↥D ≤ Nat.card ↥K₁ * Nat.card ↥K₂ := by
      letI : Fintype ↥D := Fintype.ofFinite _
      have hfib : ∀ h : H, (Finset.univ.filter (fun p : ↥K₁ × ↥K₂ => p.1.1 * p.2.1 = h)).card =
          Fintype.card ↥D := by
        intro h
        obtain ⟨k₁, hk₁, k₂, hk₂, hh⟩ := hprod h
        refine Finset.card_bij
          (fun p hp => (⟨k₁⁻¹ * p.1.1, K₁.mul_mem (K₁.inv_mem hk₁) p.1.2, by
            have heq : p.1.1 * p.2.1 = k₁ * k₂ := by rw [← hh]; exact (Finset.mem_filter.mp hp).2
            have h' : k₁⁻¹ * p.1.1 = k₂ * p.2.1⁻¹ := by
              calc k₁⁻¹ * p.1.1 = k₁⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
                _ = k₁⁻¹ * (k₁ * k₂) * p.2.1⁻¹ := by rw [heq]
                _ = k₂ * p.2.1⁻¹ := by group
            rw [h']; exact K₂.mul_mem hk₂ (K₂.inv_mem p.2.2)⟩ : ↥D))
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            have h1 : p₁.1.1 * p₁.2.1 = k₁ * k₂ := by rw [← hh]; exact (Finset.mem_filter.mp hp₁).2
            have h2 : p₂.1.1 * p₂.2.1 = k₁ * k₂ := by rw [← hh]; exact (Finset.mem_filter.mp hp₂).2
            have ha : p₁.1 = p₂.1 := Subtype.ext (mul_left_cancel (Subtype.ext_iff.mp heq))
            have hb : p₁.2 = p₂.2 := Subtype.ext (mul_left_cancel (a := p₁.1.1) (by rw [h1, ← h2, ha]))
            exact Prod.ext ha hb)
          (fun d _ => ⟨(⟨k₁ * d.1, K₁.mul_mem hk₁ d.2.1⟩, ⟨d.1⁻¹ * k₂, K₂.mul_mem (K₂.inv_mem d.2.2) hk₂⟩),
            by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hh]; group⟩,
            Subtype.ext (by group)⟩)
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : ↥K₁ × ↥K₂ => p.1.1 * p.2.1)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_prod] at hsum
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hsum]
      rw [Finset.sum_congr rfl (fun h _ => hfib h), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact le_antisymm (by linarith) (by linarith)
  rw [hK1K2]
  have hden0 : ((Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) : ℚ) ≠ 0 := by
    have a : 0 < Nat.card ↥(K₁ ⊓ K₂) := Nat.card_pos
    have b : 0 < Nat.card H := Nat.card_pos
    positivity
  rw [div_self hden0, one_pow, one_mul]
  rw [div_le_one (by
    have a : 0 < Nat.card ↥(F ⊓ K₁) := Nat.card_pos
    have b : 0 < Nat.card ↥(F ⊓ K₂) := Nat.card_pos
    positivity)]
  exact_mod_cast hF_le

/-- **Proposition 1(b):** If `|H|` is odd, `φ^2 = 1`, and `φ` inverts `K₁` and `K₂`, then every
    left coset of `F` meets `K₁ K₂` in at most one element, so `|K₁ K₂| * |F| ≤ |H|` and
    `R(H, φ, K₁, K₂) ≤ 1 / |F| ≤ 1`. -/
theorem prop_bn_b (φ : H ≃* H) (K₁ K₂ : Subgroup H)
    (hodd : Odd (Nat.card H))
    (hinv1 : ∀ k ∈ K₁, φ k = k⁻¹) (hinv2 : ∀ k ∈ K₂, φ k = k⁻¹) :
    let F := fixSubgroup φ
    (∀ k₁ ∈ K₁, ∀ k₁' ∈ K₁, ∀ k₂ ∈ K₂, ∀ k₂' ∈ K₂, ∀ f ∈ F,
      k₁ * k₂ = k₁' * k₂' * f → f = 1) ∧
    (Nat.card ↥K₁ * Nat.card ↥K₂) * Nat.card ↥F ≤ Nat.card ↥(K₁ ⊓ K₂) * Nat.card H ∧
    ingletonRatio (bnG1 H) (bnG2 φ) (bnG3 K₁) (bnG4 K₂) ≤ 1 / (Nat.card ↥F : ℚ) ∧
    ingletonRatio (bnG1 H) (bnG2 φ) (bnG3 K₁) (bnG4 K₂) ≤ 1 := by
  intro F
  have hK1 : ∀ k ∈ K₁, φ k ∈ K₁ := fun k hk => (hinv1 k hk).symm ▸ K₁.inv_mem hk
  have hK2 : ∀ k ∈ K₂, φ k ∈ K₂ := fun k hk => (hinv2 k hk).symm ▸ K₂.inv_mem hk
  -- K₂ is abelian (since x ↦ x⁻¹ is a homomorphism on K₂)
  have hK2_ab : IsAbelianSubgroup K₂ := by
    intro a ha b hb
    have h1 := hinv2 (a * b) (K₂.mul_mem ha hb)
    rw [map_mul, hinv2 a ha, hinv2 b hb, mul_inv_rev] at h1
    have h2 := congrArg Inv.inv h1
    simpa [mul_inv_rev] using h2.symm
  -- Every element of H has odd order (since |H| is odd)
  have hodd_ord : ∀ x : H, Odd (orderOf x) := fun x =>
    Odd.of_dvd_nat hodd (orderOf_dvd_natCard x)
  -- In K₂, squaring is surjective: for any y ∈ K₂, y = (y ^ ((orderOf y + 1)/2))^2
  have hsq_K2 : ∀ y ∈ K₂, ∃ u ∈ K₂, u * u = y := by
    intro y hy
    obtain ⟨m, hm⟩ := hodd_ord y
    refine ⟨y ^ (m + 1), K₂.pow_mem hy (m + 1), ?_⟩
    rw [← pow_add]
    have : m + 1 + (m + 1) = orderOf y + 1 := by omega
    rw [this, pow_succ, pow_orderOf_eq_one, one_mul]
  -- Core coset uniqueness: k₁ * k₂ = k₁' * k₂' * f ⇒ f = 1
  have hcoset : ∀ k₁ ∈ K₁, ∀ k₁' ∈ K₁, ∀ k₂ ∈ K₂, ∀ k₂' ∈ K₂, ∀ f ∈ F,
      k₁ * k₂ = k₁' * k₂' * f → f = 1 := by
    intro k₁ hk₁ k₁' hk₁' k₂ hk₂ k₂' hk₂' f hf heq
    -- Rewrite f = k₂'⁻¹ * (k₁'⁻¹ * k₁) * k₂ = b₁ * a * b₂
    let a := k₁'⁻¹ * k₁
    let b₁ := k₂'⁻¹
    let b₂ := k₂
    have ha : a ∈ K₁ := K₁.mul_mem (K₁.inv_mem hk₁') hk₁
    have hb₁ : b₁ ∈ K₂ := K₂.inv_mem hk₂'
    have hb₂ : b₂ ∈ K₂ := hk₂
    have hf_eq : f = b₁ * a * b₂ := by
      calc f = (k₁' * k₂')⁻¹ * (k₁' * k₂' * f) := by group
        _ = (k₁' * k₂')⁻¹ * (k₁ * k₂) := by rw [← heq]
        _ = b₁ * a * b₂ := by simp [a, b₁, b₂, mul_assoc]
    obtain ⟨u, hu, hu2⟩ := hsq_K2 (b₁ * b₂) (K₂.mul_mem hb₁ hb₂)
    obtain ⟨v, hv, hv2⟩ := hsq_K2 (b₁ * b₂⁻¹) (K₂.mul_mem hb₁ (K₂.inv_mem hb₂))
    -- Show b₁ = u * v and b₂ = u * v⁻¹ (using commutativity of K₂ and odd order)
    have hodd_sq_inj : ∀ x ∈ K₂, ∀ y ∈ K₂, x * x = y * y → x = y := by
      intro x hx y hy hxy
      have hsq : (x * y⁻¹) ^ 2 = 1 := by
        rw [sq]
        have hc := hK2_ab x hx y⁻¹ (K₂.inv_mem hy)
        calc x * y⁻¹ * (x * y⁻¹) = x * (y⁻¹ * x) * y⁻¹ := by group
          _ = x * (x * y⁻¹) * y⁻¹ := by rw [hc.symm]
          _ = (x * x) * (y * y)⁻¹ := by group
          _ = 1 := by rw [hxy, mul_inv_cancel]
      have hdvd : orderOf (x * y⁻¹) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      have hodd' := hodd_ord (x * y⁻¹)
      have hord1 : orderOf (x * y⁻¹) = 1 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exact h1
        · exfalso; rw [h2] at hodd'; exact Nat.not_odd_iff_even.mpr even_two hodd'
      exact eq_of_mul_inv_eq_one (orderOf_eq_one_iff.mp hord1)
    have hb₁_eq : b₁ = u * v := by
      apply hodd_sq_inj b₁ hb₁ (u * v) (K₂.mul_mem hu hv)
      have hc := hK2_ab u hu v hv
      calc b₁ * b₁ = b₁ * (b₁ * b₂) * b₂⁻¹ := by
            calc b₁ * b₁ = b₁ * b₁ * (b₂ * b₂⁻¹) := by group
              _ = b₁ * (b₁ * b₂) * b₂⁻¹ := by group
        _ = (b₁ * b₂) * (b₁ * b₂⁻¹) := by
            calc b₁ * (b₁ * b₂) * b₂⁻¹ = b₁ * (b₂ * b₁) * b₂⁻¹ := by rw [hK2_ab b₁ hb₁ b₂ hb₂]
              _ = (b₁ * b₂) * (b₁ * b₂⁻¹) := by group
        _ = (u * u) * (v * v) := by rw [hu2, hv2]
        _ = u * (u * v) * v := by group
        _ = u * (v * u) * v := by rw [hc]
        _ = (u * v) * (u * v) := by group
    have hb₂_eq : b₂ = u * v⁻¹ := by
      apply hodd_sq_inj b₂ hb₂ (u * v⁻¹) (K₂.mul_mem hu (K₂.inv_mem hv))
      have hc := hK2_ab u hu v⁻¹ (K₂.inv_mem hv)
      calc b₂ * b₂ = (b₁ * b₂) * (b₁ * b₂⁻¹)⁻¹ := by
            calc b₂ * b₂ = b₂ * (b₁ * b₁⁻¹) * b₂ := by group
              _ = (b₂ * b₁) * (b₁⁻¹ * b₂) := by group
              _ = (b₁ * b₂) * (b₁⁻¹ * b₂) := by rw [hK2_ab b₂ hb₂ b₁ hb₁]
              _ = (b₁ * b₂) * (b₂ * b₁⁻¹) := by rw [hK2_ab b₁⁻¹ (K₂.inv_mem hb₁) b₂ hb₂]
              _ = (b₁ * b₂) * (b₁ * b₂⁻¹)⁻¹ := by group
        _ = (u * u) * (v * v)⁻¹ := by rw [hu2, hv2]
        _ = u * (u * v⁻¹) * v⁻¹ := by group
        _ = u * (v⁻¹ * u) * v⁻¹ := by rw [hc]
        _ = (u * v⁻¹) * (u * v⁻¹) := by group
    -- Let g = u * a * u, c = v * v ∈ K₂. Then f = v * g * v⁻¹!
    let g := u * a * u
    let c := v * v
    have hf_vgv : f = v * g * v⁻¹ := by
      rw [hf_eq, hb₁_eq, hb₂_eq]
      have hc := hK2_ab u hu v hv
      calc u * v * a * (u * v⁻¹) = (v * u) * a * (u * v⁻¹) := by rw [hc]
        _ = v * (u * a * u) * v⁻¹ := by group
    have hφg : φ g = g⁻¹ := by
      simp only [g, map_mul, hinv2 u hu, hinv1 a ha]; group
    have hcg : c * g * c⁻¹ = g⁻¹ := by
      have h1 : v * g * v⁻¹ = v⁻¹ * g⁻¹ * v := by
        calc v * g * v⁻¹ = f := hf_vgv.symm
          _ = φ f := hf.symm
          _ = φ (v * g * v⁻¹) := by rw [hf_vgv]
          _ = v⁻¹ * g⁻¹ * v := by simp [map_mul, map_inv, hinv2 v hv, hφg]
      calc c * g * c⁻¹ = v * (v * g * v⁻¹) * v⁻¹ := by simp [c, mul_assoc]
        _ = v * (v⁻¹ * g⁻¹ * v) * v⁻¹ := by rw [h1]
        _ = g⁻¹ := by group
    -- Therefore c^2 commutes with g: c^2 * g * c^{-2} = g
    have hc2g : c ^ 2 * g * (c ^ 2)⁻¹ = g := by
      calc c ^ 2 * g * (c ^ 2)⁻¹ = c * (c * g * c⁻¹) * c⁻¹ := by simp [sq, mul_assoc]
        _ = c * g⁻¹ * c⁻¹ := by rw [hcg]
        _ = (c * g * c⁻¹)⁻¹ := by group
        _ = (g⁻¹)⁻¹ := by rw [hcg]
        _ = g := inv_inv g
    -- Since c has odd order, c ∈ ⟨c^2⟩, so c commutes with g!
    obtain ⟨m, hm⟩ := hodd_ord c
    have hcm : c = (c ^ 2) ^ (m + 1) := by
      rw [← pow_mul]
      have : 2 * (m + 1) = orderOf c + 1 := by omega
      rw [this, pow_succ, pow_orderOf_eq_one, one_mul]
    have hcg_comm : c * g * c⁻¹ = g := by
      have hpow_comm : ∀ k : ℕ, (c ^ 2) ^ k * g * ((c ^ 2) ^ k)⁻¹ = g := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc (c ^ 2) ^ (k + 1) * g * ((c ^ 2) ^ (k + 1))⁻¹
              = c ^ 2 * ((c ^ 2) ^ k * g * ((c ^ 2) ^ k)⁻¹) * (c ^ 2)⁻¹ := by
                rw [pow_succ', mul_inv_rev]; group
            _ = c ^ 2 * g * (c ^ 2)⁻¹ := by rw [ih]
            _ = g := hc2g
      rw [hcm]; exact hpow_comm (m + 1)
    -- Hence g = g⁻¹, so g^2 = 1; since g has odd order, g = 1, hence f = 1!
    have hg2 : g ^ 2 = 1 := by
      have : g = g⁻¹ := hcg_comm.symm.trans hcg
      rw [sq]; conv_rhs => rw [← mul_inv_cancel g]; rw [← this]
    have hord_g : orderOf g = 1 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hg2
      have hodd' := hodd_ord g
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact h1
      · exfalso; rw [h2] at hodd'; exact Nat.not_odd_iff_even.mpr even_two hodd'
    have hg1 : g = 1 := orderOf_eq_one_iff.mp hord_g
    rw [hf_vgv, hg1]; group
  -- Now derive |K₁ K₂| * |F| ≤ |H| (in product form |K₁| * |K₂| * |F| ≤ |K₁ ∩ K₂| * |H|)
  have hcard_le : (Nat.card ↥K₁ * Nat.card ↥K₂) * Nat.card ↥F ≤ Nat.card ↥(K₁ ⊓ K₂) * Nat.card H := by
    classical
    letI : Fintype H := Fintype.ofFinite H
    letI : Fintype ↥K₁ := Fintype.ofFinite _
    letI : Fintype ↥K₂ := Fintype.ofFinite _
    letI : Fintype ↥F := Fintype.ofFinite _
    letI : Fintype ↥(K₁ ⊓ K₂) := Fintype.ofFinite _
    -- Map `(k₁, k₂, f) ∈ K₁ × K₂ × F` to `k₁ * k₂ * f ∈ H`: each fiber has size `≤ |K₁ ∩ K₂|`!
    -- Wait: if `k₁ * k₂ * f = k₁' * k₂' * f'`, then `k₁ * k₂ = k₁' * k₂' * (f' * f⁻¹)`, so by
    -- `hcoset`, `f' * f⁻¹ = 1`, hence `f = f'` AND `k₁ * k₂ = k₁' * k₂'`, so `k₁'⁻¹ * k₁ ∈ K₁ ⊓ K₂`!
    let φm : (↥K₁ × ↥K₂) × ↥F → H := fun p => p.1.1.1 * p.1.2.1 * p.2.1
    have hsum := Finset.card_eq_sum_card_fiberwise (f := φm) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod] at hsum
    have hfib : ∀ h : H, (Finset.univ.filter (fun p : (↥K₁ × ↥K₂) × ↥F => φm p = h)).card ≤
        Fintype.card ↥(K₁ ⊓ K₂) := by
      intro h
      by_cases hne : (Finset.univ.filter (fun p : (↥K₁ × ↥K₂) × ↥F => φm p = h)).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hp₀h : p₀.1.1.1 * p₀.1.2.1 * p₀.2.1 = h := (Finset.mem_filter.mp hp₀).2
        rw [← Finset.card_univ]
        refine Finset.card_le_card_of_injOn
          (fun p =>
            if hp : φm p = h then
              (⟨p₀.1.1.1⁻¹ * p.1.1.1, by
                have hp' : p.1.1.1 * p.1.2.1 * p.2.1 = h := hp
                have hf_eq : p.2.1 = p₀.2.1 := by
                  have hmul : p.1.1.1 * p.1.2.1 = p₀.1.1.1 * p₀.1.2.1 * (p₀.2.1 * p.2.1⁻¹) := by
                    calc p.1.1.1 * p.1.2.1 = (p.1.1.1 * p.1.2.1 * p.2.1) * p.2.1⁻¹ := by group
                      _ = h * p.2.1⁻¹ := by rw [hp']
                      _ = (p₀.1.1.1 * p₀.1.2.1 * p₀.2.1) * p.2.1⁻¹ := by rw [← hp₀h]
                      _ = p₀.1.1.1 * p₀.1.2.1 * (p₀.2.1 * p.2.1⁻¹) := by group
                  have h1 := hcoset p.1.1.1 p.1.1.2 p₀.1.1.1 p₀.1.1.2 p.1.2.1 p.1.2.2 p₀.1.2.1 p₀.1.2.2
                    (p₀.2.1 * p.2.1⁻¹) (F.mul_mem p₀.2.2 (F.inv_mem p.2.2)) hmul
                  exact (eq_of_mul_inv_eq_one h1).symm
                have hprod_eq : p.1.1.1 * p.1.2.1 = p₀.1.1.1 * p₀.1.2.1 :=
                  mul_right_cancel (b := p₀.2.1) (by rw [← hf_eq, hp', ← hp₀h, hf_eq])
                have h' : p₀.1.1.1⁻¹ * p.1.1.1 = p₀.1.2.1 * p.1.2.1⁻¹ := by
                  calc p₀.1.1.1⁻¹ * p.1.1.1 = p₀.1.1.1⁻¹ * (p.1.1.1 * p.1.2.1) * p.1.2.1⁻¹ := by group
                    _ = p₀.1.1.1⁻¹ * (p₀.1.1.1 * p₀.1.2.1) * p.1.2.1⁻¹ := by rw [hprod_eq]
                    _ = p₀.1.2.1 * p.1.2.1⁻¹ := by group
                exact ⟨K₁.mul_mem (K₁.inv_mem p₀.1.1.2) p.1.1.2, h' ▸ K₂.mul_mem p₀.1.2.2 (K₂.inv_mem p.1.2.2)⟩⟩ : ↥(K₁ ⊓ K₂))
            else 1)
          (fun _ _ => Finset.mem_univ _) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 : φm p₁ = h := (Finset.mem_filter.mp hp₁).2
        have h2 : φm p₂ = h := (Finset.mem_filter.mp hp₂).2
        have h1' : p₁.1.1.1 * p₁.1.2.1 * p₁.2.1 = h := h1
        have h2' : p₂.1.1.1 * p₂.1.2.1 * p₂.2.1 = h := h2
        simp only [dif_pos h1, dif_pos h2] at heq
        have heq1 : p₁.1.1 = p₂.1.1 := Subtype.ext (mul_left_cancel (Subtype.ext_iff.mp heq))
        have hf_eq : p₁.2 = p₂.2 := by
          have hmul : p₁.1.1.1 * p₁.1.2.1 = p₂.1.1.1 * p₂.1.2.1 * (p₂.2.1 * p₁.2.1⁻¹) := by
            calc p₁.1.1.1 * p₁.1.2.1 = (p₁.1.1.1 * p₁.1.2.1 * p₁.2.1) * p₁.2.1⁻¹ := by group
              _ = h * p₁.2.1⁻¹ := by rw [h1']
              _ = (p₂.1.1.1 * p₂.1.2.1 * p₂.2.1) * p₁.2.1⁻¹ := by rw [← h2']
              _ = p₂.1.1.1 * p₂.1.2.1 * (p₂.2.1 * p₁.2.1⁻¹) := by group
          have h1'' := hcoset p₁.1.1.1 p₁.1.1.2 p₂.1.1.1 p₂.1.1.2 p₁.1.2.1 p₁.1.2.2 p₂.1.2.1 p₂.1.2.2
            (p₂.2.1 * p₁.2.1⁻¹) (F.mul_mem p₂.2.2 (F.inv_mem p₁.2.2)) hmul
          exact Subtype.ext (eq_of_mul_inv_eq_one h1'').symm
        have heq2 : p₁.1.2 = p₂.1.2 := by
          have hprod : p₁.1.1.1 * p₁.1.2.1 = p₁.1.1.1 * p₂.1.2.1 :=
            mul_right_cancel (b := p₁.2.1) (by rw [h1', ← h2', heq1, hf_eq])
          exact Subtype.ext (mul_left_cancel hprod)
        exact Prod.ext (Prod.ext heq1 heq2) hf_eq
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum]
    calc ∑ h : H, (Finset.univ.filter (fun p : (↥K₁ × ↥K₂) × ↥F => φm p = h)).card
        ≤ ∑ _h : H, Fintype.card ↥(K₁ ⊓ K₂) := Finset.sum_le_sum (fun h _ => hfib h)
      _ = Fintype.card H * Fintype.card ↥(K₁ ⊓ K₂) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card ↥(K₁ ⊓ K₂) * Fintype.card H := mul_comm _ _
  -- Also F ⊓ K₁ = ⊥ and F ⊓ K₂ = ⊥ (since x = φ x = x⁻¹ ⇒ x^2 = 1 ⇒ x = 1 in odd order)
  have hFK1 : F ⊓ K₁ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxF, hxK1⟩
    have hx2 : x ^ 2 = 1 := by
      have h1 : x = x⁻¹ := hxF.symm.trans (hinv1 x hxK1)
      rw [sq]; conv_rhs => rw [← mul_inv_cancel x]; rw [← h1]
    have hord := orderOf_dvd_of_pow_eq_one hx2
    have hodd' := hodd_ord x
    rcases (Nat.dvd_prime Nat.prime_two).mp hord with h1 | h2
    · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h1)
    · exfalso; rw [h2] at hodd'; exact Nat.not_odd_iff_even.mpr even_two hodd'
  have hFK2 : F ⊓ K₂ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxF, hxK2⟩
    have hx2 : x ^ 2 = 1 := by
      have h1 : x = x⁻¹ := hxF.symm.trans (hinv2 x hxK2)
      rw [sq]; conv_rhs => rw [← mul_inv_cancel x]; rw [← h1]
    have hord := orderOf_dvd_of_pow_eq_one hx2
    have hodd' := hodd_ord x
    rcases (Nat.dvd_prime Nat.prime_two).mp hord with h1 | h2
    · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h1)
    · exfalso; rw [h2] at hodd'; exact Nat.not_odd_iff_even.mpr even_two hodd'
  have hR_le : ingletonRatio (bnG1 H) (bnG2 φ) (bnG3 K₁) (bnG4 K₂) ≤ 1 / (Nat.card ↥F : ℚ) := by
    rw [prop_bn_ratio φ K₁ K₂ hK1 hK2, hFK1, hFK2, Subgroup.card_bot, mul_one]
    have hFpos : (0 : ℚ) < Nat.card ↥F := by exact_mod_cast Nat.card_pos (α := ↥F)
    have hDHpos : (0 : ℚ) < (Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) := by
      have a : 0 < Nat.card ↥(K₁ ⊓ K₂) := Nat.card_pos
      have b : 0 < Nat.card H := Nat.card_pos
      positivity
    have hq : ((Nat.card ↥K₁ * Nat.card ↥K₂ : ℕ) : ℚ) /
        ((Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) : ℚ) ≤ 1 / (Nat.card ↥F : ℚ) := by
      rw [div_le_div_iff₀ hDHpos hFpos]
      have hcast : ((Nat.card ↥K₁ * Nat.card ↥K₂ : ℕ) : ℚ) * (Nat.card ↥F : ℚ) ≤
          ((Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) : ℚ) := by exact_mod_cast hcard_le
      linarith
    have hq_nn : 0 ≤ ((Nat.card ↥K₁ * Nat.card ↥K₂ : ℕ) : ℚ) /
        ((Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) : ℚ) := by positivity
    have hsq : (((Nat.card ↥K₁ * Nat.card ↥K₂ : ℕ) : ℚ) /
        ((Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) : ℚ)) ^ 2 ≤ (1 / (Nat.card ↥F : ℚ)) ^ 2 :=
      pow_le_pow_left₀ hq_nn hq 2
    calc (((Nat.card ↥K₁ * Nat.card ↥K₂ : ℕ) : ℚ) /
          ((Nat.card ↥(K₁ ⊓ K₂) * Nat.card H : ℕ) : ℚ)) ^ 2 *
        ((Nat.card ↥F : ℚ) / ((1 : ℕ) : ℚ))
        ≤ (1 / (Nat.card ↥F : ℚ)) ^ 2 * ((Nat.card ↥F : ℚ) / ((1 : ℕ) : ℚ)) := by gcongr
      _ = 1 / (Nat.card ↥F : ℚ) := by push_cast; field_simp [hFpos.ne']
  have h1_le_F : (1 : ℚ) ≤ (Nat.card ↥F : ℚ) := by exact_mod_cast Nat.card_pos (α := ↥F)
  have hF_inv_le : 1 / (Nat.card ↥F : ℚ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h1_le_F
  exact ⟨hcoset, hcard_le, hR_le, hR_le.trans hF_inv_le⟩

end BostonNan

end InfoTheory.PaperProofs.IngletonOddOrderGroups

open Lean InfoTheory.PaperProofs.IngletonOddOrderGroups in
run_cmd do
  for decl in [``thm_derived_action, ``thm_derived_action_a, ``thm_derived_action_b,
      ``thm_derived_action_wreath, ``thm_derived_action_c, ``thm_derived_action_d,
      ``thm_derived_action_d_index, ``prop_bn_ratio, ``prop_bn_a, ``prop_bn_b] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
