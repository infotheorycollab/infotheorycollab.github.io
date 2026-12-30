import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureIndex

/-! Splitting off an isolated class (Theorem 4, Step 4, in orbit-code form).

* `locPart hT`: the elements of `G` that are local on every block; its index in `G` is at most
  `B!` (`PureTop.index_locPart_le`), because an element of `G` is determined modulo `locPart` by
  its action out of one block, read through local maps.
* `outStab hT v`: the restrictions to the complement of `Ω` of the elements of `G` fixing the
  word `v` on `Ω`.
* `PureTop.card_orb_split`: `|vG| ≤ B! · |v Q| · |v K|` with `Q = locWreath` (the full wreath
  group of the class) and `K = outStab`; `PureTop.succ_le_outStab`: `P_c(vG) ≤ P_c(vK)`;
  `PureTop.succ_le_locWreath`: `P_c(vG) ≤ 2 B! · P_c(vQ)`. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
  {G : Subgroup (Perm α)} {ρ : G →* Perm Δ} {Ω : Finset α} {f : α → Δ} {J : Subgroup G}

theorem Loc.congr {h h' : Perm α} {U : Δ} (hh : Loc Ω f J h U) (he : Agree Ω f h' h U) :
    Loc Ω f J h' U := by
  obtain ⟨g, hgJ, hZ, hag⟩ := hh
  exact ⟨g, hgJ, hZ, fun z hz hfz => (he z hz hfz).trans (hag z hz hfz)⟩

/-- The elements of `G` that are local on every block. -/
def locPart (hT : PureTop ρ Ω f J) : Subgroup G where
  carrier := {g | ∀ U, Loc Ω f J (g : Perm α) U}
  mul_mem' := fun {a b} ha hb U =>
    hT.loc_mul (hb U) (fun z hz hfz => by rw [hT.equiv b z hz, hfz]) (ha _)
  one_mem' := fun U => ⟨1, J.one_mem, ⟨U, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  inv_mem' := fun {a} ha V => by
    refine hT.loc_inv (ha ((ρ a)⁻¹ V)) fun z hz hfz => ?_
    rw [hT.equiv a z hz, hfz, perm_apply_inv]

theorem PureTop.mem_fib_iff (hT : PureTop ρ Ω f J) (a : G) {Y : Δ} (ha : ρ a Y = Y) (z : α) :
    (a : Perm α) z ∈ fib Ω f Y ↔ z ∈ fib Ω f Y := by
  rw [mem_fib, mem_fib]
  constructor
  · rintro ⟨h1, h2⟩
    have hz := (hT.mem_iff a z).mp h1
    refine ⟨hz, ?_⟩
    rw [hT.equiv a z hz] at h2
    exact (ρ a).injective (h2.trans ha.symm)
  · rintro ⟨h1, h2⟩
    exact ⟨hT.inv a z h1, by rw [hT.equiv a z h1, h2, ha]⟩

/-- **The index of the local part.** -/
theorem PureTop.index_locPart_le (hT : PureTop ρ Ω f J) (Y₀ : Δ) :
    (locPart hT).index ≤ ((fib Ω f Y₀).card).factorial := by
  classical
  have key : ∀ g : G, ∃ σ : Perm {z // z ∈ fib Ω f Y₀}, ∃ t ∈ J,
      (∃ Z, Fixes Ω f (t : Perm α) Z) ∧ ρ t Y₀ = (ρ g)⁻¹ Y₀ ∧
        ∀ z : {z // z ∈ fib Ω f Y₀}, (g : Perm α)⁻¹ z = (t : Perm α) (σ z) := by
    intro g
    obtain ⟨t, htJ, ht, hZ⟩ := hT.exists_carry Y₀ ((ρ g)⁻¹ Y₀)
    have ha : ρ (t⁻¹ * g⁻¹) Y₀ = Y₀ := by
      rw [map_mul, map_inv, map_inv, Perm.mul_apply, ← ht, perm_inv_apply]
    refine ⟨((t⁻¹ * g⁻¹ : G) : Perm α).subtypePerm (hT.mem_fib_iff _ ha), t, htJ, hZ, ht,
      fun z => ?_⟩
    rw [Perm.subtypePerm_apply]
    show (g : Perm α)⁻¹ z = (t : Perm α) ((t : Perm α)⁻¹ ((g : Perm α)⁻¹ z))
    rw [perm_apply_inv]
  choose F t htJ htZ htY hF using key
  have h := relIndex_le_of_maps (U := locPart hT) (H := ⊤)
    (Finset.univ : Finset (Perm {z // z ∈ fib Ω f Y₀})) F (fun _ _ => Finset.mem_univ _)
    (fun g _ g' _ he => by
      obtain ⟨Z, hZ⟩ := htZ g
      obtain ⟨Z', hZ'⟩ := htZ g'
      have h1 : Loc Ω f J (t g' : Perm α)⁻¹ ((ρ g')⁻¹ Y₀) :=
        hT.loc_inv (hT.loc_of_mem (htJ g') hZ' Y₀) (fun z hz hfz => by
          rw [hT.equiv _ z hz, hfz, htY])
      have h2 : Loc Ω f J ((t g : Perm α) * (t g' : Perm α)⁻¹) ((ρ g')⁻¹ Y₀) :=
        hT.loc_mul h1 (V := Y₀) (fun z hz hfz => by
          rw [hT.equiv_inv _ hz, hfz, Perm.inv_eq_iff_eq, htY]) (hT.loc_of_mem (htJ g) hZ Y₀)
      have h3 : Loc Ω f J ((g⁻¹ * g' : G) : Perm α) ((ρ g')⁻¹ Y₀) := by
        refine h2.congr fun z hz hfz => ?_
        have hy : (t g' : Perm α)⁻¹ z ∈ fib Ω f Y₀ := mem_fib.mpr
          ⟨hT.inv_mem_Ω _ hz, by rw [hT.equiv_inv _ hz, hfz, Perm.inv_eq_iff_eq, htY]⟩
        set y : {z // z ∈ fib Ω f Y₀} := ⟨_, hy⟩ with hydef
        have hx' := hF g' ((F g')⁻¹ y)
        have hx := hF g ((F g')⁻¹ y)
        rw [he, perm_apply_inv] at hx
        rw [perm_apply_inv] at hx'
        have hz' : (t g' : Perm α) (y : α) = z := perm_apply_inv _ _
        rw [hz', Perm.inv_eq_iff_eq] at hx'
        show (g : Perm α)⁻¹ ((g' : Perm α) z) = (t g : Perm α) ((t g' : Perm α)⁻¹ z)
        rw [← hx', hx]
      exact fun U => hT.loc_spread h3 U)
  rw [Subgroup.relIndex_top_right, Finset.card_univ, Fintype.card_perm, Fintype.card_coe] at h
  exact h

/-- Restriction of a group of permutations to an invariant set of coordinates. -/
def resHom (P : α → Prop) [DecidablePred P] (h : ∀ g : G, ∀ x, P ((g : Perm α) x) ↔ P x) :
    G →* Perm α :=
  (Perm.ofSubtype (p := P)).comp
    { toFun := fun g => (g : Perm α).subtypePerm (h g)
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }

theorem resHom_apply (P : α → Prop) [DecidablePred P]
    (h : ∀ g : G, ∀ x, P ((g : Perm α) x) ↔ P x) (g : G) (x : α) :
    resHom P h g x = if P x then (g : Perm α) x else x := by
  unfold resHom
  rw [MonoidHom.comp_apply]
  split_ifs with hx
  · rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
  · rw [Perm.ofSubtype_apply_of_not_mem _ hx]

/-- The elements of `G` fixing the word `v` on `Ω`. -/
def stabOn (hT : PureTop ρ Ω f J) (v : α → Bool) : Subgroup G where
  carrier := {g | ∀ z ∈ Ω, v ((g : Perm α) z) = v z}
  mul_mem' := fun {a b} ha hb z hz => by
    rw [Subgroup.coe_mul, Perm.mul_apply, ha _ (hT.inv b z hz), hb z hz]
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {a} ha z hz => by
    have := ha _ (hT.inv_mem_Ω a hz)
    rw [perm_apply_inv] at this
    rw [Subgroup.coe_inv, this]

theorem PureTop.not_mem_iff (hT : PureTop ρ Ω f J) (g : G) (z : α) :
    (g : Perm α) z ∉ Ω ↔ z ∉ Ω := not_congr (hT.mem_iff g z)

/-- The exterior group left after the class `Ω` is split off. -/
def outStab (hT : PureTop ρ Ω f J) (v : α → Bool) : Subgroup (Perm α) :=
  (stabOn hT v).map (resHom (fun z => z ∉ Ω) hT.not_mem_iff)

theorem PureTop.outStab_apply (hT : PureTop ρ Ω f J) (g : G) (z : α) :
    resHom (fun z => z ∉ Ω) hT.not_mem_iff g z = if z ∉ Ω then (g : Perm α) z else z :=
  resHom_apply _ _ g z

theorem PureTop.outStab_fix (hT : PureTop ρ Ω f J) (v : α → Bool) {k : Perm α}
    (hk : k ∈ outStab hT v) {z : α} (hz : z ∈ Ω) : k z = z := by
  obtain ⟨g, -, rfl⟩ := hk
  rw [hT.outStab_apply, if_neg (not_not.mpr hz)]

theorem PureTop.orbitF_outStab (hT : PureTop ρ Ω f J) (v : α → Bool) (z : α) :
    orbitF (outStab hT v) z ⊆ orbitF G z := by
  intro y hy
  obtain ⟨⟨k, hk⟩, rfl⟩ := mem_orbitF.mp hy
  obtain ⟨g, -, rfl⟩ := hk
  show resHom (fun z => z ∉ Ω) hT.not_mem_iff g z ∈ _
  rw [hT.outStab_apply]
  by_cases h : z ∈ Ω
  · rw [if_neg (not_not.mpr h)]; exact self_mem_orbitF G z
  · rw [if_pos h]; exact mem_orbitF.mpr ⟨g, rfl⟩

theorem PureTop.outStab_le_outsideFix (hT : PureTop ρ Ω f J) (v : α → Bool) {A : Finset α}
    (hGA : G ≤ outsideFix A) : outStab hT v ≤ outsideFix (A \ Ω) := by
  rintro _ ⟨g, -, rfl⟩ z hz
  rw [Finset.mem_sdiff, not_and_or, not_not] at hz
  rw [hT.outStab_apply]
  by_cases h : z ∈ Ω
  · rw [if_neg (not_not.mpr h)]
  · rw [if_pos h]; exact hGA g.2 z (hz.resolve_right h)

theorem PureTop.comp_outStab (hT : PureTop ρ Ω f J) (v : α → Bool) {g : G}
    (hg : g ∈ stabOn hT v) :
    v ∘ resHom (fun z => z ∉ Ω) hT.not_mem_iff g = v ∘ (g : Perm α) := by
  funext z
  simp only [Function.comp_apply]
  rw [hT.outStab_apply]
  by_cases h : z ∈ Ω
  · rw [if_neg (not_not.mpr h)]; exact (hg z h).symm
  · rw [if_pos h]

/-- `P_c(vG) ≤ P_c(vK)` for the exterior group `K`. -/
theorem PureTop.succ_le_outStab (hT : PureTop ρ Ω f J) (v : α → Bool)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    succ p hp0 hp1 α (orb v G) ≤ succ p hp0 hp1 α (orb v (outStab hT v)) := by
  have he : orb v (outStab hT v) = orb v ((stabOn hT v).map G.subtype) := by
    ext w
    rw [mem_orb, mem_orb]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, hT.comp_outStab v hg⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, (hT.comp_outStab v hg).symm⟩
  rw [he]
  exact succ_orb_mono p hp0 hp1 v (Subgroup.map_subtype_le _)

/-- `P_c(vG) ≤ 2 B! · P_c(vQ)` for the full wreath group `Q` of the class. -/
theorem PureTop.succ_le_locWreath (hT : PureTop ρ Ω f J) (Y₀ : Δ) (v : α → Bool)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    succ p hp0 hp1 α (orb v G) ≤
      (2 * ((fib Ω f Y₀).card).factorial : ℕ) * succ p hp0 hp1 α (orb v (locWreath hT)) := by
  have h1 : succ p hp0 hp1 α (orb v G) ≤ succ p hp0 hp1 α (orb v (purePart hT)) :=
    succ_orb_mono p hp0 hp1 v (inf_le_left.trans (Subgroup.map_subtype_le _))
  have hle : purePart hT ≤ locWreath hT := inf_le_right
  have h2 := succ_orb_group_enlargement p hp0 hp1 v hle
  have hpos : (0 : ℝ) < (purePart hT).relIndex (locWreath hT) := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [div_le_iff₀ hpos] at h2
  have h3 : ((purePart hT).relIndex (locWreath hT) : ℝ) ≤
      (2 * ((fib Ω f Y₀).card).factorial : ℕ) := by exact_mod_cast hT.relIndex_pure_le Y₀
  have h4 := mul_le_mul_of_nonneg_left h3 (succ_orb_nonneg p hp0 hp1 v (locWreath hT))
  linarith

/-- Words of `v · locPart` restricted to `Ω` come from the full wreath group. -/
theorem PureTop.glue_mem (hT : PureTop ρ Ω f J) (v : α → Bool) {g : G} (hg : g ∈ locPart hT) :
    (fun z => if z ∈ Ω then v ((g : Perm α) z) else v z) ∈ orb v (locWreath hT) := by
  have hval := resHom_apply (fun z => z ∈ Ω) hT.mem_iff g
  refine mem_orb.mpr ⟨resHom (fun z => z ∈ Ω) hT.mem_iff g, ⟨fun z hz => ?_, ⟨ρ g, ?_⟩,
    fun U => (hg U).congr fun z hz _ => ?_⟩, ?_⟩
  · rw [hval, if_neg hz]
  · intro z hz
    rw [hval, if_pos hz]
    exact hT.hasTop g z hz
  · rw [hval, if_pos hz]
  · funext z
    simp only [Function.comp_apply]
    rw [hval]
    split_ifs <;> rfl

/-- **Splitting off the class.** `|vG| ≤ B! · |vQ| · |vK|`. -/
theorem PureTop.card_orb_split (hT : PureTop ρ Ω f J) (Y₀ : Δ) (v : α → Bool) :
    (orb v G).card ≤ ((fib Ω f Y₀).card).factorial *
      ((orb v (outStab hT v)).card * (orb v (locWreath hT)).card) := by
  classical
  set L := (locPart hT).map G.subtype
  have hidx : L.relIndex G = (locPart hT).index := by
    show ((locPart hT).map G.subtype).relIndex G = _
    unfold Subgroup.relIndex Subgroup.subgroupOf
    rw [Subgroup.comap_map_eq_self_of_injective G.subtype_injective]
  have h1 := card_orb_le_relIndex_mul v (Subgroup.map_subtype_le (locPart hT))
  rw [hidx] at h1
  refine h1.trans (Nat.mul_le_mul (hT.index_locPart_le Y₀) ?_)
  set φ : (α → Bool) → (α → Bool) := fun x z => if z ∈ Ω then x z else v z
  have himg : (orb v L).image φ ⊆ orb v (locWreath hT) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := mem_orb.mp hx
    exact hT.glue_mem v hg
  have hfib : ∀ w ∈ (orb v L).image φ,
      ((orb v L).filter fun x => φ x = w).card ≤ (orb v (outStab hT v)).card := by
    intro w hw
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩ := mem_orb.mp hx₀
    refine Finset.card_le_card_of_injOn (fun x => x ∘ ⇑((g₀ : Perm α)⁻¹)) ?_ ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := mem_orb.mp hx1
      have hs : g * g₀⁻¹ ∈ stabOn hT v := by
        intro z hz
        have h2 := congrFun hx2 ((g₀ : Perm α)⁻¹ z)
        simp only [φ, if_pos (hT.inv_mem_Ω g₀ hz), Function.comp_apply] at h2
        show v ((g : Perm α) ((g₀ : Perm α)⁻¹ z)) = v z
        rw [show v ((g : Perm α) ((g₀ : Perm α)⁻¹ z)) = _ from h2]
        exact congrArg v (perm_apply_inv _ _)
      exact Finset.mem_coe.mpr (mem_orb.mpr ⟨_, ⟨_, hs, rfl⟩, (hT.comp_outStab v hs).symm⟩)
    · intro x _ y _ hxy
      funext z
      have := congrFun hxy ((g₀ : Perm α) z)
      simpa using this
  exact (Finset.card_le_mul_card_image (orb v L) _ hfib).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card himg))

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
