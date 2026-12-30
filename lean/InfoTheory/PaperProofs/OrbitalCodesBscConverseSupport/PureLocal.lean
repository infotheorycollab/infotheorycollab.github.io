import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.LocalThree

/-! Locally realizable block bijections (Theorem 4 and Lemma 4, isolation of a class).

Setting (`PureTop`): `G` acts on the coordinates `Ω` with a simultaneous top action `ρ` on the
blocks `Δ`, and the normal subgroup `J` of elements fixing every coordinate outside `Ω` contains,
for all distinct blocks `U, V, W`, an element with top `(U V W)` that fixes every coordinate
outside these three blocks.

`Loc h U` says that the permutation `h` agrees on the block `U` with an element of `J` that fixes
some block pointwise. The commutator `g c g⁻¹ c⁻¹` with a three-block element `c` replaces `g` by
an element with the same action on `U` that fixes all but five blocks (`PureTop.hat`). Hence
these partial maps compose (`PureTop.loc_mul`), are inverted (`PureTop.loc_inv`) and are
normalized by all of `G` (`PureTop.loc_conj`, `PureTop.loc_spread`). Two localizations follow:

* `PureTop.balanced`: a local map fixing the block `U` is realized by an element of `J` with
  trivial top that fixes every coordinate outside `U` and one other prescribed block;
* `PureTop.loc_three`: a local map from `U` to `V ≠ U` is realized by an element of `J` with even
  top that fixes every coordinate outside `U, V` and one other prescribed block. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
  {G : Subgroup (Perm α)}

/-- The isolation setting: a simultaneous top action and three-block elements in `J`. -/
structure PureTop (ρ : G →* Perm Δ) (Ω : Finset α) (f : α → Δ) (J : Subgroup G) : Prop
    extends SimTop ρ Ω f where
  surj : ∀ c, ∃ z ∈ Ω, f z = c
  pure : ∀ g ∈ J, ∀ z ∉ Ω, (g : Perm α) z = z
  normal : J.Normal
  three : ∀ U V W : Δ, U ≠ V → U ≠ W → V ≠ W → ∃ c ∈ J, ρ c = cyc3 U V W ∧
    ∀ z ∈ Ω, f z ≠ U → f z ≠ V → f z ≠ W → (c : Perm α) z = z
  big : 11 ≤ Fintype.card Δ

/-- `h` fixes every coordinate of the block `Y`. -/
def Fixes (Ω : Finset α) (f : α → Δ) (h : Perm α) (Y : Δ) : Prop :=
  ∀ z ∈ Ω, f z = Y → h z = z

/-- `h` and `g` agree on the block `U`. -/
def Agree (Ω : Finset α) (f : α → Δ) (h g : Perm α) (U : Δ) : Prop :=
  ∀ z ∈ Ω, f z = U → h z = g z

/-- `h` agrees on the block `U` with an element of `J` fixing some block pointwise. -/
def Loc (Ω : Finset α) (f : α → Δ) (J : Subgroup G) (h : Perm α) (U : Δ) : Prop :=
  ∃ g ∈ J, (∃ Z, Fixes Ω f (g : Perm α) Z) ∧ Agree Ω f h g U

theorem exists_avoid (s : Finset Δ) (h : s.card < Fintype.card Δ) : ∃ y, y ∉ s := by
  by_contra hc
  push_neg at hc
  have : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hc
  rw [this, Finset.card_univ] at h
  exact lt_irrefl _ h

theorem card_le_five' (a b c d e : Δ) : ({a, b, c, d, e} : Finset Δ).card ≤ 5 := by
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact Finset.card_le_four

theorem inv_fix {h : Perm α} {z : α} (hz : h z = z) : h⁻¹ z = z := by
  rw [Perm.inv_eq_iff_eq]; exact hz.symm

variable {ρ : G →* Perm Δ} {Ω : Finset α} {f : α → Δ} {J : Subgroup G}

theorem PureTop.top_of_fixes (hT : PureTop ρ Ω f J) {g : G} {Z : Δ}
    (hg : Fixes Ω f (g : Perm α) Z) : ρ g Z = Z := by
  obtain ⟨z, hz, rfl⟩ := hT.surj Z
  rw [← hT.equiv g z hz, hg z hz rfl]

theorem PureTop.top_of_agree (hT : PureTop ρ Ω f J) {g g' : G} {U : Δ}
    (h : Agree Ω f (g : Perm α) g' U) : ρ g U = ρ g' U := by
  obtain ⟨z, hz, rfl⟩ := hT.surj U
  rw [← hT.equiv g z hz, ← hT.equiv g' z hz, h z hz rfl]

theorem PureTop.inv_mem_Ω (hT : PureTop ρ Ω f J) (g : G) {z : α} (hz : z ∈ Ω) :
    (g : Perm α)⁻¹ z ∈ Ω := by
  have := hT.inv g⁻¹ z hz; simpa using this

/-- **Localization by a commutator.** -/
theorem PureTop.hat (hT : PureTop ρ Ω f J) {g : G} (hg : g ∈ J) {Z U T : Δ}
    (hZ : Fixes Ω f (g : Perm α) Z) (hUZ : U ≠ Z) (hTU : T ≠ U) (hTZ : T ≠ Z) :
    ∃ g' ∈ J, Agree Ω f (g' : Perm α) g U ∧
      (∀ Y, Y ∉ ({Z, U, T, ρ g U, ρ g T} : Finset Δ) → Fixes Ω f (g' : Perm α) Y) ∧
      (Fixes Ω f (g : Perm α) T → Fixes Ω f (g' : Perm α) Z) := by
  obtain ⟨c, hcJ, hρc, hcfix⟩ := hT.three Z U T hUZ.symm hTZ.symm hTU.symm
  have hcZ : ρ c Z = U := by rw [hρc]; exact cyc3_apply_U hUZ.symm hTZ.symm
  have hcT : ρ c T = Z := by rw [hρc]; exact cyc3_apply_W
  have hval : ∀ z, ((g * c * g⁻¹ * c⁻¹ : G) : Perm α) z =
      (g : Perm α) ((c : Perm α) ((g : Perm α)⁻¹ ((c : Perm α)⁻¹ z))) := fun z => rfl
  refine ⟨g * c * g⁻¹ * c⁻¹, J.mul_mem (J.mul_mem (J.mul_mem hg hcJ) (J.inv_mem hg))
    (J.inv_mem hcJ), ?_, ?_, ?_⟩
  · intro z hz hfz
    have h1 : f ((c : Perm α)⁻¹ z) = Z := by
      rw [hT.equiv_inv c hz, hfz, Perm.inv_eq_iff_eq, hcZ]
    rw [hval, inv_fix (hZ _ (hT.inv_mem_Ω c hz) h1), perm_apply_inv]
  · intro Y hY z hz hfz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hY
    obtain ⟨hYZ, hYU, hYT, hYgU, hYgT⟩ := hY
    have h1 : (c : Perm α)⁻¹ z = z :=
      inv_fix (hcfix z hz (by rwa [hfz]) (by rwa [hfz]) (by rwa [hfz]))
    have h2 : f ((g : Perm α)⁻¹ z) = (ρ g)⁻¹ Y := by rw [hT.equiv_inv g hz, hfz]
    have h3 : (c : Perm α) ((g : Perm α)⁻¹ z) = (g : Perm α)⁻¹ z := by
      refine hcfix _ (hT.inv_mem_Ω g hz) ?_ ?_ ?_ <;> rw [h2, Ne, Perm.inv_eq_iff_eq]
      · rw [hT.top_of_fixes hZ]; exact hYZ
      · exact hYgU
      · exact hYgT
    rw [hval, h1, h3, perm_apply_inv]
  · intro hTfix z hz hfz
    have h1 : f ((c : Perm α)⁻¹ z) = T := by
      rw [hT.equiv_inv c hz, hfz, Perm.inv_eq_iff_eq, hcT]
    rw [hval, inv_fix (hTfix _ (hT.inv_mem_Ω c hz) h1), perm_apply_inv, hZ z hz hfz]

theorem PureTop.loc_of_mem (_hT : PureTop ρ Ω f J) {g : G} (hg : g ∈ J) {Z : Δ}
    (hZ : Fixes Ω f (g : Perm α) Z) (U : Δ) : Loc Ω f J (g : Perm α) U :=
  ⟨g, hg, ⟨Z, hZ⟩, fun _ _ _ => rfl⟩

/-- Local maps compose. -/
theorem PureTop.loc_mul (hT : PureTop ρ Ω f J) {h h' : Perm α} {U V : Δ}
    (hh : Loc Ω f J h U) (hV : ∀ z ∈ Ω, f z = U → f (h z) = V) (hh' : Loc Ω f J h' V) :
    Loc Ω f J (h' * h) U := by
  obtain ⟨g, hgJ, ⟨Z, hZ⟩, hag⟩ := hh
  obtain ⟨g', hgJ', ⟨Z', hZ'⟩, hag'⟩ := hh'
  have hgU : ρ g U = V := by
    obtain ⟨z, hz, rfl⟩ := hT.surj U
    rw [← hT.equiv g z hz, ← hag z hz rfl, hV z hz rfl]
  have hΩ : ∀ z ∈ Ω, f z = U → h z ∈ Ω := fun z hz hfz => by
    rw [hag z hz hfz]; exact hT.inv g z hz
  by_cases hUZ : U = Z
  · subst hUZ
    have hUV : V = U := by rw [← hgU, hT.top_of_fixes hZ]
    subst hUV
    refine ⟨g', hgJ', ⟨Z', hZ'⟩, fun z hz hfz => ?_⟩
    rw [Perm.mul_apply, hag z hz hfz, hZ z hz hfz, hag' z hz hfz]
  by_cases hVZ : V = Z'
  · subst hVZ
    refine ⟨g, hgJ, ⟨Z, hZ⟩, fun z hz hfz => ?_⟩
    rw [Perm.mul_apply, hag' _ (hΩ z hz hfz) (hV z hz hfz), hZ' _ (hΩ z hz hfz) (hV z hz hfz),
      hag z hz hfz]
  have hbig := hT.big
  obtain ⟨T, hTn⟩ := exists_avoid ({U, Z} : Finset Δ) (by
    have := Finset.card_le_two (a := U) (b := Z); omega)
  obtain ⟨T', hTn'⟩ := exists_avoid ({V, Z'} : Finset Δ) (by
    have := Finset.card_le_two (a := V) (b := Z'); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hTn hTn'
  obtain ⟨g₁, h₁J, h₁a, h₁f, -⟩ := hT.hat hgJ hZ hUZ hTn.1 hTn.2
  obtain ⟨g₂, h₂J, h₂a, h₂f, -⟩ := hT.hat hgJ' hZ' hVZ hTn'.1 hTn'.2
  obtain ⟨Y, hY⟩ := exists_avoid
    (({Z, U, T, ρ g U, ρ g T} : Finset Δ) ∪ {Z', V, T', ρ g' V, ρ g' T'}) (by
      have h1 := Finset.card_union_le ({Z, U, T, ρ g U, ρ g T} : Finset Δ)
        {Z', V, T', ρ g' V, ρ g' T'}
      have h2 := card_le_five' Z U T (ρ g U) (ρ g T)
      have h3 := card_le_five' Z' V T' (ρ g' V) (ρ g' T')
      omega)
  rw [Finset.mem_union, not_or] at hY
  refine ⟨g₂ * g₁, J.mul_mem h₂J h₁J, ⟨Y, fun z hz hfz => ?_⟩, fun z hz hfz => ?_⟩
  · rw [Subgroup.coe_mul, Perm.mul_apply, h₁f Y hY.1 z hz hfz, h₂f Y hY.2 z hz hfz]
  · rw [Subgroup.coe_mul, Perm.mul_apply, Perm.mul_apply, h₁a z hz hfz, ← hag z hz hfz,
      h₂a _ (hΩ z hz hfz) (hV z hz hfz), hag' _ (hΩ z hz hfz) (hV z hz hfz)]

/-- Local maps are inverted. -/
theorem PureTop.loc_inv (hT : PureTop ρ Ω f J) {h : Perm α} {U V : Δ}
    (hh : Loc Ω f J h U) (hV : ∀ z ∈ Ω, f z = U → f (h z) = V) : Loc Ω f J h⁻¹ V := by
  obtain ⟨g, hgJ, ⟨Z, hZ⟩, hag⟩ := hh
  have hgU : ρ g U = V := by
    obtain ⟨z, hz, rfl⟩ := hT.surj U
    rw [← hT.equiv g z hz, ← hag z hz rfl, hV z hz rfl]
  refine ⟨g⁻¹, J.inv_mem hgJ, ⟨Z, fun z hz hfz => ?_⟩, fun z hz hfz => ?_⟩
  · exact inv_fix (hZ z hz hfz)
  · have h1 : f ((g : Perm α)⁻¹ z) = U := by
      rw [hT.equiv_inv g hz, hfz, Perm.inv_eq_iff_eq, hgU]
    rw [Perm.inv_eq_iff_eq, Subgroup.coe_inv, hag _ (hT.inv_mem_Ω g hz) h1, perm_apply_inv]

/-- Local maps are normalized by `G`. -/
theorem PureTop.loc_conj (hT : PureTop ρ Ω f J) (k : G) {h : Perm α} {U : Δ}
    (hh : Loc Ω f J h U) : Loc Ω f J ((k : Perm α) * h * (k : Perm α)⁻¹) (ρ k U) := by
  obtain ⟨g, hgJ, ⟨Z, hZ⟩, hag⟩ := hh
  refine ⟨k * g * k⁻¹, hT.normal.conj_mem g hgJ k, ⟨ρ k Z, fun z hz hfz => ?_⟩,
    fun z hz hfz => ?_⟩
  · have h1 : f ((k : Perm α)⁻¹ z) = Z := by
      rw [hT.equiv_inv k hz, hfz, perm_inv_apply]
    show (k : Perm α) ((g : Perm α) ((k : Perm α)⁻¹ z)) = z
    rw [hZ _ (hT.inv_mem_Ω k hz) h1, perm_apply_inv]
  · have h1 : f ((k : Perm α)⁻¹ z) = U := by
      rw [hT.equiv_inv k hz, hfz, perm_inv_apply]
    show (k : Perm α) (h ((k : Perm α)⁻¹ z)) = (k : Perm α) ((g : Perm α) ((k : Perm α)⁻¹ z))
    rw [hag _ (hT.inv_mem_Ω k hz) h1]

/-- A local element carrying `U` to `V`. -/
theorem PureTop.exists_carry (hT : PureTop ρ Ω f J) (U V : Δ) :
    ∃ t ∈ J, ρ t U = V ∧ ∃ Z, Fixes Ω f (t : Perm α) Z := by
  by_cases hUV : U = V
  · exact ⟨1, J.one_mem, by rw [map_one, Perm.one_apply, hUV], U, fun z _ _ => rfl⟩
  have hbig := hT.big
  obtain ⟨W, hW⟩ := exists_avoid ({U, V} : Finset Δ) (by
    have := Finset.card_le_two (a := U) (b := V); omega)
  obtain ⟨Z, hZ⟩ := exists_avoid ({U, V, W} : Finset Δ) (by
    have := Finset.card_le_three (a := U) (b := V) (c := W); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hW hZ
  obtain ⟨c, hcJ, hρc, hcf⟩ := hT.three U V W hUV (Ne.symm hW.1) (Ne.symm hW.2)
  refine ⟨c, hcJ, by rw [hρc]; exact cyc3_apply_U hUV (Ne.symm hW.1), Z, fun z hz hfz => ?_⟩
  exact hcf z hz (by rw [hfz]; exact hZ.1) (by rw [hfz]; exact hZ.2.1) (by rw [hfz]; exact hZ.2.2)

/-- An element of `G` that is local on one block is local on every block. -/
theorem PureTop.loc_spread (hT : PureTop ρ Ω f J) {g : G} {U : Δ}
    (hg : Loc Ω f J (g : Perm α) U) (V : Δ) : Loc Ω f J (g : Perm α) V := by
  obtain ⟨t, htJ, htU, Z, htZ⟩ := hT.exists_carry U V
  have h1 : Loc Ω f J (t : Perm α)⁻¹ V :=
    hT.loc_inv (hT.loc_of_mem htJ htZ U) (fun z hz hfz => by rw [hT.equiv t z hz, hfz, htU])
  have h2 : Loc Ω f J ((g : Perm α) * (t : Perm α)⁻¹) V :=
    hT.loc_mul h1 (fun z hz hfz => by
      rw [hT.equiv_inv t hz, hfz, Perm.inv_eq_iff_eq, htU]) hg
  have h3 := hT.loc_mul h2 (V := ρ g U) (fun z hz hfz => by
      rw [Perm.mul_apply, hT.equiv g _ (hT.inv_mem_Ω t hz), hT.equiv_inv t hz, hfz,
        Perm.inv_eq_iff_eq.mpr htU.symm]) (hT.loc_conj g (hT.loc_of_mem htJ htZ U))
  have he : (g : Perm α) * t * (g : Perm α)⁻¹ * ((g : Perm α) * (t : Perm α)⁻¹) = g := by group
  rwa [he] at h3

/-- **Balanced pairs.** -/
theorem PureTop.balanced (hT : PureTop ρ Ω f J) {g : G} (hg : g ∈ J) {Z U X : Δ}
    (hZ : Fixes Ω f (g : Perm α) Z) (hgU : ρ g U = U) (hXU : X ≠ U) :
    ∃ j ∈ J, Agree Ω f (j : Perm α) g U ∧
      (∀ Y, Y ≠ U → Y ≠ X → Fixes Ω f (j : Perm α) Y) ∧ ρ j = 1 := by
  have hbig := hT.big
  by_cases hUZ : U = Z
  · subst hUZ
    exact ⟨1, J.one_mem, fun z hz hfz => (hZ z hz hfz).symm, fun _ _ _ _ _ _ => rfl, map_one ρ⟩
  -- replace `g` by an element fixing a block other than `X`
  obtain ⟨g₁, h₁J, h₁a, Z₁, h₁Z, hZ₁U, hZ₁X⟩ : ∃ g₁ ∈ J, Agree Ω f (g₁ : Perm α) g U ∧
      ∃ Z₁, Fixes Ω f (g₁ : Perm α) Z₁ ∧ Z₁ ≠ U ∧ Z₁ ≠ X := by
    by_cases hZX : Z = X
    · obtain ⟨T, hTn⟩ := exists_avoid ({U, Z} : Finset Δ) (by
        have := Finset.card_le_two (a := U) (b := Z); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hTn
      obtain ⟨g₁, h₁J, h₁a, h₁f, -⟩ := hT.hat hg hZ hUZ hTn.1 hTn.2
      obtain ⟨Y, hY⟩ := exists_avoid ({Z, U, T, ρ g U, ρ g T} : Finset Δ) (by
        have := card_le_five' Z U T (ρ g U) (ρ g T); omega)
      refine ⟨g₁, h₁J, h₁a, Y, h₁f Y hY, ?_, ?_⟩
      · rintro rfl; exact hY (by simp)
      · rintro rfl; exact hY (by simp [hZX])
    · exact ⟨g, hg, fun _ _ _ => rfl, Z, hZ, Ne.symm hUZ, hZX⟩
  have h₁U : ρ g₁ U = U := by rw [hT.top_of_agree h₁a, hgU]
  -- an element fixing `X` and one more block
  obtain ⟨T, hTn⟩ := exists_avoid ({U, Z₁, X, (ρ g₁)⁻¹ X} : Finset Δ) (by
    have := Finset.card_le_four (a := U) (b := Z₁) (c := X) (d := (ρ g₁)⁻¹ X); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hTn
  obtain ⟨hTU, hTZ, hTX, hTgX⟩ := hTn
  obtain ⟨g₂, h₂J, h₂a, h₂f, -⟩ := hT.hat h₁J h₁Z (Ne.symm hZ₁U) hTU hTZ
  have h₂X : Fixes Ω f (g₂ : Perm α) X := by
    apply h₂f
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨Ne.symm hZ₁X, hXU, Ne.symm hTX, by rw [h₁U]; exact hXU, fun h => hTgX ?_⟩
    rw [h, perm_inv_apply]
  obtain ⟨X₁, hX₁⟩ := exists_avoid (insert X ({Z₁, U, T, ρ g₁ U, ρ g₁ T} : Finset Δ)) (by
    have h1 := Finset.card_insert_le X ({Z₁, U, T, ρ g₁ U, ρ g₁ T} : Finset Δ)
    have := card_le_five' Z₁ U T (ρ g₁ U) (ρ g₁ T); omega)
  rw [Finset.mem_insert, not_or] at hX₁
  have h₂X₁ := h₂f X₁ hX₁.2
  have hUX₁ : U ≠ X₁ := by rintro rfl; exact hX₁.2 (by simp)
  have h₂U : ρ g₂ U = U := by rw [hT.top_of_agree h₂a, h₁U]
  obtain ⟨j, hjJ, hja, hjf, hjX₁⟩ := hT.hat h₂J h₂X₁ hUX₁ hXU (Ne.symm hX₁.1)
  have hjY : ∀ Y, Y ≠ U → Y ≠ X → Fixes Ω f (j : Perm α) Y := by
    intro Y hYU hYX
    by_cases hY : Y = X₁
    · rw [hY]; exact hjX₁ h₂X
    · apply hjf
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hY, hYU, hYX, by rw [h₂U]; exact hYU, by rw [hT.top_of_fixes h₂X]; exact hYX⟩
  have hjU : Agree Ω f (j : Perm α) g U := fun z hz hfz => by
    rw [hja z hz hfz, h₂a z hz hfz, h₁a z hz hfz]
  refine ⟨j, hjJ, hjU, hjY, ?_⟩
  have hfixne : ∀ Y, Y ≠ X → ρ j Y = Y := by
    intro Y hYX
    by_cases hYU : Y = U
    · rw [hYU, hT.top_of_agree hjU, hgU]
    · exact hT.top_of_fixes (hjY Y hYU hYX)
  ext Y
  rw [Perm.one_apply]
  by_cases hYX : Y = X
  · subst hYX
    by_contra hne
    exact hne ((ρ j).injective (hfixne _ hne))
  · exact hfixne Y hYX

theorem sign_cyc3 {U V W : Δ} (hUV : U ≠ V) (hVW : V ≠ W) : Perm.sign (cyc3 U V W) = 1 := by
  rw [cyc3, map_mul, Perm.sign_swap hUV, Perm.sign_swap hVW]; decide

/-- **Three-block localization.** -/
theorem PureTop.loc_three (hT : PureTop ρ Ω f J) {g : G} (hg : g ∈ J) {Z U V W : Δ}
    (hZ : Fixes Ω f (g : Perm α) Z) (hgU : ρ g U = V) (hUV : U ≠ V) (hUW : U ≠ W)
    (hVW : V ≠ W) :
    ∃ j ∈ J, Agree Ω f (j : Perm α) g U ∧
      (∀ Y, Y ≠ U → Y ≠ V → Y ≠ W → Fixes Ω f (j : Perm α) Y) ∧ Perm.sign (ρ j) = 1 := by
  have hbig := hT.big
  obtain ⟨c, hcJ, hρc, hcf⟩ := hT.three U V W hUV hUW hVW
  obtain ⟨Z', hZ'⟩ := exists_avoid ({U, V, W} : Finset Δ) (by
    have := Finset.card_le_three (a := U) (b := V) (c := W); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hZ'
  have hcU : ρ c U = V := by rw [hρc]; exact cyc3_apply_U hUV hUW
  have hcZ : Fixes Ω f (c : Perm α) Z' := fun z hz hfz =>
    hcf z hz (by rw [hfz]; exact hZ'.1) (by rw [hfz]; exact hZ'.2.1) (by rw [hfz]; exact hZ'.2.2)
  have h1 : Loc Ω f J (c : Perm α)⁻¹ V :=
    hT.loc_inv (hT.loc_of_mem hcJ hcZ U) (fun z hz hfz => by rw [hT.equiv c z hz, hfz, hcU])
  obtain ⟨g₀, h₀J, ⟨Z₀, h₀Z⟩, h₀a⟩ := hT.loc_mul (hT.loc_of_mem hg hZ U)
    (fun z hz hfz => by rw [hT.equiv g z hz, hfz, hgU]) h1
  have h₀U : ρ g₀ U = U := by
    have : Agree Ω f ((c⁻¹ * g : G) : Perm α) g₀ U := h₀a
    rw [← hT.top_of_agree this, map_mul, map_inv, Perm.mul_apply, hgU, Perm.inv_eq_iff_eq, hcU]
  obtain ⟨b, hbJ, hba, hbf, hb1⟩ := hT.balanced h₀J h₀Z h₀U (Ne.symm hUV)
  refine ⟨c * b, J.mul_mem hcJ hbJ, fun z hz hfz => ?_, fun Y hYU hYV hYW z hz hfz => ?_, ?_⟩
  · rw [Subgroup.coe_mul, Perm.mul_apply, hba z hz hfz, ← h₀a z hz hfz, Perm.mul_apply,
      perm_apply_inv]
  · rw [Subgroup.coe_mul, Perm.mul_apply, hbf Y hYU hYV z hz hfz]
    exact hcf z hz (by rwa [hfz]) (by rwa [hfz]) (by rwa [hfz])
  · rw [map_mul, hb1, mul_one, hρc, sign_cyc3 hUV hVW]

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
