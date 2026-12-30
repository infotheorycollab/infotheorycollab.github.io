import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.AltKill
import Mathlib.NumberTheory.Bertrand
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.InformationTheory.Hamming

/-! Localized lifts of `3`-cycles (Lemma 4, Step 1) and their Hamming displacement.

Setting (`SimTop`): `G ≤ Sym(α)` preserves a set `Ω` of coordinates, every coordinate of `Ω`
carries a label in a finite set `Δ` of `m` blocks, and the labels are equivariant for a
homomorphism `ρ : G → Sym(Δ)`. Every block has at most `B` coordinates, and `J ≤ G` fixes
every coordinate outside `Ω`, with `ρ(J) ⊇ Alt(Δ)`.

* `pow_factorial_apply`: an element fixing the block of `z` satisfies `g^{B!} z = z`.
* `exists_lift_cycle`: an element of `Alt(Δ)` of order dividing a prime `ℓ > B` lifts to an
  element of `J` fixing every coordinate whose block it fixes (lift `α^e`, raise to `B!`).
* `exists_local_three`: for distinct blocks `U, V, W` with `m ≥ 4 max(B, 2)`, the commutator of
  two such lifts of `ℓ`-cycles through `U` is an element `c ∈ J` with `ρ(c) = (U V W)`, fixing
  every coordinate outside the blocks `U, V, W`, and with `c³ = 1`.
* `hammingDist_le_of_three`: such an element moves any word by at most `2B` bits (each
  `3`-cycle of coordinates changes at most two of its three bits). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv
open scoped BigOperators

theorem perm_apply_inv {β : Type*} (σ : Perm β) (x : β) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

theorem perm_inv_apply {β : Type*} (σ : Perm β) (x : β) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

section Sim

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
  {G : Subgroup (Perm α)}

/-- A simultaneous top action on `Ω` with block labels `f`. -/
structure SimTop (ρ : G →* Perm Δ) (Ω : Finset α) (f : α → Δ) : Prop where
  inv : ∀ g : G, ∀ z ∈ Ω, (g : Perm α) z ∈ Ω
  equiv : ∀ g : G, ∀ z ∈ Ω, f ((g : Perm α) z) = ρ g (f z)

variable {ρ : G →* Perm Δ} {Ω : Finset α} {f : α → Δ}

theorem SimTop.mem_iff (hT : SimTop ρ Ω f) (g : G) (z : α) :
    (g : Perm α) z ∈ Ω ↔ z ∈ Ω := by
  refine ⟨fun h => ?_, hT.inv g z⟩
  have := hT.inv g⁻¹ _ h
  simpa using this

theorem SimTop.equiv_inv (hT : SimTop ρ Ω f) (g : G) {z : α} (hz : z ∈ Ω) :
    f ((g : Perm α)⁻¹ z) = (ρ g)⁻¹ (f z) := by
  have := hT.equiv g⁻¹ z hz
  simpa using this

/-- An element fixing the block of `z` has `g^{B!} z = z`. -/
theorem SimTop.pow_factorial_apply (hT : SimTop ρ Ω f) {B : ℕ}
    (hfib : ∀ c, (Ω.filter fun z => f z = c).card ≤ B) (g : G) {z : α} (hz : z ∈ Ω)
    (hfix : ρ g (f z) = f z) : ((g : Perm α) ^ B.factorial) z = z := by
  set F := Ω.filter fun y => f y = f z
  have hF : ∀ y, (g : Perm α) y ∈ F ↔ y ∈ F := by
    intro y
    simp only [F, Finset.mem_filter]
    constructor
    swap
    · rintro ⟨hy, hfy⟩
      exact ⟨hT.inv g y hy, by rw [hT.equiv g y hy, hfy, hfix]⟩
    · rintro ⟨hy, hfy⟩
      have hy' := (hT.mem_iff g y).mp hy
      refine ⟨hy', ?_⟩
      rw [hT.equiv g y hy', ← hfix] at hfy
      exact (ρ g).injective hfy
  set σ := (g : Perm α).subtypePerm hF
  have hcard : Fintype.card (Perm {y // y ∈ F}) ∣ B.factorial := by
    rw [Fintype.card_perm, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial (hfib _)
  have hσ : σ ^ B.factorial = 1 := by
    obtain ⟨k, hk⟩ := hcard
    rw [hk, pow_mul, pow_card_eq_one, one_pow]
  have hzF : z ∈ F := Finset.mem_filter.mpr ⟨hz, rfl⟩
  have := congrArg (fun τ : Perm {y // y ∈ F} => (τ ⟨z, hzF⟩ : α)) hσ
  simp only [σ, Perm.subtypePerm_pow, Perm.subtypePerm_apply, Perm.one_apply] at this
  exact this

/-- **Lifting an element of prime order coprime to `B!`.** -/
theorem SimTop.exists_lift_cycle (hT : SimTop ρ Ω f) {B : ℕ}
    (hfib : ∀ c, (Ω.filter fun z => f z = c).card ≤ B) {J : Subgroup G}
    (hJ : ∀ g ∈ J, ∀ z ∉ Ω, (g : Perm α) z = z) (hA : alternatingGroup Δ ≤ J.map ρ)
    {a : Perm Δ} (haA : a ∈ alternatingGroup Δ) {ℓ : ℕ} (hℓ : a ^ ℓ = 1)
    (hcop : Nat.Coprime B.factorial ℓ) (hℓ1 : 1 < ℓ) :
    ∃ g ∈ J, ρ g = a ∧ ∀ z, (z ∉ Ω ∨ a (f z) = f z) → (g : Perm α) z = z := by
  obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hℓ1
  obtain ⟨g₀, hg₀J, hg₀⟩ := hA ((alternatingGroup Δ).pow_mem haA e)
  refine ⟨g₀ ^ B.factorial, J.pow_mem hg₀J _, ?_, ?_⟩
  · rw [map_pow, hg₀, ← pow_mul, mul_comm, ← Nat.div_add_mod (B.factorial * e) ℓ, he, pow_add,
      pow_mul, hℓ, one_pow, one_mul, pow_one]
  · rintro z (hz | hz)
    · rw [Subgroup.coe_pow]
      exact Perm.pow_apply_eq_self_of_apply_eq_self (hJ g₀ hg₀J z hz) _
    · by_cases hzΩ : z ∈ Ω
      · rw [Subgroup.coe_pow]
        refine hT.pow_factorial_apply hfib g₀ hzΩ ?_
        rw [hg₀]
        exact Perm.pow_apply_eq_self_of_apply_eq_self hz _
      · rw [Subgroup.coe_pow]
        exact Perm.pow_apply_eq_self_of_apply_eq_self (hJ g₀ hg₀J z hzΩ) _

/-- The `3`-cycle `U ↦ V ↦ W ↦ U`. -/
def cyc3 (U V W : Δ) : Perm Δ := swap U V * swap V W

/-- **The commutator of two localized lifts.** -/
theorem SimTop.comm_props (hT : SimTop ρ Ω f) {a d : G} {α' β' : Perm Δ} (ha : ρ a = α')
    (hd : ρ d = β') (hafix : ∀ z, (z ∉ Ω ∨ α' (f z) = f z) → (a : Perm α) z = z)
    (hdfix : ∀ z, (z ∉ Ω ∨ β' (f z) = f z) → (d : Perm α) z = z)
    {U V W : Δ} (hαU : α' U = V) (hβU : β' U = W) (hUV : U ≠ V) (hUW : U ≠ W) (hVW : V ≠ W)
    (hsupp : ∀ x, α' x ≠ x → β' x ≠ x → x = U) :
    ρ (a * d * a⁻¹ * d⁻¹) = cyc3 U V W ∧
      (∀ z, (z ∉ Ω ∨ (f z ≠ U ∧ f z ≠ V ∧ f z ≠ W)) →
        ((a * d * a⁻¹ * d⁻¹ : G) : Perm α) z = z) ∧
      ((a * d * a⁻¹ * d⁻¹ : G) : Perm α) ^ 3 = 1 := by
  -- facts on `Δ`
  have hαV : α' V ≠ V := fun h => hUV (α'.injective (by rw [hαU, h]))
  have hβW : β' W ≠ W := fun h => hUW (β'.injective (by rw [hβU, h]))
  have hβV : β' V = V := by
    by_contra h; exact hUV (hsupp V hαV h).symm
  have hαW : α' W = W := by
    by_contra h; exact hUW (hsupp W h hβW).symm
  set u₁ := α'⁻¹ U
  set w₁ := β'⁻¹ U
  have hu₁ : α' u₁ = U := perm_apply_inv _ _
  have hw₁ : β' w₁ = U := perm_apply_inv _ _
  have hu₁U : u₁ ≠ U := fun h => hUV (by rw [h] at hu₁; rw [← hαU, hu₁])
  have hw₁U : w₁ ≠ U := fun h => hUW (by rw [h] at hw₁; rw [← hβU, hw₁])
  have hβu₁ : β' u₁ = u₁ := by
    by_contra h; exact hu₁U (hsupp u₁ (by rw [hu₁]; exact Ne.symm hu₁U) h)
  have hαw₁ : α' w₁ = w₁ := by
    by_contra h; exact hw₁U (hsupp w₁ h (by rw [hw₁]; exact Ne.symm hw₁U))
  -- facts on coordinates
  have hfa : ∀ z ∈ Ω, f ((a : Perm α) z) = α' (f z) := fun z hz => by rw [hT.equiv a z hz, ha]
  have hfd : ∀ z ∈ Ω, f ((d : Perm α) z) = β' (f z) := fun z hz => by rw [hT.equiv d z hz, hd]
  have hfa' : ∀ z ∈ Ω, f ((a : Perm α)⁻¹ z) = α'⁻¹ (f z) := fun z hz => by
    rw [hT.equiv_inv a hz, ha]
  have hfd' : ∀ z ∈ Ω, f ((d : Perm α)⁻¹ z) = β'⁻¹ (f z) := fun z hz => by
    rw [hT.equiv_inv d hz, hd]
  have hΩa : ∀ z ∈ Ω, (a : Perm α) z ∈ Ω := fun z hz => hT.inv a z hz
  have hΩd : ∀ z ∈ Ω, (d : Perm α) z ∈ Ω := fun z hz => hT.inv d z hz
  have hΩa' : ∀ z ∈ Ω, (a : Perm α)⁻¹ z ∈ Ω := fun z hz => by
    have := hT.inv a⁻¹ z hz; simpa using this
  have hΩd' : ∀ z ∈ Ω, (d : Perm α)⁻¹ z ∈ Ω := fun z hz => by
    have := hT.inv d⁻¹ z hz; simpa using this
  have hainv : ∀ z, (z ∉ Ω ∨ α' (f z) = f z) → (a : Perm α)⁻¹ z = z := fun z hz => by
    rw [Perm.inv_eq_iff_eq]; exact (hafix z hz).symm
  have hdinv : ∀ z, (z ∉ Ω ∨ β' (f z) = f z) → (d : Perm α)⁻¹ z = z := fun z hz => by
    rw [Perm.inv_eq_iff_eq]; exact (hdfix z hz).symm
  have hc : ∀ z, ((a * d * a⁻¹ * d⁻¹ : G) : Perm α) z =
      (a : Perm α) ((d : Perm α) ((a : Perm α)⁻¹ ((d : Perm α)⁻¹ z))) := fun z => rfl
  -- the three block formulas
  have cU : ∀ z ∈ Ω, f z = U → ((a * d * a⁻¹ * d⁻¹ : G) : Perm α) z = (a : Perm α) z := by
    intro z hz hfz
    rw [hc]
    have h1 : f ((d : Perm α)⁻¹ z) = w₁ := by rw [hfd' z hz, hfz]
    rw [hainv _ (Or.inr (by rw [h1, hαw₁])), perm_apply_inv]
  have cV : ∀ z ∈ Ω, f z = V →
      ((a * d * a⁻¹ * d⁻¹ : G) : Perm α) z = (d : Perm α) ((a : Perm α)⁻¹ z) := by
    intro z hz hfz
    rw [hc, hdinv z (Or.inr (by rw [hfz, hβV]))]
    have h1 : f ((d : Perm α) ((a : Perm α)⁻¹ z)) = W := by
      rw [hfd _ (hΩa' z hz), hfa' z hz, hfz, ← hαU, perm_inv_apply, hβU]
    exact hafix _ (Or.inr (by rw [h1, hαW]))
  have cW : ∀ z ∈ Ω, f z = W →
      ((a * d * a⁻¹ * d⁻¹ : G) : Perm α) z = (d : Perm α)⁻¹ z := by
    intro z hz hfz
    rw [hc]
    have h1 : f ((d : Perm α)⁻¹ z) = U := by rw [hfd' z hz, hfz, ← hβU, perm_inv_apply]
    have h2 : f ((a : Perm α)⁻¹ ((d : Perm α)⁻¹ z)) = u₁ := by rw [hfa' _ (hΩd' z hz), h1]
    rw [hdfix _ (Or.inr (by rw [h2, hβu₁])), perm_apply_inv]
  have cfix : ∀ z, (z ∉ Ω ∨ (f z ≠ U ∧ f z ≠ V ∧ f z ≠ W)) →
      ((a * d * a⁻¹ * d⁻¹ : G) : Perm α) z = z := by
    rintro z (hz | ⟨hU, hV, hW⟩)
    · rw [hc, hdinv z (Or.inl hz), hainv z (Or.inl hz), hdfix z (Or.inl hz), hafix z (Or.inl hz)]
    · by_cases hzΩ : z ∈ Ω
      · rw [hc]
        by_cases hαz : α' (f z) = f z
        · by_cases hβz : β' (f z) = f z
          · rw [hdinv z (Or.inr hβz), hainv z (Or.inr hαz), hdfix z (Or.inr hβz),
              hafix z (Or.inr hαz)]
          · -- `f z` moved by `β'` only
            set z₁ := (d : Perm α)⁻¹ z
            have h1 : f z₁ = β'⁻¹ (f z) := hfd' z hzΩ
            have hx1U : β'⁻¹ (f z) ≠ U := fun h => hW (by rw [← hβU, ← h, perm_apply_inv])
            have hx1 : β' (β'⁻¹ (f z)) ≠ β'⁻¹ (f z) :=
              fun h => hβz ((congrArg β' ((perm_apply_inv β' _).symm.trans h)).trans
                (perm_apply_inv _ _))
            have hαx1 : α' (β'⁻¹ (f z)) = β'⁻¹ (f z) := by
              by_contra h; exact hx1U (hsupp _ h hx1)
            rw [hainv z₁ (Or.inr (by rw [h1, hαx1])), perm_apply_inv, hafix z (Or.inr hαz)]
        · have hβz : β' (f z) = f z := by
            by_contra h; exact hU (hsupp _ hαz h)
          rw [hdinv z (Or.inr hβz)]
          set z₂ := (a : Perm α)⁻¹ z
          have h2 : f z₂ = α'⁻¹ (f z) := hfa' z hzΩ
          have hx2U : α'⁻¹ (f z) ≠ U := fun h => hV (by rw [← hαU, ← h, perm_apply_inv])
          have hx2 : α' (α'⁻¹ (f z)) ≠ α'⁻¹ (f z) :=
            fun h => hαz ((congrArg α' ((perm_apply_inv α' _).symm.trans h)).trans
              (perm_apply_inv _ _))
          have hβx2 : β' (α'⁻¹ (f z)) = α'⁻¹ (f z) := by
            by_contra h; exact hx2U (hsupp _ hx2 h)
          rw [hdfix z₂ (Or.inr (by rw [h2, hβx2])), perm_apply_inv]
      · rw [hc, hdinv z (Or.inl hzΩ), hainv z (Or.inl hzΩ), hdfix z (Or.inl hzΩ),
          hafix z (Or.inl hzΩ)]
  refine ⟨?_, cfix, ?_⟩
  · -- the block projection
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha, hd]
    ext x
    simp only [Perm.coe_mul, Function.comp_apply, cyc3]
    by_cases hxU : x = U
    · subst hxU
      rw [show β'⁻¹ x = w₁ from rfl, Perm.inv_eq_iff_eq.mpr hαw₁.symm, hw₁, hαU,
        swap_apply_of_ne_of_ne hUV hUW, swap_apply_left]
    · by_cases hxV : x = V
      · subst hxV
        rw [Perm.inv_eq_iff_eq.mpr hβV.symm, ← hαU, perm_inv_apply, hβU, hαW, hαU,
          swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hUW) (Ne.symm hVW)]
      · by_cases hxW : x = W
        · subst hxW
          rw [← hβU, perm_inv_apply, show α'⁻¹ U = u₁ from rfl, hβu₁, hu₁, hβU,
            swap_apply_right, swap_apply_right]
        · rw [swap_apply_of_ne_of_ne hxV hxW, swap_apply_of_ne_of_ne hxU hxV]
          by_cases hαx : α' x = x
          · by_cases hβx : β' x = x
            · rw [Perm.inv_eq_iff_eq.mpr hβx.symm, Perm.inv_eq_iff_eq.mpr hαx.symm, hβx, hαx]
            · have hx1U : β'⁻¹ x ≠ U := fun h => hxW (by rw [← hβU, ← h, perm_apply_inv])
              have hx1 : β' (β'⁻¹ x) ≠ β'⁻¹ x :=
                fun h => hβx ((congrArg β' ((perm_apply_inv β' _).symm.trans h)).trans
                  (perm_apply_inv _ _))
              have hαx1 : α' (β'⁻¹ x) = β'⁻¹ x := by
                by_contra h; exact hx1U (hsupp _ h hx1)
              rw [Perm.inv_eq_iff_eq.mpr hαx1.symm, perm_apply_inv, hαx]
          · have hβx : β' x = x := by
              by_contra h; exact hxU (hsupp _ hαx h)
            have hx2U : α'⁻¹ x ≠ U := fun h => hxV (by rw [← hαU, ← h, perm_apply_inv])
            have hx2 : α' (α'⁻¹ x) ≠ α'⁻¹ x :=
              fun h => hαx ((congrArg α' ((perm_apply_inv α' _).symm.trans h)).trans
                (perm_apply_inv _ _))
            have hβx2 : β' (α'⁻¹ x) = α'⁻¹ x := by
              by_contra h; exact hx2U (hsupp _ hx2 h)
            rw [Perm.inv_eq_iff_eq.mpr hβx.symm, hβx2, perm_apply_inv]
  · -- `c³ = 1`
    ext z
    rw [pow_succ, pow_succ, pow_one, Perm.one_apply]
    simp only [Perm.coe_mul, Function.comp_apply]
    by_cases hzΩ : z ∈ Ω
    · by_cases hU : f z = U
      · rw [cU z hzΩ hU]
        have h1 : f ((a : Perm α) z) = V := by rw [hfa z hzΩ, hU, hαU]
        rw [cV _ (hΩa z hzΩ) h1, perm_inv_apply]
        have h2 : f ((d : Perm α) z) = W := by rw [hfd z hzΩ, hU, hβU]
        rw [cW _ (hΩd z hzΩ) h2, perm_inv_apply]
      · by_cases hV : f z = V
        · rw [cV z hzΩ hV]
          have h1 : f ((d : Perm α) ((a : Perm α)⁻¹ z)) = W := by
            rw [hfd _ (hΩa' z hzΩ), hfa' z hzΩ, hV, ← hαU, perm_inv_apply, hβU]
          rw [cW _ (hΩd _ (hΩa' z hzΩ)) h1, perm_inv_apply]
          have h2 : f ((a : Perm α)⁻¹ z) = U := by
            rw [hfa' z hzΩ, hV, ← hαU, perm_inv_apply]
          rw [cU _ (hΩa' z hzΩ) h2, perm_apply_inv]
        · by_cases hW : f z = W
          · rw [cW z hzΩ hW]
            have h1 : f ((d : Perm α)⁻¹ z) = U := by
              rw [hfd' z hzΩ, hW, ← hβU, perm_inv_apply]
            rw [cU _ (hΩd' z hzΩ) h1]
            have h2 : f ((a : Perm α) ((d : Perm α)⁻¹ z)) = V := by
              rw [hfa _ (hΩd' z hzΩ), h1, hαU]
            rw [cV _ (hΩa _ (hΩd' z hzΩ)) h2, perm_inv_apply, perm_apply_inv]
          · rw [cfix z (Or.inr ⟨hU, hV, hW⟩), cfix z (Or.inr ⟨hU, hV, hW⟩),
              cfix z (Or.inr ⟨hU, hV, hW⟩)]
    · rw [cfix z (Or.inl hzΩ), cfix z (Or.inl hzΩ), cfix z (Or.inl hzΩ)]

end Sim

section Dist

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_filter_triple_le_two {p : α → Prop} [DecidablePred p] (x y z : α)
    (h : ¬ (p x ∧ p y ∧ p z)) : (({x, y, z} : Finset α).filter p).card ≤ 2 := by
  by_cases hx : p x
  · by_cases hy : p y
    · have hz : ¬ p z := fun hz => h ⟨hx, hy, hz⟩
      calc (({x, y, z} : Finset α).filter p).card ≤ ({x, y} : Finset α).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            rcases hw with ⟨rfl | rfl | rfl, hw⟩
            · left; rfl
            · right; rfl
            · exact absurd hw hz
        _ ≤ 2 := Finset.card_le_two
    · calc (({x, y, z} : Finset α).filter p).card ≤ ({x, z} : Finset α).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            rcases hw with ⟨rfl | rfl | rfl, hw⟩
            · left; rfl
            · exact absurd hw hy
            · right; rfl
        _ ≤ 2 := Finset.card_le_two
  · calc (({x, y, z} : Finset α).filter p).card ≤ ({y, z} : Finset α).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with ⟨rfl | rfl | rfl, hw⟩
          · exact absurd hw hx
          · left; rfl
          · right; rfl
      _ ≤ 2 := Finset.card_le_two

/-- **Displacement of an element of order three supported on three cycled sets.** -/
theorem hammingDist_le_of_three (v : α → Bool) (c : Perm α) (h3 : c ^ 3 = 1)
    (S₁ S₂ S₃ : Finset α) (h12 : ∀ z ∈ S₁, c z ∈ S₂) (h23 : ∀ z ∈ S₂, c z ∈ S₃)
    (h31 : ∀ z ∈ S₃, c z ∈ S₁) (hfix : ∀ z, z ∉ S₁ → z ∉ S₂ → z ∉ S₃ → c z = z) :
    hammingDist v (v ∘ c) ≤ 2 * S₁.card := by
  have hc3 : ∀ z, c (c (c z)) = z := fun z => by
    have := congrArg (fun τ : Perm α => τ z) h3
    simpa [pow_succ] using this
  set D := Finset.univ.filter fun z => v z ≠ v (c z)
  have hD : hammingDist v (v ∘ c) = D.card := rfl
  set φ : α → α := fun z => if z ∈ S₁ then z else if z ∈ S₂ then c (c z) else c z
  have himg : D.image φ ⊆ S₁ := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hzD := (Finset.mem_filter.mp hz).2
    simp only [φ]
    split_ifs with h1 h2
    · exact h1
    · exact h31 _ (h23 _ h2)
    · by_cases h3' : z ∈ S₃
      · exact h31 _ h3'
      · exact absurd (by rw [hfix z h1 h2 h3']) hzD
  have hfib : ∀ w ∈ D.image φ, (D.filter fun z => φ z = w).card ≤ 2 := by
    intro w _
    calc (D.filter fun z => φ z = w).card ≤
          (({w, c w, c (c w)} : Finset α).filter fun z => v z ≠ v (c z)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨hzD, hφ⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hzD).2⟩
          simp only [φ] at hφ
          simp only [Finset.mem_insert, Finset.mem_singleton]
          split_ifs at hφ
          · left; exact hφ
          · right; left; rw [← hφ, hc3]
          · right; right; rw [← hφ, hc3]
      _ ≤ 2 := by
          apply card_filter_triple_le_two
          rintro ⟨h1, h2, h3'⟩
          rw [hc3] at h3'
          cases hv : v w <;> cases hv1 : v (c w) <;> cases hv2 : v (c (c w)) <;> simp_all
  calc hammingDist v (v ∘ c) = D.card := hD
    _ ≤ 2 * (D.image φ).card := Finset.card_le_mul_card_image D 2 hfib
    _ ≤ 2 * S₁.card := Nat.mul_le_mul_left 2 (Finset.card_le_card himg)

end Dist

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
