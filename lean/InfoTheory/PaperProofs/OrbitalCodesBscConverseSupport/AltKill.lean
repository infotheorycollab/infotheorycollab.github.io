import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.HalvingStep
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Alternating sections (Theorem 4, Step 1, and the diagonal classes of Section V).

Let `Δ` be a finite set of `m ≥ 5` points. We use three facts about `Alt(Δ)`, all derived here
from the simplicity of `Alt(Δ)` (in Mathlib):

* `normal_eq_bot_or_alt_le`: a subgroup `N` normalized by a group `Y ⊇ Alt(Δ)` is trivial or
  contains `Alt(Δ)` (the centralizer of `Alt(Δ)` in `Sym(Δ)` is trivial, `eq_one_of_commute_alt`);
* `alt_le_map_of_relIndex_lt`: if `ρ(H) ⊇ Alt(Δ)` and `[H : U] < m`, then `ρ(U) ⊇ Alt(Δ)`
  (`Alt(Δ)` has no proper subgroup of index `< m`);
* `alt_le_map_inf`: for normal `L, K` with `ρ(L), ρ(K) ⊇ Alt(Δ)`, also `ρ(L ⊓ K) ⊇ Alt(Δ)`
  (commutator argument; it replaces the subdirect-product lemma). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv

section Alt

variable {Δ : Type*} [Fintype Δ] [DecidableEq Δ]

theorem swap_mul_swap_mem_alt {x a b : Δ} (hxa : x ≠ a) (hab : a ≠ b) :
    swap x a * swap a b ∈ alternatingGroup Δ := by
  rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hxa, Perm.sign_swap hab]
  decide

theorem exists_two_ne (h4 : 4 ≤ Fintype.card Δ) (x y : Δ) :
    ∃ a b : Δ, a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ b := by
  have hc : 1 < ((Finset.univ.erase x).erase y).card := by
    have h1 := Finset.card_erase_le (s := Finset.univ.erase x) (a := y)
    have h2 : (Finset.univ.erase x).card = Fintype.card Δ - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h3 := Finset.pred_card_le_card_erase (s := Finset.univ.erase x) (a := y)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
  exact ⟨a, b, ha.2, ha.1, hb.2, hb.1, hab⟩

/-- The centralizer of `Alt(Δ)` in `Sym(Δ)` is trivial when `|Δ| ≥ 4`. -/
theorem eq_one_of_commute_alt (h4 : 4 ≤ Fintype.card Δ) {n : Perm Δ}
    (hn : ∀ a ∈ alternatingGroup Δ, n * a = a * n) : n = 1 := by
  ext x
  by_contra hx
  change ¬ n x = x at hx
  obtain ⟨a, b, hax, hay, hbx, hby, hab⟩ := exists_two_ne h4 x (n x)
  have h := congrArg (fun f : Perm Δ => f x) (hn _ (swap_mul_swap_mem_alt (Ne.symm hax) hab))
  simp only [Perm.mul_apply] at h
  rw [swap_apply_of_ne_of_ne (Ne.symm hax) (Ne.symm hbx), swap_apply_left,
    swap_apply_of_ne_of_ne (Ne.symm hay) (Ne.symm hby),
    swap_apply_of_ne_of_ne hx (Ne.symm hay)] at h
  exact hax (n.injective h)

theorem alt_ne_bot (h3 : 3 ≤ Fintype.card Δ) : alternatingGroup Δ ≠ ⊥ := by
  intro h
  obtain ⟨x⟩ : Nonempty Δ := Fintype.card_pos_iff.mp (by omega)
  have h4 : 2 ≤ (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h4
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
  have hm := swap_mul_swap_mem_alt (Ne.symm ha) hab
  rw [h, Subgroup.mem_bot] at hm
  have := congrArg (fun f : Perm Δ => f x) hm
  simp only [Perm.mul_apply, Perm.one_apply] at this
  rw [swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb), swap_apply_left] at this
  exact ha this

theorem not_commute_alt (h5 : 5 ≤ Fintype.card Δ) :
    ¬ ∀ a ∈ alternatingGroup Δ, ∀ b ∈ alternatingGroup Δ, a * b = b * a := by
  intro h
  apply alt_ne_bot (Δ := Δ) (by omega)
  rw [eq_bot_iff]
  intro a ha
  rw [Subgroup.mem_bot]
  exact eq_one_of_commute_alt (by omega) (fun b hb => h a ha b hb)

/-- A subgroup normalized by `Y ⊇ Alt(Δ)` is trivial or contains `Alt(Δ)`. -/
theorem normal_eq_bot_or_alt_le (h5 : 5 ≤ Fintype.card Δ) {Y N : Subgroup (Perm Δ)}
    (hAY : alternatingGroup Δ ≤ Y) (hN : ∀ y ∈ Y, ∀ n ∈ N, y * n * y⁻¹ ∈ N) :
    N = ⊥ ∨ alternatingGroup Δ ≤ N := by
  have : (N.subgroupOf (alternatingGroup Δ)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hN g (hAY g.2) n hn⟩
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Δ)
      (by rw [Nat.card_eq_fintype_card]; exact h5) (N := N.subgroupOf (alternatingGroup Δ))
    with h | h
  · left
    rw [Subgroup.subgroupOf_eq_bot] at h
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    refine eq_one_of_commute_alt (by omega) (fun a ha => ?_)
    have hc : n * a * n⁻¹ * a⁻¹ ∈ N ⊓ alternatingGroup Δ := by
      constructor
      · have := hN a (hAY ha) n⁻¹ (N.inv_mem hn)
        have h2 := N.mul_mem hn this
        simpa [mul_assoc] using h2
      · have h1 : n * a * n⁻¹ ∈ alternatingGroup Δ := by
          rw [Perm.mem_alternatingGroup] at ha ⊢
          simp [Perm.sign_mul, ha]
        exact (alternatingGroup Δ).mul_mem h1 ((alternatingGroup Δ).inv_mem ha)
    have h1 : n * a * n⁻¹ * a⁻¹ = 1 := by
      have := h.le_bot hc
      simpa using this
    have h2 : n * a * n⁻¹ = a := by
      have := congrArg (· * a) h1
      simpa using this
    calc n * a = n * a * n⁻¹ * n := by group
      _ = a * n := by rw [h2]
  · right
    exact Subgroup.subgroupOf_eq_top.mp h

/-- `Alt(Δ)` has no proper subgroup of index less than `|Δ|` (`|Δ| ≥ 5`). -/
theorem alt_le_of_relIndex_lt (h5 : 5 ≤ Fintype.card Δ) {V : Subgroup (Perm Δ)}
    (hV : V.relIndex (alternatingGroup Δ) < Fintype.card Δ) : alternatingGroup Δ ≤ V := by
  set W := V.subgroupOf (alternatingGroup Δ)
  have hW : W.index < Fintype.card Δ := hV
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Δ)
      (by rw [Nat.card_eq_fintype_card]; exact h5) (N := W.normalCore) with h | h
  · exfalso
    have h1 : W.normalCore.index ≤ W.index.factorial := index_normalCore_le_factorial W
    rw [h, Subgroup.index_bot] at h1
    have : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have h2 : Nat.card (alternatingGroup Δ) = (Fintype.card Δ).factorial / 2 := by
      rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    have h3 : W.index.factorial ≤ (Fintype.card Δ - 1).factorial :=
      Nat.factorial_le (by omega)
    have h4 : (Fintype.card Δ).factorial = Fintype.card Δ * (Fintype.card Δ - 1).factorial := by
      conv_lhs => rw [show Fintype.card Δ = (Fintype.card Δ - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      congr 1
      omega
    have h6 := Nat.factorial_pos (Fintype.card Δ - 1)
    have h7 : (Fintype.card Δ - 1).factorial + 1 ≤ (Fintype.card Δ).factorial / 2 := by
      rw [h4]
      apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
      nlinarith
    omega
  · have : W = ⊤ := top_le_iff.mp (h ▸ W.normalCore_le)
    exact Subgroup.subgroupOf_eq_top.mp this

end Alt

section Kill

variable {Δ : Type*} [Fintype Δ] [DecidableEq Δ] {Γ : Type*} [Group Γ] [Finite Γ]

/-- The image of a subgroup has relative index at most the original one. -/
theorem relIndex_map_le (ρ : Γ →* Perm Δ) {U H : Subgroup Γ} (hUH : U ≤ H) :
    (U.map ρ).relIndex (H.map ρ) ≤ U.relIndex H := by
  have hsurj := ρ.subgroupMap_surjective H
  have hd := Subgroup.index_map_dvd (H := U.subgroupOf H) hsurj
  have heq : (U.subgroupOf H).map (ρ.subgroupMap H) = (U.map ρ).subgroupOf (H.map ρ) := by
    ext ⟨y, hy⟩
    rw [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hxU, hx⟩
      refine ⟨x, hxU, ?_⟩
      exact congrArg Subtype.val hx
    · rintro ⟨x, hxU, hx⟩
      refine ⟨⟨x, hUH hxU⟩, hxU, ?_⟩
      exact Subtype.ext hx
  rw [heq] at hd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hd

/-- **Killing a small-index subgroup.** If `ρ(H) ⊇ Alt(Δ)` and `[H : U] < |Δ|`, then
`ρ(U) ⊇ Alt(Δ)`. -/
theorem alt_le_map_of_relIndex_lt (h5 : 5 ≤ Fintype.card Δ) (ρ : Γ →* Perm Δ)
    {U H : Subgroup Γ} (hUH : U ≤ H) (hA : alternatingGroup Δ ≤ H.map ρ)
    (hidx : U.relIndex H < Fintype.card Δ) : alternatingGroup Δ ≤ U.map ρ := by
  apply alt_le_of_relIndex_lt h5
  have h1 : (U.map ρ).relIndex (alternatingGroup Δ) ≤ (U.map ρ).relIndex (H.map ρ) :=
    Subgroup.relIndex_le_of_le_right hA Subgroup.index_ne_zero_of_finite
  exact lt_of_le_of_lt (h1.trans (relIndex_map_le ρ hUH)) hidx

/-- The image of a normal subgroup of `Γ` under `ρ` with `ρ(Γ) ⊇ Alt(Δ)` is trivial or
contains `Alt(Δ)`. -/
theorem map_eq_bot_or_alt_le (h5 : 5 ≤ Fintype.card Δ) (ρ : Γ →* Perm Δ) {H K : Subgroup Γ}
    (hA : alternatingGroup Δ ≤ H.map ρ) (hK : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) :
    K.map ρ = ⊥ ∨ alternatingGroup Δ ≤ K.map ρ := by
  refine normal_eq_bot_or_alt_le h5 hA ?_
  rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
  exact ⟨h * k * h⁻¹, hK h hh k hk, by simp⟩

/-- **Separation of diagonal classes.** For normal subgroups `L, K` of `Γ` whose images both
contain `Alt(Δ)`, the image of `L ⊓ K` contains `Alt(Δ)`. -/
theorem alt_le_map_inf (h5 : 5 ≤ Fintype.card Δ) (ρ : Γ →* Perm Δ) {L K : Subgroup Γ}
    [L.Normal] [K.Normal] (hL : alternatingGroup Δ ≤ L.map ρ)
    (hK : alternatingGroup Δ ≤ K.map ρ) : alternatingGroup Δ ≤ (L ⊓ K).map ρ := by
  rcases map_eq_bot_or_alt_le h5 ρ (H := L) (K := L ⊓ K) hL
      (fun h hh k hk => ⟨L.mul_mem (L.mul_mem hh hk.1) (L.inv_mem hh),
        ‹K.Normal›.conj_mem k hk.2 h⟩) with h | h
  · exfalso
    apply not_commute_alt (Δ := Δ) h5
    intro a ha b hb
    obtain ⟨l, hl, rfl⟩ := hL ha
    obtain ⟨k, hk, rfl⟩ := hK hb
    have hc : l * k * l⁻¹ * k⁻¹ ∈ L ⊓ K := by
      constructor
      · have h2 := (‹L.Normal›).conj_mem l⁻¹ (L.inv_mem hl) k
        have h3 := L.mul_mem hl h2
        simpa [mul_assoc] using h3
      · exact K.mul_mem (‹K.Normal›.conj_mem k hk l) (K.inv_mem hk)
    have h1 : ρ (l * k * l⁻¹ * k⁻¹) = 1 := by
      have : ρ (l * k * l⁻¹ * k⁻¹) ∈ (L ⊓ K).map ρ := ⟨_, hc, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      exact this
    simp only [map_mul, map_inv] at h1
    calc ρ l * ρ k = ρ l * ρ k * (ρ l)⁻¹ * (ρ k)⁻¹ * (ρ k * ρ l) := by group
      _ = ρ k * ρ l := by rw [h1, one_mul]
  · exact h

end Kill

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
