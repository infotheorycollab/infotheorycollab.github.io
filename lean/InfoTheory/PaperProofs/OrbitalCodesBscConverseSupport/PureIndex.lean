import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureLocal
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Classes
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Support

/-! The full wreath group of an isolated class and the index of its pure part.

`locWreath hT` is the group of all permutations supported on `Ω` that permute the blocks and are
local on every block. It contains every localized element of `J` and, after choosing block
coordinates, it is `N ≀ S_m` (see `PureWreath`).

`PureTop.reduce`: an element of `locWreath` with even top is, up to a left factor in
`J ∩ locWreath`, supported on one prescribed block. Hence
`[locWreath : J ∩ locWreath] ≤ 2 B!` when that block has `B` coordinates
(`PureTop.relIndex_pure_le`). This is the one-shot enlargement index of Lemma 4. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
  {G : Subgroup (Perm α)} {ρ : G →* Perm Δ} {Ω : Finset α} {f : α → Δ} {J : Subgroup G}

/-- `q` permutes the blocks of `Ω` according to `π`. -/
def HasTop (Ω : Finset α) (f : α → Δ) (q : Perm α) (π : Perm Δ) : Prop :=
  ∀ z ∈ Ω, q z ∈ Ω ∧ f (q z) = π (f z)

theorem HasTop.mul {q q' : Perm α} {π π' : Perm Δ} (h : HasTop Ω f q π)
    (h' : HasTop Ω f q' π') : HasTop Ω f (q * q') (π * π') := fun z hz => by
  obtain ⟨h1, h2⟩ := h' z hz
  obtain ⟨h3, h4⟩ := h _ h1
  exact ⟨h3, by rw [Perm.mul_apply, h4, h2, Perm.mul_apply]⟩

theorem HasTop.inv {q : Perm α} {π : Perm Δ} (h : HasTop Ω f q π)
    (hout : ∀ z ∉ Ω, q z = z) : HasTop Ω f q⁻¹ π⁻¹ := fun z hz => by
  have h1 : q⁻¹ z ∈ Ω := by
    by_contra hc
    have h2 := hout _ hc
    rw [perm_apply_inv] at h2
    exact hc (h2 ▸ hz)
  refine ⟨h1, ?_⟩
  have h2 := (h _ h1).2
  rw [perm_apply_inv] at h2
  rw [h2, perm_inv_apply]

theorem PureTop.hasTop (hT : PureTop ρ Ω f J) (g : G) : HasTop Ω f (g : Perm α) (ρ g) :=
  fun z hz => ⟨hT.inv g z hz, hT.equiv g z hz⟩

/-- **The full wreath group of the class.** -/
def locWreath (hT : PureTop ρ Ω f J) : Subgroup (Perm α) where
  carrier := {q | (∀ z ∉ Ω, q z = z) ∧ (∃ π, HasTop Ω f q π) ∧ ∀ U, Loc Ω f J q U}
  mul_mem' := by
    rintro q q' ⟨ho, ⟨π, hπ⟩, hl⟩ ⟨ho', ⟨π', hπ'⟩, hl'⟩
    refine ⟨fun z hz => ?_, ⟨_, hπ.mul hπ'⟩, fun U => ?_⟩
    · rw [Perm.mul_apply, ho' z hz, ho z hz]
    · exact hT.loc_mul (hl' U) (fun z hz hfz => by rw [(hπ' z hz).2, hfz]) (hl (π' U))
  one_mem' := ⟨fun _ _ => rfl, ⟨1, fun z hz => ⟨hz, rfl⟩⟩,
    fun U => ⟨1, J.one_mem, ⟨U, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩⟩
  inv_mem' := by
    rintro q ⟨ho, ⟨π, hπ⟩, hl⟩
    refine ⟨fun z hz => inv_fix (ho z hz), ⟨_, hπ.inv ho⟩, fun V => ?_⟩
    refine hT.loc_inv (hl (π⁻¹ V)) fun z hz hfz => ?_
    rw [(hπ z hz).2, hfz, perm_apply_inv]

theorem mem_locWreath {hT : PureTop ρ Ω f J} {q : Perm α} :
    q ∈ locWreath hT ↔ (∀ z ∉ Ω, q z = z) ∧ (∃ π, HasTop Ω f q π) ∧ ∀ U, Loc Ω f J q U := Iff.rfl

theorem PureTop.mem_locWreath_of_fixes (hT : PureTop ρ Ω f J) {j : G} (hj : j ∈ J) {Z : Δ}
    (hZ : Fixes Ω f (j : Perm α) Z) : (j : Perm α) ∈ locWreath hT :=
  ⟨hT.pure j hj, ⟨_, hT.hasTop j⟩, fun U => hT.loc_of_mem hj hZ U⟩

/-- **Reduction to one block.** -/
theorem PureTop.reduce (hT : PureTop ρ Ω f J) (Y₀ : Δ) :
    ∀ (n : ℕ) (A : Finset Δ) (q : Perm α) (π : Perm Δ), Aᶜ.card = n → Y₀ ∉ A →
      q ∈ locWreath hT → HasTop Ω f q π → Perm.sign π = 1 → (∀ Y ∈ A, Fixes Ω f q Y) →
      ∃ j ∈ J, (j : Perm α) ∈ locWreath hT ∧
        ∀ z ∈ Ω, f z ≠ Y₀ → ((j : Perm α) * q) z = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A q π hn hY₀ hq hπ hsign hA
  by_cases hall : ∀ U, U ∉ A → U = Y₀
  · refine ⟨1, J.one_mem, (locWreath hT).one_mem, fun z hz hfz => ?_⟩
    have : f z ∈ A := by by_contra h; exact hfz (hall _ h)
    rw [Subgroup.coe_one, one_mul]
    exact hA _ this z hz rfl
  push_neg at hall
  obtain ⟨U, hUA, hUY⟩ := hall
  have hπA : ∀ Y ∈ A, π Y = Y := by
    intro Y hY
    obtain ⟨z, hz, rfl⟩ := hT.surj Y
    rw [← (hπ z hz).2, hA _ hY z hz rfl]
  -- it suffices to find a localized element agreeing with `q` on `U`
  suffices H : ∃ b ∈ J, (∃ Z, Fixes Ω f (b : Perm α) Z) ∧ Agree Ω f (b : Perm α) q U ∧
      (∀ Y ∈ A, Fixes Ω f (b : Perm α) Y) ∧ Perm.sign (ρ b) = 1 by
    obtain ⟨b, hbJ, ⟨Z, hbZ⟩, hbU, hbA, hbs⟩ := H
    have hbQ := hT.mem_locWreath_of_fixes hbJ hbZ
    have hcard : (insert U A)ᶜ.card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.compl_ssubset_compl]
      exact Finset.ssubset_insert hUA
    obtain ⟨j, hjJ, hjQ, hj⟩ := ih _ hcard (insert U A) ((b : Perm α)⁻¹ * q) ((ρ b)⁻¹ * π) rfl
      (by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hUY, hY₀⟩)
      ((locWreath hT).mul_mem ((locWreath hT).inv_mem hbQ) hq)
      (((hT.hasTop b).inv (hT.pure b hbJ)).mul hπ)
      (by rw [map_mul, map_inv, hbs, hsign]; rfl)
      (fun Y hY z hz hfz => by
        rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
        rcases Finset.mem_insert.mp hY with rfl | hY
        · exact (hbU z hz hfz).symm
        · rw [hA Y hY z hz hfz, hbA Y hY z hz hfz])
    refine ⟨j * b⁻¹, J.mul_mem hjJ (J.inv_mem hbJ), ?_, fun z hz hfz => ?_⟩
    · exact (locWreath hT).mul_mem hjQ ((locWreath hT).inv_mem hbQ)
    · have := hj z hz hfz
      rwa [← mul_assoc] at this
  obtain ⟨g, hgJ, ⟨Z, hgZ⟩, hgU⟩ := hq.2.2 U
  have hπU : ρ g U = π U := by
    obtain ⟨z, hz, rfl⟩ := hT.surj U
    rw [← hT.equiv g z hz, ← hgU z hz rfl, (hπ z hz).2]
  have hbig := hT.big
  by_cases hV : π U = U
  · obtain ⟨b, hbJ, hba, hbf, hb1⟩ := hT.balanced hgJ hgZ (hπU.trans hV) (Ne.symm hUY)
    obtain ⟨Z', hZ'⟩ := exists_avoid ({U, Y₀} : Finset Δ) (by
      have := Finset.card_le_two (a := U) (b := Y₀); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hZ'
    refine ⟨b, hbJ, ⟨Z', hbf Z' hZ'.1 hZ'.2⟩, fun z hz hfz => ?_, fun Y hY => ?_, ?_⟩
    · rw [hba z hz hfz, hgU z hz hfz]
    · exact hbf Y (fun h => hUA (h ▸ hY)) (fun h => hY₀ (h ▸ hY))
    · rw [hb1, map_one]
  · have hVA : π U ∉ A := fun h => hV (π.injective (hπA _ h))
    obtain ⟨W, hWA, hWU, hWV⟩ : ∃ W, W ∉ A ∧ W ≠ U ∧ W ≠ π U := by
      by_contra hc
      push_neg at hc
      have hVV : π (π U) = U := by
        by_contra hne
        have h1 : π (π U) ∉ A := fun h => by
          have h2 := π.injective (hπA _ h)
          exact hVA (h2 ▸ h)
        exact hV (π.injective (hc _ h1 hne))
      have hsw : π = swap U (π U) := by
        ext Y
        by_cases h1 : Y = U
        · rw [h1, swap_apply_left]
        · by_cases h2 : Y = π U
          · rw [h2, swap_apply_right, hVV]
          · rw [swap_apply_of_ne_of_ne h1 h2]
            refine hπA Y ?_
            by_contra h3
            exact h2 (hc Y h3 h1)
      rw [hsw, Perm.sign_swap (Ne.symm hV)] at hsign
      exact absurd hsign (by decide)
    obtain ⟨b, hbJ, hba, hbf, hbs⟩ := hT.loc_three hgJ hgZ hπU (Ne.symm hV) (Ne.symm hWU)
      (Ne.symm hWV)
    obtain ⟨Z', hZ'⟩ := exists_avoid ({U, π U, W} : Finset Δ) (by
      have := Finset.card_le_three (a := U) (b := π U) (c := W); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hZ'
    refine ⟨b, hbJ, ⟨Z', hbf Z' hZ'.1 hZ'.2.1 hZ'.2.2⟩, fun z hz hfz => ?_, fun Y hY => ?_, hbs⟩
    · rw [hba z hz hfz, hgU z hz hfz]
    · exact hbf Y (fun h => hUA (h ▸ hY)) (fun h => hVA (h ▸ hY)) (fun h => hWA (h ▸ hY))

/-- The coordinates of a block. -/
def fib (Ω : Finset α) (f : α → Δ) (Y : Δ) : Finset α := Ω.filter fun z => f z = Y

theorem mem_fib {Y : Δ} {z : α} : z ∈ fib Ω f Y ↔ z ∈ Ω ∧ f z = Y := Finset.mem_filter

/-- The pure part of the wreath group. -/
def purePart (hT : PureTop ρ Ω f J) : Subgroup (Perm α) := J.map G.subtype ⊓ locWreath hT

/-- **The enlargement index.** -/
theorem PureTop.relIndex_pure_le (hT : PureTop ρ Ω f J) (Y₀ : Δ) :
    (purePart hT).relIndex (locWreath hT) ≤ 2 * ((fib Ω f Y₀).card).factorial := by
  classical
  -- a fixed element with odd top, if there is one
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ → Perm α, ∀ q ∈ locWreath hT, ∀ π, HasTop Ω f q π →
      s (Perm.sign π) ∈ locWreath hT ∧ ∃ π', HasTop Ω f (s (Perm.sign π)) π' ∧
        Perm.sign π' = Perm.sign π := by
    have : ∀ ε : ℤˣ, ∃ s : Perm α, ∀ q ∈ locWreath hT, ∀ π, HasTop Ω f q π →
        Perm.sign π = ε → s ∈ locWreath hT ∧ ∃ π', HasTop Ω f s π' ∧ Perm.sign π' = ε := by
      intro ε
      by_cases h : ∃ q ∈ locWreath hT, ∃ π, HasTop Ω f q π ∧ Perm.sign π = ε
      · obtain ⟨q, hq, π, hπ, he⟩ := h
        exact ⟨q, fun _ _ _ _ _ => ⟨hq, π, hπ, he⟩⟩
      · push_neg at h
        exact ⟨1, fun q hq π hπ he => absurd he (h q hq π hπ)⟩
    choose s hs using this
    exact ⟨s, fun q hq π hπ => hs _ q hq π hπ rfl⟩
  have key : ∀ q : Perm α, ∃ x : ℤˣ × Perm {z // z ∈ fib Ω f Y₀}, q ∈ locWreath hT →
      ∃ j ∈ purePart hT, j * (q⁻¹ * s x.1) = Perm.ofSubtype x.2 := by
    intro q
    by_cases hq : q ∈ locWreath hT
    swap
    · exact ⟨1, fun h => absurd h hq⟩
    obtain ⟨π, hπ⟩ := hq.2.1
    obtain ⟨hsQ, π', hπ', hsgn⟩ := hs q hq π hπ
    have hrQ : q⁻¹ * s (Perm.sign π) ∈ locWreath hT :=
      (locWreath hT).mul_mem ((locWreath hT).inv_mem hq) hsQ
    obtain ⟨j, hjJ, hjQ, hj⟩ := hT.reduce Y₀ _ ∅ _ _ rfl (Finset.notMem_empty _) hrQ
      ((hπ.inv hq.1).mul hπ') (by
        rw [map_mul, map_inv, hsgn, inv_mul_cancel]) (by simp)
    set e := (j : Perm α) * (q⁻¹ * s (Perm.sign π)) with he
    have heQ : e ∈ locWreath hT := (locWreath hT).mul_mem hjQ hrQ
    have heo : e ∈ outsideFix (fib Ω f Y₀) := by
      intro z hz
      by_cases hzΩ : z ∈ Ω
      · exact hj z hzΩ fun h => hz (mem_fib.mpr ⟨hzΩ, h⟩)
      · exact heQ.1 z hzΩ
    refine ⟨(Perm.sign π, e.subtypePerm (mem_iff_of_mem_outsideFix heo)), fun _ =>
      ⟨j, ⟨⟨j, hjJ, rfl⟩, hjQ⟩, ?_⟩⟩
    rw [Perm.ofSubtype_subtypePerm]
    intro z hz
    by_contra hc
    exact hz (heo z hc)
  choose F hF using key
  have h := relIndex_le_of_maps (U := purePart hT) (H := locWreath hT)
    (Finset.univ : Finset (ℤˣ × Perm {z // z ∈ fib Ω f Y₀})) F (fun _ _ => Finset.mem_univ _)
    (fun q hq q' hq' he => by
      obtain ⟨j, hj, hjq⟩ := hF q hq
      obtain ⟨j', hj', hjq'⟩ := hF q' hq'
      rw [← he] at hjq'
      have h1 : j * (q⁻¹ * s (F q).1) = j' * (q'⁻¹ * s (F q).1) := hjq.trans hjq'.symm
      rw [← mul_assoc, ← mul_assoc] at h1
      have h2 : j * q⁻¹ = j' * q'⁻¹ := mul_right_cancel h1
      have h3 : q⁻¹ * q' = j⁻¹ * j' := by
        have : q⁻¹ = j⁻¹ * (j' * q'⁻¹) := by rw [← h2]; group
        rw [this]; group
      rw [h3]
      exact (purePart hT).mul_mem ((purePart hT).inv_mem hj) hj')
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_coe]
  rfl

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
