import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Classes

/-! Theorem 4, Step 1: the pure part of the class still has an alternating top.

In the situation `IsoCase S G y₁`, let `ρ` be the block action of `G` on the `m` blocks of the
orbit of `y₁` and let `J = {g ∈ G : g fixes every coordinate outside the class}`. Then
`ρ(J) ⊇ Alt(m)` (`IsoCase.alt_pure`).

The proof follows the paper's Step 1 without sections: first intersect with the kernels of the
other degree-`m` classes (`alt_le_map_inf`, the commutator form of the subdirect-product
argument), then fix the exterior coordinates one at a time. Fixing the block of a coordinate
costs an index at most its degree, and fixing the coordinate inside its block costs at most its
width; both are below `m`, so `alt_le_map_of_relIndex_lt` keeps `Alt(m)` in the image. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

open Classical in
/-- `ρ_A(U) ⊇ Alt`, for the action of `G` on the cosets of `A`. -/
def AltIn {G : Subgroup (Perm α)} (A U : Subgroup G) : Prop :=
  letI : Fintype (G ⧸ A) := Fintype.ofFinite _
  alternatingGroup (G ⧸ A) ≤ U.map (MulAction.toPermHom G (G ⧸ A))

theorem altIn_top_iff {G : Subgroup (Perm α)} (A : Subgroup G) : AltIn A ⊤ ↔ IsAltTop A := by
  unfold AltIn IsAltTop
  rw [MonoidHom.range_eq_map]

theorem AltIn.mono {G : Subgroup (Perm α)} {A U V : Subgroup G} (h : AltIn A U) (hUV : U ≤ V) :
    AltIn A V :=
  le_trans h (Subgroup.map_mono hUV)

open Classical in
theorem card_quot_eq_index {G : Subgroup (Perm α)} (A : Subgroup G) :
    letI : Fintype (G ⧸ A) := Fintype.ofFinite _
    Fintype.card (G ⧸ A) = A.index := by
  rw [Fintype.card_eq_nat_card, Subgroup.index]

section Step1

open Classical

variable {S : ℕ} {G : Subgroup (Perm α)} {y₁ : α}

theorem fix_of_card_le_one {z : α} (hz : (orbitF G z).card ≤ 1) (g : G) : (g : Perm α) z = z :=
  Finset.card_le_one.mp hz _ (mem_orbitF.mpr ⟨g, rfl⟩) _ (self_mem_orbitF G z)

theorem exists_coset_of_mem (z : α) :
    ∃ g₀ : G, (g₀ : Perm α) (rep G z) = z :=
  mem_orbitF.mp (mem_orbitF_comm (rep_mem z))

/-- A subgroup `U` of `G` fixing the block of `z` maps `z` into that block; fixing `z` then
costs index at most `wid G z`. -/
theorem relIndex_pstab_le {z : α} {U : Subgroup G} (g₀ : G) (hg₀ : (g₀ : Perm α) (rep G z) = z)
    (hU : ∀ h ∈ U, (h : Perm α) z ∈ blk (bsys G z) (rep G z) (g₀ : G ⧸ bsys G z)) :
    (U ⊓ pstab G z).relIndex U ≤ wid G z := by
  have h := relIndex_le_of_maps (U := U ⊓ pstab G z) (H := U)
    (blk (bsys G z) (rep G z) (g₀ : G ⧸ bsys G z)) (fun h => (h : Perm α) z) hU
    (fun h hh h' hh' he => Subgroup.mem_inf.mpr ⟨U.mul_mem (U.inv_mem hh) hh', by
      rw [mem_pstab]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.coe_mul, Function.comp_apply]
      rw [← he]; simp⟩)
  rw [card_blk] at h
  exact h

theorem mem_blk_of_smul {z : α} (g₀ : G) (hg₀ : (g₀ : Perm α) (rep G z) = z) {h : G}
    (hh : h • (g₀ : G ⧸ bsys G z) = (g₀ : G ⧸ bsys G z)) :
    (h : Perm α) z ∈ blk (bsys G z) (rep G z) (g₀ : G ⧸ bsys G z) := by
  refine mem_blk.mpr ⟨h * g₀, ?_, ?_⟩
  · rw [← hh]; rfl
  · rw [Subgroup.coe_mul, Perm.coe_mul, Function.comp_apply, hg₀]

theorem mem_blk_self {z : α} (g₀ : G) (hg₀ : (g₀ : Perm α) (rep G z) = z) :
    z ∈ blk (bsys G z) (rep G z) (g₀ : G ⧸ bsys G z) := by
  have := mem_blk_mk (bsys G z) (rep G z) g₀
  rwa [hg₀] at this

theorem altIn_iff {G : Subgroup (Perm α)} (A U : Subgroup G) [inst : Fintype (G ⧸ A)] :
    AltIn A U ↔ alternatingGroup (G ⧸ A) ≤ U.map (MulAction.toPermHom G (G ⧸ A)) := by
  unfold AltIn
  have : inst = Fintype.ofFinite _ := Subsingleton.elim _ _
  subst this
  rfl

/-- Step 1 for an arbitrary `Fintype` instance on the block set. -/
theorem IsoCase.alt_pure_aux (h : IsoCase S G y₁) (hS : 1024 ≤ S)
    [Fintype (G ⧸ bsys G y₁)] :
    alternatingGroup (G ⧸ bsys G y₁) ≤ ((outsideFix (cls S G y₁)).comap G.subtype).map
      (MulAction.toPermHom G (G ⧸ bsys G y₁)) := by
  set ρ := MulAction.toPermHom G (G ⧸ (bsys G y₁))
  set m := deg G y₁
  have hcard : Fintype.card (G ⧸ (bsys G y₁)) = m := by rw [Fintype.card_eq_nat_card]; rfl
  have hSm : S < m := h.deg_gt h.big1
  have h5 : 5 ≤ Fintype.card (G ⧸ (bsys G y₁)) := by omega
  have hTop : alternatingGroup (G ⧸ (bsys G y₁)) ≤ (⊤ : Subgroup G).map ρ :=
    (altIn_iff (bsys G y₁) ⊤).mp ((altIn_top_iff (bsys G y₁)).mpr (h.good y₁ h.big1).2)
  set E := Finset.univ.filter fun z =>
    Big S G z ∧ deg G z = m ∧ kerP G z ≠ kerP G y₁ with hE
  -- the other degree-`m` kernels have alternating image
  have hK : ∀ z ∈ E, alternatingGroup (G ⧸ (bsys G y₁)) ≤ (bsys G z).normalCore.map ρ := by
    intro z hz
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases map_eq_bot_or_alt_le h5 ρ (H := ⊤) (K := (bsys G z).normalCore) hTop
        (fun g _ k hk => (Subgroup.normalCore_normal _).conj_mem k hk g) with hb | hb
    · exfalso
      rw [Subgroup.map_eq_bot_iff] at hb
      have hker : ρ.ker = (bsys G y₁).normalCore := (Subgroup.normalCore_eq_ker (bsys G y₁)).symm
      rw [hker] at hb
      have hle : kerP G z ≤ kerP G y₁ := Subgroup.map_mono hb
      exact hz.2.2 (h.minker z hz.1 hz.2.1 hle)
    · exact hb
  -- intersect with them
  have hH0 : ∀ E' : Finset α, E' ⊆ E → ∃ H₀ : Subgroup G, H₀.Normal ∧
      (∀ z ∈ E', H₀ ≤ (bsys G z).normalCore) ∧
      alternatingGroup (G ⧸ (bsys G y₁)) ≤ H₀.map ρ := by
    intro E'
    induction E' using Finset.induction_on with
    | empty => exact fun _ => ⟨⊤, inferInstance, by simp, hTop⟩
    | @insert a E' ha ih =>
      intro hsub
      obtain ⟨H₀, hN, hle, hA⟩ := ih ((Finset.subset_insert a E').trans hsub)
      have haE : a ∈ E := hsub (Finset.mem_insert_self a E')
      refine ⟨(bsys G a).normalCore ⊓ H₀, Subgroup.normal_inf_normal _ _, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact inf_le_left
        · exact inf_le_right.trans (hle z hz)
      · haveI := hN
        exact alt_le_map_inf h5 ρ (hK a haE) hA
  obtain ⟨H₀, -, hH₀le, hH₀A⟩ := hH0 E le_rfl
  -- fix the exterior coordinates one at a time
  have hfix : ∀ Z : Finset α, (∀ z ∈ Z, z ∉ cls S G y₁) → ∃ U : Subgroup G, U ≤ H₀ ∧
      (∀ u ∈ U, ∀ z ∈ Z, (u : Perm α) z = z) ∧ alternatingGroup (G ⧸ (bsys G y₁)) ≤ U.map ρ := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact fun _ => ⟨H₀, le_rfl, by simp, hH₀A⟩
    | @insert a Z ha ih =>
      intro hZ
      obtain ⟨U, hUH, hUfix, hUA⟩ := ih fun z hz => hZ z (Finset.mem_insert_of_mem hz)
      have haext := hZ a (Finset.mem_insert_self a Z)
      -- the result of fixing `a` inside `U'`
      have hfinish : ∀ U' : Subgroup G, U' ≤ U →
          alternatingGroup (G ⧸ (bsys G y₁)) ≤ (U' ⊓ pstab G a).map ρ →
          ∃ U : Subgroup G, U ≤ H₀ ∧ (∀ u ∈ U, ∀ z ∈ insert a Z, (u : Perm α) z = z) ∧
            alternatingGroup (G ⧸ (bsys G y₁)) ≤ U.map ρ := by
        intro U' hU' hA'
        refine ⟨U' ⊓ pstab G a, (inf_le_left.trans hU').trans hUH, ?_, hA'⟩
        intro u hu z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hu.2
        · exact hUfix u (hU' hu.1) z hz
      rcases h.exterior_cases haext with h1 | ⟨hd, hw⟩ | ⟨hb, hd, hk, hw⟩
      · refine hfinish U le_rfl ?_
        have : U ⊓ pstab G a = U := inf_eq_left.mpr fun g _ => fix_of_card_le_one h1 g
        rw [this]; exact hUA
      · obtain ⟨g₀, hg₀⟩ := exists_coset_of_mem (G := G) a
        set c : G ⧸ bsys G a := (g₀ : G ⧸ bsys G a)
        set U₁ := U ⊓ MulAction.stabilizer G c
        have hidx1 : U₁.relIndex U < Fintype.card (G ⧸ (bsys G y₁)) := by
          have := relIndex_le_of_maps (U := U₁) (H := U) (Finset.univ : Finset (G ⧸ bsys G a))
            (fun g => g • c) (fun _ _ => Finset.mem_univ _)
            (fun g hg g' hg' he => Subgroup.mem_inf.mpr ⟨U.mul_mem (U.inv_mem hg) hg', by
              rw [MulAction.mem_stabilizer_iff, mul_smul]
              have he' : g • c = g' • c := he
              rw [← he', inv_smul_smul]⟩)
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index] at this
          change U₁.relIndex U ≤ deg G a at this
          omega
        have hA1 := alt_le_map_of_relIndex_lt h5 ρ inf_le_left hUA hidx1
        have hidx2 : (U₁ ⊓ pstab G a).relIndex U₁ < Fintype.card (G ⧸ (bsys G y₁)) := by
          have := relIndex_pstab_le (U := U₁) g₀ hg₀
            (fun g hg => mem_blk_of_smul g₀ hg₀ (MulAction.mem_stabilizer_iff.mp hg.2))
          omega
        have hA2 := alt_le_map_of_relIndex_lt h5 ρ inf_le_left hA1 hidx2
        refine hfinish U₁ inf_le_left ?_
        exact hA2
      · obtain ⟨g₀, hg₀⟩ := exists_coset_of_mem (G := G) a
        have haE : a ∈ E := by
          simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hb, hd, hk⟩
        have hidx : (U ⊓ pstab G a).relIndex U < Fintype.card (G ⧸ (bsys G y₁)) := by
          have := relIndex_pstab_le (U := U) g₀ hg₀ (fun g hg =>
            core_maps_blk (hH₀le a haE (hUH hg)) _ (mem_blk_self g₀ hg₀))
          omega
        exact hfinish U le_rfl (alt_le_map_of_relIndex_lt h5 ρ inf_le_left hUA hidx)
  obtain ⟨U, -, hUfix, hUA⟩ := hfix (Finset.univ.filter fun z => z ∉ cls S G y₁)
    (fun z hz => (Finset.mem_filter.mp hz).2)
  refine hUA.trans (Subgroup.map_mono fun u hu => ?_)
  rw [Subgroup.mem_comap, mem_outsideFix]
  intro i hi
  exact hUfix u hu i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- **Theorem 4, Step 1.** The pure part of `G` on the class of `y₁` has block image
containing `Alt(m)`. -/
theorem IsoCase.alt_pure (h : IsoCase S G y₁) (hS : 1024 ≤ S) :
    AltIn (bsys G y₁) ((outsideFix (cls S G y₁)).comap G.subtype) := by
  letI : Fintype (G ⧸ bsys G y₁) := Fintype.ofFinite _
  exact (altIn_iff _ _).mpr (h.alt_pure_aux hS)

end Step1

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
