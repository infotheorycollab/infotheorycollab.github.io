import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Exterior

/-! The simultaneous top action on a diagonal class (Section V and Appendix B).

In the situation `IsoCase S G y₁`, every orbit `O` of the class has the same block kernel
`K₁` as the orbit of `y₁`, so its block system `A_O` contains `K₁` and has index `m`. By the
cited fact that a subgroup of index `m ≥ 9` of `A_m` or `S_m` is a point stabilizer
(`AltIndexStab`), `A_O` is the stabilizer of a point `ω_O` of `Δ = G/A₁` (`exists_point`).
Sending `g · rep(O)` to `g · ω_O` labels every coordinate of the class by one of the `m`
blocks of `Δ`, equivariantly for all of `G` (`exists_label`). This is the relabeling that makes
the top action simultaneous on the class; all `m` label classes have `|class| / m` points. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

section Label

open Classical

variable {S : ℕ} {G : Subgroup (Perm α)} {y₁ : α}

theorem IsoCase.normalCore_eq (h : IsoCase S G y₁) {z : α} (hz : z ∈ cls S G y₁) :
    (bsys G z).normalCore = (bsys G y₁).normalCore := by
  have hk := (h.cls_data hz).2.1
  exact Subgroup.map_injective G.subtype_injective hk

/-- **The cited index-`m` theorem applied to a class orbit.** -/
theorem IsoCase.exists_point (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 1024 ≤ S)
    {z : α} (hz : z ∈ cls S G y₁) :
    ∃ ω : G ⧸ bsys G y₁, ∀ g : G, g ∈ bsys G z ↔ g • ω = ω := by
  letI : Fintype (G ⧸ bsys G y₁) := Fintype.ofFinite _
  set ρ := MulAction.toPermHom G (G ⧸ (bsys G y₁))
  have hker : ρ.ker = (bsys G y₁).normalCore := (Subgroup.normalCore_eq_ker (bsys G y₁)).symm
  have hkz : ρ.ker ≤ bsys G z := by
    rw [hker, ← h.normalCore_eq hz]; exact Subgroup.normalCore_le _
  have hcard : Fintype.card (G ⧸ (bsys G y₁)) = deg G y₁ := by rw [Fintype.card_eq_nat_card]; rfl
  have hSm : S < deg G y₁ := h.deg_gt h.big1
  have hAY : alternatingGroup (G ⧸ (bsys G y₁)) ≤ ρ.range := by
    rw [MonoidHom.range_eq_map]
    exact (altIn_iff _ ⊤).mp ((altIn_top_iff _).mpr (h.good y₁ h.big1).2)
  have hidx : ((bsys G z).map ρ).relIndex ρ.range = Fintype.card (G ⧸ (bsys G y₁)) := by
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, sup_eq_left.mpr hkz, top_sup_eq,
      Subgroup.relIndex_top_right, hcard]
    exact (h.cls_data hz).1
  obtain ⟨ω, hω⟩ := hI (G ⧸ (bsys G y₁)) (by omega) ρ.range ((bsys G z).map ρ) hAY
    (Subgroup.map_le_range _ _) hidx
  refine ⟨ω, fun g => ?_⟩
  have hiff : g ∈ bsys G z ↔ ρ g ∈ (bsys G z).map ρ := by
    constructor
    · exact fun hg => Subgroup.mem_map_of_mem _ hg
    · rintro ⟨g', hg', he⟩
      have : g'⁻¹ * g ∈ ρ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
      have := (bsys G z).mul_mem hg' (hkz this)
      simpa using this
  rw [hiff, hω, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  simp only [MonoidHom.mem_range, exists_apply_eq_apply, true_and]
  rfl

/-- The point of `Δ = G/A₁` attached to a block system (when one exists). -/
noncomputable def ptOf (y₁ : α) (B : Subgroup G) : G ⧸ bsys G y₁ :=
  Classical.epsilon fun ω : G ⧸ bsys G y₁ => ∀ g : G, g ∈ B ↔ g • ω = ω

theorem IsoCase.ptOf_spec (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 1024 ≤ S)
    {z : α} (hz : z ∈ cls S G y₁) (g : G) :
    g ∈ bsys G z ↔ g • ptOf y₁ (bsys G z) = ptOf y₁ (bsys G z) :=
  Classical.epsilon_spec (h.exists_point hI hS hz) g

/-- A group element carrying the representative of the orbit of `z` to `z`. -/
noncomputable def gOf (G : Subgroup (Perm α)) (z : α) : G :=
  Classical.choose (exists_coset_of_mem (G := G) z)

theorem gOf_spec (z : α) : ((gOf G z : G) : Perm α) (rep G z) = z :=
  Classical.choose_spec (exists_coset_of_mem (G := G) z)

/-- The block label of a coordinate of the class. -/
noncomputable def lab (S : ℕ) (G : Subgroup (Perm α)) (y₁ : α) (z : α) : G ⧸ bsys G y₁ :=
  if z ∈ cls S G y₁ then gOf G z • ptOf y₁ (bsys G z) else (1 : G)

theorem IsoCase.lab_eq (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 1024 ≤ S)
    {z : α} (hz : z ∈ cls S G y₁) (g : G) (hg : (g : Perm α) (rep G z) = z) :
    lab S G y₁ z = g • ptOf y₁ (bsys G z) := by
  unfold lab
  rw [if_pos hz]
  have hmem : (gOf G z)⁻¹ * g ∈ bsys G z := by
    apply pstab_le_bsys
    rw [mem_pstab]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.coe_mul, Function.comp_apply, hg]
    rw [Perm.inv_eq_iff_eq, gOf_spec]
  have := (h.ptOf_spec hI hS hz _).mp hmem
  rw [mul_smul] at this
  exact (inv_smul_eq_iff.mp this).symm

/-- **Equivariance of the labels.** -/
theorem IsoCase.lab_smul (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 1024 ≤ S)
    (g : G) {z : α} (hz : z ∈ cls S G y₁) :
    lab S G y₁ ((g : Perm α) z) = g • lab S G y₁ z := by
  have hgz : (g : Perm α) z ∈ orbitF G z := mem_orbitF.mpr ⟨g, rfl⟩
  have hz' := apply_mem_cls (S := S) (y₁ := y₁) g hz
  rw [h.lab_eq hI hS hz (gOf G z) (gOf_spec z)]
  rw [h.lab_eq hI hS hz' (g * gOf G z) (by
    rw [rep_eq_of_mem hgz]
    simp only [Subgroup.coe_mul, Perm.coe_mul, Function.comp_apply, gOf_spec])]
  rw [bsys_eq_of_mem hgz, mul_smul]

theorem fiber_card_le (S : ℕ) (G : Subgroup (Perm α)) (y₁ : α)
    (hsm : ∀ (g : G) {z : α}, z ∈ cls S G y₁ → lab S G y₁ ((g : Perm α) z) = g • lab S G y₁ z)
    (c c' : G ⧸ bsys G y₁) :
    ((cls S G y₁).filter fun z => lab S G y₁ z = c).card ≤
      ((cls S G y₁).filter fun z => lab S G y₁ z = c').card := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨q', rfl⟩ := QuotientGroup.mk_surjective c'
  set k : G := q' * q⁻¹
  refine Finset.card_le_card_of_injOn (fun z => (k : Perm α) z) (fun z hz => ?_)
    (fun z _ z' _ he => (k : Perm α).injective he)
  obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨apply_mem_cls k hz1, ?_⟩)
  rw [hsm k hz1, hz2]
  show ((k * q : G) : G ⧸ bsys G y₁) = (q' : G ⧸ bsys G y₁)
  congr 1
  simp [k]

/-- **The relabeled class.** Every block label occurs on exactly `|class| / m` coordinates. -/
theorem IsoCase.card_fiber (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 1024 ≤ S)
    (c : G ⧸ bsys G y₁) :
    deg G y₁ * ((cls S G y₁).filter fun z => lab S G y₁ z = c).card = (cls S G y₁).card := by
  letI : Fintype (G ⧸ bsys G y₁) := Fintype.ofFinite _
  have hsm := fun (g : G) {z : α} (hz : z ∈ cls S G y₁) => h.lab_smul hI hS g hz
  have heq : ∀ c' : G ⧸ bsys G y₁,
      ((cls S G y₁).filter fun z => lab S G y₁ z = c').card =
        ((cls S G y₁).filter fun z => lab S G y₁ z = c).card :=
    fun c' => le_antisymm (fiber_card_le S G y₁ hsm c' c) (fiber_card_le S G y₁ hsm c c')
  rw [Finset.card_eq_sum_card_fiberwise (s := cls S G y₁) (f := lab S G y₁) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (fun c' _ => heq c'), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_eq_nat_card]
  rfl

end Label

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
