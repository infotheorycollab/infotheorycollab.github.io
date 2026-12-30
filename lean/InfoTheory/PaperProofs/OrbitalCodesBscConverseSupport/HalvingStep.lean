import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Blocks
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.CitedInputs
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.StepCosts

/-! Halving steps (H1) and (H2) of the reduction (Section V and Lemma 3).

Fix `G ≤ Sym(α)`, a coordinate `x` and a maximal subgroup `A` of `G` above the stabilizer
`G_x`. The cosets of `A` are the `m = [G : A]` blocks of a coarsest invariant partition of the
orbit `O = x^G` (Blocks.lean), the action on them is primitive, and its kernel is
`K = core_G(A)`. Passing from `G` to `K`:

* `index_normalCore_le_factorial`: `[G : K] ≤ m!` (used by (H1));
* `index_normalCore_le_pow_of_base`, `logb_index_core_le_HLM`: with the cited
  Halasi–Liebeck–Maróti base bound, `log₂ [G : K] ≤ √m log₂ m` when the block action omits
  `Alt(m)` and `m ≥ 625` (used by (H2));
* `card_orbitF_core_le`: every coordinate of `O` has a `K`-orbit inside its block, of size
  `b = u/m ≤ u/2`;
* `potH_step`: the potential `Φ_H(G) = Σ_y psiH S |y^G|` pays for the step,
  `Φ_H(K) + log₂ [G : K] ≤ Φ_H(G)`, whenever `log₂ [G : K] ≤ u · chargeF u`. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

section Index

variable {X : Type*} [Group X] [Finite X]

/-- The block action embeds in `Sym(X/Y)`: `[X : core Y] ≤ [X : Y]!`. -/
theorem index_normalCore_le_factorial (Y : Subgroup X) :
    Y.normalCore.index ≤ Y.index.factorial := by
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_le_card_group _

/-- A base of `b` points gives `[X : core Y] ≤ [X : Y]^b`. -/
theorem index_normalCore_le_pow_of_base (Y : Subgroup X) {b : ℕ} (g : Fin b → X)
    (h : ⨅ i, Y.map (MulAut.conj (g i)).toMonoidHom ≤ Y.normalCore) :
    Y.normalCore.index ≤ Y.index ^ b := by
  have h1 : Y.normalCore.index ≤ (⨅ i, Y.map (MulAut.conj (g i)).toMonoidHom).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le h)
  have h2 : ∀ i, (Y.map (MulAut.conj (g i)).toMonoidHom).index = Y.index :=
    fun i => Subgroup.index_map_equiv Y (MulAut.conj (g i))
  calc Y.normalCore.index ≤ (⨅ i, Y.map (MulAut.conj (g i)).toMonoidHom).index := h1
    _ ≤ ∏ i, (Y.map (MulAut.conj (g i)).toMonoidHom).index := Subgroup.index_iInf_le _
    _ = ∏ _i : Fin b, Y.index := by simp_rw [h2]
    _ = Y.index ^ b := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

open Classical in
/-- (H2) order bound: a primitive block action of degree `m ≥ 625` omitting `Alt(m)` has
`log₂`-order at most `√m log₂ m`, given the cited base bound. -/
theorem logb_index_core_le_HLM (hH : HLMBaseBound.{u}) {X : Type u} [Group X] [Finite X]
    (Y : Subgroup X) (hY : IsCoatom Y)
    (hA : letI : Fintype (X ⧸ Y) := Fintype.ofFinite _
      ¬ (alternatingGroup (X ⧸ Y) ≤ (MulAction.toPermHom X (X ⧸ Y)).range))
    (hm : 625 ≤ Y.index) :
    logb 2 (Y.normalCore.index : ℝ) ≤ Real.sqrt Y.index * logb 2 Y.index := by
  obtain ⟨b, g, hb, hg⟩ := hH X Y hY hA
  have hm0 : (0 : ℝ) < Y.index := by exact_mod_cast (show 0 < Y.index by omega)
  have hsq : (25 : ℝ) ≤ Real.sqrt Y.index := by
    rw [Real.le_sqrt (by norm_num) hm0.le]
    exact_mod_cast (show 25 ^ 2 ≤ Y.index by omega)
  have hb' : (b : ℝ) ≤ Real.sqrt Y.index := hb.trans (max_le le_rfl hsq)
  have hle := index_normalCore_le_pow_of_base Y g hg
  have hpos : (0 : ℝ) < Y.normalCore.index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hlogm : 0 ≤ logb 2 (Y.index : ℝ) := logb_nonneg (by norm_num) (by
    exact_mod_cast (show 1 ≤ Y.index by omega))
  calc logb 2 (Y.normalCore.index : ℝ) ≤ logb 2 ((Y.index : ℝ) ^ b) :=
        logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hle)
    _ = b * logb 2 Y.index := by rw [logb_pow]
    _ ≤ Real.sqrt Y.index * logb 2 Y.index := mul_le_mul_of_nonneg_right hb' hlogm

end Index

section Orbits

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem orbitF_mono {H G : Subgroup (Perm α)} (hHG : H ≤ G) (y : α) :
    orbitF H y ⊆ orbitF G y := by
  intro z hz
  obtain ⟨h, rfl⟩ := mem_orbitF.mp hz
  exact mem_orbitF.mpr ⟨⟨h, hHG h.2⟩, rfl⟩

theorem orbitF_smul {G : Subgroup (Perm α)} (g : G) (x : α) :
    orbitF G ((g : Perm α) x) = orbitF G x := by
  ext z
  rw [mem_orbitF, mem_orbitF]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    simp [Perm.mul_apply]

theorem self_mem_orbitF (G : Subgroup (Perm α)) (x : α) : x ∈ orbitF G x :=
  mem_orbitF.mpr ⟨1, rfl⟩

/-- The kernel of the block action, as a permutation group. -/
def blockKer {G : Subgroup (Perm α)} (A : Subgroup G) : Subgroup (Perm α) :=
  A.normalCore.map G.subtype

theorem blockKer_le {G : Subgroup (Perm α)} (A : Subgroup G) : blockKer A ≤ G :=
  Subgroup.map_subtype_le _

theorem relIndex_blockKer {G : Subgroup (Perm α)} (A : Subgroup G) :
    (blockKer A).relIndex G = A.normalCore.index := by
  unfold blockKer Subgroup.relIndex Subgroup.subgroupOf
  rw [Subgroup.comap_map_eq_self_of_injective G.subtype_injective]

/-- Each coordinate of the orbit of `x` has its `core(A)`-orbit inside its block. -/
theorem card_orbitF_core_le {G : Subgroup (Perm α)} {x : α} (A : Subgroup G) (g : G) :
    (orbitF (blockKer A) ((g : Perm α) x)).card ≤ sz A x := by
  rw [sz, ← card_blk A x (g : G ⧸ A)]
  refine Finset.card_le_card (fun z hz => ?_)
  obtain ⟨k, rfl⟩ := mem_orbitF.mp hz
  obtain ⟨k₀, hk₀, he⟩ := Subgroup.mem_map.mp k.2
  have := core_maps_blk hk₀ (g : G ⧸ A) (mem_blk_mk A x g)
  rw [← he] at *
  exact this

/-- Every orbit of size at least two has a coarsest proper block system: a maximal subgroup
of `G` above the stabilizer. -/
theorem exists_coatom_pstab {G : Subgroup (Perm α)} {x : α} (hx : 2 ≤ (orbitF G x).card) :
    ∃ A : Subgroup G, pstab G x ≤ A ∧ IsCoatom A := by
  have hne : pstab G x ≠ ⊤ := by
    intro htop
    have h := card_orbitF (le_refl (pstab G x))
    rw [sz_pstab, htop, Subgroup.index_top] at h
    omega
  obtain ⟨A, hA, hle⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (pstab G x)).resolve_left hne
  exact ⟨A, hle, hA⟩

/-- Lemma 1(1) for the block kernel: `|vG| ≤ [G : core A] · |v core A|`. -/
theorem card_orb_le_blockKer {G : Subgroup (Perm α)} (v : α → Bool) (A : Subgroup G) :
    (orb v G).card ≤ A.normalCore.index * (orb v (blockKer A)).card := by
  have h := card_orb_le_relIndex_mul v (blockKer_le A)
  rwa [relIndex_blockKer] at h

/-- The halving potential of a group. -/
noncomputable def potH (S : ℕ) (G : Subgroup (Perm α)) : ℝ :=
  ∑ y : α, psiH S (orbitF G y).card

theorem potH_mono {S : ℕ} (hS : 1 ≤ S) {H G : Subgroup (Perm α)} (hHG : H ≤ G) :
    potH S H ≤ potH S G :=
  Finset.sum_le_sum fun y _ => psiH_mono hS (Finset.card_le_card (orbitF_mono hHG y))

/-- **A halving step pays for itself.** If the orbit `O` of `x` has `u > S` points and
`log₂ [G : core A] ≤ u · chargeF u`, then `Φ_H(core A) + log₂ [G : core A] ≤ Φ_H(G)`. -/
theorem potH_step {S : ℕ} (hS : 1024 ≤ S) {G : Subgroup (Perm α)} {x : α} (A : Subgroup G)
    (hA : pstab G x ≤ A) (hAtop : A ≠ ⊤) (hu : S < (orbitF G x).card)
    (hcost : logb 2 (A.normalCore.index : ℝ) ≤
      (orbitF G x).card * chargeF ((orbitF G x).card : ℝ)) :
    potH S (blockKer A) + logb 2 (A.normalCore.index : ℝ) ≤ potH S G := by
  classical
  set u := (orbitF G x).card
  set O := orbitF G x
  have hm2 : 2 ≤ A.index := by
    have h1 : A.index ≠ 1 := fun h => hAtop (Subgroup.index_eq_one.mp h)
    have h0 : A.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  have hcard : u = A.index * sz A x := card_orbitF hA
  have h2b : 2 * sz A x ≤ u := by rw [hcard]; exact Nat.mul_le_mul_right _ hm2
  have hin : ∀ y ∈ O, psiH S (orbitF (blockKer A) y).card + chargeF u ≤
      psiH S (orbitF G y).card := by
    intro y hy
    obtain ⟨g, rfl⟩ := mem_orbitF.mp hy
    rw [orbitF_smul g x]
    exact psiH_step hS hu (le_trans (Nat.mul_le_mul_left 2 (card_orbitF_core_le A g)) h2b)
  have hout : ∀ y ∉ O, psiH S (orbitF (blockKer A) y).card ≤ psiH S (orbitF G y).card :=
    fun y _ => psiH_mono (by omega) (Finset.card_le_card (orbitF_mono (blockKer_le A) y))
  unfold potH
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ O),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ O)
      (fun y => psiH S (orbitF G y).card)]
  have hfO : Finset.univ.filter (· ∈ O) = O := by ext; simp
  rw [hfO]
  have hsum_in : ∑ y ∈ O, psiH S (orbitF (blockKer A) y).card + u * chargeF u ≤
      ∑ y ∈ O, psiH S (orbitF G y).card := by
    have : (u : ℝ) * chargeF u = ∑ _y ∈ O, chargeF u := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hin
  have hsum_out : ∑ y ∈ Finset.univ.filter (· ∉ O), psiH S (orbitF (blockKer A) y).card ≤
      ∑ y ∈ Finset.univ.filter (· ∉ O), psiH S (orbitF G y).card :=
    Finset.sum_le_sum fun y hy => hout y (Finset.mem_filter.mp hy).2
  linarith

end Orbits

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
