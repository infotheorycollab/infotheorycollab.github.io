import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OrbitCounting
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PairBound

/-! Binary words on an arbitrary finite coordinate type.

The reduction in the paper works on subsets of coordinates. This file sets up
the memoryless binary symmetric channel and orbit codes on words `ι → Bool`
for any finite type `ι`, and transfers the comparisons of Lemma 1 from the
`Fin n` model by relabeling the coordinates. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open InfoTheory.Problems.OrbitalCodesCapacity
open InfoTheory.Known.Certificates.OrbitalCodesCapacity
open ZeroUndetectedErrorThetaConverse (channelProduct)
open scoped BigOperators

section Defs

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The memoryless binary symmetric channel on words indexed by `ι`. -/
def bscPow : DMC (ι → Bool) (ι → Bool) where
  trans x y := ∏ i, (bsc p hp0 hp1).trans (x i) (y i)
  nonneg x y := Finset.prod_nonneg fun i _ => (bsc p hp0 hp1).nonneg (x i) (y i)
  sum_one x := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (bsc p hp0 hp1).sum_one (x i)

/-- Optimal uniform-message success probability of a binary code on `BSC(p)^ι`. -/
noncomputable def succ (C : Finset (ι → Bool)) : ℝ :=
  channelSuccess (bscPow p hp0 hp1 ι) C

end Defs

section Orb

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Classical in
/-- The orbit code `vG = {v ∘ σ | σ ∈ G}` on an arbitrary finite coordinate type. -/
noncomputable def orb (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) : Finset (ι → Bool) :=
  Finset.univ.filter fun w => ∃ σ ∈ G, w = v ∘ σ

theorem mem_orb {v w : ι → Bool} {G : Subgroup (Equiv.Perm ι)} :
    w ∈ orb v G ↔ ∃ σ ∈ G, w = v ∘ σ := by
  classical
  simp [orb]

theorem self_mem_orb (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) : v ∈ orb v G :=
  mem_orb.mpr ⟨1, G.one_mem, rfl⟩

theorem orb_nonempty (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) : (orb v G).Nonempty :=
  ⟨v, self_mem_orb v G⟩

theorem orb_mono (v : ι → Bool) {J G : Subgroup (Equiv.Perm ι)} (h : J ≤ G) :
    orb v J ⊆ orb v G := by
  intro w hw
  obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hw
  exact mem_orb.mpr ⟨σ, h hσ, rfl⟩

theorem orb_fin {n : ℕ} (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))) :
    orb v G = orbitCode v G := by
  ext w
  rw [mem_orb, mem_orbitCode]

theorem succ_fin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (C : Finset (Fin n → Bool))
    (hc : C.Nonempty) :
    succ p hp0 hp1 (Fin n) C = 1 - codeMinError p hp0 hp1 C :=
  channelSuccess_eq_one_sub_codeMinError p hp0 hp1 C hc

/-- Relabeling of coordinates along `e : ι ≃ κ`: `x ↦ x ∘ e.symm`. -/
def relabelW (e : ι ≃ κ) : (ι → Bool) ≃ (κ → Bool) where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

@[simp] theorem relabelW_apply (e : ι ≃ κ) (x : ι → Bool) : relabelW e x = x ∘ e.symm := rfl

theorem bscPow_relabel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : ι ≃ κ) (x y : ι → Bool) :
    (bscPow p hp0 hp1 κ).trans (relabelW e x) (relabelW e y) =
      (bscPow p hp0 hp1 ι).trans x y := by
  change ∏ k, (bsc p hp0 hp1).trans (x (e.symm k)) (y (e.symm k)) =
    ∏ i, (bsc p hp0 hp1).trans (x i) (y i)
  exact Equiv.prod_comp e.symm (fun i => (bsc p hp0 hp1).trans (x i) (y i))

theorem succ_relabel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : ι ≃ κ) (C : Finset (ι → Bool))
    (hc : C.Nonempty) :
    succ p hp0 hp1 κ (C.map (relabelW e).toEmbedding) = succ p hp0 hp1 ι C :=
  channelSuccess_relabel _ _ C hc (relabelW e) (relabelW e) (bscPow_relabel p hp0 hp1 e)

theorem orb_relabel (e : ι ≃ κ) (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) :
    (orb v G).map (relabelW e).toEmbedding =
      orb (v ∘ e.symm) (G.map e.permCongrHom.toMonoidHom) := by
  ext w
  simp only [Finset.mem_map, mem_orb, Equiv.coe_toEmbedding, relabelW_apply,
    Subgroup.mem_map]
  constructor
  · rintro ⟨x, ⟨σ, hσ, rfl⟩, rfl⟩
    refine ⟨e.permCongrHom σ, ⟨σ, hσ, rfl⟩, ?_⟩
    funext k
    simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  · rintro ⟨τ, ⟨σ, hσ, rfl⟩, rfl⟩
    refine ⟨v ∘ σ, ⟨σ, hσ, rfl⟩, ?_⟩
    funext k
    simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]

theorem hammingDist_relabel (e : ι ≃ κ) (x y : ι → Bool) :
    hammingDist (x ∘ e.symm) (y ∘ e.symm) = hammingDist x y := by
  unfold hammingDist
  refine Finset.card_nbij' (fun k => e.symm k) (fun i => e i) ?_ ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro i hi; simpa using hi
  · intro k _; simp
  · intro i _; simp

end Orb

section Transfer

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable abbrev φ (ι : Type*) [Fintype ι] :=
  (Fintype.equivFin ι).permCongrHom.toMonoidHom

private theorem φ_injective : Function.Injective (φ ι) :=
  (Fintype.equivFin ι).permCongrHom.injective

private theorem succ_orb_eq (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) :
    succ p hp0 hp1 ι (orb v G) =
      1 - codeMinError p hp0 hp1
        (orbitCode (v ∘ (Fintype.equivFin ι).symm) (G.map (φ ι))) := by
  rw [← succ_relabel p hp0 hp1 (Fintype.equivFin ι) _ (orb_nonempty v G),
    orb_relabel, orb_fin, succ_fin p hp0 hp1 _ (orbitCode_nonempty _ _)]

private theorem card_orb_eq (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) :
    (orb v G).card = (orbitCode (v ∘ (Fintype.equivFin ι).symm) (G.map (φ ι))).card := by
  rw [← orb_fin, ← orb_relabel, Finset.card_map]

/-- Lemma 1(1), success part, on any coordinate type. -/
theorem succ_orb_mono (v : ι → Bool) {J G : Subgroup (Equiv.Perm ι)} (hJG : J ≤ G) :
    succ p hp0 hp1 ι (orb v G) ≤ succ p hp0 hp1 ι (orb v J) := by
  rw [succ_orb_eq, succ_orb_eq]
  exact codeSuccess_subgroup_mono p hp0 hp1 _ (Subgroup.map_mono hJG)

/-- Lemma 1(1), orbit-size part, on any coordinate type. -/
theorem card_orb_le_relIndex_mul (v : ι → Bool) {J G : Subgroup (Equiv.Perm ι)}
    (hJG : J ≤ G) : (orb v G).card ≤ J.relIndex G * (orb v J).card := by
  rw [card_orb_eq, card_orb_eq, ← Subgroup.relIndex_map_map_of_injective J G φ_injective]
  exact orbitCode_card_le_relIndex_mul _ (Subgroup.map_mono hJG)

/-- Lemma 1(3), group enlargement, on any coordinate type. -/
theorem succ_orb_group_enlargement (v : ι → Bool) {J G : Subgroup (Equiv.Perm ι)}
    (hJG : J ≤ G) :
    succ p hp0 hp1 ι (orb v J) / (J.relIndex G : ℝ) ≤ succ p hp0 hp1 ι (orb v G) := by
  rw [succ_orb_eq, succ_orb_eq, ← Subgroup.relIndex_map_map_of_injective J G φ_injective]
  exact codeSuccess_group_enlargement p hp0 hp1 _ (Subgroup.map_mono hJG)

/-- Lemma 1(4), pair bound, on any coordinate type: a group element moving `v`
by Hamming distance `d` forces error at least `p^d`. -/
theorem pow_le_one_sub_succ_of_move (hp : p ≤ 1/2) {v : ι → Bool}
    {G : Subgroup (Equiv.Perm ι)} {g : Equiv.Perm ι} (hg : g ∈ G) (hmove : v ∘ g ≠ v) :
    p ^ hammingDist v (v ∘ g) ≤ 1 - succ p hp0 hp1 ι (orb v G) := by
  rw [succ_orb_eq]
  set e := Fintype.equivFin ι
  have hg' : φ ι g ∈ G.map (φ ι) := Subgroup.mem_map_of_mem _ hg
  have hcomp : (v ∘ e.symm) ∘ (φ ι g) = (v ∘ g) ∘ e.symm := by
    funext k
    simp [φ, e, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  have hmove' : (v ∘ e.symm) ∘ (φ ι g) ≠ v ∘ e.symm := by
    rw [hcomp]
    intro h
    apply hmove
    funext i
    simpa using congrFun h (e i)
  have h := pow_le_codeMinError_of_move p hp0 hp1 hp hg' hmove'
  rw [hcomp, hammingDist_relabel] at h
  linarith

theorem succ_orb_nonneg (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) :
    0 ≤ succ p hp0 hp1 ι (orb v G) :=
  channelSuccess_nonneg _ _

theorem succ_orb_le_one (v : ι → Bool) (G : Subgroup (Equiv.Perm ι)) :
    succ p hp0 hp1 ι (orb v G) ≤ 1 := by
  rw [succ_orb_eq]
  linarith [codeMinError_nonneg p hp0 hp1
    (orbitCode (v ∘ (Fintype.equivFin ι).symm) (G.map (φ ι)))]

end Transfer

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
