import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusDegreeMoments
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingIsolatedEdgeCount

/-! Exact leaf-center and isolated-edge rates under torus bond fading. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

variable {m : ℕ} [NeZero m]

open Classical in
theorem fadingTorus_leafCenter_count (hm : 5 ≤ m) (p : ℝ) :
    let graph := fadingTorusGraph (by omega : 2 ≤ m)
    fadingExpectation (fadingBondMass p) (fun ω => ((Finset.univ.filter
      (fun v => (adjacentLeaves (graph ω) v).Nonempty)).card : ℝ)) =
      (Fintype.card (FadingTorusVertex m) : ℝ)*(1-(1-fadingLeafProbability p)^4) := by
  dsimp only
  rw [fadingExpectation_card_filter]
  simp_rw [fadingTorus_someLeaf_iff hm, fadingSomeLeaf_probability]
  simp [nsmul_eq_mul]
  ring

private def isolatedEdgeDirection (hm : 5 ≤ m) (v : FadingTorusVertex m) (i : Fin 4)
    (ω : FadingTorusBond m → Bool) : Prop :=
  (fadingTorusGraph (by omega : 2 ≤ m) ω).degree v = 1 ∧
    fadingBondLeaf (fadingTorusLeafBonds hm v) ω i

private theorem degree_one_other_off (hm : 5 ≤ m) (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool)
    (i : Fin 4) (hi : ω (fadingTorusIncident v i) = true) :
    (fadingTorusGraph (by omega : 2 ≤ m) ω).degree v = 1 ↔
      ∀ j ≠ i, ω (fadingTorusIncident v j) = false := by
  rw [fadingTorusDegree_eq (by omega : 3 ≤ m)]
  constructor
  · intro hc j hji
    by_contra h
    have hon : ω (fadingTorusIncident v j) = true := by
      cases hbit : ω (fadingTorusIncident v j) <;> simp [hbit] at h ⊢
    have hmem₀ : i ∈ Finset.univ.filter (fun j => ω (fadingTorusIncident v j) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hmem : j ∈ Finset.univ.filter (fun j => ω (fadingTorusIncident v j) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon⟩
    exact hji (Finset.card_le_one_iff.mp hc.le hmem hmem₀)
  · intro h
    have hs : (Finset.univ.filter fun j => ω (fadingTorusIncident v j) = true) = {i} := by
      ext j
      by_cases he : j = i
      · simp [he, hi]
      · simp [he, h j he]
    simp [hs]

open Classical in
private theorem isolatedEdgeDirection_probability (hm : 5 ≤ m) (p : ℝ) (v : FadingTorusVertex m) (i : Fin 4) :
    fadingExpectation (fadingBondMass p) (fun ω => if isolatedEdgeDirection hm v i ω then 1 else 0) = p*(1-p)^6 := by
  let select := fadingTorusLeafBonds hm v
  let root : Fin 4 ↪ Fin 4 × Fin 4 := ⟨fun j => (j,0), fun _ _ h => congrArg Prod.fst h⟩
  let near : Fin 4 ↪ Fin 4 × Fin 4 := ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩
  let on : Finset (Fin 4 × Fin 4) := {(i,0)}
  let offRoot := (Finset.univ.erase i).map root
  let offNear := (Finset.univ.erase 0).map near
  let off := offRoot ∪ offNear
  have hrn : Disjoint offRoot offNear := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨l,_,hl⟩ := Finset.mem_map.mp hb
    exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst hl).symm
  have hd : Disjoint on off := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain rfl := Finset.mem_singleton.mp ha
    rcases Finset.mem_union.mp hb with hr | hn
    · obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hr
      exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst he)
    · obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hn
      exact (Finset.mem_erase.mp hj).1 (congrArg Prod.snd he)
  have ho : off.card = 6 := by
    rw [Finset.card_union_of_disjoint hrn]
    simp [offRoot, offNear, Finset.card_erase_of_mem]
  have hCylinder := fadingBondExpectation_cylinder p (on.map select) (off.map select) ((Finset.disjoint_map select).mpr hd)
  rw [Finset.card_map, Finset.card_map, ho, Finset.card_singleton, pow_one] at hCylinder
  have he (ω : FadingTorusBond m → Bool) : isolatedEdgeDirection hm v i ω ↔
      (∀ a ∈ on.map select, ω a = true) ∧ (∀ a ∈ off.map select, ω a = false) := by
    have hroot (j : Fin 4) : ω (select (root j)) = ω (fadingTorusIncident v j) :=
      congrArg ω (fadingTorusLeafBonds_center hm v j)
    have hD (h : ω (select (i,0)) = true) := (degree_one_other_off hm v ω i
      (by rwa [← fadingTorusLeafBonds_center hm v i]))
    simp only [isolatedEdgeDirection, fadingTorusLeafBonds_pattern,
      Finset.forall_mem_map, on, Finset.mem_singleton, forall_eq, off, Finset.forall_mem_union,
      offRoot, offNear, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hd,h₀,hn⟩
      refine ⟨h₀, fun j hj => ?_, hn⟩
      rw [hroot]
      exact (hD h₀).mp hd j hj
    · rintro ⟨h₀,hr,hn⟩
      refine ⟨(hD h₀).mpr (fun j hj => ?_), h₀, hn⟩
      rw [← hroot]
      exact hr j hj
  simp_rw [he]
  exact hCylinder

open Classical in
theorem fadingTorus_isolatedEdge_count [LinearOrder (FadingTorusVertex m)] (hm : 5 ≤ m) (p : ℝ) :
    let graph := fadingTorusGraph (by omega : 2 ≤ m)
    fadingExpectation (fadingBondMass p) (fun ω => ((fadingIsolatedEdges (graph ω)).card : ℝ)) =
      (Fintype.card (FadingTorusVertex m) : ℝ)*(2*p*(1-p)^6) := by
  let graph := fadingTorusGraph (by omega : 2 ≤ m)
  have hcount (v : FadingTorusVertex m) : fadingExpectation (fadingBondMass p)
      (fun ω => if fadingIsolatedEdgeEndpoint (graph ω) v then 1 else 0) = 4*p*(1-p)^6 := by
    have hpoint (ω : FadingTorusBond m → Bool) : (if fadingIsolatedEdgeEndpoint (graph ω) v then 1 else 0 : ℝ) =
        ((Finset.univ.filter (fun i => isolatedEdgeDirection hm v i ω)).card : ℝ) := by
      let active := Finset.univ.filter (fun i => isolatedEdgeDirection hm v i ω)
      have hEq : fadingIsolatedEdgeEndpoint (graph ω) v ↔ active.Nonempty := by
        unfold fadingIsolatedEdgeEndpoint
        rw [fadingTorus_someLeaf_iff hm]
        constructor
        · rintro ⟨hdeg, i, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg, hi⟩⟩
        · rintro ⟨i, hi⟩
          obtain ⟨hdeg, hleaf⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨hdeg,i,hleaf⟩
      have hone : active.card ≤ 1 := by
        rw [Finset.card_le_one_iff]
        intro i j hi hj
        obtain ⟨hd, hb⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨_, hb'⟩ := (Finset.mem_filter.mp hj).2
        have hOn i (h : fadingBondLeaf (fadingTorusLeafBonds hm v) ω i) :
            ω (fadingTorusIncident v i) = true := by
          rw [← fadingTorusLeafBonds_center hm v i]
          exact ((fadingTorusLeafBonds_pattern hm v ω i).mp h).1
        by_contra hne
        have hoff := (degree_one_other_off hm v ω i (hOn i hb)).mp hd j (Ne.symm hne)
        rw [hOn j hb'] at hoff
        exact Bool.noConfusion hoff
      rw [show (if fadingIsolatedEdgeEndpoint (graph ω) v then 1 else 0 : ℝ) =
          if active.Nonempty then 1 else 0 from if_congr hEq rfl rfl]
      change (if active.Nonempty then 1 else 0 : ℝ) = (active.card : ℝ)
      by_cases he : active.Nonempty
      · have hc : active.card = 1 := le_antisymm hone (Finset.card_pos.mpr he)
        simp [he, hc]
      · have hz : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
        simp [hz]
    simp_rw [hpoint]
    rw [fadingExpectation_card_filter]
    simp_rw [isolatedEdgeDirection_probability hm p v]
    simp [nsmul_eq_mul]
    ring
  have hglobal : (∑ v, fadingExpectation (fadingBondMass p)
      (fun ω => if fadingIsolatedEdgeEndpoint (graph ω) v then 1 else 0)) =
        ∑ _v : FadingTorusVertex m, 4*p*(1-p)^6 := by simp_rw [hcount]
  rw [← fadingExpectation_card_filter (fadingBondMass p) (fun ω v => fadingIsolatedEdgeEndpoint (graph ω) v)] at hglobal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hglobal
  have hre : fadingExpectation (fadingBondMass p) (fun ω => ((Finset.univ.filter
      (fadingIsolatedEdgeEndpoint (graph ω))).card : ℝ)) =
      2*fadingExpectation (fadingBondMass p) (fun ω => ((fadingIsolatedEdges (graph ω)).card : ℝ)) := by
    simp only [fadingIsolatedEdgeEndpoints_card, Nat.cast_mul, Nat.cast_ofNat, fadingExpectation, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hre] at hglobal
  change fadingExpectation (fadingBondMass p) (fun ω => ((fadingIsolatedEdges (graph ω)).card : ℝ)) = _
  linarith

open Lean Elab Command in
run_cmd do
  for n in [``fadingTorus_leafCenter_count, ``fadingTorus_isolatedEdge_count] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
