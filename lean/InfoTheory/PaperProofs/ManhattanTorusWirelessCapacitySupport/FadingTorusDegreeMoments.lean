import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusGeometry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingPathShapes
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingLocalDegree

/-! Exact local degree charges on the bond-percolated square torus. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

private def leafRelativeBond (ij : Fin 4 × Fin 4) : Bool × (ℤ × ℤ) :=
  let v := fadingGridStep ij.1
  ![(false, v), (true, v), (false, (v.1-1, v.2)), (true, (v.1, v.2-1))] (ij.2+ij.1+2)

private theorem leafRelativeBond_injective : Function.Injective leafRelativeBond := by decide

private theorem leafRelativeBond_range : ∀ ij : Fin 4 × Fin 4,
    -2 ≤ (leafRelativeBond ij).2.1 ∧ (leafRelativeBond ij).2.1 ≤ 1 ∧
    -2 ≤ (leafRelativeBond ij).2.2 ∧ (leafRelativeBond ij).2.2 ≤ 1 := by decide

theorem fadingTorus_boundedCast_injective {m : ℕ} {a b lo hi : ℤ} (ha : a ∈ Set.Icc lo hi)
    (hb : b ∈ Set.Icc lo hi) (hlen : hi-lo < (m : ℤ)) (heq : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp heq
  have hn : (b-a).natAbs < (m : ℤ).natAbs := by
    obtain ⟨ha₁, ha₂⟩ := ha
    obtain ⟨hb₁, hb₂⟩ := hb
    omega
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn)).symm

variable {m : ℕ} [NeZero m]

private def leafTorusBonds (v : FadingTorusVertex m) (ij : Fin 4 × Fin 4) : FadingTorusBond m :=
  let a := leafRelativeBond ij
  (a.1, v.1 + a.2.1, v.2 + a.2.2)

private theorem leafTorusBonds_injective (hm : 5 ≤ m) (v : FadingTorusVertex m) :
    Function.Injective (leafTorusBonds v) := by
  intro i j h
  have hsign := congrArg Prod.fst h
  have hx := add_left_cancel (congrArg (fun e : FadingTorusBond m => e.2.1) h)
  have hy := add_left_cancel (congrArg (fun e : FadingTorusBond m => e.2.2) h)
  have hi := leafRelativeBond_range i
  have hj := leafRelativeBond_range j
  apply leafRelativeBond_injective
  exact Prod.ext hsign (Prod.ext
    (fadingTorus_boundedCast_injective ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩ (by omega) hx)
    (fadingTorus_boundedCast_injective ⟨hi.2.2.1, hi.2.2.2⟩ ⟨hj.2.2.1, hj.2.2.2⟩ (by omega) hy))

private theorem leafTorusBonds_eq (v : FadingTorusVertex m) (i j : Fin 4) :
    leafTorusBonds v (i,j) = fadingTorusIncident (fadingTorusNeighbor v i) (j+i+2) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [leafTorusBonds, leafRelativeBond, fadingGridStep, fadingTorusIncident,
      fadingTorusNeighbor, Prod.mk.injEq] <;> ring_nf <;> trivial

private theorem leafTorusBonds_zero (v : FadingTorusVertex m) (i : Fin 4) :
    leafTorusBonds v (i,0) = fadingTorusIncident v i := by
  fin_cases i <;>
    norm_num [leafTorusBonds, leafRelativeBond, fadingGridStep, fadingTorusIncident, Prod.mk.injEq,
      sub_eq_add_neg]

private def surroundingBonds (hm : 5 ≤ m) (v : FadingTorusVertex m) : Fin 4 × Fin 4 ↪ FadingTorusBond m :=
  ⟨leafTorusBonds v, leafTorusBonds_injective hm v⟩

open Classical in
private theorem fadingLeafPattern_iff (ω : FadingTorusBond m → Bool)
    (hm : 5 ≤ m) (v : FadingTorusVertex m) (i : Fin 4) :
    fadingBondLeaf (surroundingBonds hm v) ω i ↔
      ω (leafTorusBonds v (i,0)) = true ∧ (∀ j ≠ (0 : Fin 4), ω (leafTorusBonds v (i,j)) = false) := by
  unfold fadingBondLeaf
  constructor
  · intro he
    refine ⟨congrFun he 0, ?_⟩
    intro j hj
    have hd : (decide (j = 0) : Bool) = false := decide_eq_false_iff_not.mpr hj
    exact (congrFun he j).trans hd
  · rintro ⟨h₀, h⟩
    funext j
    by_cases hj : j = 0
    · subst j
      exact h₀
    · exact (h j hj).trans (decide_eq_false_iff_not.mpr hj).symm

private theorem fadingTorus_adjacentLeaf_iff (hm : 5 ≤ m) (ω : FadingTorusBond m → Bool)
    (v : FadingTorusVertex m) (i : Fin 4) :
    fadingTorusNeighbor v i ∈ adjacentLeaves (fadingTorusGraph (by omega : 2 ≤ m) ω) v ↔
      fadingBondLeaf (surroundingBonds hm v) ω i := by
  let G := fadingTorusGraph (by omega : 2 ≤ m) ω
  let u := fadingTorusNeighbor v i
  let active := Finset.univ.filter fun j : Fin 4 => ω (leafTorusBonds v (i,j)) = true
  let shift : Equiv.Perm (Fin 4) := Equiv.addRight (i+2)
  have hdeg : G.degree u = active.card := by
    rw [fadingTorusDegree_eq (by omega : 3 ≤ m)]
    have hs : active.map shift.toEmbedding =
        Finset.univ.filter fun j => ω (fadingTorusIncident u j) = true := by
      ext j
      simp only [Finset.mem_map_equiv, active, Finset.mem_filter, Finset.mem_univ, true_and, leafTorusBonds_eq]
      rw [show shift.symm j + i + 2 = j from by
        rw [add_assoc]
        exact shift.apply_symm_apply j]
    rw [← hs, Finset.card_map]
  have hadj : G.Adj v u ↔ ω (leafTorusBonds v (i,0)) = true := by
    rw [fadingTorusGraph_adj, leafTorusBonds_zero]
    constructor
    · rintro ⟨j, hj, h⟩
      have he : j = i := fadingTorusNeighbor_injective (by omega : 3 ≤ m) v hj
      exact he ▸ h
    · exact fun h => ⟨i, rfl, h⟩
  rw [adjacentLeaves, Finset.mem_filter, G.mem_neighborFinset, hadj, hdeg, fadingLeafPattern_iff]
  constructor
  · rintro ⟨h₀, h⟩
    refine ⟨h₀, ?_⟩
    intro j hne
    have hm₀ : 0 ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩
    by_cases hon : ω (leafTorusBonds v (i,j)) = true
    · have hmj : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon⟩
      exact (hne (Finset.card_le_one_iff.mp h.le hmj hm₀)).elim
    · exact Bool.eq_false_of_not_eq_true hon
  · rintro ⟨h₀, h⟩
    refine ⟨h₀, ?_⟩
    have hsingleton : active = {0} := by
      ext j
      by_cases hj : j = 0
      · simp [active, hj, h₀]
      · simp [active, hj, h j hj]
    simp [hsingleton]

/-- The sixteen distinct bonds at the four neighboring vertices, ordered
so coordinate zero at each neighbor is its bond to the center. -/
abbrev fadingTorusLeafBonds (hm : 5 ≤ m) (v : FadingTorusVertex m) : Fin 4 × Fin 4 ↪ FadingTorusBond m :=
  surroundingBonds hm v

theorem fadingTorusLeafBonds_center (hm : 5 ≤ m) (v : FadingTorusVertex m) (i : Fin 4) :
    fadingTorusLeafBonds hm v (i,0) = fadingTorusIncident v i := leafTorusBonds_zero v i

theorem fadingTorusLeafBonds_pattern (hm : 5 ≤ m) (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool)
    (i : Fin 4) :
    fadingBondLeaf (fadingTorusLeafBonds hm v) ω i ↔
      ω (fadingTorusLeafBonds hm v (i,0)) = true ∧
        ∀ j ≠ (0 : Fin 4), ω (fadingTorusLeafBonds hm v (i,j)) = false := fadingLeafPattern_iff ω hm v i

theorem fadingTorusNeighbor_isLeaf (hm : 5 ≤ m) (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool)
    (i : Fin 4) :
    fadingTorusNeighbor v i ∈ adjacentLeaves (fadingTorusGraph (by omega : 2 ≤ m) ω) v ↔
      fadingBondLeaf (fadingTorusLeafBonds hm v) ω i := fadingTorus_adjacentLeaf_iff hm ω v i

theorem fadingTorus_someLeaf_iff (hm : 5 ≤ m) (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool) :
    (adjacentLeaves (fadingTorusGraph (by omega : 2 ≤ m) ω) v).Nonempty ↔
      ∃ i, fadingBondLeaf (fadingTorusLeafBonds hm v) ω i := by
  constructor
  · rintro ⟨u,hu⟩
    have ha := ((fadingTorusGraph (by omega : 2 ≤ m) ω).mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1
    obtain ⟨i, rfl, _⟩ := (fadingTorusGraph_adj _ _ _ _).mp ha
    exact ⟨i, (fadingTorusNeighbor_isLeaf hm v ω i).mp hu⟩
  · rintro ⟨i,hi⟩
    exact ⟨fadingTorusNeighbor v i, (fadingTorusNeighbor_isLeaf hm v ω i).mpr hi⟩

open Classical in
/-- The isolated-vertex and total excess-leaf terms of the deterministic
defect bound have the printed expectations on the torus. -/
theorem fadingTorus_degree_moments (hm : 5 ≤ m) (p : ℝ) :
    let graph := fadingTorusGraph (by omega : 2 ≤ m)
    fadingExpectation (fadingBondMass p) (fun ω => ((isolatedVertices (graph ω)).card : ℝ)) =
      (Fintype.card (FadingTorusVertex m) : ℝ)*(1-p)^4 ∧
    fadingExpectation (fadingBondMass p) (fun ω => (↑(∑ v, ((adjacentLeaves (graph ω) v).card-1) : ℕ) : ℝ)) =
      (Fintype.card (FadingTorusVertex m) : ℝ)*(4*fadingLeafProbability p - 1 + (1-fadingLeafProbability p)^4) := by
  let graph := fadingTorusGraph (by omega : 2 ≤ m)
  have hisol (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool) :
      (graph ω).degree v = 0 ↔ ∀ i, ω (fadingTorusIncident v i) = false := by
    rw [fadingTorusDegree_eq (by omega : 3 ≤ m), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp [Bool.not_eq_true]
  have hlocal (v : FadingTorusVertex m) (ω : FadingTorusBond m → Bool) :
      (adjacentLeaves (graph ω) v).card =
      (Finset.univ.filter (fadingBondLeaf (surroundingBonds hm v) ω)).card := by
    let e : Fin 4 ↪ FadingTorusVertex m := ⟨fadingTorusNeighbor v, fadingTorusNeighbor_injective (by omega) v⟩
    have hs : adjacentLeaves (graph ω) v =
        (Finset.univ.filter (fadingBondLeaf (surroundingBonds hm v) ω)).map e := by
      ext w
      constructor
      · intro hw
        have ha := ((graph ω).mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw).1
        obtain ⟨i, rfl, _⟩ := (fadingTorusGraph_adj _ _ _ _).mp ha
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (fadingTorus_adjacentLeaf_iff hm ω v i).mp hw⟩, rfl⟩
      · rintro hw
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hw
        exact (fadingTorus_adjacentLeaf_iff hm ω v i).mpr (Finset.mem_filter.mp hi).2
    rw [hs, Finset.card_map]
  refine ⟨?_, ?_⟩
  · change fadingExpectation _ (fun ω => ((isolatedVertices (graph ω)).card : ℝ)) = _
    rw [show (fun ω => ((isolatedVertices (graph ω)).card : ℝ)) =
      (fun ω => ((Finset.univ.filter fun v => (graph ω).degree v = 0).card : ℝ)) from rfl,
      fadingExpectation_card_filter]
    simp_rw [hisol]
    have h (v : FadingTorusVertex m) := fadingIsolatedVertex_probability p
      (⟨fadingTorusIncident v, fadingTorusIncident_injective (by omega) v⟩ : Fin 4 ↪ FadingTorusBond m)
    simp_rw [show ∀ v : FadingTorusVertex m, fadingExpectation (fadingBondMass p)
      (fun ω => if ∀ i, ω (fadingTorusIncident v i) = false then 1 else 0) = (1-p)^4 from h]
    simp [nsmul_eq_mul]
  · change fadingExpectation _ (fun ω => (↑(∑ v, ((adjacentLeaves (graph ω) v).card-1) : ℕ) : ℝ)) = _
    simp_rw [hlocal, Nat.cast_sum, fadingExpectation, Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ v : FadingTorusVertex m, fadingExpectation (fadingBondMass p) (fun ω =>
      (↑((Finset.univ.filter (fadingBondLeaf (surroundingBonds hm v) ω)).card - 1) : ℝ))) = _
    simp_rw [fadingExcessLeaf_expectation]
    simp [nsmul_eq_mul]
    ring

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingTorus_boundedCast_injective, ``fadingTorus_degree_moments, ``fadingTorusLeafBonds_center,
      ``fadingTorusLeafBonds_pattern, ``fadingTorusNeighbor_isLeaf, ``fadingTorus_someLeaf_iff] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
