import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingComponentRegistration
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusGeometry

/-! A torus with only one six-cycle lit gives a strict expected matching loss. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

private theorem ordinaryMatching_ge_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : W ↪ V) (he : ∀ i j, H.Adj i j → G.Adj (e i) (e j)) :
    ordinaryMatchingNumber H ≤ ordinaryMatchingNumber G := by
  obtain ⟨S, hS⟩ := ordinaryMatchingNumber_attained H
  let es := Finset.equivMap e S.senders
  let er := Finset.equivMap e S.receivers
  let T : OrientedMatching G := {
    senders := S.senders.map e
    receivers := S.receivers.map e
    disjoint := by
      apply Finset.disjoint_left.mpr
      intro v hs hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hr
      exact Finset.disjoint_left.mp S.disjoint hi (e.injective hj' ▸ hj)
    partner := (es.symm.trans S.partner).trans er
    adjacent := by
      intro s
      obtain ⟨i, rfl⟩ := es.surjective s
      change G.Adj (e i.1) (e (S.partner (es.symm (es i))).1)
      rw [es.symm_apply_apply]
      exact he _ _ (S.adjacent i) }
  unfold ordinaryMatchingNumber
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨M, rfl⟩
    have hm := M.twice_card_le
    omega
  · exact ⟨T, (Finset.card_map e).trans hS⟩

/-- If every non-isolated vertex lies on a single induced six-cycle,
the unmatched-vertex bound forces the strict collision loss. -/
theorem fadingOnlyC6_strict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 6 ↪ V)
    (ha : ∀ i j, G.Adj (e i) (e j) ↔ (cycleGraph 6).Adj i j)
    (hsupport : ∀ v w, G.Adj v w → v ∈ Set.range e ∧ w ∈ Set.range e) :
    collisionMatchingNumber G < ordinaryMatchingNumber G := by
  classical
  have hc := (fadingClosedShape_component e (0 : Fin 6) preconnected_cycleGraph ha
    (fun i v h => (hsupport (e i) v h).2)).2
  let vertices := Finset.univ.map e
  have hvertices : vertices.card = 6 := by simp [vertices]
  have hisol : Finset.univ \ vertices ⊆ isolatedVertices G := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.degree_eq_zero_iff_notMem_support v).mpr ?_⟩
    intro hs
    obtain ⟨w, h⟩ := hs
    obtain ⟨i, rfl⟩ := (hsupport v w h).1
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ vertices)
  rw [hvertices, Finset.card_univ] at hpart
  have hisolCard := Finset.card_le_card hisol
  have hcCard : 0 < (shapeComponents G (cycleGraph 6)).card := Finset.card_pos.mpr ⟨_, hc⟩
  obtain ⟨S, hS, hcard⟩ := collisionMatchingNumber_attained G
  have hdefect := collision_matching_defect S hS
  have hord := ordinaryMatching_ge_of_embedding e (fun i j => (ha i j).mpr)
  have hcycle : ordinaryMatchingNumber (cycleGraph 6) = 3 := (cycle_matching_numbers (k := 1) (by decide)).2
  rw [hcycle] at hord
  omega

variable {m : ℕ} [NeZero m]

private def witnessPosition (m : ℕ) (i : Fin 6) : FadingTorusVertex m :=
  ![(0,0), (1,0), (2,0), (2,1), (1,1), (0,1)] i

private def witnessCycleBonds (m : ℕ) : Finset (FadingTorusBond m) :=
  {(false,(0,0)), (false,(1,0)), (false,(0,1)), (false,(1,1)), (true,(0,0)), (true,(2,0))}

private def witnessCycleState (m : ℕ) (e : FadingTorusBond m) : Bool := decide (e ∈ witnessCycleBonds m)

private theorem witnessSmallCast (hm : 6 ≤ m) {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hn : a ≠ b) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact hn hval

private theorem witnessPositions_injective (hm : 6 ≤ m) : Function.Injective (witnessPosition m) := by
  have h₀₁ : (0 : ZMod m) ≠ 1 := by exact_mod_cast witnessSmallCast hm (by decide : 0 ≤ 3) (by decide : 1 ≤ 3) (by decide)
  have h₀₂ : (0 : ZMod m) ≠ 2 := by exact_mod_cast witnessSmallCast hm (by decide : 0 ≤ 3) (by decide : 2 ≤ 3) (by decide)
  have h₁₂ : (1 : ZMod m) ≠ 2 := by exact_mod_cast witnessSmallCast hm (by decide : 1 ≤ 3) (by decide : 2 ≤ 3) (by decide)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessPosition, Prod.mk.injEq, h₀₁, h₀₂, h₁₂, Ne.symm h₀₁, Ne.symm h₀₂, Ne.symm h₁₂] at h <;> rfl

private theorem witnessAdjacency (hm : 6 ≤ m) (i j : Fin 6) :
    (fadingTorusGraph (by omega : 2 ≤ m) (witnessCycleState m)).Adj (witnessPosition m i) (witnessPosition m j) ↔
      (cycleGraph 6).Adj i j := by
  have h₀₁ : (0 : ZMod m) ≠ 1 := by exact_mod_cast witnessSmallCast hm (by decide : 0 ≤ 3) (by decide : 1 ≤ 3) (by decide)
  have h₀₂ : (0 : ZMod m) ≠ 2 := by exact_mod_cast witnessSmallCast hm (by decide : 0 ≤ 3) (by decide : 2 ≤ 3) (by decide)
  have h₀₃ : (0 : ZMod m) ≠ 3 := by exact_mod_cast witnessSmallCast hm (by decide : 0 ≤ 3) (by decide : 3 ≤ 3) (by decide)
  have h₁₂ : (1 : ZMod m) ≠ 2 := by exact_mod_cast witnessSmallCast hm (by decide : 1 ≤ 3) (by decide : 2 ≤ 3) (by decide)
  have h₁₃ : (1 : ZMod m) ≠ 3 := by exact_mod_cast witnessSmallCast hm (by decide : 1 ≤ 3) (by decide : 3 ≤ 3) (by decide)
  have h₂₃ : (2 : ZMod m) ≠ 3 := by exact_mod_cast witnessSmallCast hm (by decide : 2 ≤ 3) (by decide : 3 ≤ 3) (by decide)
  fin_cases i <;> fin_cases j <;>
    norm_num [fadingTorusGraph, witnessCycleState, witnessCycleBonds, witnessPosition, Prod.mk.injEq,
      cycleGraph_adj, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃, Ne.symm h₀₁, Ne.symm h₀₂, Ne.symm h₀₃,
      Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃] <;> decide

private theorem witnessBondEndpoints (e : FadingTorusBond m) (he : witnessCycleState m e = true) :
    e.2 ∈ Set.range (witnessPosition m) ∧
    (if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)) ∈ Set.range (witnessPosition m) := by
  simp only [witnessCycleState, decide_eq_true_eq, witnessCycleBonds, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨0,rfl⟩, ⟨1, by simp [witnessPosition]⟩⟩
  · exact ⟨⟨1,rfl⟩, ⟨2, by norm_num [witnessPosition]⟩⟩
  · exact ⟨⟨5,rfl⟩, ⟨4, by simp [witnessPosition]⟩⟩
  · exact ⟨⟨4,rfl⟩, ⟨3, by norm_num [witnessPosition]⟩⟩
  · exact ⟨⟨0,rfl⟩, ⟨5, by simp [witnessPosition]⟩⟩
  · exact ⟨⟨2,rfl⟩, ⟨3, by simp [witnessPosition]⟩⟩

/-- For any strictly positive nonunit bond probability, collision-aware
matching has strictly smaller expectation than ordinary matching. -/
theorem fadingTorus_strict_matching_gap (hm : 6 ≤ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    let G := fadingTorusGraph (by omega : 2 ≤ m)
    fadingExpectation (fadingBondMass p) (fun ω => (collisionMatchingNumber (G ω) : ℝ)) <
      fadingExpectation (fadingBondMass p) (fun ω => (ordinaryMatchingNumber (G ω) : ℝ)) := by
  let graph := fadingTorusGraph (by omega : 2 ≤ m)
  apply fadingBondExpectation_collision_lt_ordinary graph hp₀ hp₁ (witnessCycleState m)
  let e : Fin 6 ↪ FadingTorusVertex m := ⟨witnessPosition m, witnessPositions_injective hm⟩
  apply fadingOnlyC6_strict _ e (witnessAdjacency hm)
  intro v w h
  rcases h with ⟨h, hon⟩ | ⟨h, hon⟩ | ⟨h, hon⟩ | ⟨h, hon⟩
  · exact ⟨(witnessBondEndpoints (false,v) hon).1, h ▸ (witnessBondEndpoints (false,v) hon).2⟩
  · exact ⟨h ▸ (witnessBondEndpoints (false,w) hon).2, (witnessBondEndpoints (false,w) hon).1⟩
  · exact ⟨(witnessBondEndpoints (true,v) hon).1, h ▸ (witnessBondEndpoints (true,v) hon).2⟩
  · exact ⟨h ▸ (witnessBondEndpoints (true,w) hon).2, (witnessBondEndpoints (true,w) hon).1⟩

open Lean Elab Command in
run_cmd do
  for n in [``fadingOnlyC6_strict, ``fadingTorus_strict_matching_gap] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
