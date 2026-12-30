import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondLaw

/-! Registering a closed connected shape in the actual graph component count. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

variable {V W : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}

/-- A connected image with every bond accounted for is a connected
component of the ambient graph. -/
theorem fadingClosedShape_component (e : W ↪ V) (root : W) (hc : H.Preconnected)
    (ha : ∀ i j, G.Adj (e i) (e j) ↔ H.Adj i j)
    (hclosed : ∀ i v, G.Adj (e i) v → v ∈ Set.range e) :
    (G.connectedComponentMk (e root)).supp = Set.range e ∧
      G.connectedComponentMk (e root) ∈ shapeComponents G H := by
  classical
  let c := G.connectedComponentMk (e root)
  have hrange : c.supp = Set.range e := by
    ext v
    change G.connectedComponentMk v = G.connectedComponentMk (e root) ↔ v ∈ Set.range e
    rw [eq_comm, ConnectedComponent.eq]
    constructor
    · intro hv
      rw [reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact ⟨root, rfl⟩
      | tail _ hadj ih =>
        obtain ⟨i, rfl⟩ := ih
        exact hclosed i _ hadj
    · rintro ⟨i, rfl⟩
      exact (hc root i).map (⟨e, fun hij => (ha _ _).mpr hij⟩ : H →g G)
  let f : W → c.supp := fun i => ⟨e i, by rw [hrange]; exact ⟨i,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      rw [hrange] at hv
      obtain ⟨i, rfl⟩ := hv
      exact ⟨i, rfl⟩
  refine ⟨hrange, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_⟩⟩⟩
  exact { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := fun {_ _} => ha _ _ }

theorem fadingCollisionMatching_le_ordinary (G : SimpleGraph V) :
    collisionMatchingNumber G ≤ ordinaryMatchingNumber G := by
  obtain ⟨S, _, hcard⟩ := collisionMatchingNumber_attained G
  unfold ordinaryMatchingNumber
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨T, rfl⟩
    have h := T.twice_card_le
    omega
  · exact ⟨S, hcard⟩

/-- Any bond configuration witnessing a strict collision loss has strictly
positive mass at interior fading parameters. -/
theorem fadingBondExpectation_collision_lt_ordinary {E : Type*} [Fintype E] [DecidableEq E]
    (graph : (E → Bool) → SimpleGraph V) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ω : E → Bool) (hω : collisionMatchingNumber (graph ω) < ordinaryMatchingNumber (graph ω)) :
    fadingExpectation (fadingBondMass p) (fun b => (collisionMatchingNumber (graph b) : ℝ)) <
      fadingExpectation (fadingBondMass p) (fun b => (ordinaryMatchingNumber (graph b) : ℝ)) := by
  unfold fadingExpectation
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (fadingBondMass_nonneg hp₀.le hp₁.le b))
    ⟨ω, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ (fadingBondMass_pos hp₀ hp₁ ω)⟩
  · exact Nat.cast_le.mpr (fadingCollisionMatching_le_ordinary (graph b))
  · exact Nat.cast_lt.mpr hω

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingClosedShape_component, ``fadingCollisionMatching_le_ordinary,
      ``fadingBondExpectation_collision_lt_ordinary] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
