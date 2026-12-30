import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverStages
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarMoment

/-! The finite incident-demand set behind the star-moment estimate. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The directed arcs of the demand graph that touch the center. -/
def incidentDemands {V : Type*} [Fintype V] (H : DiGraph V) (v : V) : Finset (V × V) :=
  Finset.univ.filter (fun a => H.edge a.1 a.2 ∧ (a.1 = v ∨ a.2 = v))

/-- Each directed incident arc contributes once to the incident degree. -/
theorem incidentDemands_card {V : Type*} [Fintype V] (H : DiGraph V) (v : V) :
    (incidentDemands H v).card = demandIncidentDegree H v := by
  let out := (Finset.univ.filter (H.edge v)).image (fun u => (v, u))
  let inc := (Finset.univ.filter (fun u => H.edge u v)).image (fun u => (u, v))
  have hUnion : incidentDemands H v = out ∪ inc := by
    ext a
    rcases a with ⟨u, w⟩
    simp only [incidentDemands, out, inc, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hH, rfl | rfl⟩
      · exact Or.inl ⟨w, hH, rfl, rfl⟩
      · exact Or.inr ⟨u, hH, rfl, rfl⟩
    · rintro (⟨w', hH, rfl, rfl⟩ | ⟨u', hH, rfl, rfl⟩)
      · exact ⟨hH, Or.inl rfl⟩
      · exact ⟨hH, Or.inr rfl⟩
  have hDisj : Disjoint out inc := by
    apply Finset.disjoint_left.mpr
    intro a ho hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨w, _, heq⟩ := Finset.mem_image.mp hi
    have h : v = u := congrArg Prod.snd heq
    have hArc := (Finset.mem_filter.mp hu).2
    rw [← h] at hArc
    exact H.irrefl v hArc
  rw [hUnion, Finset.card_union_of_disjoint hDisj]
  unfold out inc demandIncidentDegree
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

/-- The degree after a stage is the number of missed incident arcs. -/
theorem residualDemand_incidentDegree_eq_filter {V : Type*} [Fintype V] {k : ℕ}
    (T H : DiGraph V) (v : V) (π : Fin k → Equiv.Perm V) :
    demandIncidentDegree (residualDemand T H π) v =
      ((incidentDemands H v).filter (fun a => ∀ i, ¬ T.edge (π i a.1) (π i a.2))).card := by
  rw [← incidentDemands_card]
  apply congrArg Finset.card
  ext a
  constructor
  · intro ha
    obtain ⟨_, ⟨⟨hH, hMiss⟩, hInc⟩⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, hInc⟩, hMiss⟩
  · intro ha
    obtain ⟨ha, hMiss⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hH, hInc⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hH, hMiss⟩, hInc⟩

/-- The endpoint opposite the center of an incident demand. -/
def demandLeaf {V : Type*} (v : V) (a : V × V) : V :=
  if a.1 = v then a.2 else a.1

/-- A nonempty permutation tuple cannot miss opposite arcs. Thus all the
leaves of a missed incident subset are distinct. -/
theorem demandLeaf_injOn_of_all_missed {V : Type*} [Fintype V]
    {k : ℕ} (hk : 0 < k) {T H : DiGraph V} (hT : IsTournament T)
    (v : V) (π : Fin k → Equiv.Perm V) (S : Finset (V × V))
    (hS : S ⊆ incidentDemands H v)
    (hMiss : ∀ a ∈ S, ∀ i, ¬ T.edge (π i a.1) (π i a.2)) :
    Set.InjOn (demandLeaf v) (S : Set (V × V)) := by
  have hShape (a : V × V) (ha : a ∈ S) :
      a = (v, demandLeaf v a) ∨ a = (demandLeaf v a, v) := by
    obtain ⟨hH, hInc⟩ := (Finset.mem_filter.mp (hS ha)).2
    rcases hInc with h | h
    · exact Or.inl (Prod.ext h (by simp [demandLeaf, h]))
    · have hn : a.1 ≠ v := by
        intro he
        rw [he, h] at hH
        exact H.irrefl v hH
      exact Or.inr (Prod.ext (by simp [demandLeaf, hn]) h)
  intro a ha b hb hLeaf
  let i : Fin k := ⟨0, hk⟩
  have hNoOpposite (u : V) (hne : v ≠ u) (hOut : ¬ T.edge (π i v) (π i u))
      (hIn : ¬ T.edge (π i u) (π i v)) : False :=
    (hT.2 _ _ (fun h => hne ((π i).injective h))).elim hOut hIn
  rcases hShape a ha with hAout | hAin <;> rcases hShape b hb with hBout | hBin
  · exact hAout.trans ((congrArg (fun u => (v, u)) hLeaf).trans hBout.symm)
  · have hne : v ≠ demandLeaf v a := by
      intro he
      have hH := (Finset.mem_filter.mp (hS ha)).2.1
      have hLoop : a = (v, v) := hAout.trans (Prod.ext rfl he.symm)
      exact H.irrefl v (by simpa only [hLoop] using hH)
    exact (hNoOpposite _ hne (by simpa only [congrArg Prod.fst hAout, congrArg Prod.snd hAout] using hMiss a ha i)
      (by simpa only [congrArg Prod.fst hBin, congrArg Prod.snd hBin, ← hLeaf] using hMiss b hb i)).elim
  · have hne : v ≠ demandLeaf v b := by
      intro he
      have hH := (Finset.mem_filter.mp (hS hb)).2.1
      have hLoop : b = (v, v) := hBout.trans (Prod.ext rfl he.symm)
      exact H.irrefl v (by simpa only [hLoop] using hH)
    exact (hNoOpposite _ hne (by simpa only [congrArg Prod.fst hBout, congrArg Prod.snd hBout] using hMiss b hb i)
      (by simpa only [congrArg Prod.fst hAin, congrArg Prod.snd hAin, hLeaf] using hMiss a ha i)).elim
  · exact hAin.trans ((congrArg (fun u => (u, v)) hLeaf).trans hBin.symm)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
