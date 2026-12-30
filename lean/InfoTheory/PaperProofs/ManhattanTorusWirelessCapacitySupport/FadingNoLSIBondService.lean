import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIScheduling
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusGeometry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondLaw

/-! The effective static MPR law follows from the physical independent bonds. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

/-- A preselected link is delivered when its silent target hears that
transmitter on its ON bond and every other transmitting neighbor is OFF. -/
def noLsiRealizedLinkService (hm : 2 ≤ m)
    (A : CompassSlot (FadingTorusVertex m) (Fin 4)) (l : FadingTorusVertex m × FadingTorusVertex m)
    (ω : FadingTorusBond m → Bool) : ℝ := by
  classical
  exact if (noLsiDestination A l.1 = some l.2 ∧ A l.2 = none) ∧
      (fadingTorusGraph hm ω).Adj l.2 l.1 ∧
      (∀ w ∈ heardTransmitters (manhattanStep m) A l.2, w ≠ l.1 →
        ¬ (fadingTorusGraph hm ω).Adj l.2 w) then 1 else 0

omit [NeZero m] in
private theorem fadingNeighbor_iff_hearing (v u : FadingTorusVertex m) :
    (∃ i, fadingTorusNeighbor v i = u) ↔ ∃ d, v = u + manhattanStep m d := by
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi]
    fin_cases i
    · exact ⟨1, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩
    · exact ⟨3, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩
    · exact ⟨0, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩
    · exact ⟨2, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩
  · rintro ⟨d, hd⟩
    rw [hd]
    fin_cases d
    · exact ⟨2, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩
    · exact ⟨0, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩
    · exact ⟨3, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩
    · exact ⟨1, by apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]⟩

omit [NeZero m] in
private theorem fadingAdjacent_neighbor_iff (hm : 3 ≤ m) (v : FadingTorusVertex m)
    (i : Fin 4) (ω : FadingTorusBond m → Bool) :
    (fadingTorusGraph (by omega : 2 ≤ m) ω).Adj v (fadingTorusNeighbor v i) ↔
      ω (fadingTorusIncident v i) = true := by
  rw [fadingTorusGraph_adj]
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [fadingTorusNeighbor_injective hm v hj] at h
  · exact fun h => ⟨i, rfl, h⟩

/-- The static service vector is the expected vector of physically
delivered links under the same reciprocal bond law used with LSI. -/
theorem fadingNoLsiLinkService_eq_bondExpectation (hm : 3 ≤ m) (p : ℝ)
    (A : CompassSlot (FadingTorusVertex m) (Fin 4)) (u v : FadingTorusVertex m) :
    noLsiLinkService p A (u,v) = fadingExpectation (fadingBondMass p)
      (noLsiRealizedLinkService (by omega) A (u,v)) := by
  classical
  by_cases h : noLsiDestination A u = some v ∧ A v = none
  · let S := (Finset.univ : Finset (Fin 4)).filter (fun i => (A (fadingTorusNeighbor v i)).isSome)
    let e : Fin 4 ↪ FadingTorusVertex m := ⟨fadingTorusNeighbor v, fadingTorusNeighbor_injective hm v⟩
    let b : Fin 4 ↪ FadingTorusBond m := ⟨fadingTorusIncident v, fadingTorusIncident_injective (by omega) v⟩
    have hS : S.map e = heardTransmitters (manhattanStep m) A v := by
      ext w
      simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw
        obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hw
        change fadingTorusNeighbor v i = w at he
        have hi' : (A (fadingTorusNeighbor v i)).isSome := (Finset.mem_filter.mp hi).2
        exact ⟨he ▸ hi', (fadingNeighbor_iff_hearing v w).mp ⟨i, he⟩⟩
      · rintro ⟨hw, he⟩
        obtain ⟨i, hi⟩ := (fadingNeighbor_iff_hearing v w).mpr he
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hw⟩, hi⟩
    have hheard : u ∈ heardTransmitters (manhattanStep m) A v := by
      have hdest := h.1
      simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and]
      cases ha : A u with
      | none => simp [noLsiDestination, ha] at hdest
      | some d =>
        have he : u + manhattanStep m d = v := by
          simpa [noLsiDestination, ha] using hdest
        exact ⟨by simp, d, he.symm⟩
    rw [← hS] at hheard
    obtain ⟨i, hi, hui⟩ := Finset.mem_map.mp hheard
    change fadingTorusNeighbor v i = u at hui
    let off := (S.erase i).map b
    let on : Finset (FadingTorusBond m) := {b i}
    have hdisj : Disjoint on off := by
      apply Finset.disjoint_left.mpr
      intro a ha ha'
      have haeq : a = b i := Finset.mem_singleton.mp ha
      subst a
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp ha'
      exact (Finset.mem_erase.mp hj).1 (b.injective he)
    have hOn (ω : FadingTorusBond m → Bool) :
        (fadingTorusGraph (by omega : 2 ≤ m) ω).Adj v u ↔ ∀ a ∈ on, ω a = true := by
      rw [← hui, fadingAdjacent_neighbor_iff hm]
      simp [on, b]
    have hOff (ω : FadingTorusBond m → Bool) :
        (∀ w ∈ heardTransmitters (manhattanStep m) A v, w ≠ u →
          ¬ (fadingTorusGraph (by omega : 2 ≤ m) ω).Adj v w) ↔
        ∀ a ∈ off, ω a = false := by
      rw [← hS]
      constructor
      · intro hh a ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
        have hjne : e j ≠ u := fun he => hji (e.injective (he.trans hui.symm))
        specialize hh (e j) (Finset.mem_map.mpr ⟨j, hjs, rfl⟩) hjne
        change ¬ (fadingTorusGraph (by omega : 2 ≤ m) ω).Adj v (fadingTorusNeighbor v j) at hh
        rw [fadingAdjacent_neighbor_iff hm] at hh
        change ω (fadingTorusIncident v j) = false
        simpa using hh
      · intro hh w hw hne
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hw
        have hji : j ≠ i := by
          intro he
          subst j
          exact hne hui
        have hjoff : b j ∈ off := Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, rfl⟩
        have he : ω (fadingTorusIncident v j) = false := hh _ hjoff
        change ¬ (fadingTorusGraph (by omega : 2 ≤ m) ω).Adj v (fadingTorusNeighbor v j)
        simp [fadingAdjacent_neighbor_iff hm, he]
    have hservice : noLsiRealizedLinkService (by omega : 2 ≤ m) A (u,v) =
        fun ω => if (∀ a ∈ on, ω a = true) ∧ (∀ a ∈ off, ω a = false) then 1 else 0 := by
      funext ω
      unfold noLsiRealizedLinkService
      exact if_congr ((and_iff_right h).trans (and_congr (hOn ω) (hOff ω)))
        rfl rfl
    rw [hservice, fadingBondExpectation_cylinder p on off hdisj]
    simp only [noLsiLinkService, h, noLsiNeighborSuccess, ← hS, Finset.card_map]
    have hcard : off.card = S.card - 1 := by
      change ((S.erase i).map b).card = _
      rw [Finset.card_map, Finset.card_erase_of_mem hi]
    simp [on, hcard]
  · simp [noLsiLinkService, noLsiRealizedLinkService, h, fadingExpectation]

open Lean Elab Command in
run_cmd do
  let n := ``fadingNoLsiLinkService_eq_bondExpectation
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
