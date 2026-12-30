import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoRestriction
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityConstraintCount

/-! The signed tournament-edge equations for a length-two partial bijection. -/

noncomputable section

open scoped Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

abbrev LengthTwoEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev LengthTwoConstraint (n : ℕ) := LengthTwoEdge n × LengthTwoEdge n × Bool

/-- The parity equations of an ordered domain and a prescribed injective image. -/
def partialReversalTests {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    Finset (LengthTwoConstraint n) :=
  (Finset.univ : Finset {p : Fin m × Fin m // p.1 < p.2}).image fun p =>
    (orderedSupport_edges i p,
      canonicalEdge (j p.1.1) (j p.1.2) (fun h => p.2.ne (j.injective h)),
      decide (j p.1.1 < j p.1.2))

private theorem canonicalEdge_eq_or_swap {X : Type*} [LinearOrder X] {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) (h : canonicalEdge a b hab = canonicalEdge c d hcd) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h₁ := congrArg (fun p : {p : X × X // p.1 < p.2} => p.1.1) h
  have h₂ := congrArg (fun p : {p : X × X // p.1 < p.2} => p.1.2) h
  by_cases hₐ : a < b <;> by_cases hc : c < d
  all_goals simp only [canonicalEdge, hₐ, hc, dite_true, dite_false] at h₁ h₂
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₂, h₁⟩
  · exact Or.inl ⟨h₂, h₁⟩

/-- Distinct parity constraints come from distinct domain edges. -/
theorem partialReversalTests_domain_injOn {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    Set.InjOn Prod.fst (↑(partialReversalTests i j) : Set (LengthTwoConstraint n)) := by
  intro a ha b hb heq
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb
  have h := (orderedSupport_edges i).injective heq
  subst q
  rfl

/-- Distinct parity constraints also have distinct image edges. -/
theorem partialReversalTests_image_injOn {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    Set.InjOn (fun x : LengthTwoConstraint n => x.2.1)
      (↑(partialReversalTests i j) : Set (LengthTwoConstraint n)) := by
  intro a ha b hb heq
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb
  rcases canonicalEdge_eq_or_swap (fun h => p.2.ne (j.injective h))
      (fun h => q.2.ne (j.injective h)) heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h : p = q := Subtype.ext (Prod.ext (j.injective h₁) (j.injective h₂))
    subst q
    rfl
  · exfalso
    have hlt := p.2
    rw [j.injective h₁, j.injective h₂] at hlt
    exact (lt_asymm hlt q.2).elim

/-- The candidate reverses all arcs exactly when its signed equations hold. -/
theorem partialReversal_iff_satisfiesParity {n m : ℕ} (i : Fin m ↪o Fin n)
    (j : Fin m ↪ Fin n) (ω : TournamentBits n) :
    (∀ x y, (tournamentOfBits n ω).edge (i x) (i y) ↔
      (tournamentOfBits n ω).edge (j y) (j x)) ↔ satisfiesParity (partialReversalTests i j) ω := by
  let T := tournamentOfBits n ω
  have hT := isTournament_tournamentOfBits n ω
  have hPair (p : {p : Fin m × Fin m // p.1 < p.2}) :
      (T.edge (i p.1.1) (i p.1.2) ↔ T.edge (j p.1.2) (j p.1.1)) ↔
      ω (canonicalEdge (j p.1.1) (j p.1.2) (fun h => p.2.ne (j.injective h))) =
        Bool.xor (ω (orderedSupport_edges i p)) (decide (j p.1.1 < j p.1.2)) := by
    let a := orderedSupport_edges i p
    have ha : T.edge (i p.1.1) (i p.1.2) ↔ ω a = true := by
      simp [T, tournamentOfBits, i.strictMono p.2, a, orderedSupport_edges] <;> rfl
    by_cases hb : j p.1.1 < j p.1.2
    · have hb' : ¬ j p.1.2 < j p.1.1 := not_lt.mpr hb.le
      let b : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j p.1.1, j p.1.2), hb⟩
      have hBack : T.edge (j p.1.2) (j p.1.1) ↔ ω b = false := by
        simp [T, tournamentOfBits, hb, hb', b]
      rw [ha, hBack]
      simp only [canonicalEdge, hb, dite_true, decide_true]
      change (ω a = true ↔ ω b = false) ↔ ω b = Bool.xor (ω a) true
      cases ω a <;> cases ω b <;> decide
    · have hb' : j p.1.2 < j p.1.1 :=
        lt_of_le_of_ne (not_lt.mp hb) (fun h => p.2.ne (j.injective h.symm))
      let b : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j p.1.2, j p.1.1), hb'⟩
      have hBack : T.edge (j p.1.2) (j p.1.1) ↔ ω b = true := by
        simp [T, tournamentOfBits, hb', b]
      rw [ha, hBack]
      simp only [canonicalEdge, hb, dite_false, decide_false]
      change (ω a = true ↔ ω b = true) ↔ ω b = Bool.xor (ω a) false
      cases ω a <;> cases ω b <;> decide
  constructor
  · intro h c hc
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
    exact (hPair p).mp (h p.1.1 p.1.2)
  · intro h x y
    have hOrdered (p : {p : Fin m × Fin m // p.1 < p.2}) :
        T.edge (i p.1.1) (i p.1.2) ↔ T.edge (j p.1.2) (j p.1.1) :=
      (hPair p).mpr (h _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hOrdered ⟨(x, y), hxy⟩
    · exact iff_of_false (T.irrefl _) (T.irrefl _)
    · have hReverse := hOrdered ⟨(y, x), hyx⟩
      have hi : i x ≠ i y := fun h => hyx.ne (i.injective h.symm)
      have hj : j x ≠ j y := fun h => hyx.ne (j.injective h.symm)
      constructor
      · intro hxy
        by_contra hji
        exact hT.1 _ _ hxy (hReverse.mpr ((hT.2 _ _ hj).resolve_right hji))
      · intro hji
        by_contra hxy
        exact hT.1 _ _ hji (hReverse.mp ((hT.2 _ _ hi).resolve_left hxy))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
