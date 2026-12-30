import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityMatchingRank
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPoissonMean
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialParity

/-! The nontrivial edge orbits of an involution as a parity matching. -/

noncomputable section

open scoped Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Keep one equation for each two-element edge orbit. -/
def involutionMatchingTests {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (sign : X → Bool) : Finset (X × X × Bool) :=
  (Finset.univ.filter fun x => x < σ x).image (fun x => (x, σ x, sign x))

theorem isParityMatching_involutionMatchingTests {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (hσ : Function.Involutive σ) (sign : X → Bool) :
    IsParityMatching (involutionMatchingTests σ sign) := by
  constructor
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hx).2.ne
  · intro c hc d hd z hzc hzd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    have hxlt := (Finset.mem_filter.mp hx).2
    have hylt := (Finset.mem_filter.mp hy).2
    rcases hzc with h | h <;> rcases hzd with g | g
    · exact congrArg (fun w => (w, σ w, sign w)) (h.symm.trans g)
    · have he : x = σ y := h.symm.trans g
      rw [he, hσ y] at hxlt
      exact (lt_asymm hxlt hylt).elim
    · have he : y = σ x := g.symm.trans h
      rw [he, hσ x] at hylt
      exact (lt_asymm hxlt hylt).elim
    · exact congrArg (fun w => (w, σ w, sign w)) (hσ.injective (h.symm.trans g))

theorem satisfiesParity_involutionMatchingTests {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (hσ : Function.Involutive σ) (sign : X → Bool)
    (hSign : ∀ x, sign (σ x) = sign x) (hFix : ∀ x, σ x = x → sign x = false) (bits : X → Bool) :
    satisfiesParity (involutionMatchingTests σ sign) bits ↔
      ∀ x, bits (σ x) = Bool.xor (bits x) (sign x) := by
  constructor
  · intro h x
    rcases lt_trichotomy x (σ x) with hlt | he | hgt
    · exact h (x, σ x, sign x) (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
    · rw [← he, hFix x he.symm]
      cases bits x <;> rfl
    · have hlt : σ x < σ (σ x) := by rw [hσ x]; exact hgt
      have hRev := h (σ x, σ (σ x), sign (σ x))
        (Finset.mem_image.mpr ⟨σ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
      change bits (σ (σ x)) = Bool.xor (bits (σ x)) (sign (σ x)) at hRev
      rw [hσ x, hSign x] at hRev
      cases hx : bits x <;> cases hy : bits (σ x) <;> cases hs : sign x <;> simp_all
  · intro h c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact h x

/-- Lift each equation along an embedding of the edge variables. -/
def embedParityTests {X Y : Type*} (e : X ↪ Y) (tests : Finset (X × X × Bool)) : Finset (Y × Y × Bool) :=
  tests.image (fun c => (e c.1, e c.2.1, c.2.2))

theorem mem_embedParityTests {X Y : Type*} (e : X ↪ Y) (tests : Finset (X × X × Bool)) (c : Y × Y × Bool) :
    c ∈ embedParityTests e tests ↔ ∃ b ∈ tests, (e b.1, e b.2.1, b.2.2) = c :=
  Finset.mem_image

theorem satisfiesParity_embedParityTests {X Y : Type*} (e : X ↪ Y) (tests : Finset (X × X × Bool))
    (bits : Y → Bool) :
    satisfiesParity (embedParityTests e tests) bits ↔ satisfiesParity tests (bits ∘ e) := by
  constructor
  · intro h c hc
    exact h _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  · intro h c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact h x hx

theorem isParityMatching_embedParityTests {X Y : Type*} (e : X ↪ Y) (tests : Finset (X × X × Bool))
    (hMatching : IsParityMatching tests) : IsParityMatching (embedParityTests e tests) := by
  constructor
  · intro c hc he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact hMatching.1 x hx (e.injective he)
  · intro c hc d hd y hyc hyd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
    have hLift (u : X) (hu : y = e u) : u = z.1 ∨ u = z.2.1 :=
      hyd.imp (fun h => e.injective (hu.symm.trans h)) (fun h => e.injective (hu.symm.trans h))
    rcases hyc with hy | hy
    · exact congrArg (fun c : X × X × Bool => (e c.1, e c.2.1, c.2.2))
        (hMatching.2 x hx z hz x.1 (Or.inl rfl) (hLift _ hy))
    · exact congrArg (fun c : X × X × Bool => (e c.1, e c.2.1, c.2.2))
        (hMatching.2 x hx z hz x.2.1 (Or.inr rfl) (hLift _ hy))

local instance (priority := 2000) candidateEdgeLinearOrder (m : ℕ) : LinearOrder (LengthTwoEdge m) :=
  LinearOrder.lift' (fun p => toLex p.1) (toLex.injective.comp Subtype.val_injective)

private theorem lengthTwoCandidate_involution {n m : ℕ}
    {a : lengthTwoSupports n m × Equiv.Perm (Fin m)} (ha : a ∈ lengthTwoCandidates n m) :
    Function.Involutive a.2 :=
  (lengthTwoInvolutionCandidate_properties (Fintype.card_fin m) (Finset.mem_product.mp ha).2).1

/-- The actual candidate's independent two-element tests, on the ambient
edge bits. The transposition loops have already been discharged. -/
def lengthTwoCandidateMatchingTests {n m : ℕ} (a : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) : Finset (LengthTwoConstraint n) :=
  embedParityTests (orderedSupport_edges (lengthTwoSupportEmbedding a.1))
    (involutionMatchingTests (edgeInvolution a.2 (lengthTwoCandidate_involution ha)) (edgeReversalSign a.2))

theorem lengthTwoCandidateMatchingTests_isMatching {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m) :
    IsParityMatching (lengthTwoCandidateMatchingTests a ha) := by
  exact isParityMatching_embedParityTests _ _
    (isParityMatching_involutionMatchingTests _ (edgeInvolution_involutive a.2 (lengthTwoCandidate_involution ha)) _)

/-- Every bit used by the embedded matching is an edge on the actual support. -/
theorem lengthTwoCandidateMatchingTests_edge_support {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    {c : LengthTwoConstraint n} (hc : c ∈ lengthTwoCandidateMatchingTests a ha)
    {x : LengthTwoEdge n} (hx : x = c.1 ∨ x = c.2.1) :
    x.1.1 ∈ Set.range (lengthTwoSupportEmbedding a.1) ∧ x.1.2 ∈ Set.range (lengthTwoSupportEmbedding a.1) := by
  obtain ⟨b, _, rfl⟩ := (mem_embedParityTests _ _ c).mp hc
  have hs (p : LengthTwoEdge m) :
      (orderedSupport_edges (lengthTwoSupportEmbedding a.1) p).1.1 ∈ Set.range (lengthTwoSupportEmbedding a.1) ∧
      (orderedSupport_edges (lengthTwoSupportEmbedding a.1) p).1.2 ∈ Set.range (lengthTwoSupportEmbedding a.1) :=
    ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
  rcases hx with rfl | rfl
  · exact hs b.1
  · exact hs b.2.1

theorem lengthTwoCandidateEvent_iff_satisfiesMatching {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    (ω : TournamentBits n) : lengthTwoCandidateEvent a ω ↔ satisfiesParity (lengthTwoCandidateMatchingTests a ha) ω := by
  let i := lengthTwoSupportEmbedding a.1
  let e := orderedSupport_edges i
  let σ := a.2
  have hσ := lengthTwoCandidate_involution ha
  have hFixed := (lengthTwoInvolutionCandidate_properties (Fintype.card_fin m) (Finset.mem_product.mp ha).2).2
  have hEdge (x y : Fin m) :
      (tournamentOfBits n ω).edge (i x) (i y) ↔ (tournamentOfBits m (ω ∘ e)).edge x y := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · simp [tournamentOfBits, i.strictMono hxy, hxy, e, orderedSupport_edges, Function.comp_apply]; rfl
    · simp [tournamentOfBits]
    · have hi := i.strictMono hyx
      simp [tournamentOfBits, hi, not_lt.mpr hi.le, hyx, not_lt.mpr hyx.le, e, orderedSupport_edges,
        Function.comp_apply]; rfl
  change lengthTwoCandidateEvent a ω ↔
    satisfiesParity (embedParityTests e (involutionMatchingTests (edgeInvolution σ hσ) (edgeReversalSign σ))) ω
  rw [satisfiesParity_embedParityTests, satisfiesParity_involutionMatchingTests _
    (edgeInvolution_involutive σ hσ) _ (edgeReversalSign_invariant σ hσ) (edgeReversalSign_fixed σ hσ hFixed),
    ← edgeReversal_event σ hσ]
  simp only [lengthTwoCandidateEvent, ← hEdge, σ, i]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
