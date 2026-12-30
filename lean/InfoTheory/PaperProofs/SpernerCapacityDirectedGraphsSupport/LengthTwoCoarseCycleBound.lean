import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCycleRank
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Sym.Card

/-! The coarse cycle bound in the length-two partial bijection estimate. -/

noncomputable section

open scoped Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The symbols present in both projections of a length-two candidate. -/
def partialReversalOverlap {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) : Finset (Fin n) :=
  (Finset.univ.image i) ∩ (Finset.univ.image j)

theorem mem_partialReversalOverlap {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) (x : Fin n) :
    x ∈ partialReversalOverlap i j ↔ x ∈ Set.range i ∩ Set.range j := by
  simp [partialReversalOverlap, Set.mem_range]

private def overlapPairBits {n : ℕ} (A : Finset (Fin n)) : Finset (LengthTwoEdge n) :=
  Finset.univ.filter (fun e => e.1.1 ∈ A ∧ e.1.2 ∈ A)

private theorem overlapPairBits_card {n : ℕ} (A : Finset (Fin n)) :
    (overlapPairBits A).card = A.card.choose 2 := by
  let directed := (A ×ˢ A).filter (fun e : Fin n × Fin n => e.1 < e.2)
  have h : (overlapPairBits A).image Subtype.val = directed := by
    ext e
    simp only [overlapPairBits, directed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hf, f.2⟩
    · rintro ⟨he, hlt⟩
      exact ⟨⟨e, hlt⟩, he, rfl⟩
  rw [← Finset.card_image_of_injective (overlapPairBits A) Subtype.val_injective, h]
  exact Finset.card_product_filter_lt (s := A)

private theorem singletonSaturated_card_le {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω) :
    2 * ((paritySaturatedComponents (partialReversalTests i j)).filter (fun q =>
      (parityComponentVertices (partialReversalTests i j) q).card = 1)).card ≤
      (partialReversalOverlap i j).card := by
  let tests := partialReversalTests i j
  let small := (paritySaturatedComponents tests).filter (fun q => (parityComponentVertices tests q).card = 1)
  let A := partialReversalOverlap i j
  have hPairs (q : small) := partialReversal_singleton_transposition i j
    (Finset.mem_filter.mp q.property).1 (Finset.mem_filter.mp q.property).2 ω hω
  choose a b hab h₁ h₂ hQ using hPairs
  have ha (q : small) : i (a q) ∈ A := (mem_partialReversalOverlap i j _).mpr
    ⟨⟨a q, rfl⟩, ⟨b q, (h₁ q).symm⟩⟩
  have hb (q : small) : i (b q) ∈ A := (mem_partialReversalOverlap i j _).mpr
    ⟨⟨b q, rfl⟩, ⟨a q, (h₂ q).symm⟩⟩
  have hSame {q r : small} (ha : a q = a r) (hb : b q = b r) : q = r := by
    apply Subtype.ext
    have he : (⟨(a q, b q), hab q⟩ : LengthTwoEdge m) = ⟨(a r, b r), hab r⟩ :=
      Subtype.ext (Prod.ext ha hb)
    exact (hQ q).symm.trans ((congrArg (fun p => Quotient.mk (parityComponents tests)
      (orderedSupport_edges i p)) he).trans (hQ r))
  have hNoCross {q r : small} (h : a q = b r) : False := by
    have h' : b q = a r := i.injective ((h₂ q).trans ((congrArg j h).trans (h₁ r).symm))
    exact (lt_asymm (hab q) (by rw [h', h]; exact hab r))
  let e : small × Bool → A := fun x =>
    if x.2 then ⟨i (b x.1), hb x.1⟩ else ⟨i (a x.1), ha x.1⟩
  have hInj : Function.Injective e := by
    rintro ⟨q, s⟩ ⟨r, t⟩ he
    have hv := congrArg Subtype.val he
    cases s <;> cases t
    · have hA : a q = a r := i.injective (by simpa [e] using hv)
      have hB : b q = b r := i.injective ((h₂ q).trans ((congrArg j hA).trans (h₂ r).symm))
      exact Prod.ext (hSame hA hB) rfl
    · exact (hNoCross (i.injective (by simpa [e] using hv))).elim
    · exact (hNoCross (i.injective (by simpa [e] using hv.symm))).elim
    · have hB : b q = b r := i.injective (by simpa [e] using hv)
      have hA : a q = a r := i.injective ((h₁ q).trans ((congrArg j hB).trans (h₁ r).symm))
      exact Prod.ext (hSame hA hB) rfl
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.mul_comm] using
    Fintype.card_le_of_injective e hInj

/-- The total number of saved equations in a consistent partial bijection
is at most one fourth of the squared alphabet overlap. -/
theorem partialReversal_saturated_card_le {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω) :
    4 * (paritySaturatedComponents (partialReversalTests i j)).card ≤ (partialReversalOverlap i j).card ^ 2 := by
  let A := partialReversalOverlap i j
  let tests := partialReversalTests i j
  have hPairs : ∀ q ∈ paritySaturatedComponents tests, parityComponentVertices tests q ⊆ overlapPairBits A := by
    intro q hq x hx
    have hxq : Quotient.mk (parityComponents tests) x = q := (Finset.mem_filter.mp hx).2
    obtain ⟨h₁, h₂⟩ := partialReversal_saturated_mem_overlap i j hq hxq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_partialReversalOverlap i j _).mpr h₁, (mem_partialReversalOverlap i j _).mpr h₂⟩
  have hWeight := paritySaturatedComponents_twice_card_le tests (overlapPairBits A) hPairs
  rw [overlapPairBits_card] at hWeight
  have hSingleton := singletonSaturated_card_le i j ω hω
  change 2 * ((paritySaturatedComponents tests).filter (fun q =>
    (parityComponentVertices tests q).card = 1)).card ≤ A.card at hSingleton
  have hChoose : 2 * A.card.choose 2 = A.card * A.card - A.card := by
    simpa only [Sym2.card_image_offDiag, Finset.offDiag_card] using Sym2.two_mul_card_image_offDiag A
  have hNat : A.card ≤ A.card * A.card := Nat.le_mul_self _
  change 4 * (paritySaturatedComponents tests).card ≤ A.card ^ 2
  rw [pow_two]
  omega

/-- The coarse probability bound for the actual candidate bijection. -/
theorem partialReversal_prob_le_of_overlap {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    boolProb (LengthTwoEdge n) (fun ω => ∀ x y, (tournamentOfBits n ω).edge (i x) (i y) ↔
      (tournamentOfBits n ω).edge (j y) (j x)) ≤
      (2 : ℝ) ^ (((partialReversalOverlap i j).card : ℝ) ^ 2 / 4) /
        (2 : ℝ) ^ Fintype.card (LengthTwoEdge m) := by
  by_cases h : ∃ ω : TournamentBits n, satisfiesParity (partialReversalTests i j) ω
  · obtain ⟨ω, hω⟩ := h
    have hNat := partialReversal_saturated_card_le i j ω hω
    have hReal : (4 : ℝ) * (paritySaturatedComponents (partialReversalTests i j)).card ≤
        ((partialReversalOverlap i j).card : ℝ) ^ 2 := by exact_mod_cast hNat
    refine (partialReversal_prob_le_of_saturated i j).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hReal])
  · have hEvent := funext fun ω => propext (partialReversal_iff_satisfiesParity i j ω)
    rw [hEvent]
    have hZero : boolProb (LengthTwoEdge n) (satisfiesParity (partialReversalTests i j)) = 0 := by
      unfold boolProb boolExpect
      simp [not_exists.mp h]
    rw [hZero]
    positivity

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
