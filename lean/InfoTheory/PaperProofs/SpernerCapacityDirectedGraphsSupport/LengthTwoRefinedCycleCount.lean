import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoShortPairCycles

/-! Count the small pair components separately from those requiring at
least three overlap variables. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The bit variables with both endpoints in the given vertex set. -/
def lengthTwoPairVariables {n : ℕ} (A : Finset (Fin n)) : Finset (LengthTwoEdge n) :=
  Finset.univ.filter (fun e => e.1.1 ∈ A ∧ e.1.2 ∈ A)

theorem mem_lengthTwoPairVariables {n : ℕ} (A : Finset (Fin n)) (e : LengthTwoEdge n) :
    e ∈ lengthTwoPairVariables A ↔ e.1.1 ∈ A ∧ e.1.2 ∈ A := by
  simp only [lengthTwoPairVariables, Finset.mem_filter, Finset.mem_univ, true_and]

theorem lengthTwoPairVariables_card {n : ℕ} (A : Finset (Fin n)) :
    (lengthTwoPairVariables A).card = A.card.choose 2 := by
  let directed := (A ×ˢ A).filter (fun e : Fin n × Fin n => e.1 < e.2)
  have h : (lengthTwoPairVariables A).image Subtype.val = directed := by
    ext e
    simp only [lengthTwoPairVariables, directed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hf, f.2⟩
    · rintro ⟨he, hlt⟩
      exact ⟨⟨e, hlt⟩, he, rfl⟩
  rw [← Finset.card_image_of_injective (lengthTwoPairVariables A) Subtype.val_injective, h]
  exact Finset.card_product_filter_lt (s := A)

/-- Charge a finite family of disjoint components to their common support. -/
private theorem componentWeight_le {X : Type*} [Fintype X] (tests : Finset (X × X × Bool))
    (Q : Finset (Quotient (parityComponents tests))) (S : Finset X)
    (w : Quotient (parityComponents tests) → ℕ)
    (hSub : ∀ q ∈ Q, parityComponentVertices tests q ⊆ S)
    (hSize : ∀ q ∈ Q, w q ≤ (parityComponentVertices tests q).card) :
    (∑ q ∈ Q, w q) ≤ S.card := by
  let key := Quotient.mk (parityComponents tests)
  calc
    _ ≤ ∑ q ∈ Q, (parityComponentVertices tests q).card := Finset.sum_le_sum hSize
    _ = ∑ q ∈ Q, (S.filter fun x => key x = q).card := by
      apply Finset.sum_congr rfl
      intro q hq
      congr 1
      ext x
      exact ⟨fun hx => Finset.mem_filter.mpr ⟨hSub q hq hx, (Finset.mem_filter.mp hx).2⟩,
        fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩
    _ = (S.filter fun x => key x ∈ Q).card := Finset.sum_card_fiberwise_eq_card_filter S Q key
    _ ≤ S.card := Finset.card_filter_le _ _

/-- The number of singleton pair components is at most half the short
vertex count, since they are disjoint transpositions. -/
private theorem partialReversal_singleton_count_short_le {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω) :
    let T := partialReversalTests i j
    2 * ((paritySaturatedComponents T).filter (fun q => (parityComponentVertices T q).card = 1)).card ≤
      (partialReversalShortVertices i j).card := by
  intro T
  let small := (paritySaturatedComponents T).filter (fun q => (parityComponentVertices T q).card = 1)
  let K := Quotient.mk (parityComponents T)
  let D := partialReversalShortVertices i j
  have hpairs (q : small) := partialReversal_singleton_transposition i j
    (Finset.mem_filter.mp q.property).1 (Finset.mem_filter.mp q.property).2 ω hω
  choose a b hab h₁ h₂ hQ using hpairs
  have hEndpoints (q : small) : i (a q) ∈ D ∧ i (b q) ∈ D :=
    partialReversal_smallComponent_shortEndpoints i j ω hω (Finset.mem_filter.mp q.property).1
      (hQ q) (by rw [(Finset.mem_filter.mp q.property).2]; decide)
  have hSame {q r : small} (ha : a q = a r) (hb : b q = b r) : q = r := by
    have hEdge : (⟨(a q, b q), hab q⟩ : LengthTwoEdge m) = ⟨(a r, b r), hab r⟩ :=
      Subtype.ext (Prod.ext ha hb)
    exact Subtype.ext ((hQ q).symm.trans ((congrArg (K ∘ orderedSupport_edges i) hEdge).trans (hQ r)))
  have hNoCross {q r : small} (h : a q = b r) : False := by
    have h' : b q = a r := i.injective ((h₂ q).trans ((congrArg j h).trans (h₁ r).symm))
    exact lt_asymm (hab q) (by rw [h', h]; exact hab r)
  let e : small × Bool → D := fun y =>
    if y.2 then ⟨i (b y.1), (hEndpoints y.1).2⟩ else ⟨i (a y.1), (hEndpoints y.1).1⟩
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

/-- Short components use only short-cycle vertices. Every other component
uses at least three of the remaining overlapping pairs. -/
theorem partialReversal_saturated_card_le_refined {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω) :
    let D := (partialReversalShortVertices i j).card
    let B := (partialReversalOverlap i j).card
    (paritySaturatedComponents (partialReversalTests i j)).card ≤
      D * D / 4 + (B.choose 2 - D.choose 2) / 3 := by
  intro d b
  let T := partialReversalTests i j
  let P := paritySaturatedComponents T
  let V := parityComponentVertices T
  let key := Quotient.mk (parityComponents T)
  let short := lengthTwoPairVariables (partialReversalShortVertices i j)
  let overlap := lengthTwoPairVariables (partialReversalOverlap i j)
  let PS := P.filter fun q => V q ⊆ short
  let PL := P \ PS
  let single := PS.filter fun q => (V q).card = 1
  have hSub : PS ⊆ P := Finset.filter_subset _ _
  have hShortSub : short ⊆ overlap := by
    intro e he
    obtain ⟨hu, hv⟩ := (mem_lengthTwoPairVariables _ e).mp he
    exact (mem_lengthTwoPairVariables _ e).mpr
      ⟨partialReversalShortVertices_subset_overlap i j hu, partialReversalShortVertices_subset_overlap i j hv⟩
  have hPS : ∀ q ∈ PS, V q ⊆ short := fun _ hq => (Finset.mem_filter.mp hq).2
  have hSWeight := componentWeight_le T PS short (fun q => if (V q).card = 1 then 1 else 2) hPS (by
    intro q _
    have hNon : 0 < (V q).card := (parityComponentVertices_nonempty T q).card_pos
    change (if (V q).card = 1 then 1 else 2) ≤ (V q).card
    by_cases h : (V q).card = 1
    · simp [h]
    · simp only [h, ite_false]
      omega)
  have hSBudget : 2 * PS.card ≤ short.card + single.card := by
    have hOne : (∑ q ∈ PS, if (V q).card = 1 then 1 else 0) = single.card := by
      rw [← Finset.sum_filter]
      simp [single]
    have hTwo : (∑ q ∈ PS, if (V q).card = 1 then 1 else 2) +
        (∑ q ∈ PS, if (V q).card = 1 then 1 else 0) = 2 * PS.card := by
      rw [← Finset.sum_add_distrib]
      have h : ∀ q ∈ PS, (if (V q).card = 1 then 1 else 2) + (if (V q).card = 1 then 1 else 0) = 2 := by
        intro q _
        split <;> simp_all
      rw [Finset.sum_congr rfl h]
      simp [Nat.mul_comm]
    rw [hOne] at hTwo
    omega
  have hSingle : 2 * single.card ≤ d := by
    have hIncl : single ⊆ P.filter (fun q => (V q).card = 1) := by
      intro q hq
      obtain ⟨hqS, hOne⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hSub hqS, hOne⟩
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hIncl)).trans
      (partialReversal_singleton_count_short_le i j ω hω)
  have hShortCard : short.card = d.choose 2 := lengthTwoPairVariables_card _
  have hOverlapCard : overlap.card = b.choose 2 := lengthTwoPairVariables_card _
  have hChoose : 2 * d.choose 2 = d * d - d := by
    let A := partialReversalShortVertices i j
    simpa only [d, A, Sym2.card_image_offDiag, Finset.offDiag_card] using Sym2.two_mul_card_image_offDiag A
  have hShort : PS.card ≤ d * d / 4 := by
    have hSquare : d ≤ d * d := Nat.le_mul_self _
    omega
  have hPL : ∀ q ∈ PL, V q ⊆ overlap \ short := by
    intro q hq e he
    have heq : key e = q := (Finset.mem_filter.mp he).2
    obtain ⟨hu, hv⟩ := partialReversal_saturated_mem_overlap i j (Finset.mem_sdiff.mp hq).1 heq
    refine Finset.mem_sdiff.mpr ⟨(mem_lengthTwoPairVariables _ e).mpr
      ⟨(mem_partialReversalOverlap i j _).mpr hu, (mem_partialReversalOverlap i j _).mpr hv⟩, ?_⟩
    intro heS
    apply (Finset.mem_sdiff.mp hq).2
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, ?_⟩
    intro e' he'
    have he'q : key e' = q := (Finset.mem_filter.mp he').2
    exact (mem_lengthTwoPairVariables _ e').mpr
      ((partialReversal_component_shortPair_iff i j (heq.trans he'q.symm)).mp
        ((mem_lengthTwoPairVariables _ e).mp heS))
  have hLWeight := componentWeight_le T PL (overlap \ short) (fun _ => 3) hPL (by
    intro q hq
    by_contra! hSmall
    change (V q).card < 3 at hSmall
    have hSmall' : (V q).card ≤ 2 := by omega
    obtain ⟨e, he⟩ := parityComponentVertices_nonempty T q
    have heq : key e = q := (Finset.mem_filter.mp he).2
    have hEndpoints := partialReversal_smallComponent_shortEndpoints i j ω hω
      (Finset.mem_sdiff.mp hq).1 heq hSmall'
    exact (Finset.mem_sdiff.mp (hPL q hq he)).2 ((mem_lengthTwoPairVariables _ e).mpr hEndpoints))
  have hLong : PL.card ≤ (b.choose 2 - d.choose 2) / 3 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hShortSub, hShortCard, hOverlapCard] at hLWeight
    change PL.card * 3 ≤ b.choose 2 - d.choose 2 at hLWeight
    omega
  have hCount : PL.card + PS.card = P.card := Finset.card_sdiff_add_card_eq_card hSub
  change P.card ≤ _
  omega

/-- Success probability with the short-vertex refinement in the manuscript.
Inconsistent parity systems have success probability zero. -/
theorem partialReversal_prob_le_refined {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    let d := (partialReversalShortVertices i j).card
    let b := (partialReversalOverlap i j).card
    boolProb (LengthTwoEdge n) (fun ω => ∀ x y, (tournamentOfBits n ω).edge (i x) (i y) ↔
      (tournamentOfBits n ω).edge (j y) (j x)) ≤
      (2 : ℝ) ^ (d * d / 4 + (b.choose 2 - d.choose 2) / 3) / (2 : ℝ) ^ m.choose 2 := by
  intro d b
  have hE : Fintype.card (LengthTwoEdge m) = m.choose 2 := by
    simpa [lengthTwoPairVariables] using lengthTwoPairVariables_card (Finset.univ : Finset (Fin m))
  rw [← hE]
  by_cases h : ∃ ω : TournamentBits n, satisfiesParity (partialReversalTests i j) ω
  · obtain ⟨ω, hω⟩ := h
    exact (partialReversal_prob_le_of_saturated i j).trans
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (partialReversal_saturated_card_le_refined i j ω hω)) (by positivity))
  · have hEvent := funext fun ω => propext (partialReversal_iff_satisfiesParity i j ω)
    rw [hEvent]
    have hZero : boolProb (LengthTwoEdge n) (satisfiesParity (partialReversalTests i j)) = 0 := by
      unfold boolProb boolExpect
      simp [not_exists.mp h]
    rw [hZero]
    positivity

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
