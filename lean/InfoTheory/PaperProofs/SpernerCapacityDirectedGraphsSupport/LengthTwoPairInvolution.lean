import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoInvolutionParity
import Mathlib.Order.Prod.Lex.Basic
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAndFullAlphabet

/-! The permutation of unordered tournament edges underlying the involution count. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The canonical strictly ordered representative of an unordered pair. -/
def canonicalEdge {X : Type*} [LinearOrder X] (u v : X) (h : u ≠ v) :
    {p : X × X // p.1 < p.2} :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- An involution on vertices induces an involution on unordered edges. -/
def edgeInvolution {X : Type*} [LinearOrder X] (σ : X → X) (hσ : Function.Involutive σ)
    (p : {p : X × X // p.1 < p.2}) : {p : X × X // p.1 < p.2} :=
  canonicalEdge (σ p.1.1) (σ p.1.2) (fun h => p.2.ne (hσ.injective h))

def edgeReversalSign {X : Type*} [LinearOrder X] (σ : X → X) (p : {p : X × X // p.1 < p.2}) : Bool :=
  decide (σ p.1.1 < σ p.1.2)

theorem edgeInvolution_involutive {X : Type*} [LinearOrder X] (σ : X → X) (hσ : Function.Involutive σ) :
    Function.Involutive (edgeInvolution σ hσ) := by
  intro p
  by_cases h : σ p.1.1 < σ p.1.2
  · simp [edgeInvolution, canonicalEdge, h, hσ p.1.1, hσ p.1.2, p.2]
  · have hn : ¬ p.1.2 < p.1.1 := not_lt.mpr p.2.le
    simp [edgeInvolution, canonicalEdge, h, hσ p.1.1, hσ p.1.2, hn]

theorem edgeReversalSign_invariant {X : Type*} [LinearOrder X] (σ : X → X)
    (hσ : Function.Involutive σ) (p : {p : X × X // p.1 < p.2}) :
    edgeReversalSign σ (edgeInvolution σ hσ p) = edgeReversalSign σ p := by
  by_cases h : σ p.1.1 < σ p.1.2
  · simp [edgeReversalSign, edgeInvolution, canonicalEdge, h, hσ p.1.1, hσ p.1.2, p.2]
  · have hn : ¬ p.1.2 < p.1.1 := not_lt.mpr p.2.le
    simp [edgeReversalSign, edgeInvolution, canonicalEdge, h, hσ p.1.1, hσ p.1.2, hn]

theorem edgeReversalSign_fixed {X : Type*} [LinearOrder X] (σ : X → X) (hσ : Function.Involutive σ)
    (hFixed : ∀ x y, σ x = x → σ y = y → x = y)
    (p : {p : X × X // p.1 < p.2}) (hp : edgeInvolution σ hσ p = p) :
    edgeReversalSign σ p = false := by
  unfold edgeReversalSign
  apply decide_eq_false
  intro h
  have ha : σ p.1.1 = p.1.1 := by
    simpa [edgeInvolution, canonicalEdge, h] using congrArg (fun x => x.1.1) hp
  have hb : σ p.1.2 = p.1.2 := by
    simpa [edgeInvolution, canonicalEdge, h] using congrArg (fun x => x.1.2) hp
  exact p.2.ne (hFixed _ _ ha hb)

/-- For a fixed vertex involution, orienting an edge-representative bit fixes
all orientations in the orbit. The condition is precisely arc reversal. -/
theorem edgeReversal_event {n : ℕ} (σ : Fin n → Fin n) (hσ : Function.Involutive σ)
    (ω : TournamentBits n) :
    (∀ x y, (tournamentOfBits n ω).edge x y ↔ (tournamentOfBits n ω).edge (σ y) (σ x)) ↔
      ∀ p, ω (edgeInvolution σ hσ p) = Bool.xor (ω p) (edgeReversalSign σ p) := by
  let T := tournamentOfBits n ω
  have ht := isTournament_tournamentOfBits n ω
  have hstep (p : {p : Fin n × Fin n // p.1 < p.2}) :
      (T.edge p.1.1 p.1.2 ↔ T.edge (σ p.1.2) (σ p.1.1)) ↔
        ω (edgeInvolution σ hσ p) = Bool.xor (ω p) (edgeReversalSign σ p) := by
    by_cases h : σ p.1.1 < σ p.1.2
    · have h' : ¬ σ p.1.2 < σ p.1.1 := not_lt.mpr h.le
      let q : {p : Fin n × Fin n // p.1 < p.2} := ⟨(σ p.1.1, σ p.1.2), h⟩
      have he : edgeInvolution σ hσ p = q := by simp [edgeInvolution, canonicalEdge, h, q]
      have hsg : edgeReversalSign σ p = true := by simp [edgeReversalSign, h]
      have hL : T.edge p.1.1 p.1.2 ↔ ω p = true := by simp [T, tournamentOfBits, p.2]
      have hR : T.edge (σ p.1.2) (σ p.1.1) ↔ ω q = false := by simp [T, tournamentOfBits, h, h', q]
      rw [he, hsg, hL, hR]
      cases ω p <;> cases ω q <;> decide
    · have h' : σ p.1.2 < σ p.1.1 := lt_of_le_of_ne (not_lt.mp h) (fun he => p.2.ne (hσ.injective he.symm))
      let q : {p : Fin n × Fin n // p.1 < p.2} := ⟨(σ p.1.2, σ p.1.1), h'⟩
      have he : edgeInvolution σ hσ p = q := by simp [edgeInvolution, canonicalEdge, h, q]
      have hsg : edgeReversalSign σ p = false := by simp [edgeReversalSign, h]
      have hL : T.edge p.1.1 p.1.2 ↔ ω p = true := by simp [T, tournamentOfBits, p.2]
      have hR : T.edge (σ p.1.2) (σ p.1.1) ↔ ω q = true := by simp [T, tournamentOfBits, h', q]
      rw [he, hsg, hL, hR]
      cases ω p <;> cases ω q <;> decide
  constructor
  · exact fun h p => (hstep p).mp (h _ _)
  · intro h x y
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (hstep ⟨(x, y), hxy⟩).mpr (h _)
    · exact iff_of_false (T.irrefl _) (T.irrefl _)
    · have hf := (hstep ⟨(y, x), hyx⟩).mpr (h _)
      have hne : x ≠ y := hyx.ne.symm
      have hsne : σ x ≠ σ y := fun e => hne (hσ.injective e)
      constructor
      · intro hxy
        by_contra hs
        have hOpp := (ht.2 _ _ hsne).resolve_right hs
        exact ht.1 _ _ hxy (hf.mpr hOpp)
      · intro hs
        by_contra hxy
        have hOpp := (ht.2 _ _ hne).resolve_left hxy
        exact ht.1 _ _ hs (hf.mp hOpp)

local instance (priority := 2000) edgeLinearOrder {n : ℕ} : LinearOrder {p : Fin n × Fin n // p.1 < p.2} :=
  LinearOrder.lift' (fun p => toLex p.1) (toLex.injective.comp Subtype.val_injective)

/-- The probability of an arc-reversing involution is obtained by counting the
orbits of its induced edge involution. -/
theorem edgeReversal_probability_of_representatives {n : ℕ} (σ : Fin n → Fin n)
    (hσ : Function.Involutive σ) (hFixed : ∀ x y, σ x = x → σ y = y → x = y) :
    boolProb {p : Fin n × Fin n // p.1 < p.2} (fun ω =>
      ∀ x y, (tournamentOfBits n ω).edge x y ↔ (tournamentOfBits n ω).edge (σ y) (σ x)) =
      (2 : ℝ) ^ Nat.card {p // @LE.le _ (edgeLinearOrder (n := n)).toLE p (edgeInvolution σ hσ p)} /
        (2 : ℝ) ^ Nat.card {p : Fin n × Fin n // p.1 < p.2} := by
  have hEq := funext fun ω => propext (edgeReversal_event σ hσ ω)
  rw [hEq]
  simpa only [← Nat.card_eq_fintype_card] using
    (involutionParity_pow_probability (edgeInvolution σ hσ) (edgeInvolution_involutive σ hσ)
      (edgeReversalSign σ) (edgeReversalSign_invariant σ hσ) (edgeReversalSign_fixed σ hσ hFixed))

private theorem edgeInvolution_fixed_iff {X : Type*} [LinearOrder X] (σ : X → X)
    (hσ : Function.Involutive σ) (hFixed : ∀ x y, σ x = x → σ y = y → x = y)
    (p : {p : X × X // p.1 < p.2}) : edgeInvolution σ hσ p = p ↔ σ p.1.1 = p.1.2 := by
  constructor
  · intro hp
    have hs := edgeReversalSign_fixed σ hσ hFixed p hp
    have hn : ¬ σ p.1.1 < σ p.1.2 := of_decide_eq_false hs
    simpa [edgeInvolution, canonicalEdge, hn] using congrArg (fun x => x.1.2) hp
  · intro hp
    have h2 : σ p.1.2 = p.1.1 := by rw [← hp, hσ p.1.1]
    have hn : ¬ p.1.2 < p.1.1 := not_lt.mpr p.2.le
    apply Subtype.ext
    simp [edgeInvolution, canonicalEdge, hn, hp, h2]

private theorem fixed_edge_count {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (hσ : Function.Involutive σ)
    (hFixed : ∀ x y, σ x = x → σ y = y → x = y) :
    Fintype.card {p // edgeInvolution σ hσ p = p} = Fintype.card X / 2 := by
  let lo := {x : X // x < σ x}
  let fp := {p // edgeInvolution σ hσ p = p}
  let vfp := {x : X // σ x = x}
  let e : fp ≃ lo :=
    { toFun := fun p => ⟨p.1.1.1, by rw [(edgeInvolution_fixed_iff σ hσ hFixed p.1).mp p.2]; exact p.1.2⟩
      invFun := fun x => ⟨⟨(x.1, σ x.1), x.2⟩, (edgeInvolution_fixed_iff σ hσ hFixed _).mpr rfl⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl ((edgeInvolution_fixed_iff σ hσ hFixed p.1).mp p.2)))
      right_inv := fun _ => rfl }
  have hC := Fintype.card_congr e
  have hV : Fintype.card vfp ≤ 1 := by
    exact Fintype.card_le_one_iff.mpr (fun x y => Subtype.ext (hFixed _ _ x.2 y.2))
  have hDecomp := (involution_rep_card σ hσ).2
  change Fintype.card X = 2 * Fintype.card lo + Fintype.card vfp at hDecomp
  change Fintype.card fp = Fintype.card X / 2
  omega

private theorem unorderedEdge_count (X : Type*) [Fintype X] [LinearOrder X] :
    Fintype.card {p : X × X // p.1 < p.2} = (Fintype.card X).choose 2 := by
  have hbij : Fintype.card {p : X × X // p.1 < p.2} =
      ((Finset.univ : Finset X).powersetCard 2).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ => {p.1.1, p.1.2}) ?_ ?_ ?_
    · intro p _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩
    · intro p hp q hq heq
      have h1 : p.1.1 ∈ (insert q.1.1 {q.1.2} : Finset X) :=
        heq ▸ Finset.mem_insert_self _ _
      have h2 : p.1.2 ∈ (insert q.1.1 {q.1.2} : Finset X) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (p.2.ne (h1.trans h2.symm)).elim
      · exact Subtype.ext (Prod.ext h1 h2)
      · have h := p.2
        rw [h1, h2] at h
        exact (lt_asymm h q.2).elim
      · exact (p.2.ne (h1.trans h2.symm)).elim
    · intro s hs
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨⟨(x, y), h⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(y, x), h⟩, Finset.mem_univ _, by simp [Finset.pair_comm]⟩
  rwa [Finset.card_powersetCard, Finset.card_univ] at hbij

private theorem lengthTwoR_eq_half_gap (n : ℕ) :
    2 * lengthTwoR n + n / 2 = n.choose 2 := by
  unfold lengthTwoR
  rw [Nat.choose_two_right]
  by_cases hn : n = 0
  · simp [hn]
  rcases Nat.even_or_odd n with ⟨r, h⟩ | ⟨r, h⟩
  · have hr : 1 ≤ r := by omega
    have hR : (n - 1) * (n - 1) = 4 * (r * (r - 1)) + 1 := by
      have hr' : r - 1 + 1 = r := by omega
      have hn' : n - 1 + 1 = n := by omega
      nlinarith
    have hE : n * (n - 1) = 2 * (r * (2 * r - 1)) := by
      have hn' : n - 1 = 2 * r - 1 := by omega
      have hn'' : n = 2 * r := by omega
      rw [hn', hn'']
      ring
    rw [hR, hE]
    have hj : n / 2 = r := by omega
    have h1 : (4 * (r * (r - 1)) + 1) / 4 = r * (r - 1) := by omega
    have h2 : (2 * (r * (2 * r - 1))) / 2 = r * (2 * r - 1) := by omega
    rw [hj, h1, h2]
    have hdiff : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
    rw [hdiff]
    ring
  · have hR : (n - 1) * (n - 1) = 4 * (r * r) := by
      have hn' : n - 1 = 2 * r := by omega
      rw [hn']
      ring
    have hE : n * (n - 1) = 2 * (r * (2 * r + 1)) := by
      have hn' : n - 1 = 2 * r := by omega
      rw [hn', h]
      ring
    rw [hR, hE]
    have hj : n / 2 = r := by omega
    have h1 : (4 * (r * r)) / 4 = r * r := by omega
    have h2 : (2 * (r * (2 * r + 1))) / 2 = r * (2 * r + 1) := by omega
    rw [hj, h1, h2]
    ring

/-- A fixed-point-sparse involution induces exactly `R(m)` nontrivial edge
orbits on a linearly ordered set of `m` vertices. -/
theorem edgeInvolution_strict_representative_count {X : Type*} [Fintype X] [LinearOrder X]
    [edgeOrder : LinearOrder {p : X × X // p.1 < p.2}]
    (σ : X → X) (hσ : Function.Involutive σ) (hFixed : ∀ x y, σ x = x → σ y = y → x = y) :
    Fintype.card {p // @LT.lt _ edgeOrder.toLT p (edgeInvolution σ hσ p)} = lengthTwoR (Fintype.card X) := by
  have hCard := (@involution_rep_card _ _ edgeOrder (edgeInvolution σ hσ) (edgeInvolution_involutive σ hσ)).2
  have hEdges := unorderedEdge_count X
  have hFixedEdges := fixed_edge_count σ hσ hFixed
  have hGap := lengthTwoR_eq_half_gap (Fintype.card X)
  simp only [← Nat.card_eq_fintype_card] at hCard hEdges hFixedEdges hGap ⊢
  rw [hEdges, hFixedEdges] at hCard
  have hDouble :
      2 * Nat.card {p // @LT.lt _ edgeOrder.toLT p (edgeInvolution σ hσ p)} + Nat.card X / 2 =
        (Nat.card X).choose 2 :=
    hCard.symm
  have he := hDouble.trans hGap.symm
  omega

/-- An involution on `n` vertices with at most one fixed point reverses the random
orientation with probability exactly `2^(-⌊(n-1)²/4⌋)`. -/
theorem edgeReversal_probability_exact {n : ℕ} (σ : Fin n → Fin n)
    (hσ : Function.Involutive σ) (hFixed : ∀ x y, σ x = x → σ y = y → x = y) :
    boolProb {p : Fin n × Fin n // p.1 < p.2} (fun ω =>
      ∀ x y, (tournamentOfBits n ω).edge x y ↔ (tournamentOfBits n ω).edge (σ y) (σ x)) =
      (2 : ℝ) ^ (-(lengthTwoR n : ℤ)) := by
  obtain ⟨hReps, hCard⟩ :=
    involution_rep_card (edgeInvolution σ hσ) (edgeInvolution_involutive σ hσ)
  have he := unorderedEdge_count (Fin n)
  have hFixedEdges := fixed_edge_count σ hσ hFixed
  rw [Fintype.card_fin] at he hFixedEdges
  simp only [← Nat.card_eq_fintype_card] at he hFixedEdges hReps hCard
  rw [he, hFixedEdges] at hCard
  have hGap := lengthTwoR_eq_half_gap n
  have hRank : Nat.card {p // @LT.lt _ (edgeLinearOrder (n := n)).toLT p
      (edgeInvolution σ hσ p)} = lengthTwoR n := by omega
  rw [hRank, hFixedEdges] at hReps
  rw [edgeReversal_probability_of_representatives σ hσ hFixed, hReps, he, ← hGap]
  rw [show 2 * lengthTwoR n + n / 2 = (lengthTwoR n + n / 2) + lengthTwoR n by omega,
    pow_add (2 : ℝ) (lengthTwoR n + n / 2) (lengthTwoR n), zpow_neg, zpow_natCast,
    div_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ (lengthTwoR n + n / 2) ≠ 0) _] <;> simp [one_div]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
