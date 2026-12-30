import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialSplitEncoding
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialSupportCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoShortSupportRatio

/-! Count the partial reversals with a fixed overlap and short-cycle size. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

abbrev LengthTwoConsistentPartialFiber (n m b d : ℕ) :=
  {a : LengthTwoPartialCandidate n m // (a.1.val ∩ a.2.1.val).card = b ∧
    (lengthTwoPartialShortSet a).card = d ∧ ∃ ω, lengthTwoPartialEvent a ω}

private abbrev LengthTwoResidualFiber (n t h : ℕ) :=
  {a : LengthTwoPartialCandidate n t // (a.2.1.val ∩ a.1.val).card = h}

private def lengthTwoPartialFiberEncode {n m b d : ℕ} (a : LengthTwoConsistentPartialFiber n m b d) :
    lengthTwoCandidates n d × LengthTwoResidualFiber n (m - d) (b - d) :=
  let hD := a.property.2.1
  let hRev := Classical.choose_spec a.property.2.2
  (lengthTwoPartialShortCandidate a.val _ hRev hD,
    ⟨lengthTwoPartialResidualCandidate a.val hD,
      (lengthTwoPartialResidualCandidate_overlap a.val hD).trans (by rw [a.property.1])⟩)

private theorem lengthTwoPartialFiberEncode_injective {n m b d : ℕ} :
    Function.Injective (lengthTwoPartialFiberEncode (n := n) (m := m) (b := b) (d := d)) := by
  intro a c h
  let D := lengthTwoPartialShortSet a.val
  let E := lengthTwoPartialShortSet c.val
  let L := lengthTwoPartialResidualCandidate a.val a.property.2.1
  let M := lengthTwoPartialResidualCandidate c.val c.property.2.1
  have hD : D = E := congrArg (fun p => p.1.val.1.val) h
  have hL : L = M := congrArg (fun p => p.2.val) h
  have hσ : lengthTwoPartialShortPerm a.val a.property.2.1 = lengthTwoPartialShortPerm c.val c.property.2.1 :=
    congrArg (fun p => p.1.val.2) h
  have hSub (x : LengthTwoConsistentPartialFiber n m b d) :
      lengthTwoPartialShortSet x.val ⊆ x.val.1.val ∩ x.val.2.1.val := by
    rw [← lengthTwoPartialOverlap_eq]
    exact partialReversalShortVertices_subset_overlap _ _
  have hA : a.val.1.val = c.val.1.val := by
    have h₁ := Finset.sdiff_union_of_subset ((hSub a).trans Finset.inter_subset_left)
    have h₂ := Finset.sdiff_union_of_subset ((hSub c).trans Finset.inter_subset_left)
    change L.1.val ∪ D = a.val.1.val at h₁
    change M.1.val ∪ E = c.val.1.val at h₂
    calc
      _ = L.1.val ∪ D := h₁.symm
      _ = M.1.val ∪ E := by rw [hL, hD]
      _ = _ := h₂
  have hB : a.val.2.1.val = c.val.2.1.val := by
    have h₁ := Finset.sdiff_union_of_subset ((hSub a).trans Finset.inter_subset_right)
    have h₂ := Finset.sdiff_union_of_subset ((hSub c).trans Finset.inter_subset_right)
    change L.2.1.val ∪ D = a.val.2.1.val at h₁
    change M.2.1.val ∪ E = c.val.2.1.val at h₂
    calc
      _ = L.2.1.val ∪ D := h₁.symm
      _ = M.2.1.val ∪ E := by rw [hL, hD]
      _ = _ := h₂
  apply Subtype.ext
  refine lengthTwoPartialCandidate_ext (Subtype.ext hA) (Subtype.ext hB) ?_
  intro u hu
  by_cases hShort : u ∈ D
  · let e := D.orderEmbOfFin a.property.2.1
    let f := E.orderEmbOfFin c.property.2.1
    have hIso : e = f := by dsimp only [e, f]; congr 1
    have hRange : u ∈ Set.range e := by
      unfold e
      rw [Finset.range_orderEmbOfFin]
      exact hShort
    obtain ⟨x, rfl⟩ := hRange
    have h₁ := lengthTwoPartialShortPerm_action a.val a.property.2.1 x
    have h₂ := lengthTwoPartialShortPerm_action c.val c.property.2.1 x
    change e (lengthTwoPartialShortPerm a.val a.property.2.1 x) = lengthTwoPartialAction a.val (e x) at h₁
    change f (lengthTwoPartialShortPerm c.val c.property.2.1 x) = lengthTwoPartialAction c.val (f x) at h₂
    rw [hIso, hσ] at h₁
    rw [hIso]
    exact h₁.symm.trans h₂
  · have hLeft : u ∈ a.val.1.val \ D := Finset.mem_sdiff.mpr ⟨hu, hShort⟩
    have hRight : u ∈ c.val.1.val \ E := by rwa [← hA, ← hD]
    have h₁ := lengthTwoPartialResidualCandidate_action a.val a.property.2.1 u hLeft
    have h₂ := lengthTwoPartialResidualCandidate_action c.val c.property.2.1 u hRight
    change lengthTwoPartialAction L u = lengthTwoPartialAction a.val u at h₁
    change lengthTwoPartialAction M u = lengthTwoPartialAction c.val u at h₂
    rw [hL] at h₁
    exact h₁.symm.trans h₂

/-- The high-short-cycle candidates are bounded by the product of the
short-support count and the residual overlap count. -/
theorem lengthTwoConsistentPartialFiber_card_le (n m b d : ℕ) :
    Fintype.card (LengthTwoConsistentPartialFiber n m b d) ≤
      (lengthTwoCandidates n d).card * Fintype.card (LengthTwoResidualFiber n (m - d) (b - d)) := by
  simpa only [Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_le_of_injective (lengthTwoPartialFiberEncode (n := n) (m := m) (b := b) (d := d))
      lengthTwoPartialFiberEncode_injective

/-- Each short-cycle fiber is bounded by the full involution count times
the cost of choosing its residual supports and bijection. -/
theorem lengthTwoConsistentPartialFiber_card_le_powers {n m b d : ℕ}
    (hm : 1 ≤ m) (hdb : d ≤ b) (hbm : b ≤ m) (hn : 2 * m ≤ n) :
    let t := m - d
    let u := m - b
    (Fintype.card (LengthTwoConsistentPartialFiber n m b d) : ℝ) ≤
      ((lengthTwoCandidates n m).card : ℝ) * (n : ℝ) ^ u * (4 * (m : ℝ) ^ 3) ^ t := by
  intro t u
  let h := b - d
  let Nd : ℝ := (lengthTwoCandidates n d).card
  let Nm : ℝ := (lengthTwoCandidates n m).card
  let K := Fintype.card (LengthTwoResidualFiber n t h)
  have hht : h ≤ t := Nat.sub_le_sub_right hbm _
  have hExp : 2 * t - h = t + u := by unfold t u h; omega
  have hResidual : K ≤ n ^ (t + u) * m ^ (2 * t) := by
    have hRaw := lengthTwoPartialCandidate_overlap_card_le_powers (n := n) (m := t) (b := h) hht
    change K * t.factorial ≤ _ at hRaw
    rw [hExp] at hRaw
    have hFact : 1 ≤ t.factorial := t.factorial_pos
    have hK : K ≤ K * t.factorial := by
      calc
        K = K * 1 := (Nat.mul_one K).symm
        _ ≤ K * t.factorial := Nat.mul_le_mul_left K hFact
    exact (hK.trans hRaw).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.sub_le m d) _).trans (Nat.pow_le_pow_right hm (Nat.mul_le_mul_left 2 hht))))
  have hNd : Nd * (n : ℝ) ^ t ≤ Nm * (4 * (m : ℝ)) ^ t := by
    calc
      _ = (Nd * ((n : ℝ) / 2) ^ t) * (2 : ℝ) ^ t := by
        rw [mul_assoc, ← mul_pow]
        ring_nf
      _ ≤ (Nm * (2 * (m : ℝ)) ^ t) * (2 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right (lengthTwoCandidates_short_support_ratio hm (hdb.trans hbm) hn) (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; ring_nf
  have hCount : (Fintype.card (LengthTwoConsistentPartialFiber n m b d) : ℝ) ≤ Nd * (K : ℝ) := by
    dsimp only [Nd, K, t, h]
    exact_mod_cast lengthTwoConsistentPartialFiber_card_le n m b d
  calc
    _ ≤ Nd * (K : ℝ) := hCount
    _ ≤ Nd * ((n : ℝ) ^ (t + u) * (m : ℝ) ^ (2 * t)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hResidual) (by unfold Nd; positivity)
    _ = (Nd * (n : ℝ) ^ t) * ((n : ℝ) ^ u * ((m : ℝ) ^ 2) ^ t) := by rw [pow_add, pow_mul]; ring
    _ ≤ (Nm * (4 * (m : ℝ)) ^ t) * ((n : ℝ) ^ u * ((m : ℝ) ^ 2) ^ t) :=
      mul_le_mul_of_nonneg_right hNd (by positivity)
    _ = _ := by
      calc
        _ = Nm * (n : ℝ) ^ u * ((4 * (m : ℝ)) ^ t * ((m : ℝ) ^ 2) ^ t) := by ring
        _ = _ := by
          change _ = Nm * (n : ℝ) ^ u * (4 * (m : ℝ) ^ 3) ^ t
          rw [← mul_pow]
          ring_nf

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
