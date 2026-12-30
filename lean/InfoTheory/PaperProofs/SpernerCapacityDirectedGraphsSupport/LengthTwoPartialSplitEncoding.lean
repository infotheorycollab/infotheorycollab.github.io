import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialReversalEvent
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialCycleDecomposition

/-! Encode the actual short and residual parts of a partial reversal. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

abbrev lengthTwoPartialAction {n m : ℕ} (a : LengthTwoPartialCandidate n m) : Fin n → Fin n :=
  partialReversalAction (lengthTwoPartialDomain a) (lengthTwoPartialImage a)

/-- The two supports and the action on the domain determine the candidate. -/
theorem lengthTwoPartialCandidate_ext {n m : ℕ} {a b : LengthTwoPartialCandidate n m}
    (hA : a.1 = b.1) (hB : a.2.1 = b.2.1)
    (h : ∀ u ∈ a.1.val, lengthTwoPartialAction a u = lengthTwoPartialAction b u) : a = b := by
  refine Prod.ext hA (Prod.ext hB ?_)
  apply Equiv.ext
  intro x
  let i := lengthTwoPartialDomain a
  have hDomain : i = lengthTwoPartialDomain b := congrArg lengthTwoSupportEmbedding hA
  have hMem : i x ∈ a.1.val := by
    have h' : i x ∈ Set.range (lengthTwoPartialDomain a) := ⟨x, rfl⟩
    rwa [lengthTwoPartialDomain_range] at h'
  have hEq := h (i x) hMem
  change partialReversalAction (lengthTwoPartialDomain a) (lengthTwoPartialImage a) (i x) =
    partialReversalAction (lengthTwoPartialDomain b) (lengthTwoPartialImage b) (i x) at hEq
  rw [partialReversalAction_apply] at hEq
  rw [show i x = lengthTwoPartialDomain b x from congrArg (fun k : Fin m ↪o Fin n => k x) hDomain,
    partialReversalAction_apply] at hEq
  change lengthTwoSupportEmbedding a.2.1 (a.2.2 x) = lengthTwoSupportEmbedding b.2.1 (b.2.2 x) at hEq
  rw [hB] at hEq
  exact (lengthTwoSupportEmbedding b.2.1).injective hEq

/-- Conjugate the short-cycle involution by the increasing enumeration of
its support. -/
def lengthTwoPartialShortPerm {n m : ℕ} (a : LengthTwoPartialCandidate n m)
    {d : ℕ} (hD : (lengthTwoPartialShortSet a).card = d) : Equiv.Perm (Fin d) :=
  let e := (lengthTwoPartialShortSet a).orderIsoOfFin hD
  e.toEquiv.symm.permCongr (partialReversalShortInvolution (lengthTwoPartialDomain a) (lengthTwoPartialImage a))

theorem lengthTwoPartialShortPerm_action {n m d : ℕ} (a : LengthTwoPartialCandidate n m)
    (hD : (lengthTwoPartialShortSet a).card = d) (x : Fin d) :
    let e := (lengthTwoPartialShortSet a).orderIsoOfFin hD
    (e (lengthTwoPartialShortPerm a hD x)).val = lengthTwoPartialAction a (e x).val := by
  intro e
  simp [e, lengthTwoPartialShortPerm, Equiv.permCongr_apply, partialReversalShortInvolution]; rfl

private theorem lengthTwoPartialDomain_finset {n m : ℕ} (a : LengthTwoPartialCandidate n m) :
    (Finset.univ.image (lengthTwoPartialDomain a)) = a.1.val := by
  ext u
  have h : u ∈ Set.range (lengthTwoPartialDomain a) ↔ u ∈ a.1.val := by rw [lengthTwoPartialDomain_range]; rfl
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using h

private theorem lengthTwoPartialImage_finset {n m : ℕ} (a : LengthTwoPartialCandidate n m) :
    (Finset.univ.image (lengthTwoPartialImage a)) = a.2.1.val := by
  ext u
  have h : u ∈ Set.range (lengthTwoPartialImage a) ↔ u ∈ a.2.1.val := by rw [lengthTwoPartialImage_range]; rfl
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using h

theorem lengthTwoPartialResidual_sizes {n m : ℕ} (a : LengthTwoPartialCandidate n m) :
    let A := a.1.val
    let B := a.2.1.val
    let D := lengthTwoPartialShortSet a
    (A \ D).card = m - D.card ∧ (B \ D).card = m - D.card ∧
      ((A \ D) ∩ (B \ D)).card = (A ∩ B).card - D.card := by
  simpa only [lengthTwoPartialDomain_finset, lengthTwoPartialImage_finset] using
    partialReversalResidual_sizes (lengthTwoPartialDomain a) (lengthTwoPartialImage a)

/-- The residual action in the increasing labels of the remaining supports. -/
def lengthTwoPartialResidualPerm {n m : ℕ} (a : LengthTwoPartialCandidate n m) {d : ℕ}
    (hD : (lengthTwoPartialShortSet a).card = d) : Equiv.Perm (Fin (m - d)) :=
  let i := lengthTwoPartialDomain a
  let j := lengthTwoPartialImage a
  let D := lengthTwoPartialShortSet a
  let A := (Finset.univ.image i) \ D
  let B := (Finset.univ.image j) \ D
  let hSize := partialReversalResidual_sizes i j
  let e := A.orderIsoOfFin (hSize.1.trans (by rw [hD]))
  let f := B.orderIsoOfFin (hSize.2.1.trans (by rw [hD]))
  (e.toEquiv.trans (partialReversalResidualEquiv i j)).trans f.toEquiv.symm

/-- The short restriction has exactly the fixed-point rule used to count
candidate involutions, including at odd support size. -/
theorem lengthTwoPartialShortPerm_mem {n m d : ℕ} (a : LengthTwoPartialCandidate n m)
    (ω : TournamentBits n) (hRev : lengthTwoPartialEvent a ω)
    (hD : (lengthTwoPartialShortSet a).card = d) :
    lengthTwoPartialShortPerm a hD ∈ lengthTwoInvolutionCandidates (Fin d) d := by
  let i := lengthTwoPartialDomain a
  let j := lengthTwoPartialImage a
  let D := lengthTwoPartialShortSet a
  let e := D.orderIsoOfFin hD
  let σ := lengthTwoPartialShortPerm a hD
  have hParity : satisfiesParity (partialReversalTests i j) ω :=
    (partialReversal_iff_satisfiesParity i j ω).mp hRev
  have hApply (x : Fin d) : (e (σ x)).val = lengthTwoPartialAction a (e x).val :=
    lengthTwoPartialShortPerm_action a hD x
  have hInvol : Function.Involutive σ := by
    intro x
    apply e.injective
    apply Subtype.ext
    rw [hApply (σ x), hApply x]
    exact ((mem_partialReversalShortVertices i j (e x)).mp (e x).property).2.2
  have hFixed (x y : Fin d) (hx : σ x = x) (hy : σ y = y) : x = y := by
    have hx' := hApply x
    have hy' := hApply y
    rw [hx] at hx'
    rw [hy] at hy'
    exact e.injective (Subtype.ext (partialReversalShortVertices_fixed_unique i j ω hParity
      (e x).property (e y).property hx'.symm hy'.symm))
  exact lengthTwoInvolutionCandidate_of_properties (Fintype.card_fin d) σ hInvol hFixed

/-- The support and the restriction of a consistent partial reversal
encode a candidate involution. -/
def lengthTwoPartialShortCandidate {n m d : ℕ} (a : LengthTwoPartialCandidate n m)
    (ω : TournamentBits n) (hRev : lengthTwoPartialEvent a ω)
    (hD : (lengthTwoPartialShortSet a).card = d) : lengthTwoCandidates n d := by
  let S : lengthTwoSupports n d := ⟨lengthTwoPartialShortSet a, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, hD⟩⟩
  exact ⟨(S, lengthTwoPartialShortPerm a hD), Finset.mem_product.mpr
    ⟨Finset.mem_attach _ S, lengthTwoPartialShortPerm_mem a ω hRev hD⟩⟩

/-- The residual partial candidate retains exactly the two leftover supports. -/
def lengthTwoPartialResidualCandidate {n m d : ℕ} (a : LengthTwoPartialCandidate n m)
    (hD : (lengthTwoPartialShortSet a).card = d) : LengthTwoPartialCandidate n (m - d) :=
  let D := lengthTwoPartialShortSet a
  let hSize := lengthTwoPartialResidual_sizes a
  (⟨a.1.val \ D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSize.1.trans (by rw [hD])⟩⟩,
    ⟨a.2.1.val \ D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSize.2.1.trans (by rw [hD])⟩⟩,
    lengthTwoPartialResidualPerm a hD)

/-- The residual candidate's overlap subtracts the short-set size. -/
theorem lengthTwoPartialResidualCandidate_overlap {n m d : ℕ} (a : LengthTwoPartialCandidate n m)
    (hD : (lengthTwoPartialShortSet a).card = d) :
    let b := lengthTwoPartialResidualCandidate a hD
    (b.2.1.val ∩ b.1.val).card = (a.1.val ∩ a.2.1.val).card - d := by
  intro b
  change ((a.2.1.val \ lengthTwoPartialShortSet a) ∩ (a.1.val \ lengthTwoPartialShortSet a)).card = _
  rw [Finset.inter_comm, (lengthTwoPartialResidual_sizes a).2.2, hD]

/-- The residual action agrees with the original action on its remaining domain. -/
theorem lengthTwoPartialResidualCandidate_action {n m d : ℕ} (a : LengthTwoPartialCandidate n m)
    (hD : (lengthTwoPartialShortSet a).card = d) (u : Fin n)
    (hu : u ∈ a.1.val \ lengthTwoPartialShortSet a) :
    lengthTwoPartialAction (lengthTwoPartialResidualCandidate a hD) u = lengthTwoPartialAction a u := by
  let i := lengthTwoPartialDomain a
  let j := lengthTwoPartialImage a
  let D := lengthTwoPartialShortSet a
  let A := (Finset.univ.image i) \ D
  let B := (Finset.univ.image j) \ D
  let hSize := partialReversalResidual_sizes i j
  let e := A.orderIsoOfFin (hSize.1.trans (by rw [hD]))
  let f := B.orderIsoOfFin (hSize.2.1.trans (by rw [hD]))
  let z := lengthTwoPartialResidualCandidate a hD
  have hA : A = z.1.val := by change (Finset.univ.image i) \ D = a.1.val \ D; rw [lengthTwoPartialDomain_finset]
  have hB : B = z.2.1.val := by change (Finset.univ.image j) \ D = a.2.1.val \ D; rw [lengthTwoPartialImage_finset]
  have he : A.orderEmbOfFin (hSize.1.trans (by rw [hD])) = lengthTwoPartialDomain z := by
    unfold lengthTwoPartialDomain lengthTwoSupportEmbedding
    congr 1
  have hf : B.orderEmbOfFin (hSize.2.1.trans (by rw [hD])) = lengthTwoSupportEmbedding z.2.1 := by
    unfold lengthTwoSupportEmbedding
    congr 1
  have hU : u ∈ A := hA.symm ▸ hu
  obtain ⟨x, hx⟩ := e.surjective ⟨u, hU⟩
  have hPoint : lengthTwoPartialDomain z x = u := by
    rw [← he]
    exact congrArg Subtype.val hx
  rw [← hPoint]
  change partialReversalAction (lengthTwoPartialDomain z) (lengthTwoPartialImage z) (lengthTwoPartialDomain z x) =
    lengthTwoPartialAction a (lengthTwoPartialDomain z x)
  rw [partialReversalAction_apply]
  change lengthTwoSupportEmbedding z.2.1 (z.2.2 x) = lengthTwoPartialAction a (lengthTwoPartialDomain z x)
  rw [← he, ← hf]
  change (f (z.2.2 x)).val = lengthTwoPartialAction a (e x).val
  change (f (f.symm (partialReversalResidualEquiv i j (e x)))).val = _
  rw [OrderIso.apply_symm_apply]; rfl

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
