import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryCodecWork
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBitBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMass

/-! # The physically counted source length bounds every input rational and entropy precision -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open scoped BigOperators

private theorem encodedWord_le (qs : List ℚ) {q : ℚ} (hq : q ∈ qs) :
    (encodeRational q).length ≤ (qs.flatMap encodeRational).length := by
  induction qs with
  | nil => simp at hq
  | cons r rest ih =>
    rcases List.mem_cons.mp hq with equality | tail
    · subst r
      simp
    · have h := ih tail
      simp only [List.flatMap_cons, List.length_append]
      omega

private theorem fieldCount_le (qs : List ℚ) : qs.length ≤ (qs.flatMap encodeRational).length := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encodeRational_length]
    omega

private theorem wordHeight {q : ℚ} {L : ℕ} (h : (encodeRational q).length ≤ L) : BernsteinRatHeight q L := by
  rw [encodeRational_length] at h
  have hp : Nat.clog 2 (q.num.natAbs + 1) ≤ L := by omega
  have hd : Nat.clog 2 (q.den + 1) ≤ L := by omega
  exact ⟨(Nat.le_succ _).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hp),
    (Nat.le_succ _).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hd)⟩

namespace RationalTwoWayInput

/-- Every original rational field, including the requested tolerance, has
height bounded by the full length that the source tape preamble counts. -/
theorem inputPayloadHeight (I : RationalTwoWayInput) {q : ℚ} (hq : q ∈ ArithmeticWork.sourcePayload I) :
    BernsteinRatHeight q I.binaryEncoding.length := by
  apply wordHeight
  rw [ArithmeticWork.binaryEncoding_fields]
  have h := encodedWord_le _ hq
  simp only [List.length_append]
  omega

theorem alphabetProductHeight (I : RationalTwoWayInput) :
    BernsteinRatHeight ((I.k * I.l : ℕ) : ℚ) I.binaryEncoding.length := by
  have h := fieldCount_le (ArithmeticWork.sourcePayload I)
  rw [ArithmeticWork.sourcePayload_length] at h
  have hL : I.k * I.l ≤ I.binaryEncoding.length := by
    rw [ArithmeticWork.binaryEncoding_fields]
    simp only [List.length_append]
    omega
  exact BernsteinRatHeight.natCast (hL.trans Nat.lt_two_pow_self.le)

theorem toleranceHeight (I : RationalTwoWayInput) : BernsteinRatHeight I.tolerance I.binaryEncoding.length :=
  I.inputPayloadHeight (by simp [ArithmeticWork.sourcePayload])

/-- The exact precision selector for the cut-set entropy uses no more than
five extra positions beyond the original encoded bit length. -/
theorem cutSetPrecision_le (I : RationalTwoWayInput) (hγ : 0 < I.tolerance) :
    binaryPrecision (I.tolerance / 32) ≤ I.binaryEncoding.length + 5 := by
  have h32 : BernsteinRatHeight (32 : ℚ) 5 := by simpa using BernsteinRatHeight.natCast (n := 32) (B := 5) (by decide)
  exact binaryPrecision_bound (by positivity : 0 < I.tolerance / 32) (I.toleranceHeight.div h32).2

theorem pHeight (I : RationalTwoWayInput) (z : Fin I.k × Fin I.l) :
    BernsteinRatHeight (I.p z) I.binaryEncoding.length := by
  have h : I.p z ∈ List.ofFn (I.p ∘ finProdFinEquiv.symm) :=
    List.mem_ofFn.mpr ⟨finProdFinEquiv z, by simp⟩
  exact I.inputPayloadHeight (by simp [ArithmeticWork.sourcePayload, h])

/-- The width used for each normalized joint or marginal log. The factor bounds
both alphabet side lengths and the final normalization by the alphabet product. -/
def cutSetWordHeight (I : RationalTwoWayInput) : ℕ :=
  (I.k * I.l + 2) * (I.binaryEncoding.length + 1) + 8

theorem cutSetTerms_le (I : RationalTwoWayInput) (hγ : 0 < I.tolerance) :
    binaryPrecision (I.tolerance / 32) + 2 ≤ I.cutSetWordHeight := by
  have h₁ := I.cutSetPrecision_le hγ
  have h₂ : I.binaryEncoding.length + 1 ≤ (I.k * I.l + 2) * (I.binaryEncoding.length + 1) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (I.binaryEncoding.length + 1) (show 1 ≤ I.k * I.l + 2 by omega)
  unfold cutSetWordHeight
  omega

/-- A single physically computed width bound is admissible for every mass in
the cut-set entropy enclosure. -/
theorem cutSetMassHeight (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    let w := uniformRationalJoint I.p
    (∀ x y, BernsteinRatHeight (w x y) I.cutSetWordHeight) ∧
      (∀ x, BernsteinRatHeight (rationalRow w x) I.cutSetWordHeight) ∧
      (∀ y, BernsteinRatHeight (rationalCol w y) I.cutSetWordHeight) := by
  let L := I.binaryEncoding.length
  let K := I.k * I.l
  have hScale : BernsteinRatHeight ((I.k : ℚ) * (I.l : ℚ)) L := by
    simpa only [Nat.cast_mul] using I.alphabetProductHeight
  have hk' : I.k ≤ K := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left I.k (Nat.succ_le_of_lt hl)
  have hl' : I.l ≤ K := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right I.l (Nat.succ_le_of_lt hk)
  have hLin (m : ℕ) (hm : m ≤ K + 1) : m * (L + 1) + L ≤ I.cutSetWordHeight := by
    have h := Nat.mul_le_mul_right (L + 1) hm
    change m * (L + 1) + L ≤ (K + 2) * (L + 1) + 8
    rw [show K + 2 = (K + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hJ (x : Fin I.k) (y : Fin I.l) : BernsteinRatHeight (uniformRationalJoint I.p x y) I.cutSetWordHeight := by
    have h : BernsteinRatHeight (uniformRationalJoint I.p x y) (L + L) := by
      simpa only [uniformRationalJoint, Fintype.card_fin] using (I.pHeight (x, y)).div hScale
    have hL := hLin 1 (Nat.succ_le_succ (Nat.zero_le K))
    simp only [Nat.one_mul] at hL
    exact h.mono (show L + L ≤ I.cutSetWordHeight by omega)
  have hR (x : Fin I.k) : BernsteinRatHeight (rationalRow (uniformRationalJoint I.p) x) I.cutSetWordHeight := by
    rw [ReducerMass.normalizedRows]
    have hSum := BernsteinRatHeight.sum (Finset.univ : Finset (Fin I.l)) (fun y => I.p (x, y))
      (fun y _ => I.pHeight (x, y))
    simp only [Finset.card_univ, Fintype.card_fin] at hSum
    exact (hSum.div hScale).mono (hLin I.l (hl'.trans (Nat.le_succ K)))
  have hC (y : Fin I.l) : BernsteinRatHeight (rationalCol (uniformRationalJoint I.p) y) I.cutSetWordHeight := by
    rw [ReducerMass.normalizedCols]
    have hSum := BernsteinRatHeight.sum (Finset.univ : Finset (Fin I.k)) (fun x => I.p (x, y))
      (fun x _ => I.pHeight (x, y))
    simp only [Finset.card_univ, Fintype.card_fin] at hSum
    exact (hSum.div hScale).mono (hLin I.k (hk'.trans (Nat.le_succ K)))
  exact ⟨hJ, hR, hC⟩

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
