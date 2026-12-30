import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktIntervals
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity

/-! # Scalar receiver interval enclosures including the prior endpoints -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory RootInterval

private def complementInterval (X : RootInterval) : RootInterval := (point 1).sub X

private theorem complementInterval_contains {X : RootInterval} {x : ℝ} (hx : X.Contains x) :
    (complementInterval X).Contains (1 - x) := by
  simpa only [complementInterval, Rat.cast_one] using sub_contains (point_contains 1) hx

/-- Binary entropy evaluated with the entropy summand's continuous endpoint branch. -/
def binaryEntropyInterval (bits : ℕ) (X : RootInterval) : Option RootInterval := do
  let A ← X.entropySummand bits
  let B ← (complementInterval X).entropySummand bits
  return A.add B

theorem binaryEntropyInterval_contains (bits : ℕ) {X I : RootInterval} {x : ℝ}
    (hx : X.Contains x) (hI : binaryEntropyInterval bits X = some I) :
    I.Contains (binaryEntropy x) := by
  cases hA : X.entropySummand bits with
  | none => simp [binaryEntropyInterval, hA] at hI
  | some A =>
    cases hB : (complementInterval X).entropySummand bits with
    | none => simp [binaryEntropyInterval, hA, hB] at hI
    | some B =>
      simp [binaryEntropyInterval, hA, hB] at hI
      subst I
      exact add_contains (entropySummand_contains bits hx hA)
        (entropySummand_contains bits (complementInterval_contains hx) hB)

/-- Scalar left receiver information on an entire prior interval. -/
def leftReceiverInfoInterval (bits : ℕ) (X : RootInterval) : Option RootInterval := do
  let A ← binaryEntropyInterval bits (X.mul (point (1 / 2)))
  return A.sub X

theorem leftReceiverInfoInterval_contains (bits : ℕ) {X I : RootInterval} {x : ℝ}
    (hx : X.Contains x) (hI : leftReceiverInfoInterval bits X = some I) :
    I.Contains (leftReceiverInfo x) := by
  cases hH : binaryEntropyInterval bits (X.mul (point (1 / 2))) with
  | none =>
    simp only [leftReceiverInfoInterval, hH] at hI
    change none = some I at hI
    cases hI
  | some A =>
    simp only [leftReceiverInfoInterval, hH] at hI
    change some (A.sub X) = some I at hI
    cases hI
    have hHalf := point_contains (1 / 2)
    push_cast at hHalf
    have hX : (X.mul (point (1 / 2))).Contains (x / 2) := by
      simpa only [div_eq_mul_inv, one_mul] using mul_contains hx hHalf
    exact sub_contains (binaryEntropyInterval_contains bits hX hH) hx

private def auxiliaryMassInterval (A B X : RootInterval) : RootInterval :=
  ((complementInterval X).mul A).add (X.mul B)

/-- Scalar auxiliary information with uncertain rows as well as uncertain prior. -/
def auxiliaryInfoInterval (bits : ℕ) (A B X : RootInterval) : Option RootInterval := do
  let HA ← binaryEntropyInterval bits A
  let HB ← binaryEntropyInterval bits B
  let HQ ← binaryEntropyInterval bits (auxiliaryMassInterval A B X)
  return HQ.sub (((complementInterval X).mul HA).add (X.mul HB))

theorem auxiliaryInfoInterval_contains (bits : ℕ) {A B X I : RootInterval} {a b x : ℝ}
    (ha : A.Contains a) (hb : B.Contains b) (hx : X.Contains x)
    (hI : auxiliaryInfoInterval bits A B X = some I) : I.Contains (auxiliaryInfo a b x) := by
  cases hA : binaryEntropyInterval bits A with
  | none => simp [auxiliaryInfoInterval, hA] at hI
  | some HA =>
    cases hB : binaryEntropyInterval bits B with
    | none => simp [auxiliaryInfoInterval, hA, hB] at hI
    | some HB =>
      cases hQ : binaryEntropyInterval bits (auxiliaryMassInterval A B X) with
      | none => simp [auxiliaryInfoInterval, hA, hB, hQ] at hI
      | some HQ =>
        simp [auxiliaryInfoInterval, hA, hB, hQ] at hI
        subst I
        have hY := complementInterval_contains hx
        have hMass : (auxiliaryMassInterval A B X).Contains ((1 - x) * a + x * b) :=
          add_contains (mul_contains hY ha) (mul_contains hx hb)
        exact sub_contains (binaryEntropyInterval_contains bits hMass hQ)
          (add_contains (mul_contains hY (binaryEntropyInterval_contains bits ha hA))
            (mul_contains hx (binaryEntropyInterval_contains bits hb hB)))

theorem auxiliaryInfo_continuousOn_unit {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn (auxiliaryInfo a b) (Set.Icc 0 1) := by
  let q := fun t : ℝ => (1 - t) * a + t * b
  have hMass : Set.MapsTo q (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht => convex_Icc 0 1 ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hQ : Continuous q := ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)
  have hCond : Continuous (fun t : ℝ => (1 - t) * binaryEntropy a + t * binaryEntropy b) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  exact (Bridge.binaryEntropy_continuousOn.comp hQ.continuousOn hMass).sub hCond.continuousOn

theorem leftReceiverInfo_continuousOn_unit : ContinuousOn leftReceiverInfo (Set.Icc 0 1) := by
  have hMass : Set.MapsTo (fun t : ℝ => t / 2) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht => ⟨div_nonneg ht.1 (by norm_num), by linarith [ht.2]⟩
  exact (Bridge.binaryEntropy_continuousOn.comp (continuous_id.div_const 2).continuousOn hMass).sub
    continuous_id.continuousOn

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.binaryEntropyInterval_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.leftReceiverInfoInterval_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfoInterval_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_continuousOn_unit,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.leftReceiverInfo_continuousOn_unit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
