import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyRationalScore
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyTaylorHeight

/-! Polynomial bit bounds for the complete rational Cayley score. -/

open Finset
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The threshold and the tilt used by the certified generator search have
the stated polynomial bit bounds. -/
theorem cayleyGeneratorDyadicInputs_height {q exponent : ℕ} {threshold approxTilt : ℚ}
    (hInputs : cayleyGeneratorDyadicInputs q exponent threshold approxTilt) :
    BernsteinRatHeight threshold ((exponent + (q + 1)) + (q + 1)) ∧
      BernsteinRatHeight approxTilt (2 * (q + 8 * 2 ^ exponent + 5)) := by
  obtain ⟨a, b, hThreshold, ha, hTilt, hb⟩ := hInputs
  let bits := q + 8 * 2 ^ exponent + 5
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  rw [hThreshold, hTilt]
  constructor
  · simpa only [Nat.mul_one] using (BernsteinRatHeight.natCast ha.le).div (hTwo.pow (q + 1))
  · simpa only [bits, Nat.mul_one, two_mul] using (BernsteinRatHeight.natCast hb).div (hTwo.pow bits)

private theorem cayleyRationalPi_height (bits : ℕ) :
    let p := bits + 5
    BernsteinRatHeight (cayleyRationalPi bits) (2 * (p * (2 * p * 9 + 1)) + 7) := by
  let p := bits + 5
  have h5 : BernsteinRatHeight (1 / 5 : ℚ) 8 :=
    BernsteinRatHeight.one.div (BernsteinRatHeight.natCast (by decide : (5 : ℕ) ≤ 2 ^ 8))
  have h239 : BernsteinRatHeight (1 / 239 : ℚ) 8 :=
    BernsteinRatHeight.one.div (BernsteinRatHeight.natCast (by decide : (239 : ℕ) ≤ 2 ^ 8))
  have h16 : BernsteinRatHeight (16 : ℚ) 4 := BernsteinRatHeight.natCast (by decide)
  have h4 : BernsteinRatHeight (4 : ℚ) 2 := BernsteinRatHeight.natCast (by decide)
  have h := (h16.mul (arctanPartial_height h5 p)).sub (h4.mul (arctanPartial_height h239 p))
  convert h using 1 <;> dsimp only [p, cayleyRationalPi] <;> ring

private theorem cayleyCosRational_height {q j g : ℕ} (hj : j ≤ q) (hg : g ≤ q) (bits : ℕ) :
    let p := bits + q + 8
    let piHeight := 2 * (p * (2 * p * 9 + 1)) + 7
    let angleHeight := 1 + piHeight + q + q + q
    let terms := cayleyTaylorHalfTerms (10 * q) (bits + 1)
    BernsteinRatHeight (cayleyCosRational q j g bits)
      (terms * (2 * terms * (angleHeight + 2 * terms) + 1)) := by
  intro p piHeight angleHeight terms
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  have hJ : BernsteinRatHeight (j : ℚ) q := BernsteinRatHeight.natCast (hj.trans Nat.lt_two_pow_self.le)
  have hG : BernsteinRatHeight (g : ℚ) q := BernsteinRatHeight.natCast (hg.trans Nat.lt_two_pow_self.le)
  have hQ : BernsteinRatHeight (q : ℚ) q := BernsteinRatHeight.natCast Nat.lt_two_pow_self.le
  have hPi : BernsteinRatHeight (cayleyRationalPi (bits + q + 3)) piHeight := by
    simpa only [piHeight, p, Nat.add_assoc] using cayleyRationalPi_height (bits + q + 3)
  have hAngle := (((hTwo.mul hPi).mul hJ).mul hG).div hQ
  have h := cayleyCosPartial_height (height := angleHeight) hAngle terms
  unfold cayleyCosRational
  rw [max_def, min_def]
  split <;> first
  | exact BernsteinRatHeight.one.neg.mono (Nat.zero_le _)
  | split <;> first | exact h | exact BernsteinRatHeight.one.mono (Nat.zero_le _)

private theorem list_map_sum_height {A : Type*} (l : List A) (f : A → ℚ) {H : ℕ}
    (h : ∀ a ∈ l, BernsteinRatHeight (f a) H) :
    BernsteinRatHeight (l.map f).sum (l.length * (H + 1)) := by
  induction l with
  | nil => simpa using BernsteinRatHeight.zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hHead := h a (by simp)
    have hTail := ih (fun a ha => h a (by simp [ha]))
    exact (hHead.add hTail).mono (by omega)

/-- A full spectral score uses rational numbers of polynomial bit length in
the graph size, degree, score precision and supplied dyadic tilt precision. -/
theorem cayleyRationalScore_height {q : ℕ} (degree bits : ℕ) {tilt : ℚ} {height : ℕ}
    (hTilt : BernsteinRatHeight tilt height) (generators : List (Fin q))
    (hLen : generators.length ≤ degree) :
    let p := bits + q + 8
    let piHeight := 2 * (p * (2 * p * 9 + 1)) + 7
    let angleHeight := 1 + piHeight + q + q + q
    let cosineTerms := cayleyTaylorHalfTerms (10 * q) (bits + 1)
    let cosHeight := cosineTerms * (2 * cosineTerms * (angleHeight + 2 * cosineTerms) + 1)
    let argHeight := (degree + 2 * height + 1) + (height + degree * (cosHeight + 1)) + 1
    let expTerms := cayleyTaylorHalfTerms (3 * degree) bits
    let expHeight := 2 * expTerms * (2 * expTerms * (argHeight + 2 * expTerms) + 1)
    BernsteinRatHeight (cayleyRationalScore degree tilt bits generators) (q * (2 * expHeight + 3)) := by
  intro p piHeight angleHeight cosineTerms cosHeight argHeight expTerms expHeight
  let offset := ((degree - generators.length : ℕ) : ℚ) * tilt ^ 2 / 2
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  have hD : BernsteinRatHeight ((degree - generators.length : ℕ) : ℚ) degree :=
    BernsteinRatHeight.natCast ((Nat.sub_le _ _).trans Nat.lt_two_pow_self.le)
  have hOffset : BernsteinRatHeight offset (degree + 2 * height + 1) := (hD.mul (hTilt.pow 2)).div hTwo
  let frequencies := Icc 1 (q - 1)
  have hRows : frequencies.card ≤ q := by dsimp only [frequencies]; rw [Nat.card_Icc]; omega
  let sumCos := fun j : ℕ => (generators.map fun g => cayleyCosRational q j g.val bits).sum
  let term := fun j : ℕ =>
    (cayleyExpPartial (offset + tilt * sumCos j) expTerms +
      cayleyExpPartial (offset - tilt * sumCos j) expTerms) / 2
  have hTerm (j : ℕ) (hj : j ∈ frequencies) : BernsteinRatHeight (term j) (2 * expHeight + 2) := by
    have hjQ : j ≤ q := (mem_Icc.mp hj).2.trans (Nat.sub_le _ _)
    have hCos : BernsteinRatHeight (sumCos j) (degree * (cosHeight + 1)) :=
      (list_map_sum_height generators (fun g => cayleyCosRational q j g.val bits)
        (H := cosHeight) (fun g _ => cayleyCosRational_height hjQ g.isLt.le bits)).mono
          (Nat.mul_le_mul_right _ hLen)
    have hPlus := cayleyExpPartial_height (height := argHeight) (hOffset.add (hTilt.mul hCos)) expTerms
    have hMinus := cayleyExpPartial_height (height := argHeight) (hOffset.sub (hTilt.mul hCos)) expTerms
    simpa only [term, expHeight, two_mul, Nat.add_assoc] using (hPlus.add hMinus).div hTwo
  have hSum := BernsteinRatHeight.sum frequencies term hTerm
  exact hSum.mono (by simpa only [Nat.add_assoc] using Nat.mul_le_mul_right (2 * expHeight + 3) hRows)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyGeneratorDyadicInputs_height, ``cayleyRationalScore_height] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
