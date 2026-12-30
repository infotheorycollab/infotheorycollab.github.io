import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.AsyncRayEvaluation
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedTripleMarginals
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedShortWords
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalEntropyCode

/-! Integer stationary joint and marginal masses for the coded asynchronous ray evaluator. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.MacMaxErrorSwitching
open FiniteErrorTables (encodeWeights)

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- A rational channel table and its three alphabet sizes, followed by the
    mesh denominator and the two count vectors in radix `t + 1`. -/
abbrev CodedStationaryLaw := (WeightTable × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Joint mass denominator for a pair of stationary mesh input laws. -/
def codedStationaryDen (d : CodedStationaryLaw) : ℕ :=
  codedChannelDenominator d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2 * d.2.1 ^ 2

/-- Joint mass numerator with respect to `codedStationaryDen`. -/
def codedStationaryNumerator (d : CodedStationaryLaw) (u : ℕ × ℕ × ℕ) : ℕ :=
  codedWordDigit (d.2.1 + 1) d.2.2.1 u.1 *
    codedWordDigit (d.2.1 + 1) d.2.2.2 u.2.1 *
    codedChannelNumerator d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2 u.1 u.2.1 u.2.2

theorem codedStationaryDen_primrec : Primrec codedStationaryDen := by
  have hC := codedChannelDenominator_primrec
    (Primrec.fst.comp (Primrec.fst : Primrec (Prod.fst : CodedStationaryLaw → _)))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have ht : Primrec (fun d : CodedStationaryLaw => d.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.nat_mul.comp hC (((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp ht (Primrec.const 2)))

theorem codedStationaryNumerator_primrec : Primrec₂ codedStationaryNumerator := by
  let A := CodedStationaryLaw × (ℕ × ℕ × ℕ)
  have hd : Primrec (Prod.fst : A → CodedStationaryLaw) := Primrec.fst
  have hu : Primrec (Prod.snd : A → ℕ × ℕ × ℕ) := Primrec.snd
  have hv := Primrec.fst.comp (Primrec.fst.comp hd)
  have hk₁ := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hd))
  have hk₂ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hd)))
  have hkY := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hd)))
  have hR := Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp hd))
  have ha := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd))
  have hb := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hd))
  have hi := Primrec.fst.comp hu
  have hj := Primrec.fst.comp (Primrec.snd.comp hu)
  have hy := Primrec.snd.comp (Primrec.snd.comp hu)
  exact (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (codedWordDigit_primrec hR ha hi) (codedWordDigit_primrec hR hb hj))
    (codedChannelNumerator_primrec hv hk₁ hk₂ hkY hi hj hy)).to₂

/-- Encode the two count arrays without changing their grid denominator. -/
noncomputable def encodeCodedStationaryLaw {k₁ k₂ kY t : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (p : SimplexCounts (Fin k₁) t) (q : SimplexCounts (Fin k₂) t) : CodedStationaryLaw :=
  ((encodeWeights v, k₁, k₂, kY),
    t, (finFunctionFinEquiv p.val).val, (finFunctionFinEquiv q.val).val)

theorem codedStationaryDen_encode_pos {k₁ k₂ kY t : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ i j, 0 < ∑ y, v i j y) (ht : 0 < t)
    (p : SimplexCounts (Fin k₁) t) (q : SimplexCounts (Fin k₂) t) :
    0 < codedStationaryDen (encodeCodedStationaryLaw v p q) :=
  Nat.mul_pos (codedChannelDenominator_pos v hv) (pow_pos ht _)

theorem codedStationaryFraction_eq {k₁ k₂ kY t : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ i j, 0 < ∑ y, v i j y) (ht : 0 < t)
    (p : SimplexCounts (Fin k₁) t) (q : SimplexCounts (Fin k₂) t)
    (i : Fin k₁) (j : Fin k₂) (y : Fin kY) :
    (codedStationaryNumerator (encodeCodedStationaryLaw v p q) (i.val, j.val, y.val) : ℚ) /
      codedStationaryDen (encodeCodedStationaryLaw v p q) =
    asyncRayGridMass p i * asyncRayGridMass q j * asyncRayChannelMass v (i, j) y := by
  have hp : codedWordDigit (t + 1) (finFunctionFinEquiv p.val).val i.val = (p.val i).val := by
    rw [codedWordDigit_eq, Equiv.symm_apply_apply]
  have hq : codedWordDigit (t + 1) (finFunctionFinEquiv q.val).val j.val = (q.val j).val := by
    rw [codedWordDigit_eq, Equiv.symm_apply_apply]
  simp only [encodeCodedStationaryLaw, codedStationaryNumerator, codedStationaryDen, hp, hq,
    asyncRayGridMass, asyncRayChannelMass]
  rw [← codedChannelFraction_eq v hv]
  push_cast
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hCq : (codedChannelDenominator (encodeWeights v) k₁ k₂ kY : ℚ) ≠ 0 := by
    exact_mod_cast (codedChannelDenominator_pos v hv).ne'
  field_simp [htq, hCq] <;> ring

open Lean in
run_cmd do
  for decl in [``codedStationaryDen_primrec, ``codedStationaryNumerator_primrec,
      ``codedStationaryDen_encode_pos, ``codedStationaryFraction_eq] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
