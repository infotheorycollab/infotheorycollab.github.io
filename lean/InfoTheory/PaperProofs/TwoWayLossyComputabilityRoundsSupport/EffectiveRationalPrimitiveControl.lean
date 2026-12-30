import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalPrimitiveTape

/-! # Branch flags from an exact binary rational solver reply -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

theorem encodeRational_sign (q : ℚ) : (encodeRational q).head? = some (decide (q < 0)) := by
  change some (decide (q.num < 0)) = some (decide (q < 0))
  apply congrArg some
  apply Bool.decide_congr
  simpa only [not_le] using (not_congr (Rat.num_nonneg (q := q)))

/-- The sign and first numerator-length flag of the subtraction reply give
the strict-order and equality branches. -/
theorem KhachiyanBinarySolver.rationalPrimitiveCall_compare (solver : KhachiyanBinarySolver)
    {x y : ℚ} {B : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    let call := solver.rationalPrimitiveCall .sub hx hy
    call.reply.head? = some (decide (x < y)) ∧ encodedRationalWordIsZero call.reply = decide (x = y) := by
  change (encodeRational (x - y)).head? = _ ∧ encodedRationalWordIsZero (encodeRational (x - y)) = _
  simp only [encodeRational_sign, encodedRationalWordIsZero_encode, sub_lt_zero, sub_eq_zero,
    and_self]

namespace RationalRegisterBranch

open Turing

private def ordering (negative nonzero : Bool) : Ordering :=
  if nonzero then (if negative then .lt else .gt) else .eq

/-- Inspect the sign and first numerator-length bit, restoring the sign before branching.
The caller's local state and all tape contents are preserved. -/
def inspect {K Λ σ : Type} {Γ : K → Type} (slot : K) (alphabet : Γ slot ≃ Bool)
    (next : Ordering → Λ) : TM2.Stmt Γ Λ (σ × Bool × Bool) :=
  .pop slot (fun state symbol => (state.1, (symbol.map alphabet).getD false, false))
    (.peek slot (fun state symbol => (state.1, state.2.1, (symbol.map alphabet).getD false))
      (.push slot (fun state => alphabet.symm state.2.1)
        (.goto (fun state => next (ordering state.2.1 state.2.2)))))

private theorem encodePrefix (q : ℚ) :
    ∃ tail, encodeRational q = decide (q < 0) :: decide (q ≠ 0) :: tail := by
  cases h : encodeRational q with
  | nil =>
    have hs := encodeRational_sign q
    simp [h] at hs
  | cons first rest =>
    have hsign : first = decide (q < 0) := by simpa [h] using encodeRational_sign q
    cases rest with
    | nil =>
      unfold encodeRational at h
      have hp : (encodeSizedNat q.num.natAbs ++ encodeSizedNat q.den).length > 0 := by
        simp [encodeSizedNat]
      have hz := List.cons.inj h
      rw [hz.2] at hp
      simp at hp
    | cons flag tail =>
      have hn := encodedRationalWordIsZero_encode q
      rw [h] at hn
      cases flag <;> by_cases hq : q = 0 <;> simp_all [encodedRationalWordIsZero]

/-- One control transition branches on a canonical rational value, restoring its tape.
It leaves the two observed bits in the finite local state. -/
theorem inspect_encoded {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (slot : K) (alphabet : Γ slot ≃ Bool) (next : Ordering → Λ) (state : σ × Bool × Bool)
    (tapes : ∀ k, List (Γ k)) (q : ℚ)
    (word : tapes slot = (encodeRational q).map alphabet.symm) :
    TM2.stepAux (inspect slot alphabet next) state tapes =
      ⟨some (next (if q = 0 then .eq else if q < 0 then .lt else .gt)),
        (state.1, decide (q < 0), decide (q ≠ 0)), tapes⟩ := by
  obtain ⟨tail, hp⟩ := encodePrefix q
  simp only [hp, List.map_cons] at word
  simp [inspect, word, TM2.stepAux, ordering, Function.update_idem]

/-- Comparing two registers needs just their exact subtraction reply and one control step. -/
theorem inspect_difference {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (slot : K) (alphabet : Γ slot ≃ Bool) (next : Ordering → Λ) (state : σ × Bool × Bool)
    (tapes : ∀ k, List (Γ k)) (x y : ℚ)
    (word : tapes slot = (encodeRational (x - y)).map alphabet.symm) :
    (TM2.stepAux (inspect slot alphabet next) state tapes).l =
      some (next (if x = y then .eq else if x < y then .lt else .gt)) := by
  simp [inspect_encoded slot alphabet next state tapes (x - y) word, sub_eq_zero, sub_lt_zero]

end RationalRegisterBranch

/-- A budget for the branch, template emission, solver transfers, solver
run, and replacement of one rational register. -/
def rationalPrimitiveInstructionBudget (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  600 * B + 1250 + solver.prefactor * (4 * B + 14) ^ solver.degree

theorem rationalPrimitiveInstructionBudget_le (solver : KhachiyanBinarySolver)
    (op : AtanhOperation) {x y old : ℚ} {B : ℕ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) (hOld : BernsteinRatHeight old B) :
    let call := solver.rationalPrimitiveCall op hx hy
    4 + (3 * 16 + 3 * call.request.length + 2) + (6 * (call.request.length + call.reply.length) + 20) +
      call.fuel + ((encodeRational old).length + 2 * call.reply.length + 3) ≤
        rationalPrimitiveInstructionBudget solver B := by
  let call := solver.rationalPrimitiveCall op hx hy
  have hRequest : call.request.length ≤ 14 + 14 * (4 * B + 7) :=
    rationalPrimitiveLPTape_length_le op hx hy
  have hReply : call.reply.length ≤ 4 * (B + B + 1) + 7 :=
    solver.rationalPrimitiveCall_reply_length op hx hy
  have hOldWord : (encodeRational old).length ≤ 4 * B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using hOld.bitLength_le
  have hFuel : call.fuel = solver.prefactor * (4 * B + 14) ^ solver.degree := rfl
  change 4 + (3 * 16 + 3 * call.request.length + 2) + (6 * (call.request.length + call.reply.length) + 20) +
    call.fuel + ((encodeRational old).length + 2 * call.reply.length + 3) ≤ rationalPrimitiveInstructionBudget solver B
  unfold rationalPrimitiveInstructionBudget
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
