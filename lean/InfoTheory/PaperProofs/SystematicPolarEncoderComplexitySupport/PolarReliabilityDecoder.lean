import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BecBlockError

/-! Deterministic genie-aided reliability for the SSC decoder in normalized likelihood coordinates. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A normalized likelihood difference, with a positive value favoring bit zero. -/
abbrev LikelihoodDifference (m : ℕ) := Word m → ℝ

private noncomputable def alignBit (bit : Bool) (d : ℝ) : ℝ := if bit then -d else d

/-- Combine two observations of the same bit with unit input odds. -/
noncomputable def normalizePlus (left right : ℝ) : ℝ := (left + right) / (1 + left * right)

noncomputable def likelihoodMinus {m : ℕ} (y : LikelihoodDifference (m + 1)) : LikelihoodDifference m :=
  fun i => y (Fin.cons false i) * y (Fin.cons true i)

noncomputable def likelihoodPlus {m : ℕ} (y : LikelihoodDifference (m + 1)) (left : ErasureMask m) :
    LikelihoodDifference m := fun i => normalizePlus (alignBit (left i) (y (Fin.cons false i))) (y (Fin.cons true i))

noncomputable def alignLikelihood {m : ℕ} (word : ErasureMask m) (y : LikelihoodDifference m) :
    LikelihoodDifference m := fun i => alignBit (word i) (y i)

@[simp] theorem alignLikelihood_involutive {m : ℕ} (word : ErasureMask m) (y : LikelihoodDifference m) :
    alignLikelihood word (alignLikelihood word y) = y := by
  funext i
  change alignBit (word i) (alignBit (word i) (y i)) = y i
  cases word i <;> simp [alignBit]

/-- Alignment with the sent word makes the minus update independent of the sent bits. -/
theorem likelihoodMinus_align {m : ℕ} (left right : ErasureMask m) (y : LikelihoodDifference (m + 1)) :
    alignLikelihood left (likelihoodMinus y) = likelihoodMinus (alignLikelihood (becJoin left right) y) := by
  funext i
  change alignBit (left i) (y (Fin.cons false i) * y (Fin.cons true i)) =
    alignBit (becJoin left right (Fin.cons false i)) (y (Fin.cons false i)) *
      alignBit (becJoin left right (Fin.cons true i)) (y (Fin.cons true i))
  simp only [becJoin_false, becJoin_true]
  cases left i <;> cases right i <;> simp [alignBit]

/-- With the left decision supplied correctly, the aligned plus update combines
two observations of the same bit. -/
theorem likelihoodPlus_align {m : ℕ} (left right : ErasureMask m) (y : LikelihoodDifference (m + 1)) :
    alignLikelihood right (likelihoodPlus y left) =
      likelihoodPlus (alignLikelihood (becJoin left right) y) (fun _ => false) := by
  funext i
  change alignBit (right i) (normalizePlus (alignBit (left i) (y (Fin.cons false i))) (y (Fin.cons true i))) =
    normalizePlus (alignBit false (alignBit (becJoin left right (Fin.cons false i)) (y (Fin.cons false i))))
      (alignBit (becJoin left right (Fin.cons true i)) (y (Fin.cons true i)))
  simp only [becJoin_false, becJoin_true]
  cases left i <;> cases right i <;> simp [alignBit, normalizePlus] <;> ring

/-- SSC in normalized likelihood coordinates, with zero ties decoded to zero. -/
noncomputable def likelihoodSsc : {m : ℕ} → PrunedCircuit m → LikelihoodDifference m → ErasureMask m
  | _, .zero _, _ => fun _ => false
  | _, .wires _, y => fun i => decide (y i < 0)
  | _, .mixed left right, y =>
    let l := likelihoodSsc left (likelihoodMinus y)
    becJoin l (likelihoodSsc right (likelihoodPlus y l))

/-- Every visited Rate-1 raw sign favors the transmitted bit when previous
partial sums are supplied correctly. -/
noncomputable def geniePositive : {m : ℕ} → (c : PrunedCircuit m) → BecMessage c → LikelihoodDifference m → Prop
  | _, .zero _, _, _ => True
  | _, .wires m, x, y => ∀ i, 0 < alignLikelihood (becRateOneEncoder m x) y i
  | _, .mixed left right, x, y =>
    geniePositive left x.1 (likelihoodMinus y) ∧
      geniePositive right x.2 (likelihoodPlus y (becEncodeMessage left x.1))

/-- Any actual block error requires a nonpositive aligned hard-decision input
somewhere on the genie-aided path. -/
theorem likelihoodSsc_correct_of_geniePositive {m : ℕ} (c : PrunedCircuit m) (x : BecMessage c)
    (y : LikelihoodDifference m) (h : geniePositive c x y) : likelihoodSsc c y = becEncodeMessage c x := by
  classical
  induction c with
  | zero => rfl
  | wires m =>
    funext i
    have hi := h i
    change decide (y i < 0) = becRateOneEncoder m x i
    change 0 < alignBit (becRateOneEncoder m x i) (y i) at hi
    cases hx : becRateOneEncoder m x i
    · simp [hx, alignBit] at hi
      simp [not_lt.mpr hi.le]
    · simp [hx, alignBit] at hi
      simp [hi]
  | mixed left right ihLeft ihRight =>
    have hl := ihLeft x.1 (likelihoodMinus y) h.1
    have hr := ihRight x.2 (likelihoodPlus y (becEncodeMessage left x.1)) h.2
    rw [likelihoodSsc, hl, hr, becEncodeMessage]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
