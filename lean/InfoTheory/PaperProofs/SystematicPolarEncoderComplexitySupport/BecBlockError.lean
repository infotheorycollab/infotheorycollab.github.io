import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BecDecoder
import Mathlib.Basic.Real.Basic

/-! Uniform-information block error for full SC and maximal-node SSC on a BEC. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Information inputs of a tree, partitioned into its maximal Rate-1 blocks. -/
abbrev BecMessage : {m : ℕ} → PrunedCircuit m → Type
  | _, .zero _ => Unit
  | _, .wires m => ErasureMask m
  | _, .mixed left right => BecMessage left × BecMessage right

instance becMessageFintype {m : ℕ} (c : PrunedCircuit m) : Fintype (BecMessage c) :=
  match c with
  | .zero _ => inferInstanceAs (Fintype Unit)
  | .wires m => inferInstanceAs (Fintype (ErasureMask m))
  | .mixed left right =>
      letI := becMessageFintype left
      letI := becMessageFintype right
      inferInstanceAs (Fintype (BecMessage left × BecMessage right))

/-- Weight of each message under independent uniform information bits. -/
def becMessageWeight : {m : ℕ} → PrunedCircuit m → ℚ
  | _, .zero _ => 1
  | _, .wires m => (1 / 2 : ℚ) ^ Fintype.card (Word m)
  | _, .mixed left right => becMessageWeight left * becMessageWeight right

def becEncodeMessage : {m : ℕ} → (c : PrunedCircuit m) → BecMessage c → ErasureMask m
  | _, .zero _, _ => fun _ => false
  | _, .wires m, x => becRateOneEncoder m x
  | _, .mixed left right, x => becJoin (becEncodeMessage left x.1) (becEncodeMessage right x.2)

/-- An all-frozen full SC tree. -/
def becFullRateZero : (m : ℕ) → PrunedCircuit m
  | 0 => .zero 0
  | m + 1 => .mixed (becFullRateZero m) (becFullRateZero m)

theorem becDecode_fullRateZero (m : ℕ) (y : BecReceived m) :
    becDecode (becFullRateZero m) y = fun _ => false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [becFullRateZero, becDecode, ih]
    funext w
    simp [becJoin]

/-- Full SC expands all pure nodes into individual frozen or information decisions. -/
def becExpandedSC : {m : ℕ} → PrunedCircuit m → PrunedCircuit m
  | _, .zero m => becFullRateZero m
  | _, .wires m => becFullRateOne m
  | _, .mixed left right => .mixed (becExpandedSC left) (becExpandedSC right)

noncomputable def becMessageProbability {m : ℕ} (c : PrunedCircuit m) (event : BecMessage c → Prop) : ℚ := by
  classical
  exact ∑ x : BecMessage c, if event x then becMessageWeight c else 0

private theorem becMessageProbability_mixed {m : ℕ} (left right : PrunedCircuit m)
    (eventLeft : BecMessage left → Prop) (eventRight : BecMessage right → Prop) :
    becMessageProbability (.mixed left right) (fun x => eventLeft x.1 ∧ eventRight x.2) =
      becMessageProbability left eventLeft * becMessageProbability right eventRight := by
  classical
  simp only [becMessageProbability, becMessageWeight]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hleft : eventLeft x <;> by_cases hright : eventRight y <;> simp [hleft, hright]

private theorem bec_uniform_constraint_event_mass {m : ℕ} (mask source : ErasureMask m) :
    (if ∀ i, (mask i && source i) = false then (1 / 2 : ℚ) ^ Fintype.card (Word m) else 0) =
      ∏ i, if mask i && source i then (0 : ℚ) else 1 / 2 := by
  classical
  have pointwise (i : Word m) :
      (if mask i && source i then (0 : ℚ) else 1 / 2) =
        if (mask i && source i) = false then (1 / 2 : ℚ) else 0 := by
    cases (mask i && source i) <;> simp
  simp only [pointwise, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]

/-- The message-averaged success probability for a fixed channel pattern. -/
noncomputable def becSuccessProbability {m : ℕ} (transmit decoder : PrunedCircuit m)
    (mask : ErasureMask m) : ℚ :=
  becMessageProbability transmit fun x =>
    becDecode decoder (becObserve mask (becEncodeMessage transmit x)) = becEncodeMessage transmit x

private theorem becSuccessProbability_mixed {m : ℕ} (left right decodeLeft decodeRight : PrunedCircuit m)
    (mask : ErasureMask (m + 1)) :
    becSuccessProbability (.mixed left right) (.mixed decodeLeft decodeRight) mask =
      becSuccessProbability left decodeLeft (becMinusMask mask) *
      becSuccessProbability right decodeRight (becPlusMask mask) := by
  simp only [becSuccessProbability, becEncodeMessage, becDecode_mixed_success_iff]
  exact becMessageProbability_mixed left right
    (fun x => becDecode decodeLeft (becObserve (becMinusMask mask) (becEncodeMessage left x)) =
      becEncodeMessage left x)
    (fun x => becDecode decodeRight (becObserve (becPlusMask mask) (becEncodeMessage right x)) =
      becEncodeMessage right x)

private theorem becSuccessProbability_rateOne_eq (m : ℕ) (mask : ErasureMask m) :
    becSuccessProbability (.wires m) (.wires m) mask =
      becSuccessProbability (.wires m) (becExpandedSC (.wires m)) mask := by
  classical
  simp only [becSuccessProbability, becMessageProbability, becEncodeMessage, becMessageWeight,
    becExpandedSC, becDecode_wires_success_iff, bec_uniform_constraint_event_mass]
  refine (bec_rateOne_success_eq m mask (becRateOneEncoder m)).trans ?_
  apply Finset.sum_congr rfl
  intro x _
  symm
  refine Eq.trans ?_ (bec_uniform_constraint_event_mass (becLeafMask m mask) x)
  exact @if_congr ℚ _ _ (Classical.propDecidable _) _ _ _ _ _
    (becDecode_fullRateOne_success_iff m mask x) rfl rfl

theorem bec_ssc_eq_sc_successProbability {m : ℕ} (c : PrunedCircuit m) (mask : ErasureMask m) :
    becSuccessProbability c c mask = becSuccessProbability c (becExpandedSC c) mask := by
  induction c with
  | zero => simp [becSuccessProbability, becExpandedSC, becDecode, becDecode_fullRateZero]
  | wires m => exact becSuccessProbability_rateOne_eq m mask
  | mixed left right ihLeft ihRight =>
    rw [becExpandedSC, becSuccessProbability_mixed, becSuccessProbability_mixed, ihLeft, ihRight]

/-- The same erasure-law average covers any BEC erasure probability, since the
conditional success probabilities agree for every fixed pattern. -/
noncomputable def becBlockErrorProbability {m : ℕ} (c decoder : PrunedCircuit m) (erasure : ℝ) : ℝ :=
  ∑ mask : ErasureMask m, (∏ i, if mask i then erasure else 1 - erasure) *
    (1 - (becSuccessProbability c decoder mask : ℝ))

theorem bec_ssc_eq_sc_blockErrorProbability {m : ℕ} (p : Word m → Prop) (erasure : ℝ) :
    let c := PrunedCircuit.compile m p
    becBlockErrorProbability c c erasure = becBlockErrorProbability c (becExpandedSC c) erasure := by
  classical
  simp only [becBlockErrorProbability, bec_ssc_eq_sc_successProbability]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
