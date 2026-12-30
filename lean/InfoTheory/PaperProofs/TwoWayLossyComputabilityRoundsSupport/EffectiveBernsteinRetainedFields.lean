import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldReady
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinStreamFrame
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldStartFrame

/-! # The exact Bernstein field program is reusable at every physical counter value -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent)
open BernsteinTerminal (sourceSlot terminalSlot distortionLeft distortionRight)
open scoped BigOperators

variable {R : Type} {k l n N J B Q : ℕ}

/-- Counter updates and scratch reset preserve this source data between visits. -/
def MatrixParameter (e : Bank k l ↪ R) (r : R) : Prop :=
  r ∉ scratch e ∧ r ∉ (counterWriteSlots k l).map (core e)

private theorem core_parameter (e : Bank k l ↪ R) (r : BernsteinFieldBank.Register k l)
    (h : FixedInput r) : MatrixParameter e (core e r) := by
  have writes : core e r ∉ (counterWriteSlots k l).map (core e) := by
    rintro mem
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
    exact h.2 ((core e).injective eq ▸ hx)
  refine ⟨?_, writes⟩
  simp only [scratch, List.mem_append, not_or]
  refine ⟨⟨⟨?_, BernsteinTerminal.core_outside_majorantScratch (majorant e) r⟩,
    BernsteinCurvatureBank.core_outside_scratch (curvature e) r⟩, ?_⟩
  · cases r with
    | persistent p => exact BernsteinFieldBank.persistent_outside_scratch (core e) p
    | uniform i => exact BernsteinFieldBank.uniform_outside_scratch (core e) i
    | workspace w f => exact BernsteinFieldBank.workspace_outside_scratch (core e) w h.1
    | _ => exact h.1.elim
  · rintro mem
    obtain ⟨i, _, eq⟩ := List.mem_map.mp mem
    exact Sum.inr_ne_inl (e.injective eq)

private theorem external_parameter (e : Bank k l ↪ R) {r : R} (out : r ∉ Set.range e) :
    MatrixParameter e r := by
  have writes : r ∉ (counterWriteSlots k l).map (core e) := by
    rintro mem
    obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
    exact out ⟨.inl x, eq⟩
  refine ⟨?_, writes⟩
  simp only [scratch, List.mem_append, not_or]
  refine ⟨⟨⟨outside_core_scratch e (fun ⟨x, eq⟩ => out ⟨.inl x, eq⟩), ?_⟩, ?_⟩, ?_⟩
  · rintro mem
    obtain ⟨x, _, eq⟩ := (BernsteinTerminal.mem_majorantScratch (majorant e) r).mp mem
    exact out ⟨.inr (.inl x), eq⟩
  · rintro mem
    obtain ⟨x, eq⟩ := (BernsteinCurvatureBank.mem_scratch (curvature e) r).mp mem
    exact out ⟨.inr (.inr (.inl x)), eq⟩
  · rintro mem
    obtain ⟨i, _, eq⟩ := List.mem_map.mp mem
    exact out ⟨.inr (.inr (.inr i)), eq⟩

private theorem majorant_parameter (e : Bank k l ↪ R) (x : BernsteinTerminal.MajorantExtra k l)
    (h : majorant e (.inr x) ∉ BernsteinTerminal.majorantScratch (majorant e)) :
    MatrixParameter e (majorant e (.inr x)) := by
  refine ⟨?_, ?_⟩
  · simp only [scratch, List.mem_append, not_or]
    refine ⟨⟨⟨outside_core_scratch e (majorant_extra_outside_core e x), h⟩, ?_⟩, ?_⟩
    · rintro mem
      obtain ⟨z, eq⟩ := (BernsteinCurvatureBank.mem_scratch (curvature e) _).mp mem
      exact Sum.inr_ne_inl (Sum.inr.inj (e.injective eq))
    · rintro mem
      obtain ⟨i, _, eq⟩ := List.mem_map.mp mem
      exact Sum.inr_ne_inl (Sum.inr.inj (e.injective eq))
  · rintro mem
    obtain ⟨r, _, eq⟩ := List.mem_map.mp mem
    exact Sum.inl_ne_inr (e.injective eq)

private theorem terminal_parameter {e : Bank k l ↪ R} (link : TerminalLink e) {r : R}
    (h : BernsteinTerminalSetup.Protected link.terminal r) : MatrixParameter e r := by
  cases h with
  | core f kind =>
    rw [link.core_eq]
    apply core_parameter
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [FixedInput, BernsteinFieldBank.Protected, counterWriteSlots]
  | sourceHeight => exact external_parameter e (link.extra_outside _)
  | massHeight => exact external_parameter e (link.extra_outside _)
  | probability z =>
    change MatrixParameter e (BernsteinTerminalSetup.majorant link.terminal (sourceSlot z))
    rw [link.majorant_eq]
    exact majorant_parameter e _ (BernsteinTerminal.probability_outside_majorantScratch (majorant e) z)
  | left i j =>
    change MatrixParameter e (BernsteinTerminalSetup.majorant link.terminal (terminalSlot (distortionLeft (i, j))))
    rw [link.majorant_eq]
    exact majorant_parameter e _ (BernsteinTerminal.leftDistortion_outside_majorantScratch (majorant e) (i, j))
  | right i j =>
    change MatrixParameter e (BernsteinTerminalSetup.majorant link.terminal (terminalSlot (distortionRight (i, j))))
    rw [link.majorant_eq]
    exact majorant_parameter e _ (BernsteinTerminal.rightDistortion_outside_majorantScratch (majorant e) (i, j))
  | entropy j =>
    change MatrixParameter e (BernsteinTerminalSetup.majorant link.terminal
      (terminalSlot (BernsteinTerminal.entropy (ReducerEntropyLayout.constant j))))
    rw [link.majorant_eq]
    exact majorant_parameter e _ (BernsteinTerminal.entropyConstant_outside_majorantScratch (majorant e) j)

variable [DecidableEq R] [Fintype R]

private theorem FieldReady.of_retained {e : Bank k l ↪ R} {link : TerminalLink e} {start s : RegisterState R}
    {p : Fin k × Fin l → ℚ} {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ}
    {penalty : ℚ × ℚ} {M ε : ℚ} (data : FieldReady link start p dx dy penalty M ε n N J B Q)
    (h : LPFieldProducer.Retained (visit e) (MatrixParameter e) start.bank s) :
    FieldReady link s p dx dy penalty M ε n N J B Q := by
  have keep (r : BernsteinFieldBank.Register k l) (hr : FixedInput r) := h.fixed _ (core_parameter e r hr)
  refine ⟨data.fixed.preserve keep, data.terminal.transport (fun r hr => h.fixed r (terminal_parameter link hr)),
    (keep (.persistent .rewardUpper) (by simp [FixedInput, BernsteinFieldBank.Protected, counterWriteSlots])).trans data.upper,
    (keep (.persistent .curvatureDenominator) (by simp [FixedInput, BernsteinFieldBank.Protected, counterWriteSlots])).trans data.denom, ?_⟩
  intro r hr
  apply h.clear
  change r ∈ scratch e
  unfold scratch
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))

/-- Clear each workspace's temporary words before the first visit, using the
same physical zero and scratch list as the resets between visits. -/
noncomputable def clearedFieldState (e : Bank k l ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (RegisterReset.code (persistent (core e) .zero) (scratch e)) s

noncomputable def clearFieldRoutine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) : Routine (Alphabet solver R) :=
  routine solver (RegisterReset.code (persistent (core e) .zero) (scratch e))

noncomputable def clearFieldTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (B : ℕ) : ℕ :=
  let steps := (RegisterReset.code (persistent (core e) .zero) (scratch e)).length
  steps * stepBudget solver (listHeight steps B) + 1

private theorem fieldReadyOfReset {e : Bank k l ↪ R} {link : TerminalLink e} {s t : RegisterState R}
    {M ε : ℚ} {p : Fin k × Fin l → ℚ} {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ}
    {penalty : ℚ × ℚ} {registers : List R} (scratch_eq : scratch e = registers) (fixed : FixedWords e s n N J B)
    (terminal : BernsteinTerminalSetup.Ready link.terminal s p dx dy penalty ε N Q)
    (upper : s.bank (persistent (core e) .rewardUpper) = M)
    (denom : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1))
    (reset : ∀ r, t.bank r = if r ∈ registers then 0 else s.bank r) :
    FieldReady link t p dx dy penalty M ε n N J B Q := by
  have keep (r : R) (hr : MatrixParameter e r) : t.bank r = s.bank r := by
    have outside : r ∉ registers := scratch_eq ▸ hr.1
    exact (reset r).trans (ite_eq_right outside)
  have coreKeep (r : BernsteinFieldBank.Register k l) (hr : FixedInput r) := keep _ (core_parameter e r hr)
  refine ⟨fixed.preserve coreKeep, terminal.transport (fun r hr => keep r (terminal_parameter link hr)),
    (coreKeep (.persistent .rewardUpper) (by simp [FixedInput, BernsteinFieldBank.Protected, counterWriteSlots])).trans upper,
    (coreKeep (.persistent .curvatureDenominator) (by simp [FixedInput, BernsteinFieldBank.Protected, counterWriteSlots])).trans denom, ?_⟩
  intro r hr
  have member : r ∈ scratch e := by
    unfold scratch
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have member' : r ∈ registers := scratch_eq ▸ member
  exact (reset r).trans (ite_eq_left member')

private noncomputable def clearFieldAt (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (registers : List R) (scratch_eq : scratch e = registers)
    (link : TerminalLink e) (s : RegisterState R) {M ε : ℚ} {p : Fin k × Fin l → ℚ}
    {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ} {penalty : ℚ × ℚ}
    (fixed : FixedWords e s n N J B) (terminal : BernsteinTerminalSetup.Ready link.terminal s p dx dy penalty ε N Q)
    (upper : s.bank (persistent (core e) .rewardUpper) = M)
    (denom : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1))
    (fit : BankFits B s) :
    let zero := persistent (core e) .zero
    let code := RegisterReset.code zero registers
    let t := sequenceResult code s
    (routine solver code).Runs (memory solver s) (memory solver t)
      (code.length * stepBudget solver (listHeight code.length B) + 1) ×
      PLift (FieldReady link t p dx dy penalty M ε n N J B Q ∧ BankFits B t ∧ (∀ r ∈ registers, t.bank r = 0)) := by
  intro zero code t
  have hZero : s.bank zero = 0 := fixed.zero
  have reset : ∀ r, t.bank r = if r ∈ registers then 0 else s.bank r := by
    with_reducible
      exact (RegisterReset.output zero registers s hZero).1
  have ready : FieldReady link t p dx dy penalty M ε n N J B Q :=
    fieldReadyOfReset (t := t) scratch_eq fixed terminal upper denom reset
  have tFit : BankFits B t := RegisterReset.outputFits zero registers s (B := B) hZero
    (BernsteinRatHeight.zero.mono (Nat.zero_le B)) (fun r _ => fit.values r)
  have clear (r : R) (hr : r ∈ registers) : t.bank r = 0 := by
    with_reducible
      exact (reset r).trans (ite_eq_left hr)
  have timed := RegisterReset.inTime solver zero registers s fit
  with_reducible
    exact ⟨timed, ⟨ready, tFit, clear⟩⟩

/-- The scratch reset takes a prepared header and terminal precision state to
exactly the invariant consumed by the matrix counter. -/
noncomputable def clearFieldInTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (link : TerminalLink e) (s : RegisterState R) {M ε : ℚ} {p : Fin k × Fin l → ℚ}
    {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ} {penalty : ℚ × ℚ}
    (fixed : FixedWords e s n N J B) (terminal : BernsteinTerminalSetup.Ready link.terminal s p dx dy penalty ε N Q)
    (upper : s.bank (persistent (core e) .rewardUpper) = M)
    (denom : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1))
    (fit : BankFits B s) :
    let t := clearedFieldState e s
    (clearFieldRoutine solver e).Runs (memory solver s) (memory solver t) (clearFieldTime solver e B) ×
      PLift (FieldReady link t p dx dy penalty M ε n N J B Q ∧ BankFits B t ∧ (∀ r ∈ scratch e, t.bank r = 0)) := by
  unfold clearedFieldState clearFieldRoutine clearFieldTime
  with_reducible
    exact clearFieldAt (n := n) (N := N) (J := J) (B := B) (Q := Q) solver e (scratch e) rfl
      link s fixed terminal upper denom fit

/-- Reuse the actual decoded field routine with the fixed source and workspace state.
The remaining arguments are numeric input bounds and the initialized register layout. -/
noncomputable def matrixStepOfReady [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (link : TerminalLink e) (ix : Fin k) (iy : Fin l)
    (hn : 2 ≤ n) (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalty : ℚ × ℚ) (start : RegisterState R) (data : FieldReady link start p dx dy penalty M ε n N J B Q)
    (hN : 0 < N) (hε : 0 < ε) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hPHeight : ∀ z, BernsteinRatHeight (p z) Q) (hEHeight : BernsteinRatHeight ε Q)
    (capacity : (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.entries.length ≤ 2 ^ B)
    (zeroFits : BernsteinRatHeight 0 B) :
    let lp := (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded
    let H := BernsteinTerminalSetup.massHeight k l Q N
    let bits := binaryPrecision (ε / 64)
    LPFieldProducer.FieldStep solver (visit e) lp (prepare solver e ix iy)
      (encodeField (n := n) (N := N) (J := J) e ix iy B H bits)
      (LPFieldProducer.Retained (visit e) (MatrixParameter e) start.bank) B
      (fieldWidth solver e ix iy n B H bits) (fieldTime solver e ix iy n B H bits) := by
  intro lp H bits
  have selection := readySelection (n := n) (J := J) (B := B) link ix iy M ε p dx dy penalty
    hN hε hP hSum hPHeight hEHeight
  have first (s : RegisterState R) (h : LPFieldProducer.Retained (visit e) (MatrixParameter e) start.bank s) :=
    data.of_retained h
  refine matrixFieldProgram solver e ix iy hn M ε p dx dy penalty (MatrixParameter e) start.bank
    (fun s => FieldReady link s p dx dy penalty M ε n N J B Q) selection
    (fun s h => (first s h).fixed) ?_ ?_ capacity zeroFits ?_
  · intro i s ordinal fit h
    exact (first s h).encoderReady ((first s h).fixed.flatLoaded (i := i) ordinal fit)
  · intro r h
    refine ⟨h.1, ?_, ?_⟩
    · rintro rfl
      exact h.2 (List.mem_map_of_mem (by simp [counterWriteSlots]))
    · rintro rfl
      exact h.2 (List.mem_map_of_mem (by simp [counterWriteSlots]))
  · intro i valid s count fits h r outside
    have size : i < (n + 1) ^ dimension k l + paddedBernsteinRowCount k l n N J * ((n + 1) ^ dimension k l + 1) := by
      rwa [EncodedRationalLP.entries_length] at valid
    exact encodeField_preserves e ix iy H bits i s (first s h).fixed fits count.ordinal size outside

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
