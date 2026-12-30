import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSelection

/-! # Ordered positive-minimum visits for the exact distortion relaxation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPositiveMinimum

open RationalRegisters TimedTransducer

/-- The accumulator uses zero until it encounters a strictly positive field. -/
def visit (best current : ℚ) : ℚ :=
  if 0 < current then if current ≤ best ∨ best = 0 then current else best else best

private theorem visit_of_best_pos {best current : ℚ} (hBest : 0 < best) :
    visit best current = if 0 < current then min best current else best := by
  by_cases hq : 0 < current
  · by_cases hl : current ≤ best
    · simp [visit, hq, hl]
    · simp [visit, hq, hl, hBest.ne', min_eq_left (le_of_not_ge hl)]
  · simp [visit, hq]

private theorem fold_of_best_pos (words : List ℚ) (best : ℚ) (hBest : 0 < best) :
    words.foldl visit best = (words.filter (fun a => decide (0 < a))).foldl min best := by
  induction words generalizing best with
  | nil => rfl
  | cons q more ih =>
    rw [List.foldl_cons, visit_of_best_pos hBest]
    by_cases hq : 0 < q
    · simpa [hq] using ih (min best q) (lt_min hBest hq)
    · simpa [hq] using ih best hBest

private theorem fold_of_empty (words : List ℚ) :
    words.foldl visit 0 = ((words.filter (fun a => decide (0 < a))).min?).getD 0 := by
  induction words with
  | nil => rfl
  | cons q more ih =>
    rw [List.foldl_cons]
    by_cases hq : 0 < q
    · simp only [visit, hq, ite_true, or_true, List.filter_cons, decide_true, List.min?_cons', Option.getD_some]
      exact fold_of_best_pos more q hq
    · simpa [visit, hq] using ih

/-- The zero sentinel is replaced by one only if the input has no positive entry. -/
theorem scan_exact (words : List ℚ) :
    let best := words.foldl visit 0
    (if best = 0 then 1 else best) = leastPositiveOrOne words := by
  simp only [fold_of_empty, leastPositiveOrOne]
  cases h : (words.filter fun a => decide (0 < a)).min? with
  | none => simp
  | some q =>
    have hq : 0 < q := by simpa using (List.mem_filter.mp (List.min?_mem h)).2
    simp [hq.ne']

section FixedAlphabet

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The positive branch compares the new field with the current minimum. -/
def differenceInstruction (source best difference : R) : Instruction R :=
  ⟨.sub, best, source, difference⟩

/-- An already loaded positive field first tests the comparison, then fills an
empty accumulator. Both branches copy the canonical field without recoding it. -/
def positiveVisitRoutine (solver : KhachiyanBinarySolver) (source best difference : R)
    (separate : source ≠ best) : Routine (Alphabet solver R) :=
  let compare := compileInstruction solver (differenceInstruction source best difference)
  let choose := selectRegister solver difference source best separate
  let fillEmpty := OrderingGuard.routine (copyRoutine (registerCopyLayout solver source best separate))
    (slot best) (Equiv.refl Bool) OrderingGuard.isZero
  compare.followedBy (choose.followedBy fillEmpty)

/-- Skip all arithmetic and preserve every tape for a nonpositive input field. -/
def visitRoutine (solver : KhachiyanBinarySolver) (source best difference : R)
    (separate : source ≠ best) : Routine (Alphabet solver R) :=
  PositiveGuard.routine (positiveVisitRoutine solver source best difference separate) (slot source) (Equiv.refl Bool)

private def tested (source best difference : R) (s : RegisterState R) : RegisterState R :=
  s.next (differenceInstruction source best difference)

private def chosen (source best difference : R) (s : RegisterState R) : RegisterState R :=
  let next := tested source best difference s
  if 0 ≤ next.bank difference then replaceRegister next source best else next

/-- The ambient bank includes the exact previous operands and the mutable comparison slot. -/
def visitState (source best difference : R) (s : RegisterState R) : RegisterState R :=
  if 0 < s.bank source then
    let next := chosen source best difference s
    if next.bank best = 0 then replaceRegister next source best else next
  else s

omit [Fintype R] in
theorem visitState_value {source best difference : R} (_hSB : source ≠ best)
    (hSD : source ≠ difference) (hBD : best ≠ difference) (s : RegisterState R) :
    (visitState source best difference s).bank best = visit (s.bank best) (s.bank source) := by
  by_cases hp : 0 < s.bank source
  · have hSub : (tested source best difference s).bank difference = s.bank best - s.bank source := by
      simp [tested, RegisterState.next, differenceInstruction, Instruction.execute, AtanhOperation.eval]
    have hScanS : (tested source best difference s).bank source = s.bank source := by
      simp [tested, RegisterState.next, differenceInstruction, Instruction.execute, Function.update, hSD]
    have hScanB : (tested source best difference s).bank best = s.bank best := by
      simp [tested, RegisterState.next, differenceInstruction, Instruction.execute, Function.update, hBD]
    by_cases hcompare : s.bank source ≤ s.bank best
    · have hc : 0 ≤ s.bank best - s.bank source := sub_nonneg.mpr hcompare
      simp [visitState, visit, hp, chosen, hSub, hc, hcompare, replaceRegister, hScanS, hp.ne']
    · have hc : ¬ 0 ≤ s.bank best - s.bank source := fun h => hcompare (sub_nonneg.mp h)
      by_cases hb : s.bank best = 0 <;>
        simp [visitState, visit, hp, chosen, hSub, hc, hcompare, hb, replaceRegister, hScanS, hScanB, not_le_of_gt hp]
  · simp [visitState, visit, hp]

private theorem canonicalLength_le {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    (encodeRational q).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le

/-- Each visit takes at most one rational subtraction and two width-bounded
copies. The guards include the cost of reading and restoring their test fields. -/
def visitInTime (solver : KhachiyanBinarySolver) {source best difference : R}
    (hSB : source ≠ best) (hSD : source ≠ difference) (hBD : best ≠ difference)
    (s : RegisterState R) {B : ℕ} (hFit : Fits B (differenceInstruction source best difference) s) :
    (visitRoutine solver source best difference hSB).Runs (memory solver s)
      (memory solver (visitState source best difference s))
      (stepBudget solver B + 2 * (3 * (4 * B + 7) + 6) + 3) := by
  let compare := differenceInstruction source best difference
  let next := tested source best difference s
  let pick := chosen source best difference s
  let copy := copyRoutine (registerCopyLayout solver source best hSB)
  let final := if pick.bank best = 0 then replaceRegister pick source best else pick
  have hNextSource : next.bank source = s.bank source := by
    simp [next, tested, RegisterState.next, differenceInstruction, Instruction.execute, Function.update, hSD]
  have hNextBest : next.bank best = s.bank best := by
    simp [next, tested, RegisterState.next, differenceInstruction, Instruction.execute, Function.update, hBD]
  have hBest : BernsteinRatHeight (s.bank best) B := hFit.1
  have hSource : BernsteinRatHeight (s.bank source) B := hFit.2.1
  have hw₁ := canonicalLength_le hSource
  have hw₂ := canonicalLength_le hBest
  have hp₁ : pick.bank source = s.bank source := by
    change (if 0 ≤ next.bank difference then replaceRegister next source best else next).bank source = _
    split <;> simp [replaceRegister, Function.update, hSB, hNextSource]
  have hp₂ : BernsteinRatHeight (pick.bank best) B := by
    change BernsteinRatHeight ((if 0 ≤ next.bank difference then replaceRegister next source best else next).bank best) B
    split
    · simpa [replaceRegister, hNextSource] using hSource
    · simpa [hNextBest] using hBest
  have hw₃ := canonicalLength_le hp₂
  have hCompare := instructionInTime solver compare s hFit.1 hFit.2.1
  have hCast : (compileInstruction solver compare).Runs (memory solver s) (memory solver next)
      (stepBudget solver B) := enlargeTime hCompare (instructionCost_le solver hFit)
  have hChoose := selectRegisterInTime solver difference hSB next
  have hSelect : (selectRegister solver difference source best hSB).Runs (memory solver next) (memory solver pick)
      (3 * (4 * B + 7) + 6) := by
    refine enlargeTime hChoose ?_
    rw [hNextBest, hNextSource]
    omega
  have hWord : memory solver pick (slot (solver := solver) best) =
      (encodeRational (pick.bank best)).map (Equiv.refl Bool).symm := by simp
  have hCopy := OrderingGuard.inTime copy (slot (solver := solver) best) (Equiv.refl Bool) OrderingGuard.isZero
    hWord (fun _ => registerCopyInTime solver hSB pick)
  have hFinal : (OrderingGuard.routine copy (slot best) (Equiv.refl Bool) OrderingGuard.isZero).Runs
      (memory solver pick) (memory solver final) (3 * (4 * B + 7) + 6) := by
    dsimp only [final]
    rw [apply_ite (memory solver)]
    simp only [OrderingGuard.isZero_iff] at hCopy
    refine enlargeTime hCopy ?_
    rw [hp₁]
    omega
  have hVisit : (positiveVisitRoutine solver source best difference hSB).Runs (memory solver s)
      (memory solver final) (stepBudget solver B + 2 * (3 * (4 * B + 7) + 6)) :=
    enlargeTime (Routine.followedByInTime _ _ hCast (Routine.followedByInTime _ _ hSelect hFinal)) (by omega)
  have hInput : memory solver s (slot (solver := solver) source) =
      (encodeRational (s.bank source)).map (Equiv.refl Bool).symm := by simp
  have hRun := PositiveGuard.inTime (positiveVisitRoutine solver source best difference hSB)
    (slot (solver := solver) source) (Equiv.refl Bool) hInput (fun _ => hVisit)
  unfold visitState
  rw [apply_ite (memory solver)]
  exact hRun

omit [Fintype R] in
/-- The only data fields changed by one visit are the minimum and the scratch difference. -/
theorem visitState_other {source best difference r : R} (hRB : r ≠ best) (hRD : r ≠ difference)
    (s : RegisterState R) : (visitState source best difference s).bank r = s.bank r := by
  unfold visitState
  split
  · dsimp only
    split
    · simp only [replaceRegister, Function.update_of_ne hRB]
      dsimp only [chosen]
      split <;> simp [replaceRegister, tested, RegisterState.next, differenceInstruction,
        Instruction.execute, Function.update, hRB, hRD]
    · dsimp only [chosen]
      split <;> simp [replaceRegister, tested, RegisterState.next, differenceInstruction,
        Instruction.execute, Function.update, hRB, hRD]
  · rfl

/-- Each source position is distinct from both writable data fields. -/
def Source (best difference : R) := {r : R // r ≠ best ∧ r ≠ difference}

def scanState {best difference : R} (sources : List (Source best difference)) (s : RegisterState R) :
    RegisterState R :=
  sources.foldl (fun current r => visitState r.val best difference current) s

omit [Fintype R] in
theorem scanState_best {best difference : R} (hBD : best ≠ difference)
    (sources : List (Source best difference)) (s : RegisterState R) :
    (scanState sources s).bank best = (sources.map (fun r => s.bank r.val)).foldl visit (s.bank best) := by
  induction sources generalizing s with
  | nil => rfl
  | cons r rest ih =>
    rw [scanState, List.foldl_cons]
    change (scanState rest (visitState r.val best difference s)).bank best = _
    rw [ih, visitState_value r.property.1 r.property.2 hBD, List.map_cons, List.foldl_cons]
    congr 1
    exact List.map_congr_left (fun t _ => visitState_other t.property.1 t.property.2 s)

omit [Fintype R] in
/-- Running the row-ordered scan from its canonical zero accumulator and then
replacing a surviving zero by one gives precisely the specified positive minimum. -/
theorem scanState_minimum {best difference : R} (hBD : best ≠ difference)
    (sources : List (Source best difference)) (s : RegisterState R) (hStart : s.bank best = 0) :
    (if (scanState sources s).bank best = 0 then 1 else (scanState sources s).bank best) =
      leastPositiveOrOne (sources.map (fun r => s.bank r.val)) := by
  rw [scanState_best hBD, hStart]
  exact scan_exact _

private def FitsScan (B : ℕ) (_best difference : R) (s : RegisterState R) : Prop :=
  (∀ r, r ≠ difference → BernsteinRatHeight (s.bank r) B) ∧
    BernsteinRatHeight (s.bank difference) (2 * B + 1) ∧
    ∀ side, (s.held side).length ≤ 4 * B + 7

omit [Fintype R] in
private theorem visitState_fit {best difference : R} (hBD : best ≠ difference)
    (source : Source best difference) {s : RegisterState R} {B : ℕ}
    (h : FitsScan B best difference s) : FitsScan B best difference (visitState source.val best difference s) := by
  let r := source.val
  have hr := h.1 r source.property.2
  have hb := h.1 best hBD
  have hBest : BernsteinRatHeight ((visitState r best difference s).bank best) B := by
    rw [visitState_value source.property.1 source.property.2 hBD]
    unfold visit
    split_ifs <;> assumption
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    by_cases hBest' : t = best
    · subst t
      exact hBest
    · rw [visitState_other hBest' ht]
      exact h.1 t ht
  · unfold visitState
    split
    · dsimp only
      split <;> dsimp only [chosen] <;> split <;>
        simpa [replaceRegister, tested, RegisterState.next, differenceInstruction, Instruction.execute,
          Function.update, Ne.symm hBD, AtanhOperation.eval, two_mul] using hb.sub hr
    · exact h.2.1
  · intro side
    unfold visitState
    split
    · dsimp only
      split <;> dsimp only [chosen] <;> split <;> cases side <;>
        simp only [replaceRegister, tested, RegisterState.next, differenceInstruction,
          RationalPrimitiveTemplate.operands] <;> first | exact canonicalLength_le hb | exact canonicalLength_le hr
    · exact h.2.2 side

def scanRoutine (solver : KhachiyanBinarySolver) {best difference : R}
    (sources : List (Source best difference)) : Routine (Alphabet solver R) :=
  Routine.sequence (fun r => visitRoutine solver r.val best difference r.property.1) sources

/-- With a fixed table layout the scan time is bounded by the number of entries
times a single polynomial in the canonical word width. -/
def scanInTime (solver : KhachiyanBinarySolver) {best difference : R} (hBD : best ≠ difference)
    (sources : List (Source best difference)) (s : RegisterState R) {B : ℕ}
    (hBank : ∀ r, r ≠ difference → BernsteinRatHeight (s.bank r) B)
    (hDiff : BernsteinRatHeight (s.bank difference) (2 * B + 1))
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    let W := 2 * B + 1
    let time := stepBudget solver W + 2 * (3 * (4 * W + 7) + 6) + 3
    (scanRoutine solver sources).Runs (memory solver s) (memory solver (scanState sources s))
      (sources.length * time + 1) := by
  let W := 2 * B + 1
  let time := stepBudget solver W + 2 * (3 * (4 * W + 7) + 6) + 3
  have hBW : B ≤ W := by dsimp [W]; omega
  have hRun : ∀ (sources : List (Source best difference)) (s : RegisterState R), FitsScan B best difference s →
      (scanRoutine solver sources).Runs (memory solver s) (memory solver (scanState sources s))
        (sources.length * time + 1) := by
    intro sources
    induction sources with
    | nil =>
      intro s _
      simpa only [scanRoutine, Routine.sequence, scanState, List.foldl_nil, List.length_nil,
        Nat.zero_mul, Nat.zero_add] using Routine.idleInTime (memory solver s)
    | cons r rest ih =>
      intro s hs
      have hFit : Fits W (differenceInstruction r.val best difference) s :=
        ⟨(hs.1 best hBD).mono hBW, (hs.1 r.val r.property.2).mono hBW, hs.2.1,
          fun side => (hs.2.2 side).trans (by omega)⟩
      have first := visitInTime solver r.property.1 r.property.2 hBD s hFit
      have last := ih (visitState r.val best difference s) (visitState_fit hBD r hs)
      exact enlargeTime (Routine.followedByInTime _ _ first last) (by
        simp only [List.length_cons, Nat.succ_mul, time]
        omega)
  exact hRun sources s ⟨hBank, hDiff, hHeld⟩

omit [Fintype R] in
theorem scanState_other {best difference r : R} (hRB : r ≠ best) (hRD : r ≠ difference)
    (sources : List (Source best difference)) (s : RegisterState R) :
    (scanState sources s).bank r = s.bank r := by
  induction sources generalizing s with
  | nil => rfl
  | cons t rest ih =>
    change (scanState rest (visitState t.val best difference s)).bank r = s.bank r
    exact (ih _).trans (visitState_other hRB hRD s)

omit [Fintype R] in
private theorem scanState_fit {best difference : R} (hBD : best ≠ difference)
    (sources : List (Source best difference)) {s : RegisterState R} {B : ℕ} (h : FitsScan B best difference s) :
    FitsScan B best difference (scanState sources s) := by
  induction sources generalizing s with
  | nil => exact h
  | cons r rest ih => exact ih (visitState_fit hBD r h)

/-- Scan a distortion table only when its original target is exactly zero. -/
def activeScanRoutine (solver : KhachiyanBinarySolver) (target : R) {best difference : R}
    (sources : List (Source best difference)) : Routine (Alphabet solver R) :=
  OrderingGuard.routine (scanRoutine solver sources) (slot target) (Equiv.refl Bool) OrderingGuard.isZero

def activeScanState (target : R) {best difference : R} (sources : List (Source best difference))
    (s : RegisterState R) : RegisterState R := if s.bank target = 0 then scanState sources s else s

omit [Fintype R] in
private theorem activeScanState_fit (target : R) {best difference : R} (hBD : best ≠ difference)
    (sources : List (Source best difference)) {s : RegisterState R} {B : ℕ} (h : FitsScan B best difference s) :
    FitsScan B best difference (activeScanState target sources s) := by
  unfold activeScanState
  split
  · exact scanState_fit hBD sources h
  · exact h

private def visitBudget (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  let W := 2 * B + 1
  stepBudget solver W + 2 * (3 * (4 * W + 7) + 6) + 3

def activeScanInTime (solver : KhachiyanBinarySolver) (target : R) {best difference : R} (hBD : best ≠ difference)
    (sources : List (Source best difference)) (s : RegisterState R) {B : ℕ}
    (hBank : ∀ r, r ≠ difference → BernsteinRatHeight (s.bank r) B)
    (hDiff : BernsteinRatHeight (s.bank difference) (2 * B + 1))
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    (activeScanRoutine solver target sources).Runs (memory solver s)
      (memory solver (activeScanState target sources s)) ((sources.length * visitBudget solver B + 1) + 3) := by
  have word : memory solver s (slot (solver := solver) target) =
      (encodeRational (s.bank target)).map (Equiv.refl Bool).symm := by simp
  have run := OrderingGuard.inTime (scanRoutine solver sources) (slot (solver := solver) target) (Equiv.refl Bool)
    OrderingGuard.isZero word (fun _ => scanInTime solver hBD sources s hBank hDiff hHeld)
  rw [activeScanState, apply_ite (memory solver)]
  simpa only [activeScanRoutine, OrderingGuard.isZero_iff, visitBudget] using run

/-- The two active tables are scanned in source order. The accumulator and
cached operands from the first scan are the actual inputs to the second. -/
def activeDistortionsInTime (solver : KhachiyanBinarySolver) (first second : R) {best difference : R}
    (hBD : best ≠ difference) (left right : List (Source best difference)) (s : RegisterState R) {B : ℕ}
    (hBank : ∀ r, r ≠ difference → BernsteinRatHeight (s.bank r) B)
    (hDiff : BernsteinRatHeight (s.bank difference) (2 * B + 1))
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    ((activeScanRoutine solver first left).followedBy (activeScanRoutine solver second right)).Runs (memory solver s)
      (memory solver (activeScanState second right (activeScanState first left s)))
      (((left.length * visitBudget solver B + 1) + 3) + ((right.length * visitBudget solver B + 1) + 3)) := by
  have hNext := activeScanState_fit first hBD left ⟨hBank, hDiff, hHeld⟩
  exact Routine.followedByInTime _ _ (activeScanInTime solver first hBD left s hBank hDiff hHeld)
    (activeScanInTime solver second hBD right _ hNext.1 hNext.2.1 hNext.2.2)

omit [Fintype R] in
/-- The selected source fields are exactly the concatenation used in the
distortion lower cutoff. -/
theorem activeDistortions_state (first second : R) {best difference : R} (left right : List (Source best difference))
    (s : RegisterState R) (hSB : second ≠ best) (hSD : second ≠ difference) :
    activeScanState second right (activeScanState first left s) =
      scanState ((if s.bank first = 0 then left else []) ++ (if s.bank second = 0 then right else [])) s := by
  have hSecond : (activeScanState first left s).bank second = s.bank second := by
    unfold activeScanState
    split
    · exact scanState_other hSB hSD left s
    · rfl
  change (if (activeScanState first left s).bank second = 0 then
    scanState right (activeScanState first left s) else activeScanState first left s) = _
  rw [hSecond]
  by_cases h₁ : s.bank first = 0 <;> by_cases h₂ : s.bank second = 0 <;>
    simp [activeScanState, h₁, h₂, scanState, List.foldl_append]

omit [Fintype R] in
theorem scanState_bounds {best difference : R} (hBD : best ≠ difference)
    (sources : List (Source best difference)) (s : RegisterState R) {B : ℕ}
    (hBank : ∀ r, r ≠ difference → BernsteinRatHeight (s.bank r) B)
    (hDiff : BernsteinRatHeight (s.bank difference) (2 * B + 1))
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    let out := scanState sources s
    (∀ r, r ≠ difference → BernsteinRatHeight (out.bank r) B) ∧
      BernsteinRatHeight (out.bank difference) (2 * B + 1) ∧
      ∀ side, (out.held side).length ≤ 4 * B + 7 :=
  scanState_fit hBD sources ⟨hBank, hDiff, hHeld⟩

omit [Fintype R] in
theorem activeDistortions_bounds (first second : R) {best difference : R} (hBD : best ≠ difference)
    (left right : List (Source best difference)) (s : RegisterState R) {B : ℕ}
    (hBank : ∀ r, r ≠ difference → BernsteinRatHeight (s.bank r) B)
    (hDiff : BernsteinRatHeight (s.bank difference) (2 * B + 1))
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    let out := activeScanState second right (activeScanState first left s)
    (∀ r, r ≠ difference → BernsteinRatHeight (out.bank r) B) ∧
      BernsteinRatHeight (out.bank difference) (2 * B + 1) ∧
      ∀ side, (out.held side).length ≤ 4 * B + 7 :=
  activeScanState_fit second hBD right (activeScanState_fit first hBD left ⟨hBank, hDiff, hHeld⟩)

end FixedAlphabet
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPositiveMinimum
