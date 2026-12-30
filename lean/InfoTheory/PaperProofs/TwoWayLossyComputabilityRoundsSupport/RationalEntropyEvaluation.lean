import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalAtanhEvaluation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalBitLength

/-! # Executable entropy folds and their arithmetic budgets -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Evaluate the selected entropy endpoint and record the binary rational operations. -/
def rationalEntropyFoldUsing (exec : AtanhArithmeticStep → ℚ)
    (logs : ℕ → ℚ → ℚ × ℚ) (trace : ℕ → ℚ → List AtanhArithmeticStep)
    (bits : ℕ) (upper : Bool) : List ℚ → ℚ × List AtanhArithmeticStep
  | [] => (0, [])
  | q :: qs =>
    let tail := rationalEntropyFoldUsing exec logs trace bits upper qs
    if q ≤ 0 then tail
    else
      let endpoints := logs bits q
      let neg : AtanhArithmeticStep := ⟨.sub, 0, q⟩
      let weight : AtanhArithmeticStep := ⟨.mul, (exec neg), if upper then endpoints.1 else endpoints.2⟩
      let add : AtanhArithmeticStep := ⟨.add, (exec weight), tail.1⟩
      ((exec add), add :: weight :: neg :: trace bits q ++ tail.2)

abbrev rationalEntropyFold :=
  rationalEntropyFoldUsing AtanhArithmeticStep.value rationalLog2Evaluation rationalLog2Trace

theorem rationalEntropyFold_value (bits : ℕ) (upper : Bool) (qs : List ℚ) :
    (rationalEntropyFold bits upper qs).1 =
      (qs.map (if upper then entropyTermUpper bits else entropyTermLower bits)).sum := by
  induction qs with
  | nil => simp [rationalEntropyFold, rationalEntropyFoldUsing]
  | cons q qs ih =>
    cases upper <;> by_cases hq : q ≤ 0 <;>
      simp [rationalEntropyFold, rationalEntropyFoldUsing, entropyTermLower, entropyTermUpper, hq, ih, rationalLog2Evaluation_eq,
        AtanhArithmeticStep.value, AtanhOperation.eval]

theorem rationalEntropyFold_length (bits : ℕ) (upper : Bool) (qs : List ℚ) :
    (rationalEntropyFold bits upper qs).2.length ≤ qs.length * (rationalLog2ArithmeticBudget bits + 3) := by
  induction qs with
  | nil => simp [rationalEntropyFold, rationalEntropyFoldUsing]
  | cons q qs ih =>
    by_cases hq : q ≤ 0
    · simpa [rationalEntropyFold, rationalEntropyFoldUsing, hq, Nat.succ_mul] using
        ih.trans (Nat.le_add_right (qs.length * (rationalLog2ArithmeticBudget bits + 3)) _)
    · simp only [rationalEntropyFold, rationalEntropyFoldUsing, hq, ite_false, List.length_append, List.length_cons,
        rationalLog2Trace_length, Nat.succ_mul]
      simp only [rationalEntropyFold] at ih
      omega

private def jointMassList {k l : ℕ} (w : Fin k → Fin l → ℚ) : List ℚ :=
  List.ofFn (fun i : Fin (k * l) => rationalJoint w (finProdFinEquiv.symm i))


private def sumRationalMassUsing (exec : AtanhArithmeticStep → ℚ) : List ℚ → ℚ × List AtanhArithmeticStep
  | [] => (0, [])
  | q :: qs =>
    let tail := sumRationalMassUsing exec qs
    let add : AtanhArithmeticStep := ⟨.add, q, tail.1⟩
    ((exec add), add :: tail.2)

private abbrev sumRationalMass := sumRationalMassUsing AtanhArithmeticStep.value

private theorem sumRationalMass_spec (qs : List ℚ) :
    (sumRationalMass qs).1 = qs.sum ∧ (sumRationalMass qs).2.length = qs.length := by
  induction qs with
  | nil => simp [sumRationalMass, sumRationalMassUsing]
  | cons q qs ih => simp [sumRationalMass, sumRationalMassUsing, AtanhArithmeticStep.value, AtanhOperation.eval, ih.1, ih.2]

private def evaluateColumnsUsing {k l : ℕ} (exec : AtanhArithmeticStep → ℚ) (w : Fin k → Fin l → ℚ) :
    List (ℚ × List AtanhArithmeticStep) :=
  List.ofFn fun y => sumRationalMassUsing exec (List.ofFn fun x => w x y)

private def evaluateRowsUsing {k l : ℕ} (exec : AtanhArithmeticStep → ℚ) (w : Fin k → Fin l → ℚ) :
    List (ℚ × List AtanhArithmeticStep) :=
  List.ofFn fun x => sumRationalMassUsing exec (List.ofFn (w x))

private abbrev evaluateColumns {k l : ℕ} := @evaluateColumnsUsing k l AtanhArithmeticStep.value
private abbrev evaluateRows {k l : ℕ} := @evaluateRowsUsing k l AtanhArithmeticStep.value

private theorem evaluateColumns_value {k l : ℕ} (w : Fin k → Fin l → ℚ) :
    (evaluateColumns w).map Prod.fst = List.ofFn (rationalCol w) := by
  simp only [evaluateColumns, evaluateColumnsUsing, List.map_ofFn, Function.comp_def, (sumRationalMass_spec _).1,
    List.sum_ofFn]
  rfl

private theorem evaluateRows_value {k l : ℕ} (w : Fin k → Fin l → ℚ) :
    (evaluateRows w).map Prod.fst = List.ofFn (rationalRow w) := by
  simp only [evaluateRows, evaluateRowsUsing, List.map_ofFn, Function.comp_def, (sumRationalMass_spec _).1,
    List.sum_ofFn]
  rfl

private theorem evaluateColumns_count {k l : ℕ} (w : Fin k → Fin l → ℚ) :
    ((evaluateColumns w).flatMap Prod.snd).length = l * k := by
  simp only [evaluateColumns, evaluateColumnsUsing, List.length_flatMap, List.map_ofFn, Function.comp_apply,
    (sumRationalMass_spec _).2, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem evaluateRows_count {k l : ℕ} (w : Fin k → Fin l → ℚ) :
    ((evaluateRows w).flatMap Prod.snd).length = k * l := by
  simp only [evaluateRows, evaluateRowsUsing, List.length_flatMap, List.map_ofFn, Function.comp_apply,
    (sumRationalMass_spec _).2, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- Evaluate the three entropy sums for the upper terminal reward endpoint. -/
def residualEntropyEvaluationUsing {k l : ℕ} (exec : AtanhArithmeticStep → ℚ)
    (logs : ℕ → ℚ → ℚ × ℚ) (trace : ℕ → ℚ → List AtanhArithmeticStep) (bits : ℕ) (w : Fin k → Fin l → ℚ) :
    ℚ × List AtanhArithmeticStep :=
  let joint := rationalEntropyFoldUsing exec logs trace bits true (jointMassList w)
  let cols := evaluateColumnsUsing exec w
  let rows := evaluateRowsUsing exec w
  let col := rationalEntropyFoldUsing exec logs trace bits false (cols.map Prod.fst)
  let row := rationalEntropyFoldUsing exec logs trace bits false (rows.map Prod.fst)
  let twice : AtanhArithmeticStep := ⟨.mul, 2, joint.1⟩
  let removeCol : AtanhArithmeticStep := ⟨.sub, (exec twice), col.1⟩
  let removeRow : AtanhArithmeticStep := ⟨.sub, (exec removeCol), row.1⟩
  ((exec removeRow), removeRow :: removeCol :: twice :: joint.2 ++ col.2 ++ row.2 ++
    cols.flatMap Prod.snd ++ rows.flatMap Prod.snd)

abbrev residualEntropyEvaluation {k l : ℕ} :=
  @residualEntropyEvaluationUsing k l AtanhArithmeticStep.value rationalLog2Evaluation rationalLog2Trace

theorem residualEntropyEvaluation_value {k l : ℕ} (bits : ℕ) (w : Fin k → Fin l → ℚ) :
    (residualEntropyEvaluation bits w).1 = residualEntropyUpper bits w := by
  have hJ : ((jointMassList w).map (entropyTermUpper bits)).sum =
      finiteEntropyUpper bits (rationalJoint w) := by
    unfold jointMassList finiteEntropyUpper
    rw [List.map_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp (finProdFinEquiv : Fin k × Fin l ≃ Fin (k * l)).symm
      (fun z : Fin k × Fin l => entropyTermUpper bits (rationalJoint w z))
  have hC : ((List.ofFn (rationalCol w)).map (entropyTermLower bits)).sum =
      finiteEntropyLower bits (rationalCol w) := by
    simp [List.sum_ofFn, finiteEntropyLower]
  have hR : ((List.ofFn (rationalRow w)).map (entropyTermLower bits)).sum =
      finiteEntropyLower bits (rationalRow w) := by
    simp [List.sum_ofFn, finiteEntropyLower]
  simp only [residualEntropyEvaluation, residualEntropyEvaluationUsing, AtanhArithmeticStep.value, AtanhOperation.eval,
    evaluateColumns_value, evaluateRows_value, rationalEntropyFold_value, Bool.false_eq_true, ite_true, ite_false, hJ, hC, hR,
    residualEntropyUpper]

theorem residualEntropyEvaluation_length {k l : ℕ} (bits : ℕ) (w : Fin k → Fin l → ℚ) :
    (residualEntropyEvaluation bits w).2.length ≤ rationalEntropyArithmeticBudget k l bits := by
  have hJ := rationalEntropyFold_length bits true (jointMassList w)
  have hC := rationalEntropyFold_length bits false (List.ofFn (rationalCol w))
  have hR := rationalEntropyFold_length bits false (List.ofFn (rationalRow w))
  simp only [rationalEntropyFold, jointMassList, List.length_ofFn] at hJ hC hR
  simp only [residualEntropyEvaluation, residualEntropyEvaluationUsing, jointMassList, List.length_cons, List.length_append,
    evaluateColumns_value, evaluateRows_value, evaluateColumns_count, evaluateRows_count,
    rationalEntropyArithmeticBudget, Nat.add_mul]
  omega

private theorem sumRationalMass_height {B : ℕ} {qs : List ℚ} (h : ∀ q ∈ qs, BernsteinRatHeight q B) :
    BernsteinRatHeight (sumRationalMass qs).1 (qs.length * (B + 1)) ∧
      ∀ s ∈ (sumRationalMass qs).2, s.InputsFit (qs.length * (B + 1)) := by
  induction qs with
  | nil =>
    simp only [sumRationalMass, sumRationalMassUsing, List.length_nil, Nat.zero_mul, List.not_mem_nil, false_implies]
    exact ⟨BernsteinRatHeight.zero, fun _ => trivial⟩
  | cons q qs ih =>
    have hq := h q (by simp)
    obtain ⟨ht, hs⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hbound : (q :: qs).length * (B + 1) = qs.length * (B + 1) + (B + 1) := by
      rw [List.length_cons, Nat.succ_mul]
    rw [hbound]
    refine ⟨?_, ?_⟩
    · change BernsteinRatHeight (q + (sumRationalMass qs).1) _
      exact (hq.add ht).mono (by omega)
    · intro s hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨hq.mono (by omega), ht.mono (by omega)⟩
      · exact (hs s hmem).mono (by omega)

private theorem rationalEntropyFold_height {B : ℕ} {qs : List ℚ} (bits : ℕ) (upper : Bool)
    (h : ∀ q ∈ qs, BernsteinRatHeight q B) :
    let E := bits + 2 * B + 4
    BernsteinRatHeight (rationalEntropyFold bits upper qs).1 (qs.length * (E + 1)) ∧
      ∀ s ∈ (rationalEntropyFold bits upper qs).2,
        s.InputsFit (rationalLog2TraceHeight B bits + qs.length * (E + 1)) := by
  let E := bits + 2 * B + 4
  let L := rationalLog2TraceHeight B bits
  have hEB : B ≤ E := by dsimp [E]; omega
  change BernsteinRatHeight _ (qs.length * (E + 1)) ∧
    ∀ (s : AtanhArithmeticStep), s ∈ _ → s.InputsFit (L + qs.length * (E + 1))
  induction qs with
  | nil =>
    simp only [rationalEntropyFold, rationalEntropyFoldUsing, List.length_nil, Nat.zero_mul, List.not_mem_nil, false_implies]
    exact ⟨BernsteinRatHeight.zero, fun _ => trivial⟩
  | cons q qs ih =>
    obtain ⟨ht, hs⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hq := h q (by simp)
    have hbound : (q :: qs).length * (E + 1) = qs.length * (E + 1) + (E + 1) := by
      rw [List.length_cons, Nat.succ_mul]
    rw [hbound]
    by_cases hzero : q ≤ 0
    · simp only [rationalEntropyFold, rationalEntropyFoldUsing, hzero, ite_true]
      exact ⟨ht.mono (by omega), fun s hmem => (hs s hmem).mono (by omega)⟩
    · have hpos := lt_of_not_ge hzero
      have hent := log2Enclosure_encoding bits B hpos hq.1 hq.2
      have hlo : BernsteinRatHeight (rationalLog2Evaluation bits q).1 (bits + B + 4) := by
        rw [rationalLog2Evaluation_eq]
        exact ⟨hent.1, hent.2.1⟩
      have hhi : BernsteinRatHeight (rationalLog2Evaluation bits q).2 (bits + B + 4) := by
        rw [rationalLog2Evaluation_eq]
        exact hent.2.2
      have hlog : BernsteinRatHeight
          (if upper = true then (rationalLog2Evaluation bits q).1 else (rationalLog2Evaluation bits q).2)
          (bits + B + 4) := by
        split <;> assumption
      have hterm : BernsteinRatHeight
          (-q * (if upper = true then (rationalLog2Evaluation bits q).1 else
            (rationalLog2Evaluation bits q).2)) E := by
        apply (hq.neg.mul hlog).mono
        dsimp [E]
        omega
      simp only [rationalEntropyFold, rationalEntropyFoldUsing, hzero, ite_false]
      refine ⟨?_, ?_⟩
      · simpa only [AtanhArithmeticStep.value, AtanhOperation.eval, zero_sub] using
          (hterm.add ht).mono (show _ ≤ qs.length * (E + 1) + (E + 1) by dsimp [E]; omega)
      · intro s hmem
        simp only [List.mem_cons, List.mem_append, or_assoc] at hmem
        rcases hmem with rfl | rfl | rfl | hmem | hmem
        · simp only [AtanhArithmeticStep.InputsFit, AtanhArithmeticStep.value, AtanhOperation.eval, zero_sub]
          exact ⟨hterm.mono (by omega), ht.mono (by omega)⟩
        · simp only [AtanhArithmeticStep.InputsFit, AtanhArithmeticStep.value, AtanhOperation.eval, zero_sub]
          exact ⟨hq.neg.mono (by omega), hlog.mono (by dsimp [E]; omega)⟩
        · exact ⟨BernsteinRatHeight.zero.mono (Nat.zero_le _), hq.mono (by omega)⟩
        · exact (rationalLog2Trace_inputsFit hpos hq bits s hmem).mono (by dsimp [L]; omega)
        · exact (hs s hmem).mono (by omega)

def residualEntropyTraceHeight (k l bits B : ℕ) : ℕ :=
  let C := (k + l + 1) * (B + 1)
  rationalLog2TraceHeight C bits + residualEntropyHeight k l bits B + C + 3

/-- Operand heights include the marginal sums, logarithm expansions and accumulation. -/
theorem residualEntropyEvaluation_inputsFit {k l B : ℕ} (bits : ℕ) (w : Fin k → Fin l → ℚ)
    (h : ∀ x y, BernsteinRatHeight (w x y) B) :
    ∀ s ∈ (residualEntropyEvaluation bits w).2, s.InputsFit (residualEntropyTraceHeight k l bits B) := by
  let C := (k + l + 1) * (B + 1)
  let E := bits + 2 * C + 4
  let M := residualEntropyHeight k l bits B
  let L := rationalLog2TraceHeight C bits
  have hBC : B ≤ C := by
    exact (Nat.le_succ B).trans (by
      simpa only [one_mul] using Nat.mul_le_mul_right (B + 1) (show 1 ≤ k + l + 1 by omega))
  have hCk : k * (B + 1) ≤ C := Nat.mul_le_mul_right _ (by omega)
  have hCl : l * (B + 1) ≤ C := Nat.mul_le_mul_right _ (by omega)
  have hCcol (y : Fin l) := sumRationalMass_height (qs := List.ofFn fun x => w x y) (fun q hq => by
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hq
    exact h x y)
  have hCrow (x : Fin k) := sumRationalMass_height (qs := List.ofFn (w x)) (fun q hq => by
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hq
    exact h x y)
  have hcolq (q : ℚ) (hq : q ∈ (evaluateColumns w).map Prod.fst) : BernsteinRatHeight q C := by
    rw [evaluateColumns, evaluateColumnsUsing, List.map_ofFn] at hq
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hq
    exact (hCcol y).1.mono (by simpa only [List.length_ofFn] using hCk)
  have hrowq (q : ℚ) (hq : q ∈ (evaluateRows w).map Prod.fst) : BernsteinRatHeight q C := by
    rw [evaluateRows, evaluateRowsUsing, List.map_ofFn] at hq
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hq
    exact (hCrow x).1.mono (by simpa only [List.length_ofFn] using hCl)
  obtain ⟨hj, hjTrace⟩ := rationalEntropyFold_height bits true
    (qs := jointMassList w) (fun q hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact (h _ _).mono hBC)
  obtain ⟨hc, hcTrace⟩ := rationalEntropyFold_height bits false hcolq
  obtain ⟨hr, hrTrace⟩ := rationalEntropyFold_height bits false hrowq
  simp only [jointMassList, evaluateColumns, evaluateColumnsUsing, evaluateRows, evaluateRowsUsing, List.length_ofFn, List.length_map] at hj hc hr hjTrace hcTrace hrTrace
  have hj' : BernsteinRatHeight _ (k * l * (E + 1)) := hj
  have hc' : BernsteinRatHeight _ (l * (E + 1)) := hc
  have hr' : BernsteinRatHeight _ (k * (E + 1)) := hr
  have hsum : M = k * l * (E + 1) + l * (E + 1) + k * (E + 1) + 3 := by
    unfold M residualEntropyHeight E C
    ring
  have hjB : k * l * (E + 1) ≤ M := by rw [hsum]; omega
  have hcB : l * (E + 1) ≤ M := by rw [hsum]; omega
  have hrB : k * (E + 1) ≤ M := by rw [hsum]; omega
  have htwo : BernsteinRatHeight (2 : ℚ) 1 :=
    BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
  have hcomb : 1 + k * l * (E + 1) + l * (E + 1) + 1 ≤ M := by rw [hsum]; omega
  intro s hs
  change s.InputsFit (L + M + C + 3)
  simp only [residualEntropyEvaluation, residualEntropyEvaluationUsing, List.mem_cons, List.mem_append, or_assoc] at hs
  rcases hs with rfl | rfl | rfl | hs | hs | hs | hs | hs
  · exact ⟨((htwo.mul hj').sub hc').mono (by omega), hr'.mono (by omega)⟩
  · exact ⟨(htwo.mul hj').mono (by omega), hc'.mono (by omega)⟩
  · exact ⟨htwo.mono (by omega), hj'.mono (by omega)⟩
  · exact (hjTrace s hs).mono (show L + k * l * (E + 1) ≤ _ by omega)
  · exact (hcTrace s hs).mono (show L + l * (E + 1) ≤ _ by omega)
  · exact (hrTrace s hs).mono (show L + k * (E + 1) ≤ _ by omega)
  · obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hc
    exact ((hCcol y).2 s hs).mono (by rw [List.length_ofFn]; omega)
  · obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hr
    exact ((hCrow x).2 s hs).mono (by rw [List.length_ofFn]; omega)

theorem rationalEntropyFoldUsing_value_eq (exec : AtanhArithmeticStep → ℚ)
    (logs : ℕ → ℚ → ℚ × ℚ) (trace : ℕ → ℚ → List AtanhArithmeticStep)
    (he : exec = AtanhArithmeticStep.value) (hl : logs = rationalLog2Evaluation)
    (bits : ℕ) (upper : Bool) (qs : List ℚ) :
    (rationalEntropyFoldUsing exec logs trace bits upper qs).1 =
      (rationalEntropyFold bits upper qs).1 := by
  subst exec logs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases hq : q ≤ 0 <;> simp [rationalEntropyFoldUsing, rationalEntropyFold, hq, ih]

/-- Replacing the arithmetic and logarithm routines preserves the terminal entropy value. -/
theorem residualEntropyEvaluationUsing_value_eq {k l : ℕ} (exec : AtanhArithmeticStep → ℚ)
    (logs : ℕ → ℚ → ℚ × ℚ) (trace : ℕ → ℚ → List AtanhArithmeticStep)
    (he : exec = AtanhArithmeticStep.value) (hl : logs = rationalLog2Evaluation)
    (bits : ℕ) (w : Fin k → Fin l → ℚ) :
    (residualEntropyEvaluationUsing exec logs trace bits w).1 = residualEntropyUpper bits w := by
  subst exec logs
  rw [← residualEntropyEvaluation_value]
  simp only [residualEntropyEvaluation, residualEntropyEvaluationUsing,
    rationalEntropyFoldUsing_value_eq _ _ _ rfl rfl]


end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
