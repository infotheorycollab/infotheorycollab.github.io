import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvatureVisit

/-! # Static traversal and physical contraction of the Bernstein Hessian -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureExecution

open DyadicRounding (ins next_eq next_ne)
open BernsteinHessianFactors

variable {R : Type} [DecidableEq R] [Fintype R] {d b : ℕ}

def sites (d b : ℕ) : List (Site d b) :=
  (List.finRange b).flatMap (fun r =>
    (List.finRange b).flatMap (fun s => (List.finRange d).map (fun i => (r, s, i))))

theorem mem_sites (p : Site d b) : p ∈ sites d b := by
  obtain ⟨r, s, i⟩ := p
  exact List.mem_flatMap.mpr ⟨r, by simp, List.mem_flatMap.mpr ⟨s, by simp, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩⟩

noncomputable def stencilState (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (order : List (Site d b)) (s : RegisterState R) : RegisterState R :=
  order.foldl (fun t p => siteResult a ι p t n (j p.2.2).val) s

def traceWidth (ι : Fin b → Fin d) (n : ℕ) : List (Site d b) → ℕ → ℕ
  | [], B => B
  | p :: tail, B => traceWidth ι n tail (siteWidth (kind ι p) (reduced n ι p) B)

def traceTime (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d) (n : ℕ) : List (Site d b) → ℕ → ℕ
  | [], _ => 1
  | p :: tail, B => siteTime solver (kind ι p) (reduced n ι p) B +
    traceTime solver ι n tail (siteWidth (kind ι p) (reduced n ι p) B)

structure StencilTrace (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d)
    {n : ℕ} (j : BernsteinLPColumn d n) (order : List (Site d b)) (s : RegisterState R) (B : ℕ)
    (x : Fin d → ℚ) (v : Fin b → ℚ) where
  run : (Routine.sequence (siteRoutine solver a ι) order).Runs
    (memory solver s) (memory solver (stencilState a ι j order s)) (traceTime solver ι n order B)
  fits : BankFits (traceWidth ι n order B) (stencilState a ι j order s)
  inputs : Inputs a (stencilState a ι j order s) n j x v
  exact_factors : ∀ p, (stencilState a ι j order s).bank (a (factor p)) =
    if p ∈ order then stencilWeight n (ι p.1) (ι p.2.1) p.2.2 (j p.2.2).val (x p.2.2) else s.bank (a (factor p))

private theorem factor_injective : Function.Injective (factor : Site d b → Field d b) := by
  intro p q h
  exact Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))

noncomputable def stencilInTime (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d)
    (order : List (Site d b)) {n B : ℕ} {j : BernsteinLPColumn d n} {s : RegisterState R}
    {x : Fin d → ℚ} {v : Fin b → ℚ} (h : Inputs a s n j x v) (hn : 2 ≤ n) (fit : BankFits B s) :
    StencilTrace solver a ι j order s B x v := by
  induction order generalizing s B with
  | nil =>
    exact ⟨Routine.idleInTime _, fit, h, fun p => by simp [stencilState]⟩
  | cons p tail ih =>
    let first := siteInTime solver a ι p h hn fit
    let nxt := siteResult a ι p s n (j p.2.2).val
    let rest := ih (s := nxt) (preserved_inputs h ι p) first.fits
    refine ⟨Routine.followedByInTime _ _ first.run rest.run, rest.fits, rest.inputs, ?_⟩
    intro q
    change (stencilState a ι j tail nxt).bank (a (factor q)) = _
    rw [rest.exact_factors]
    by_cases ht : q ∈ tail
    · simp [ht]
    · by_cases he : q = p
      · subst q
        simpa only [ht, ite_false, List.mem_cons_self, ite_true] using first.exact_factor
      · have hd : a (factor q) ≠ a (factor p) := fun eq => he (factor_injective (a.injective eq))
        have hw : ∀ f, a (factor q) ≠ stencilAddress a f := by
          intro f eq
          exact Sum.inr_ne_inl (Sum.inr.inj (a.injective eq))
        simpa [ht, he] using site_preserves a ι p s n (j p.2.2).val (a (factor q)) hw hd

omit [Fintype R] in
private theorem stencil_preservesOutside (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (order : List (Site d b)) (s : RegisterState R) (r : R)
    (hr : ∀ f, r ≠ a f) : (stencilState a ι j order s).bank r = s.bank r := by
  induction order generalizing s with
  | nil => rfl
  | cons p tail ih =>
    exact (ih _).trans (site_preserves a ι p s n (j p.2.2).val r (fun f => hr (stencil f)) (hr (factor p)))

private def directionInstruction (a : Field d b ↪ R) (i : Fin b) : Instruction R :=
  ins a .mul (literal 1) (direction i) (contraction (BernsteinCurvatureContraction.vector i))

def directionsCode (a : Field d b ↪ R) : List (Instruction R) :=
  (List.finRange b).map (directionInstruction a)

omit [Fintype R] in
private theorem copy_directions (a : Field d b ↪ R) (order : List (Fin b)) (s : RegisterState R)
    (hOne : s.bank (a (literal 1)) = 1) (i : Fin b) :
    (sequenceResult (order.map (directionInstruction a)) s).bank
      (a (contraction (BernsteinCurvatureContraction.vector i))) =
      if i ∈ order then s.bank (a (direction i)) else s.bank (a (contraction (BernsteinCurvatureContraction.vector i))) := by
  induction order generalizing s with
  | nil => rfl
  | cons j tail ih =>
    let t := s.next (directionInstruction a j)
    have ho : t.bank (a (literal 1)) = 1 :=
      (next_ne a .mul (literal 1) (direction j) (contraction (BernsteinCurvatureContraction.vector j))
        (literal 1) s Sum.inl_ne_inr).trans hOne
    have hDir : t.bank (a (direction i)) = s.bank (a (direction i)) :=
      next_ne a .mul (literal 1) (direction j) (contraction (BernsteinCurvatureContraction.vector j))
        (direction i) s Sum.inl_ne_inr
    change (sequenceResult (tail.map (directionInstruction a)) t).bank _ = _
    rw [ih t ho, hDir]
    by_cases ht : i ∈ tail
    · simp [ht]
    · by_cases he : i = j
      · subst i
        have hValue : t.bank (a (contraction (BernsteinCurvatureContraction.vector j))) = s.bank (a (direction j)) := by
          change (s.next (ins a .mul (literal 1) (direction j) (contraction (BernsteinCurvatureContraction.vector j)))).bank _ = _
          rw [next_eq]
          change s.bank (a (literal 1)) * s.bank (a (direction j)) = _
          rw [hOne, one_mul]
        simp [ht, hValue]
      · have hKeep : t.bank (a (contraction (BernsteinCurvatureContraction.vector i))) =
            s.bank (a (contraction (BernsteinCurvatureContraction.vector i))) :=
          next_ne a .mul (literal 1) (direction j) (contraction (BernsteinCurvatureContraction.vector j))
            (contraction (BernsteinCurvatureContraction.vector i)) s (by simpa using he)
        simp [ht, he, hKeep]

omit [Fintype R] in
private theorem directions_factors (a : Field d b ↪ R) (s : RegisterState R) (p : Site d b) :
    (sequenceResult (directionsCode a) s).bank (a (factor p)) = s.bank (a (factor p)) := by
  apply sequence_preserves
  intro i hi he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (a.injective he))))

noncomputable def ready (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (s : RegisterState R) : RegisterState R :=
  sequenceResult (directionsCode a) (stencilState a ι j (sites d b) s)

noncomputable def result (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (s : RegisterState R) : RegisterState R :=
  let t := ready a ι j s
  installed (contractionAddress a) t.bank
    (sequenceResult (BernsteinCurvatureContraction.code d b) (selected (contractionAddress a) t))

def routine (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d) :
    Routine (Alphabet solver R) :=
  (Routine.sequence (siteRoutine solver a ι) (sites d b)).followedBy
    ((RationalRegisters.routine solver (directionsCode a)).followedBy
      (RoutineTapeEmbedding.routine (registerWiring solver (contractionAddress a))
        (RationalRegisters.routine solver (BernsteinCurvatureContraction.code d b))))

def readyWidth (ι : Fin b → Fin d) (n B : ℕ) : ℕ :=
  listHeight b (traceWidth ι n (sites d b) B)

def width (ι : Fin b → Fin d) (n B : ℕ) : ℕ :=
  readyWidth ι n B + listHeight (BernsteinCurvatureContraction.code d b).length (readyWidth ι n B)

def time (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d) (n B : ℕ) : ℕ :=
  traceTime solver ι n (sites d b) B +
    ((b * stepBudget solver (readyWidth ι n B) + 1) +
      ((BernsteinCurvatureContraction.code d b).length *
        stepBudget solver (listHeight (BernsteinCurvatureContraction.code d b).length (readyWidth ι n B)) + 1))

structure Execution (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d)
    {n : ℕ} (j : BernsteinLPColumn d n) (s : RegisterState R) (B : ℕ) (hn : 2 ≤ n)
    (x : Fin d → ℚ) (v : Fin b → ℚ) where
  run : (routine solver a ι).Runs (memory solver s) (memory solver (result a ι j s)) (time solver ι n B)
  fits : BankFits (width ι n B) (result a ι j s)
  exact_coefficient : (result a ι j s).bank (a coefficient) =
    bernsteinCurvatureMap n hn ι x v (bernsteinUnitColumn j)

/-- Execute the fixed alphabet-sized stencil traversal, then contract the exact physical
factors with the loaded boundary direction. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d)
    {n B : ℕ} {j : BernsteinLPColumn d n} {s : RegisterState R} {x : Fin d → ℚ} {v : Fin b → ℚ}
    (h : Inputs a s n j x v) (hn : 2 ≤ n) (fit : BankFits B s) : Execution solver a ι j s B hn x v := by
  let trace := stencilInTime solver a ι (sites d b) h hn fit
  let w := stencilState a ι j (sites d b) s
  let t := ready a ι j s
  have hLen : (directionsCode a).length = b := by simp [directionsCode]
  have hReady : BankFits (readyWidth ι n B) t := by
    have hF := (fixedList_bounds (directionsCode a) w trace.fits).2
    change BankFits (listHeight b (traceWidth ι n (sites d b) B)) (sequenceResult (directionsCode a) w)
    simpa only [hLen] using hF
  have hDirs (i : Fin b) : (selected (contractionAddress a) t).bank (BernsteinCurvatureContraction.vector i) = v i := by
    change (sequenceResult (directionsCode a) w).bank (a (contraction (BernsteinCurvatureContraction.vector i))) = _
    have hOne : w.bank (a (literal 1)) = 1 := trace.inputs.literals 1
    have he := copy_directions a (List.finRange b) w hOne i
    change (sequenceResult ((List.finRange b).map (directionInstruction a)) w).bank
      (a (contraction (BernsteinCurvatureContraction.vector i))) = _
    rw [he, ite_eq_left (by simp)]
    exact trace.inputs.directions i
  have hFactors (r s₀ : Fin b) (i : Fin d) :
      (selected (contractionAddress a) t).bank (BernsteinCurvatureContraction.factor r s₀ i) =
        stencilWeight n (ι r) (ι s₀) i (j i).val (x i) := by
    let p : Site d b := (r, s₀, i)
    change (sequenceResult (directionsCode a) w).bank (a (factor p)) = _
    rw [directions_factors, trace.exact_factors, ite_eq_left (mem_sites p)]
  let z := selected (contractionAddress a) t
  let hZ := selected_fits (contractionAddress a) hReady
  have actual := registerRunFromInTime solver (contractionAddress a)
    (RationalRegisters.routine solver (BernsteinCurvatureContraction.code d b)) t
    (BernsteinCurvatureContraction.inTime solver z hZ) (fun _ => rfl) rfl
  have hCopy := fixedListInTime solver (directionsCode a) w trace.fits
  have hContract := (fixedList_bounds (BernsteinCurvatureContraction.code d b) z hZ).2
  refine ⟨?_, installed_fits (contractionAddress a) hReady hContract, ?_⟩
  · have run := Routine.followedByInTime _ _ trace.run (Routine.followedByInTime _ _ hCopy actual)
    simpa only [routine, result, time, readyWidth, hLen] using run
  · change (installed (contractionAddress a) t.bank
      (sequenceResult (BernsteinCurvatureContraction.code d b) z)).bank
      (contractionAddress a BernsteinCurvatureContraction.sum) = _
    rw [installed_at]
    exact BernsteinCurvatureContraction.result_exact hn ι x v j z hDirs hFactors

omit [Fintype R] in
theorem result_preservesOutside (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (s : RegisterState R) (r : R) (hr : ∀ f, r ≠ a f) :
    (result a ι j s).bank r = s.bank r := by
  have ho : ¬ ∃ f, contractionAddress a f = r := by
    rintro ⟨f, hf⟩
    exact hr (contraction f) hf.symm
  rw [result, installed_other _ _ _ ho, ready, sequence_preserves _ _ _ (by
    intro i hi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    exact hr (contraction (BernsteinCurvatureContraction.vector p)))]
  exact stencil_preservesOutside a ι j (sites d b) s r hr

omit [Fintype R] in
private theorem stencil_preservesData (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (order : List (Site d b)) (s : RegisterState R) (f : Data d b) :
    (stencilState a ι j order s).bank (a (.inl f)) = s.bank (a (.inl f)) := by
  induction order generalizing s with
  | nil => rfl
  | cons p tail ih =>
    exact (ih _).trans (site_preserves a ι p s n (j p.2.2).val _
      (fun _ => a.injective.ne Sum.inl_ne_inr) (a.injective.ne Sum.inl_ne_inr))

omit [Fintype R] in
theorem result_preservesData (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (s : RegisterState R) (f : Data d b) :
    (result a ι j s).bank (a (.inl f)) = s.bank (a (.inl f)) := by
  have ho : ¬ ∃ q, contractionAddress a q = a (.inl f) := by
    rintro ⟨q, he⟩
    exact Sum.inr_ne_inl (a.injective he)
  rw [result, installed_other _ _ _ ho, ready, sequence_preserves _ _ _ (by
    intro i hi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    exact a.injective.ne Sum.inl_ne_inr)]
  exact stencil_preservesData a ι j (sites d b) s f

omit [Fintype R] in
/-- The decoder's column and coordinate words, degree and literals are reusable
on the next coefficient visit. -/
theorem result_inputs {a : Field d b ↪ R} {s : RegisterState R} {n : ℕ} {j : BernsteinLPColumn d n}
    {x : Fin d → ℚ} {v : Fin b → ℚ} (h : Inputs a s n j x v) (ι : Fin b → Fin d) :
    Inputs a (result a ι j s) n j x v :=
  ⟨(result_preservesData a ι j s _).trans h.degree,
    fun i => (result_preservesData a ι j s _).trans (h.literals i),
    fun i => (result_preservesData a ι j s _).trans (h.columns i),
    fun i => (result_preservesData a ι j s _).trans (h.points i),
    fun i => (result_preservesData a ι j s _).trans (h.directions i)⟩

theorem left_row_coefficient (solver : KhachiyanBinarySolver) {k l N J n B : ℕ}
    (a : Field ((k - 1) + (l - 1)) (k - 1) ↪ R) {s : RegisterState R}
    (j : BernsteinLPColumn ((k - 1) + (l - 1)) n) (m : BernsteinSimplexNumerators k l N)
    (v : BernsteinDirectionNumerators (k - 1) J) (hn : 2 ≤ n) (M₀ ε : ℚ)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ)
    (h : Inputs a s n j (bernsteinSimplexPoint m) (bernsteinDirectionPoint v)) (fit : BankFits B s) :
    (result a (Fin.castAdd (l - 1)) j s).bank (a coefficient) =
      (mkRationalBernsteinLP k l n N J hn M₀ ε Fbar).coef (.inr (m, .inr (.inl v))) j :=
  (inTime solver a (Fin.castAdd (l - 1)) h hn fit).exact_coefficient

theorem right_row_coefficient (solver : KhachiyanBinarySolver) {k l N J n B : ℕ}
    (a : Field ((k - 1) + (l - 1)) (l - 1) ↪ R) {s : RegisterState R}
    (j : BernsteinLPColumn ((k - 1) + (l - 1)) n) (m : BernsteinSimplexNumerators k l N)
    (v : BernsteinDirectionNumerators (l - 1) J) (hn : 2 ≤ n) (M₀ ε : ℚ)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ)
    (h : Inputs a s n j (bernsteinSimplexPoint m) (bernsteinDirectionPoint v)) (fit : BankFits B s) :
    (result a (Fin.natAdd (k - 1)) j s).bank (a coefficient) =
      (mkRationalBernsteinLP k l n N J hn M₀ ε Fbar).coef (.inr (m, .inr (.inr v))) j :=
  (inTime solver a (Fin.natAdd (k - 1)) h hn fit).exact_coefficient

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureExecution
