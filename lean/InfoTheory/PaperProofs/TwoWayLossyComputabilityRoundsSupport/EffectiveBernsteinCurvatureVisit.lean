import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinStencilWeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvatureContraction
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRegisterBounds

/-! # Store a single exact Bernstein Hessian stencil factor -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureExecution

open DyadicRounding (ins next_eq)
open BernsteinHessianFactors

abbrev Data (d b : ℕ) := (Fin d ⊕ Fin d) ⊕ (Fin b ⊕ (Fin 3 ⊕ Unit))
abbrev Field (d b : ℕ) := Data d b ⊕ (BernsteinStencilWeight.Register ⊕ BernsteinCurvatureContraction.Register d b)
abbrev Site (d b : ℕ) := Fin b × Fin b × Fin d

abbrev column {d b : ℕ} (i : Fin d) : Field d b := .inl (.inl (.inl i))
abbrev point {d b : ℕ} (i : Fin d) : Field d b := .inl (.inl (.inr i))
abbrev direction {d b : ℕ} (i : Fin b) : Field d b := .inl (.inr (.inl i))
abbrev literal {d b : ℕ} (i : Fin 3) : Field d b := .inl (.inr (.inr (.inl i)))
abbrev degree {d b : ℕ} : Field d b := .inl (.inr (.inr (.inr ())))
abbrev stencil {d b : ℕ} (f : BernsteinStencilWeight.Register) : Field d b := .inr (.inl f)
abbrev contraction {d b : ℕ} (f : BernsteinCurvatureContraction.Register d b) : Field d b := .inr (.inr f)

abbrev factor {d b : ℕ} (site : Site d b) : Field d b :=
  contraction (BernsteinCurvatureContraction.factor site.1 site.2.1 site.2.2)

abbrev coefficient {d b : ℕ} : Field d b := contraction BernsteinCurvatureContraction.sum

variable {R : Type} [DecidableEq R] [Fintype R] {d b : ℕ}

abbrev stencilAddress (a : Field d b ↪ R) : BernsteinStencilWeight.Register ↪ R :=
  ⟨fun f => a (stencil f), fun _ _ h => Sum.inl.inj (Sum.inr.inj (a.injective h))⟩

omit [DecidableEq R] [Fintype R] in
@[simp] theorem stencilAddress_apply (a : Field d b ↪ R) (f : BernsteinStencilWeight.Register) :
    stencilAddress a f = a (stencil f) := rfl

abbrev contractionAddress (a : Field d b ↪ R) : BernsteinCurvatureContraction.Register d b ↪ R :=
  ⟨fun f => a (contraction f), fun _ _ h => Sum.inr.inj (Sum.inr.inj (a.injective h))⟩

def selected {S : Type} (e : S ↪ R) (s : RegisterState R) : RegisterState S :=
  ⟨fun r => s.bank (e r), s.held⟩

omit [DecidableEq R] [Fintype R] in
theorem selected_fits {S : Type} (e : S ↪ R) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits B (selected e s) :=
  ⟨fun r => h.values (e r), h.held⟩

omit [DecidableEq R] [Fintype R] in
theorem installed_fits {S : Type} (e : S ↪ R) {s : RegisterState R} {t : RegisterState S} {B C : ℕ}
    (hs : BankFits B s) (ht : BankFits C t) : BankFits (B + C) (installed e s.bank t) := by
  refine ⟨?_, fun i => (ht.held i).trans (by omega)⟩
  intro r
  by_cases hm : ∃ p, e p = r
  · obtain ⟨p, rfl⟩ := hm
    rw [installed_at]
    exact (ht.values p).mono (by omega)
  · rw [installed_other e _ _ hm]
    exact (hs.values r).mono (by omega)

structure Inputs (a : Field d b ↪ R) (s : RegisterState R) (n : ℕ) (j : BernsteinLPColumn d n)
    (x : Fin d → ℚ) (v : Fin b → ℚ) : Prop where
  degree : s.bank (a degree) = (n : ℚ)
  literals : ∀ i : Fin 3, s.bank (a (literal i)) = (i.val : ℚ)
  columns : ∀ i, s.bank (a (column i)) = ((j i).val : ℚ)
  points : ∀ i, s.bank (a (point i)) = x i
  directions : ∀ i, s.bank (a (direction i)) = v i

def drop (ι : Fin b → Fin d) (p : Site d b) : Fin 3 :=
  ⟨BernsteinStencilArithmetic.degreeDrop (ι p.1) (ι p.2.1) p.2.2, by
    unfold BernsteinStencilArithmetic.degreeDrop
    split <;> split <;> omega⟩

def kind (ι : Fin b → Fin d) (p : Site d b) : BernsteinStencilArithmetic.Order :=
  BernsteinStencilArithmetic.order (ι p.1) (ι p.2.1) p.2.2

def reduced (n : ℕ) (ι : Fin b → Fin d) (p : Site d b) : ℕ :=
  secondDegrees n (ι p.1) (ι p.2.1) p.2.2

theorem reduced_eq {n : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d) (p : Site d b) :
    reduced n ι p = n - 2 + (2 - (drop ι p).val) := by
  have hDrop : (drop ι p).val ≤ 2 := Nat.le_of_lt_succ (drop ι p).isLt
  have hCast := BernsteinStencilArithmetic.reduced_degree hn (ι p.1) (ι p.2.1) p.2.2
  change (n : ℚ) - ((drop ι p).val : ℚ) = (reduced n ι p : ℚ) at hCast
  rw [← Nat.cast_sub (hDrop.trans hn)] at hCast
  have he : n - (drop ι p).val = reduced n ι p := by exact_mod_cast hCast
  omega

private def load (a : Field d b ↪ R) (src : Field d b) (dest : BernsteinStencilWeight.Register) : Instruction R :=
  ins a .mul (literal 1) src (stencil dest)

def prepareCode (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) : List (Instruction R) :=
  [ins a .sub degree (literal (drop ι p)) (stencil (.inl (.inr BernsteinStencilVisit.degree))),
    load a (column p.2.2) (.inl (.inr BernsteinStencilVisit.column)),
    load a (point p.2.2) (.inl (.inr BernsteinStencilVisit.point)),
    load a (literal 0) (.inl (.inr (BernsteinStencilVisit.literal 0))),
    load a (literal 1) (.inl (.inr (BernsteinStencilVisit.literal 1))),
    load a (literal 2) (.inl (.inr (BernsteinStencilVisit.literal 2))),
    load a degree (.inr .degree),
    load a (literal 1) (.inr .one),
    load a (literal 2) (.inr .two)]

def saveCode (a : Field d b ↪ R) (p : Site d b) : List (Instruction R) :=
  [ins a .mul (literal 1) (stencil (.inr .result)) (factor p)]

def prepared (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) (s : RegisterState R) : RegisterState R :=
  sequenceResult (prepareCode a ι p) s

noncomputable def evaluated (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) (s : RegisterState R)
    (n j : ℕ) : RegisterState R :=
  let t := prepared a ι p s
  installed (stencilAddress a) t.bank
    (BernsteinStencilWeight.output (selected (stencilAddress a) t) (reduced n ι p) j (kind ι p))

noncomputable def siteResult (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) (s : RegisterState R)
    (n j : ℕ) : RegisterState R :=
  sequenceResult (saveCode a p) (evaluated a ι p s n j)

omit [Fintype R] in
theorem sequence_preserves (code : List (Instruction R)) (s : RegisterState R) (r : R)
    (hr : ∀ i ∈ code, r ≠ i.destination) : (sequenceResult code s).bank r = s.bank r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    exact (ih (s.next i) (fun j hj => hr j (List.mem_cons_of_mem _ hj))).trans
      (i.execute_other s.bank (hr i List.mem_cons_self))

omit [Fintype R] in
private theorem prepare_preserves (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) (s : RegisterState R)
    (r : R) (hr : ∀ f, r ≠ stencilAddress a f) : (prepared a ι p s).bank r = s.bank r := by
  apply sequence_preserves
  intro i hi
  simp only [prepareCode, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hr _

omit [Fintype R] in
private theorem evaluated_preserves (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) (s : RegisterState R)
    (n j : ℕ) (r : R) (hr : ∀ f, r ≠ stencilAddress a f) :
    (evaluated a ι p s n j).bank r = s.bank r := by
  have he : ¬ ∃ f, stencilAddress a f = r := by rintro ⟨f, rfl⟩; exact hr f rfl
  unfold evaluated
  rw [installed_other _ _ _ he]
  exact prepare_preserves a ι p s r hr

omit [Fintype R] in
theorem site_preserves (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) (s : RegisterState R)
    (n j : ℕ) (r : R) (hr : ∀ f, r ≠ stencilAddress a f) (hf : r ≠ a (factor p)) :
    (siteResult a ι p s n j).bank r = s.bank r := by
  unfold siteResult
  rw [sequence_preserves _ _ _ (by
    intro i hi
    rw [saveCode, List.mem_singleton] at hi
    subst i
    exact hf)]
  exact evaluated_preserves a ι p s n j r hr

omit [Fintype R] in
theorem preserved_inputs {a : Field d b ↪ R} {s : RegisterState R} {n : ℕ} {j : BernsteinLPColumn d n}
    {x : Fin d → ℚ} {v : Fin b → ℚ} (h : Inputs a s n j x v) (ι : Fin b → Fin d) (p : Site d b) :
    Inputs a (siteResult a ι p s n (j p.2.2).val) n j x v := by
  have keep (r : Data d b) :
      (siteResult a ι p s n (j p.2.2).val).bank (a (.inl r)) = s.bank (a (.inl r)) :=
    site_preserves a ι p s n (j p.2.2).val _ (fun _ => a.injective.ne Sum.inl_ne_inr)
      (a.injective.ne Sum.inl_ne_inr)
  exact ⟨(keep _).trans h.degree, fun i => (keep _).trans (h.literals i),
    fun i => (keep _).trans (h.columns i), fun i => (keep _).trans (h.points i),
    fun i => (keep _).trans (h.directions i)⟩

omit [Fintype R] in
private theorem prepare_values {a : Field d b ↪ R} {s : RegisterState R} {n : ℕ} {j : BernsteinLPColumn d n}
    {x : Fin d → ℚ} {v : Fin b → ℚ} (h : Inputs a s n j x v) (hn : 2 ≤ n)
    (ι : Fin b → Fin d) (p : Site d b) :
    let t := selected (stencilAddress a) (prepared a ι p s)
    BernsteinStencilVisit.Input (BernsteinStencilWeight.leftState t) (reduced n ι p) (j p.2.2).val (x p.2.2) ∧
    t.bank (.inr .degree) = (n : ℚ) ∧ t.bank (.inr .one) = 1 ∧ t.bank (.inr .two) = 2 := by
  have hnWord := h.degree
  have hDropWord := h.literals (drop ι p)
  have hOne : s.bank (a (literal 1)) = 1 := h.literals 1
  have hZero : s.bank (a (literal 0)) = 0 := h.literals 0
  have hTwo : s.bank (a (literal 2)) = 2 := h.literals 2
  have hCol := h.columns p.2.2
  have hPoint := h.points p.2.2
  have hDegree : (n : ℚ) - ((drop ι p).val : ℚ) = (reduced n ι p : ℚ) :=
    BernsteinStencilArithmetic.reduced_degree hn (ι p.1) (ι p.2.1) p.2.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    first
    | intro i
      fin_cases i <;> simp [selected, BernsteinStencilWeight.leftState, prepared, prepareCode, load,
        sequenceResult_bank, ins, Instruction.execute, Function.update, AtanhOperation.eval,
        a.apply_eq_iff_eq, hZero, hOne, hTwo, hnWord, hDropWord, hCol, hPoint, hDegree]
    | simp [selected, BernsteinStencilWeight.leftState, prepared, prepareCode, load,
        sequenceResult_bank, ins, Instruction.execute, Function.update, AtanhOperation.eval,
        a.apply_eq_iff_eq, hZero, hOne, hTwo, hnWord, hDropWord, hCol, hPoint, hDegree]

def prepareWidth (B : ℕ) : ℕ := listHeight 9 B

def evaluatedWidth (kind : BernsteinStencilWeight.Order) (reduced B : ℕ) : ℕ :=
  prepareWidth B + BernsteinStencilWeight.width kind reduced (prepareWidth B)

def siteWidth (kind : BernsteinStencilWeight.Order) (reduced B : ℕ) : ℕ := listHeight 1 (evaluatedWidth kind reduced B)

def siteTime (solver : KhachiyanBinarySolver) (kind : BernsteinStencilWeight.Order) (reduced B : ℕ) : ℕ :=
  (9 * stepBudget solver (prepareWidth B) + 1) +
    (BernsteinStencilWeight.time solver kind reduced (prepareWidth B) + (stepBudget solver (siteWidth kind reduced B) + 1))

def siteRoutine (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b) :
    Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (prepareCode a ι p)).followedBy
    ((RoutineTapeEmbedding.routine (registerWiring solver (stencilAddress a))
      (BernsteinStencilWeight.routine solver (kind ι p))).followedBy (RationalRegisters.routine solver (saveCode a p)))

structure SiteExecution (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d) (p : Site d b)
    (s : RegisterState R) (n j B : ℕ) (x : ℚ) where
  run : (siteRoutine solver a ι p).Runs (memory solver s) (memory solver (siteResult a ι p s n j))
    (siteTime solver (kind ι p) (reduced n ι p) B)
  fits : BankFits (siteWidth (kind ι p) (reduced n ι p) B) (siteResult a ι p s n j)
  exact_factor : (siteResult a ι p s n j).bank (a (factor p)) =
    stencilWeight n (ι p.1) (ι p.2.1) p.2.2 j x

/-- Physically load the differentiated degree, evaluate its guarded stencil,
and install the exact factor in this contraction slot. -/
noncomputable def siteInTime (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d)
    (p : Site d b) {s : RegisterState R} {n B : ℕ} {j : BernsteinLPColumn d n} {x : Fin d → ℚ} {v : Fin b → ℚ}
    (h : Inputs a s n j x v) (hn : 2 ≤ n) (fit : BankFits B s) :
    SiteExecution solver a ι p s n (j p.2.2).val B (x p.2.2) := by
  let t := prepared a ι p s
  let j₀ := (j p.2.2).val
  let s₀ := selected (stencilAddress a) t
  let hs : BankFits (prepareWidth B) t := (fixedList_bounds (prepareCode a ι p) s fit).2
  obtain ⟨hIn, hDeg, hOne, hTwo⟩ := prepare_values h hn ι p
  let call := BernsteinStencilWeight.inTime solver (kind ι p) s₀ hIn hDeg hOne hTwo
    (selected_fits (stencilAddress a) hs)
  have actual := registerRunFromInTime solver (stencilAddress a) (BernsteinStencilWeight.routine solver (kind ι p))
    t call.run (fun _ => rfl) rfl
  let out := evaluated a ι p s n j₀
  have ht : BankFits (evaluatedWidth (kind ι p) (reduced n ι p) B) out :=
    installed_fits (stencilAddress a) hs call.fits
  have hPrepare := fixedListInTime solver (prepareCode a ι p) s fit
  have hSave := fixedListInTime solver (saveCode a p) out ht
  refine ⟨?_, (fixedList_bounds (saveCode a p) out ht).2, ?_⟩
  · have run := Routine.followedByInTime _ _ hPrepare (Routine.followedByInTime _ _ actual hSave)
    simpa only [siteRoutine, siteResult, siteTime, siteWidth, prepareWidth, prepareCode, saveCode,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.one_mul] using run
  · have one : out.bank (a (literal 1)) = 1 :=
      (evaluated_preserves a ι p s n j₀ _ (fun _ => a.injective.ne Sum.inl_ne_inr)).trans (h.literals 1)
    have value : out.bank (a (stencil (.inr .result))) =
        stencilWeight n (ι p.1) (ι p.2.1) p.2.2 j₀ (x p.2.2) := by
      change (installed (stencilAddress a) t.bank
        (BernsteinStencilWeight.output s₀ (reduced n ι p) j₀ (kind ι p))).bank
        (stencilAddress a (.inr .result)) = _
      rw [installed_at, call.exact_value]
      exact BernsteinStencilArithmetic.stencil_exact hn (ι p.1) (ι p.2.1) p.2.2 j₀ (x p.2.2)
    change (out.next (ins a .mul (literal 1) (stencil (.inr .result)) (factor p))).bank (a (factor p)) = _
    rw [next_eq]
    change out.bank (a (literal 1)) * out.bank (a (stencil (.inr .result))) = _
    rw [one, one_mul, value]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureExecution
