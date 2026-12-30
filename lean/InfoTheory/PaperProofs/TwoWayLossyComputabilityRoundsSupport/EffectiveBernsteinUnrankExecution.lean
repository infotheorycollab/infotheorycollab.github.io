import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexExecution

/-! # Physical fixed-dimensional mixed-radix unranking -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinUnrankExecution

open StateTransition Turing TimedTransducer RationalRegisters
open DyadicRounding (InputField Width precisionField heightField)

variable {R : Type} [DecidableEq R] [Fintype R] {d : ℕ}

/-- One shared quotient workspace, the base, successive residuals, and the digits. -/
abbrev Field (d : ℕ) := InputField ⊕ (Unit ⊕ (Fin (d + 1) ⊕ Fin d))

abbrev base : Field d := .inr (.inl ())
abbrev residual (i : Fin (d + 1)) : Field d := .inr (.inr (.inl i))
abbrev rank : Field d := residual 0
abbrev digit (i : Fin d) : Field d := .inr (.inr (.inr i))

private abbrev zero : InputField := .inl (.inl .zero)
private abbrev one : InputField := .inl (.inl .one)
private abbrev two : InputField := .inl (.inl .two)

private def stageField (i : Fin d) : BernsteinIndexExecution.IndexField → Field d
  | .inl p => .inl p
  | .inr j => ![residual i.castSucc, base, residual i.succ, digit i] j

private theorem stageField_injective (i : Fin d) : Function.Injective (stageField i) := by
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  intro f g hf
  rcases f with f | f <;> rcases g with g | g
  · exact congrArg Sum.inl (Sum.inl.inj hf)
  · fin_cases g <;> cases hf
  · fin_cases f <;> cases hf
  · fin_cases f <;> fin_cases g <;> simp_all [stageField, Ne.symm hne]

private abbrev stageAddress (a : Field d ↪ R) (i : Fin d) : BernsteinIndexExecution.IndexField ↪ R :=
  ⟨fun f => a (stageField i f), fun _ _ h => stageField_injective i (a.injective h)⟩

/-- Parameters and tape widths preserved by each visit. -/
structure Parameters (a : Field d ↪ R) (s : RegisterState R) (m B : ℕ) : Prop where
  base_eq : s.bank (a base) = (m : ℚ)
  precision_eq : s.bank (a (.inl precisionField)) = 0
  height_eq : s.bank (a (.inl heightField)) = (B : ℚ)
  zero_eq : s.bank (a (.inl zero)) = 0
  one_eq : s.bank (a (.inl one)) = 1
  two_eq : s.bank (a (.inl two)) = 2
  width : Width (Function.Embedding.refl R) B s

/-- Initially only the rank, the base, and the canonical floor parameters are read. -/
structure Loaded (a : Field d ↪ R) (s : RegisterState R) (n m B : ℕ)
    : Prop extends Parameters a s m B where
  rank_eq : s.bank (a rank) = (n : ℚ)

private theorem resetField_workspace {f : BernsteinIndexExecution.IndexField} (hf : f ∈ BernsteinIndexExecution.resetFields) :
    ∃ p : InputField, f = .inl p := by
  simp only [BernsteinIndexExecution.resetFields, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨p, _, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨p, rfl⟩

private theorem keepData {a : Field d ↪ R} {s : RegisterState R} {i : Fin d} {n m B : ℕ}
    (h : BernsteinIndexExecution.Loaded (stageAddress a i) s n m B) (r : Unit ⊕ (Fin (d + 1) ⊕ Fin d))
    (hq : (Sum.inr r : Field d) ≠ residual i.succ) (hr : (Sum.inr r : Field d) ≠ digit i) :
    (BernsteinIndexExecution.result (stageAddress a i) s B).bank (a (.inr r)) = s.bank (a (.inr r)) := by
  refine BernsteinIndexExecution.result_preserves h _ ?_ (a.injective.ne hq) (a.injective.ne hr)
  intro f hf he
  obtain ⟨p, rfl⟩ := resetField_workspace hf
  exact Sum.inr_ne_inl (a.injective he)

private theorem keepParameter {a : Field d ↪ R} {s : RegisterState R} {i : Fin d} {n m B : ℕ}
    (h : BernsteinIndexExecution.Loaded (stageAddress a i) s n m B) (p : InputField)
    (hp : (Sum.inl p : BernsteinIndexExecution.IndexField) ∉ BernsteinIndexExecution.resetFields) :
    (BernsteinIndexExecution.result (stageAddress a i) s B).bank (a (.inl p)) = s.bank (a (.inl p)) := by
  refine BernsteinIndexExecution.result_preserves h _ ?_ (a.injective.ne Sum.inl_ne_inr) (a.injective.ne Sum.inl_ne_inr)
  intro f hf he
  obtain ⟨q, rfl⟩ := resetField_workspace hf
  have heq : p = q := Sum.inl.inj (a.injective he)
  exact hp (heq.symm ▸ hf)

private structure Model (a : Field d ↪ R) (s : RegisterState R) (n m B visits : ℕ)
    : Prop extends Parameters a s m B where
  residues : ∀ j : Fin (d + 1), j.val ≤ visits →
    s.bank (a (residual j)) = (n / m ^ j.val : ℕ)
  digits : ∀ j : Fin d, j.val < visits →
    s.bank (a (digit j)) = (n / m ^ j.val % m : ℕ)

omit [DecidableEq R] [Fintype R] in
private theorem stageLoaded {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ} (i : Fin d)
    (h : Model a s n m B i.val) :
    BernsteinIndexExecution.Loaded (stageAddress a i) s (n / m ^ i.val) m B :=
  ⟨h.residues i.castSucc le_rfl, h.base_eq, h.precision_eq, h.height_eq,
    h.zero_eq, h.one_eq, h.two_eq, h.width⟩

private theorem advanceModel {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ} (i : Fin d)
    (h : Model a s n m B i.val) :
    Model a (BernsteinIndexExecution.result (stageAddress a i) s B) n m B (i.val + 1) := by
  have hStage := stageLoaded i h
  refine ⟨⟨BernsteinIndexExecution.result_divisor hStage,
    (keepParameter hStage precisionField (by decide)).trans h.precision_eq,
    (keepParameter hStage heightField (by decide)).trans h.height_eq,
    (keepParameter hStage zero (by decide)).trans h.zero_eq,
    (keepParameter hStage one (by decide)).trans h.one_eq,
    (keepParameter hStage two (by decide)).trans h.two_eq,
    BernsteinIndexExecution.result_width hStage⟩, ?_, ?_⟩
  · intro j hj
    by_cases he : j = i.succ
    · subst j
      change (BernsteinIndexExecution.result (stageAddress a i) s B).bank
        (stageAddress a i BernsteinIndexExecution.quotient) = _
      simpa only [Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ] using
        BernsteinIndexExecution.result_quotient hStage
    · have hne : j.val ≠ i.val + 1 := fun hVal => he (Fin.ext hVal)
      have hle : j.val ≤ i.val := by omega
      have hKeep := keepData hStage (.inr (.inl j)) (by simpa using he) (by simp)
      exact hKeep.trans (h.residues j hle)
  · intro j hj
    by_cases he : j = i
    · subst j
      exact BernsteinIndexExecution.result_remainder hStage
    · have hne : j.val ≠ i.val := fun heq => he (Fin.ext heq)
      have hlt : j.val < i.val := by omega
      have hKeep := keepData hStage (.inr (.inr j)) (by simp) (by simpa using he)
      exact hKeep.trans (h.digits j hlt)

private def stateAfter (a : Field d ↪ R) (s : RegisterState R) (B : ℕ) :
    (visits : ℕ) → visits ≤ d → RegisterState R
  | 0, _ => s
  | j + 1, hj =>
      BernsteinIndexExecution.result (stageAddress a ⟨j, hj⟩) (stateAfter a s B j (Nat.le_of_succ_le hj)) B

private theorem stateModel {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ}
    (h : Loaded a s n m B) (visits : ℕ) (hv : visits ≤ d) :
    Model a (stateAfter a s B visits hv) n m B visits := by
  induction visits with
  | zero =>
    refine ⟨h.toParameters, ?_, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    intro j hj
    have he : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst j
    simpa only [stateAfter, Fin.val_zero, pow_zero, Nat.div_one] using h.rank_eq
  | succ j ih => exact advanceModel ⟨j, hv⟩ (ih (Nat.le_of_succ_le hv))

private def runPrefix (solver : KhachiyanBinarySolver) (a : Field d ↪ R) :
    (visits : ℕ) → visits ≤ d → Routine (Alphabet solver R)
  | 0, _ => Routine.idle _
  | j + 1, hj =>
      (runPrefix solver a j (Nat.le_of_succ_le hj)).followedBy (BernsteinIndexExecution.routine solver (stageAddress a ⟨j, hj⟩))

private def prefixInTime (solver : KhachiyanBinarySolver) (a : Field d ↪ R)
    {s : RegisterState R} {n m B : ℕ} (h : Loaded a s n m B) (visits : ℕ) (hv : visits ≤ d) :
    (runPrefix solver a visits hv).Runs (memory solver s) (memory solver (stateAfter a s B visits hv))
      (1 + visits * BernsteinIndexExecution.budget solver B) := by
  induction visits with
  | zero =>
    simpa only [runPrefix, stateAfter, Nat.zero_mul, Nat.add_zero] using Routine.idleInTime (memory solver s)
  | succ j ih =>
    have hj : j ≤ d := Nat.le_of_succ_le hv
    have hStage := stageLoaded ⟨j, hv⟩ (stateModel h j hj)
    have hRun := Routine.followedByInTime _ _ (ih hj) (BernsteinIndexExecution.inTime solver _ hStage)
    simpa only [runPrefix, stateAfter, Nat.succ_mul, Nat.add_assoc] using hRun

/-- Executes exactly one verified quotient/remainder per digit, with no tape transfers
between visits. Each quotient word is already in the next visit's dividend slot. -/
def routine (solver : KhachiyanBinarySolver) (a : Field d ↪ R) : Routine (Alphabet solver R) :=
  runPrefix solver a d le_rfl

def result (a : Field d ↪ R) (s : RegisterState R) (B : ℕ) : RegisterState R :=
  stateAfter a s B d le_rfl

def budget (solver : KhachiyanBinarySolver) (d B : ℕ) : ℕ :=
  1 + d * BernsteinIndexExecution.budget solver B

def inTime (solver : KhachiyanBinarySolver) (a : Field d ↪ R)
    {s : RegisterState R} {n m B : ℕ} (h : Loaded a s n m B) :
    (routine solver a).Runs (memory solver s) (memory solver (result a s B)) (budget solver d B) :=
  prefixInTime solver a h d le_rfl

theorem result_width {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ} (h : Loaded a s n m B) :
    Width (Function.Embedding.refl R) B (result a s B) :=
  (stateModel h d le_rfl).width

theorem result_rank {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ} (h : Loaded a s n m B) :
    (result a s B).bank (a rank) = (n : ℚ) := by
  change (stateAfter a s B d le_rfl).bank (a (residual 0)) = _
  simpa only [Fin.val_zero, pow_zero, Nat.div_one] using (stateModel h d le_rfl).residues 0 (Nat.zero_le d)

theorem result_base {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ} (h : Loaded a s n m B) :
    (result a s B).bank (a base) = (m : ℚ) :=
  (stateModel h d le_rfl).base_eq

theorem result_residual {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ} (h : Loaded a s n m B)
    (i : Fin (d + 1)) : (result a s B).bank (a (residual i)) = (n / m ^ i.val : ℕ) :=
  (stateModel h d le_rfl).residues i (Nat.le_of_lt_succ i.isLt)

theorem result_digit {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ} (h : Loaded a s n m B)
    (i : Fin d) : (result a s B).bank (a (digit i)) = (n / m ^ i.val % m : ℕ) :=
  (stateModel h d le_rfl).digits i i.isLt

theorem result_digit_fin {a : Field d ↪ R} {s : RegisterState R} {m B : ℕ} {n : Fin (m ^ d)}
    (h : Loaded a s n.val m B) (i : Fin d) :
    (result a s B).bank (a (digit i)) = ((finFunctionFinEquiv.symm n i).val : ℚ) := by
  rw [result_digit h]
  exact_mod_cast show n.val / m ^ i.val % m = (finFunctionFinEquiv.symm n i).val from rfl

theorem result_padded_word (solver : KhachiyanBinarySolver) {a : Field d ↪ R} {s : RegisterState R}
    {mesh B : ℕ} {n : Fin ((mesh + 1) ^ d)} (h : Loaded a s n.val (mesh + 1) B) (i : Fin d) :
    memory solver (result a s B) (slot (a (digit i))) =
      encodeRational ((paddedCoordinateDigitsAt mesh d n.val i).val : ℚ) := by
  rw [memory_slot, result_digit_fin h, paddedCoordinateDigitsAt_fin]

private theorem prefix_preservesOutside {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ}
    (h : Loaded a s n m B) (r : R) (hr : ∀ f, r ≠ a f) (visits : ℕ) (hv : visits ≤ d) :
    (stateAfter a s B visits hv).bank r = s.bank r := by
  induction visits with
  | zero => rfl
  | succ j ih =>
    have hj : j ≤ d := Nat.le_of_succ_le hv
    let i : Fin d := ⟨j, hv⟩
    exact (BernsteinIndexExecution.result_preservesOutside (stageLoaded i (stateModel h j hj)) r
      (fun f => hr (stageField i f))).trans (ih hj)

theorem result_preservesOutside {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ}
    (h : Loaded a s n m B) (r : R) (hr : ∀ f, r ≠ a f) :
    (result a s B).bank r = s.bank r :=
  prefix_preservesOutside h r hr d le_rfl


/-- Only the reset workspace, successor residues, and destination digits can
be written. The aliased initial rank, radix base, and loaded parameters are read. -/
def writes (d : ℕ) : List (Field d) :=
  (List.ofFn fun i : Fin d => i).flatMap fun i =>
    BernsteinIndexExecution.resetFields.map (stageField i) ++ [residual i.succ, digit i]

theorem writes_shape {d : ℕ} {f : Field d} (h : f ∈ writes d) :
    (∃ p : InputField, (Sum.inl p : BernsteinIndexExecution.IndexField) ∈ BernsteinIndexExecution.resetFields ∧
      f = .inl p) ∨ (∃ i : Fin d, f = residual i.succ) ∨ ∃ i : Fin d, f = digit i := by
  obtain ⟨i, _, hr⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hr with hr | hd
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p, rfl⟩ := resetField_workspace hq
    exact Or.inl ⟨p, hq, rfl⟩
  · rcases List.mem_cons.mp hd with hd | hd
    · exact Or.inr (Or.inl ⟨i, hd⟩)
    · exact Or.inr (Or.inr ⟨i, List.mem_singleton.mp hd⟩)

private theorem visit_write (i : Fin d) {f : BernsteinIndexExecution.IndexField}
    (hf : f ∈ BernsteinIndexExecution.resetFields ∨ f = BernsteinIndexExecution.quotient ∨
      f = BernsteinIndexExecution.remainder) : stageField i f ∈ writes d := by
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
  rcases hf with h | rfl | rfl
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨f, h, rfl⟩)
  · exact List.mem_append_right _ (List.mem_cons_self ..)
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem result_preserves_unwritten {a : Field d ↪ R} {s : RegisterState R} {n m B : ℕ}
    (h : Loaded a s n m B) (r : R) (hr : r ∉ (writes d).map a) :
    (result a s B).bank r = s.bank r := by
  have keep (visits : ℕ) (hv : visits ≤ d) : (stateAfter a s B visits hv).bank r = s.bank r := by
    induction visits with
    | zero => rfl
    | succ j ih =>
      have hj : j ≤ d := Nat.le_of_succ_le hv
      let i : Fin d := ⟨j, hv⟩
      have other {f : BernsteinIndexExecution.IndexField}
          (hf : f ∈ BernsteinIndexExecution.resetFields ∨ f = BernsteinIndexExecution.quotient ∨
            f = BernsteinIndexExecution.remainder) : r ≠ stageAddress a i f :=
        fun eq => hr (List.mem_map.mpr ⟨stageField i f, visit_write i hf, eq.symm⟩)
      exact (BernsteinIndexExecution.result_preserves (stageLoaded i (stateModel h j hj)) r
        (fun _ hf => other (Or.inl hf)) (other (Or.inr (Or.inl rfl)))
        (other (Or.inr (Or.inr rfl)))).trans (ih hj)
  exact keep d le_rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinUnrankExecution
