import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCoordinates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinLikelihoodRegisters

/-! # Loaded simplex digits to the exact terminal likelihood words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLikelihoodExecution

abbrev Dimension (k l : ℕ) := (k - 1) + (l - 1)

/-- The terminal table shares its affine cells with coordinate evaluation.
The raw numerators, denominator, and literal one each have their own slot. -/
abbrev Field (k l : ℕ) := BernsteinLikelihoodRegisters.Register k l ⊕ (Fin (Dimension k l) ⊕ Bool)

abbrev numerator {k l : ℕ} (i : Fin (Dimension k l)) : Field k l := .inr (.inl i)
abbrev denominator {k l : ℕ} : Field k l := .inr (.inr false)
abbrev one {k l : ℕ} : Field k l := .inr (.inr true)
abbrev left {k l : ℕ} (i : Fin k) : Field k l := .inl (BernsteinLikelihoodRegisters.left i)
abbrev right {k l : ℕ} (i : Fin l) : Field k l := .inl (BernsteinLikelihoodRegisters.right i)
abbrev probability {k l : ℕ} (ij : Fin k × Fin l) : Field k l := .inl (BernsteinLikelihoodRegisters.source ij)
abbrev likelihood {k l : ℕ} (ij : Fin k × Fin l) : Field k l := .inl (BernsteinLikelihoodRegisters.result ij)

private def early {m : ℕ} (hm : 0 < m) : Fin (m - 1) ↪ Fin m :=
  ⟨BernsteinAffineCompletion.earlier hm, fun _ _ h => Fin.ext (congrArg (fun i : Fin m => i.val) h)⟩

private def leadingIndex {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Fin (Dimension k l) ↪ (Fin k ⊕ Fin l) :=
  finSumFinEquiv.symm.toEmbedding.trans ((early hk).sumMap (early hl))

def leading {k l : ℕ} (hk : 0 < k) (hl : 0 < l) : Fin (Dimension k l) ↪ Field k l :=
  ⟨fun i => .inl (.inl (leadingIndex hk hl i)),
    fun _ _ h => (leadingIndex hk hl).injective (Sum.inl.inj (Sum.inl.inj h))⟩

@[simp] theorem leading_left {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (i : Fin (k - 1)) :
    leading hk hl (Fin.castAdd (l - 1) i) = left (BernsteinAffineCompletion.earlier hk i) := by
  change Sum.inl (Sum.inl (((early hk).sumMap (early hl)) (finSumFinEquiv.symm (Fin.castAdd (l - 1) i)))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem leading_right {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (i : Fin (l - 1)) :
    leading hk hl (Fin.natAdd (k - 1) i) = right (BernsteinAffineCompletion.earlier hl i) := by
  change Sum.inl (Sum.inl (((early hk).sumMap (early hl)) (finSumFinEquiv.symm (Fin.natAdd (k - 1) i)))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

private def leftField {k l : ℕ} : BernsteinAffineCompletion.Register k → Field k l
  | .inl i => left i
  | .inr _ => one

private def rightField {k l : ℕ} : BernsteinAffineCompletion.Register l → Field k l
  | .inl i => right i
  | .inr _ => one

private def coordinateField {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    BernsteinCoordinates.Register (Dimension k l) → Field k l
  | .inl (.inl i) => numerator i
  | .inl (.inr i) => leading hk hl i
  | .inr _ => denominator

variable {R : Type} [DecidableEq R] [Fintype R] {k l : ℕ}

abbrev leftAddress (a : Field k l ↪ R) : BernsteinAffineCompletion.Register k ↪ R :=
  ⟨fun f => a (leftField f), by
    rintro (i | ⟨⟩) (j | ⟨⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (a.injective h))))
    · exact (Sum.inl_ne_inr (a.injective h)).elim
    · exact (Sum.inr_ne_inl (a.injective h)).elim
    · rfl⟩

abbrev rightAddress (a : Field k l ↪ R) : BernsteinAffineCompletion.Register l ↪ R :=
  ⟨fun f => a (rightField f), by
    rintro (i | ⟨⟩) (j | ⟨⟩) h
    · exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (a.injective h))))
    · exact (Sum.inl_ne_inr (a.injective h)).elim
    · exact (Sum.inr_ne_inl (a.injective h)).elim
    · rfl⟩

abbrev coordinateAddress (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) :
    BernsteinCoordinates.Register (Dimension k l) ↪ R :=
  ⟨fun f => a (coordinateField hk hl f), by
    rintro ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) h
    · exact congrArg (fun x => Sum.inl (Sum.inl x)) (Sum.inl.inj (Sum.inr.inj (a.injective h)))
    · exact (Sum.inr_ne_inl (a.injective h)).elim
    · exact (Sum.inl_ne_inr (Sum.inr.inj (a.injective h))).elim
    · exact (Sum.inl_ne_inr (a.injective h)).elim
    · exact congrArg (fun x => Sum.inl (Sum.inr x)) ((leading hk hl).injective (a.injective h))
    · exact (Sum.inl_ne_inr (a.injective h)).elim
    · exact (Sum.inr_ne_inl (Sum.inr.inj (a.injective h))).elim
    · exact (Sum.inr_ne_inl (a.injective h)).elim
    · rfl⟩

abbrev tableAddress (a : Field k l ↪ R) : BernsteinLikelihoodRegisters.Register k l ↪ R :=
  ⟨fun f => a (.inl f), fun _ _ he => Sum.inl.inj (a.injective he)⟩

private def select {S : Type} (e : S ↪ R) (s : RegisterState R) : RegisterState S :=
  ⟨fun r => s.bank (e r), s.held⟩

private noncomputable def stage {S : Type} [DecidableEq S] (e : S ↪ R) (code : List (Instruction S))
    (s : RegisterState R) : RegisterState R :=
  installed e s.bank (sequenceResult code (select e s))

private def stageRoutine {S : Type} [DecidableEq S] [Fintype S] (solver : KhachiyanBinarySolver)
    (e : S ↪ R) (code : List (Instruction S)) : Routine (Alphabet solver R) :=
  RoutineTapeEmbedding.routine (registerWiring solver e) (RationalRegisters.routine solver code)

omit [DecidableEq R] [Fintype R] in
private theorem select_fits {S : Type} (e : S ↪ R) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits B (select e s) :=
  ⟨fun r => h.values (e r), h.held⟩

omit [DecidableEq R] [Fintype R] in
private theorem stage_fits {S : Type} [DecidableEq S] (e : S ↪ R) (code : List (Instruction S))
    {s : RegisterState R} {B : ℕ} (h : BankFits B s) : BankFits (listHeight code.length B) (stage e code s) := by
  let z := sequenceResult code (select e s)
  have hz := (fixedList_bounds code (select e s) (select_fits e h)).2
  refine ⟨?_, hz.held⟩
  intro r
  by_cases inside : ∃ i, e i = r
  · obtain ⟨i, rfl⟩ := inside
    change BernsteinRatHeight ((installed e s.bank z).bank (e i)) _
    rw [installed_at]
    exact hz.values i
  · change BernsteinRatHeight ((installed e s.bank z).bank r) _
    rw [installed_other e _ _ inside]
    exact (h.values r).mono (le_listHeight _ _)

omit [DecidableEq R] [Fintype R] in
private theorem stage_other {S : Type} [DecidableEq S] (e : S ↪ R) (code : List (Instruction S))
    (s : RegisterState R) {r : R} (h : ∀ f, r ≠ e f) : (stage e code s).bank r = s.bank r :=
  installed_other e _ _ (fun ⟨f, he⟩ => h f he.symm)

private noncomputable def stageInTime {S : Type} [DecidableEq S] [Fintype S] (solver : KhachiyanBinarySolver)
    (e : S ↪ R) (code : List (Instruction S)) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    (stageRoutine solver e code).Runs (memory solver s) (memory solver (stage e code s))
      (code.length * stepBudget solver (listHeight code.length B) + 1) :=
  registerRunFromInTime solver e (RationalRegisters.routine solver code) s
    (fixedListInTime solver code (select e s) (select_fits e h)) (fun _ => rfl) rfl

structure AffineInput (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R)
    (z : Fin (Dimension k l) → ℚ) (p : Fin k × Fin l → ℚ) : Prop where
  coordinates : ∀ i, s.bank (a (leading hk hl i)) = z i
  probabilities : ∀ ij, s.bank (a (probability ij)) = p ij
  one_eq : s.bank (a one) = 1

structure GridInput (a : Field k l ↪ R) (s : RegisterState R) {N : ℕ}
    (m : BernsteinSimplexNumerators k l N) (p : Fin k × Fin l → ℚ) : Prop where
  numerators : ∀ i, s.bank (a (numerator i)) = ((m.val i).val : ℚ)
  denominator_eq : s.bank (a denominator) = (N : ℚ)
  probabilities : ∀ ij, s.bank (a (probability ij)) = p ij
  one_eq : s.bank (a one) = 1

noncomputable def completedLeft (a : Field k l ↪ R) (hk : 0 < k) (s : RegisterState R) : RegisterState R :=
  stage (leftAddress a) (BernsteinAffineCompletion.code hk) s

noncomputable def completed (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R) : RegisterState R :=
  stage (rightAddress a) (BernsteinAffineCompletion.code hl) (completedLeft a hk s)

noncomputable def affineResult (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R) : RegisterState R :=
  stage (tableAddress a) (BernsteinLikelihoodRegisters.code k l) (completed a hk hl s)

noncomputable def gridCoordinates (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R) :
    RegisterState R :=
  stage (coordinateAddress a hk hl) (BernsteinCoordinates.code (Dimension k l) false) s

noncomputable def result (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R) : RegisterState R :=
  affineResult a hk hl (gridCoordinates a hk hl s)

private theorem affine_one {m : ℕ} (hm : 0 < m) (s : RegisterState (BernsteinAffineCompletion.Register m)) :
    (sequenceResult (BernsteinAffineCompletion.code hm) s).bank BernsteinAffineCompletion.one =
      s.bank BernsteinAffineCompletion.one := by
  have preserve (code : List (Instruction (BernsteinAffineCompletion.Register m)))
      (h : ∀ i ∈ code, BernsteinAffineCompletion.one ≠ i.destination) (v : RegisterState _) :
      (sequenceResult code v).bank BernsteinAffineCompletion.one = v.bank BernsteinAffineCompletion.one := by
    induction code generalizing v with
    | nil => rfl
    | cons i tail ih =>
      exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (v.next i)).trans
        (i.execute_other v.bank (h i List.mem_cons_self))
  apply preserve
  intro i hi
  simp only [BernsteinAffineCompletion.code, List.mem_cons, List.mem_map] at hi
  rcases hi with rfl | ⟨_, _, rfl⟩ <;> exact Sum.inr_ne_inl

omit [DecidableEq R] [Fintype R] in
private theorem coordinate_one (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R) :
    (gridCoordinates a hk hl s).bank (a one) = s.bank (a one) := by
  apply stage_other
  rintro ((i | i) | ⟨⟩) he
  · exact Sum.inr_ne_inl (Sum.inr.inj (a.injective he))
  · exact Sum.inr_ne_inl (a.injective he)
  · exact Bool.false_ne_true (Sum.inr.inj (Sum.inr.inj (a.injective he.symm)))

omit [DecidableEq R] [Fintype R] in
private theorem affine_stage_one {m : ℕ} (e : BernsteinAffineCompletion.Register m ↪ R) (hm : 0 < m)
    (s : RegisterState R) :
    (stage e (BernsteinAffineCompletion.code hm) s).bank (e BernsteinAffineCompletion.one) =
      s.bank (e BernsteinAffineCompletion.one) := by
  rw [stage, installed_at, affine_one]
  rfl

omit [DecidableEq R] [Fintype R] in
private theorem grid_input {a : Field k l ↪ R} {s : RegisterState R} {N : ℕ}
    {m : BernsteinSimplexNumerators k l N} {p : Fin k × Fin l → ℚ}
    (h : GridInput a s m p) (hk : 0 < k) (hl : 0 < l) :
    AffineInput a hk hl (gridCoordinates a hk hl s) (bernsteinSimplexPoint m) p := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let e := coordinateAddress a hk hl
    change (installed e s.bank (sequenceResult (BernsteinCoordinates.code (Dimension k l) false)
      (select e s))).bank (e (BernsteinCoordinates.point i)) = _
    rw [installed_at]
    exact BernsteinCoordinates.simplex_exact m (select e s) h.numerators h.denominator_eq i
  · intro ij
    have hOther : ∀ f, a (probability ij) ≠ coordinateAddress a hk hl f := by
      rintro ((i | i) | ⟨⟩) he
      · exact Sum.inl_ne_inr (a.injective he)
      · exact Sum.inr_ne_inl (Sum.inl.inj (a.injective he))
      · exact Sum.inl_ne_inr (a.injective he)
    exact (stage_other _ _ _ hOther).trans (h.probabilities ij)
  · exact (coordinate_one a hk hl s).trans h.one_eq

omit [DecidableEq R] [Fintype R] in
private theorem completed_values {a : Field k l ↪ R} {hk : 0 < k} {hl : 0 < l} {s : RegisterState R}
    {z : Fin (Dimension k l) → ℚ} {p : Fin k × Fin l → ℚ} (h : AffineInput a hk hl s z p) :
    let t := completed a hk hl s
    (∀ i, t.bank (a (left i)) = rationalAffineComplete (fun i => z (Fin.castAdd (l - 1) i)) i) ∧
    (∀ i, t.bank (a (right i)) = rationalAffineComplete (fun i => z (Fin.natAdd (k - 1) i)) i) ∧
    ∀ ij, t.bank (a (probability ij)) = p ij := by
  let w := completedLeft a hk s
  have oneW : w.bank (a one) = 1 := (affine_stage_one (leftAddress a) hk s).trans h.one_eq
  have leftW (i : Fin k) :
      w.bank (a (left i)) = rationalAffineComplete (fun j => z (Fin.castAdd (l - 1) j)) i := by
    change (installed (leftAddress a) s.bank
      (sequenceResult (BernsteinAffineCompletion.code hk) (select (leftAddress a) s))).bank (leftAddress a (.inl i)) = _
    rw [installed_at]
    apply BernsteinAffineCompletion.all_coordinates hk _ _ h.one_eq
    intro j
    have hZ := h.coordinates (Fin.castAdd (l - 1) j)
    rwa [leading_left] at hZ
  have keepRight (i : Fin l) : w.bank (a (right i)) = s.bank (a (right i)) := by
    apply stage_other
    rintro (j | ⟨⟩) he
    · exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj (a.injective he)))
    · exact Sum.inl_ne_inr (a.injective he)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have keep : ∀ f, a (left i) ≠ rightAddress a f := by
      rintro (j | ⟨⟩) he
      · exact Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj (a.injective he)))
      · exact Sum.inl_ne_inr (a.injective he)
    exact (stage_other _ _ _ keep).trans (leftW i)
  · intro i
    change (installed (rightAddress a) w.bank
      (sequenceResult (BernsteinAffineCompletion.code hl) (select (rightAddress a) w))).bank (rightAddress a (.inl i)) = _
    rw [installed_at]
    apply BernsteinAffineCompletion.all_coordinates hl _ _ oneW
    intro j
    have hZ := h.coordinates (Fin.natAdd (k - 1) j)
    rw [leading_right] at hZ
    exact (keepRight (BernsteinAffineCompletion.earlier hl j)).trans hZ
  · intro ij
    have keepL : ∀ f, a (probability ij) ≠ leftAddress a f := by
      rintro (j | ⟨⟩) he
      · exact Sum.inr_ne_inl (Sum.inl.inj (a.injective he))
      · exact Sum.inl_ne_inr (a.injective he)
    have keepR : ∀ f, a (probability ij) ≠ rightAddress a f := by
      rintro (j | ⟨⟩) he
      · exact Sum.inr_ne_inl (Sum.inl.inj (a.injective he))
      · exact Sum.inl_ne_inr (a.injective he)
    exact (stage_other _ _ _ keepR).trans ((stage_other _ _ _ keepL).trans (h.probabilities ij))

omit [DecidableEq R] [Fintype R] in
theorem affine_weight {a : Field k l ↪ R} {hk : 0 < k} {hl : 0 < l} {s : RegisterState R}
    {z : Fin (Dimension k l) → ℚ} {p : Fin k × Fin l → ℚ} (h : AffineInput a hk hl s z p) (i : Fin k) (j : Fin l) :
    (affineResult a hk hl s).bank (a (likelihood (i, j))) = rationalAffineLikelihood p z i j := by
  have hv := completed_values h
  let e := tableAddress a
  let t := completed a hk hl s
  change (installed e t.bank (sequenceResult (BernsteinLikelihoodRegisters.code k l) (select e t))).bank
    (e (BernsteinLikelihoodRegisters.result (i, j))) = _
  rw [installed_at]
  exact BernsteinLikelihoodRegisters.exact_likelihood (select e t) p z hv.2.2 hv.1 hv.2.1 i j

omit [DecidableEq R] [Fintype R] in
theorem result_weight {a : Field k l ↪ R} {s : RegisterState R} {N : ℕ}
    {m : BernsteinSimplexNumerators k l N} {p : Fin k × Fin l → ℚ}
    (h : GridInput a s m p) (hk : 0 < k) (hl : 0 < l) (i : Fin k) (j : Fin l) :
    (result a hk hl s).bank (a (likelihood (i, j))) = rationalAffineLikelihood p (bernsteinSimplexPoint m) i j :=
  affine_weight (grid_input h hk hl) i j

omit [DecidableEq R] [Fintype R] in
theorem result_word (solver : KhachiyanBinarySolver) {a : Field k l ↪ R} {s : RegisterState R} {N : ℕ}
    {m : BernsteinSimplexNumerators k l N} {p : Fin k × Fin l → ℚ}
    (h : GridInput a s m p) (hk : 0 < k) (hl : 0 < l) (i : Fin k) (j : Fin l) :
    memory solver (result a hk hl s) (slot (a (likelihood (i, j)))) =
      encodeRational (rationalAffineLikelihood p (bernsteinSimplexPoint m) i j) := by
  rw [memory_slot, result_weight h]

omit [DecidableEq R] [Fintype R] in
theorem affine_source {a : Field k l ↪ R} {hk : 0 < k} {hl : 0 < l} {s : RegisterState R}
    {z : Fin (Dimension k l) → ℚ} {p : Fin k × Fin l → ℚ}
    (h : AffineInput a hk hl s z p) (ij : Fin k × Fin l) :
    (affineResult a hk hl s).bank (a (probability ij)) = p ij := by
  let e := tableAddress a
  let t := completed a hk hl s
  change (installed e t.bank (sequenceResult (BernsteinLikelihoodRegisters.code k l) (select e t))).bank
    (e (BernsteinLikelihoodRegisters.source ij)) = _
  rw [installed_at, BernsteinLikelihoodRegisters.preserve_input _ _ (fun _ he => Sum.inl_ne_inr (Sum.inr.inj he))]
  exact (completed_values h).2.2 ij

omit [DecidableEq R] [Fintype R] in
theorem result_source {a : Field k l ↪ R} {s : RegisterState R} {N : ℕ}
    {m : BernsteinSimplexNumerators k l N} {p : Fin k × Fin l → ℚ}
    (h : GridInput a s m p) (hk : 0 < k) (hl : 0 < l) (ij : Fin k × Fin l) :
    (result a hk hl s).bank (a (probability ij)) = p ij :=
  affine_source (grid_input h hk hl) ij

omit [DecidableEq R] [Fintype R] in
private theorem affine_grid_word (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R)
    (r : Fin (Dimension k l) ⊕ Bool) (h : r ≠ .inr true) :
    (affineResult a hk hl s).bank (a (.inr r)) = s.bank (a (.inr r)) := by
  have keepL : ∀ f, a (.inr r) ≠ leftAddress a f := by
    rintro (i | ⟨⟩) he
    · exact Sum.inr_ne_inl (a.injective he)
    · exact h (Sum.inr.inj (a.injective he))
  have keepR : ∀ f, a (.inr r) ≠ rightAddress a f := by
    rintro (i | ⟨⟩) he
    · exact Sum.inr_ne_inl (a.injective he)
    · exact h (Sum.inr.inj (a.injective he))
  unfold affineResult completed completedLeft
  rw [stage_other (tableAddress a) _ _ (fun _ => a.injective.ne Sum.inr_ne_inl),
    stage_other (rightAddress a) _ _ keepR, stage_other (leftAddress a) _ _ keepL]

omit [DecidableEq R] [Fintype R] in
theorem result_grid_words (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R) :
    (∀ i, (result a hk hl s).bank (a (numerator i)) = s.bank (a (numerator i))) ∧
    (result a hk hl s).bank (a denominator) = s.bank (a denominator) := by
  let e := coordinateAddress a hk hl
  have exactWords := BernsteinCoordinates.coordinates_exact false (select e s)
  refine ⟨fun i => ?_, ?_⟩
  · have hKeep : (gridCoordinates a hk hl s).bank (a (numerator i)) = s.bank (a (numerator i)) := by
      change (installed e s.bank (sequenceResult (BernsteinCoordinates.code (Dimension k l) false)
        (select e s))).bank (e (BernsteinCoordinates.raw i)) = _
      rw [installed_at]
      exact exactWords.2.1 i
    exact (affine_grid_word a hk hl _ (.inl i) Sum.inl_ne_inr).trans hKeep
  · have hKeep : (gridCoordinates a hk hl s).bank (a denominator) = s.bank (a denominator) := by
      change (installed e s.bank (sequenceResult (BernsteinCoordinates.code (Dimension k l) false)
        (select e s))).bank (e BernsteinCoordinates.denominator) = _
      rw [installed_at]
      exact exactWords.2.2
    exact (affine_grid_word a hk hl _ (.inr false) (fun he => Bool.false_ne_true (Sum.inr.inj he))).trans hKeep

omit [DecidableEq R] [Fintype R] in
theorem result_one (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R) :
    (result a hk hl s).bank (a one) = s.bank (a one) := by
  let u := gridCoordinates a hk hl s
  let v := completedLeft a hk u
  let w := completed a hk hl u
  change (stage (tableAddress a) (BernsteinLikelihoodRegisters.code k l) w).bank (a one) = _
  exact (stage_other (tableAddress a) _ w (fun _ => a.injective.ne Sum.inr_ne_inl)).trans
    ((affine_stage_one (rightAddress a) hl v).trans
      ((affine_stage_one (leftAddress a) hk u).trans (coordinate_one a hk hl s)))

def affineRoutine (solver : KhachiyanBinarySolver) (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) :
    Routine (Alphabet solver R) :=
  (stageRoutine solver (leftAddress a) (BernsteinAffineCompletion.code hk)).followedBy
    ((stageRoutine solver (rightAddress a) (BernsteinAffineCompletion.code hl)).followedBy
      (stageRoutine solver (tableAddress a) (BernsteinLikelihoodRegisters.code k l)))

def routine (solver : KhachiyanBinarySolver) (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) :
    Routine (Alphabet solver R) :=
  (stageRoutine solver (coordinateAddress a hk hl) (BernsteinCoordinates.code (Dimension k l) false)).followedBy
    (affineRoutine solver a hk hl)

def leftWidth {k : ℕ} (hk : 0 < k) (B : ℕ) : ℕ :=
  listHeight (BernsteinAffineCompletion.code hk).length B

def completedWidth {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : ℕ) : ℕ :=
  listHeight (BernsteinAffineCompletion.code hl).length (leftWidth hk B)

def affineWidth {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : ℕ) : ℕ :=
  listHeight (BernsteinLikelihoodRegisters.code k l).length (completedWidth hk hl B)

def coordinatesWidth (k l B : ℕ) : ℕ := listHeight (BernsteinCoordinates.code (Dimension k l) false).length B

def width {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : ℕ) : ℕ :=
  affineWidth hk hl (coordinatesWidth k l B)

def affineTime (solver : KhachiyanBinarySolver) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : ℕ) : ℕ :=
  ((BernsteinAffineCompletion.code hk).length * stepBudget solver (leftWidth hk B) + 1) +
    (((BernsteinAffineCompletion.code hl).length * stepBudget solver (completedWidth hk hl B) + 1) +
      ((BernsteinLikelihoodRegisters.code k l).length * stepBudget solver (affineWidth hk hl B) + 1))

def time (solver : KhachiyanBinarySolver) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : ℕ) : ℕ :=
  ((BernsteinCoordinates.code (Dimension k l) false).length * stepBudget solver (coordinatesWidth k l B) + 1) +
    affineTime solver hk hl (coordinatesWidth k l B)

omit [DecidableEq R] [Fintype R] in
theorem affine_fits (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) {s : RegisterState R} {B : ℕ}
    (h : BankFits B s) : BankFits (affineWidth hk hl B) (affineResult a hk hl s) :=
  stage_fits (tableAddress a) _ (stage_fits (rightAddress a) _ (stage_fits (leftAddress a) _ h))

omit [DecidableEq R] [Fintype R] in
theorem result_fits (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) {s : RegisterState R} {B : ℕ}
    (h : BankFits B s) : BankFits (width hk hl B) (result a hk hl s) :=
  affine_fits a hk hl (stage_fits (coordinateAddress a hk hl) _ h)

noncomputable def affineInTime (solver : KhachiyanBinarySolver) (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l)
    {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    (affineRoutine solver a hk hl).Runs (memory solver s) (memory solver (affineResult a hk hl s))
      (affineTime solver hk hl B) := by
  have hLeft := stage_fits (leftAddress a) (BernsteinAffineCompletion.code hk) h
  have hBoth := stage_fits (rightAddress a) (BernsteinAffineCompletion.code hl) hLeft
  exact Routine.followedByInTime _ _
    (stageInTime solver (leftAddress a) (BernsteinAffineCompletion.code hk) h)
    (Routine.followedByInTime _ _
      (stageInTime solver (rightAddress a) (BernsteinAffineCompletion.code hl) hLeft)
      (stageInTime solver (tableAddress a) (BernsteinLikelihoodRegisters.code k l) hBoth))

/-- Convert raw digits, complete the two simplex vectors, and multiply each
source word by its two affine probabilities on the same shared tapes. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l)
    {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    (routine solver a hk hl).Runs (memory solver s) (memory solver (result a hk hl s)) (time solver hk hl B) :=
  Routine.followedByInTime _ _
    (stageInTime solver (coordinateAddress a hk hl) (BernsteinCoordinates.code (Dimension k l) false) h)
    (affineInTime solver a hk hl (stage_fits (coordinateAddress a hk hl) _ h))

omit [DecidableEq R] [Fintype R] in
/-- The grid likelihood evaluator only reads the original probability cells. -/
theorem result_preserves_source (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l)
    (s : RegisterState R) (ij : Fin k × Fin l) :
    (result a hk hl s).bank (a (probability ij)) = s.bank (a (probability ij)) := by
  let z := gridCoordinates a hk hl s
  let t := completed a hk hl z
  let e := tableAddress a
  have hCoord : ∀ f, a (probability ij) ≠ coordinateAddress a hk hl f := by
    rintro ((i | i) | ⟨⟩) he
    · exact Sum.inl_ne_inr (a.injective he)
    · exact Sum.inr_ne_inl (Sum.inl.inj (a.injective he))
    · exact Sum.inl_ne_inr (a.injective he)
  have hLeft : ∀ f, a (probability ij) ≠ leftAddress a f := by
    rintro (j | ⟨⟩) he
    · exact Sum.inr_ne_inl (Sum.inl.inj (a.injective he))
    · exact Sum.inl_ne_inr (a.injective he)
  have hRight : ∀ f, a (probability ij) ≠ rightAddress a f := by
    rintro (j | ⟨⟩) he
    · exact Sum.inr_ne_inl (Sum.inl.inj (a.injective he))
    · exact Sum.inl_ne_inr (a.injective he)
  change (installed e t.bank (sequenceResult (BernsteinLikelihoodRegisters.code k l)
    (select e t))).bank (e (BernsteinLikelihoodRegisters.source ij)) = _
  rw [installed_at, BernsteinLikelihoodRegisters.preserve_input _ _ (fun _ he => Sum.inl_ne_inr (Sum.inr.inj he))]
  exact (stage_other _ _ _ hRight).trans ((stage_other _ _ _ hLeft).trans (stage_other _ _ _ hCoord))

omit [DecidableEq R] [Fintype R] in
theorem result_preservesOutside (a : Field k l ↪ R) (hk : 0 < k) (hl : 0 < l) (s : RegisterState R)
    (r : R) (hr : ∀ f, r ≠ a f) : (result a hk hl s).bank r = s.bank r := by
  unfold result affineResult completed completedLeft gridCoordinates
  rw [stage_other (tableAddress a) _ _ (fun f => hr (.inl f)),
    stage_other (rightAddress a) _ _ (fun f => hr (rightField f)),
    stage_other (leftAddress a) _ _ (fun f => hr (leftField f)),
    stage_other (coordinateAddress a hk hl) _ _ (fun f => hr (coordinateField hk hl f))]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLikelihoodExecution
