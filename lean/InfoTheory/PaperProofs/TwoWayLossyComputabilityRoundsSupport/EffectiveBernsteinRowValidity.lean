import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowValidityArithmetic
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard

/-! # Exact validity of the raw simplex and direction digits of a padded row -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowValidity

open RationalRegisters

/-- The row is active when both simplex blocks fit and an optional direction has an endpoint. -/
def Allowed (directionRequired : Bool) (N J : ℕ) (left right digits : List ℕ) : Prop :=
  left.sum ≤ N ∧ right.sum ≤ N ∧ (directionRequired → ∃ d ∈ digits, d = 0 ∨ d = 2 * J)

inductive Cell where
  | zero | one | two | grid | directions | maxDigit | leftTotal | rightTotal
  | factor | product | leftSlack | rightSlack | verdict
  deriving DecidableEq

structure Layout (R : Type) where
  address : Cell ↪ R
  left : List R
  right : List R
  direction : List R
  left_other : ∀ r ∈ left, r ∉ Set.range address
  right_other : ∀ r ∈ right, r ∉ Set.range address
  direction_other : ∀ r ∈ direction, r ∉ Set.range address

variable {R : Type} [DecidableEq R]

private def instruction (L : Layout R) (op : AtanhOperation) (x y z : Cell) : Instruction R :=
  ⟨op, L.address x, L.address y, L.address z⟩

def initializeCode (L : Layout R) : List (Instruction R) :=
  [instruction L .add .zero .zero .leftTotal,
   instruction L .add .zero .zero .rightTotal,
   instruction L .mul .two .directions .maxDigit,
   instruction L .add .one .zero .product,
   instruction L .add .zero .zero .verdict]

def slackCode (L : Layout R) : List (Instruction R) :=
  [instruction L .sub .grid .leftTotal .leftSlack,
   instruction L .sub .grid .rightTotal .rightSlack]

def code (L : Layout R) : List (Instruction R) :=
  initializeCode L ++ sumCode (L.address .leftTotal) L.left ++ sumCode (L.address .rightTotal) L.right ++
    productCode (L.address .maxDigit) (L.address .factor) (L.address .product) L.direction ++ slackCode L

def prepared (L : Layout R) (s : RegisterState R) : RegisterState R := sequenceResult (code L) s

/-- The caller supplies exact raw digits and their mesh lengths on canonical registers. -/
structure Loaded (L : Layout R) (s : RegisterState R) (N J : ℕ) (left right direction : List ℕ) : Prop where
  zero_eq : s.bank (L.address .zero) = 0
  one_eq : s.bank (L.address .one) = 1
  two_eq : s.bank (L.address .two) = 2
  grid_eq : s.bank (L.address .grid) = N
  directions_eq : s.bank (L.address .directions) = J
  left_eq : L.left.map s.bank = left.map (fun d : ℕ => (d : ℚ))
  right_eq : L.right.map s.bank = right.map (fun d : ℕ => (d : ℚ))
  direction_eq : L.direction.map s.bank = direction.map (fun d : ℕ => (d : ℚ))

private theorem initialize_keep (L : Layout R) (s : RegisterState R) (r : R)
    (h : r ∉ [L.address .leftTotal, L.address .rightTotal, L.address .maxDigit, L.address .product, L.address .verdict]) :
    (sequenceResult (initializeCode L) s).bank r = s.bank r := by
  apply result_other
  intro i hi
  simp only [initializeCode, instruction, List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> tauto

private theorem initialize_values (L : Layout R) (s : RegisterState R)
    (h0 : s.bank (L.address .zero) = 0) (h1 : s.bank (L.address .one) = 1)
    (h2 : s.bank (L.address .two) = 2) :
    let a := L.address
    let i := sequenceResult (initializeCode L) s
    i.bank (a .leftTotal) = 0 ∧ i.bank (a .rightTotal) = 0 ∧
    i.bank (a .maxDigit) = 2 * s.bank (a .directions) ∧ i.bank (a .product) = 1 ∧ i.bank (a .verdict) = 0 := by
  simp [initializeCode, instruction, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
    L.address.injective.eq_iff, h0, h1, h2]

omit [DecidableEq R] in
private theorem digit_ne (L : Layout R) {r : R} (h : r ∉ Set.range L.address) (c : Cell) :
    r ≠ L.address c := fun he => h ⟨c, he.symm⟩

private theorem slack_values (L : Layout R) (s : RegisterState R) :
    let a := L.address
    let t := sequenceResult (slackCode L) s
    t.bank (a .leftSlack) = s.bank (a .grid) - s.bank (a .leftTotal) ∧
    t.bank (a .rightSlack) = s.bank (a .grid) - s.bank (a .rightTotal) := by
  simp [slackCode, instruction, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, L.address.injective.eq_iff]

private theorem slack_keep (L : Layout R) (s : RegisterState R) (r : R)
    (hl : r ≠ L.address .leftSlack) (hr : r ≠ L.address .rightSlack) :
    (sequenceResult (slackCode L) s).bank r = s.bank r := by
  apply result_other
  intro i hi
  simp only [slackCode, instruction, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact hl
  · exact hr

/-- Computed slacks and the endpoint product in the actual outgoing register bank. -/
theorem prepared_values (L : Layout R) (s : RegisterState R)
    (h0 : s.bank (L.address .zero) = 0) (h1 : s.bank (L.address .one) = 1) (h2 : s.bank (L.address .two) = 2) :
    let a := L.address
    let p := prepared L s
    p.bank (a .leftSlack) = s.bank (a .grid) - (L.left.map s.bank).sum ∧
    p.bank (a .rightSlack) = s.bank (a .grid) - (L.right.map s.bank).sum ∧
    p.bank (a .product) = (L.direction.map fun r => endpointFactor (2 * s.bank (a .directions)) (s.bank r)).prod ∧
    p.bank (a .verdict) = 0 ∧ p.bank (a .one) = 1 ∧ p.bank (a .zero) = 0 := by
  let a := L.address
  let init := sequenceResult (initializeCode L) s
  let left := sequenceResult (sumCode (a .leftTotal) L.left) init
  let right := sequenceResult (sumCode (a .rightTotal) L.right) left
  let ends := sequenceResult (productCode (a .maxDigit) (a .factor) (a .product) L.direction) right
  have hp : prepared L s = sequenceResult (slackCode L) ends := by
    simp only [prepared, code, result_append, ends, right, left, init, a]
  have hi := initialize_values L s h0 h1 h2
  have left_keep (r : R) (h : r ≠ a .leftTotal) : left.bank r = init.bank r :=
    sumCode_other _ _ _ _ h
  have right_keep (r : R) (h : r ≠ a .rightTotal) : right.bank r = left.bank r :=
    sumCode_other _ _ _ _ h
  have ends_keep (r : R) (hf : r ≠ a .factor) (hp : r ≠ a .product) : ends.bank r = right.bank r :=
    productCode_other _ _ _ _ _ _ hf hp
  have other_init (r : R) (hr : r ∉ Set.range a) : init.bank r = s.bank r := by
    apply initialize_keep
    simp [digit_ne L hr]
  have left_input : L.left.map init.bank = L.left.map s.bank :=
    List.map_congr_left (fun r hr => other_init r (L.left_other r hr))
  have right_input : L.right.map left.bank = L.right.map s.bank := by
    apply List.map_congr_left
    intro r hr
    exact (left_keep r (digit_ne L (L.right_other r hr) .leftTotal)).trans (other_init r (L.right_other r hr))
  have direction_input : L.direction.map right.bank = L.direction.map s.bank := by
    apply List.map_congr_left
    intro r hr
    have ho := L.direction_other r hr
    exact (right_keep r (digit_ne L ho .rightTotal)).trans
      ((left_keep r (digit_ne L ho .leftTotal)).trans (other_init r ho))
  have hl : ends.bank (a .leftTotal) = (L.left.map s.bank).sum := by
    rw [ends_keep _ (a.injective.ne (by decide)) (a.injective.ne (by decide)),
      right_keep _ (a.injective.ne (by decide))]
    rw [show left.bank (a .leftTotal) = init.bank (a .leftTotal) + (L.left.map init.bank).sum from
      sumCode_value _ _ _ (fun r hr => digit_ne L (L.left_other r hr) .leftTotal), hi.1, left_input, zero_add]
  have hr : ends.bank (a .rightTotal) = (L.right.map s.bank).sum := by
    rw [ends_keep _ (a.injective.ne (by decide)) (a.injective.ne (by decide))]
    rw [show right.bank (a .rightTotal) = left.bank (a .rightTotal) + (L.right.map left.bank).sum from
      sumCode_value _ _ _ (fun r hr => digit_ne L (L.right_other r hr) .rightTotal),
      left_keep _ (a.injective.ne (by decide)), hi.2.1, right_input, zero_add]
  have hm : right.bank (a .maxDigit) = 2 * s.bank (a .directions) := by
    rw [right_keep _ (a.injective.ne (by decide)), left_keep _ (a.injective.ne (by decide)), hi.2.2.1]
  have hprod : ends.bank (a .product) =
      (L.direction.map fun r => endpointFactor (2 * s.bank (a .directions)) (s.bank r)).prod := by
    rw [show ends.bank (a .product) = right.bank (a .product) *
      (L.direction.map fun r => endpointFactor (right.bank (a .maxDigit)) (right.bank r)).prod from
        productCode_value _ _ _ _ _ (a.injective.ne (by decide)) (a.injective.ne (by decide))
          (a.injective.ne (by decide)) (fun r hr =>
            ⟨digit_ne L (L.direction_other r hr) .factor, digit_ne L (L.direction_other r hr) .product⟩),
      right_keep _ (a.injective.ne (by decide)), left_keep _ (a.injective.ne (by decide)), hi.2.2.2.1, one_mul, hm]
    have heq := congrArg (List.map (endpointFactor (2 * s.bank (a .directions)))) direction_input
    exact congrArg List.prod (by simpa only [List.map_map, Function.comp_def] using heq)
  have keep_end (c : Cell)
      (hc : c ∉ [.leftTotal, .rightTotal, .maxDigit, .product, .verdict, .factor]) :
      ends.bank (a c) = s.bank (a c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    rw [ends_keep _ (a.injective.ne (by tauto)) (a.injective.ne (by tauto)),
      right_keep _ (a.injective.ne (by tauto)), left_keep _ (a.injective.ne (by tauto))]
    apply initialize_keep
    change a c ∉ [a .leftTotal, a .rightTotal, a .maxDigit, a .product, a .verdict]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, a.injective.eq_iff]
    tauto
  have hv : ends.bank (a .verdict) = 0 := by
    rw [ends_keep _ (a.injective.ne (by decide)) (a.injective.ne (by decide)),
      right_keep _ (a.injective.ne (by decide)), left_keep _ (a.injective.ne (by decide)), hi.2.2.2.2]
  change (prepared L s).bank (a .leftSlack) = _ ∧ (prepared L s).bank (a .rightSlack) = _ ∧
    (prepared L s).bank (a .product) = _ ∧ (prepared L s).bank (a .verdict) = _ ∧
    (prepared L s).bank (a .one) = _ ∧ (prepared L s).bank (a .zero) = _
  rw [hp]
  have hs := slack_values L ends
  exact ⟨by rw [hs.1, keep_end .grid (by decide), hl], by rw [hs.2, keep_end .grid (by decide), hr],
    (slack_keep L ends _ (a.injective.ne (by decide)) (a.injective.ne (by decide))).trans hprod,
    (slack_keep L ends _ (a.injective.ne (by decide)) (a.injective.ne (by decide))).trans hv,
    (slack_keep L ends _ (a.injective.ne (by decide)) (a.injective.ne (by decide))).trans
      ((keep_end .one (by decide)).trans h1),
    (slack_keep L ends _ (a.injective.ne (by decide)) (a.injective.ne (by decide))).trans
      ((keep_end .zero (by decide)).trans h0)⟩

/-- The product criterion includes the empty direction block, which has no endpoint. -/
theorem endpoint_product_zero (J : ℕ) (digits : List ℕ) :
    (digits.map fun d : ℕ => endpointFactor (2 * (J : ℚ)) (d : ℚ)).prod = 0 ↔
      ∃ d ∈ digits, d = 0 ∨ d = 2 * J := by
  simp only [List.prod_eq_zero_iff, List.mem_map]
  constructor
  · rintro ⟨d, hd, hfactor⟩
    refine ⟨d, hd, ?_⟩
    rw [endpointFactor, mul_eq_zero, sub_eq_zero] at hfactor
    rcases hfactor with hz | he
    · exact Or.inl (by exact_mod_cast hz)
    · exact Or.inr (by exact_mod_cast he)
  · rintro ⟨d, hd, hz | he⟩
    · exact ⟨d, hd, by simp [endpointFactor, hz]⟩
    · have hcast : (d : ℚ) = 2 * (J : ℚ) := by exact_mod_cast he
      exact ⟨d, hd, by simp [endpointFactor, hcast]⟩

def PhysicalAllowed (L : Layout R) (directionRequired : Bool) (p : RegisterState R) : Prop :=
  0 ≤ p.bank (L.address .leftSlack) ∧ 0 ≤ p.bank (L.address .rightSlack) ∧
    (directionRequired → p.bank (L.address .product) = 0)

instance (L : Layout R) (directionRequired : Bool) (p : RegisterState R) :
    Decidable (PhysicalAllowed L directionRequired p) := by
  unfold PhysicalAllowed
  infer_instance

theorem prepared_allowed (L : Layout R) (s : RegisterState R) (directionRequired : Bool)
    {N J : ℕ} {left right direction : List ℕ} (h : Loaded L s N J left right direction) :
    PhysicalAllowed L directionRequired (prepared L s) ↔ Allowed directionRequired N J left right direction := by
  obtain ⟨hl, hr, hp, _, _, _⟩ := prepared_values L s h.zero_eq h.one_eq h.two_eq
  have hLeft : 0 ≤ (prepared L s).bank (L.address .leftSlack) ↔ left.sum ≤ N := by
    rw [hl, h.grid_eq, h.left_eq, ← Nat.cast_list_sum, sub_nonneg]
    exact_mod_cast (Iff.rfl : (left.sum ≤ N) ↔ (left.sum ≤ N))
  have hRight : 0 ≤ (prepared L s).bank (L.address .rightSlack) ↔ right.sum ≤ N := by
    rw [hr, h.grid_eq, h.right_eq, ← Nat.cast_list_sum, sub_nonneg]
    exact_mod_cast (Iff.rfl : (right.sum ≤ N) ↔ (right.sum ≤ N))
  have hProduct : (prepared L s).bank (L.address .product) =
      (direction.map fun d : ℕ => endpointFactor (2 * (J : ℚ)) (d : ℚ)).prod := by
    rw [hp, h.directions_eq]
    have heq := congrArg (List.map (endpointFactor (2 * (J : ℚ)))) h.direction_eq
    simpa only [List.map_map, Function.comp_def] using congrArg List.prod heq
  simp only [PhysicalAllowed, Allowed, hLeft, hRight, hProduct, endpoint_product_zero]

def commitCode (L : Layout R) : List (Instruction R) := [instruction L .add .one .zero .verdict]

def result (L : Layout R) (directionRequired : Bool) (s : RegisterState R) : RegisterState R :=
  let p := prepared L s
  if PhysicalAllowed L directionRequired p then sequenceResult (commitCode L) p else p

/-- The canonical verdict word is one exactly for accepted rows and zero otherwise. -/
theorem result_value (L : Layout R) (s : RegisterState R) (directionRequired : Bool)
    {N J : ℕ} {left right direction : List ℕ} (h : Loaded L s N J left right direction) :
    (result L directionRequired s).bank (L.address .verdict) =
      if PhysicalAllowed L directionRequired (prepared L s) then 1 else 0 := by
  obtain ⟨_, _, _, hv, h1, h0⟩ := prepared_values L s h.zero_eq h.one_eq h.two_eq
  by_cases ha : PhysicalAllowed L directionRequired (prepared L s)
  · simp [result, ha, commitCode, instruction, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, h1, h0]
  · simp [result, ha, hv]

theorem result_accepts (L : Layout R) (s : RegisterState R) (directionRequired : Bool)
    {N J : ℕ} {left right direction : List ℕ} (h : Loaded L s N J left right direction) :
    (result L directionRequired s).bank (L.address .verdict) = 1 ↔ Allowed directionRequired N J left right direction := by
  rw [result_value L s directionRequired h, ← prepared_allowed L s directionRequired h]
  split <;> simp_all

/-- Only these scratch cells are written during validation. -/
def writtenCells : List Cell :=
  [.leftTotal, .rightTotal, .maxDigit, .product, .verdict, .factor, .leftSlack, .rightSlack]

theorem result_preserves (L : Layout R) (s : RegisterState R) (directionRequired : Bool)
    (r : R) (h : r ∉ writtenCells.map L.address) : (result L directionRequired s).bank r = s.bank r := by
  have hn (c : Cell) (hc : c ∈ writtenCells) : r ≠ L.address c :=
    fun he => h (he.symm ▸ List.mem_map_of_mem hc)
  have hprep : (prepared L s).bank r = s.bank r := by
    unfold prepared code
    simp only [result_append]
    rw [slack_keep L _ r (hn .leftSlack (by decide)) (hn .rightSlack (by decide)),
      productCode_other _ _ _ _ _ _ (hn .factor (by decide)) (hn .product (by decide)),
      sumCode_other _ _ _ _ (hn .rightTotal (by decide)), sumCode_other _ _ _ _ (hn .leftTotal (by decide))]
    have h₁ := hn .leftTotal (by decide)
    have h₂ := hn .rightTotal (by decide)
    have h₃ := hn .maxDigit (by decide)
    have h₄ := hn .product (by decide)
    have h₅ := hn .verdict (by decide)
    exact initialize_keep _ _ _ (by simp [h₁, h₂, h₃, h₄, h₅])
  simp only [result]
  split
  · rw [result_other _ _ _ (by
        intro i hi
        simp only [commitCode, List.mem_singleton] at hi
        subst i
        exact hn .verdict (by decide))]
    exact hprep
  · exact hprep

/-- Raw digit slots are outside the scratch footprint. -/
theorem result_other_register (L : Layout R) (s : RegisterState R) (directionRequired : Bool)
    (r : R) (h : r ∉ Set.range L.address) : (result L directionRequired s).bank r = s.bank r :=
  result_preserves L s directionRequired r (fun hm => by
    obtain ⟨c, _, hc⟩ := List.mem_map.mp hm
    exact h ⟨c, hc⟩)

def validationHeight (L : Layout R) (B : ℕ) : ℕ := listHeight 1 (listHeight (code L).length B)

theorem validation_fits (L : Layout R) (s : RegisterState R) (directionRequired : Bool)
    {B : ℕ} (h : BankFits B s) : BankFits (validationHeight L B) (result L directionRequired s) := by
  have hp := (fixedList_bounds (code L) s h).2
  simp only [result]
  split
  · exact (fixedList_bounds (commitCode L) (prepared L s) hp).2
  · exact hp.mono (le_listHeight 1 _)

section Timing

variable [Fintype R]

private def directionRoutine (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool) :
    Routine (Alphabet solver R) :=
  let commit := routine solver (commitCode L)
  if required then OrderingGuard.routine commit (slot (L.address .product)) (Equiv.refl Bool) OrderingGuard.isZero
  else commit

private def rightRoutine (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool) :
    Routine (Alphabet solver R) :=
  NonnegativeGuard.routine (directionRoutine solver L required) (slot (L.address .rightSlack)) (Equiv.refl Bool)

private def decisionRoutine (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool) :
    Routine (Alphabet solver R) :=
  NonnegativeGuard.routine (rightRoutine solver L required) (slot (L.address .leftSlack)) (Equiv.refl Bool)

private def commitTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ := stepBudget solver (listHeight 1 B) + 1

private def directionInTime (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool)
    (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    (directionRoutine solver L required).Runs (memory solver s)
      (if (required → s.bank (L.address .product) = 0) then memory solver (sequenceResult (commitCode L) s)
        else memory solver s) (commitTime solver B + 3) := by
  have run : (routine solver (commitCode L)).Runs (memory solver s)
      (memory solver (sequenceResult (commitCode L) s)) (commitTime solver B) := by
    simpa [commitCode, commitTime] using fixedListInTime solver (commitCode L) s h
  cases required
  · simpa [directionRoutine] using TimedTransducer.enlargeTime run (Nat.le_add_right _ _)
  · have hr := OrderingGuard.inTime (routine solver (commitCode L)) (slot (L.address .product))
      (Equiv.refl Bool) OrderingGuard.isZero (q := s.bank (L.address .product)) (by simp) (fun _ => run)
    simpa [directionRoutine, OrderingGuard.isZero_iff] using hr

private def rightInTime (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool)
    (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    (rightRoutine solver L required).Runs (memory solver s)
      (if 0 ≤ s.bank (L.address .rightSlack) ∧ (required → s.bank (L.address .product) = 0)
        then memory solver (sequenceResult (commitCode L) s) else memory solver s) (commitTime solver B + 3 + 3) := by
  have run := NonnegativeGuard.inTime (directionRoutine solver L required)
    (slot (L.address .rightSlack)) (Equiv.refl Bool) (q := s.bank (L.address .rightSlack)) (by simp)
    (fun _ => directionInTime solver L required s h)
  by_cases hr : 0 ≤ s.bank (L.address .rightSlack) <;> simpa [rightRoutine, hr] using run

private def decisionInTime (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool)
    (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    (decisionRoutine solver L required).Runs (memory solver s)
      (if PhysicalAllowed L required s then memory solver (sequenceResult (commitCode L) s) else memory solver s)
      (commitTime solver B + 3 + 3 + 3) := by
  have run := NonnegativeGuard.inTime (rightRoutine solver L required)
    (slot (L.address .leftSlack)) (Equiv.refl Bool) (q := s.bank (L.address .leftSlack)) (by simp)
    (fun _ => rightInTime solver L required s h)
  by_cases hl : 0 ≤ s.bank (L.address .leftSlack) <;> simpa [decisionRoutine, PhysicalAllowed, hl] using run

/-- The register routine takes fixed lists of already-decoded raw digits for the chosen row type. -/
def validationRoutine (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool) : Routine (Alphabet solver R) :=
  (routine solver (code L)).followedBy (decisionRoutine solver L required)

def validationTime (solver : KhachiyanBinarySolver) (L : Layout R) (B : ℕ) : ℕ :=
  let H := listHeight (code L).length B
  (code L).length * stepBudget solver H + 1 + (commitTime solver H + 3 + 3 + 3)

omit [DecidableEq R] [Fintype R] in
theorem validationTime_formula (solver : KhachiyanBinarySolver) (L : Layout R) (B : ℕ) :
    validationTime solver L B =
      (code L).length * stepBudget solver (listHeight (code L).length B) + 1 +
        (stepBudget solver (validationHeight L B) + 1 + 3 + 3 + 3) := rfl

def validationInTime (solver : KhachiyanBinarySolver) (L : Layout R) (required : Bool)
    (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    (validationRoutine solver L required).Runs (memory solver s) (memory solver (result L required s))
      (validationTime solver L B) := by
  have hr := decisionInTime solver L required (prepared L s) (fixedList_bounds (code L) s h).2
  have he : (if PhysicalAllowed L required (prepared L s)
      then memory solver (sequenceResult (commitCode L) (prepared L s)) else memory solver (prepared L s)) =
      memory solver (result L required s) := by
    by_cases hp : PhysicalAllowed L required (prepared L s) <;> simp [result, hp]
  rw [he] at hr
  exact Routine.followedByInTime _ _ (fixedListInTime solver (code L) s h) hr

end Timing

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowValidity
