import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldHeightBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPrefixSetup

/-! # Physically install the common decoder height from the retained mesh -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open LPFieldProducer

variable {k l : ℕ} {R : Type}

/-- The cap scratch word is disjoint from the three retained mesh dimensions. -/
structure HeightLayout (R : Type) where
  arithmetic : BernsteinAffineHeight.Field ↪ R
  mesh : Fin 3 ↪ R
  cap_outside_mesh : arithmetic .right ∉ Set.range mesh

abbrev heightSource (L : HeightLayout R) : R := L.arithmetic .left
abbrev heightWord (L : HeightLayout R) : R := L.arithmetic .output

/-- The original three finite mesh loops can all be charged at their exact
numeric sum. The machine computes this same sum after obtaining the headers. -/
theorem caps_mesh_sum (k l : ℕ) (A M ε : ℚ) :
    let mesh := straightLineBernsteinMeshes k l A M ε
    Caps k l A M ε (mesh.n + mesh.N + mesh.J) :=
  ⟨by omega, by omega, by omega⟩

def meshCapCode (L : HeightLayout R) : List (Instruction R) :=
  [⟨.add, L.mesh 0, L.mesh 1, L.arithmetic .right⟩, ⟨.add, L.arithmetic .right, L.mesh 2, L.arithmetic .right⟩]

def fieldHeightWrites (L : HeightLayout R) : List R :=
  L.arithmetic .right :: BernsteinAffineHeight.destinations L.arithmetic

variable [DecidableEq R]

def meshCapResult (L : HeightLayout R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (meshCapCode L) s

structure FieldHeightWords (L : HeightLayout R) (s : RegisterState R) (B n N J : ℕ) : Prop where
  sourceWidth : s.bank (heightSource L) = (B : ℚ)
  one : s.bank (L.arithmetic .one) = 1
  degree : s.bank (L.mesh 0) = (n : ℚ)
  grid : s.bank (L.mesh 1) = (N : ℚ)
  directions : s.bank (L.mesh 2) = (J : ℚ)

theorem meshCap_preserves (L : HeightLayout R) (s : RegisterState R) {r : R} (hr : r ≠ L.arithmetic .right) :
    (meshCapResult L s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro op hm
  simp only [meshCapCode, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact hr

private theorem meshCap_loaded {L : HeightLayout R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L s B n N J) :
    BernsteinAffineHeight.Loaded L.arithmetic (meshCapResult L s) B (n + N + J) := by
  have separate (i : Fin 3) : L.mesh i ≠ L.arithmetic .right :=
    fun he => L.cap_outside_mesh ⟨i, he⟩
  refine ⟨(meshCap_preserves L s (L.arithmetic.injective.ne (by decide))).trans h.sourceWidth,
    ?_, (meshCap_preserves L s (L.arithmetic.injective.ne (by decide))).trans h.one⟩
  simp [meshCapResult, meshCapCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
    separate, h.degree, h.grid, h.directions, Nat.cast_add]

def fieldHeightResult (L : HeightLayout R) (k l terminalSteps extraSteps columnSteps : ℕ) (s : RegisterState R) :
    RegisterState R :=
  BernsteinAffineHeight.result L.arithmetic (fieldHeightCoefficients k l terminalSteps extraSteps columnSteps)
    (meshCapResult L s)

theorem fieldHeight_exact {L : HeightLayout R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L s B n N J) (k l terminalSteps extraSteps columnSteps : ℕ) :
    (fieldHeightResult L k l terminalSteps extraSteps columnSteps s).bank (heightWord L) =
      (computedFieldHeight k l terminalSteps extraSteps columnSteps B (n + N + J) : ℚ) :=
  (BernsteinAffineHeight.result_exact (meshCap_loaded h) _).height

theorem fieldHeight_preserves (L : HeightLayout R) (k l terminalSteps extraSteps columnSteps : ℕ)
    (s : RegisterState R) {r : R} (hr : r ∉ fieldHeightWrites L) :
    (fieldHeightResult L k l terminalSteps extraSteps columnSteps s).bank r = s.bank r :=
  (BernsteinAffineHeight.result_preserves _ _ _ (fun hm => hr (List.mem_cons_of_mem _ hm))).trans
    (meshCap_preserves L s (fun he => hr (List.mem_cons.mpr (Or.inl he))))

theorem fieldHeight_fits {L : HeightLayout R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L s B n N J) (k l terminalSteps extraSteps columnSteps : ℕ)
    (fit : BankFits (listHeight extraSteps (beforeHeightWidth k l terminalSteps B (n + N + J))) s) :
    BankFits (computedFieldHeight k l terminalSteps extraSteps columnSteps B (n + N + J))
      (fieldHeightResult L k l terminalSteps extraSteps columnSteps s) := by
  have hi := (fixedList_bounds (meshCapCode L) s fit).2
  have hBound := afterMeshCapWidth_le_computed k l terminalSteps extraSteps columnSteps B (n + N + J)
  have hScale : afterMeshCapWidth k l terminalSteps extraSteps 1 1 ≤
      computedFieldHeight k l terminalSteps extraSteps columnSteps B (n + N + J) := by
    rw [computedFieldHeight_formula]
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
  exact BernsteinAffineHeight.result_fits_declared (meshCap_loaded h) _ hi hBound hScale hScale

variable [Fintype R]

def fieldHeightRoutine (solver : KhachiyanBinarySolver) (L : HeightLayout R)
    (k l terminalSteps extraSteps columnSteps : ℕ) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (meshCapCode L)).followedBy
    (BernsteinAffineHeight.routine solver L.arithmetic (fieldHeightCoefficients k l terminalSteps extraSteps columnSteps))

def fieldHeightTime (solver : KhachiyanBinarySolver) (k l terminalSteps extraSteps columnSteps C : ℕ) : ℕ :=
  (2 * stepBudget solver (listHeight 2 C) + 1) +
    BernsteinAffineHeight.budget solver (fieldHeightCoefficients k l terminalSteps extraSteps columnSteps) (listHeight 2 C)

def fieldHeightInTime (solver : KhachiyanBinarySolver) (L : HeightLayout R) (s : RegisterState R)
    (k l terminalSteps extraSteps columnSteps : ℕ) {C : ℕ} (fit : BankFits C s) :
    (fieldHeightRoutine solver L k l terminalSteps extraSteps columnSteps).Runs (memory solver s)
      (memory solver (fieldHeightResult L k l terminalSteps extraSteps columnSteps s))
      (fieldHeightTime solver k l terminalSteps extraSteps columnSteps C) :=
  Routine.followedByInTime _ _ (fixedListInTime solver (meshCapCode L) s fit)
    (BernsteinAffineHeight.inTime solver L.arithmetic _ _ (fixedList_bounds (meshCapCode L) s fit).2)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
