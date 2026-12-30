import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedRunningBrackets

/-! Uniform monotone lower names from computable rational stage evaluations. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational decode_maxRationalCode maxRationalCode maxRationalCode_primrec
    runningMaxRationalCode runningMaxRationalCode_mono)

theorem computable_uniform_runningMax {I : Type*} [Primcodable I]
    {stage : I × ℕ → ℕ} (hstage : Computable stage) :
    Computable (fun z : I × ℕ => runningMaxRationalCode (fun n => stage (z.1, n)) z.2) := by
  have hbase : Computable (fun z : I × ℕ => stage (z.1, 0)) :=
    hstage.comp (Computable.fst.pair (Computable.const 0))
  have hquery : Computable (fun z : (I × ℕ) × (ℕ × ℕ) => (z.1.1, z.2.1 + 1)) :=
    (Computable.fst.comp Computable.fst).pair
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
  have hstep : Computable₂ (fun (x : I × ℕ) (q : ℕ × ℕ) =>
      maxRationalCode (q.2, stage (x.1, q.1 + 1))) := by
    exact (maxRationalCode_primrec.to_comp.comp
      ((Computable.snd.comp Computable.snd).pair (hstage.comp hquery))).to₂
  exact Computable.nat_rec Computable.snd hbase hstep

/-- A single computable sequence constructor produces lower names for every valid instance. -/
theorem uniform_computable_lower_names {I : Type*} [Primcodable I]
    (valid : I → Prop) (target : I → ℝ) (stage : I × ℕ → ℕ) (hstage : Computable stage)
    (hsafe : ∀ i, valid i → ∀ n, (decodeBudgetRational (stage (i, n)) : ℝ) ≤ target i)
    (hlimit : ∀ i, valid i → Tendsto (fun n => (decodeBudgetRational (stage (i, n)) : ℝ))
      atTop (𝓝 (target i))) :
    ∃ lower : I × ℕ → ℕ, Computable lower ∧ ∀ i, valid i →
      Monotone (fun n => decodeBudgetRational (lower (i, n))) ∧
      (∀ n, (decodeBudgetRational (lower (i, n)) : ℝ) ≤ target i) ∧
      Tendsto (fun n => (decodeBudgetRational (lower (i, n)) : ℝ)) atTop (𝓝 (target i)) := by
  refine ⟨fun z => runningMaxRationalCode (fun n => stage (z.1, n)) z.2,
    computable_uniform_runningMax hstage, ?_⟩
  intro i hi
  let f : ℕ → ℕ := fun n => stage (i, n)
  have hcap (n : ℕ) : (decodeBudgetRational (runningMaxRationalCode f n) : ℝ) ≤ target i := by
    induction n with
    | zero => exact hsafe i hi 0
    | succ n ih =>
      change (decodeBudgetRational (maxRationalCode (runningMaxRationalCode f n, f (n+1))) : ℝ)
        ≤ target i
      rw [decode_maxRationalCode, Rat.cast_max]
      exact max_le ih (hsafe i hi (n+1))
  have hpoint (n : ℕ) :
      (decodeBudgetRational (f n) : ℝ) ≤ (decodeBudgetRational (runningMaxRationalCode f n) : ℝ) := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      change (decodeBudgetRational (f (n+1)) : ℝ) ≤
        (decodeBudgetRational (maxRationalCode (runningMaxRationalCode f n, f (n+1))) : ℝ)
      rw [decode_maxRationalCode, Rat.cast_max]
      exact le_max_right _ _
  refine ⟨runningMaxRationalCode_mono f, hcap, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hlimit i hi) tendsto_const_nhds hpoint hcap

run_cmd do
  for decl in #[``computable_uniform_runningMax, ``uniform_computable_lower_names] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
