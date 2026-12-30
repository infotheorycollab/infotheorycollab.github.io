import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableLowerSequence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableUpperSequence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.MonotoneEffectiveBracketSearch
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeStrictOrder
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse

/-! Proposition 1: Effective computability of C(a) for every computable a ∈ (0, ∞). -/
open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] addRationalCode negateRationalCode inverseRationalCode
  natRationalCode rationalCodeLT

/-- Proposition 1 (Effective Computability of C(a)):
For every computable a ∈ (0, ∞), there exists an effective algorithm producing
monotonically converging rational lower and upper bounds on C(a) of arbitrarily small gap. -/
theorem entropyApproximationConstant_effectively_computable {A : ℝ} (hA : 0 < A)
    (hcomp : entropyBudgetComputable A) :
    ∃ lo hi : ℕ → ℕ, Computable lo ∧ Computable hi ∧
      Monotone (fun n => decodeBudgetRational (lo n)) ∧
      Antitone (fun n => decodeBudgetRational (hi n)) ∧
      (∀ n, (decodeBudgetRational (lo n) : ℝ) ≤ entropyApproximationConstant A) ∧
      (∀ n, entropyApproximationConstant A ≤ (decodeBudgetRational (hi n) : ℝ)) ∧
      Tendsto (fun n => (decodeBudgetRational (lo n) : ℝ)) atTop
        (𝓝 (entropyApproximationConstant A)) ∧
      Tendsto (fun n => (decodeBudgetRational (hi n) : ℝ)) atTop
        (𝓝 (entropyApproximationConstant A)) ∧
      ∀ k : ℕ,
        ((decodeBudgetRational (hi k) - decodeBudgetRational (lo k) : ℚ) : ℝ) <
          1 / ((k : ℝ) + 1) := by
  obtain ⟨name, hname, hfast⟩ := hcomp
  obtain ⟨low, hlow_comp, _, hlow_sound, hlow_tendsto⟩ :=
    computable_lower_sequence hA name hname hfast
  obtain ⟨up, hup_comp, _, hup_sound, hup_tendsto⟩ :=
    computable_upper_sequence hA name hname hfast
  let gapCode : ℕ → ℕ := fun n => addRationalCode (up n, negateRationalCode (low n))
  let tolCode : ℕ → ℕ := fun k => inverseRationalCode (natRationalCode (k + 1))
  let P : ℕ → ℕ → Prop := fun k n => rationalCodeLT (gapCode n, tolCode k)
  let : DecidableRel P := fun k n => inferInstanceAs (Decidable (rationalCodeLT (gapCode n, tolCode k)))
  have hgap_comp : Computable gapCode :=
    addRationalCode_primrec.to_comp.comp
      (hup_comp.pair (negateRationalCode_primrec.to_comp.comp hlow_comp))
  have htol_comp : Computable tolCode :=
    inverseRationalCode_primrec.to_comp.comp
      (natRationalCode_primrec.to_comp.comp (Primrec.succ.to_comp))
  have hP : ComputablePred (fun z : ℕ × ℕ => P z.1 z.2) := by
    have hcompP : Computable (fun z : ℕ × ℕ => decide (rationalCodeLT (gapCode z.2, tolCode z.1))) :=
      rationalCodeLT_primrec.decide.to_comp.comp
        ((hgap_comp.comp Computable.snd).pair (htol_comp.comp Computable.fst))
    have hpred := Computable.computablePred hcompP
    exact hpred.of_eq fun z => by simp [P]
  have hgap_tendsto : Tendsto
      (fun n => (decodeBudgetRational (up n) : ℝ) - (decodeBudgetRational (low n) : ℝ))
      atTop (𝓝 0) := by
    simpa [sub_self] using hup_tendsto.sub hlow_tendsto
  have hex : ∀ k, ∃ n, P k n := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨n, hn⟩ := (hgap_tendsto.eventually (Iio_mem_nhds hpos)).exists
    refine ⟨n, ?_⟩
    dsimp [P]
    rw [rationalCodeLT_correct]
    dsimp [gapCode, tolCode]
    rw [decode_addRationalCode, decode_negateRationalCode, decode_inverseRationalCode,
      decode_natRationalCode]
    have hreal : ((decodeBudgetRational (up n) + -decodeBudgetRational (low n) : ℚ) : ℝ) <
        ((((k + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by
      push_cast
      simpa [sub_eq_add_neg, one_div] using hn
    exact_mod_cast hreal
  have hsound : ∀ k n, P k n →
      (decodeBudgetRational (low n) : ℝ) ≤ entropyApproximationConstant A ∧
      entropyApproximationConstant A ≤ (decodeBudgetRational (up n) : ℝ) ∧
      ((decodeBudgetRational (up n) - decodeBudgetRational (low n) : ℚ) : ℝ) <
        1 / ((k : ℝ) + 1) := by
    intro k n hkn
    refine ⟨hlow_sound n, hup_sound n, ?_⟩
    dsimp [P] at hkn
    rw [rationalCodeLT_correct] at hkn
    dsimp [gapCode, tolCode] at hkn
    rw [decode_addRationalCode, decode_negateRationalCode, decode_inverseRationalCode,
      decode_natRationalCode] at hkn
    have hreal : ((decodeBudgetRational (up n) + -decodeBudgetRational (low n) : ℚ) : ℝ) <
        ((((k + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by exact_mod_cast hkn
    push_cast at hreal ⊢
    simpa [sub_eq_add_neg, one_div] using hreal
  obtain ⟨lo, hi, hlo_comp, hhi_comp, hlo_mono, hhi_anti, hbr⟩ :=
    computable_monotone_brackets_of_certificates P hP hex low up hlow_comp hup_comp
      (entropyApproximationConstant A) hsound
  have htol_tendsto : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo_lim : Tendsto (fun n => (decodeBudgetRational (lo n) : ℝ)) atTop
      (𝓝 (entropyApproximationConstant A)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => entropyApproximationConstant A - 1 / ((n : ℝ) + 1))
      (h := fun _ : ℕ => entropyApproximationConstant A) ?_ tendsto_const_nhds ?_ ?_
    · simpa [sub_zero] using tendsto_const_nhds.sub htol_tendsto
    · intro n
      have h2 := (hbr n).2.1
      have h3 := (hbr n).2.2
      push_cast at h3
      linarith
    · intro n
      exact (hbr n).1
  have hhi_lim : Tendsto (fun n => (decodeBudgetRational (hi n) : ℝ)) atTop
      (𝓝 (entropyApproximationConstant A)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ => entropyApproximationConstant A)
      (h := fun n : ℕ => entropyApproximationConstant A + 1 / ((n : ℝ) + 1))
      tendsto_const_nhds ?_ ?_ ?_
    · simpa [add_zero] using tendsto_const_nhds.add htol_tendsto
    · intro n
      exact (hbr n).2.1
    · intro n
      have h1 := (hbr n).1
      have h3 := (hbr n).2.2
      push_cast at h3
      linarith
  exact ⟨lo, hi, hlo_comp, hhi_comp, hlo_mono, hhi_anti,
    fun n => (hbr n).1, fun n => (hbr n).2.1, hlo_lim, hhi_lim, fun k => (hbr k).2.2⟩

run_cmd do
  for declaration in #[``entropyApproximationConstant_effectively_computable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
