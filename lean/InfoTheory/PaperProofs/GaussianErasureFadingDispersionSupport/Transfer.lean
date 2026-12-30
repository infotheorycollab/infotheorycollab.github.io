import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Operational
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.RandomCode

/-! # Exact power and the attained maximum -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

/-- **Exact power from one more channel use.** -/
theorem pad_power {n M : ℕ} {P : ℝ} (hP : 0 ≤ P) (enc : Fin M → Fin n → ℝ)
    {dec : (Fin n → ℝ × ℝ) → Fin M} (hdec : Measurable dec)
    (hpow : ∀ m, ∑ i, enc m i ^ 2 ≤ n * P) :
    ∃ (enc' : Fin M → Fin (n + 1) → ℝ) (dec' : (Fin (n + 1) → ℝ × ℝ) → Fin M), Measurable dec' ∧
      (∀ m, ∑ i, enc' m i ^ 2 = ((n + 1 : ℕ) : ℝ) * P) ∧
      (∀ m, errorProb μH enc' dec' m = errorProb μH enc dec m) ∧ (Blind dec → Blind dec') := by
  let enc' : Fin M → Fin (n + 1) → ℝ := fun m =>
    Fin.snoc (α := fun _ => ℝ) (enc m) (√((n + 1) * P - ∑ i, enc m i ^ 2))
  let π : (Fin (n + 1) → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun o i => o i.castSucc
  have hπ : MeasurePreserving π (blockLaw μH (n + 1)) (blockLaw μH n) := by
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => useLaw μH) (Fin.last n)
    have h2 := (measurePreserving_snd (μ := useLaw μH)
      (ν := Measure.pi fun _ : Fin n => useLaw μH)).comp h1
    have e : π = Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) (Fin.last n)) := by
      ext o i <;> simp [π, MeasurableEquiv.piFinSuccAbove, Fin.removeNth, Fin.succAbove_last, Fin.init]
    rw [e]; exact h2
  refine ⟨enc', fun o => dec (π o), hdec.comp hπ.measurable, fun m => ?_, fun m => ?_,
    fun hb o o' h => hb _ _ fun i => h i.castSucc⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [enc', Fin.snoc_castSucc, Fin.snoc_last]
    rw [Real.sq_sqrt (by have := hpow m; linarith)]
    push_cast; ring
  · have hrec (ω) : π (received (enc' m) ω) = received (enc m) (π ω) := by
      ext i <;> simp [π, received, receive, enc', Fin.snoc_castSucc]
    have hS : MeasurableSet {ω : Fin n → ℝ × ℝ | dec (received (enc m) ω) ≠ m} :=
      ((hdec.comp (measurable_received (enc m))) (measurableSet_singleton m)).compl
    have h1 := hπ.measure_preimage hS.nullMeasurableSet
    rw [errorProb, errorProb, measureReal_def, measureReal_def, ← h1]
    congr 2
    ext ω
    show dec (π (received (enc' m) ω)) ≠ m ↔ dec (received (enc m) (π ω)) ≠ m
    rw [hrec]

/-- A bound on every message error implies both error criteria. -/
lemma ErrorRule.Holds.of_forall {n M : ℕ} (hM : 1 ≤ M) {enc : Fin M → Fin n → ℝ}
    {dec : (Fin n → ℝ × ℝ) → Fin M} {ε : ℝ} (h : ∀ m, errorProb μH enc dec m ≤ ε)
    (e : ErrorRule) : e.Holds μH enc dec ε := by
  cases e
  · exact ErrorRule.Holds.avg (e := .maximal) hM h
  · exact h

/-- A finite upper bound on achievable sizes makes `Mstar` a maximum. -/
lemma Mstar_spec {P ε B : ℝ} {r : PowerRule} {e : ErrorRule} {n M : ℕ} (hM : 1 ≤ M)
    (hach : Achievable μH P ε r e n M)
    (hB : ∀ M, 1 ≤ M → Achievable μH P ε r e n M → Real.log M ≤ B) :
    1 ≤ Mstar μH P ε r e n ∧ Achievable μH P ε r e n (Mstar μH P ε r e n) ∧
      M ≤ Mstar μH P ε r e n := by
  have hbdd : BddAbove {M | Achievable μH P ε r e n M} := by
    refine ⟨⌈Real.exp B⌉₊, fun M' h => ?_⟩
    rcases Nat.eq_zero_or_pos M' with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · have h1 := hB M' h0 h
      have h2 : (M' : ℝ) ≤ Real.exp B := by
        rwa [← Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      exact_mod_cast h2.trans (Nat.le_ceil _)
  have h1 : M ≤ Mstar μH P ε r e n := le_csSup hbdd hach
  exact ⟨hM.trans h1, Nat.sSup_mem ⟨M, hach⟩ hbdd, h1⟩

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
