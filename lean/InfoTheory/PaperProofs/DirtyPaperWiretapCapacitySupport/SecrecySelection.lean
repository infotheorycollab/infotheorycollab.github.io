import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SecrecyFromTV
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.CodebookSelection

/-! Deterministic reliable and strongly secret codebook selection from the
ensemble error and total variation bounds of the manuscript. -/

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

open InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The two ensemble bounds in Step 2 suffice for deterministic
reliability and strong secrecy at the stated finite message sizes. -/
theorem exists_reliable_secret_codebook_sequence
    (C M Y : ℕ → Type)
    [∀ n, MeasurableSpace (C n)] [∀ n, MeasurableSpace (M n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, Fintype (M n)] [∀ n, MeasurableSingletonClass (M n)] [∀ n, StandardBorelSpace (M n)]
    (μ : ∀ n, Measure (C n)) [∀ n, IsProbabilityMeasure (μ n)]
    (P : ∀ n, C n → Measure (M n × Y n)) [∀ n c, IsProbabilityMeasure (P n c)]
    (U : ∀ n, Measure (M n)) [∀ n, IsProbabilityMeasure (U n)]
    (N : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (N n)]
    (err : ∀ n, C n → ℝ) (β R : ℝ) (hβ : 0 < β)
    (hM : ∀ n, 0 < Fintype.card (M n))
    (hU : ∀ n m, U n {m} = (Fintype.card (M n) : ℝ≥0∞)⁻¹)
    (hPM : ∀ n c, (P n c).fst = U n)
    (herr : ∀ n, Integrable (err n) (μ n)) (herr₀ : ∀ n c, 0 ≤ err n c)
    (hErrLim : Tendsto (fun n => ∫ c, err n c ∂μ n) atTop (𝓝 0))
    (hTV : ∀ n, Integrable (fun c => tvDist (P n c) ((U n).prod (N n)) / 2) (μ n))
    (hTVBound : ∀ᶠ n in atTop,
      (∫ c, tvDist (P n c) ((U n).prod (N n)) / 2 ∂μ n) ≤ 7 * Real.exp (-(n : ℝ) * β))
    (hRate : ∀ᶠ n in atTop, Real.log (Fintype.card (M n) : ℝ) ≤ (n : ℝ)*R) :
    ∃ book : ∀ n, C n,
      (∀ n, err n (book n) ≤ 3 * (∫ c, err n c ∂μ n)) ∧
      (∀ᶠ n in atTop,
        tvDist (P n (book n)) ((U n).prod (N n)) / 2 ≤ 21 * Real.exp (-(n : ℝ) * β)) ∧
      Tendsto (fun n => err n (book n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (jointInformation (P n (book n))).toReal) atTop (𝓝 0) := by
  let tv := fun n (c : C n) => tvDist (P n c) ((U n).prod (N n)) / 2
  have hv₀ (n : ℕ) (c : C n) : 0 ≤ tv n c := div_nonneg tvDist_nonneg (by norm_num)
  have hv₁ (n : ℕ) (c : C n) : tv n c ≤ 1 := by
    have h := tvDist_le_add (μ := P n c) (ν := (U n).prod (N n))
    simp only [probReal_univ] at h
    dsimp [tv]
    linarith
  have hchoice (n : ℕ) : ∃ c : C n, err n c ≤ 3 * (∫ x, err n x ∂μ n) ∧
      tv n c ≤ 3 * (∫ x, tv n x ∂μ n) :=
    exists_codebook_error_and_tv (μ n) (err n) (tv n) (herr n) (hTV n) (herr₀ n) (hv₀ n)
  choose book herr' htv' using hchoice
  let δ := fun n => tv n (book n)
  have hd : ∀ᶠ n in atTop, δ n ≤ 21 * Real.exp (-(n : ℝ) * β) := by
    filter_upwards [hTVBound] with n hn
    dsimp [δ]
    linarith [htv' n]
  refine ⟨book, herr', hd, ?_, ?_⟩
  · have hup := hErrLim.const_mul (3 : ℝ)
    rw [mul_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => herr₀ n (book n)) herr'
  · let logM := fun n => Real.log (Fintype.card (M n) : ℝ)
    have hlog (n : ℕ) : 0 ≤ logM n :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr (hM n))
    have hlim := secrecy_budget_tendsto_zero δ logM β R hβ
      (fun n => hv₀ n (book n)) hd hlog hRate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => ENNReal.toReal_nonneg) fun n => ?_
    have hEnt := Real.binEntropy_nonneg (hv₀ n (book n)) (hv₁ n (book n))
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hEnt (mul_nonneg (hv₀ n (book n)) (hlog n)))
      (uniform_message_leakage_le_entropy_tv (P n (book n)) (U n) (N n) (hM n) (hU n) (hPM n _))

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``exists_reliable_secret_codebook_sequence
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_reliable_secret_codebook_sequence depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
