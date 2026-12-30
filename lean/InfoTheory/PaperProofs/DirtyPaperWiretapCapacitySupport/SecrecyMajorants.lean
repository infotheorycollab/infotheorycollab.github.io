import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SecrecySelection

/-! Deterministic book selection from measurable bounds on the physical errors. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open InfoTheory.PaperProofs.FadingBcStochasticOrders

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- Measurable ensemble bounds suffice for selection and strong secrecy
when they dominate the actual decoding error and warden TV pointwise. -/
theorem select_reliable_secret_books
    (C M Y : ℕ → Type)
    [∀ n, MeasurableSpace (C n)] [∀ n, MeasurableSpace (M n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, Fintype (M n)] [∀ n, MeasurableSingletonClass (M n)] [∀ n, StandardBorelSpace (M n)]
    (μ : ∀ n, Measure (C n)) [∀ n, IsProbabilityMeasure (μ n)]
    (P : ∀ n, C n → Measure (M n × Y n)) [∀ n c, IsProbabilityMeasure (P n c)]
    (U : ∀ n, Measure (M n)) [∀ n, IsProbabilityMeasure (U n)]
    (N : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (N n)]
    (err BErr BTV : ∀ n, C n → ℝ) {β R : ℝ} (hβ : 0 < β)
    (hM : ∀ n, 0 < Fintype.card (M n))
    (hU : ∀ n m, U n {m} = (Fintype.card (M n) : ℝ≥0∞)⁻¹)
    (hPM : ∀ n c, (P n c).fst = U n)
    (hE : ∀ n, Integrable (BErr n) (μ n)) (hT : ∀ n, Integrable (BTV n) (μ n))
    (hErr₀ : ∀ n c, 0 ≤ err n c) (hErr : ∀ n c, err n c ≤ BErr n c)
    (hTV : ∀ n c, tvDist (P n c) ((U n).prod (N n)) / 2 ≤ BTV n c)
    (hELim : Tendsto (fun n => ∫ c, BErr n c ∂μ n) atTop (𝓝 0))
    (hTBound : ∀ᶠ n in atTop, (∫ c, BTV n c ∂μ n) ≤ 7 * Real.exp (-(n:ℝ)*β))
    (hRate : ∀ᶠ n in atTop, Real.log (Fintype.card (M n) : ℝ) ≤ (n:ℝ)*R) :
    ∃ book : ∀ n, C n,
      Tendsto (fun n => err n (book n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (jointInformation (P n (book n))).toReal) atTop (𝓝 0) := by
  let tv := fun n (c : C n) => tvDist (P n c) ((U n).prod (N n)) / 2
  have htv₀ (n : ℕ) (c : C n) : 0 ≤ tv n c := div_nonneg tvDist_nonneg (by norm_num)
  have htv₁ (n : ℕ) (c : C n) : tv n c ≤ 1 := by
    have h := tvDist_le_add (μ := P n c) (ν := (U n).prod (N n))
    simp only [probReal_univ] at h
    dsimp [tv]
    linarith
  have hchoice (n : ℕ) : ∃ c : C n,
      BErr n c ≤ 3 * (∫ x, BErr n x ∂μ n) ∧ BTV n c ≤ 3 * (∫ x, BTV n x ∂μ n) :=
    exists_codebook_error_and_tv (μ n) (BErr n) (BTV n) (hE n) (hT n)
      (fun c => (hErr₀ n c).trans (hErr n c)) (fun c => (htv₀ n c).trans (hTV n c))
  choose book hBe hBt using hchoice
  let δ := fun n => tv n (book n)
  have hδ : ∀ᶠ n in atTop, δ n ≤ 21 * Real.exp (-(n:ℝ)*β) := by
    filter_upwards [hTBound] with n hn
    have ht : δ n ≤ BTV n (book n) := hTV n (book n)
    linarith [hBt n]
  refine ⟨book, ?_, ?_⟩
  · have hup := hELim.const_mul (3:ℝ)
    rw [mul_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => hErr₀ n (book n)) (fun n => (hErr n (book n)).trans (hBe n))
  · let logM := fun n => Real.log (Fintype.card (M n) : ℝ)
    have hl (n : ℕ) : 0 ≤ logM n :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr (hM n))
    have hlim := secrecy_budget_tendsto_zero δ logM β R hβ
      (fun n => htv₀ n (book n)) hδ hl hRate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => ENNReal.toReal_nonneg) fun n => ?_
    have hEnt := Real.binEntropy_nonneg (htv₀ n (book n)) (htv₁ n (book n))
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hEnt (mul_nonneg (htv₀ n (book n)) (hl n)))
      (uniform_message_leakage_le_entropy_tv (P n (book n)) (U n) (N n) (hM n) (hU n) (hPM n _))

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``select_reliable_secret_books
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "select_reliable_secret_books depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
