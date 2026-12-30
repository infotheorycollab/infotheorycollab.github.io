import Mathlib.Probability.CondVar
import Mathlib.Probability.Martingale.Basic
import Lean.Util.CollectAxioms

/-! Square submartingales and accumulated increment energy for the fluid errors. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The square of a square-integrable real martingale is a submartingale. -/
theorem mpr_martingale_square_submartingale {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    Submartingale (fun n z => M n z ^ 2) F μ := by
  refine ⟨fun n => (hM.stronglyMeasurable n).pow 2, ?_, fun n => (hL2 n).integrable_sq⟩
  intro i j hij
  have hnonneg : 0 ≤ᵐ[μ] ProbabilityTheory.condVar (F i) (M j) μ := by
    unfold ProbabilityTheory.condVar
    exact condExp_nonneg (Eventually.of_forall fun z => sq_nonneg _)
  filter_upwards [hnonneg, ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp
    (F.le i) (hL2 j), hM.condExp_ae_eq hij] with z hz hvar hcond
  change 0 ≤ ProbabilityTheory.condVar (F i) (M j) μ z at hz
  change ProbabilityTheory.condVar (F i) (M j) μ z =
    μ[(M j) ^ 2 | F i] z - (μ[M j | F i] z) ^ 2 at hvar
  change M i z ^ 2 ≤ μ[(M j) ^ 2 | F i] z
  rw [hvar, hcond] at hz
  linarith only [hz]

/-- Exact second-moment advance for one centered martingale increment. -/
theorem mpr_martingale_second_moment_succ {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    (∫ z, M (n + 1) z ^ 2 ∂μ) =
      (∫ z, M n z ^ 2 ∂μ) + ∫ z, (M (n + 1) z - M n z) ^ 2 ∂μ := by
  let d := M (n + 1) - M n
  have hd : MemLp d 2 μ := (hL2 (n + 1)).sub (hL2 n)
  have hdInt : Integrable d μ := hd.integrable (by norm_num)
  have hprod : Integrable (M n * d) μ :=
    memLp_one_iff_integrable.mp ((hL2 n).mul hd)
  have hzero : μ[d | F n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (m := F n) (hM.integrable (n+1)) (hM.integrable n),
      hM.condExp_ae_eq (Nat.le_succ n), hM.condExp_ae_eq (le_refl n)] with z hsub hs hn
    change μ[d | F n] z = 0
    simpa [d, hs, hn] using hsub
  have horth : ∫ z, (M n * d) z ∂μ = 0 := by
    rw [← integral_condExp (F.le n) (f := M n * d)]
    have h := condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable n) hprod hdInt
    have he : μ[M n * d | F n] =ᵐ[μ] 0 := by
      filter_upwards [h, hzero] with z hz hz0
      simp only [Pi.mul_apply] at hz
      simp [hz, hz0]
    simpa using integral_congr_ae he
  let f : Ω → ℝ := fun z => M n z ^ 2
  let g : Ω → ℝ := fun z => 2 * (M n * d) z
  let h : Ω → ℝ := fun z => d z ^ 2
  have hf : Integrable f μ := (hL2 n).integrable_sq
  have hg : Integrable g μ := hprod.const_mul 2
  have hh : Integrable h μ := hd.integrable_sq
  have hexp : (fun z => M (n+1) z ^ 2) = f + g + h := by
    funext z
    simp [f, g, h, d]
    ring
  have hsum : (∫ z, (f + g + h) z ∂μ) =
      (∫ z, f z ∂μ) + (∫ z, g z ∂μ) + ∫ z, h z ∂μ :=
    (integral_add (hf.add hg) hh).trans
      (congrArg (fun v : ℝ => v + ∫ z, h z ∂μ) (integral_add hf hg))
  have hg0 : (∫ z, g z ∂μ) = 0 := by
    calc
      (∫ z, g z ∂μ) = 2 * ∫ z, (M n * d) z ∂μ := integral_const_mul 2 (M n * d)
      _ = 0 := by rw [horth, mul_zero]
  rw [hexp, hsum, hg0]
  simp [f, h, d]

/-- With zero initial value and bounded increment second moments, the martingale
second moments grow at most linearly in the number of slots. -/
theorem mpr_martingale_second_moment_le {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (h0 : ∀ z, M 0 z = 0) (C : ℝ)
    (hstep : ∀ n, (∫ z, (M (n + 1) z - M n z) ^ 2 ∂μ) ≤ C) :
    ∀ n : ℕ, (∫ z, M n z ^ 2 ∂μ) ≤ C * (n : ℝ) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [mpr_martingale_second_moment_succ μ F M hM hL2 n, Nat.cast_succ]
    linarith only [ih, hstep n]

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_martingale_square_submartingale, ``mpr_martingale_second_moment_succ,
      ``mpr_martingale_second_moment_le] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
