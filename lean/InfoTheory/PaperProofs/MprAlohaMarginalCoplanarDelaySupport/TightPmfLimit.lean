import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-! Tightness preserves total mass in a pointwise limit of discrete probability laws. -/

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Finite-set tightness and convergence of singleton masses give a probability limit. -/
theorem pmf_limit_of_finite_tightness {X : Type*} (ν : ℕ → PMF X) (g : X → ℝ)
    (hlim : ∀ x, Tendsto (fun n => (ν n x).toReal) atTop (𝓝 (g x)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ s : Finset X,
      ∀ᶠ n in atTop, 1 - ε ≤ ∑ x ∈ s, (ν n x).toReal) :
    ∃ π : PMF X, ∀ x, (π x).toReal = g x := by
  have hg (x : X) : 0 ≤ g x := ge_of_tendsto' (hlim x) (fun _ => ENNReal.toReal_nonneg)
  have hsum (s : Finset X) : Tendsto (fun n => ∑ x ∈ s, (ν n x).toReal) atTop
      (𝓝 (∑ x ∈ s, g x)) := by
    apply tendsto_finsetSum
    exact fun x _ => hlim x
  have hpartial (s : Finset X) : ∑ x ∈ s, g x ≤ 1 := by
    apply le_of_tendsto' (hsum s)
    intro n
    rw [← ENNReal.toReal_sum (fun x _ => (ν n).apply_ne_top x), ← ENNReal.toReal_one]
    apply ENNReal.toReal_mono ENNReal.one_ne_top
    simpa using (sum_le_tsum (f := fun x => ν n x) s)
  let weight := fun x => ENNReal.ofReal (g x)
  have hpartialWeight (s : Finset X) :
      (∑ x ∈ s, weight x) = ENNReal.ofReal (∑ x ∈ s, g x) :=
    (ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x)).symm
  have hupper : ∑' x, weight x ≤ 1 := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    rw [hpartialWeight]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hpartial s)
  have hfinite : (∑' x, weight x) ≠ ∞ := ne_of_lt (hupper.trans_lt ENNReal.one_lt_top)
  have hs : (∑' x, weight x).toReal = 1 := by
    apply le_antisymm (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hupper)
    by_contra! hlt
    let ε := (1 - (∑' x, weight x).toReal) / 2
    obtain ⟨s, htail⟩ := htight ε (by dsimp [ε]; linarith only [hlt])
    have hnear := ge_of_tendsto (hsum s) htail
    have hle := ENNReal.toReal_mono hfinite (sum_le_tsum (f := weight) s)
    rw [hpartialWeight, ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hg x)] at hle
    dsimp [ε] at hnear
    linarith only [hlt, hnear, hle]
  have hone : ∑' x, weight x = 1 :=
    (ENNReal.toReal_eq_toReal_iff' hfinite ENNReal.one_ne_top).1 (by simpa using hs)
  let π : PMF X := ⟨weight, ENNReal.summable.hasSum_iff.2 hone⟩
  exact ⟨π, fun x => ENNReal.toReal_ofReal (hg x)⟩

/-- The equivalent version for probabilities outside finite state sets. -/
theorem pmf_limit_of_tightness {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : ℕ → PMF X) (g : X → ℝ)
    (hlim : ∀ x, Tendsto (fun n => (ν n x).toReal) atTop (𝓝 (g x)))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s : Finset X,
      ∀ᶠ n in atTop, (ν n).toMeasure (s : Set X)ᶜ ≤ ε) :
    ∃ π : PMF X, ∀ x, Tendsto (fun n => (ν n x).toReal) atTop (𝓝 (π x).toReal) := by
  obtain ⟨π, hπ⟩ := pmf_limit_of_finite_tightness ν g hlim (by
    intro ε hε
    obtain ⟨s, hs⟩ := htight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨s, hs.mono fun n hn => ?_⟩
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal hε.le] at hm
    change (ν n).toMeasure.real (s : Set X)ᶜ ≤ ε at hm
    rw [measureReal_compl (Finset.measurableSet s), probReal_univ, measureReal_def,
      PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun x _ => (ν n).apply_ne_top x)] at hm
    linarith only [hm])
  exact ⟨π, fun x => by rw [hπ x]; exact hlim x⟩

/-- Convergence to a probability law implies eventual finite-set tightness. -/
theorem pmf_eventually_tight_of_pointwise {X : Type*} (ν : ℕ → PMF X) (π : PMF X)
    (hlim : ∀ x, Tendsto (fun n => (ν n x).toReal) atTop (𝓝 (π x).toReal))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset X, ∀ᶠ n in atTop, 1 - ε ≤ ∑ x ∈ s, (ν n x).toReal := by
  classical
  have hπ : HasSum (fun x => (π x).toReal) (1 : ℝ) := by
    have hs := ENNReal.hasSum_toReal π.tsum_coe_ne_top
    rw [← ENNReal.tsum_toReal_eq π.apply_ne_top, π.tsum_coe, ENNReal.toReal_one] at hs
    exact hs
  have hnear : ∀ᶠ s : Finset X in atTop, 1 - ε < ∑ x ∈ s, (π x).toReal :=
    hπ.eventually_const_lt (by linarith only [hε])
  obtain ⟨s, hs⟩ := hnear.exists
  have hsum : Tendsto (fun n => ∑ x ∈ s, (ν n x).toReal) atTop
      (𝓝 (∑ x ∈ s, (π x).toReal)) := by
    apply tendsto_finsetSum
    exact fun x _ => hlim x
  exact ⟨s, (hsum.eventually_const_lt hs).mono fun _ h => h.le⟩

open Lean Elab Command in
run_cmd do
  for n in [``pmf_limit_of_finite_tightness, ``pmf_limit_of_tightness, ``pmf_eventually_tight_of_pointwise] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
