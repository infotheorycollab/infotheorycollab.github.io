import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Uniform second moments from the cumulative-arrival bound on a fluid-scaled backlog. -/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- If a backlog grows by at most a fixed multiple of total arrivals, then on any horizon
    of at most `scale * horizon` slots its scaled square has a uniform integral bound. The
    estimate requires only a common arrival second-moment bound and applies to every time in
    the horizon. -/
theorem fluid_scaled_backlog_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (arrivals : ℕ → Ω → ℝ)
    (backlog : Ω → ℝ) (slots : ℕ) {scale horizon coefficient moment : ℝ}
    (hscale : 0 < scale) (horizon_nonneg : 0 ≤ horizon)
    (hcoefficient : 0 ≤ coefficient) (hmoment : 0 ≤ moment)
    (hslots : (slots : ℝ) / scale ≤ horizon)
    (hmeasurable : AEStronglyMeasurable backlog μ)
    (harrivals : ∀ k ω, 0 ≤ arrivals k ω)
    (hbacklog : ∀ ω, 0 ≤ backlog ω)
    (henvelope : ∀ ω, backlog ω ≤ coefficient * (scale + ∑ k ∈ Finset.range slots, arrivals k ω))
    (hintegrable : ∀ k < slots, Integrable (fun ω => arrivals k ω ^ 2) μ)
    (hbounded : ∀ k < slots, (∫ ω, arrivals k ω ^ 2 ∂μ) ≤ moment) :
    Integrable (fun ω => (backlog ω / scale) ^ 2) μ ∧
      (∫ ω, (backlog ω / scale) ^ 2 ∂μ) ≤
        2 * coefficient ^ 2 * (1 + horizon ^ 2 * moment) := by
  let sumSq := fun ω => ∑ k ∈ Finset.range slots, arrivals k ω ^ 2
  let bound := fun ω => 2 * coefficient ^ 2 * (1 + ((slots : ℝ) / scale ^ 2) * sumSq ω)
  have hsumSq : Integrable sumSq μ :=
    integrable_finsetSum _ (fun k hk => hintegrable k (Finset.mem_range.mp hk))
  have hbound : Integrable bound μ :=
    ((integrable_const 1).add (hsumSq.const_mul ((slots : ℝ) / scale ^ 2))).const_mul _
  have hPointwise (ω : Ω) : (backlog ω / scale) ^ 2 ≤ bound ω := by
    let total := ∑ k ∈ Finset.range slots, arrivals k ω
    have htotal : 0 ≤ total := Finset.sum_nonneg fun k _ => harrivals k ω
    have hscaled : backlog ω / scale ≤ coefficient * (1 + total / scale) := by
      calc
        _ ≤ coefficient * (scale + total) / scale :=
          div_le_div_of_nonneg_right (henvelope ω) hscale.le
        _ = _ := by rw [mul_div_assoc, add_div, div_self hscale.ne']
    have hright : 0 ≤ coefficient * (1 + total / scale) := by positivity
    have hsq := (sq_le_sq₀ (div_nonneg (hbacklog ω) hscale.le) hright).2 hscaled
    have hcauchy : total ^ 2 ≤ (slots : ℝ) * sumSq ω := by
      simpa [total, sumSq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range slots) (fun _ => (1 : ℝ)) (fun k => arrivals k ω)
    have hcauchyScaled : (total / scale) ^ 2 ≤ ((slots : ℝ) / scale ^ 2) * sumSq ω := by
      rw [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hcauchy (sq_nonneg _)
    have hYoung : (1 + total / scale) ^ 2 ≤ 2 * (1 + (total / scale) ^ 2) := by
      nlinarith only [sq_nonneg (1 - total / scale)]
    calc
      (backlog ω / scale) ^ 2 ≤ (coefficient * (1 + total / scale)) ^ 2 := hsq
      _ ≤ coefficient ^ 2 * (2 * (1 + (total / scale) ^ 2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hYoung (sq_nonneg _)
      _ = 2 * coefficient ^ 2 * (1 + (total / scale) ^ 2) := by ring
      _ ≤ bound ω := mul_le_mul_of_nonneg_left (add_le_add_right hcauchyScaled 1) (by positivity)
  have hint : Integrable (fun ω => (backlog ω / scale) ^ 2) μ := by
    apply hbound.mono' (by fun_prop)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (backlog ω / scale))]
      exact hPointwise ω
  refine ⟨hint, (integral_mono hint hbound hPointwise).trans ?_⟩
  have hmean : (∫ ω, sumSq ω ∂μ) ≤ (slots : ℝ) * moment := by
    unfold sumSq
    rw [integral_finsetSum _ (fun k hk => hintegrable k (Finset.mem_range.mp hk))]
    calc
      _ ≤ ∑ _k ∈ Finset.range slots, moment :=
        Finset.sum_le_sum fun k hk => hbounded k (Finset.mem_range.mp hk)
      _ = _ := by simp [nsmul_eq_mul]
  have hcoef : 0 ≤ (slots : ℝ) / scale ^ 2 := by positivity
  have hquotient : 0 ≤ (slots : ℝ) / scale := by positivity
  have hscaleBound : ((slots : ℝ) / scale ^ 2) * (∫ ω, sumSq ω ∂μ) ≤ horizon ^ 2 * moment := by
    calc
      _ ≤ ((slots : ℝ) / scale ^ 2) * ((slots : ℝ) * moment) := mul_le_mul_of_nonneg_left hmean hcoef
      _ = ((slots : ℝ) / scale) ^ 2 * moment := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hquotient horizon_nonneg).2 hslots) hmoment
  unfold bound
  rw [integral_const_mul, integral_add (integrable_const 1) (hsumSq.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hscaleBound 1) (by positivity)

private theorem mean_le_tail_add_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (hnonnegative : ∀ ω, 0 ≤ X ω) (hsecond : Integrable (fun ω => X ω ^ 2) μ)
    {t R : ℝ} (ht : 0 ≤ t) (hR : 0 < R) :
    (∫ ω, X ω ∂μ) ≤ t + R * μ.real {ω | t < X ω} + (∫ ω, X ω ^ 2 ∂μ) / R := by
  let tail := {ω | t < X ω}
  have htail : MeasurableSet tail := measurableSet_lt measurable_const hX
  have hXint : Integrable X μ := by
    apply ((integrable_const (1 : ℝ)).add hsecond).mono' hX.aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonnegative ω)]
    change X ω ≤ 1 + X ω ^ 2
    nlinarith only [sq_nonneg (X ω - 1), hnonnegative ω]
  have hI := (integrable_const R : Integrable (fun _ : Ω => R) μ).indicator htail
  have hSum : Integrable (fun ω => t + tail.indicator (fun _ => R) ω) μ :=
    (integrable_const t).add hI
  have hB := hSum.add (hsecond.const_mul (1 / R))
  have hPointwise (ω : Ω) :
      X ω ≤ t + tail.indicator (fun _ => R) ω + (1 / R) * X ω ^ 2 := by
    rw [one_div_mul_eq_div]
    have hsq : 0 ≤ X ω ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
    by_cases hn : t < X ω
    · have hn' : ω ∈ tail := hn
      rw [Set.indicator_of_mem hn']
      by_cases hsmall : X ω ≤ R
      · linarith only [ht, hsmall, hsq]
      · have hlarge : X ω ≤ X ω ^ 2 / R := by
          apply (le_div_iff₀ hR).2
          simpa only [pow_two] using mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (hnonnegative ω)
        linarith only [ht, hR, hlarge]
    · have hn' : ω ∉ tail := hn
      rw [Set.indicator_of_notMem hn']
      linarith only [hsq, le_of_not_gt hn]
  have h := integral_mono hXint hB hPointwise
  change (∫ ω, X ω ∂μ) ≤ ∫ ω, t + tail.indicator (fun _ => R) ω + (1 / R) * X ω ^ 2 ∂μ at h
  rw [integral_add hSum (hsecond.const_mul (1 / R)),
    integral_add (integrable_const t) hI, integral_const, probReal_univ, one_smul,
    integral_indicator_const R htail, smul_eq_mul, integral_const_mul, one_div_mul_eq_div] at h
  simpa only [tail, mul_comm (μ.real {ω | t < X ω}) R] using h

/-- Bounded second moments let convergence in probability to zero control the means,
    even when the probability law changes with the starting state. -/
theorem tendsto_mean_zero_of_uniform_second_moment {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (X : ∀ n, Ω n → ℝ)
    (hX : ∀ n, Measurable (X n)) (hnonnegative : ∀ n ω, 0 ≤ X n ω)
    (hsecond : ∀ n, Integrable (fun ω => X n ω ^ 2) (μ n))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, (∫ ω, X n ω ^ 2 ∂μ n) ≤ C)
    (htail : ∀ t : ℝ, 0 < t → Tendsto (fun n => (μ n).real {ω | t < X n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg (hnonnegative n))
  · intro ε hε
    let t : ℝ := ε / 3
    let R : ℝ := (C + 1) / t
    have ht : 0 < t := by dsimp [t]; positivity
    have hR : 0 < R := div_pos (by linarith only [hC]) ht
    have hmeanTail := (htail t ht).eventually_lt_const (show 0 < t / R from div_pos ht hR)
    filter_upwards [hmeanTail] with n hn
    have htailBound : R * (μ n).real {ω | t < X n ω} < t := by
      have heq : R * (t / R) = t := (mul_comm _ _).trans (div_mul_cancel₀ t hR.ne')
      exact (mul_lt_mul_of_pos_left hn hR).trans_eq heq
    have hmomentBound : C / R < t := by
      apply (div_lt_iff₀ hR).2
      have heq : t * R = C + 1 := (mul_comm _ _).trans (div_mul_cancel₀ (C + 1) ht.ne')
      linarith only [heq]
    calc
      (∫ ω, X n ω ∂μ n) ≤
          t + R * (μ n).real {ω | t < X n ω} + (∫ ω, X n ω ^ 2 ∂μ n) / R :=
        mean_le_tail_add_second_moment (μ n) (X n) (hX n) (hnonnegative n) (hsecond n) ht.le hR
      _ < ε := by
        have hb := (div_le_div_of_nonneg_right (hbound n) hR.le).trans_lt hmomentBound
        change R * (μ n).real {ω | t < X n ω} < ε / 3 at htailBound
        change (∫ ω, X n ω ^ 2 ∂μ n) / R < ε / 3 at hb
        change ε / 3 + _ + _ < ε
        linarith only [htailBound, hb]

/-- Mean convergence on every sequence of diverging potentials gives a uniform contraction
    outside a bounded potential sublevel set. -/
theorem fluid_mean_contraction {S : Type*} (potential meanAfter : S → ℝ)
    (hscaled : ∀ seq : ℕ → S,
      Tendsto (fun n => potential (seq n)) atTop atTop →
      Tendsto (fun n => meanAfter (seq n) / potential (seq n)) atTop (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R < potential x → meanAfter x ≤ potential x / 2 := by
  classical
  by_contra! hbad
  have hbadAt (n : ℕ) : ∃ x, (n : ℝ) + 1 < potential x ∧ potential x / 2 < meanAfter x :=
    hbad ((n : ℝ) + 1) (by positivity)
  choose seq hpotential hmean using hbadAt
  have hdiverge : Tendsto (fun n => potential (seq n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    exact eventually_atTop.2 ⟨N, fun n hn => by
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hN, hcast, hpotential n]⟩
  have hev := (hscaled seq hdiverge).eventually_lt_const (show 0 < (1 / 2 : ℝ) by norm_num)
  obtain ⟨n, hn⟩ := hev.exists
  have hpos : 0 < potential (seq n) := (by positivity : 0 < (n : ℝ) + 1).trans (hpotential n)
  have hlt : 1 / 2 < meanAfter (seq n) / potential (seq n) :=
    (lt_div_iff₀ hpos).2 (by linarith only [hmean n])
  exact (not_lt_of_ge hn.le) hlt

open Lean Elab Command in
run_cmd do
  for n in [``fluid_scaled_backlog_second_moment, ``tendsto_mean_zero_of_uniform_second_moment,
      ``fluid_mean_contraction] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
