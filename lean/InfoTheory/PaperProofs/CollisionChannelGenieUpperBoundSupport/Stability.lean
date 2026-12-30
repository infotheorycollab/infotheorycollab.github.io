import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! The operational stability step. Only the one-time Poisson marginals are needed. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem shiftMass (r : ℝ≥0) {g : ℕ → ℝ} {s : ℝ}
    (h : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial * g (n+1)) s) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial * (n : ℝ) * g n)
      ((r : ℝ) * s) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  convert h.mul_left (r : ℝ) using 1
  ext n
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

omit [IsProbabilityMeasure P] in
theorem arrivalMoments {r : ℝ≥0} {N : Ω → ℕ} (h : HasLaw N (poissonMeasure r) P) :
    Integrable (fun ω => (N ω : ℝ)) P ∧ (∫ ω, (N ω : ℝ) ∂P) = r ∧
    Integrable (fun ω => ((N ω : ℝ) - r)^2) P ∧
    (∫ ω, ((N ω : ℝ) - r)^2 ∂P) = r := by
  have h0 := hasSum_one_poissonMeasure r
  have h1 : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial * (n : ℝ)) (r : ℝ) := by
    simpa using shiftMass r (g := fun _ => 1) (s := 1) (by simpa using h0)
  have h2 := shiftMass r (g := fun n => n) (s := (r : ℝ) + 1) (by
    simpa [mul_add] using h1.add h0)
  have hv : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial *
      ((n : ℝ) - r)^2) (r : ℝ) := by
    convert (h2.sub (h1.mul_left (2 * (r : ℝ)))).add (h0.mul_left ((r : ℝ)^2)) using 1
    · ext n; ring
    · ring
  refine ⟨h.integrable_comp (f := fun n => (n : ℝ)) ?_, ?_,
    h.integrable_comp (f := fun n => ((n : ℝ) - r)^2) ?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    simpa using h1.summable
  · refine (h.integral_comp (f := fun n => (n : ℝ)) .of_discrete).trans ?_
    rw [integral_poissonMeasure]
    simpa using h1.tsum_eq
  · rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hv.summable
  · refine (h.integral_comp (f := fun n => ((n : ℝ) - r)^2) .of_discrete).trans ?_
    rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using hv.tsum_eq

/-- Backlog per slot converging to zero in probability gives the rate bound.
No independence of the policy from the arrival process is assumed. -/
theorem stable_rate_le {r : ℝ≥0} {N : ℕ → Ω → ℕ} {J : ℕ → Ω → ℝ} {c : ℝ}
    (hN : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P)
    (hJ : ∀ t, Integrable (J t) P) (hj : ∀ t, ∀ᵐ ω ∂P, 0 ≤ J t ω)
    (hc : ∀ t : ℕ, 0 < t → (∫ ω, J t ω ∂P) ≤ c * t)
    (hs : TendstoInMeasure P (fun t ω => ((N t ω : ℝ) - J t ω) / t) atTop
      (fun _ => (0 : ℝ))) : (r : ℝ) ≤ c := by
  by_contra! h
  let ε : ℝ := (r - c) / 4
  have he : 0 < ε := by unfold ε; linarith
  let B (t : ℕ) := {ω | ε ≤ ‖((N t ω : ℝ) - J t ω) / t - 0‖}
  have hb : Tendsto (fun t => P.real (B t)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_measureReal_norm.mp hs ε he
  have ht : Tendsto (fun t : ℕ => ε*c + 2*ε^2 + (r : ℝ) / t + P.real (B t)*(ε*r))
      atTop (𝓝 (ε*c + 2*ε^2)) := by
    simpa using (tendsto_const_nhds (x := ε*c + 2*ε^2) |>.add
      (tendsto_const_nhds (x := (r : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)).add
        (hb.mul_const (ε*r))
  have hr : ε * (r : ℝ) ≤ ε*c + 2*ε^2 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with t ht'
    have hp : 0 < (t : ℝ) := by exact_mod_cast ht'
    obtain ⟨_, _, hi, hv⟩ := arrivalMoments (hN t)
    push_cast at hi hv
    let I := toMeasurable P (B t)
    have hm : MeasurableSet I := measurableSet_toMeasurable _ _
    have hI := (integrable_const (μ := P) (ε*(r : ℝ))).indicator hm
    have hineq : (∫ _ : Ω, ε*(r : ℝ) ∂P) ≤
        ∫ ω, ε * (J t ω / t) + 2*ε^2 +
          ((N t ω : ℝ) - r * (t : ℝ))^2 / (t : ℝ)^2 +
          I.indicator (fun _ => ε*(r : ℝ)) ω ∂P := by
      apply integral_mono_ae (integrable_const _)
        (((((hJ t).div_const _).const_mul _).add (integrable_const _)).add
          (hi.div_const _ ) |>.add hI)
      filter_upwards [hj t] with ω hω
      simp only [Pi.add_apply]; by_cases hw : ω ∈ I
      · rw [Set.indicator_of_mem hw]
        exact le_add_of_nonneg_left (by positivity)
      rw [Set.indicator_of_notMem hw, add_zero]
      have hn : ω ∉ B t := fun a => hw (subset_toMeasurable P _ a)
      have ha := lt_of_not_ge (show ¬ ε ≤ ‖((N t ω : ℝ) - J t ω) / t - 0‖ from hn)
      rw [sub_zero, Real.norm_eq_abs] at ha
      have hl := (le_abs_self _).trans ha.le
      have hh : ε * ((r : ℝ) - (N t ω : ℝ)/t) ≤
          ε^2 + ((N t ω : ℝ) - r * (t : ℝ))^2 / (t : ℝ)^2 := by
        rw [← div_pow, sub_div, mul_div_cancel_right₀ _ hp.ne']
        nlinarith [sq_nonneg (ε + (N t ω : ℝ)/t - r)]
      rw [sub_div] at hl
      linarith [mul_le_mul_of_nonneg_left hl he.le]
    rw [integral_const, probReal_univ, one_smul, integral_add _ hI,
      integral_add _ (hi.div_const _), integral_add _ (integrable_const _),
      integral_const_mul, integral_div, integral_const, probReal_univ, one_smul,
      integral_div, hv, integral_indicator_const _ hm, smul_eq_mul] at hineq
    · have hmeas : P.real I = P.real (B t) := by simp [I, measureReal_def]
      rw [hmeas, show (r : ℝ) * t / (t : ℝ)^2 = r / (t : ℝ) by field_simp] at hineq
      linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr (hc t ht')) he.le]
    all_goals fun_prop (disch := assumption)
  unfold ε at hr
  nlinarith

/-- Finite Cesàro mean delay in the form of an eventual linear bound
on expected total delay D. The age inequality counts packets arrived
by t that are still outstanding M slots later. -/
theorem delay_rate_le {r : ℝ≥0} {N : ℕ → Ω → ℕ} {J D : ℕ → Ω → ℝ} {c L : ℝ}
    (hN : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P)
    (hJ : ∀ t, Integrable (J t) P)
    (hc : ∀ t : ℕ, 0 < t → (∫ ω, J t ω ∂P) ≤ c * t)
    (hage : ∀ t M : ℕ, ∀ᵐ ω ∂P, (M : ℝ) * ((N t ω : ℝ) - J (t+M) ω) ≤ D (t+M) ω)
    (hd : ∀ᶠ t : ℕ in atTop, Integrable (D t) P ∧ (∫ ω, D t ω ∂P) ≤ L*t) :
    (r : ℝ) ≤ c := by
  by_contra! h
  obtain ⟨M,hM⟩ := exists_nat_gt (L / ((r : ℝ) - c))
  have hp := (div_lt_iff₀ (sub_pos.mpr h)).mp hM
  obtain ⟨n,hn⟩ := exists_nat_gt ((L*M + M*c*M) / (M*((r : ℝ)-c) - L))
  have hs := (div_lt_iff₀ (sub_pos.mpr hp)).mp hn
  obtain ⟨b,hb⟩ := eventually_atTop.1 hd
  let t := n + b + 1
  have ht : (n : ℝ) ≤ t := Nat.cast_le.mpr (by unfold t; omega)
  obtain ⟨hi,hl⟩ := hb (t+M) (by unfold t; omega)
  obtain ⟨ha,he,_⟩ := arrivalMoments (hN t)
  have heq : (∫ ω, (M : ℝ) * ((N t ω : ℝ) - J (t+M) ω) ∂P) ≤
      L*((t+M : ℕ) : ℝ) :=
    le_trans (integral_mono_ae ((ha.sub (hJ (t+M))).const_mul _) hi (hage t M)) hl
  rw [integral_const_mul, integral_sub ha (hJ (t+M)), he] at heq
  have hj := mul_le_mul_of_nonneg_left (hc (t+M) (by unfold t; omega)) (Nat.cast_nonneg (α := ℝ) M)
  push_cast at heq hj
  linarith [mul_le_mul_of_nonneg_right ht (sub_pos.mpr hp).le]

/-- The supremum step works also for an empty set of attainable rates. -/
theorem stable_capacity_le {c : ℝ} (hc : 0 < c) {R : Set ℝ} (h : ∀ r ∈ R, r ≤ c) :
    sSup R ≤ c := by
  rcases R.eq_empty_or_nonempty with hR | hR
  · simpa [hR] using hc.le
  exact csSup_le hR h

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
