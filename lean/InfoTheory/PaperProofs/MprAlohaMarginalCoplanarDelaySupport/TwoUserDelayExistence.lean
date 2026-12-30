import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TwoUserDelayStationary
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TightPmfLimit
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTickExpectation
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-! The quadratic drift gives tight time-average laws for the two-user delay model. -/

open Filter MeasureTheory Finset
open scoped ENNReal Topology BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

open SlottedAlohaThreeUserStability in
private theorem invariant_of_tight_approximate {X : Type*} [Countable X]
    (K : X → PMF X) (ν : ℕ → PMF X)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ s : Finset X,
      ∀ᶠ n in atTop, 1 - ε ≤ ∑ x ∈ s, (ν n x).toReal)
    (hresidual : ∀ y, Tendsto (fun n => ((ν n).bind K y).toReal - (ν n y).toReal) atTop
      (𝓝 0)) :
    ∃ π : PMF X, π.bind K = π := by
  classical
  let mass : ℕ → X → ℝ := fun n x => (ν n x).toReal
  let box : Set (X → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem (n : ℕ) : mass n ∈ box := by
    intro x _
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa using (ENNReal.toReal_mono ENNReal.one_ne_top ((ν n).coe_le_one x))
  obtain ⟨g, _, φ, hφ, hlim⟩ := hbox.tendsto_subseq hmem
  have hlim' (x : X) : Tendsto (fun n => (ν (φ n) x).toReal) atTop (𝓝 (g x)) :=
    tendsto_pi_nhds.mp hlim x
  have hφtop := hφ.tendsto_atTop
  obtain ⟨π, hπ⟩ := pmf_limit_of_finite_tightness (ν ∘ φ) g hlim' (by
    intro ε hε
    obtain ⟨s, hs⟩ := htight ε hε
    exact ⟨s, hφtop.eventually hs⟩)
  have hmass (x : X) : Tendsto (fun n => (ν (φ n) x).toReal) atTop (𝓝 (π x).toReal) := by
    rw [hπ x]
    exact hlim' x
  refine ⟨π, PMF.ext fun y => ?_⟩
  have hbind := aloha_pmf_bind_tendsto_pointwise (ν ∘ φ) π (fun _ => K) K hmass
    (fun _ _ => tendsto_const_nhds) y
  have heq := tendsto_nhds_unique (hbind.sub (hmass y)) ((hresidual y).comp hφtop)
  exact (ENNReal.toReal_eq_toReal_iff' ((π.bind K).apply_ne_top y) (π.apply_ne_top y)).1
    (sub_eq_zero.mp heq)

private noncomputable def uniformTime (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun _ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _))

private noncomputable def timeAverage {X : Type*} (ν : ℕ → PMF X) (n : ℕ) : PMF X :=
  (uniformTime n).bind fun t => ν t.val

private theorem timeAverage_mass {X : Type*} (ν : ℕ → PMF X) (n : ℕ) (x : X) :
    (timeAverage ν n x).toReal = ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), (ν t x).toReal := by
  rw [timeAverage, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun t _ =>
    ENNReal.mul_ne_top ((uniformTime n).apply_ne_top t) ((ν t.val).apply_ne_top x))]
  simp only [uniformTime, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun t => (ν t x).toReal), Nat.cast_add, Nat.cast_one]

open SlottedAlohaThreeUserStability in
private theorem timeAverage_integral {X : Type*} [MeasurableSpace X] (ν : ℕ → PMF X)
    (n : ℕ) (f : X → ℝ) (hf : Integrable f (timeAverage ν n).toMeasure) :
    (∫ x, f x ∂(timeAverage ν n).toMeasure) =
    ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), ∫ x, f x ∂(ν t).toMeasure := by
  rw [timeAverage, aloha_ct_integral_pmf_bind _ _ _ hf, tsum_fintype]
  simp only [uniformTime, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun t => ∫ x, f x ∂(ν t).toMeasure), Nat.cast_add, Nat.cast_one]

private theorem timeAverage_residual {X : Type*} (K : X → PMF X) (ν : ℕ → PMF X)
    (hstep : ∀ t, (ν t).bind K = ν (t + 1)) (x : X) :
    Tendsto (fun n => ((timeAverage ν n).bind K x).toReal - (timeAverage ν n x).toReal)
      atTop (𝓝 0) := by
  have heq (n : ℕ) : (timeAverage ν n).bind K = timeAverage (fun t => ν (t + 1)) n := by
    simp only [timeAverage, PMF.bind_bind, hstep]
  have hmass (t : ℕ) : (ν t x).toReal ≤ 1 := by
    simpa using (ENNReal.toReal_mono ENNReal.one_ne_top ((ν t).coe_le_one x))
  apply squeeze_zero_norm' _ (by simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  filter_upwards [] with n
  rw [heq, timeAverage_mass, timeAverage_mass, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun t => (ν t x).toReal) (n + 1), Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ((n : ℝ) + 1)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (abs_sub_le_iff.mpr
    ⟨by linarith [hmass (n + 1), ENNReal.toReal_nonneg (a := ν 0 x)],
      by linarith [hmass 0, ENNReal.toReal_nonneg (a := ν (n + 1) x)]⟩)

private theorem integrable_of_finite_pmf_support {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : PMF X) (hν : ν.support.Finite) (f : X → ℝ)
    (hf : Measurable f) : Integrable f ν.toMeasure := by
  let s := hν.toFinset
  have hs : ∀ᵐ x ∂ν.toMeasure, x ∈ ν.support := by
    rw [ae_iff]
    exact (ν.toMeasure_apply_eq_zero_iff hν.measurableSet.compl).2 disjoint_compl_right
  have hB (x : X) (hx : x ∈ ν.support) : ‖f x‖ ≤ ∑ y ∈ s, ‖f y‖ :=
    Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (by simpa [s] using hx)
  exact Integrable.of_bound hf.aestronglyMeasurable _ (hs.mono hB)

private theorem finite_bind_support {X Y : Type*} (ν : PMF X) (K : X → PMF Y)
    (hν : ν.support.Finite) (hK : ∀ x, (K x).support.Finite) : (ν.bind K).support.Finite := by
  rw [PMF.support_bind]
  exact hν.biUnion fun x _ => hK x

namespace TwoUserParams

noncomputable section

variable (P : TwoUserParams)

private def emptyLaw : ℕ → PMF (ℕ × ℕ)
  | 0 => PMF.pure (0, 0)
  | n + 1 => (emptyLaw n).bind P.slotLaw

private theorem finite_emptyLaw_support (n : ℕ) : (P.emptyLaw n).support.Finite := by
  induction n with
  | zero => simp [emptyLaw]
  | succ n hn =>
    apply finite_bind_support _ _ hn
    intro x
    rw [slotLaw, PMF.support_map]
    exact (Set.toFinite _).image _

open SlottedAlohaThreeUserStability in
private theorem emptyLaw_integral_step (t : ℕ) (f : ℕ × ℕ → ℝ) :
    (∫ x, f x ∂(P.emptyLaw (t + 1)).toMeasure) =
    ∫ x, P.twoUserP f x ∂(P.emptyLaw t).toMeasure := by
  have hf := integrable_of_finite_pmf_support _ (P.finite_emptyLaw_support (t + 1)) f
    Measurable.of_discrete
  have hPf := integrable_of_finite_pmf_support _ (P.finite_emptyLaw_support t)
    (P.twoUserP f) Measurable.of_discrete
  rw [PMF.integral_eq_tsum _ _ hPf]
  change Integrable f ((P.emptyLaw t).bind P.slotLaw).toMeasure at hf
  change (∫ x, f x ∂((P.emptyLaw t).bind P.slotLaw).toMeasure) = _
  rw [aloha_ct_integral_pmf_bind _ _ _ hf]
  simp only [P.integral_slotLaw, smul_eq_mul]

/-- Every symmetric two-user delay tuple in the strict service range has an actual
invariant probability law, by the quadratic drift and a tight time-average limit. -/
theorem stationary_law_exists_of_drift : ∃ π : PMF (ℕ × ℕ), π.bind P.slotLaw = π := by
  classical
  let ν := P.emptyLaw
  let W : ℕ × ℕ → ℝ := fun x => (x.1 : ℝ)^2 + (x.2 : ℝ)^2
  have hW (x : ℕ × ℕ) : 0 ≤ W x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS (x : ℕ × ℕ) : 0 ≤ fnS x := by unfold fnS; positivity
  obtain ⟨c, R, hc, hdrift⟩ := P.drift_W_poly_bound 1 le_rfl
  let box (k : ℕ) := (range (k + 1)).product (range (k + 1))
  let err := fun x => P.twoUserP W x - W x + c * fnS x
  let C := ∑ x ∈ box R, |err x|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  have hglobal (x : ℕ × ℕ) : P.twoUserP W x - W x ≤ C - c * fnS x := by
    by_cases hx : x ∈ box R
    · have hb := (le_abs_self (err x)).trans (single_le_sum (fun y _ => abs_nonneg (err y)) hx)
      dsimp only [err] at hb
      linarith only [hb]
    · have hout : R < x.1 ∨ R < x.2 := by
        by_contra! hi
        exact hx (by simp [box, hi.1, hi.2])
      have hb : P.twoUserP W x - W x ≤ -c * fnS x := by
        simpa [W, fnS] using hdrift x.1 x.2 hout
      linarith only [hb, hC]
  let EW (n : ℕ) := ∫ x, W x ∂(ν n).toMeasure
  let ES (n : ℕ) := ∫ x, fnS x ∂(ν n).toMeasure
  have hEW (n : ℕ) : 0 ≤ EW n := integral_nonneg hW
  have hEW0 : EW 0 = 0 := by simp [EW, ν, emptyLaw, W, PMF.toMeasure_pure]
  have hs (n : ℕ) (f : ℕ × ℕ → ℝ) : Integrable f (ν n).toMeasure :=
    integrable_of_finite_pmf_support _ (P.finite_emptyLaw_support n) _ Measurable.of_discrete
  have hstep (n : ℕ) : EW (n + 1) - EW n ≤ C - c * ES n := by
    dsimp only [EW, ES, ν]
    rw [P.emptyLaw_integral_step n W, ← integral_sub (hs n _) (hs n _),
      ← integral_const_mul, ← (show (∫ _ : ℕ × ℕ, C ∂(ν n).toMeasure) = C by
        simp only [integral_const, probReal_univ, one_smul]),
      ← integral_sub (integrable_const _) ((hs n fnS).const_mul c)]
    exact integral_mono (hs n _) (hs n _) hglobal
  have htotal (n : ℕ) : c * (∑ t ∈ range (n + 1), ES t) ≤ ((n : ℝ) + 1) * C := by
    have hbound := sum_le_sum (s := range (n + 1)) (fun t _ => hstep t)
    rw [sum_range_sub, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      Nat.cast_add, Nat.cast_one, hEW0, sub_zero] at hbound
    linarith only [hbound, hEW (n + 1)]
  let avg := timeAverage ν
  have havgFinite (n : ℕ) : (avg n).support.Finite :=
    finite_bind_support _ _ (Set.toFinite _) (fun t => P.finite_emptyLaw_support t.val)
  have havgInt (n : ℕ) (f : ℕ × ℕ → ℝ) : Integrable f (avg n).toMeasure :=
    integrable_of_finite_pmf_support _ (havgFinite n) _ Measurable.of_discrete
  have havgS (n : ℕ) : (∫ x, fnS x ∂(avg n).toMeasure) ≤ C / c := by
    rw [timeAverage_integral ν n fnS (havgInt n fnS)]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
    rw [div_mul_eq_mul_div, mul_comm C]
    apply (le_div_iff₀ hc).2
    simpa only [ES, mul_comm _ c] using htotal n
  apply invariant_of_tight_approximate P.slotLaw avg _ (timeAverage_residual P.slotLaw ν fun _ => rfl)
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((C / c) / ε)
  refine ⟨box k, Eventually.of_forall fun n => ?_⟩
  let outside := ((box k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))ᶜ
  have hout : MeasurableSet outside := (box k).measurableSet.compl
  have hpoint (x : ℕ × ℕ) : outside.indicator (fun _ => (k : ℝ)) x ≤ fnS x := by
    by_cases hx : x ∈ outside
    · rw [Set.indicator_of_mem hx]
      have hn : k < x.1 ∨ k < x.2 := by
        by_contra! hi
        exact hx (by simp [box, hi.1, hi.2])
      unfold fnS
      rcases hn with hn | hn
      · exact (Nat.cast_le.mpr hn.le).trans (le_add_of_nonneg_right (Nat.cast_nonneg x.2))
      · exact (Nat.cast_le.mpr hn.le).trans (le_add_of_nonneg_left (Nat.cast_nonneg x.1))
    · rw [Set.indicator_of_notMem hx]
      exact hS x
  have hb := (integral_mono (havgInt n _) (havgInt n fnS) hpoint).trans (havgS n)
  rw [integral_indicator hout, setIntegral_const, smul_eq_mul, mul_comm] at hb
  have hkpos : (0 : ℝ) < k := (div_nonneg (div_nonneg hC hc.le) hε.le).trans_lt hk
  have htail : (avg n).toMeasure.real outside ≤ ε := by
    have hlt := (div_lt_iff₀ hε).1 hk
    have hbound : (k : ℝ) * (avg n).toMeasure.real outside < (k : ℝ) * ε := by
      calc
        _ ≤ C / c := by simpa only [mul_comm] using hb
        _ < _ := by simpa only [mul_comm] using hlt
    exact (lt_of_mul_lt_mul_left hbound hkpos.le).le
  change (avg n).toMeasure.real (((box k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))ᶜ) ≤ ε at htail
  rw [measureReal_compl (box k).measurableSet, probReal_univ, measureReal_def,
    PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun x _ => (avg n).apply_ne_top x)] at htail
  linarith only [htail]

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``stationary_law_exists_of_drift).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "stationary_law_exists_of_drift depends on disallowed axioms {extra}"

end
end TwoUserParams
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
