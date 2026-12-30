import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryTruncation
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryPhaseDensity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Carry-phase identity for countable noise

Uniform control of the output likelihood ratio on each interior phase extends
the finitely supported conditional information identity to arbitrary integer
noise, without assuming finite noise entropy.
-/

open MeasureTheory Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

noncomputable def carryPhasePair (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (W : GroupPMF ℤ) (g f : ℝ) : ℝ :=
  if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
    klDivGroup
      (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2)
        (fun j : Fin (n + 1) => shiftPMF W ((r : ℤ) * (j : ℤ))))
      (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2)
        (fun j : Fin (n + 1) => shiftPMF W ((r : ℤ) * (j : ℤ))))
  else 0

private theorem carryPhasePair_measurable (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ) :
    Measurable (fun p : ℝ × ℝ => carryPhasePair n hn r W p.1 p.2) := by
  let D : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1
  let A (j : Fin (n + 1)) (p : ℝ × ℝ) : ℝ :=
    if p.2 < p.1 then
      if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0
    else
      if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0
  let B (j : Fin (n + 1)) (p : ℝ × ℝ) : ℝ := irwinHallPDF (n + 1) ((j : ℝ) + p.1)
  let K (j : Fin (n + 1)) (y : ℤ) := (shiftPMF W ((r : ℤ) * (j : ℤ))).pmf y
  let P (y : ℤ) (p : ℝ × ℝ) := ∑ j : Fin (n + 1), A j p * K j y
  let Q (y : ℤ) (p : ℝ × ℝ) := ∑ j : Fin (n + 1), B j p * K j y
  have hA (j : Fin (n + 1)) : Measurable (A j) := by
    unfold A
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ ?_
    · split_ifs with hj
      · exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
      · exact measurable_const
    · split_ifs with hj
      · exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
      · exact measurable_const
  have hB (j : Fin (n + 1)) : Measurable (B j) :=
    (irwinHallPDF_measurable _).comp (measurable_const.add measurable_fst)
  have hP (y : ℤ) : Measurable (P y) := Finset.measurable_sum _ fun j _ =>
    (hA j).mul measurable_const
  have hQ (y : ℤ) : Measurable (Q y) := Finset.measurable_sum _ fun j _ =>
    (hB j).mul measurable_const
  have he : (fun p : ℝ × ℝ => carryPhasePair n hn r W p.1 p.2) =
      D.indicator (fun p => ∑' y : ℤ, carryKLTerm (P y p) (Q y p)) := by
    funext p
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp]
      unfold carryPhasePair
      change (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) at hp
      rw [dite_eq_left hp]
      rfl
    · rw [Set.indicator_of_notMem hp]
      exact dite_eq_right hp
  rw [he]
  apply Measurable.indicator _ (measurableSet_Ioo.prod measurableSet_Ioo)
  apply Measurable.tsum
  intro y
  simp_rw [carryKLTerm_eq_mul_log]
  exact (hP y).mul (Real.measurable_log.comp ((hP y).div (hQ y)))

private theorem channelPushforward_ge_mul {V : Type*} [Fintype V] (A B : ProbDist V)
    (K : V → GroupPMF ℤ) {a : ℝ} (ha : 0 ≤ a) (hB : ∀ j, a ≤ B.pmf j) (y : ℤ) :
    a * (channelPushforward A K).pmf y ≤ (channelPushforward B K).pmf y := by
  change a * (∑ j : V, A.pmf j * (K j).pmf y) ≤ ∑ j : V, B.pmf j * (K j).pmf y
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hAj : A.pmf j ≤ 1 := by
    rw [← A.sum_one]
    exact Finset.single_le_sum (fun i _ => A.nonneg i) (Finset.mem_univ j)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right ha hAj).trans (hB j))
    ((K j).nonneg y)

private theorem channelPushforward_tendsto_of_dominated {V : Type*} [Fintype V]
    (A : ProbDist V) (r : V → ℤ) (W : GroupPMF ℤ) (Wm : ℕ → GroupPMF ℤ)
    {C : ℝ} (hdom : ∀ m y, (Wm m).pmf y ≤ C * W.pmf y)
    (hconv : ∀ y, Tendsto (fun m => (Wm m).pmf y) atTop (𝓝 (W.pmf y))) :
    (∀ m y, (channelPushforward A (fun j => shiftPMF (Wm m) (r j))).pmf y ≤
      C * (channelPushforward A (fun j => shiftPMF W (r j))).pmf y) ∧
    (∀ y, Tendsto (fun m => (channelPushforward A (fun j => shiftPMF (Wm m) (r j))).pmf y)
      atTop (𝓝 ((channelPushforward A (fun j => shiftPMF W (r j))).pmf y))) := by
  constructor
  · intro m y
    change (∑ j : V, A.pmf j * (Wm m).pmf (y - r j)) ≤ C * (∑ j : V, A.pmf j * W.pmf (y - r j))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hdom m (y - r j)) (A.nonneg j)
  · intro y
    change Tendsto (fun m => ∑ j : V, A.pmf j * (Wm m).pmf (y - r j)) atTop
      (𝓝 (∑ j : V, A.pmf j * W.pmf (y - r j)))
    exact tendsto_finsetSum _ fun j _ => (hconv (y - r j)).const_mul _

private theorem carryPhase_logEnvelope_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun g => 1 - Real.log (c * (g * (1 - g)) ^ n)) (Set.Ioo 0 1) volume := by
  have hlog : IntegrableOn Real.log (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.mono_set Set.Ioo_subset_Ioc_self
  have hlog' : IntegrableOn (fun g : ℝ => Real.log (1 - g)) (Set.Ioo 0 1) volume := by
    have hi := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1
    have hi' : IntervalIntegrable (fun g : ℝ => Real.log (1 - g)) volume 0 1 := by
      simpa using hi.symm
    exact hi'.1.mono_set Set.Ioo_subset_Ioc_self
  have hconst : IntegrableOn (fun _ : ℝ => 1 - Real.log c) (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  refine (hconst.sub ((hlog.add hlog').const_mul (n : ℝ))).congr_fun ?_ measurableSet_Ioo
  intro g hg
  have hp : 0 < g * (1 - g) := mul_pos hg.1 (sub_pos.mpr hg.2)
  change (1 - Real.log c) - (n : ℝ) * (Real.log g + Real.log (1 - g)) =
    1 - Real.log (c * (g * (1 - g)) ^ n)
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hp.ne'), Real.log_pow,
    Real.log_mul hg.1.ne' (sub_pos.mpr hg.2).ne']
  ring

private theorem carryPhasePair_integrals_tendsto (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (W : GroupPMF ℤ) (Wm : ℕ → GroupPMF ℤ) {C : ℝ}
    (hdom : ∀ m y, (Wm m).pmf y ≤ C * W.pmf y)
    (hconv : ∀ y, Tendsto (fun m => (Wm m).pmf y) atTop (𝓝 (W.pmf y))) :
    Tendsto (fun m => ∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1,
      carryPhasePair n hn r (Wm m) g f) atTop
      (𝓝 (∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1, carryPhasePair n hn r W g f)) := by
  obtain ⟨c, hc, hc₁, hweights⟩ := carryPhase_weight_lower n
  let a (g : ℝ) := c * (g * (1 - g)) ^ n
  let b (g : ℝ) := 1 - Real.log (a g)
  have ha (g : ℝ) (hg : g ∈ Set.Ioo (0 : ℝ) 1) : 0 < a g :=
    mul_pos hc (pow_pos (mul_pos hg.1 (sub_pos.mpr hg.2)) _)
  have ha₁ (g : ℝ) (hg : g ∈ Set.Ioo (0 : ℝ) 1) : a g ≤ 1 := by
    have hg₀ := hg.1.le
    have hg₁ := hg.2.le
    have hprod₀ := mul_nonneg hg₀ (sub_nonneg.mpr hg₁)
    have hprod₁ : g * (1 - g) ≤ 1 :=
      (mul_le_of_le_one_right hg₀ (by linarith)).trans hg₁
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hprod₀ hprod₁) hc.le).trans (by simpa using hc₁)
  have hK (g f : ℝ) (hg : g ∈ Set.Ioo (0 : ℝ) 1) (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
      ∀ (V : GroupPMF ℤ) y,
      a g * (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2)
        (fun j : Fin (n + 1) => shiftPMF V ((r : ℤ) * (j : ℤ)))).pmf y ≤
      (channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2)
        (fun j : Fin (n + 1) => shiftPMF V ((r : ℤ) * (j : ℤ)))).pmf y := by
    intro V y
    exact channelPushforward_ge_mul _ _ _ (ha g hg).le (hweights g hg) y
  have hbound (V : GroupPMF ℤ) (g f : ℝ) (hg : g ∈ Set.Ioo (0 : ℝ) 1)
      (hf : f ∈ Set.Ioo (0 : ℝ) 1) : ‖carryPhasePair n hn r V g f‖ ≤ b g := by
    rw [carryPhasePair, dite_eq_left ⟨hg, hf⟩]
    exact carryKLSum_norm_le_of_domination _ _ (ha g hg) (ha₁ g hg) (hK g f hg hf V)
  have hmeas (V : GroupPMF ℤ) : Measurable (fun g =>
      ∫ f in Set.Ioo (0 : ℝ) 1, carryPhasePair n hn r V g f) :=
    ((carryPhasePair_measurable n hn r V).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).measurable
  refine tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun m => (hmeas (Wm m)).aestronglyMeasurable)
    ?_ (carryPhase_logEnvelope_integrable n hc) ?_
  · exact Eventually.of_forall fun m => by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
        with g hg
      have hb : ‖∫ f in Set.Ioo (0 : ℝ) 1, carryPhasePair n hn r (Wm m) g f‖ ≤
          b g * volume.real (Set.Ioo (0 : ℝ) 1) :=
        norm_setIntegral_le_of_norm_le_const_ae measure_Ioo_lt_top
          (ae_restrict_of_forall_mem measurableSet_Ioo fun f hf => hbound (Wm m) g f hg hf)
      simpa [Real.volume_real_Ioo] using hb
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
      with g hg
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => b g)
      (Eventually.of_forall fun m => ?_)
      (Eventually.of_forall fun m => ae_restrict_of_forall_mem measurableSet_Ioo
        fun f hf => hbound (Wm m) g f hg hf) (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · exact ((carryPhasePair_measurable n hn r (Wm m)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
        with f hf
      have hgf : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) := ⟨hg, hf⟩
      simp only [carryPhasePair, dite_eq_left hgf]
      obtain ⟨hP, hPconv⟩ := channelPushforward_tendsto_of_dominated
        (carryCondGivenFG n hn g f hf.1 hf.2) (fun j => (r : ℤ) * (j : ℤ)) W Wm hdom hconv
      obtain ⟨hQ, hQconv⟩ := channelPushforward_tendsto_of_dominated
        (carryCondDist (n + 1) (by omega) g hg.1 hg.2) (fun j => (r : ℤ) * (j : ℤ)) W Wm hdom hconv
      exact carryKLSum_tendsto_of_domination _ _ _ _ (ha g hg) (ha₁ g hg)
        (hK g f hg hf W) (fun m => hK g f hg hf (Wm m))
        (Eventually.of_forall hP) (Eventually.of_forall hQ) hPconv hQconv

/-- The conditional carry-phase mutual information identity holds for every
integer noise law, including those with infinite entropy. -/
theorem carryDiff_eq_phaseMI (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ) :
    carryDiff n hn r W = ∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1,
      carryPhasePair n hn r W g f := by
  obtain ⟨C, hC, Wm, hS, hdom, hconv⟩ := carryNoise_finiteApproximation W
  have hleft := carryDiff_tendsto_of_dominated n hn r W Wm hC hdom hconv
  have hright := carryPhasePair_integrals_tendsto n hn r W Wm hdom hconv
  have he (m : ℕ) :
      carryDiff n hn r (Wm m) = ∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1,
        carryPhasePair n hn r (Wm m) g f :=
    carryDiff_eq_phaseMI_finSupp n hn r (Wm m) (hS m)
  simp_rw [← he] at hright
  exact tendsto_nhds_unique hleft hright

run_cmd do
  for result in #[``carryDiff_eq_phaseMI] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
