import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Rare

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def maxError (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  ‖WithLp.ofLp (z.1 - z.2)‖

theorem maxError_le (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    maxError z ≤ dist z.1 z.2 := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => PiLp.norm_apply_le _ i)

theorem count_bound {n : ℕ} (m : Word n) : count m ≤ n := by
  rw [← count_card]
  simpa using Fintype.card_subtype_le (fun i => m i = true)

/-- The second marginal is the same Gaussian law for every survivor count.
The displayed finite sum is the expectation over the actual deletion count,
and the norm on ordinary functions is the maximum over grid coordinates. -/
theorem averaged_coupling (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ hq : p.q j ∈ Interior,
      ∃ C : ℕ → Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      (∀ k ≤ sites p T j, (C k).fst = slice p hT u j k ∧
        (C k).snd = multivariateGaussian 0 (covMatrix T u) ∧ Integrable maxError (C k)) ∧
      (∑ m, (masks hq (sites p T j)).pmf m * ∫ z, maxError z ∂C (count m)) + 1/w p j < ε := by
  let a := ε/(2*(1+2*T))
  have ha : 0 < a := by unfold a; positivity
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((variance_scale p hT).const_mul 2)).const_mul a
  have ht := lim.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (physical_scales p).1)
  have hb : a*(1+2*T)+0 < ε := by
    unfold a
    have hh : 0 < 1+2*T := by positivity
    rw [add_zero,mul_comm 2 (1+2*T),← div_div,div_right_comm,div_mul_cancel₀ _ hh.ne']
    linarith
  filter_upwards [penalized_coupling p hT u hu ha,
    (sites_top p hT).eventually (eventually_gt_atTop 1),ht.eventually (gt_mem_nhds hb)]
    with j hc hn hl
  intro hq
  unfold SmallCost at hc
  choose! C h1 h2 hi h3 using hc
  have hm (k : ℕ) (hk : k ≤ sites p T j) : Integrable maxError (C k) := by
    apply (hi k hk).mono' (Continuous.aestronglyMeasurable (by unfold maxError; fun_prop))
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ maxError z from norm_nonneg _)]
    exact maxError_le z
  refine ⟨C, fun k hk => ⟨h1 k hk,h2 k hk,hm k hk⟩, ?_⟩
  apply lt_of_le_of_lt _ hl
  apply add_le_add_left
  rw [← expected_penalty hq hn, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((masks hq _).nonneg _)
  exact (integral_mono (hm _ (count_bound m)) (hi _ (count_bound m)) maxError_le).trans
    (h3 _ (count_bound m)).le

run_cmd do
  for result in #[``maxError_le, ``count_bound, ``averaged_coupling] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
