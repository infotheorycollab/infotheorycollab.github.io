import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Sampling

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lift_max {Ω : Type} [MeasurableSpace Ω] {X Y : Ω → EuclideanSpace ℝ ι}
    (P : Measure Ω) [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y)
    (C : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) (hf : C.fst = P.map X)
    (hi : Integrable maxError C) {δ : ℝ} (h : ∀ z, maxError (Y z, X z) ≤ δ) :
    ∃ M : Measure (Ω × EuclideanSpace ℝ ι), M.fst = P ∧ M.snd = C.snd ∧
      Integrable (fun z => maxError (Y z.1,z.2)) M ∧
      ∫ z, maxError (Y z.1,z.2) ∂M ≤ (∫ z, maxError z ∂C) + δ := by
  obtain ⟨M,h1,h2⟩ := lift_coupling P hX C hf
  haveI : IsProbabilityMeasure M := ⟨by rw [← Measure.fst_univ,h1,measure_univ]⟩
  have hm : MeasurePreserving (fun z => (X z.1,z.2)) M C :=
    ⟨(hX.comp measurable_fst).prodMk measurable_snd,h2⟩
  have hx : Integrable (fun z => maxError (X z.1,z.2)) M := hm.integrable_comp_of_integrable hi
  have hc : Continuous (maxError (ι := ι)) := by unfold maxError; fun_prop
  have ht (z : Ω × EuclideanSpace ℝ ι) :
      maxError (Y z.1,z.2) ≤ maxError (X z.1,z.2) + δ := by
    apply le_trans _ (add_le_add_right (h z.1) _)
    rw [add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub (WithLp.ofLp (Y z.1)) (WithLp.ofLp (X z.1))
      (WithLp.ofLp z.2)
  have hy : Integrable (fun z => maxError (Y z.1,z.2)) M := by
    apply (hx.add (integrable_const δ)).mono'
      (hc.measurable.comp ((hY.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    filter_upwards with z
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ maxError (Y z.1,z.2) from norm_nonneg _)]
    exact ht z
  refine ⟨M,h1,?_,hy,(integral_mono hy (hx.add (integrable_const δ)) ht).trans_eq ?_⟩
  · rw [← h2,Measure.snd,Measure.snd,Measure.map_map measurable_snd hm.measurable]
    rfl
  · simp only [Pi.add_apply]
    rw [integral_add hx (integrable_const δ),integral_const,probReal_univ,one_smul,
      ← h2,integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]


theorem point_coupling (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hq : p.q j ∈ Interior) (L : Measure (Points (sites p T j))),
      IsProbabilityMeasure L →
      ∃ M : ℕ → Measure (Sample (sites p T j) × EuclideanSpace ℝ ι),
      (∀ k ≤ sites p T j, (M k).fst = sampleLaw (sites p T j) k L ∧
        (M k).snd = multivariateGaussian 0 (covMatrix T u) ∧
          Integrable (fun z => maxError (pointVector z.1 T (w p j) u,z.2)) (M k)) ∧
      (∑ m, (masks hq (sites p T j)).pmf m *
        ∫ z, maxError (pointVector z.1 T (w p j) u,z.2) ∂M (count m)) < ε := by
  filter_upwards [averaged_coupling p hT u hu hε, (sites_top p hT).eventually (eventually_gt_atTop 0),
    (physical_scales p).1.eventually (eventually_gt_atTop 0)] with j hc hn hw
  intro hq L hL
  obtain ⟨C,hC,hb⟩ := hc hq
  have hX : Measurable (fun z : Sample (sites p T j) => roundedVector z.1 T (w p j) u) :=
    (measurable_of_finite (fun m : Word (sites p T j) => roundedVector m T (w p j) u)).comp measurable_fst
  have hh := fun k hk => lift_max (sampleLaw (sites p T j) k L) hX
    (point_measurable T (w p j) u) (C k)
    ((hC k hk).1.trans (sample_rounded p hT u j k hk L).symm)
    (hC k hk).2.2 (fun z => point_bound z hn hT hw hu)
  choose! M h1 h2 hi he using hh
  refine ⟨M,fun k hk => ⟨h1 k hk,(h2 k hk).trans (hC k hk).2.1,hi k hk⟩, ?_⟩
  apply lt_of_le_of_lt _ hb
  calc
    _ ≤ ∑ m, (masks hq (sites p T j)).pmf m *
        ((∫ z, maxError z ∂C (count m)) + 1/w p j) := by
      apply Finset.sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (he _ (count_bound m)) ((masks hq _).nonneg m)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul]

run_cmd do
  for result in #[``lift_max, ``point_coupling] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
