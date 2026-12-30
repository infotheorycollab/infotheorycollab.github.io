import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Typical

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem crude_coupling (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hi : Integrable (fun x => ‖x‖^2) P)
    (hj : Integrable (fun x => ‖x‖^2) Q)
    {R ε : ℝ} (hR : 0 < R)
    (hb : 1 + R + ((∫ x, ‖x‖^2 ∂P) + ∫ x, ‖x‖^2 ∂Q)/R < ε) :
    SmallCost P Q ε := by
  obtain ⟨h1,h2⟩ := coupling_cost P Q (P.prod Q) Measure.fst_prod Measure.snd_prod hi hj
    zero_lt_one hR
  refine ⟨P.prod Q,Measure.fst_prod,Measure.snd_prod,h1,h2.trans_lt (lt_of_le_of_lt ?_ hb)⟩
  gcongr
  exact mul_le_of_le_one_left hR.le measureReal_le_one

theorem penalized_coupling (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k ≤ sites p T j,
      SmallCost (slice p hT u j k) (multivariateGaussian 0 (covMatrix T u))
        (ε * penalty (sites p T j) k (p.q j) (w p j)) := by
  let D := ∫ x, ‖x‖^2 ∂multivariateGaussian 0 (covMatrix T u)
  obtain ⟨R,hR⟩ := exists_gt (max 0 ((Fintype.card ι:ℝ)/ε))
  obtain ⟨hR0,hR1⟩ := max_lt_iff.mp hR
  rw [div_lt_iff₀ hε] at hR1
  obtain ⟨b,hb⟩ := exists_gt (max 1 ((1+R+D/R)/ε))
  obtain ⟨hb0,hb1⟩ := max_lt_iff.mp hb
  rw [div_lt_iff₀ hε] at hb1
  filter_upwards [typical_coupling p hT u hu hb0.le hε,
    (physical_scales p).1.eventually (eventually_gt_atTop 0),
    (sites_top p hT).eventually (eventually_gt_atTop 1)] with j hc hw hn
  intro k hk
  let t := timeScale (sites p T j) k (w p j)
  let e := ((k:ℝ)-(sites p T j:ℝ)*p.q j)/w p j
  have ht : 0 ≤ t := by
    have ha : (1:ℝ) < sites p T j := by exact_mod_cast hn
    exact div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (by exact_mod_cast hk))) (sub_nonneg.mpr ha.le)) (sq_nonneg _)
  change SmallCost _ _ (ε * (1+t+e^2))
  rcases le_or_gt |e| b with he|he
  · obtain ⟨C,h1,h2,h3,h4⟩ := hc k hk he
    exact ⟨C,h1,h2,h3,h4.trans_le (le_mul_of_one_le_right hε.le
      (by linarith [sq_nonneg e]))⟩
  · let A := experiment p hT u (k := fun l => min k (sites p T l)) (fun l => min_le_right _ _)
    have hm : ∫ x, ‖x‖^2 ∂(slice p hT u j k) ≤ (Fintype.card ι:ℝ)*t := by
      have hh := second_bound A j hn hw
      have hx : A.k j = (k:ℝ) := by simp [A,experiment,hk]
      rw [hx] at hh
      exact hh
    apply crude_coupling _ _ (count_integrable A j _) (gaussian_integrable T u) hR0
    have ha : (Fintype.card ι:ℝ)*t/R ≤ ε*t := by
      rw [div_le_iff₀ hR0]
      nlinarith [mul_le_mul_of_nonneg_right hR1.le ht]
    have he' : b ≤ e^2 := by nlinarith [sq_abs e]
    change 1+R+((∫ x, ‖x‖^2 ∂(slice p hT u j k))+D)/R < ε*(1+t+e^2)
    rw [add_div]
    linarith [div_le_div_of_nonneg_right hm hR0.le,mul_le_mul_of_nonneg_left he' hε.le]

run_cmd do
  for result in #[``crude_coupling, ``penalized_coupling] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
