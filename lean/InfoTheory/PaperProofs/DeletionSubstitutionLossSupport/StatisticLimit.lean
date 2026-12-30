import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankMoments
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {J : Type} [Fintype J] [DecidableEq J]
variable {K : ∀ n, Ω n → ℕ} {T B D : ℝ}
noncomputable section

theorem target_bound {g r : Test} (hg : Regular g T B) (hD : ∀ z, |g z| ≤ D) (hr : ∀ z, |r z| ≤ 1)
    (z : ℝ × ℝ) : |g z*r z| ≤ (domain T B).indicator (fun _ => D) z := by
  by_cases h : z ∈ domain T B
  · rw [Set.indicator_of_mem h,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hr z)).trans (hD z)
  rw [Set.indicator_of_notMem h,hg.support _ h,zero_mul,abs_zero]

theorem centered_integral {g : J → Test} (u : J) {r : Test}
    (hg : Regular (g u) T B) (hD : ∀ z, |g u z| ≤ D) (hr : ∀ z, |r z| ≤ 1) (hm : Measurable r)
    {H h ρ : ℝ} (hH : 0 < H) (hh : 0 < h) (ha : ρ^4*H*h ≤ 2)
    {k : ℕ} (z : Word k) :
    Integrable (centeredPair (g u) r H h ρ z) ∧
    (∀ t, |centeredPair (g u) r H h ρ z t| ≤ (domain T B).indicator (fun _ => 3*D) t) ∧
    (∫ t, centeredPair (g u) r H h ρ z t) = meanStat g H h ρ z u - ∫ t, g u t * r t := by
  have ht : Integrable (fun t => g u t*r t) :=
    (envelope_integrable T B D).mono' (hg.measurable.mul hm).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact target_bound hg hD hr t)
  obtain ⟨hi,he⟩ := sampled_integral (ρ := ρ) z hH hh g u
  refine ⟨(hi.const_mul _).sub ht,fun t => ?_,?_⟩
  · by_cases hhT : t ∈ domain T B
    · have hp := (abs_nonneg _).trans (hD t)
      have hv := target_bound hg hD hr t
      rw [Set.indicator_of_mem hhT] at hv
      rw [Set.indicator_of_mem hhT,centeredPair]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ρ^4*H*h)]
      linarith [mul_le_mul ha (sampled_bound hH hh hp hD z t) (abs_nonneg _) (by norm_num)]
    rw [Set.indicator_of_notMem hhT,centeredPair,sampled_off hH hh hg z t hhT,hg.support _ hhT]
    simp
  · unfold centeredPair
    rw [integral_sub (hi.const_mul _) ht,integral_const_mul,he]

theorem statistic_limit (p : Path) (hT : 0 < T) (Q : ∀ n, ProbDist (Ω n))
    (Z : ∀ n i, Word (K n i)) {g : J → Test} (u : J) {r : Test}
    (hg : Regular (g u) T B) (hr : ∀ z, |r z| ≤ 1) (hm : Measurable r)
    (h : RankMoments p T B Q Z r) :
    Tendsto (fun n => ∑ i, (Q n).pmf i *
      (meanStat g (timeMesh p T n) (lagMesh p n) (p.ρ n) (Z n i) u - ∫ t, g u t*r t)^2)
      atTop (𝓝 0) := by
  obtain ⟨D,_,hD⟩ := hg.bounded
  obtain ⟨hH,hh,_,_,_,hn⟩ := meshes p hT
  have hp := (hH.eventually (eventually_gt_atTop 0)).and
    ((hh.eventually (eventually_gt_atTop 0)).and (hn.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))))
  let F (n : ℕ) (i : Ω n) := centeredPair (g u) r (timeMesh p T n) (lagMesh p n) (p.ρ n) (Z n i)
  have hf : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) ∧
      ∀ t, |F n i t| ≤ (domain T B).indicator (fun _ => 3*D) t := by
    filter_upwards [hp] with n nh i
    have hi := centered_integral u hg hD hr hm nh.1 nh.2.1 nh.2.2.le (Z n i)
    exact ⟨hi.1,hi.2.1⟩
  apply (pair_concentration Q F (envelope_integrable _ _ _) hf (centered_moments p hT Q Z hg h)).congr'
  filter_upwards [hp] with n nh
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  rw [(centered_integral u hg hD hr hm nh.1 nh.2.1 nh.2.2.le (Z n i)).2.2]

end

run_cmd do
  for result in #[``target_bound, ``centered_integral, ``statistic_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
