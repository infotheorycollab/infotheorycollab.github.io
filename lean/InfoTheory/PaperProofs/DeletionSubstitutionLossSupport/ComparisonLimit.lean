import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ComparisonError
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory MeasureTheory Filter Topology
variable {b m : ℕ} {δ s T B : ℝ}
variable {H h ρ : ℕ → ℝ} {K R L : ℕ → ℕ}

theorem grid_controls (hd : 0 < δ) (hs : 0 < s)
    (hh : Tendsto H atTop atTop) (hm : Tendsto h atTop atTop)
    (hf : Tendsto (fun n => ρ n ^ 4 * H n * h n) atTop (𝓝 1))
    (hr : Tendsto (fun n => (R n:ℝ)/H n) atTop (𝓝 δ))
    (hl : Tendsto (fun n => (L n:ℝ)/h n) atTop (𝓝 s)) :
    ∀ᶠ j in atTop, 0 < H j ∧ 0 < h j ∧ (R j:ℝ)/H j ≤ 2*δ ∧ (L j:ℝ)/h j ≤ 2*s ∧
      ρ j^4*H j*h j ≤ 2 ∧ √(δ*s)/(R j/H j*(L j/h j)) ≤ 2*(√(δ*s))⁻¹ := by
  have ht := (tendsto_const_nhds (x := √(δ*s))).div (hr.mul hl) (by positivity)
  have hv : √(δ*s)/(δ*s) < 2*(√(δ*s))⁻¹ := by
    have hp : 0 < √(δ*s) := by positivity
    field_simp
    rw [sq_sqrt (by positivity)]
    linarith [mul_pos hd hs]
  filter_upwards [hh.eventually (eventually_gt_atTop 0),hm.eventually (eventually_gt_atTop 0),
    hr.eventually (gt_mem_nhds (show δ < 2*δ by linarith)),
    hl.eventually (gt_mem_nhds (show s < 2*s by linarith)),
    hf.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),ht.eventually (gt_mem_nhds hv)]
    with j h1 h2 h3 h4 h5 h6
  exact ⟨h1,h2,le_of_lt h3,le_of_lt h4,le_of_lt h5,le_of_lt h6⟩

theorem comparison_limit (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (hh : Tendsto H atTop atTop) (hm : Tendsto h atTop atTop)
    (hg : Tendsto (fun n => h n/H n) atTop (𝓝 0))
    (hk : Tendsto (fun n => (K n:ℝ)/H n) atTop (𝓝 T))
    (hf : Tendsto (fun n => ρ n ^ 4 * H n * h n) atTop (𝓝 1))
    (hr : Tendsto (fun n => (R n:ℝ)/H n) atTop (𝓝 δ))
    (hl : Tendsto (fun n => (L n:ℝ)/h n) atTop (𝓝 s))
    (z : ∀ j, Word (K j)) :
    Tendsto (fun j => ‖meanStat (boxTest (b := b) (m := m) δ s) (H j) (h j) (ρ j) (z j) -
      idealStat δ s (R j) (L j) (z j)‖) atTop (𝓝 0) := by
  let f j := meanStat (boxTest (b := b) (m := m) δ s) (H j) (h j) (ρ j) (z j) -
    idealStat δ s (R j) (L j) (z j)
  have hc := grid_controls hd hs hh hm hf hr hl
  have hi (u : Bins b m) : Tendsto (fun j => f j u) atTop (𝓝 0) := by
    let g j := comparison (H j) (h j) (ρ j) δ s (R j) (L j) u (z j)
    have hu : Tendsto (fun j => ∫ t, g j t) atTop (𝓝 (∫ _t : ℝ × ℝ, (0:ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (gridCap T B δ s)
      · filter_upwards [hc] with j hj
        exact (comparison_integral (z j) hd hs hj.1 hj.2.1 u).1.aestronglyMeasurable
      · filter_upwards [hc] with j hj
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hj
        filter_upwards with t
        unfold g
        rw [comparison_abs]
        exact grid_bound hd hs u ht hB h1 h2 h3 h4 h5 h6 t
      · exact gridCap_integrable _ _ _ _
      · filter_upwards [scaled_ae hd hs u ht hB hh hm hg hk hf,ideal_ae hd hs u hr hl]
          with t ha hb
        have he := (ha.sub hb).abs
        rw [sub_self,abs_zero] at he
        exact squeeze_zero_norm (fun j => (comparison_abs u (z j) t).le) he
    simp only [integral_zero] at hu
    apply hu.congr'
    filter_upwards [hc] with j hj
    exact (comparison_integral (z j) hd hs hj.1 hj.2.1 u).2
  have he : Tendsto (fun j => ∑ u, (f j u)^2) atTop (𝓝 (∑ _u : Bins b m, (0:ℝ)^2)) :=
    tendsto_finsetSum _ fun u _ => (hi u).pow _
  simpa only [← EuclideanSpace.real_norm_sq_eq,sqrt_sq (norm_nonneg _),zero_pow
    (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,sqrt_zero] using he.sqrt

run_cmd do
  for result in #[``grid_controls, ``comparison_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
