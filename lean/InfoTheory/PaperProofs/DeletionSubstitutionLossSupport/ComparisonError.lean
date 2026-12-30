import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridEnvelope
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory MeasureTheory Filter Topology
variable {b m k R L : ℕ} {δ s T B H h ρ : ℝ}
noncomputable section

def comparison (H h ρ δ s : ℝ) (R L : ℕ) (u : Bins b m) (z : Word k) (t : ℝ × ℝ) :=
  (scaledGrid k H h ρ δ s u t - idealGrid H h δ s R L u t)*tileSigns z H h t

theorem comparison_integral (z : Word k) (hd : 0 < δ) (hs : 0 < s)
    (hH : 0 < H) (hh : 0 < h) (u : Bins b m) :
    Integrable (comparison H h ρ δ s R L u z) ∧
    (∫ t, comparison H h ρ δ s R L u z t) =
      (meanStat (boxTest (b := b) (m := m) δ s) H h ρ z - idealStat (b := b) (m := m) δ s R L z) u := by
  obtain ⟨hi,he⟩ := raw_integral (ρ := ρ) z hd hs hH hh u
  obtain ⟨hj,hf⟩ := ideal_integral (δ := δ) (s := s) z hH hh R L u
  unfold comparison
  simp only [sub_mul,PiLp.sub_apply]
  exact ⟨hi.sub hj,(integral_sub hi hj).trans (congrArg₂ (· - ·) he hf)⟩

theorem comparison_abs (u : Bins b m) (z : Word k) (t : ℝ × ℝ) :
    ‖comparison H h ρ δ s R L u z t‖ =
    |scaledGrid k H h ρ δ s u t - idealGrid H h δ s R L u t| := by
  rw [Real.norm_eq_abs,comparison,abs_mul,tileSigns,signs_abs,mul_one]

def errorCap (b m : ℕ) (T B δ s : ℝ) :=
  √(∑ _ : Bins b m, (∫ t, gridCap T B δ s t)^2)

theorem comparison_norm (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (hH : 0 < H) (hh : 0 < h) (hr : (R:ℝ)/H ≤ 2*δ) (hl : (L:ℝ)/h ≤ 2*s)
    (ha : ρ^4*H*h ≤ 2) (hc : √(δ*s)/(R/H*(L/h)) ≤ 2*(√(δ*s))⁻¹) (z : Word k) :
    ‖meanStat (boxTest (b := b) (m := m) δ s) H h ρ z - idealStat δ s R L z‖ ≤
      errorCap b m T B δ s := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro u _
  rw [← (comparison_integral z hd hs hH hh u).2,← sq_abs,← Real.norm_eq_abs]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (gridCap_integrable _ _ _ _)
  filter_upwards with t
  rw [comparison_abs]
  exact grid_bound hd hs u ht hB hH hh hr hl ha hc t

end

run_cmd do
  for result in #[``comparison_integral, ``comparison_abs, ``comparison_norm] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
