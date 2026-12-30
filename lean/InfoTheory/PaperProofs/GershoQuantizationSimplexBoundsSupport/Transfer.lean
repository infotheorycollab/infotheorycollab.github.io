import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Scale
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Bounds
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Asymptotic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real Filter MeasureTheory
open scoped Topology

theorem volume_three : V 3 = 4*π/3 := by
  have hd : Module.finrank ℝ (Source 3) = 2*1+1 := by simp [Source]
  unfold V
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd hd, hd]
  norm_num [Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

noncomputable def simplexTau := 1 / flagJ (54/43) (48/43)

theorem normalized_simplex :
    sphereBound 3 * simplexTau ^ ((-2:ℝ)/(3:ℕ)) =
    43/360 * (144:ℝ) ^ ((1:ℝ)/3) * ((3*arccos (1/3)-π)/(4*π)) ^ ((2:ℝ)/3) := by
  have hp : 0 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
  rw [← simplex_constant, ← volume_three]
  unfold simplexTau at hp ⊢
  rw [Real.mul_rpow (V_pos _).le hp.le]
  unfold sphereBound
  norm_num
  ring

theorem cs3d_of_excess (excess : CubicExcess 3 simplexTau) (N : ℕ) (hn : 0 < N) :
    let L := 43/360 * (144:ℝ) ^ ((1:ℝ)/3) * ((3*arccos (1/3)-π)/(4*π)) ^ ((2:ℝ)/3)
    0.0778749847024 < L ∧ L ≤ (N:ℝ) ^ ((2:ℝ)/3) * minimumMSE 3 N / 3 := by
  dsimp only
  constructor
  · rw [← simplex_constant]
    exact simplex_enclosures.2.1
  · rw [← normalized_simplex]
    have hp : 0 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
    simpa using finite_reduction (by decide : 0 < 3) hn hp excess

/-- Operational limit as defined by the manuscript. -/
def HasCoefficient (d : ℕ) (G : ℝ) :=
  Tendsto (fun N : ℕ => (N:ℝ) ^ ((2:ℝ)/d) * minimumMSE d N / d) atTop (𝓝 G)

theorem coefficient_of_excess {d : ℕ} {G τ : ℝ} (hd : 0 < d) (ht : 0 < τ)
    (excess : CubicExcess d τ) (lim : HasCoefficient d G) :
    τ ^ ((-2:ℝ)/d) ≤ G / sphereBound d := by
  have hv := V_pos d
  have hp : 0 < sphereBound d := by unfold sphereBound; positivity
  rw [le_div_iff₀ hp, mul_comm]
  exact ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun _ hn => finite_reduction hd hn ht excess)

theorem ridgeTau_pos {d : ℕ} (hd : 3 ≤ d) : 0 < ridgeTau d := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  have hb := ridgeB_pos
  have h : 1 - 1 / ((n:ℝ)+2) > 0 := by
    rw [gt_iff_lt, sub_pos, div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hH := lt_of_lt_of_le (div_pos h hb) (ridgeH_bounds n).1
  unfold ridgeTau
  positivity

theorem ridge_of_excess {d N : ℕ} (hd : 3 ≤ d) (hn : 0 < N)
    (excess : CubicExcess d (ridgeTau d)) :
    sphereBound d * (ridgeTau d) ^ ((-2:ℝ)/d) ≤
      (N:ℝ) ^ ((2:ℝ)/d) * minimumMSE d N / d :=
  finite_reduction (by omega) hn (ridgeTau_pos hd) excess

theorem asymptotic_of_excess (G : ℕ → ℝ)
    (lim : ∀ d ≥ 3, HasCoefficient d (G d))
    (excess : ∀ d ≥ 3, CubicExcess d (ridgeTau d))
    (upper : ∀ d ≥ 3, G d / sphereBound d ≤ (1+2/(d:ℝ))*Gamma (1+2/(d:ℝ))) :
    let gain := fun d : ℕ => d * (G d / sphereBound d - 1)
    0.075364 < 2*log (4/3) - 1/2 ∧
    2*log (4/3) - 1/2 ≤ liminf gain atTop ∧
    liminf gain atTop ≤ limsup gain atTop ∧
    limsup gain atTop ≤ 2*(1-eulerMascheroniConstant) :=
  asymptotic_transfer (fun d => G d / sphereBound d) (fun d hd =>
    coefficient_of_excess (by omega) (ridgeTau_pos hd) (excess d hd) (lim d hd)) upper

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
