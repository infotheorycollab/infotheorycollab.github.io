import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Domains
namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Metric MeasureTheory Set Module Filter
variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

theorem nearest_shift (b : PeriodBasis d) (x : Source d) (Y Z : ι → Source d) :
    infDist x (sites b (range Y)) ≤ infDist x (sites b (range Z)) + dist Y Z := by
  obtain ⟨p,hp,h⟩ := nearest_cell b (finite_range Z) (range_nonempty Z) x
  have eq : infDist x (sites b (range Z)) = dist x p :=
    (infDist_le_dist_of_mem hp).antisymm ((le_infDist ⟨p,hp⟩).mpr h)
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hp
  have hq : p-Z i+Y i ∈ sites b (range Y) :=
    ⟨Y i,mem_range_self _,by rw [add_sub_cancel_right]; exact hi⟩
  rw [eq]
  apply (infDist_le_dist_of_mem hq).trans
  apply (dist_triangle x p _).trans
  have hd : dist p (p-Z i+Y i) = dist (Y i) (Z i) := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm,show p-Z i+Y i-p = Y i-Z i by abel]
  rw [hd]
  exact add_le_add le_rfl (by rw [dist_eq_norm,dist_eq_norm]; exact norm_le_pi_norm (Y-Z) i)

theorem moving_distance (b : PeriodBasis d) (x : Source d) :
    LipschitzWith 1 (fun Y : ι → Source d => infDist x (sites b (range Y))) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro Y Z
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  constructor <;> linarith [nearest_shift b x Y Z,nearest_shift b x Z Y,dist_comm Y Z]

theorem moving_mean (b : PeriodBasis d) :
    Continuous (fun Y : ι → Source d => spatialMean b (sites b (range Y))) := by
  apply Continuous.div_const
  rw [continuous_iff_continuousAt]
  intro Y
  apply continuousAt_of_dominated (bound := fun _ => (∑ i, ‖b i‖)^2)
  · exact Eventually.of_forall fun Z =>
      ((continuous_infDist_pt (sites b (range Z))).pow 2).aestronglyMeasurable
  · filter_upwards with Z
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ infDist_nonneg (bounded_dist b (range_nonempty Z) x) _
  · exact integrableOn_const (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  · filter_upwards with x
    exact ((moving_distance b x).continuous.pow 2).continuousAt

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
