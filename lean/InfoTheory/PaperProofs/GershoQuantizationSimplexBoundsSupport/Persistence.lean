import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Low
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.High

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set
open scoped Topology

noncomputable def ScalarClaims (R : ℝ) : Prop :=
  0 < R ∧
  (∀ h : ℝ, 0 < h → 0.01 < flux (R^2) (h^2)) ∧
  0 < flux (R^2) (R^2) ∧
  (∀ w : ℝ, 0 < w → w ≤ R^2 →
    deriv (scalarH w) (48/43) < -0.017 ∧
    0 < deriv (fun x => deriv (scalarH x) (48/43)) w ∧
    0.002 < scalarC w (48/43) ∧
    0 ≤ scalarQ w (8*w/9) ∧ (scalarQ w (8*w/9) = 0 ↔ w = 54/43)) ∧
  0.0008 < scalarQ (R^2) (R^2) ∧
  0.78^2 < 3*(48/43)/(4*R^2) ∧
  7/2 * (8*R^2/9 - 48/43) < 48/43 ∧
  7/2 * (R^2 - 48/43) < R^2

theorem scalar_neighborhood : ∀ᶠ R : ℝ in 𝓝 (7/6), ScalarClaims R := by
  let U : ℝ := 48/43
  let V : ℝ := 49/36
  have hu : 0 < U := by unfold U; norm_num
  have hv : 0 < V := by unfold V; norm_num
  have h1 : ContinuousAt (fun x => scalarC x U) V := (C_deriv hv hu).continuousAt
  have h2 : ContinuousAt (fun x => deriv (scalarH x) U) V :=
    (differentiableAt_of_deriv_ne_zero (positive_mixed hv hu).ne').continuousAt
  have h3 : ContinuousAt (fun x => scalarQ x x) V := by
    have hJ : ContinuousAt (fun x => flagJ x (48/43)) V := (flagJ_W hv hu).continuousAt
    unfold scalarQ scalarH
    change ContinuousAt (fun x => x/4 + 17*(48/43)/16 - 5/2 + simplexTau * flagJ x (48/43) +
        (x-48/43)*deriv (scalarH x) U) V
    fun_prop
  have h4 : ContinuousAt (fun x => 3*U/(4*x)) V := by fun_prop (disch := positivity)
  have h5 : ContinuousAt (fun x => (7:ℝ)/2*(8*x/9-U)) V := by fun_prop
  have h6 : ContinuousAt (fun x => (7:ℝ)/2*(x-U)-x) V := by fun_prop
  have tr : Tendsto (fun R : ℝ => R^2) (𝓝 (7/6)) (𝓝 V) := by
    rw [show V = (7/6)^2 by unfold V; norm_num]
    exact (continuousAt_id.pow 2)
  have hp : ∀ᶠ x : ℝ in 𝓝 V,
      U < x ∧ x < 1.17^2 ∧ 0.002 < scalarC x U ∧ deriv (scalarH x) U < -0.017 ∧
      0.0008 < scalarQ x x ∧ 0.78^2 < 3*U/(4*x) ∧ 7/2*(8*x/9-U) < U ∧
      7/2*(x-U)-x < 0 := by
    exact (lt_mem_nhds (show U < V by unfold U V; norm_num)).and
      ((gt_mem_nhds (show V < 1.17^2 by unfold V; norm_num)).and
      ((h1.eventually (lt_mem_nhds C_endpoint)).and
      ((h2.eventually (gt_mem_nhds (Hu_negative hv le_rfl))).and
      ((h3.eventually (lt_mem_nhds endpoint_Q)).and
      ((h4.eventually (lt_mem_nhds (by unfold U V; norm_num))).and
      ((h5.eventually (gt_mem_nhds (by unfold U V; norm_num))).and
      (h6.eventually (gt_mem_nhds (by unfold U V; norm_num)))))))))
  filter_upwards [cutoff_neighborhood, tr.eventually hp] with R hR h
  obtain ⟨lo,hi,c,b,q,p,d,e⟩ := h
  refine ⟨hR.1,hR.2,lt_trans (by norm_num) (hR.2 R hR.1),?_,q,p,d,sub_neg.mp e⟩
  intro w hw wr
  have hr := hu.trans lo
  have hh := (Hu_increasing hu).monotoneOn (show w ∈ Ioi 0 from hw)
    (show R^2 ∈ Ioi 0 from hr) wr
  refine ⟨lt_of_le_of_lt hh b, positive_mixed hw hu,?_,scalar_vertex hw⟩
  rcases lt_or_ge w U with hlt|hle
  · exact lt_trans (by norm_num) (low_bound hw hlt)
  · exact lt_of_lt_of_le c (C_decreasing.antitoneOn ⟨hle,wr.trans hi.le⟩ ⟨lo.le,hi.le⟩ wr)

theorem certified_scalars : ScalarClaims (7/6) := scalar_neighborhood.self_of_nhds

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
