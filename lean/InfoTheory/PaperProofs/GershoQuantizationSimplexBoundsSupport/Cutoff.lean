import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Transfer

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter
open scoped Topology

noncomputable def flux (w l : ℝ) :=
  3/4*(w+l) - 5/2 + 2*simplexTau/(√w*√l*(√w+√l))

noncomputable def coefA (R : ℝ) := 3/4*R
noncomputable def coefB (R : ℝ) := 3/4*R^2 + 2*0.914*coefA R
noncomputable def coefC (R : ℝ) :=
  (3/4*R^2-5/2-0.01)*R + 2*0.914*coefB R - 0.914^2*coefA R
noncomputable def coefD (R : ℝ) :=
  (3/4*R^2-5/2-0.01)*R^2 + 2*0.914*coefC R - 0.914^2*coefB R
noncomputable def coefE (R : ℝ) := 2*0.9825 - 0.914^2*coefC R

/-- A positive quadratic times a square, plus a positive affine term. -/
theorem cutoff_polynomial (R h : ℝ) :
    (3/4*(R^2+h^2)-5/2-0.01)*(R*h*(R+h)) + 2*0.9825 =
      (h-0.914)^2*(coefA R*h^2+coefB R*h+coefC R)+coefD R*h+coefE R := by
  unfold coefE coefD coefC coefB coefA
  ring

theorem cutoff_neighborhood :
    ∀ᶠ R : ℝ in 𝓝 (7/6), 0 < R ∧ ∀ h : ℝ, 0 < h → 0.01 < flux (R^2) (h^2) := by
  have cc : Continuous coefC := by unfold coefC coefB coefA; fun_prop
  have cd : Continuous coefD := by unfold coefD coefC coefB coefA; fun_prop
  have ce : Continuous coefE := by unfold coefE coefC coefB coefA; fun_prop
  have hc : 0 < coefC (7/6) := by norm_num [coefC,coefB,coefA]
  have hd : 0 < coefD (7/6) := by norm_num [coefD,coefC,coefB,coefA]
  have he : 0 < coefE (7/6) := by norm_num [coefE,coefC,coefB,coefA]
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<7/6),
    cc.continuousAt.eventually (lt_mem_nhds hc),
    cd.continuousAt.eventually (lt_mem_nhds hd),
    ce.continuousAt.eventually (lt_mem_nhds he)] with R hr h₁ h₂ h₃
  refine ⟨hr, fun h hp => ?_⟩
  have ha : 0 < coefA R := by unfold coefA; positivity
  have hb : 0 < coefB R := by unfold coefB; positivity
  have hz : 0 < (h-0.914)^2*(coefA R*h^2+coefB R*h+coefC R)+coefD R*h+coefE R := by
    positivity
  rw [← cutoff_polynomial] at hz
  have ht : 0.9825 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
  unfold flux
  rw [sqrt_sq hr.le,sqrt_sq hp.le,← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
  linarith

theorem cutoff_strict {h : ℝ} (hh : 0 < h) :
    0.01 < flux (49/36) (h^2) := by
  rw [show (49:ℝ)/36=(7/6)^2 by norm_num]
  exact cutoff_neighborhood.self_of_nhds.2 _ hh

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
