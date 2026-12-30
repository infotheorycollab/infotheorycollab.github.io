import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalBounds
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalProject
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalAttain
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Aggregate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


open Structure Parametric

lemma eg_min {d : ℝ} (hd : d ∈ Icc 0 1) :
    IsLeast (candidates true d) (EgCurve.curve d) := by
  refine ⟨attained (achieve_half hd.1 true),?_⟩
  have h (t : Atom) (he : costs dHam fair t 2 = 0)
      (hf : true = true → t ∈ fixed fair Bool Bool Bool) :
      EgCurve.curve ((costs dHam fair t 3 + costs dHam fair t 4)/2) ≤ costs dHam fair t 5 := by
    have hp : (triple t).fst.pmf true = 1/2 := by
      rw [project_src,hf rfl true,fair_pmf]
    rw [← project_cost,project_sum t he,bias_half _ hp,Known.binaryEntropy_half,EgCurve.curve]
    linarith only [fair_lower (triple t) hp]
  intro x hx
  exact aggregate _ EgCurve.curve_convex EgCurve.curve_anti true h hd x hx

lemma zb_min {d : ℝ} (hd : d ∈ Icc 0 1) :
    IsLeast (candidates false d) (ZbCurve.curve d) := by
  refine ⟨attained (achieve_zb hd.1),?_⟩
  have h (t : Atom) (he : costs dHam fair t 2 = 0)
      (_ : false = true → t ∈ fixed fair Bool Bool Bool) :
      ZbCurve.curve ((costs dHam fair t 3 + costs dHam fair t 4)/2) ≤ costs dHam fair t 5 := by
    rw [← project_cost,project_sum t he]
    exact zb_lower (triple t) le_rfl
  intro x hx
  exact aggregate _ ZbCurve.curve_convex ZbCurve.curve_anti false h hd x hx

theorem eg_exact {d : ℝ} (hd : d ∈ Icc 0 1) : sumRate true d = EgCurve.curve d :=
  (eg_min hd).csInf_eq

theorem zb_exact {d : ℝ} (hd : d ∈ Icc 0 1) : sumRate false d = ZbCurve.curve d :=
  (zb_min hd).csInf_eq

theorem gap {d : ℝ} (hd : d ∈ Ioo 0 threshold) : sumRate false d < sumRate true d := by
  have h : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,by linarith [hd.2,EgCurve.threshold_lt]⟩
  rw [eg_exact h,zb_exact h,EgCurve.curve,min_eq_left hd.2.le,← half_rate]
  obtain ⟨t,ht,rfl⟩ := ZbCurve.D_surj hd
  rw [ZbCurve.curve_D ht]
  exact ZbCurve.separation ht

theorem at_zero : sumRate true 0 = 2 ∧ sumRate false 0 = 2 := by
  have h : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  rw [eg_exact h,zb_exact h,ZbCurve.curve_zero,EgCurve.curve,
    min_eq_left EgCurve.threshold_pos.le,EgCurve.psi_zero]
  norm_num

theorem plateau {d : ℝ} (hd : d ∈ Icc threshold 1) :
    sumRate true d = 1 ∧ sumRate false d = 1 := by
  have h : d ∈ Icc (0:ℝ) 1 := ⟨EgCurve.threshold_pos.le.trans hd.1,hd.2⟩
  rw [eg_exact h,zb_exact h,ZbCurve.curve_high hd.1,EgCurve.curve,min_eq_right hd.1,
    EgCurve.psi_end]
  simp

open Lean in
run_cmd do
  for n in #[``eg_min, ``zb_min, ``eg_exact, ``zb_exact, ``gap, ``at_zero, ``plateau] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
