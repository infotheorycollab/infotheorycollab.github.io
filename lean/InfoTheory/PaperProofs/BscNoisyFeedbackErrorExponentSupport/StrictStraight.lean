import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StraightEnvelope
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedFourth
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasPinsker
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasCurvature

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Set Filter Topology
variable {p q d R T U F : ℝ}

def noiselessThree (p : ℝ) :=
  -log (p^((1:ℝ)/3)*(1-p)^((2:ℝ)/3)+p^((2:ℝ)/3)*(1-p)^((1:ℝ)/3))

theorem noiseless_three_lt (hp : 0 < p ∧ p < 1/2) : noiselessThree p < bscB p := by
  let a := p^((1:ℝ)/3)
  let b := (1-p)^((1:ℝ)/3)
  have hv : 0 < 1-p := by linarith [hp.2]
  have ha : 0 < a := rpow_pos_of_pos hp.1 _
  have hb : 0 < b := rpow_pos_of_pos hv _
  have hab : a < b := rpow_lt_rpow hp.1.le (by linarith [hp.2]) (by norm_num)
  have h₁ (x : ℝ) (hx : 0 < x) : (x^((1:ℝ)/3))^3 = x := by
    rw [← rpow_natCast,← rpow_mul hx.le]
    norm_num
  have h₂ (x : ℝ) (hx : 0 < x) : x^((2:ℝ)/3) = (x^((1:ℝ)/3))^2 := by
    rw [← rpow_natCast,← rpow_mul hx.le]
    norm_num
  have he : (a*b^2)*(a^2*b) = p*(1-p) := by
    rw [show (a*b^2)*(a^2*b) = a^3*b^3 by ring]
    exact congrArg₂ (· * ·) (h₁ p hp.1) (h₁ (1-p) hv)
  have hh : a^2*b < a*b^2 := by
    linarith only [mul_lt_mul_of_pos_left hab (mul_pos ha hb)]
  rw [noiselessThree,bscB,h₂ p hp.1,h₂ (1-p) hv,neg_lt_neg_iff]
  have hp' := hp.1
  apply log_lt_log (by positivity)
  change 2*sqrt (p*(1-p)) < a*b^2+a^2*b
  have hsq : (2*sqrt (p*(1-p)))^2 < (a*b^2+a^2*b)^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [sq_pos_of_pos (sub_pos.mpr hh),he]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

theorem strict_tangent (hp : 0 < p ∧ p < 1/2) (hd : d ∈ Ioo p (1/2))
    (hR : R ∈ Ioo 0 (gvRate d)) (hf : tangentHeight p d < F) :
    straightBound p R (tangentHeight p d) <
      min (sphereRate p R) (min (straightBound p R F) (tangentHeight p d)) := by
  have hR' : R ∈ Ioo 0 (gvRate p) := ⟨hR.1,hR.2.trans (sphere_of_gv hp hd).1.2⟩
  obtain ⟨hx,he⟩ := sphere_root hp hR'
  have hx' : sphereRoot p R ≠ d := by
    intro e
    rw [e] at he
    exact hR.2.ne he.symm
  rw [straight_tangent hp hd hR]
  refine lt_min ?_ (lt_min ?_ (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hR.1
    (slope_negative hp hd))))
  · have h := (sphere_support hp ⟨hp.1.trans hd.1,hd.2⟩ ⟨hp.1.trans hx.1,hx.2⟩).2 hx'
    rw [he] at h
    exact h
  · have hc := (tangent_continuous p ⟨hp.1.trans hd.1,hd.2⟩).continuousWithinAt
      (s:=Ioi d) |>.tendsto
    have hg : Continuous gvRate := by unfold gvRate; fun_prop
    have hi : Iio ((1:ℝ)/2) ∈ 𝓝[>] d := nhdsWithin_le_nhds (Iio_mem_nhds hd.2)
    obtain ⟨y,hy,hy',hfy,hry⟩ := (eventually_mem_nhdsWithin.and
      ((show ∀ᶠ y in 𝓝[>] d, y < 1/2 from hi).and ((hc.eventually (gt_mem_nhds hf)).and
        ((hg.continuousWithinAt (s:=Ioi d) (x:=d)).tendsto.eventually (lt_mem_nhds hR.2))))).exists
    have hy₀ : d < y := hy
    have h := (straight_support hp hR' ⟨hd.1.trans hy₀,hy'⟩ hfy.le).1
    have hs := tangent_slope_strict hp (hp.1.trans hd.1) hy₀ hy'
    have hl := (sphere_support hp ⟨hp.1.trans hd.1,hd.2⟩
      ⟨(hp.1.trans hd.1).trans hy₀,hy'⟩).2 hy₀.ne'
    apply lt_of_lt_of_le _ h
    unfold tangentHeight at hl ⊢
    linarith only [hl,mul_pos (sub_pos.mpr hry) (sub_pos.mpr hs)]

theorem strict_straight (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hf : couplingUpper p q (1/2) < noiselessThree p) :
    ∃! T : ℝ, T ∈ Ioo 0 (gvRate p) ∧ sphereHeight p T = couplingUpper p q (1/2) ∧
      ∀ R ∈ Ioo 0 T, straightBound p R (couplingUpper p q (1/2)) <
        min (sphereRate p R) (min (straightBound p R (noiselessThree p)) (couplingUpper p q (1/2))) := by
  have hb := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have hu : 0 < couplingUpper p q (1/2) := by
    refine (half_pos hb).trans_le (le_csInf ((Set.nonempty_Ico.mpr zero_lt_one).image _) ?_)
    rintro _ ⟨γ,hγ,rfl⟩
    have hg : 0 ≤ γ ∧ γ ≤ 1 := ⟨hγ.1,hγ.2.le⟩
    have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
    have hr : |1-2*q| < 1 := abs_lt.mpr ⟨by linarith [hq.2],by linarith [hq.1]⟩
    obtain ⟨x,hx,hm⟩ := agree_minimum hg p (1-2*q)
    obtain ⟨t,ht,hn⟩ := disagree_minimum hg p (1-2*q)
    dsimp only
    rw [agreeMin_eq hx hm,disagreeMin_eq ht hn]
    have ha : 0 ≤ agreeObj p (1-2*q) x :=
      le_trans (by positivity) (agree_quadratic_lower hp' hr hx)
    have hd := disagree_quadratic_lower (p:=p) hr hg ht
    rw [bern_half hp'] at hd
    unfold bscB
    linarith only [ha,hd,sq_nonneg γ]
  obtain ⟨T,⟨hT,he⟩,ht⟩ := tangency_unique hp ⟨hu,hf.trans (noiseless_three_lt hp)⟩
  refine ⟨T,⟨hT,he,?_⟩,fun t h => ht t ⟨h.1,h.2.1⟩⟩
  intro R hR
  obtain ⟨hx,hx'⟩ := sphere_root hp hT
  rw [sphere_height_root hp hT] at he
  rw [← he]
  exact strict_tangent hp hx (by rw [hx']; exact hR) (he.trans_lt hf)

end
open Lean Elab Command in
run_cmd do
  for result in #[``noiseless_three_lt,``strict_tangent,``strict_straight] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
