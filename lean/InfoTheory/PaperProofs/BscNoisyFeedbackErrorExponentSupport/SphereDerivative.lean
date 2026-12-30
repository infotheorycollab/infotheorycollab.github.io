import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StraightTilt
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Set Filter Topology
variable {p R d : ℝ}

open scoped Classical in
def sphereRoot (p R : ℝ) : ℝ :=
  if h : ∃ d ∈ Ioo p (1/2), gvRate d = R then h.choose else p

def sphereRate (p R : ℝ) := bernCost (sphereRoot p R) p

theorem gv_half : gvRate (1/2) = 0 := by simp [gvRate,one_div]

theorem gv_positive (hd : 0 < d ∧ d < 1/2) : 0 < gvRate d := by
  simpa only [gv_half] using gv_strict hd.1 hd.2 le_rfl

theorem sphere_root (hp : 0 < p ∧ p < 1/2) (hR : R ∈ Ioo 0 (gvRate p)) :
    sphereRoot p R ∈ Ioo p (1/2) ∧ gvRate (sphereRoot p R) = R := by
  have hc : Continuous gvRate := by unfold gvRate; fun_prop
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' hp.2.le hc.continuousOn
    (show R ∈ Icc (gvRate (1/2)) (gvRate p) from ⟨gv_half.le.trans hR.1.le,hR.2.le⟩)
  have hh : ∃ d ∈ Ioo p (1/2), gvRate d = R := by
    refine ⟨d,⟨lt_of_le_of_ne hd.1 ?_,lt_of_le_of_ne hd.2 ?_⟩,he⟩
    · intro h
      rw [← h] at he
      exact hR.2.ne he.symm
    · intro h
      rw [h,gv_half] at he
      exact hR.1.ne he
  rw [sphereRoot,dif_pos hh]
  exact hh.choose_spec

theorem sphere_of_gv (hp : 0 < p ∧ p < 1/2) (hd : d ∈ Ioo p (1/2)) :
    gvRate d ∈ Ioo 0 (gvRate p) ∧ sphereRoot p (gvRate d) = d := by
  have h₀ := hp.1.trans hd.1
  have h : gvRate d ∈ Ioo 0 (gvRate p) := ⟨gv_positive ⟨h₀,hd.2⟩,gv_strict hp.1 hd.1 hd.2.le⟩
  obtain ⟨ht,he⟩ := sphere_root hp h
  refine ⟨h,?_⟩
  rcases lt_trichotomy (sphereRoot p (gvRate d)) d with hl|hl|hl
  · exact False.elim ((gv_strict (hp.1.trans ht.1) hl hd.2.le).ne he.symm)
  · exact hl
  · exact False.elim ((gv_strict h₀ hl ht.2.le).ne he)

theorem sphere_root_continuous (hp : 0 < p ∧ p < 1/2) (hR : R ∈ Ioo 0 (gvRate p)) :
    ContinuousAt (sphereRoot p) R := by
  obtain ⟨hd,he⟩ := sphere_root hp hR
  have hi : ∀ᶠ s in 𝓝 R, s ∈ Ioo 0 (gvRate p) := Ioo_mem_nhds hR.1 hR.2
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hx hd.1)
    have hy₀ := (max_lt_iff.mp hy).2
    have h := gv_strict (hp.1.trans hy₀) hy' hd.2.le
    rw [he] at h
    filter_upwards [hi,gt_mem_nhds h] with s hs hs'
    obtain ⟨hv,hv'⟩ := sphere_root hp hs
    refine (max_lt_iff.mp hy).1.trans ?_
    by_contra! hl
    rcases hl.eq_or_lt with hl|hl
    · rw [← hl,hv'] at hs'
      exact lt_irrefl _ hs'
    · exact (gv_strict (hp.1.trans hv.1) hl (hy'.le.trans hd.2.le)).not_ge
        (hv'.le.trans hs'.le)
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx hd.2)
    have hy₀ := (lt_min_iff.mp hy').2
    have h := gv_strict (hp.1.trans hd.1) hy hy₀.le
    rw [he] at h
    filter_upwards [hi,lt_mem_nhds h] with s hs hs'
    obtain ⟨hv,hv'⟩ := sphere_root hp hs
    refine lt_trans ?_ (lt_min_iff.mp hy').1
    by_contra! hl
    rcases hl.eq_or_lt with hl|hl
    · rw [hl,hv'] at hs'
      exact lt_irrefl _ hs'
    · exact (gv_strict ((hp.1.trans hd.1).trans hy) hl hv.2.le).not_ge
        (hs'.le.trans hv'.ge)

end
open Lean Elab Command in
run_cmd do
  for result in #[``sphere_root,``sphere_of_gv,``sphere_root_continuous,``gv_half,
    ``gv_positive] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Set Filter Topology
variable {p R x d : ℝ}

def sphereSlope (p d : ℝ) := 1 - gvSlope p/gvSlope d
def tangentHeight (p d : ℝ) := bernCost d p - gvRate d*sphereSlope p d

theorem slope_positive (hd : 0 < d ∧ d < 1/2) : 0 < gvSlope d :=
  log_pos ((one_lt_div hd.1).mpr (by linarith [hd.2]))

theorem slope_strict (hx : 0 < x) (h : x < d) (hd : d < 1/2) : gvSlope d < gvSlope x := by
  have hd' := hx.trans h
  exact log_lt_log (div_pos (by linarith) hd') ((div_lt_div_iff₀ hd' hx).mpr (by linarith))

theorem tangent_slope_strict (hp : 0 < p ∧ p < 1/2)
    (hx : 0 < x) (h : x < d) (hd : d < 1/2) : sphereSlope p d < sphereSlope p x :=
  sub_lt_sub_left (div_lt_div_of_pos_left (slope_positive hp) (slope_positive ⟨hx.trans h,hd⟩)
    (slope_strict hx h hd)) _

theorem slope_negative (hp : 0 < p ∧ p < 1/2) (hd : d ∈ Ioo p (1/2)) :
    sphereSlope p d < 0 := by
  have h := tangent_slope_strict hp hp.1 hd.1 hd.2
  simpa [sphereSlope,(slope_positive hp).ne'] using h

theorem gv_deriv (hd : 0 < d ∧ d < 1/2) : HasDerivAt gvRate (-gvSlope d) d := by
  have hd' : d < 1 := by linarith [hd.2]
  rw [gvSlope,log_div (sub_pos.mpr hd').ne' hd.1.ne']
  exact (hasDerivAt_binEntropy hd.1.ne' hd'.ne).const_sub _

theorem bern_deriv (hp : 0 < p ∧ p < 1/2) (hd : 0 < d ∧ d < 1/2) :
    HasDerivAt (fun x => bernCost x p) (gvSlope p-gvSlope d) d := by
  have he : (fun x => bernCost x p) = fun x =>
      gvRate x + x*gvSlope p - (log 2 + log (1-p)) := by
    funext x
    unfold bernCost gvRate binEntropy gvSlope
    rw [log_div (by linarith [hp.2]) hp.1.ne']
    simp only [log_inv]
    ring
  rw [he]
  convert ((gv_deriv hd).add ((hasDerivAt_id' d).mul_const (gvSlope p))).sub_const
    (log 2+log (1-p)) using 1
  ring

theorem sphere_deriv (hp : 0 < p ∧ p < 1/2) (hR : R ∈ Ioo 0 (gvRate p)) :
    HasDerivAt (sphereRate p) (sphereSlope p (sphereRoot p R)) R := by
  have hd := (sphere_root hp hR).1
  have hd' := And.intro (hp.1.trans hd.1) hd.2
  have hg : ∀ᶠ x in 𝓝 R, gvRate (sphereRoot p x) = x := by
    filter_upwards [Ioo_mem_nhds hR.1 hR.2] with x hx
    exact (sphere_root hp hx).2
  have h := HasDerivAt.of_local_left_inverse (sphere_root_continuous hp hR)
    (gv_deriv hd') (neg_ne_zero.mpr (slope_positive hd').ne') hg
  have he : sphereSlope p (sphereRoot p R) =
      (gvSlope p-gvSlope (sphereRoot p R))*(-gvSlope (sphereRoot p R))⁻¹ := by
    have hh := slope_positive hd'
    unfold sphereSlope
    field_simp
    ring
  rw [he]
  exact (bern_deriv hp hd').comp R h

end
open Lean Elab Command in
run_cmd do
  for result in #[``slope_strict,``tangent_slope_strict,``slope_negative,``sphere_deriv,
    ``slope_positive,``gv_deriv,``bern_deriv] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
