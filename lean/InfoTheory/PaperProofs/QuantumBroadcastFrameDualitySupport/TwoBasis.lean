import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import InfoTheory.Known.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace TwoBasis
def odds (r : ℝ) := log (1+r) - log (1-r)
def g (x : ℝ) := binEntropy ((1+sqrt x)/2)
def rad (p : ℝ) := (1-2*p)^2

lemma deriv_odds {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    HasDerivAt odds (2/(1-r^2)) r := by
  have hu : 0 < 1+r := by linarith [hr.1]
  have hv := sub_pos.mpr hr.2
  have he : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  convert (((hasDerivAt_id' r).const_add 1).log hu.ne').sub
    (((hasDerivAt_id' r).const_sub 1).log hv.ne') using 1
  · rfl
  field_simp
  ring

lemma odds_convex : StrictConvexOn ℝ (Ico (0:ℝ) 1) odds := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico _ _)
    (fun x hx => (deriv_odds hx).continuousAt.continuousWithinAt)
  intro x hx y hy hxy
  have h := show x ∈ Ico (0:ℝ) 1 from interior_subset hx
  have k := show y ∈ Ico (0:ℝ) 1 from interior_subset hy
  rw [(deriv_odds h).deriv,(deriv_odds k).deriv]
  exact div_lt_div_of_pos_left (by norm_num)
    (by nlinarith [k.1,k.2]) (by nlinarith [h.1])

lemma sqrt_open {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : sqrt x ∈ Ioo (0:ℝ) 1 :=
  ⟨sqrt_pos.mpr hx.1,by nlinarith [sq_sqrt hx.1.le,hx.2]⟩

lemma g_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt g (-(odds (sqrt x))/(4*sqrt x)) x := by
  obtain ⟨hu,hv⟩ := sqrt_open hx
  have he : 1-(1+sqrt x)/2 = (1-sqrt x)/2 := by ring
  have hf := (differentiableAt_binEntropy (show (1+sqrt x)/2 ≠ 0 by positivity)
    (by linarith)).hasDerivAt
  rw [deriv_binEntropy,he,log_div (by linarith : 1-sqrt x ≠ 0) (by norm_num),
    log_div (by positivity : 1+sqrt x ≠ 0) (by norm_num)] at hf
  convert hf.comp x (((hasDerivAt_sqrt hx.1.ne').const_add 1).div_const 2) using 1
  · rfl
  unfold odds
  field_simp
  ring

theorem concave : StrictConcaveOn ℝ (Icc (0:ℝ) 1) g := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) (by unfold g; fun_prop)
  rw [interior_Icc]
  intro x hx y hy hxy
  obtain ⟨a,b⟩ := sqrt_open hx
  obtain ⟨c,d⟩ := sqrt_open hy
  have h := odds_convex.secant_strict_mono_aux1 (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp)
    ⟨c.le,d⟩ a (sqrt_lt_sqrt hx.1.le hxy)
  simp only [show odds 0 = 0 by simp [odds],sub_zero,mul_zero,zero_add] at h
  rw [(g_deriv hy).deriv,(g_deriv hx).deriv,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

@[simp] lemma g_zero : g 0 = log 2 := by simp [g,one_div]
@[simp] lemma g_one : g 1 = 0 := by norm_num [g]

lemma g_rad {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : g (rad p) = binEntropy p := by
  rw [g,rad,sqrt_sq_eq_abs]
  rcases le_total 0 (1-2*p) with h|h
  · rw [abs_of_nonneg h,show (1+(1-2*p))/2 = 1-p by ring,binEntropy_one_sub]
  rw [abs_of_nonpos h,show (1+ -(1-2*p))/2 = p by ring]

theorem strict {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    log 2 - g x < x * log 2 := by
  have h := concave.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) zero_ne_one (sub_pos.mpr hx.2) hx.1
    (show 1-x+x=1 by ring)
  simp only [smul_eq_mul,g_zero,g_one,mul_zero,mul_one,zero_add,add_zero] at h
  linarith

theorem contraction {p μ : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hμ : μ ∈ Icc (0:ℝ) 1) :
    (1-μ)*binEntropy p ≤ g (1-4*(1-μ)*p*(1-p)) := by
  have hu : rad p ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by unfold rad; nlinarith [hp.1,hp.2]⟩
  have h := concave.concaveOn.2 hu (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    (sub_nonneg.mpr hμ.2) hμ.1 (show 1-μ+μ=1 by ring)
  rw [smul_eq_mul,smul_eq_mul,g_rad hp,g_one,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    show (1-μ)*rad p + μ*1 = 1-4*(1-μ)*p*(1-p) by unfold rad; ring] at h
  exact h

end TwoBasis

open Lean in
run_cmd do
  for n in #[``TwoBasis.concave, ``TwoBasis.strict, ``TwoBasis.contraction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
