import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Elevated
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset Filter Topology

def gap (n i : ℕ) (x h : ℝ) :=
  loss x h i * fall (1-x) h (n-i) + x^i * loss (1-x) h (n-i) -
    x^i*(1-x)^(n-i)*loss 1 h n

def correction (n : ℕ) (c : ℕ → ℝ) (z : ℝ × ℝ) :=
  (∑ i ∈ range (n+1), ((n.choose i:ℝ)*c i)*gap n i z.2 z.1) / fall 1 z.1 n

theorem gap_eq (n i : ℕ) (x h : ℝ) :
    fall x h i * fall (1-x) h (n-i) =
      x^i*(1-x)^(n-i)*fall 1 h n + h * gap n i x h := by
  unfold gap
  rw [fall_loss,fall_loss,fall_loss,one_pow]
  ring

theorem elevated_eq {n : ℕ} {h : ℝ} (c : ℕ → ℝ) (x : ℝ) (hh : fall 1 h n ≠ 0) :
    elevated n c x h = expect n c x + h * correction n c (h,x) := by
  unfold elevated correction expect
  dsimp only
  rw [← mul_div_assoc,div_eq_iff hh,add_mul,div_mul_cancel₀ _ hh,sum_mul,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mul_assoc _ (fall x h i),gap_eq]
  ring

theorem continuous_expect (n : ℕ) (c : ℕ → ℝ) : Continuous (expect n c) := by
  unfold expect
  fun_prop

theorem correction_cont (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    ContinuousAt (correction n c) (0,x) := by
  have hs (i : ℕ) : Continuous (fun z : ℝ × ℝ => gap n i z.2 z.1) := by
    have hl := (loss_cont n).comp (show Continuous (fun z : ℝ × ℝ => (z.1,(1:ℝ))) by fun_prop)
    have hu := (fall_cont (n-i)).comp (show Continuous (fun z : ℝ × ℝ => (z.1,1-z.2)) by fun_prop)
    have hv := (loss_cont (n-i)).comp (show Continuous (fun z : ℝ × ℝ => (z.1,1-z.2)) by fun_prop)
    exact (((loss_cont i).mul hu).add ((continuous_snd.pow i).mul hv)).sub
      (((continuous_snd.pow i).mul ((continuous_const.sub continuous_snd).pow (n-i))).mul hl)
  have hh := (fall_cont n).comp (show Continuous (fun z : ℝ × ℝ => (z.1,(1:ℝ))) by fun_prop)
  exact (continuous_finsetSum _ (fun i _ => continuous_const.mul (hs i))).continuousAt.div
    hh.continuousAt (by simp [Function.comp_def,fall_loss])

theorem flat_peak {n : ℕ} {c : ℕ → ℝ} {q a : ℝ}
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, expect n c x ≤ 1)
    (hu : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ q → expect n c x < 1)
    (ha : correction n c (0,q) < a) : Flat n c a := by
  have he := uniform_elevation (continuous_expect n c) (correction_cont n c) hm hu ha
  have hf : Continuous (fun h : ℝ => fall 1 h n) :=
    (fall_cont n).comp (show Continuous (fun h : ℝ => (h,(1:ℝ))) by fun_prop)
  have hh : ∀ᶠ h : ℝ in 𝓝 0, fall 1 h n ≠ 0 :=
    hf.continuousAt.eventually_ne (by simp [fall_loss])
  have hl : Tendsto (fun r : ℕ => (1:ℝ)/↑(r+n)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat n)
  unfold Flat
  filter_upwards [hl.eventually he,hl.eventually hh,eventually_gt_atTop 0] with r h h' hr
  intro j hj
  simp only [Function.comp_def,Nat.cast_add] at h h'
  have hp : 0 < (r:ℝ)+n := by positivity
  rw [mix_elevated c (by omega) hj,elevated_eq c _ h']
  have hm' : (j:ℝ)/(r+n) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hj)⟩
  simpa [div_eq_mul_inv,mul_comm] using h _ hm' (by positivity)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.gap_eq, ``PPT.elevated_eq, ``PPT.continuous_expect, ``PPT.correction_cont, ``PPT.flat_peak] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
