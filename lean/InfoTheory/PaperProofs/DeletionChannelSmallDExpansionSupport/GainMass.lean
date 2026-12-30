import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainRatio
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainCoefficients
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialConsistency

/-! Analytic continuation preserves total output mass, so each positive-order coefficient of the normalized linear term sums to zero. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Filter Metric
open Set hiding center
open scoped Topology
open Gevrey

variable {a : Direction}

theorem complex_identity {f : ℂ → ℂ} {δ : ℝ} (hd : 0 < δ)
    (hf : DifferentiableOn ℂ f (region δ))
    (he : ∀ᶠ x : ℝ in 𝓝[≥] (0:ℝ), f x = 1) : f =ᶠ[𝓝 0] fun _ => 1 := by
  have h : region δ = ball (0:ℂ) δ := by ext z; simp [region]
  rw [h] at hf
  have ha : AnalyticOnNhd ℂ f (ball 0 δ) := fun z hz => hf.analyticAt (isOpen_ball.mem_nhds hz)
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (1:ℂ)) (ball 0 δ) := fun _ _ => analyticAt_const
  filter_upwards [ball_mem_nhds (0:ℂ) hd] with z hz
  refine ha.eqOn_of_preconnected_of_mem_closure hb (convex_ball _ _).isPreconnected
    (mem_ball_self hd) ?_ hz
  obtain ⟨r,hr,hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp he
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hr hε)
  refine ⟨(x:ℂ),⟨hu (show x ∈ Icc 0 r from ⟨hx.le,(lt_min_iff.mp hx').1.le⟩),
    by change (x:ℂ) ≠ 0; exact_mod_cast hx.ne'⟩,?_⟩
  simpa [dist_eq_norm,abs_of_pos hx] using (lt_min_iff.mp hx').2

theorem mass_coeff (ha : Admissible a.val) (m : ℕ) :
    HasSum (fun n => (fairRun.mass n:ℂ)*coefficient (ratio a n) (m+1)) 0 := by
  obtain ⟨u,b,hs⟩ := disk_exists (T:=id) analyticAt_id rfl
    (by norm_num : (1:ℝ)<3/2) (by norm_num)
  obtain ⟨δ,hd⟩ := hs.shrink a
  let F := fun n z => outputC a z z n
  have hf (n : ℕ) : DifferentiableOn ℂ (F n) (region δ) := hd.analytic_output n
  let bnd := fun n : ℕ => 2*size a b*(2/3:ℝ)^(n+1)
  have hb : Summable bnd := ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))).mul_left _
  have hu (n : ℕ) (z : ℂ) (hz : z ∈ region δ) : ‖F n z‖ ≤ bnd n := by
    unfold bnd
    rw [show (2/3:ℝ)=(3/2)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact hd.output_le z hz n
  have hh := Complex.differentiableOn_tsum_of_summable_norm hb hf
    (isOpen_lt continuous_norm continuous_const) hu
  have he : (fun z => ∑' n, F n z) =ᶠ[𝓝 0] fun _ => 1 := by
    apply complex_identity hd.rad hh
    filter_upwards [ha.exists_input,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with d hi hp hv
    obtain ⟨X,p,μ,hm,_,h⟩ := hi
    obtain ⟨q,ν,hq⟩ := h.output hp hv
    simp only [F,output_real hm h hp hv hq,← Complex.ofReal_tsum,q.total.tsum_eq,Complex.ofReal_one]
  have hz : coefficient (fun z => ∑' n, F n z) (m+1) = 0 := by
    rw [coefficient,he.iteratedDeriv_eq]
    simp [iteratedDeriv_const]
  have ht := series_coeff hd.rad hb hf hu (m+1)
  rw [hz] at ht
  refine ht.congr_fun (fun n => ?_)
  have hw : F n = fun z => (fairRun.mass n:ℂ)*ratio a n z := by
    ext z : 1
    simp only [F,ratio,fairRun]
    push_cast
    rw [mul_left_comm,← mul_pow,show (1/2:ℂ)*2=1 by norm_num,one_pow,mul_one]
  rw [hw,coefficient,coefficient,iteratedDeriv_const_mul_field]
  ring

open Lean in
run_cmd do
  for nm in #[``complex_identity,``mass_coeff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
