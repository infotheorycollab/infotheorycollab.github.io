import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SignedJet
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RightSmooth

/-! Identify the signed sum of complex Taylor coefficients with the right Taylor coefficient of the deletion excess. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter Set
open scoped Topology

variable {T A : ℂ → ℂ} {t : ℝ → ℝ} {B : ℝ}

def weightPath (T : ℂ → ℂ) (z : ℂ) := ((log 2:ℝ):ℂ)⁻¹ * factor T z
def analyticPart (A : ℂ → ℂ) (z : ℂ) := -z + ((log 2:ℝ):ℂ)⁻¹ * A z

theorem weightPath_analytic (hz : T 0 = 0) (ha : AnalyticAt ℂ T 0) :
    AnalyticAt ℂ (weightPath T) 0 := analyticAt_const.mul (factor_analytic hz ha)

theorem part_analytic (he : AnalyticAt ℂ A 0) :
    AnalyticAt ℂ (analyticPart A) 0 := analyticAt_id.neg.add (analyticAt_const.mul he)

theorem path_eq (T A : ℂ → ℂ) :
    pathExcess T A = traceReal (analyticPart A) - traceReal (weightPath T) * totalKL (ratio T) := by
  ext x
  simp only [Pi.sub_apply,Pi.mul_apply,pathExcess,traceReal,analyticPart,weightPath,
    ← Complex.ofReal_inv,Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,div_eq_mul_inv]
  ring

theorem path_signed (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (ha : AnalyticAt ℂ T 0) (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ))
    (he : AnalyticAt ℂ A 0) (J : ℕ) :
    signedSeries (weightPath T) (analyticPart A) (byLength (ratio T)) J =
      (-1:ℝ)^(J+1) * rightCoeff (pathExcess T A) J := by
  have hz : T 0 = 0 := by simpa [ht] using hm.self_of_nhds
  have hf := weightPath_analytic hz ha
  have ho : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt :
      ContinuousWithinAt _ (Ici (0:ℝ)) 0).tendsto
  obtain ⟨s,hs,hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (ho.eventually ((part_analytic he).eventually_analyticAt.and hf.eventually_analyticAt))
  obtain ⟨v,hv,hw⟩ := window_exists ht hb hp hm (by norm_num : (1:ℝ)<2) zero_lt_one
  obtain ⟨u,K,L,ε,hp',hd⟩ := regularity ht hb hp ha hm (J+1)
  let r := min (min s v) u
  have hr : 0 < r := lt_min (lt_min hs hv) hp'
  have hi : Icc 0 r ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right _ _)
  have hj : Icc 0 r ⊆ Icc 0 s := Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_left _ _))
  have hk : Icc 0 r ⊆ Icc 0 v := Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_right _ _))
  have h : KLBounds (ratio T) (Icc 0 r) (J+1) K L ε :=
    ⟨hd.const,hd.base,hd.radius,hd.ratio,fun n x hx => hd.diff n x (hi hx),
      fun n x hx => hd.upper n x (hi hx),fun n x hx => hd.lower n x (hi hx)⟩
  have hR (x) (hx : x ∈ Icc 0 r) : (weightPath T x).im = 0 := by
    have hy := hw x (hk hx)
    obtain ⟨X,p,μ,hp'',_,hX⟩ := hy.real_source
    obtain ⟨q,ν,hq⟩ := hX.output hy.lo hy.hi
    rw [weightPath,factor_real hy.match_t hp'' hX hy.lo hy.hi hq,← Complex.ofReal_inv,
      ← Complex.ofReal_mul,Complex.ofReal_im]
  have h0 : (0:ℝ) ∈ Icc 0 r := left_mem_Icc.mpr hr.le
  have hD := uniqueDiffOn_Icc hr
  have hC : Convex ℝ (Icc 0 r) := convex_Icc (0:ℝ) r
  have hA : ContDiffWithinAt ℝ J (traceReal (analyticPart A)) (Icc 0 r) 0 :=
    (hu (hj h0)).1.contDiffAt.real_of_complex.contDiffWithinAt
  have hG : ContDiffWithinAt ℝ J (traceReal (weightPath T)) (Icc 0 r) 0 :=
    (hu (hj h0)).2.contDiffAt.real_of_complex.contDiffWithinAt
  rw [signedSeries,h.contributions_sum hC hD h0 (fun y hy => (hu (hj hy)).2) hR,
    signed_trace hD h0 (fun y hy => (hu (hj hy)).1),rightCoeff,← interval_deriv _ _ hr,
    path_eq,iteratedDerivWithin_sub (g:=traceReal (weightPath T) * totalKL (ratio T)) h0 hD hA (hG.mul (h.smooth hC hD 0 h0)),pow_succ]
  ring

open Lean in
run_cmd do
  for nm in #[``weightPath_analytic,``part_analytic,``path_eq,``path_signed] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
