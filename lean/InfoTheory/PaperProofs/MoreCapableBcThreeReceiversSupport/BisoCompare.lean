import Mathlib.Tactic.LinearCombination
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoMoments

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

variable {L M : Law} {x y z : ℝ}
abbrev OpenHalf := Ioo (0:ℝ) (1/2)

private lemma fpMean (L M : Law) (hx : 0 < x) (hy : y ≤ 1/2) (hxy : x < y) :
    ∃ t ∈ Ioo x y, (M.fp y - M.fp x) * L.K t = (L.fp y - L.fp x) * M.K t := by
  have hs : Icc x y ⊆ Ioo (0:ℝ) 1 := fun t ht =>
    ⟨hx.trans_le ht.1, by linarith [ht.2]⟩
  have hc (A : Law) : ContinuousOn A.fp (Icc x y) :=
    fun t ht => (A.df' (hs ht)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope L.fp (fun t => -c0 * L.K t)
    hxy (hc L) (fun _ h => L.df' (hs (Ioo_subset_Icc_self h)))
    M.fp (fun t => -c0 * M.K t) (hc M) (fun _ h => M.df' (hs (Ioo_subset_Icc_self h)))
  refine ⟨t,ht,mul_left_cancel₀ (neg_ne_zero.mpr c0_pos.ne') ?_⟩
  linear_combination e

lemma Ratio.fpMono (h : Ratio L M) (hl : L.live) :
    MonotoneOn (fun x => M.fp x / L.fp x) OpenHalf := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨s,hs,es⟩ := fpMean L M hx.1 hy.2.le hlt
  obtain ⟨t,ht,et⟩ := fpMean L M hy.1 le_rfl hy.2
  rw [Law.fp_half,Law.fp_half] at et
  have a : s ∈ OpenHalf := ⟨hx.1.trans hs.1,hs.2.trans hy.2⟩
  have b : t ∈ OpenHalf := ⟨hy.1.trans ht.1,ht.2⟩
  have h1 := Law.Kpos hl (show s ∈ Ioo (0:ℝ) 1 from ⟨a.1,by linarith [a.2]⟩)
  have h2 := Law.Kpos hl (show t ∈ Ioo (0:ℝ) 1 from ⟨b.1,by linarith [b.2]⟩)
  have hx' := Law.fp_pos hl hx
  have hy' := Law.fp_pos hl hy
  have ey : M.K t / L.K t = M.fp y / L.fp y := by
    rw [div_eq_div_iff h2.ne' hy'.ne']
    linarith
  have hst : M.K s / L.K s ≤ M.K t / L.K t :=
    (div_le_div_iff₀ h1 h2).mpr (by simpa only [mul_comm (L.K s)] using h.Kcross a b (hs.2.trans ht.1).le)
  rw [ey, div_le_div_iff₀ h1 hy'] at hst
  have dec : L.fp y ≤ L.fp x := by
    have hd : ∀ u ∈ Ioo x y, deriv L.fp u ≤ 0 := by
      intro u hu
      have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hu.1, by linarith [hu.2,hy.2]⟩
      rw [(L.df' hu').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c0_pos.le) (Law.Kpos hl hu').le
    have hh : ∀ u ∈ Icc x y, DifferentiableAt ℝ L.fp u := fun u hu =>
      (L.df' (show u ∈ Ioo (0:ℝ) 1 from ⟨hx.1.trans_le hu.1, by linarith [hu.2,hy.2]⟩)).differentiableAt
    have hc : DifferentiableOn ℝ L.fp (Icc x y) := fun u hu => (hh u hu).differentiableWithinAt
    exact antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn (hc.mono interior_subset)
      (by rwa [interior_Icc]) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  apply (div_le_div_iff₀ hx' hy').mpr
  apply le_of_mul_le_mul_right _ h1
  have hdec := mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr dec)
  linear_combination hdec - L.fp y * es

private lemma curveMean (L M : Law) (hl : L.live) (hx : x ∈ Half) (hy : y ∈ Half) (hxy : x < y) :
    ∃ t ∈ Ioo x y, (M.f y - M.f x) / (L.f y - L.f x) = M.fp t / L.fp t := by
  have hs : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 (half_sub hy).2
  have hk : Ioo x y ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hx.1 (half_sub hy).2
  obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope L.f L.fp hxy (L.cont.mono hs)
    (fun _ h => L.df (hk h)) M.f M.fp (M.cont.mono hs) (fun _ h => M.df (hk h))
  have ht' := Law.fp_pos hl (show t ∈ OpenHalf from ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩)
  refine ⟨t,ht,(div_eq_div_iff (sub_pos.mpr (Law.strict hl hx hy hxy)).ne' ht'.ne').mpr ?_⟩
  rw [e,mul_comm]

lemma Ratio.compare (h : Ratio L M) (hl : L.live) : Compare L M := by
  refine ⟨fun a => M.f (Function.invFunOn L.f Half a),?_,fun q hq => ?_⟩
  · apply convexOn_iff_slope_mono_adjacent.mpr
    refine ⟨convex_Icc _ _,?_⟩
    intro x y z hx hz hxy hyz
    have hy : y ∈ Icc 0 L.cap := ⟨hx.1.trans hxy.le,hyz.le.trans hz.2⟩
    obtain ⟨a,ha,rfl⟩ := L.pre hx
    obtain ⟨b,hb,rfl⟩ := L.pre hy
    obtain ⟨c,hc,rfl⟩ := L.pre hz
    have hab := (Law.strict hl).lt_iff_lt ha hb |>.mp hxy
    have hbc := (Law.strict hl).lt_iff_lt hb hc |>.mp hyz
    have inv := (Law.strict hl).injOn.leftInvOn_invFunOn
    obtain ⟨u,hu,eu⟩ := curveMean L M hl ha hb hab
    obtain ⟨v,hv,ev⟩ := curveMean L M hl hb hc hbc
    rw [inv ha,inv hb,inv hc,eu,ev]
    exact h.fpMono hl ⟨ha.1.trans_lt hu.1,hu.2.trans_le hb.2⟩
      ⟨hb.1.trans_lt hv.1,hv.2.trans_le hc.2⟩ (hu.2.trans hv.1).le
  exact congrArg M.f ((Law.strict hl).injOn.leftInvOn_invFunOn hq)

open Lean in
run_cmd do
  for n in #[``Ratio.fpMono, ``Ratio.compare] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
