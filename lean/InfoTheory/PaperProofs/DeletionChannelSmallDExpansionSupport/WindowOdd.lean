import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialScale
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialCubic
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ReflectedSamples

/-! Choose the cylinder growth exponent after the pressure error rate, so exponentially small test points still lie far above the comparison error. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter Gevrey
open scoped Topology

theorem IsGapExpansion.odd {E : ℝ → ℝ} (h : IsGapExpansion E) :
    OddTests (gapNats E 1) (gapNats E 2) (gapNats E 3) := by
  obtain ⟨b,c,C,hb,hc,hC,hp⟩ := trial_compare
  obtain ⟨D,hD,he⟩ := h.cubic
  let a := c/20
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨τ,W,hw⟩ := tight_family (by positivity : 0 < a/16)
  obtain ⟨r,hr,hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hp.and he)
  have ht := tiny_limit ha
  refine reflected_samples (C:=proxyBound) (D:=C+256*D) (F:=proxy W) ht ?_
  filter_upwards [trial_scales ha hb hw,ht.eventually (ge_mem_nhds hr)] with L hL hR
  obtain ⟨hg,hl,h1,hs,hb'⟩ := hL
  refine ⟨hg.proxy_disk,hs,fun d hd => hg.positive_real hd,?_⟩
  intro d hd hh
  have hx : d ≤ tinyScale a L := hh.trans (hs.trans (half_le_self hg.scale.le))
  obtain ⟨⟨hd',hd'',⟨X,hX⟩,hy⟩,hz⟩ := hu (show d ∈ Set.Icc 0 r from ⟨hd.le,hx.trans hR⟩)
  have hm := hy X hX L hl (hh.trans hb')
  have hn := hz hd hd' hd'' X hX
  have hf : exp (-c*L) = (tinyScale a L)^20 := by
    rw [tinyScale,← exp_nat_mul]
    unfold a
    push_cast
    ring_nf
  rw [hg.match_real hd' hd'' hx hX]
  rw [← sub_add_sub_cancel (finiteDeficit L d (X.thinned hd' hd'')) (excess d - stationaryExcess hd' hd'' X)]
  refine (abs_add_le _ _).trans ((add_le_add hm hn).trans ?_)
  have hv : (tinyScale a L)^20 ≤ (tinyScale a L)^16 :=
    pow_le_pow_of_le_one hg.scale.le h1 (by decide)
  have hq : d^4 ≤ 256*(tinyScale a L)^16 := by
    refine (pow_le_pow_left₀ hd.le hh 4).trans ?_
    rw [mul_pow,← pow_mul]
    rw [show (4:ℝ)^4 = 256 by norm_num]
    exact mul_le_mul_of_nonneg_left hv (by norm_num)
  rw [hf]
  linarith [mul_le_mul_of_nonneg_left hv hC.le,mul_le_mul_of_nonneg_left hq hD.le]

theorem IsGapExpansion.first {E : ℝ → ℝ} (h : IsGapExpansion E) :
    gapCoeff E 1 = 0 ∧ 0 ≤ gapCoeff E 2 ∧ (gapCoeff E 2 = 0 → gapCoeff E 3 = 0) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨h1,h2,h3⟩ := h.odd.vanish
  unfold gapNats at h1 h2 h3
  exact ⟨(mul_eq_zero.mp h1).resolve_right hl.ne',nonneg_of_mul_nonneg_left h2 hl,
    fun hh => (mul_eq_zero.mp (h3 (by rw [hh,zero_mul]))).resolve_right hl.ne'⟩

open Lean in
run_cmd do
  for nm in #[``IsGapExpansion.odd,``IsGapExpansion.first] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
