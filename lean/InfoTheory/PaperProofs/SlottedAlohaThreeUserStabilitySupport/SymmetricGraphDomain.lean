import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Lean.Util.CollectAxioms

/-! A symmetric lens specified by its positive upper-height graph is
open and simply connected. Its frontier is exactly the two graphs,
including their shared real endpoints. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Set
open scoped Topology

def symmetricGraphDomain (Y : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ |z.im| < Y z.re}

def symmetricClosedGraphDomain (Y : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| ≤ Y z.re}

theorem symmetricGraphDomain_open (Y : ℝ → ℝ) (hY : Continuous Y) :
    IsOpen (symmetricGraphDomain Y) :=
  (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_lt continuous_im.abs (hY.comp continuous_re))

theorem symmetricGraphDomain_conj (Y : ℝ → ℝ) :
    MapsTo (starRingEnd ℂ) (symmetricGraphDomain Y) (symmetricGraphDomain Y) := by
  intro z hz
  simpa only [symmetricGraphDomain, mem_setOf_eq, conj_re, conj_im, abs_neg] using hz

theorem symmetricGraphDomain_closure (Y : ℝ → ℝ) (hY : Continuous Y)
    (hY0 : Y 0 = 0) (hY1 : Y 1 = 0) (hYpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x) :
    closure (symmetricGraphDomain Y) = symmetricClosedGraphDomain Y := by
  have hclosed : IsClosed (symmetricClosedGraphDomain Y) :=
    (isClosed_Icc.preimage continuous_re).inter
      (isClosed_le continuous_im.abs (hY.comp continuous_re))
  refine le_antisymm (closure_minimal (fun z hz => ?_) hclosed) ?_
  · exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.le⟩
  intro z hz
  have hreal : ofReal '' Icc (0 : ℝ) 1 ⊆ closure (symmetricGraphDomain Y) := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact (image_closure_subset_closure_image continuous_ofReal).trans
      (closure_mono (by
        rintro _ ⟨x, hx, rfl⟩
        change ((x : ℂ).re ∈ Ioo (0 : ℝ) 1 ∧ |(x : ℂ).im| < Y (x : ℂ).re)
        simpa only [ofReal_re, ofReal_im, abs_zero] using And.intro hx (hYpos x hx)))
  rcases eq_or_lt_of_le hz.1.1 with hz0 | hz0
  · have hzIm : z.im = 0 := abs_nonpos_iff.mp (by simpa only [← hz0, hY0] using hz.2)
    exact hreal ⟨0, ⟨le_rfl, zero_le_one⟩,
      Complex.ext (by simpa only [ofReal_re] using hz0) (by simp [hzIm])⟩
  rcases eq_or_lt_of_le hz.1.2 with hz1 | hz1
  · have hzIm : z.im = 0 := abs_nonpos_iff.mp (by simpa only [hz1, hY1] using hz.2)
    exact hreal ⟨1, ⟨zero_le_one, le_rfl⟩,
      Complex.ext (by simpa only [ofReal_re] using hz1.symm) (by simp [hzIm])⟩
  let f : ℝ → ℂ := fun t => (z.re : ℂ) + (((1 - t) * z.im : ℝ) : ℂ) * I
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hf0 : f 0 = z := by
    simp only [f, sub_zero, one_mul]
    exact re_add_im z
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 z) := hf0 ▸ hf.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht0 ht1
  have hRe : (f t).re = z.re := by simp [f, mul_re]
  have hIm : (f t).im = (1 - t) * z.im := by simp [f, mul_im]
  change (f t).re ∈ Ioo (0 : ℝ) 1 ∧ |(f t).im| < Y (f t).re
  rw [hRe, hIm, abs_mul, abs_of_pos (sub_pos.mpr ht1)]
  refine ⟨⟨hz0, hz1⟩, ?_⟩
  have hpos := hYpos z.re ⟨hz0, hz1⟩
  have hmul := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr ht1.le)
  refine hmul.trans_lt ?_
  change (1 - t) * Y z.re < Y z.re
  rw [sub_mul, one_mul]
  exact sub_lt_self _ (mul_pos ht0 hpos)

theorem symmetricGraphDomain_frontier (Y : ℝ → ℝ) (hY : Continuous Y)
    (hY0 : Y 0 = 0) (hY1 : Y 1 = 0) (hYpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x) :
    frontier (symmetricGraphDomain Y) = {z | z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| = Y z.re} := by
  rw [(symmetricGraphDomain_open Y hY).frontier_eq,
    symmetricGraphDomain_closure Y hY hY0 hY1 hYpos]
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz.1, le_antisymm hz.2 ?_⟩
    by_contra! h
    rcases eq_or_lt_of_le hz.1.1 with h0 | h0
    · rw [← h0, hY0] at h
      exact (abs_nonneg _).not_gt h
    rcases eq_or_lt_of_le hz.1.2 with h1 | h1
    · rw [h1, hY1] at h
      exact (abs_nonneg _).not_gt h
    exact hn ⟨⟨h0, h1⟩, h⟩
  · rintro ⟨hz, hEq⟩
    exact ⟨⟨hz, hEq.le⟩, fun h => hEq.not_lt h.2⟩

theorem symmetricGraphDomain_simplyConnected (Y : ℝ → ℝ) (hY : Continuous Y)
    (hYpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x) :
    IsSimplyConnected (symmetricGraphDomain Y) := by
  let V := Ioo (0 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1
  let F : ℂ → ℂ := fun z => (z.re : ℂ) + ((z.im * Y z.re : ℝ) : ℂ) * I
  let G : ℂ → ℂ := fun z => (z.re : ℂ) + ((z.im / Y z.re : ℝ) : ℂ) * I
  have hFRe (z : ℂ) : (F z).re = z.re := by simp [F, mul_re]
  have hGRe (z : ℂ) : (G z).re = z.re := by simp [G, mul_re]
  have hFIm (z : ℂ) : (F z).im = z.im * Y z.re := by simp [F, mul_im]
  have hGIm (z : ℂ) : (G z).im = z.im / Y z.re := by simp [G, mul_im]
  have hF : MapsTo F V (symmetricGraphDomain Y) := by
    intro z hz
    change z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (-1 : ℝ) 1 at hz
    change (F z).re ∈ Ioo (0 : ℝ) 1 ∧ |(F z).im| < Y (F z).re
    rw [hFRe, hFIm, abs_mul, abs_of_pos (hYpos _ hz.1)]
    exact ⟨hz.1, by simpa only [one_mul] using
      mul_lt_mul_of_pos_right (abs_lt.mpr hz.2) (hYpos _ hz.1)⟩
  have hG : MapsTo G (symmetricGraphDomain Y) V := by
    intro z hz
    change (G z).re ∈ Ioo (0 : ℝ) 1 ∧ (G z).im ∈ Ioo (-1 : ℝ) 1
    rw [hGRe, hGIm]
    have h : |z.im / Y z.re| < 1 := by
      rw [abs_div, abs_of_pos (hYpos _ hz.1), div_lt_one (hYpos _ hz.1)]
      exact hz.2
    exact ⟨hz.1, abs_lt.mp h⟩
  let e : V ≃ₜ symmetricGraphDomain Y := {
    toFun := fun z => ⟨F z, hF z.2⟩
    invFun := fun z => ⟨G z, hG z.2⟩
    left_inv := fun z => by
      apply Subtype.ext
      apply Complex.ext
      · rw [hGRe, hFRe]
      · rw [hGIm, hFRe, hFIm, mul_div_cancel_right₀ _ (hYpos _ z.2.1).ne']
    right_inv := fun z => by
      apply Subtype.ext
      apply Complex.ext
      · rw [hFRe, hGRe]
      · rw [hFIm, hGRe, hGIm, div_mul_cancel₀ _ (hYpos _ z.2.1).ne']
    continuous_toFun := by
      have h : Continuous F := by dsimp only [F]; fun_prop
      exact (h.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      have hquot : ContinuousOn (fun z : ℂ => z.im / Y z.re) (symmetricGraphDomain Y) :=
        continuous_im.continuousOn.div (hY.comp continuous_re).continuousOn
          (fun z hz => (hYpos _ hz.1).ne')
      have h : ContinuousOn G (symmetricGraphDomain Y) :=
        continuous_ofReal.comp_continuousOn continuous_re.continuousOn |>.add
          ((continuous_ofReal.comp_continuousOn hquot).mul continuousOn_const)
      exact (continuousOn_iff_continuous_restrict.mp h).subtype_mk _ }
  have hv : Convex ℝ V := by
    change Convex ℝ (Complex.equivRealProdLm ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))
    exact ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)).linear_preimage
      Complex.equivRealProdLm.toLinearMap
  have hzV : ((1 / 2 : ℝ) : ℂ) ∈ V := by
    change (((1 / 2 : ℝ) : ℂ).re ∈ Ioo (0 : ℝ) 1) ∧
      (((1 / 2 : ℝ) : ℂ).im ∈ Ioo (-1 : ℝ) 1)
    norm_num
  letI : ContractibleSpace V := hv.contractibleSpace ⟨_, hzV⟩
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

open Lean Elab Command in
run_cmd do
  for n in [``symmetricGraphDomain_open, ``symmetricGraphDomain_conj,
      ``symmetricGraphDomain_frontier, ``symmetricGraphDomain_simplyConnected] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
