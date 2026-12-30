import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AffineLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealPath

/-! One-sided interval of realizability for the affine perturbation along any real analytic germ of positive derivative. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open Set hiding center
open scoped Topology

variable {t : ℝ → ℝ} {T : ℂ → ℂ} {B L δ : ℝ}

theorem right_positive (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B) :
    ∀ᶠ x in 𝓝[≥] (0:ℝ), 0 ≤ t x := by
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x⁻¹ * t x := by
    simpa [ht,smul_eq_mul] using hb.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx hy
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl|hx'
  · exact ht.ge
  have hh : 0 < x⁻¹ * t x := h ⟨hx',hy⟩
  exact (pos_of_mul_pos_right hh (inv_nonneg.mpr hx'.le)).le

structure Window (t : ℝ → ℝ) (T : ℂ → ℂ) (L δ x : ℝ) : Prop where
  match_t : T x = (t x:ℂ)
  nonneg : 0 ≤ t x
  small : t x * exp (center-1) ≤ 1/2
  real_source : ∃ X, Source (t x) X
  lo : 0 ≤ x
  hi : x < 1
  near : x < δ/2
  lower : 1 ≤ L*(1-x)

theorem window_exists (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ)) (hl : 1 < L) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc (0:ℝ) r, Window t T L δ x := by
  obtain ⟨τ,hτ,h⟩ := source_exists
  have hc := hb.continuousAt
  have ha : ∀ᶠ x in 𝓝 (0:ℝ), t x < τ := hc.eventually (gt_mem_nhds (by rwa [ht]))
  have he : ∀ᶠ x in 𝓝 (0:ℝ), t x * exp (center-1) < 1/2 :=
    (hc.mul continuousAt_const).eventually (gt_mem_nhds (by norm_num [ht]))
  have hg : ∀ᶠ x in 𝓝 (0:ℝ), 1 < L*(1-x) :=
    (show ContinuousAt (fun x : ℝ => L*(1-x)) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using hl))
  have hw : ∀ᶠ x in 𝓝[≥] (0:ℝ), Window t T L δ x := by
    filter_upwards [self_mem_nhdsWithin,right_positive ht hb hp,
      (hm.and (ha.and (he.and hg))).filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))]
      with x hx ht' hz hu hv
    exact ⟨hz.1,ht',hz.2.2.1.le,h _ ht' hz.2.1,hx,hu,hv,hz.2.2.2.le⟩
  exact mem_nhdsGE_iff_exists_Icc_subset.mp hw

open Lean in
run_cmd do
  for nm in #[``right_positive,``window_exists] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
