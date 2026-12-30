import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleSum

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Take roots in the tilted estimate. The geometric-series constant has no effect on the limit. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {w : ℕ → ℝ} {a b B C : ℝ}

theorem root_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => c^((m:ℝ)⁻¹)) atTop (𝓝 1) := by
  have hh : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x:=c)).rpow hh (.inl hc.ne')

theorem peak_limit (a B C : ℝ) :
    Tendsto (fun m : ℕ => tiltPeak a B C m / ((m:ℝ)*log m)) atTop (𝓝 (B*(exp (-1)/a))) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp ht
  have hc := ((tendsto_const_nhds (x:=C)).div_atTop ht).div_atTop hl
  have hh := (tendsto_const_nhds (x:=(2*exp (-1)/a)^2)).div_atTop hl
  have hs := hc.add (((tendsto_const_nhds (x:=exp (-1)/a)).add hh).const_mul B)
  rw [add_zero,zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with m hm
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  have hm' := log_pos hp
  simp only [Function.comp_apply,tiltPeak]
  field_simp

theorem RegularWeight.upper (h : RegularWeight w b) (ha : 0 < a) (hu : a < log 2)
    (hb : b < B) {c : ℝ} (hh : B*(exp (-1)/a) < c) :
    ∀ᶠ m in atTop, momentRoot w m < c := by
  obtain ⟨C,hC,he⟩ := h.major hb
  have hp := (inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr hu))))
  have ht := (root_const hp).mul (peak_limit a B C)
  rw [one_mul] at ht
  filter_upwards [eventually_gt_atTop (1:ℕ),ht.eventually (gt_mem_nhds hh)] with m hm hv
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hpos := log_pos hm'
  have hz := peak_nonneg ha (h.pos.trans hb) hC hm'.le
  have hk := (tilt_total h ha hu hb hC he hm.le).2
  have hn : 0 ≤ ∑' k, massTerm w m k := tsum_nonneg fun k => by
    have := h.nonneg k
    unfold massTerm
    positivity
  apply lt_of_le_of_lt _ hv
  rw [momentRoot,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (rpow_le_rpow hn hk (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹)).trans_eq ?_
  rw [mul_rpow hp.le (pow_nonneg hz _),pow_rpow_inv_natCast hz (by omega)]

open Lean in
run_cmd do
  for nm in #[``root_const,``peak_limit,``RegularWeight.upper] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
