import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleLimit

/-! The inverse quadratic factor in the logarithmic transfer estimate does not change the normalized moment-root limit. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def normalizedRoot (f : ℕ → ℝ) (m : ℕ) := (f m)^((m:ℝ)⁻¹) / ((m:ℝ)*log m)

def weightedMoment (w : ℕ → ℝ) (c : ℝ) (m : ℕ) :=
  (c/(m:ℝ)^2) * ∑' k, massTerm w m k

theorem index_root : Tendsto (fun m : ℕ => (m:ℝ)^((m:ℝ)⁻¹)) atTop (𝓝 1) := by
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have he := (hh.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).rexp
  rw [exp_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp only [Function.comp_apply,id_eq,rpow_def_of_pos (by positivity : (0:ℝ)<m),div_eq_mul_inv]

variable {w : ℕ → ℝ} {b c : ℝ}

theorem RegularWeight.weight_nonneg (h : RegularWeight w b) (hc : 0 < c) (m : ℕ) :
    0 ≤ weightedMoment w c m := by
  refine mul_nonneg (by positivity) (tsum_nonneg fun k => ?_)
  have := h.nonneg k
  unfold massTerm
  positivity

theorem RegularWeight.weight_limit (h : RegularWeight w b) (hc : 0 < c) :
    Tendsto (normalizedRoot (weightedMoment w c)) atTop (𝓝 (b/(exp 1*log 2))) := by
  have ht := ((root_const hc).div (index_root.pow 2) (by norm_num)).mul (saddle h)
  rw [one_pow,div_one,one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with m hm
  have he : 0 ≤ ∑' k, massTerm w m k := tsum_nonneg fun k => by
    have := h.nonneg k
    unfold massTerm
    positivity
  rw [normalizedRoot,weightedMoment,mul_rpow (by positivity) he,div_rpow hc.le (by positivity),
    momentRoot,← mul_div_assoc]
  rw [Pi.div_apply,sq (m:ℝ),mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),sq]

theorem small_exp (K : ℝ) :
    Tendsto (fun m : ℕ => K/((m:ℝ)*log m)) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  simpa [div_div] using
    (((tendsto_const_nhds (x:=K)).div_atTop ht).div_atTop (tendsto_log_atTop.comp ht))

open Lean in
run_cmd do
  for nm in #[``index_root,``RegularWeight.weight_nonneg,``RegularWeight.weight_limit,``small_exp] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
