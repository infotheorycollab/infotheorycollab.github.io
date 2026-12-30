import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleSum

/-! The single term at the integer nearest the continuous maximum from below gives the matching lower bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def saddleIndex (m : ℕ) := ⌊(log 2)⁻¹ * m⌋₊

variable {w : ℕ → ℝ} {b : ℝ}

theorem RegularWeight.exists_sum (h : RegularWeight w b) {m : ℕ} (hm : 1 ≤ m) :
    Summable (massTerm w m) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨C,hC,he⟩ := h.major (by linarith : b < b+1)
  exact (tilt_total h (half_pos hp) (half_lt_self hp) (by linarith : b < b+1) hC he hm).1

theorem index_tends : Tendsto saddleIndex atTop atTop := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  exact tendsto_nat_floor_atTop.comp
    (Tendsto.const_mul_atTop (inv_pos.mpr hp) tendsto_natCast_atTop_atTop)

theorem index_ratio : Tendsto (fun m : ℕ => (saddleIndex m:ℝ)/m) atTop (𝓝 (log 2)⁻¹) :=
  (tendsto_nat_floor_mul_div_atTop (inv_pos.mpr (log_pos (by norm_num : (1:ℝ)<2))).le).comp
    tendsto_natCast_atTop_atTop

theorem log_ratio : Tendsto (fun m : ℕ => log (saddleIndex m) / log m) atTop (𝓝 1) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hh := (index_ratio.log (inv_pos.mpr hp).ne').div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have he := hh.add_const 1
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),index_tends.eventually (eventually_gt_atTop (1:ℕ))]
    with m hm hk
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hu := log_pos hm'
  simp only [Function.comp_apply]
  rw [log_div (by positivity) (by positivity),sub_div,div_self hu.ne',sub_add_cancel]

theorem RegularWeight.saddle_limit (h : RegularWeight w b) :
    Tendsto (fun m : ℕ => (w (saddleIndex m) *
      exp (-(log 2 * (saddleIndex m/(m:ℝ))))) / (m*log (m:ℝ))) atTop
      (𝓝 (b*(exp (-1)/log 2))) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hh := (((h.growth.comp index_tends).mul index_ratio).mul log_ratio).mul
    (index_ratio.const_mul (log 2)).neg.rexp
  rw [mul_inv_cancel₀ hp.ne',mul_one,show b*(log 2)⁻¹*exp (-1) = b*(exp (-1)/log 2) by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),index_tends.eventually (eventually_gt_atTop (1:ℕ))]
    with m hm hk
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hk' : (1:ℝ) < saddleIndex m := by exact_mod_cast hk
  have hu := log_pos hm'
  have hv := log_pos hk'
  simp only [Function.comp_apply]
  field_simp
  <;> ring

theorem RegularWeight.lower (h : RegularWeight w b) {c : ℝ} (hc : c < b*(exp (-1)/log 2)) :
    ∀ᶠ m in atTop, c < momentRoot w m := by
  filter_upwards [eventually_gt_atTop (1:ℕ),h.saddle_limit.eventually (lt_mem_nhds hc)]
    with m hm he
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  have hv := log_pos hp
  have hn (k : ℕ) : 0 ≤ massTerm w m k := by
    have := h.nonneg k
    unfold massTerm
    positivity
  have hh := (h.exists_sum hm.le).le_tsum (saddleIndex m) (fun k _ => hn k)
  refine lt_of_lt_of_le he (div_le_div_of_nonneg_right ?_ (by positivity))
  refine le_trans ?_ (rpow_le_rpow (hn _) hh (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹))
  rw [tilt_eq (log 2) w hm.le,sub_self,exp_zero,one_pow,one_mul,
    pow_rpow_inv_natCast (mul_nonneg (h.nonneg _) (exp_pos _).le) (by omega)]

open Lean in
run_cmd do
  for nm in #[``RegularWeight.exists_sum,``index_tends,``index_ratio,``log_ratio,``RegularWeight.saddle_limit,``RegularWeight.lower] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
