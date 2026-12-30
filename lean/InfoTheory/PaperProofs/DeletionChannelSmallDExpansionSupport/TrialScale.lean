import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ProxyPositive

/-! Fit four positive interpolation points and one negative test point inside the analytic window while retaining exponentially small errors relative to the cubic scale. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def tinyScale (a : ℝ) (L : ℕ) := exp (-a*L)

theorem tiny_limit {a : ℝ} (ha : 0 < a) : Tendsto (tinyScale a) atTop (𝓝 0) := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine hh.congr (fun L => ?_)
  rw [tinyScale,← exp_nat_mul,mul_comm]

variable {a b τ : ℝ} {W : ℂ → List Bool → ℂ}

theorem tiny_poly (ha : 0 < a) (m : ℕ) :
    Tendsto (fun L : ℕ => tinyScale a L*(L:ℝ)^m) atTop (𝓝 0) := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one m (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine hh.congr (fun L => ?_)
  simp only [tinyScale,← exp_nat_mul]
  rw [mul_comm, mul_comm (L:ℝ) (-a)]

theorem trial_scales (ha : 0 < a) (hb : 0 < b) (h : BenchmarkFamily W τ (a/16)) :
    ∀ᶠ L in atTop, ProxyWindow W τ (a/16) (tinyScale a L) L ∧ 1000 ≤ L ∧
      tinyScale a L ≤ 1 ∧ 4*(tinyScale a L)^5 ≤ tinyScale a L/2 ∧
      4*(tinyScale a L)^5 ≤ b/(L*log L) := by
  have hl := tiny_limit ha
  have hm := tiny_limit (half_pos ha)
  have ht := h.pos
  have he := (hl.pow 4).eventually (ge_mem_nhds (show (0:ℝ)^4 < 1/8 by norm_num))
  filter_upwards [eventually_ge_atTop (1000:ℕ),hl.eventually (ge_mem_nhds (by linarith : 0 < τ/4)),
    hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)),he,
    hm.eventually (ge_mem_nhds (by linarith : 0 < τ/144)),
    (tiny_poly ha 1).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/20000000)),
    (tiny_poly ha 2).eventually (ge_mem_nhds hb)] with L hL hu hx hv hw hr hs
  have hp : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hR : 0 < tinyScale a L := exp_pos _
  have hq : 4*(tinyScale a L)^5 ≤ tinyScale a L/2 := by
    change tinyScale a L ^ 4 ≤ 1/8 at hv
    linarith [mul_le_mul_of_nonneg_right hv hR.le]
  have hL' : (0:ℝ) < L := by linarith
  refine ⟨⟨⟨h,hR,by positivity,hu,?_⟩,by omega,?_⟩,hL,hx,hq,?_⟩
  · refine le_trans ?_ (show tinyScale (a/2) L ≤ τ/144 from hw)
    rw [tinyScale,tinyScale,← exp_add]
    push_cast
    exact exp_le_exp.mpr (by nlinarith)
  · rw [le_div_iff₀ hL']
    simpa using (show tinyScale a L * (L:ℝ)^1 ≤ 1/20000000 from hr)
  refine hq.trans ?_
  have := log_pos hp
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (show tinyScale a L * (L:ℝ)^2 ≤ b from hs)
  have hg : log L ≤ 2*(L:ℝ) := by linarith [log_le_sub_one_of_pos hL']
  linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ tinyScale a L * L)]

open Lean in
run_cmd do
  for nm in #[``tiny_limit,``tiny_poly,``trial_scales] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
