import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Grid
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric Filter Topology
variable {w : ℂ} {n : ℕ}

def mesh (n : ℕ) := 1/((n:ℝ)+1)
def F (n : ℕ) (w : ℂ) (c : ℝ) := cutLog (mesh n) (mag (quant n c) w)
def penalty (n : ℕ) (w : ℂ) := cutLog (mesh n) (mag 4 w) + n*cutLog (mesh n) (mag 0 w)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_le (n : ℕ) : mesh n ≤ 1 := by
  unfold mesh
  rw [div_le_one (by positivity)]
  simp

theorem F_nonpos (hw : ‖w‖ ≤ 1) {c : ℝ} (hc : c ∈ Set.Icc (1:ℝ) 2) (n : ℕ) :
    F n w c ≤ 0 := by
  have he : quant n c ∈ Set.Icc (1:ℝ) 2 := by
    rcases n.eq_zero_or_pos with h|h
    · simp [h,quant,node]
    exact node_mem h (index_le hc n)
  exact cut_nonpos (mesh_pos _) (mesh_le _) (mag_le hw ⟨zero_le_one.trans he.1,he.2⟩)

theorem mag_cont (c : ℝ) : Continuous (mag c) := by unfold mag;fun_prop

theorem cut_tendsto {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {g : ℕ → ℝ} {x : ℝ} (hg : Tendsto g atTop (𝓝 x)) (hx : 0 ≤ x) :
    Tendsto (fun n => max (mesh (j n)) (g n)) atTop (𝓝 x) := by
  have h : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def,max_eq_right hx] using (h.comp hj).max hg

theorem edge_limit {j : ℕ → ℕ} {z : ℕ → ℂ} {ε : ℝ} (he : 0 < ε)
    (hj : Tendsto j atTop atTop) (hz : Tendsto z atTop (𝓝 w)) (hw : ‖w‖ ≤ 1)
    (hn : ∀ n, ‖z n‖ ≤ 1) (hp : ∀ n, ε ≤ penalty (j n) (z n)) :
    1 < mag 4 w ∧ mag 0 w = 1 := by
  have h₁ (n : ℕ) := cut_nonpos (mesh_pos (j n)) (mesh_le _)
    (mag_le (hn n) (c := 0) (by constructor <;> norm_num))
  have h₂ (n : ℕ) : ε ≤ cutLog (mesh (j n)) (mag 4 (z n)) := by
    have h := hp n
    unfold penalty at h
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (j n)) (h₁ n)]
  have hm (c : ℝ) := cut_tendsto hj ((mag_cont c).continuousAt.tendsto.comp hz) (norm_nonneg _)
  have h₃ : 1 < mag 4 w := by
    apply lt_of_lt_of_le (Real.one_lt_exp_iff.mpr he)
    apply ge_of_tendsto (hm 4)
    filter_upwards with n
    have h := Real.exp_le_exp.mpr (h₂ n)
    rwa [cutLog,Real.exp_log ((mesh_pos _).trans_le (le_max_left _ _))] at h
  refine ⟨h₃,le_antisymm (mag_le hw (by constructor <;> norm_num)) ?_⟩
  have h₄ := (hm 4).log (zero_lt_one.trans h₃).ne'
  have h₅ := ((h₄.const_sub ε).mul (tendsto_one_div_atTop_nhds_zero_nat.comp hj)).rexp
  rw [mul_zero,Real.exp_zero] at h₅
  refine le_of_tendsto_of_tendsto h₅ (hm 0) ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with n hn
  rw [← Real.le_log_iff_exp_le ((mesh_pos _).trans_le (le_max_left _ _))]
  simp only [Function.comp_apply,mul_one_div]
  rw [div_le_iff₀ (by positivity)]
  have h := hp n
  unfold penalty cutLog at h
  linarith only [h]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.mesh_pos, ``Carleman.mesh_le, ``Carleman.F_nonpos, ``Carleman.mag_cont, ``Carleman.cut_tendsto, ``Carleman.edge_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
