import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Strict
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Limits
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Lift

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

def premium (n : ℕ) := (40*(n:ℝ))^((n:ℝ)⁻¹) / shrink n

theorem linear_root {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (c*n)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (log c) |>.add h).rexp
  rw [mul_zero,zero_add,exp_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, pow_one, one_mul, add_zero, rpow_def_of_pos
    (by positivity : 0 < c*n), log_mul hc.ne' (by positivity : (n:ℝ) ≠ 0)]
  congr 1
  ring

theorem premium_limit : Tendsto premium atTop (𝓝 1) := by
  have hh := (linear_root (by norm_num : (0:ℝ) < 40)).div shrink_limit one_ne_zero
  rw [div_one] at hh
  exact hh

variable {n : ℕ} {s : ℝ}

theorem D_bounds [NeZero n] : 1/2 ≤ D n ∧ D n ≤ 1 := by
  have hh : Delta n ≤ 1 := by
    apply csSup_le
    · exact ⟨_,∅,1,one_pos,by simp [Sep], trivial,rfl⟩
    · rintro _ ⟨C,r,_,_,_,rfl⟩
      exact (density_interval C r).2
  exact ⟨minkowski_density, rpow_le_one Delta_nonneg hh (by positivity)⟩

theorem uniform_finite (hn : 2 ≤ n) (hs : 0 < s) (hu : s < 1) :
    D n ≤ B n s ∧ B n s ≤ premium n * F (D n) s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hh := reverse_cost (m:=m) hs hu (elementary (m+2))
    (fun _ ht ht' => cap_chain (m+1) ht ht')
  have hd := minkowski_density (n:=m+2)
  have hq := shrink_pos hn
  refine ⟨forward hs, (hh.1.trans hh.2).trans ?_⟩
  refine mul_le_mul ?_ (F_strict hd (mul_pos hq hs).le
    (mul_lt_of_lt_one_left hs (shrink_lt hn))).le (F_pos hd (mul_pos hq hs).le).le ?_
  · rw [factor,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hq.le
    apply (mul_le_mul_of_nonneg_right (basic_penalty hn s)
      (by positivity : 0 ≤ (2:ℝ)^(((m+2:ℕ):ℝ)⁻¹))).trans
    rw [← mul_rpow (by positivity) (by positivity)]
    apply rpow_le_rpow (by positivity) _ (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  · unfold premium; positivity

open Lean in
run_cmd do
  for result in [``linear_root, ``premium_limit, ``D_bounds, ``uniform_finite] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
