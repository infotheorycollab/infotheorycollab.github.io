module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Walk
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology

def scaled (m k : ℕ) := √(2*m+1) * ((2*m).choose k : ℝ) / 2^(2*m)

theorem scaled_central (m : ℕ) : scaled m m = (√(Wallis.W m))⁻¹ := by
  have he := Nat.choose_mul_factorial_mul_factorial (n := 2*m) (k := m) (by omega)
  rw [show 2*m-m = m by omega] at he
  have hw := Wallis.W_pos m
  have hl : 0 ≤ scaled m m := by unfold scaled; positivity
  apply (sq_eq_sq₀ hl (by positivity)).mp
  rw [scaled, div_pow, mul_pow, sq_sqrt (by positivity), inv_pow, sq_sqrt hw.le,
    Wallis.W_eq_factorial_ratio, ← he]
  push_cast
  have hp : (0:ℝ) < ((2*m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [← pow_mul, show 2*m*2 = 4*m by omega]
  field_simp

theorem central_limit :
    Tendsto (fun m => scaled m m) atTop (𝓝 (√(π/2))⁻¹) := by
  simp_rw [scaled_central]
  exact Wallis.tendsto_W_nhds_pi_div_two.sqrt.inv₀ (by positivity)

theorem scaled_upper (m k : ℕ) : scaled m k ≤ scaled m m := by
  have h : (2*m).choose k ≤ (2*m).choose m := Nat.choose_le_centralBinom k m
  unfold scaled
  gcongr

theorem scaled_limit_shift (k : ℕ) :
    Tendsto (fun m => scaled m (m+k)) atTop (𝓝 (√(π/2))⁻¹) := by
  induction k with
  | zero => exact central_limit
  | succ k ih =>
    have ht : Tendsto (fun m : ℕ => (1 - (k : ℝ) / m) / (1 + ((k:ℝ)+1)/m)) atTop
        (𝓝 1) := by
      simpa using! ((tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))).div
          ((tendsto_const_nhds (x := (1:ℝ))).add
            (tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)+1))) (by norm_num)
    have h := ih.mul ht
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    have h₀ : 0 < m := by omega
    have he := Nat.choose_succ_right_eq (2*m) (m+k)
    have hx := congrArg (fun n : ℕ => (n:ℝ)) he
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub (by omega : m+k ≤ 2*m)] at hx
    rw [← Nat.add_assoc]
    unfold scaled
    field_simp
    linear_combination -hx

theorem even_center (δ : ℝ) (g : ℝ → ℝ) (m : ℕ) :
    √(2*m+1) * walk δ g (2*m) =
      ∑' k : ℤ, scaled m (m + k.natAbs) * g (2*k*δ) := by
  let f : ℕ → ℤ := fun j => (j : ℤ) - m
  have hi : Function.Injective f := by intro i j h; unfold f at h; omega
  rw [tsum_eq_sum (s := (range (2*m+1)).image f), sum_image hi.injOn, walk, ← mul_div_assoc,
    mul_sum, sum_div]
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have he : (2*m).choose (m + (f j).natAbs) = (2*m).choose j := by
      unfold f
      by_cases h : j ≤ m
      · exact Nat.choose_symm_of_eq_add (by omega)
      · rw [show m + ((j : ℤ) - m).natAbs = j by omega]
    rw [scaled, he, div_mul_eq_mul_div, mul_assoc]
    unfold f
    push_cast
    ring_nf
  · intro k hk
    have hh : 2*m < m + k.natAbs := by
      by_contra! h
      exact hk (mem_image.mpr ⟨(k + m).toNat, mem_range.mpr (by omega), by unfold f; omega⟩)
    simp [scaled, Nat.choose_eq_zero_of_lt hh]

theorem even_walk_limit (δ : ℝ) (g : ℝ → ℝ) (hg : Summable (fun k : ℤ => g (2*k*δ))) :
    Tendsto (fun m : ℕ => √(2*m+1) * walk δ g (2*m)) atTop
      (𝓝 ((√(π/2))⁻¹ * ∑' k : ℤ, g (2*k*δ))) := by
  obtain ⟨C, hC⟩ := central_limit.isBoundedUnder_le
  simp_rw [even_center, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (hg.norm.mul_left C) (fun k =>
    (scaled_limit_shift k.natAbs).mul_const _) ?_
  filter_upwards [show ∀ᶠ m : ℕ in atTop, scaled m m ≤ C from hC] with m hm k
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ scaled m (m+k.natAbs) by unfold scaled; positivity)]
  exact mul_le_mul_of_nonneg_right ((scaled_upper _ _).trans hm) (norm_nonneg _)

theorem kernelG_nonneg (x : ℝ) : 0 ≤ kernelG x := by unfold kernelG; positivity

theorem kernelG_upper (x : ℝ) : kernelG x ≤ exp (-|x|/2) := by
  unfold kernelG
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, div_le_iff₀ (by positivity)]
    have he : exp (x/2) = exp (-x/2) * exp x := by
      rw [← exp_add]; congr 1; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (exp_pos _).le
  · rw [abs_of_nonpos h, neg_neg]
    exact div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)

theorem kernelG_summable {δ : ℝ} (hδ : δ ≠ 0) (u : ℝ) :
    Summable (fun k : ℤ => kernelG (u + 2*k*δ)) := by
  have h : Summable (fun k : ℤ => exp (-|δ|) ^ k.natAbs) := by
    have hk := summable_geometric_of_lt_one (exp_pos (-|δ|)).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr hδ)))
    simpa [summable_int_iff_summable_nat_and_neg] using And.intro hk hk
  refine Summable.of_nonneg_of_le (fun _ => kernelG_nonneg _)
    (fun k => (kernelG_upper _).trans ?_) (h.mul_left (exp (|u|/2)))
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_natAbs, Int.cast_abs]
  have hx := abs_add_le (u+2*k*δ) (-u)
  rw [show u + 2*(k:ℝ)*δ + -u = 2*k*δ by ring, abs_neg, abs_mul (2*(k:ℝ)), abs_mul (2:ℝ), abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
