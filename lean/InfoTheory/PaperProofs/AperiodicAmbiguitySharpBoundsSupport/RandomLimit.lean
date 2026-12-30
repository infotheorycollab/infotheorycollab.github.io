module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Random
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Growing
public import Mathlib.Data.Nat.Choose.Cast

/-! Polynomial regime with the prescribed ceiling of π√log n directions. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Filter
open scoped Topology

variable {K N Z L : ℕ} {γ α : ℝ}

theorem trials_upper (hz : 1 ≤ Z) (hn : Z ≤ N) :
    (trials K N Z : ℝ) ≤ (N : ℝ)^2 * (K : ℝ)^2 := by
  have h : 1 ≤ 2*Z := by omega
  unfold trials
  push_cast [Nat.cast_sub hz,Nat.cast_sub h,Nat.cast_choose_two]
  calc
    _ = (N : ℝ) * (Z*K^2 - (K^2 + (K : ℝ))/2) := by ring
    _ ≤ N * (Z * (K : ℝ)^2) := by gcongr; exact sub_le_self _ (by positivity)
    _ ≤ N * (N * (K : ℝ)^2) := by gcongr
    _ = _ := by ring

theorem trial_log (hL : 3 ≤ L) (hk : 1 ≤ K) (hz : 2 ≤ Z) (hn : Z ≤ N)
    (hg : (K : ℝ) ≤ (N : ℝ)^γ) :
    log ((L : ℝ) * trials K N Z) ≤ L + 2 * (γ+1) * log N := by
  let _ : NeZero K := ⟨by omega⟩
  let _ : NeZero N := ⟨by omega⟩
  have hp : 0 < (trials K N Z : ℝ) := by
    exact_mod_cast (trials_positive (K := K) (N := N) (Z := Z) (by omega) (by omega))
  have hl : 0 < (L : ℝ) := by exact_mod_cast show 0 < L by omega
  have hN : 0 < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hK : 0 < (K : ℝ) := by exact_mod_cast show 0 < K by omega
  rw [log_mul hl.ne' hp.ne']
  refine add_le_add (by linarith [log_le_sub_one_of_pos hl]) ?_
  apply le_trans (log_le_log hp (trials_upper (by omega) hn))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  have hh := log_le_log hK hg
  rw [log_rpow hN] at hh
  push_cast
  linarith

theorem net_asymptotic (γ : ℝ) :
    Tendsto (fun n : ℕ => let L : ℝ := ⌈π * √(log n)⌉₊
      (cos (π/L))⁻¹ * √(L/log n + 2*(γ+1))) atTop (𝓝 (√(2*(γ+1)))) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := Real.tendsto_sqrt_atTop.comp ht
  have hp := hs.const_mul_atTop pi_pos
  have hl := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp
    (tendsto_nat_ceil_atTop.comp hp)
  have hc := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp hp
  have hd : Tendsto (fun n : ℕ => (⌈π * √(log n)⌉₊ : ℝ)/log n) atTop (𝓝 0) := by
    have hh := hc.mul (tendsto_const_nhds (x := π) |>.div_atTop hs)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < log n at hn
    change (⌈π * √(log n)⌉₊ : ℝ)/(π * √(log n)) * (π / √(log n)) = _
    have hx := Real.sqrt_pos.mpr hn
    field_simp
    nlinarith [Real.sq_sqrt hn.le]
  have hv := (Real.continuous_cos.tendsto 0).comp (tendsto_const_nhds (x := π) |>.div_atTop hl)
  rw [Real.cos_zero] at hv
  simpa [Function.comp_def] using (hv.inv₀ one_ne_zero).mul (hd.add_const (2*(γ+1))).sqrt

theorem random_polynomial (hg : 0 ≤ γ) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : √(2*(γ+1)) < t) :
    ∀ᶠ n : ℕ in atTop,
      discrete ⌊(n : ℝ)^γ⌋₊ n ⌊α*n⌋₊ / √(n * log n) < t := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hz := tendsto_nat_ceil_atTop.comp
    (((Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hn))).const_mul_atTop pi_pos)
  filter_upwards [(net_asymptotic γ).eventually (gt_mem_nhds ht),
    (tendsto_nat_floor_atTop.comp (hn.const_mul_atTop ha)).eventually (eventually_ge_atTop 2),
    hz.eventually (eventually_ge_atTop 3), eventually_ge_atTop 2] with n hb hZ hL hn
  let K := ⌊(n : ℝ)^γ⌋₊
  let Z := ⌊α*n⌋₊
  let L := ⌈π * √(log n)⌉₊
  change 2 ≤ Z at hZ
  change 3 ≤ L at hL
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hk : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hn'.le hg)
  have hk' : (K : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have hzn : Z ≤ n := Nat.floor_le_of_le
    (by simpa using mul_le_mul_of_nonneg_right ha1 hn0.le)
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero K := ⟨by omega⟩
  have hm : 1 ≤ trials K n Z := trials_positive (by omega) (by omega)
  have hl := Real.log_pos hn'
  have hc := cos_pos_net hL
  apply lt_of_le_of_lt _ hb
  rw [discrete,dite_eq_right (NeZero.ne n)]
  refine le_trans (div_le_div_of_nonneg_right (random_finite hL hm) (by positivity)) ?_
  change (cos (π/L))⁻¹ * √(n * log ((L : ℝ)*trials K n Z)) / √(n * log n) ≤
    (cos (π/L))⁻¹ * √((L : ℝ)/log n + 2*(γ+1))
  rw [mul_div_assoc, ← Real.sqrt_div' _ (show 0 ≤ n * log n by positivity)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
  apply Real.sqrt_le_sqrt
  rw [mul_div_mul_left _ _ hn0.ne', div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  exact trial_log hL hk hZ hzn hk'

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
