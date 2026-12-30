import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Rates
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Slicing

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology Metric

variable {s t : ℝ} {n : ℕ}

theorem B_power [NeZero n] (s : ℝ) : (B n s)^n = s^n * M n s := by
  rw [B,mul_pow,rpow_inv_natCast_pow (by positivity) (NeZero.ne n)]

theorem Z_bound (hn : 2 ≤ n) : Z n ≤ 4 := by
  apply (normalization hn).2.le.trans
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (sqrt_le_iff).mpr ⟨by norm_num, (div_le_iff₀ (by linarith)).mpr
    (by linarith [Real.pi_lt_four])⟩

theorem slice_bound (hn : 2 ≤ n) (hs : 0 < s) (ht : s < t)
    (hb : B (n+1) t ≤ 6) :
    B n s ≤ ((24/t*n)^((n:ℝ)⁻¹)) * B (n+1) t := by
  have hp := hs.trans ht
  haveI : NeZero n := ⟨by omega⟩
  have h' : s^n * M n s ≤ (n:ℝ)*Z n*t^n*M (n+1) t := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [Nat.cast_add,Nat.cast_ofNat] using slice_finite m hs ht
  have hpos : 0 ≤ B (n+1) t := by unfold B; positivity
  apply le_of_pow_le_pow_left₀ (NeZero.ne n) (by positivity)
  rw [B_power,mul_pow,rpow_inv_natCast_pow (by positivity) (NeZero.ne n)]
  apply h'.trans
  calc
    _ = (n:ℝ)*Z n/t * (B (n+1) t)^(n+1) := by
      rw [B_power,pow_succ]
      field_simp
    _ ≤ (24/t*n)*(B (n+1) t)^n := by
      rw [pow_succ,← mul_assoc,mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul (Z_bound hn) hb hpos (by norm_num)) (Nat.cast_nonneg (α:=ℝ) n)]

theorem slice_limits (hs : 0 < s) (ht : s < t) (hu : t < 1) :
    Blo s ≤ Blo t ∧ Bhi s ≤ Bhi t := by
  let v := fun n => B (n+1) t
  let w := fun n : ℕ => (24/t*n)^((n:ℝ)⁻¹)
  have hp := hs.trans ht
  have hv : ∀ᶠ n in atTop, 1/2 ≤ v n ∧ v n ≤ 6 :=
    (tendsto_add_atTop_nat 1).eventually (B_bounds hp hu)
  have hw : Tendsto w atTop (𝓝 1) := linear_root (by positivity)
  have hm : ∀ᶠ n in atTop, B n s ≤ (w*v) n := by
    filter_upwards [hv,eventually_ge_atTop 2] with n h hn using slice_bound hn hs ht h.2
  have hv' : ∀ᶠ n in atTop, 0 ≤ v n := hv.mono fun _ h => by linarith [h.1]
  have hb := isBoundedUnder_of_eventually_le (hv.mono fun _ h => h.2)
  have hpos : ∀ᶠ n in atTop, 0 ≤ w n := hw.eventually (le_mem_nhds (by norm_num))
  have hub := isBoundedUnder_le_mul_of_nonneg hpos.frequently hw.isBoundedUnder_le hv' hb
  have hl := isBoundedUnder_of_eventually_ge ((B_bounds hs (ht.trans hu)).mono fun _ h => h.1)
  have hh := scaled_extrema hv' hb hw
  exact ⟨(liminf_le_liminf hm hl hub.isCoboundedUnder_ge).trans_eq
    (hh.1.trans (liminf_nat_add (fun n => B n t) 1)),
    (limsup_le_limsup hm hl.isCoboundedUnder_le hub).trans_eq
      (hh.2.trans (limsup_nat_add (fun n => B n t) 1))⟩

theorem M_anti (n : ℕ) (hs : 0 < s) (ht : s ≤ t) : M n t ≤ M n s := by
  obtain ⟨S,hS,hsep,hcard⟩ := count_max (isCompact_sphere (0:H n) 1) (hs.trans_le ht)
  unfold M
  rw [← hcard]
  exact count_le (isCompact_sphere _ _) hs hS fun _ hx _ hy hxy =>
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (hsep hx hy hxy)

theorem Bhi_pos (hs : 0 < s) (hu : s < 1) : 0 < Bhi s :=
  (show (0:ℝ) < 1/2 by norm_num).trans_le
    (D_limits.1.trans (D_limits.2.trans (fixed_angle.2 s hs hu).1))

theorem rate_anti (hs : 0 < s) (ht : s ≤ t) (hu : t < 1) :
    rate (Bhi t) t ≤ rate (Bhi s) s := by
  have hp := hs.trans_le ht
  have hv := ht.trans_lt hu
  let g := fun x : ℝ => t/s*x
  have gm : Monotone g := fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity)
  have gc : Continuous g := by unfold g; fun_prop
  have hb := B_bounds hs hv
  have dl := isBoundedUnder_of_eventually_ge (hb.mono fun _ h => h.1)
  have du := isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2)
  have hh : ∀ᶠ n in atTop, B n t ≤ g (B n s) := by
    filter_upwards with n
    unfold B g
    rw [← mul_assoc,div_mul_cancel₀ _ hs.ne']
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact rpow_le_rpow (by positivity) (by exact_mod_cast M_anti n hs ht) (by positivity)
  have hl := isBoundedUnder_of_eventually_ge ((B_bounds hp hu).mono fun _ h => h.1)
  have he : Bhi t ≤ g (Bhi s) := by
    unfold Bhi
    rw [gm.map_limsup_of_continuousAt _ gc.continuousAt du dl.isCoboundedUnder_le]
    exact limsup_le_limsup hh hl.isCoboundedUnder_le
      (isBoundedUnder_of_eventually_le (hb.mono fun _ h => gm h.2))
  apply logb_le_logb_of_le (by norm_num) (div_pos (Bhi_pos hp hu) hp)
  apply (div_le_div_of_nonneg_right he hp.le).trans_eq
  unfold g
  field_simp

open Lean in
run_cmd do
  for result in [``B_power, ``Z_bound, ``slice_bound, ``slice_limits, ``M_anti, ``Bhi_pos, ``rate_anti] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
