import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Uniform

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

def Dlo := liminf D atTop
def Dhi := limsup D atTop
def Blo (s : ℝ) := liminf (fun n => B n s) atTop
def Bhi (s : ℝ) := limsup (fun n => B n s) atTop

theorem D_event : ∀ᶠ n in atTop, 1/2 ≤ D n ∧ D n ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  haveI : NeZero n := ⟨hn.ne'⟩
  exact D_bounds

theorem D_limits : 1/2 ≤ Dlo ∧ Dlo ≤ Dhi := by
  have dl := isBoundedUnder_of_eventually_ge (D_event.mono fun _ h => h.1)
  have du := isBoundedUnder_of_eventually_le (D_event.mono fun _ h => h.2)
  exact ⟨le_liminf_of_le du.isCoboundedUnder_ge (D_event.mono fun _ h => h.1),
    liminf_le_limsup du dl⟩

theorem fixed_angle : Sandwich Dlo Blo ∧ Sandwich Dhi Bhi := by
  have hh := fun (s : ℝ) (hs : 0 < s) (hu : s < 1) =>
    pass_limits (B:=fun n => B n s) hs.le D_event premium_limit
      ((eventually_ge_atTop 2).mono fun _ hn => uniform_finite hn hs hu)
  exact ⟨fun s hs hu => (hh s hs hu).1, fun s hs hu => (hh s hs hu).2⟩

theorem small_limits : Tendsto Blo (𝓝[>] 0) (𝓝 Dlo) ∧ Tendsto Bhi (𝓝[>] 0) (𝓝 Dhi) :=
  ⟨small_angle fixed_angle.1, small_angle fixed_angle.2⟩

def Shrinking (u : ℕ → ℝ) := Tendsto u atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 < u n ∧ u n < 1

variable {u : ℕ → ℝ} {s : ℝ} {n : ℕ}

theorem small_ratio (hu : Shrinking u) :
    Tendsto (fun n => B n (u n) / D n) atTop (𝓝 1) := by
  apply uniform_ratio (B:=fun n => B n (u n)) hu.1 _ premium_limit
  · filter_upwards [hu.2,eventually_ge_atTop 2] with n h hn using uniform_finite hn h.1 h.2
  · filter_upwards [hu.2,D_event] with n h hn using ⟨by linarith [hn.1],h.1.le⟩

theorem Delta_pos [NeZero n] : 0 < Delta n := by
  apply lt_of_le_of_ne Delta_nonneg
  intro he
  have hd := minkowski_density (n:=n)
  rw [D,← he,zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)))] at hd
  norm_num at hd

theorem M_pos [NeZero n] (hs : 0 < s) : 0 < (M n s:ℝ) := by
  have he := Delta_pos.trans_le (forward_delta (n:=n) hs)
  exact pos_of_mul_pos_right he (by positivity)

theorem small_log (hu : Shrinking u) :
    Tendsto (fun n : ℕ => 1/(n:ℝ)*logb 2 (M n (u n)) + logb 2 (u n) -
      1/(n:ℝ)*logb 2 (Delta n)) atTop (𝓝 0) := by
  have ht := ((small_ratio hu).log one_ne_zero).div_const (log 2)
  rw [log_one,zero_div] at ht
  apply ht.congr'
  filter_upwards [hu.2,eventually_gt_atTop 0] with n hs hn
  haveI : NeZero n := ⟨hn.ne'⟩
  change logb 2 (B n (u n) / D n) = _
  have hp := hs.1
  have hm := M_pos (n:=n) hp
  have hd := Delta_pos (n:=n)
  rw [B,D, logb_div (by positivity) (by positivity),logb_mul hp.ne' (by positivity),
    logb_rpow_eq_mul_logb_of_pos hm,logb_rpow_eq_mul_logb_of_pos hd]
  ring

open Lean in
run_cmd do
  for result in [``D_event, ``D_limits, ``fixed_angle, ``small_limits, ``small_ratio, ``Delta_pos, ``M_pos, ``small_log] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
