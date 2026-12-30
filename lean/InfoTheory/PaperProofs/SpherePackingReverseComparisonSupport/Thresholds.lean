import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Comparison

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

def rate (b s : ℝ) := logb 2 (b / s)
def tau (s : ℝ) := 1/2 * logb 2 (1 + 1/(4*s^2))
def Sandwich (D : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → D ≤ B s ∧ B s ≤ F D s

variable {D d k b s : ℝ} {B : ℝ → ℝ}

theorem tau_eq (hs : 0 < s) : tau s = rate (F (1/2) s) s := by
  have h := F_sq (d := 1/2) le_rfl hs.le
  norm_num [vac] at h
  have e : 1 + 1/(4*s^2) = (F (1/2) s / s)^2 := by
    rw [div_pow, h]
    field_simp
    <;> ring
  unfold tau rate
  rw [e, logb_pow]
  push_cast
  ring

theorem rate_mono (hs : 0 < s) (hb : 0 < b) (hk : b ≤ k) : rate b s ≤ rate k s :=
  logb_le_logb_of_le (by norm_num) (div_pos hb hs) (div_le_div_of_nonneg_right hk hs.le)

theorem rate_split (hs : 0 < s) (hk : 0 < k) : rate k s = -logb 2 s + logb 2 k := by
  rw [rate, logb_div hk.ne' hs.ne']; ring

theorem vacuity (hs : 0 < s) (hk : 1/2 ≤ k) (hv : vac k ≤ s)
    (hb : 0 < b) (h : b ≤ k) : rate b s ≤ tau s := by
  have e := F_sq (d := 1/2) le_rfl hs.le
  norm_num [vac] at e
  rw [tau_eq hs]
  apply rate_mono hs hb
  apply h.trans
  have hp : 0 ≤ vac k := sqrt_nonneg _
  nlinarith [pow_le_pow_left₀ hp hv 2, vac_sq hk, F_pos (d := 1/2) le_rfl hs.le]

theorem reverse_transfer (h : Sandwich D B) (hD : 1/2 ≤ D) (hd : D ≤ d)
    (hk : d < k) (hs : 0 < s) (hs' : s < 1) (hc : s < crit k d) :
    rate (B s) s ≤ rate (F d s) s ∧ rate (F d s) s < -logb 2 s + logb 2 k := by
  obtain ⟨hl, hu⟩ := h s hs hs'
  refine ⟨rate_mono hs (by linarith) (hu.trans (F_mono hD hd hs.le)), ?_⟩
  rw [← rate_split hs (by linarith : 0 < k)]
  exact logb_lt_logb (by norm_num) (div_pos (F_pos (hD.trans hd) hs.le) hs)
    ((div_lt_div_iff_of_pos_right hs).2 ((F_lt_iff (hD.trans hd) hk hs.le).2 hc))

theorem F_zero (d : ℝ) : F d 0 = d := by simp [F, radius]

theorem F_cont (d : ℝ) : Continuous (F d) := by
  unfold F radius
  fun_prop

theorem small_angle (h : Sandwich D B) : Tendsto B (𝓝[>] 0) (𝓝 D) := by
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), D ≤ B s ∧ B s ≤ F D s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with s hs hs' using h s hs hs'
  have ht := (F_cont D).continuousWithinAt (x := 0) (s := Set.Ioi 0)
  rw [ContinuousWithinAt, F_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (he.mono fun _ hx => hx.1) (he.mono fun _ hx => hx.2)

theorem criterion (h : Sandwich D B) (hD : 1/2 ≤ D) (hd : 1/2 ≤ d)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    d < D ↔ ∃ s, 0 < s ∧ s < u ∧ F d s < B s := by
  constructor
  · intro hh
    obtain ⟨s, hs, hc⟩ := exists_between (lt_min hu (crit_range hd hh).1)
    obtain ⟨hsu, hsc⟩ := lt_min_iff.mp hc
    exact ⟨s, hs, hsu, ((F_lt_iff hd hh hs.le).2 hsc).trans_le
      (h s hs (hsu.trans_le hu')).1⟩
  · rintro ⟨s, hs, hsu, hb⟩
    by_contra! hc
    exact hb.not_ge ((h s hs (hsu.trans_le hu')).2.trans (F_mono hD hc hs.le))

theorem minkowski (h : Sandwich D B) (hD : 1/2 ≤ D) :
    -1 < logb 2 D ↔ ∃ s, 0 < s ∧ s < 1/√2 ∧ tau s < rate (B s) s := by
  have hu : 1/√2 ≤ (1:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg (2:ℝ)]
  have e : logb 2 (1/2) = -1 := by
    rw [logb_div (by norm_num) (by norm_num), logb_one, logb_self_eq_one (by norm_num)]
    norm_num
  rw [← e, logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith),
    criterion h hD le_rfl (by positivity) hu]
  apply exists_congr
  intro s
  refine and_congr_right fun hs => and_congr_right fun hs' => ?_
  have hb := (h s hs (hs'.trans_le hu)).1
  rw [tau_eq hs, rate, rate, logb_lt_logb_iff (by norm_num)
    (div_pos (F_pos le_rfl hs.le) hs) (div_pos (by linarith) hs), div_lt_div_iff_of_pos_right hs]

open Lean in
run_cmd do
  for result in [``tau_eq, ``rate_mono, ``rate_split, ``vacuity, ``reverse_transfer, ``F_zero, ``F_cont, ``small_angle, ``criterion, ``minkowski] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
