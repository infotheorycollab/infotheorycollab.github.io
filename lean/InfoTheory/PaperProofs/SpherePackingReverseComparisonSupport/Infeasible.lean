import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Negative
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Root

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Filter Topology

/-- Extended-real liminf strictly greater than one, in eventual-bound form. -/
def Gap (D : ℕ → ℝ) := ∃ c : ℝ, 1 < c ∧ ∀ᶠ m in atTop, c ≤ (2*D m)^(m+1)

variable {a d R : ℝ} {D : ℕ → ℝ}

theorem lune_nonneg (m : ℕ) (a R : ℝ) : 0 ≤ lune m a R :=
  div_nonneg measureReal_nonneg (v_pos _).le

theorem threshold_cross {t : ℝ} (hd : 1/2 ≤ d) (ht : 0 < t) (hlt : t < cutoff d) :
    1 < 2*d*√(1-t^2) := by
  have hp : 0 < 2*d := by linarith
  rw [← div_lt_iff₀' hp, lt_sqrt (by positivity), div_pow, one_pow]
  unfold cutoff at hlt
  rw [lt_sqrt ht.le] at hlt
  linarith

theorem infeasible (ha : 0 < a) (hd : 1/2 ≤ d) (hD : Tendsto D atTop (𝓝 d))
    (hg : Gap D) (hr : 0 < R) (hl : R < radius a (cutoff d)) :
    ∀ᶠ m in atTop, 1 < (2*D m)^(m+1) * lune m a R := by
  rw [radius, lt_sqrt hr.le] at hl
  by_cases hw : R^2 < 1+4*a^2
  · obtain ⟨c,hc,hb⟩ := hg
    have h := (negative_limit ha hw).const_mul c
    rw [mul_one] at h
    filter_upwards [hb,h.eventually (lt_mem_nhds hc)] with m hm hm'
    exact hm'.trans_le (mul_le_mul_of_nonneg_right hm (lune_nonneg _ _ _))
  let t₀ := (R^2-1-4*a^2)/(4*a)
  have hz : 0 ≤ t₀ := div_nonneg (by linarith) (by positivity)
  have ht₀ : t₀ < cutoff d := by
    unfold t₀
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨t,h1,h2⟩ := exists_between ht₀
  have ht := hz.trans_lt h1
  have ht' := h2.trans (cutoff_range hd).2
  have hr' : R ≤ radius a t := by
    unfold t₀ at h1
    rw [div_lt_iff₀ (by positivity)] at h1
    exact (lt_sqrt hr.le).2 (by linarith) |>.le
  have htend := (hD.const_mul 2).mul (lune_root ht ht' ha)
  filter_upwards [eventually_gt_atTop (0:ℕ), hD.eventually (lt_mem_nhds
    (by linarith : 0 < d)), htend.eventually (lt_mem_nhds (threshold_cross hd ht h2))]
    with m hm hp he
  haveI : NeZero m := ⟨hm.ne'⟩
  change 1 < 2*D m * slicedLune m t a ^ (((m:ℝ)+1)⁻¹ : ℝ) at he
  have eq : lune m a (radius a t) = slicedLune m t a := lune_volume ht.le ht' ha
  rw [← eq, ← Nat.cast_add_one] at he
  have hb := one_lt_pow₀ he (Nat.succ_ne_zero m)
  rw [mul_pow, rpow_inv_natCast_pow (lune_nonneg _ _ _) (Nat.succ_ne_zero m)] at hb
  exact hb.trans_le (mul_le_mul_of_nonneg_left (lune_anti m a hr.le hr') (by positivity))

open Lean in
run_cmd do
  for result in [``lune_nonneg, ``threshold_cross, ``infeasible] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
