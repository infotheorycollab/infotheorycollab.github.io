import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Concat
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.CitedInputs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Time sharing with power control between decode-and-forward and nested lattice codes. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- Power used by decode-and-forward, `(e-1)/2`. -/
noncomputable def P1 : ℝ := (Real.exp 1 - 1) / 2
/-- Power used by the lattice code, `e - 1/2`. -/
noncomputable def P2 : ℝ := Real.exp 1 - 1 / 2
/-- The time-sharing rate `(1+2S)/(4 e ln 2)` in bits. -/
noncomputable def tsRate (s : ℝ) : ℝ := (1 + 2 * s) / (4 * Real.exp 1 * Real.log 2)

lemma e_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
lemma l2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Symmetric decode-and-forward rate below `½ log₂(1+P)`-type constraints. -/
lemma df_symm (hDF : DecodeForward) {P R : ℝ} (hP : 0 < P) (hR0 : 0 ≤ R)
    (hR : R < 1 / 4 * Real.logb 2 (1 + 2 * P)) : Achievable P R R := by
  have h1 : 1 / 4 * Real.logb 2 (1 + 2 * P) ≤ 1 / 2 * Real.logb 2 (1 + P) := by
    have h2 : Real.logb 2 (1 + 2 * P) ≤ Real.logb 2 ((1 + P) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    rw [Real.logb_pow] at h2
    push_cast at h2; linarith
  exact hDF P R R hP hR0 hR0 (by linarith) (by linarith) (by linarith)

/-- Symmetric lattice rate. -/
lemma lattice_symm (hNL : NestedLattice) {P R : ℝ} (hP : 0 < P) (hR0 : 0 ≤ R)
    (hR : R < 1 / 2 * Real.logb 2 (1 / 2 + P)) : Achievable P R R := by
  have h1 : 1 / 2 * Real.logb 2 (1 / 2 + P) ≤ 1 / 2 * Real.logb 2 (1 + P) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < 1 / 2 + P)
      (by linarith : 1 / 2 + P ≤ 1 + P)
    linarith
  have h2 : R < min (max (1 / 2 * Real.logb 2 (1 / 2 + P)) 0) (1 / 2 * Real.logb 2 (1 + P)) :=
    lt_min (hR.trans_le (le_max_left _ _)) (hR.trans_le h1)
  exact hNL P R R hP hR0 hR0 h2 h2

/-- A symmetric rate all of whose smaller nonnegative rates are achievable lies in the region. -/
lemma mem_region_of_lt {s ρ : ℝ} (hρ : 0 < ρ) (h : ∀ R, 0 ≤ R → R < ρ → Achievable s R R) :
    (ρ, ρ) ∈ region s := by
  have hc : Filter.Tendsto (fun R : ℝ => (R, R)) (nhdsWithin ρ (Set.Iio ρ)) (nhds (ρ, ρ)) :=
    ((continuous_id.prodMk continuous_id).tendsto ρ).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with R hR
  exact ⟨hR.1.le, hR.1.le, h R hR.1.le hR.2⟩

/-- **Proposition 2, achievability.** The symmetric rate `(1+2S)/(4 e ln 2)` lies in the capacity
region for `(e-1)/2 ≤ S ≤ e - 1/2`. -/
theorem ts_mem_region (hDF : DecodeForward) (hNL : NestedLattice) {s : ℝ} (h1 : P1 ≤ s)
    (h2 : s ≤ P2) : (tsRate s, tsRate s) ∈ region s := by
  have he := e_gt
  have hl2 := l2_pos
  have hP1 : 0 < P1 := by unfold P1; linarith
  have hP2 : 0 < P2 := by unfold P2; linarith
  have hs : 0 < s := hP1.trans_le h1
  have r1 : 1 / 4 * Real.logb 2 (1 + 2 * P1) = 1 / (4 * Real.log 2) := by
    have : 1 + 2 * P1 = Real.exp 1 := by unfold P1; ring
    rw [this, Real.logb, Real.log_exp]; field_simp
  have r2 : 1 / 2 * Real.logb 2 (1 / 2 + P2) = 1 / (2 * Real.log 2) := by
    have : 1 / 2 + P2 = Real.exp 1 := by unfold P2; ring
    rw [this, Real.logb, Real.log_exp]; field_simp
  have t1 : tsRate P1 = 1 / (4 * Real.log 2) := by
    have : 1 + 2 * P1 = Real.exp 1 := by unfold P1; ring
    unfold tsRate; rw [this]; field_simp
  have t2 : tsRate P2 = 1 / (2 * Real.log 2) := by
    have : 1 + 2 * P2 = 2 * Real.exp 1 := by unfold P2; ring
    unfold tsRate; rw [this]; field_simp; norm_num
  have hts : 0 < tsRate s := by unfold tsRate; positivity
  refine mem_region_of_lt hts fun R hR0 hR => ?_
  rcases h1.eq_or_lt with h | h1
  · subst h; exact df_symm hDF hP1 hR0 (by rw [r1, ← t1]; exact hR)
  rcases h2.eq_or_lt with h | h2
  · subst h; exact lattice_symm hNL hP2 hR0 (by rw [r2, ← t2]; exact hR)
  have hd : 0 < P2 - P1 := by linarith
  set θ := (P2 - s) / (P2 - P1) with hθ
  have h0 : 0 < θ := div_pos (by linarith) hd
  have h1' : θ < 1 := by rw [hθ, div_lt_one hd]; linarith
  have hpow : θ * P1 + (1 - θ) * P2 = s := by rw [hθ]; field_simp; ring
  have hrate : tsRate s = θ * tsRate P1 + (1 - θ) * tsRate P2 := by
    rw [← hpow]; unfold tsRate; ring
  set δ := min ((tsRate s - R) / 2) (tsRate P1 / 2) with hδ
  have p1 : 0 < tsRate P1 := by rw [t1]; positivity
  have p2 : tsRate P1 ≤ tsRate P2 := by
    rw [t1, t2]; gcongr; norm_num
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (tsRate s - R) / 2 := min_le_left _ _
  have hδ2 : δ ≤ tsRate P1 / 2 := min_le_right _ _
  have a1 : Achievable P1 (tsRate P1 - δ) (tsRate P1 - δ) :=
    df_symm hDF hP1 (by linarith) (by rw [r1, ← t1]; linarith)
  have a2 : Achievable P2 (tsRate P2 - δ) (tsRate P2 - δ) :=
    lattice_symm hNL hP2 (by linarith) (by rw [r2, ← t2]; linarith)
  have := time_sharing (R := R) hP1.le (by linarith) h0 h1' (by linarith) (by linarith) a1 a2 (by
    have : θ * (tsRate P1 - δ) + (1 - θ) * (tsRate P2 - δ) = tsRate s - δ := by rw [hrate]; ring
    rw [this]; linarith)
  rwa [hpow] at this

lemma log_lt_div_e {y : ℝ} (hy : 0 < y) (hne : y ≠ Real.exp 1) : Real.log y < y / Real.exp 1 := by
  have he := Real.exp_pos 1
  have h := Real.log_lt_sub_one_of_pos (div_pos hy he) (by rwa [Ne, div_eq_one_iff_eq he.ne'])
  rw [Real.log_div hy.ne' he.ne', Real.log_exp] at h
  linarith

/-- **Proposition 2, comparison.** Inside the interval the time-sharing rate is strictly larger than
the rates of decode-and-forward and of lattice codes. -/
theorem ts_gt {s : ℝ} (h1 : P1 < s) (h2 : s < P2) :
    1 / 4 * Real.logb 2 (1 + 2 * s) < tsRate s ∧ 1 / 2 * Real.logb 2 (1 / 2 + s) < tsRate s := by
  have he := e_gt
  have hl2 := l2_pos
  have e0 := Real.exp_pos 1
  unfold P1 at h1
  unfold P2 at h2
  have a1 := log_lt_div_e (y := 1 + 2 * s) (by linarith) (by linarith : _ < _).ne'
  have a2 := log_lt_div_e (y := 1 / 2 + s) (by linarith) (by linarith : _ < _).ne
  constructor
  · have : tsRate s = 1 / 4 * ((1 + 2 * s) / Real.exp 1 / Real.log 2) := by
      unfold tsRate; field_simp
    rw [this, Real.logb]; gcongr
  · have : tsRate s = 1 / 2 * ((1 / 2 + s) / Real.exp 1 / Real.log 2) := by
      unfold tsRate; field_simp; ring
    rw [this, Real.logb]; gcongr

/-- **Proposition 2.** -/
theorem prop_ach (hDF : DecodeForward) (hNL : NestedLattice) {s : ℝ} (h1 : P1 ≤ s) (h2 : s ≤ P2) :
    tsRate s ≤ Csym s ∧ (P1 < s → s < P2 →
      1 / 4 * Real.logb 2 (1 + 2 * s) < tsRate s ∧ 1 / 2 * Real.logb 2 (1 / 2 + s) < tsRate s) :=
  ⟨le_Csym (by have := e_gt; unfold P1 at h1; linarith) (ts_mem_region hDF hNL h1 h2), ts_gt⟩

/-- **Corollary 1, lower end at `S = 1`.** -/
theorem Csym_one_ge (hDF : DecodeForward) (hNL : NestedLattice) : 0.39805 ≤ Csym 1 := by
  have he := e_gt
  have he' : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hl := Real.log_two_lt_d9
  have hl2 := l2_pos
  refine le_trans ?_ (prop_ach hDF hNL (s := 1) (by unfold P1; linarith) (by unfold P2; linarith)).1
  unfold tsRate
  rw [le_div_iff₀ (by positivity)]
  have : Real.exp 1 * Real.log 2 ≤ 2.7182818286 * 0.6931471808 := by gcongr
  nlinarith

/-- **Corollary 1, lower end at `S = 10`.** -/
theorem Csym_ten_ge (hNL : NestedLattice) : 1.69615 ≤ Csym 10 := by
  have h1 : (3.3923 : ℝ) ≤ Real.logb 2 (1 / 2 + 10) := by
    have h2 : (3.3923 : ℝ) ≤ (441 : ℝ) / 130 := by norm_num
    refine h2.trans ?_
    rw [div_le_iff₀ (by norm_num), mul_comm, ← Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : ((1 / 2 + 10 : ℝ) ^ (130 : ℝ)) = (1 / 2 + 10) ^ (130 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [this]
    have : ((2 : ℝ) ^ (441 : ℝ)) = 2 ^ (441 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [this, show (441 : ℕ) = 147 * 3 from rfl, pow_mul]
    norm_num
  have h2 : (1 / 2 * Real.logb 2 (1 / 2 + 10), 1 / 2 * Real.logb 2 (1 / 2 + 10)) ∈ region 10 :=
    mem_region_of_lt (by linarith) fun R h0 h => lattice_symm hNL (by norm_num) h0 h
  exact le_trans (by linarith) (le_Csym (by norm_num) h2)

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
