import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem2PureBinary
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem2Repetition

/-! Remainders at the singular endpoint in Theorem 2(3). -/

open scoped Topology
open Set Filter Asymptotics

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

private lemma small_log :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/x) := by
  simpa only [one_div, Real.log_inv] using
    (Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1 : ℝ))).mono
      (fun x hx => show 1 ≤ -Real.log x by linarith)

private lemma log_four_bound {x a : ℝ} (hx : 0 < x) (hxa : x ≤ a) (ha : a ≤ 1)
    (hl : 1 ≤ Real.log (1/x)) :
    0 ≤ Real.log (4/a) ∧ Real.log (4/a) ≤ 4 * Real.log (1/x) := by
  have hp := hx.trans_le hxa
  refine ⟨Real.log_nonneg ((one_le_div hp).mpr (by linarith)), ?_⟩
  refine le_trans (Real.log_le_log (by positivity : 0 < 4/a)
    (div_le_div_of_nonneg_left (by norm_num) hx hxa)) ?_
  rw [Real.log_div (by norm_num) hx.ne']
  rw [Real.log_div one_ne_zero hx.ne', Real.log_one] at hl ⊢
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- If x ≤ s ≤ a, the cost of replacing s log(4/s) by a log(4/a)
is controlled by (a-s) log(1/x). -/
private lemma log_replacement {x s a : ℝ} (hx : 0 < x) (hxs : x ≤ s)
    (hsa : s ≤ a) (ha : a ≤ 1) (hl : 1 ≤ Real.log (1/x)) :
    |s/2 * Real.log (4/s) - a/2 * Real.log (4/a)| ≤ 2 * ((a-s) * Real.log (1/x)) := by
  have hs := hx.trans_le hxs
  have hp := hs.trans_le hsa
  have hdiff : Real.log (4/s) = Real.log (4/a) + Real.log (a/s) := by
    rw [Real.log_div (by norm_num) hs.ne', Real.log_div (by norm_num) hp.ne',
      Real.log_div hp.ne' hs.ne']; ring
  have hu : s * Real.log (a/s) ≤ a-s := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hs)) hs.le).trans ?_
    field_simp; exact le_rfl
  have hd := mul_nonneg hs.le (Real.log_nonneg ((one_le_div hs).mpr hsa))
  obtain ⟨h₀, h₁⟩ := log_four_bound hx (hxs.trans hsa) ha hl
  rw [hdiff, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hsa)]
  · linarith [mul_nonneg (sub_nonneg.mpr hsa) h₀,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hsa)]

private lemma composition_bound {n : ℕ} (hn : 1 ≤ n) (s : ℝ → ℝ)
    (hs : ∀ x : ℝ, 0 < x → x < 1 → x ≤ s x ∧ s x ≤ n*x ∧
      n*x - s x ≤ (n : ℝ)^2*x^2) :
    (fun x : ℝ => curvatureF (s x) - (n*x/2)*Real.log (4/(n*x))) =O[𝓝[>] 0]
      (fun x : ℝ => x^2 * Real.log (1/x)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have ev := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have ht : Tendsto s (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0
        (by simpa using h0.const_mul (n : ℝ) :
          Tendsto (fun x : ℝ => n*x) (𝓝[>] 0) (𝓝 0)) ?_ ?_
      · filter_upwards [ev] with x h using (hs x h.1 h.2).1
      · filter_upwards [ev] with x h using (hs x h.1 h.2).2.1
    · filter_upwards [ev] with x h using h.1.trans_le (hs x h.1 h.2).1
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp curvatureF_asymptotic
  refine IsBigO.of_bound ((C + 2) * (n : ℝ)^2) ?_
  filter_upwards [ev, small_log, ht.eventually h, Ioo_mem_nhdsGT (one_div_pos.mpr hn')] with x hx hl hF hx'
  obtain ⟨hxs, hsa, happrox⟩ := hs x hx.1 hx.2
  have ha : (n : ℝ) * x ≤ 1 := by linarith [(lt_div_iff₀ hn').mp hx'.2]
  have hs0 := hx.1.trans_le hxs
  have hls := Real.log_nonneg ((one_le_div hs0).mpr (hsa.trans ha))
  have hlx : 0 ≤ Real.log (1/x) := by linarith
  have hmon := Real.log_le_log (one_div_pos.mpr hs0)
    (div_le_div_of_nonneg_left zero_le_one hx.1 hxs)
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hls),
    abs_of_nonneg (mul_nonneg (sq_nonneg _) hlx)] at hF ⊢
  have hsq := pow_le_pow_left₀ hs0.le hsa 2
  rw [mul_pow] at hsq
  refine (abs_sub_le _ (s x / 2 * Real.log (4/s x)) _).trans ?_
  have h₁ := hF.trans (mul_le_mul_of_nonneg_left (mul_le_mul hsq hmon hls
    (by positivity)) hC.le)
  have h₂ := (log_replacement hx.1 hxs hsa ha hl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right happrox hlx) (by norm_num))
  linarith

private lemma odds_error {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (n : ℝ)*x - scalarRepetition n x ∧
      n*x - scalarRepetition n x ≤ (n : ℝ)^2*x^2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 1 ≤ 1 + ((n : ℝ)-1)*x := le_add_of_nonneg_right (mul_nonneg (by linarith) hx)
  have hd' : 0 < 1 + ((n : ℝ)-1)*x := by linarith
  have he : (n : ℝ)*x - scalarRepetition n x =
      ((n : ℝ)-1)*n*x^2 / (1 + ((n : ℝ)-1)*x) := by
    unfold scalarRepetition; field_simp; ring
  rw [he]
  have h : 0 ≤ (n : ℝ)-1 := by linarith
  refine ⟨by positivity, (div_le_self (by positivity) hd).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)

theorem theorem2_transported_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    (fun x : ℝ => curvatureF (scalarRepetition n x) - (n*x/2)*Real.log (4/(n*x))) =O[𝓝[>] 0]
      (fun x : ℝ => x^2 * Real.log (1/x)) := by
  apply composition_bound hn
  intro x hx hx'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ (n : ℝ)-1 := by linarith
  obtain ⟨h₀, h₁⟩ := odds_error hn hx.le
  refine ⟨?_, by linarith, h₁⟩
  rw [scalarRepetition, le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (mul_nonneg hd hx.le) (sub_nonneg.mpr hx'.le)]

/-- Evaluate the actual channel coefficient for overlap √(1-x).
The extension by zero off (0,1) has no effect on the right-hand germ. -/
def purePowerEta (n : ℕ) (x : ℝ) : ℝ :=
  if h : 0 < x ∧ x < 1 then
    etaD umegakiRelEntropy (channelPower (pureBinaryCqChannel (Real.sqrt (1-x))
      (Real.sqrt_pos.mpr (by linarith [h.2])) (by
        simpa using Real.sqrt_lt_sqrt (by linarith [h.2] : 0 ≤ 1-x)
          (by linarith [h.1] : 1-x < 1))) n)
  else 0

private lemma purePowerEta_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    purePowerEta n x = curvatureF (1 - (1-x)^n) := by
  rw [purePowerEta, dite_eq_left (show 0 < x ∧ x < 1 from h),
    (theorem2_pureBinary_nCopy _ _ hn).1, pow_mul, Real.sq_sqrt (by linarith [h.2] : 0 ≤ 1-x)]

theorem theorem2_purePower_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    (fun x : ℝ => purePowerEta n x - (n*x/2)*Real.log (4/(n*x))) =O[𝓝[>] 0]
      (fun x : ℝ => x^2 * Real.log (1/x)) := by
  have h := composition_bound hn (fun x => 1 - (1-x)^n) (by
    intro x hx hx'
    obtain ⟨h₀,h₁⟩ := one_sub_pow_approx n hx.le hx'.le
    refine ⟨?_, by linarith, h₁⟩
    have hpow := pow_le_pow_of_le_one (by linarith : 0 ≤ 1-x) (by linarith) hn
    rw [pow_one] at hpow
    linarith)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [purePowerEta_eq hn hx]

theorem theorem2_lower_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    (fun x : ℝ => curvatureF (scalarRepetition n (curvatureFInv (purePowerEta 1 x))) -
      (n*x/2)*Real.log (4/(n*x))) =O[𝓝[>] 0] (fun x : ℝ => x^2 * Real.log (1/x)) := by
  refine (theorem2_transported_asymptotic hn).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [purePowerEta_eq le_rfl hx, pow_one, sub_sub_cancel, curvatureFInv_curvatureF ⟨hx.1.le, hx.2.le⟩]

theorem theorem2_classical_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    (fun x : ℝ => scalarRepetition n (purePowerEta 1 x) - (n*x/2)*Real.log (4/x)) =O[𝓝[>] 0]
      (fun x : ℝ => x^2 * (Real.log (1/x))^2) := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp curvatureF_asymptotic
  refine IsBigO.of_bound ((n : ℝ)^2 * (C+2)^2 + n*C) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, small_log, h] with x hx hl hF
  rw [purePowerEta_eq le_rfl hx, pow_one, sub_sub_cancel]
  have hnn : 0 ≤ curvatureF x := by
    rw [← curvatureF_zero]
    exact curvatureF_strictMonoOn.monotoneOn ⟨le_rfl,zero_le_one⟩ ⟨hx.1.le,hx.2.le⟩ hx.1.le
  have hl0 : 0 ≤ Real.log (1/x) := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hl0),
    abs_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg (Real.log (1/x))))] at hF ⊢
  have hf : curvatureF x ≤ (C+2)*(x*Real.log (1/x)) := by
    have h₂ := mul_le_mul_of_nonneg_left (log_four_bound hx.1 le_rfl hx.2.le hl).2 hx.1.le
    have h₃ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show x^2 ≤ x by nlinarith [hx.1,hx.2]) hl0) hC.le
    linarith [(le_abs_self _).trans hF]
  obtain ⟨h₀,h₁⟩ := odds_error hn hnn
  have hu := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hf 2) (sq_nonneg _))
  have hw := mul_le_mul_of_nonneg_left
    (show Real.log (1/x) ≤ (Real.log (1/x))^2 by nlinarith)
    (show 0 ≤ (n : ℝ)*C*x^2 by positivity)
  rw [abs_le] at hF ⊢
  have hu' := mul_le_mul_of_nonneg_left hF.1 (Nat.cast_nonneg (α := ℝ) n)
  have hv' := mul_le_mul_of_nonneg_left hF.2 (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> linarith [show 0 ≤ (n : ℝ)^2 * (C+2)^2 * (x^2 * (Real.log (1/x))^2) by positivity]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
