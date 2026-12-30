import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Rounds

/-! Theorem 1: exact recovery by Algorithm 1 for every `c < c_*`, with the round bound. -/

open MeasureTheory Real Filter Finset
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- `⌈2 ln ℓ / Δ(H')⌉ + 2`, the printed round bound. -/
def escapeRounds (H : ℝ) (p k : ℕ) : ℕ := ⌈2 * log (parEll p k) / cascadeIncrement H⌉₊ + 2

/-- The second form of the printed round bound. -/
theorem escapeRounds_le {H : ℝ} (hH : (exp 1)⁻¹ < H) {p k : ℕ} (hl : 1 ≤ parEll p k) :
    escapeRounds H p k ≤ ⌈2 * log (parEll p k) / (1 + log H)⌉₊ + 2 := by
  obtain ⟨h0, h1⟩ := cascadeIncrement_pos hH
  have h2 : 0 ≤ log (parEll p k) := log_nonneg hl
  exact Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_left (by positivity) h0 h1)) 2

/-- One cascade round: `x_{r+1} ≥ H' e^y` for every `y ≤ x_r` with `0 ≤ y ≤ 2 ln ℓ`. -/
theorem cascade_step {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {c η ε H' : ℝ} {S : Finset (Fin p)}
    {ω : Sample n p} (hl : 1 ≤ parEll p k) (hka : 1 ≤ (k:ℝ) * parA p k)
    (hη : 0 < η) (hη2 : 2*η ≤ 1) (hε : 0 < ε)
    (hHc : H' ≤ (1-ε) * cascadeParameter c * exp (-(2*η)) - ε)
    (hb : 2 * parEll p k + 2 < parB p k * √(parEll p k))
    (hN : ∀ x ∈ Set.Icc (-1) (2 * log (parEll p k) + 2),
      |(tailCount k S ω x : ℝ) / (k * parA p k * cascadeParameter c * exp x) - 1| ≤ ε)
    (hcut : ω ∈ CutoffEvent η k S) (hdr : ω ∈ DriftEvent η ε k S) {r : ℕ}
    (hF : ((activeSet k S ω r \ S).card : ℝ) ≤ k / parL p k^3)
    (hB : (activeSet k S ω r ∩ S).card ≤ cascadeCap p k) {y : ℝ} (hy0 : 0 ≤ y)
    (hyU : y ≤ 2 * log (parEll p k)) (hyx : y ≤ ((activeSet k S ω r ∩ S).card : ℝ) / (k * parA p k)) :
    H' * exp y * (k * parA p k) ≤ ((activeSet k S ω (r+1) ∩ S).card : ℝ) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
  have hl0 : 0 < parEll p k := by linarith
  have hsl : 0 < √(parEll p k) := sqrt_pos.mpr hl0
  have hka0 : (0:ℝ) < k * parA p k := by linarith
  set A := activeSet k S ω r with hA
  have hadm : Admissible k S (A ∩ S) (A \ S) :=
    ⟨inter_subset_right, hB, sdiff_disjoint, hF⟩
  have h1 := hcut _ _ hadm
  rw [inter_union_sdiff_self] at h1
  set x := ((A ∩ S).card : ℝ) / (k * parA p k) with hx
  have hx2 : x ≤ 2 * parEll p k + 1 := by
    rw [hx, div_le_iff₀ hka0]
    have h2 : (cascadeCap p k : ℝ) < 2 * k * parA p k * parEll p k + 1 := by
      refine Nat.ceil_lt_add_one ?_
      have : (0:ℝ) < k * parA p k * parEll p k := by positivity
      nlinarith
    have h3 : ((A ∩ S).card : ℝ) ≤ cascadeCap p k := by exact_mod_cast hB
    nlinarith
  have hr : screeningResidual ω.1 (observation S ω) A ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero, zero_div, zero_sub, abs_neg, div_eq_mul_inv x, div_eq_mul_inv η] at h1
    have h2 := (abs_le.mp h1).2
    have h3 : parB p k * √(parEll p k) ≤ x + η := by
      have h4 := mul_le_mul_of_nonneg_right h2 hsl.le
      rw [sub_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hsl.ne', mul_one, mul_one] at h4
      linarith
    linarith
  have hcut' : parT p k * ‖screeningResidual ω.1 (observation S ω) A‖ / √((n:ℝ)*k) ≤
      parB p k - (y - η)/√(parEll p k) := by
    have h2 := (abs_le.mp h1).2
    have h3 : y/√(parEll p k) ≤ x/√(parEll p k) := div_le_div_of_nonneg_right hyx hsl.le
    rw [sub_div]; linarith
  have hs := step_count hN0 hl0 hr hcut' (D := ε * (k * parA p k)) fun T hT hv => by
    refine hdr _ _ hadm T hT fun j hj => ?_
    rw [inter_union_sdiff_self]; exact hv j hj
  change _ ≤ ((activeSet k S ω (r+1) ∩ S).card : ℝ) at hs
  refine le_trans ?_ hs
  have hH := cascadeParameter_pos c
  have hpos : 0 < k * parA p k * cascadeParameter c * exp (y - 2*η) := by positivity
  have h4 := (abs_le.mp (hN (y - 2*η) ⟨by linarith, by linarith⟩)).1
  have h5 : (1-ε) * (k * parA p k * cascadeParameter c * exp (y - 2*η)) ≤ tailCount k S ω (y - 2*η) := by
    rw [← le_div_iff₀ hpos]; linarith
  have h6 : exp (y - 2*η) = exp y * exp (-(2*η)) := by rw [← exp_add]; ring_nf
  have h7 : 1 ≤ exp y := one_le_exp hy0
  rw [h6] at h5
  have h8 : H' * exp y ≤ ((1-ε) * cascadeParameter c * exp (-(2*η)) - ε) * exp y :=
    mul_le_mul_of_nonneg_right hHc (exp_pos y).le
  have h9 : ε ≤ ε * exp y := le_mul_of_one_le_right hε.le h7
  calc H' * exp y * (k * parA p k) ≤ ((1-ε) * cascadeParameter c * exp (-(2*η)) * exp y - ε) * (k * parA p k) := by
        refine mul_le_mul_of_nonneg_right ?_ hka0.le
        linarith
    _ = (1-ε) * (k * parA p k * cascadeParameter c * (exp y * exp (-(2*η)))) - ε * (k * parA p k) := by ring
    _ ≤ _ := by linarith

/-- Lemma 4 applied to the counts: `m_{R₁+1} ≥ 2 k a ℓ` with `R₁ = ⌈2 ln ℓ/Δ(H')⌉`. -/
theorem cascade_reaches {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {c η ε H' : ℝ} {S : Finset (Fin p)}
    {ω : Sample n p} (hl : 2 ≤ parEll p k) (hka : 1 ≤ (k:ℝ) * parA p k)
    (hη : 0 < η) (hη2 : 2*η ≤ 1) (hε : 0 < ε) (hH' : (exp 1)⁻¹ < H')
    (hHc : H' ≤ (1-ε) * cascadeParameter c * exp (-(2*η)) - ε)
    (hb : 2 * parEll p k + 2 < parB p k * √(parEll p k)) (hjump : 2 * parEll p k ≤ H' * parEll p k^2)
    (hN : ∀ x ∈ Set.Icc (-1) (2 * log (parEll p k) + 2),
      |(tailCount k S ω x : ℝ) / (k * parA p k * cascadeParameter c * exp x) - 1| ≤ ε)
    (hcut : ω ∈ CutoffEvent η k S) (hdr : ω ∈ DriftEvent η ε k S)
    (hF : ∀ r ≤ roundsMax p k, ((activeSet k S ω r \ S).card : ℝ) ≤ k / parL p k^3)
    (hR : escapeRounds H' p k ≤ roundsMax p k) :
    2 * k * parA p k * parEll p k ≤
      ((activeSet k S ω (⌈2 * log (parEll p k) / cascadeIncrement H'⌉₊ + 1) ∩ S).card : ℝ) := by
  classical
  have hka0 : (0:ℝ) < k * parA p k := by linarith
  have hl0 : 0 < parEll p k := by linarith
  set U := 2 * log (parEll p k) with hU
  have hU0 : 0 < U := by have := log_pos (by linarith : 1 < parEll p k); positivity
  have hUl : U ≤ 2 * parEll p k := by
    have := log_le_sub_one_of_pos hl0
    linarith
  set R₁ := ⌈U / cascadeIncrement H'⌉₊ with hR₁
  have hR1 : R₁ + 2 ≤ roundsMax p k := hR
  let m : ℕ → ℝ := fun r => ((activeSet k S ω r ∩ S).card : ℝ)
  have hmono : Monotone m := fun r s hrs => by
    simp only [m]
    exact_mod_cast card_le_card (inter_subset_inter_right (activeSet_mono k S ω hrs))
  have hcap (r : ℕ) (h : m r ≤ 2 * k * parA p k * parEll p k) :
      (activeSet k S ω r ∩ S).card ≤ cascadeCap p k := by
    have h1 : m r ≤ cascadeCap p k := h.trans (Nat.le_ceil _)
    simp only [m] at h1
    exact_mod_cast h1
  have hstep (r : ℕ) (hr : r ≤ roundsMax p k) (h : m r ≤ 2 * k * parA p k * parEll p k) {y : ℝ}
      (hy0 : 0 ≤ y) (hyU : y ≤ U) (hyx : y ≤ m r / (k * parA p k)) :
      H' * exp y * (k * parA p k) ≤ m (r+1) :=
    cascade_step hk hn (by linarith) hka hη hη2 hε hHc hb hN hcut hdr (hF r hr) (hcap r h) hy0 hyU hyx
  -- beyond `R_max` the auxiliary sequence is set to a large constant
  let x : ℕ → ℝ := fun r => if r ≤ roundsMax p k then m r / (k * parA p k) else U + 1 + |H'| * exp U
  have hx0 : x 0 = 0 := by simp [x, m, activeSet, screeningActive]
  obtain ⟨r₁, hr₁, hUr⟩ := cascade_escape hH' hU0 x hx0 fun r h0 h1 => by
    by_cases hr : r ≤ roundsMax p k
    · have hxr : x r = m r / (k * parA p k) := by simp [x, hr]
      rw [hxr] at h0 h1 ⊢
      have hmr : m r ≤ 2 * k * parA p k * parEll p k := by
        have h2 := (div_le_iff₀ hka0).mp h1
        have h3 := mul_le_mul_of_nonneg_right hUl hka0.le
        linarith
      have h4 := hstep r hr hmr h0 h1 le_rfl
      by_cases hr' : r + 1 ≤ roundsMax p k
      · have : x (r+1) = m (r+1) / (k * parA p k) := by simp [x, hr']
        rw [this, le_div_iff₀ hka0]; exact h4
      · have : x (r+1) = U + 1 + |H'| * exp U := by simp [x, hr']
        rw [this]
        have h5 : H' * exp (m r / (k * parA p k)) ≤ |H'| * exp U :=
          mul_le_mul (le_abs_self _) (exp_le_exp.mpr h1) (exp_pos _).le (abs_nonneg _)
        linarith
    · have hxr : x r = U + 1 + |H'| * exp U := by simp [x, hr]
      rw [hxr] at h1
      have : 0 ≤ |H'| * exp U := by positivity
      linarith
  have hr₁' : r₁ ≤ R₁ := hr₁
  have hrm : r₁ ≤ roundsMax p k := by omega
  have hxr : x r₁ = m r₁ / (k * parA p k) := by simp [x, hrm]
  rw [hxr] at hUr
  change _ ≤ m (R₁ + 1)
  by_cases hm : m r₁ ≤ 2 * k * parA p k * parEll p k
  · have h1 := hstep r₁ hrm hm hU0.le le_rfl hUr
    have h2 : exp U = parEll p k^2 := by
      rw [hU, two_mul, exp_add, exp_log hl0]; ring
    rw [h2] at h1
    refine le_trans ?_ (h1.trans (hmono (by omega)))
    calc 2 * k * parA p k * parEll p k = 2 * parEll p k * (k * parA p k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hjump hka0.le
  · exact (not_le.mp hm).le.trans (hmono (by omega))

/-! ### Large-`p` numerics -/

theorem Regime.noise_L {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun p => noiseLevel α p * parL p (k p)) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [h.L_top.eventually_ge_atTop 0] with p hl
    exact mul_nonneg (noiseLevel_nonneg α p) hl
  · filter_upwards [h.L_top.eventually_gt_atTop 0, h.k_pos, eventually_ge_atTop 1] with p hL hk hp
    have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
    have h2 : parL p (k p) ≤ log p := by
      unfold parL
      exact log_le_log (by positivity) (div_le_self (by linarith) hkR)
    simp only [Function.comp]
    unfold noiseLevel
    rw [rpow_neg (by linarith), div_eq_inv_mul]
    gcongr

theorem escapeRounds_le_roundsMax {k : ℕ → ℕ} (h : Regime k) {H' : ℝ} (hH' : (exp 1)⁻¹ < H') :
    ∀ᶠ p in atTop, escapeRounds H' p (k p) ≤ roundsMax p (k p) := by
  obtain ⟨h0, h1⟩ := cascadeIncrement_pos hH'
  have hΔ : 0 < cascadeIncrement H' := h0.trans_le h1
  have hlog := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.ell_top
  filter_upwards [hlog.eventually (gt_mem_nhds (show 0 < cascadeIncrement H'/4 by positivity)),
    h.ell_top.eventually_ge_atTop 6] with p h2 h3
  have hl0 : 0 < parEll p (k p) := by linarith
  simp only [Function.comp, id] at h2
  rw [div_lt_iff₀ hl0] at h2
  have h4 : 2 * log (parEll p (k p)) / cascadeIncrement H' ≤ parEll p (k p) / 2 := by
    rw [div_le_iff₀ hΔ]; linarith
  have h5 : 0 ≤ 2 * log (parEll p (k p)) / cascadeIncrement H' := by
    have := log_nonneg (by linarith : 1 ≤ parEll p (k p)); positivity
  have h6 : ((escapeRounds H' p (k p) : ℕ) : ℝ) ≤ roundsMax p (k p) := by
    unfold escapeRounds roundsMax
    push_cast
    linarith [Nat.ceil_lt_add_one h5, Nat.le_ceil (parEll p (k p))]
  exact_mod_cast h6

/-- The cutoff pieces: `bρ ≤ b - 2√ℓ + 87` and `ρ ≤ 2`. -/
theorem gap_pieces {L ell a b K m f σ ρ : ℝ} (hL : 10000 ≤ L) (hK : 1 ≤ K) (hσ0 : 0 ≤ σ)
    (hσ : σ * L ≤ 1/4) (hbdef : b = √2 * √L) (hid : b * a * √ell = 2) (hell : 1 ≤ ell)
    (hm : 2 * K * a * ell ≤ m) (hf0 : 0 ≤ f) (hf : f ≤ K / L^3)
    (hρ : ρ ≤ 1 + (100/√L)/2 - m/(2*K) + √((1+100)*(f/K)) + 2*σ/√K) :
    b * ρ ≤ b - 2*√ell + 87 ∧ ρ ≤ 2 := by
  have hL0 : 0 < L := by linarith
  have hk0 : 0 < K := by linarith
  have hsL : 100 ≤ √L := le_sqrt_of_sq_le (by linarith)
  have hsL0 : 0 < √L := by linarith
  have hsLL : √L * √L = L := mul_self_sqrt hL0.le
  have hs2 : 0 < √(2:ℝ) := sqrt_pos.mpr two_pos
  have hs2' : √(2:ℝ) ≤ 3/2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb0 : 0 < b := by rw [hbdef]; positivity
  have hsl0 : 0 < √ell := sqrt_pos.mpr (by linarith)
  have hll : √ell * √ell = ell := mul_self_sqrt (by linarith)
  have p1 : b * ((100/√L)/2) ≤ 75 := by
    have e : √2 * √L * ((100/√L)/2) = 50*√2 := by field_simp; norm_num
    rw [hbdef, e]; linarith
  have ha0 : 0 < a := by
    by_contra hneg
    have h5 : b*a*√ell ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hb0.le (not_lt.mp hneg)) hsl0.le
    linarith
  have hm0 : 0 ≤ m/(2*K) := div_nonneg (le_trans (by positivity) hm) (by positivity)
  have p2 : 2*√ell ≤ b * (m/(2*K)) := by
    have h2 : a * ell ≤ m/(2*K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : 2*√ell = b * (a*ell) := by
      calc 2*√ell = (b*a*√ell)*√ell := by rw [hid]
        _ = b * (a * (√ell*√ell)) := by ring
        _ = _ := by rw [hll]
    rw [e]; exact mul_le_mul_of_nonneg_left h2 hb0.le
  have p3' : √((1+100)*(f/K)) ≤ 11/L := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : f/K ≤ 1/L^3 := by
      rw [div_le_iff₀ hk0]
      refine hf.trans (le_of_eq ?_); ring
    have h2 : 1/L^3 ≤ 1/L^2 := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0 ≤ 1/L^2 := by positivity
    have e : (11/L)^2 = 121*(1/L^2) := by ring
    rw [e]; linarith
  have hbL : b ≤ L := by
    rw [hbdef]
    calc √2 * √L ≤ √L * √L := mul_le_mul_of_nonneg_right (by linarith) hsL0.le
      _ = L := hsLL
  have p3 : b * √((1+100)*(f/K)) ≤ 11 := by
    have e : L * (11/L) = 11 := by field_simp
    exact (mul_le_mul hbL p3' (sqrt_nonneg _) hL0.le).trans e.le
  have hsK : 1 ≤ √K := one_le_sqrt.mpr hK
  have p4' : 2*σ/√K ≤ 2*σ := div_le_self (by positivity) hsK
  have p4 : b * (2*σ/√K) ≤ 1 := by
    refine (mul_le_mul hbL p4' (by positivity) hL0.le).trans ?_
    linarith
  constructor
  · have hbρ := mul_le_mul_of_nonneg_left hρ hb0.le
    have hexp : b * (1 + (100/√L)/2 - m/(2*K) + √((1+100)*(f/K)) + 2*σ/√K) =
        b + b*((100/√L)/2) - b*(m/(2*K)) + b*√((1+100)*(f/K)) + b*(2*σ/√K) := by ring
    rw [hexp] at hbρ
    linarith
  · have h1 : 100/√L ≤ 1 := (div_le_one hsL0).mpr hsL
    have h2 : 11/L ≤ 1/4 := by rw [div_le_iff₀ hL0]; linarith
    have h3 : σ ≤ 1/8 := by nlinarith
    linarith

/-- The signal level exceeds the cutoff by `√ℓ/2`. -/
theorem gap_numeric {L ell b c ρ μ : ℝ} (hL : 10000 ≤ L) (hbdef : b = √2 * √L) (hell : 1 ≤ ell)
    (hlb : ell/√L < 1/12) (hsl : 200 + 2*|c| ≤ √ell) (hμ : b - √(ell+c) ≤ μ)
    (h1 : b * ρ ≤ b - 2*√ell + 87) (h2 : ρ ≤ 2) : √ell/2 ≤ μ - (b + 6*ell/b)*ρ := by
  have hsL0 : 0 < √L := sqrt_pos.mpr (by linarith)
  have hs2 : 1 ≤ √(2:ℝ) := one_le_sqrt.mpr one_le_two
  have h3 : √L ≤ b := by rw [hbdef]; exact le_mul_of_one_le_left hsL0.le hs2
  have hb0 : 0 < b := by linarith
  have p5 : 6*ell/b*ρ ≤ 1 := by
    have h4 : ell < (1/12)*√L := by rwa [div_lt_iff₀ hsL0] at hlb
    have h5 : 6*ell/b*ρ ≤ 6*ell/b*2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : 6*ell/b*2 = 12*ell/b := by ring
    have h7 : 12*ell/b ≤ 1 := (div_le_one hb0).mpr (by linarith)
    linarith
  have hc : 0 ≤ |c| := abs_nonneg c
  have p6 : √(ell+c) ≤ √ell + |c| := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h4 : √ell^2 = ell := sq_sqrt (by linarith)
    have h5 : 2*√ell*|c| ≥ 2*200*|c| := by gcongr; linarith
    have h6 := le_abs_self c
    have h7 : (√ell + |c|)^2 = ell + 2*√ell*|c| + |c|^2 := by rw [add_sq, h4]
    rw [h7]; nlinarith [sq_nonneg |c|]
  have e : (b + 6*ell/b)*ρ = b*ρ + 6*ell/b*ρ := by ring
  rw [e]; linarith

/-- For all large `p`: the signal level exceeds the cutoff by `√ℓ/2` once `m ≥ 2kaℓ`. -/
theorem eventual_gap {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∀ᶠ p in atTop, ∀ ρ m f : ℝ, 2 * k p * parA p (k p) * parEll p (k p) ≤ m → 0 ≤ f →
      f ≤ k p / parL p (k p)^3 →
      ρ ≤ 1 + (100/√(parL p (k p)))/2 - m/(2*k p) + √((1+100)*(f/k p)) + 2*noiseLevel α p/√(k p : ℝ) →
      √(parEll p (k p))/2 ≤ parMu (sampleSize c p (k p)) (k p) - parT p (k p) * ρ := by
  have hlb : Tendsto (fun p => parEll p (k p) / √(parL p (k p))) atTop (𝓝 0) := by
    simpa using ell_pow_div_sqrtL h.L_top 1
  filter_upwards [h.k_pos, h.L_top.eventually_ge_atTop 10000, h.ell_top.eventually_ge_atTop 1,
    (sqrt_ell_tendsto h.L_top).eventually_ge_atTop (200 + 2*|c|),
    (h.noise_L hα).eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    hlb.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num)),
    (base_tendsto h.L_top c).eventually_gt_atTop 0]
    with p hk hL hl hsl hσ hlb hbase ρ m f hm hf0 hf hρ
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hbdef : parB p (k p) = √2 * √(parL p (k p)) := by unfold parB; rw [sqrt_mul two_pos.le]
  obtain ⟨h1, h2⟩ := gap_pieces hL hkR (noiseLevel_nonneg α p) hσ.le hbdef
    (parB_mul_parA (by linarith) (by linarith)) hl hm hf0 hf hρ
  exact gap_numeric hL hbdef hl hlb hsl (parMu_bounds hk hbase).1 h1 h2

/-- For all large `p` the interference is at most `200 √k = 2C√k`. -/
theorem eventual_interference {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∀ᶠ p in atTop, ∀ f : ℝ, 0 ≤ f → f ≤ k p / parL p (k p)^3 →
      parMu (sampleSize c p (k p)) (k p) * (gramDelta (sampleSize c p (k p)) (k p) (k p) * √(k p : ℝ) +
        gramDelta (sampleSize c p (k p)) (k p) p * √f +
        2*noiseLevel α p*√(1 + gramDelta (sampleSize c p (k p)) (k p) p)) ≤ 200*√(k p : ℝ) := by
  filter_upwards [h.k_pos, h.kpos_le, h.L_top.eventually_ge_atTop 10000,
    sampleSize_large h.L_top h.k_pos c,
    (h.noise_L hα).eventually (gt_mem_nhds (show (0:ℝ) < 1/88 by norm_num)),
    (mu_div_b h.L_top h.k_pos c).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    (parB_tendsto h.L_top).eventually_gt_atTop 0]
    with p hk hkp hL hn hσ hμb hb0 f hf0 hf
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k p := by linarith
  have hL0 : 0 < parL p (k p) := by linarith
  have hn0 : (0:ℝ) < sampleSize c p (k p) := lt_of_lt_of_le (by positivity) hn
  have hδ' := gramDelta_full_le hk hkp hn hL0
  have hδ0' := gramDelta_nonneg (sampleSize c p (k p)) (k p) p
  have hσ0 := noiseLevel_nonneg α p
  have hbdef : parB p (k p) = √2 * √(parL p (k p)) := by unfold parB; rw [sqrt_mul two_pos.le]
  have e1 : parMu (sampleSize c p (k p)) (k p) * gramDelta (sampleSize c p (k p)) (k p) (k p) = 100 := by
    have h1 : entropyScale (k p) (k p) = k p := by
      unfold entropyScale; rw [log_e_div hk hk]; ring
    unfold parMu gramDelta
    rw [h1, mul_comm, mul_assoc, ← sqrt_mul (by positivity)]
    rw [show (k p:ℝ)/sampleSize c p (k p) * (sampleSize c p (k p) / k p) = 1 by field_simp, sqrt_one, mul_one]
  have e2 : parMu (sampleSize c p (k p)) (k p) * gramDelta (sampleSize c p (k p)) (k p) p =
      100*√(parL p (k p) + 1) := by
    have hpR : (0:ℝ) < p := by exact_mod_cast (Nat.lt_of_lt_of_le hk hkp)
    have h1 : entropyScale p (k p) = k p * (parL p (k p) + 1) := by
      unfold entropyScale parL
      rw [log_e_div hk (Nat.lt_of_lt_of_le hk hkp), log_div hpR.ne' hk0.ne']; ring
    unfold parMu gramDelta
    rw [h1, mul_comm, mul_assoc, ← sqrt_mul (by positivity)]
    congr 2
    field_simp
  have hμ0 : 0 ≤ parMu (sampleSize c p (k p)) (k p) := sqrt_nonneg _
  have hsk : 1 ≤ √(k p : ℝ) := one_le_sqrt.mpr hkR
  have t2 : 100*√(parL p (k p) + 1) * √f ≤ 2*√(k p : ℝ) := by
    have h1 : √(parL p (k p) + 1) * √f ≤ √(k p : ℝ) * (1/50) := by
      rw [← sqrt_mul (by linarith), show (1/50:ℝ) = √((1/50)^2) by rw [sqrt_sq (by norm_num)],
        ← sqrt_mul hk0.le]
      refine sqrt_le_sqrt ?_
      calc (parL p (k p) + 1) * f ≤ (2*parL p (k p)) * (k p / parL p (k p)^3) :=
            mul_le_mul (by linarith) hf hf0 (by linarith)
        _ = k p * (2/parL p (k p)^2) := by field_simp
        _ ≤ k p * (1/50)^2 := by
            refine mul_le_mul_of_nonneg_left ?_ hk0.le
            rw [div_le_iff₀ (by positivity)]
            nlinarith
    linarith
  have t3 : parMu (sampleSize c p (k p)) (k p) *
      (2*noiseLevel α p*√(1 + gramDelta (sampleSize c p (k p)) (k p) p)) ≤ √(k p : ℝ) := by
    have h1 : √(1 + gramDelta (sampleSize c p (k p)) (k p) p) ≤ 11 :=
      sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have h2 : parMu (sampleSize c p (k p)) (k p) ≤ 2*parL p (k p) := by
      rw [div_lt_iff₀ hb0] at hμb
      have h3 : parB p (k p) ≤ parL p (k p) := by
        refine sqrt_le_iff.mpr ⟨hL0.le, ?_⟩
        nlinarith
      linarith
    calc _ ≤ (2*parL p (k p)) * (2*noiseLevel α p*11) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by positivity)
      _ = 44*(noiseLevel α p * parL p (k p)) := by ring
      _ ≤ 1 := by linarith
      _ ≤ _ := hsk
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
  linarith

/-- One round after the escape, at most `160000 k/ℓ` true coordinates are missing. -/
theorem eventual_bulk {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∀ᶠ p in atTop, ∀ S : Finset (Fin p), S.card = k p →
      ∀ ω ∈ GramEvent (n := sampleSize c p (k p)) (k p) (noiseLevel α p) S, ∀ r,
        ((activeSet (k p) S ω r \ S).card : ℝ) ≤ k p / parL p (k p)^3 →
        2 * k p * parA p (k p) * parEll p (k p) ≤ ((activeSet (k p) S ω r ∩ S).card : ℝ) →
        ((S \ activeSet (k p) S ω (r+1)).card : ℝ) ≤ 160000 * (k p / parEll p (k p)) := by
  have hlk := h.ell_pow_div_k 1
  filter_upwards [h.k_pos, h.kpos_le, h.L_top.eventually_ge_atTop 40000, h.ell_top.eventually_ge_atTop 1,
    sampleSize_large h.L_top h.k_pos c, eventual_gap h hα c, eventual_interference h hα c,
    eventually_ge_atTop 1, hlk.eventually (gt_mem_nhds one_pos)]
    with p hk hkp hL hl hn hgap hint hp hlk S hS ω hω r hF hB
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k p := by linarith
  have hL0 : 0 < parL p (k p) := by linarith
  have hl0 : 0 < parEll p (k p) := by linarith
  have hn0 : (0:ℝ) < sampleSize c p (k p) := lt_of_lt_of_le (by positivity) hn
  have hn0' : 0 < sampleSize c p (k p) := by exact_mod_cast hn0
  have hsL : 200 ≤ √(parL p (k p)) := le_sqrt_of_sq_le (by linarith)
  have hsL0 : 0 < √(parL p (k p)) := by linarith
  have hδ := gramDelta_self_le hk hL0 hn
  have hδ2 : 100/√(parL p (k p)) ≤ 1/2 := by rw [div_le_iff₀ hsL0]; linarith
  have hδ' := gramDelta_full_le hk hkp hn hL0
  have hσ0 := noiseLevel_nonneg α p
  have hσ1 := noiseLevel_le_one hα hp
  -- `ℓ ≤ L` and `k/L³ ≤ k/ℓ`
  have hlL : parEll p (k p) ≤ parL p (k p) := (log_le_sub_one_of_pos hL0).trans (by linarith)
  have hL3 : parL p (k p) ≤ parL p (k p)^3 := le_self_pow₀ (by linarith) three_ne_zero
  have hFl : ((activeSet (k p) S ω r \ S).card : ℝ) ≤ k p / parEll p (k p) :=
    hF.trans (div_le_div_of_nonneg_left hk0.le hl0 (hlL.trans hL3))
  have hFk : (activeSet (k p) S ω r \ S).card ≤ k p := by
    have : ((activeSet (k p) S ω r \ S).card : ℝ) ≤ k p := hFl.trans (div_le_self hk0.le hl)
    exact_mod_cast this
  have hFB : (activeSet (k p) S ω r \ S).card ≤ (activeSet (k p) S ω r ∩ S).card := by
    have h1 : 1/parL p (k p)^3 ≤ parA p (k p) * parEll p (k p) := by
      have hsl : 1 ≤ √(parEll p (k p)) := one_le_sqrt.mpr hl
      have hs2 : 1 ≤ √(2:ℝ) := one_le_sqrt.mpr one_le_two
      have e : parA p (k p) * parEll p (k p) = √2*√(parEll p (k p))/√(parL p (k p)) := by
        unfold parA
        rw [sqrt_div two_pos.le, sqrt_mul hL0.le]
        have h2 : 0 < √(parEll p (k p)) := by linarith
        field_simp
        rw [sq_sqrt hl0.le]
      rw [e]
      refine div_le_div₀ (by positivity) (by nlinarith) hsL0 ?_
      refine le_trans ?_ hL3
      nlinarith [mul_self_sqrt hL0.le]
    have h2 : ((activeSet (k p) S ω r \ S).card : ℝ) ≤ ((activeSet (k p) S ω r ∩ S).card : ℝ) := by
      refine hF.trans (le_trans ?_ hB)
      calc (k p:ℝ)/parL p (k p)^3 = k p * (1/parL p (k p)^3) := by ring
        _ ≤ k p * (parA p (k p) * parEll p (k p)) := mul_le_mul_of_nonneg_left h1 hk0.le
        _ ≤ 2 * (k p * (parA p (k p) * parEll p (k p))) := by
            have : 0 ≤ k p * (parA p (k p) * parEll p (k p)) := by unfold parA; positivity
            linarith
        _ = _ := by ring
    exact_mod_cast h2
  by_cases hr : screeningResidual ω.1 (observation S ω) (activeSet (k p) S ω r) = 0
  · -- the screen has already halted with a zero residual
    have h1 := zero_residual_missed hk hn0' hσ0 hσ1 hS hω (hδ.trans hδ2) hδ' hFk hr
    have h2 : ((S \ activeSet (k p) S ω (r+1)).card : ℝ) ≤ ((S \ activeSet (k p) S ω r).card : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff (Subset.refl S) (activeSet_mono _ _ _ (Nat.le_succ r)))
    have h3 : 1 ≤ k p / parEll p (k p) := by
      rw [pow_one, div_lt_one hk0] at hlk
      exact (one_le_div hl0).mpr hlk.le
    linarith
  · have hup := residual_upper hk hn0' (by positivity : 0 ≤ 100/√(parL p (k p))) hS hω hδ hδ' hFk
    have hg := hgap _ _ _ hB (Nat.cast_nonneg _) hF hup
    have hb := bulk_capture hk hn0' hσ0 (by positivity) hS hω hFB hr hg (hint _ (Nat.cast_nonneg _) hF)
    refine hb.trans (le_of_eq ?_)
    rw [div_pow, mul_pow, div_pow, sq_sqrt hk0.le, sq_sqrt hl0.le]
    field_simp
    norm_num

/-- The false-selection budget as a sequence statement. -/
theorem falseSelections_whp {k n : ℕ → ℕ} (hk : ∀ᶠ p in atTop, 1 ≤ k p)
    (hs : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0)) (σ : ℕ → ℝ) :
    Whp k n σ (fun p S => {ω | ((falseSelections (k p) S ω).card : ℝ) ≤ k p / parL p (k p)^3}) := by
  have hL := parL_tendsto hs hk
  have hlim : Tendsto (fun p => (roundsMax p (k p) : ℝ) / parL p (k p)^3) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p => 2/parL p (k p)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hL.eventually_ge_atTop 0] with p h0; positivity
    · filter_upwards [hL.eventually_ge_atTop 3] with p h3
      have hL0 : 0 < parL p (k p) := by linarith
      have hl0 : 0 ≤ parEll p (k p) := log_nonneg (by linarith)
      have h4 : (roundsMax p (k p) : ℝ) ≤ parL p (k p) := by
        have h5 := (Nat.ceil_lt_add_one hl0).le
        have h6 : parEll p (k p) ≤ parL p (k p) - 1 := log_le_sub_one_of_pos hL0
        unfold roundsMax; linarith
      rw [div_le_div_iff₀ (by positivity) hL0]
      nlinarith [pow_pos hL0 2, pow_pos hL0 3]
  refine Whp.of_bound hlim ?_
  filter_upwards [hk, hL.eventually_gt_atTop 1] with p hk1 hL1 S hS
  have h1 := false_selection_budget (n := n p) (σ p) hk1 hS hL1
  have hm : MeasurableSet {ω : Sample (n p) p | ((falseSelections (k p) S ω).card : ℝ) ≤ k p / parL p (k p)^3} :=
    measurableSet_le (measurable_card_falseSelections (k p) S) measurable_const
  rw [measureReal_compl hm, probReal_univ]
  linarith

/-- Theorem 1, round bound: for every `H' ∈ (1/e, H(c))`, with probability `1 - o(1)` the support error
`|A_r △ S|` is at most `160001 k/ℓ` from round `R_esc(H') = ⌈2 ln ℓ/Δ(H')⌉ + 2 ≤ R_max` until the end of
the screening stage. -/
theorem screening_rounds {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) {c H' : ℝ}
    (hH' : (exp 1)⁻¹ < H') (hHc : H' < cascadeParameter c) :
    Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | escapeRounds H' p (k p) ≤ roundsMax p (k p) ∧
        ∀ r, escapeRounds H' p (k p) ≤ r → r ≤ roundsMax p (k p) →
          ((symmDiff (activeSet (k p) S ω r) S).card : ℝ) ≤ 160001 * (k p / parEll p (k p))}) := by
  -- the constants `η = ε = s`
  obtain ⟨s, hs0, hs4, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1/4 ∧
      H' ≤ (1-s) * cascadeParameter c * exp (-(2*s)) - s := by
    have hcont : Continuous fun s : ℝ => (1-s) * cascadeParameter c * exp (-(2*s)) - s := by fun_prop
    have h1 := (hcont.tendsto 0).eventually (lt_mem_nhds (a := H') (by simpa using hHc))
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1/4 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with s hs using hs
    obtain ⟨s, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
    exact ⟨s, h4.1, h4.2, h3.le⟩
  have hH0 : 0 < H' := (inv_pos.mpr (exp_pos _)).trans hH'
  have hlb : Tendsto (fun p => parEll p (k p) / √(parL p (k p))) atTop (𝓝 0) := by
    simpa using ell_pow_div_sqrtL h.L_top 1
  refine (((((gram_whp h α c).inter (tail_count_uniform h hα c hs0)).inter
    (residual_shrinkage h hα c hs0)).inter (score_drift h α c hs0 hs0 (by linarith))).inter
    (falseSelections_whp h.k_pos h.small (noiseLevel α))).mono ?_
  filter_upwards [h.k_pos, h.L_top.eventually_ge_atTop 3, h.ell_top.eventually_ge_atTop 2,
    h.ell_top.eventually_ge_atTop (2/H'), h.large.eventually_ge_atTop 1,
    sampleSize_large h.L_top h.k_pos c, escapeRounds_le_roundsMax h hH', eventual_bulk h hα c,
    hlb.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with p hk hL hl hlH hka hn hR hbulk hlb S hS ω hω
  obtain ⟨⟨⟨⟨hG, hN⟩, hcut⟩, hdr⟩, hF⟩ := hω
  refine ⟨hR, fun r hr1 hr2 => ?_⟩
  have hk0 : (0:ℝ) < k p := by exact_mod_cast hk
  have hL0 : 0 < parL p (k p) := by linarith
  have hl0 : 0 < parEll p (k p) := by linarith
  have hn0 : (0:ℝ) < sampleSize c p (k p) := lt_of_lt_of_le (by positivity) hn
  have hsL0 : 0 < √(parL p (k p)) := sqrt_pos.mpr hL0
  have hFr : ∀ r ≤ roundsMax p (k p), ((activeSet (k p) S ω r \ S).card : ℝ) ≤ k p / parL p (k p)^3 := by
    intro r hr
    refine le_trans ?_ hF
    exact_mod_cast card_le_card (sdiff_subset_sdiff (activeSet_mono (k p) S ω hr) (Subset.refl S))
  have hb : 2 * parEll p (k p) + 2 < parB p (k p) * √(parEll p (k p)) := by
    rw [div_lt_iff₀ hsL0] at hlb
    have h1 : √(parL p (k p)) ≤ parB p (k p) := sqrt_le_sqrt (by linarith)
    have h2 : 1 ≤ √(parEll p (k p)) := one_le_sqrt.mpr (by linarith)
    calc 2 * parEll p (k p) + 2 < √(parL p (k p)) := by linarith
      _ ≤ parB p (k p) := h1
      _ ≤ _ := le_mul_of_one_le_right (sqrt_nonneg _) h2
  have hjump : 2 * parEll p (k p) ≤ H' * parEll p (k p)^2 := by
    rw [div_le_iff₀ hH0] at hlH
    nlinarith
  have hreach := cascade_reaches hk (by exact_mod_cast hn0) hl hka hs0 (by linarith) hs0 hH' hs hb hjump hN
    hcut hdr hFr hR
  -- apply bulk capture at round `r - 1`
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by unfold escapeRounds at hr1; omega⟩
  have hq : ⌈2 * log (parEll p (k p)) / cascadeIncrement H'⌉₊ + 1 ≤ q := by
    unfold escapeRounds at hr1; omega
  have hBq : 2 * k p * parA p (k p) * parEll p (k p) ≤ ((activeSet (k p) S ω q ∩ S).card : ℝ) := by
    refine hreach.trans ?_
    exact_mod_cast card_le_card (inter_subset_inter_right (activeSet_mono (k p) S ω hq))
  have hmiss := hbulk S hS ω hG q (hFr q (by omega)) hBq
  have hfalse : ((activeSet (k p) S ω (q+1) \ S).card : ℝ) ≤ k p / parEll p (k p) := by
    refine (hFr (q+1) hr2).trans (div_le_div_of_nonneg_left hk0.le hl0 ?_)
    exact ((log_le_sub_one_of_pos hL0).trans (by linarith)).trans
      (le_self_pow₀ (by linarith : 1 ≤ parL p (k p)) three_ne_zero)
  have hcard : ((symmDiff (activeSet (k p) S ω (q+1)) S).card : ℝ) ≤
      ((activeSet (k p) S ω (q+1) \ S).card : ℝ) + ((S \ activeSet (k p) S ω (q+1)).card : ℝ) := by
    have h1 : symmDiff (activeSet (k p) S ω (q+1)) S =
        (activeSet (k p) S ω (q+1) \ S) ∪ (S \ activeSet (k p) S ω (q+1)) := rfl
    rw [h1]
    exact_mod_cast card_union_le _ _
  linarith

theorem errorSet_indicator (A S : Finset (Fin p)) : errorSet S (regressionIndicator A) = symmDiff A S := by
  ext j
  rw [mem_errorSet, Finset.mem_symmDiff]
  unfold regressionIndicator
  by_cases h1 : j ∈ A <;> by_cases h2 : j ∈ S <;> simp [h1, h2]

/-- Theorem 1, recovery: if `k = o(p)`, `ka → ∞`, `σ = p^{-α}` and
`n = ⌈k(√(2L) - √(ℓ+c))²⌉` with `c < c_* = 2 - ln(4π)`, then Algorithm 1 outputs `β` with probability
`1 - o(1)`, uniformly over the supports. -/
theorem achievability {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) {c : ℝ}
    (hc : c < criticalConstant) :
    Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | algorithmOne (k p) ω.1 (observation S ω) = regressionIndicator S}) := by
  obtain ⟨H', hH', hHc⟩ := exists_between ((cascadeParameter_supercritical c).mpr hc)
  refine ((screening_rounds h hα hH' hHc).inter (gram_whp h α c)).mono ?_
  have hd : Tendsto (fun p => 160001 * (k p / parEll p (k p)) / k p) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p => 160001/parEll p (k p)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h.ell_top
    refine h1.congr' ?_
    filter_upwards [h.k_pos] with p hk
    have hk0 : (0:ℝ) < k p := by exact_mod_cast hk
    field_simp
  filter_upwards [cleanup_recovery hα h.k_top h.small (sampleSize_large h.L_top h.k_pos c) hd]
    with p hclean S hS ω hω
  refine hclean S hS ω hω.2 _ (isBinary_indicator _) ?_
  rw [errorSet_indicator]
  exact hω.1.2 (roundsMax p (k p)) hω.1.1 le_rfl

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
