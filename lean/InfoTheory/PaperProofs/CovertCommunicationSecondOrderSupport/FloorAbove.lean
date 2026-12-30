import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AdaptiveRegimes
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingMaximum

/-! Theorem 4(2): Keyless super-dispersion above the detection floor for total variation
and both randomized and deterministic missed detection:
  `log M* = D A √n + (D c Φ(t_* - s_*)) / (2 √(A χ) a φ(t_* - s_*)) * n^(1/4) log n + O(n^(1/4))`. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

private lemma rpow_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma sqrt_sqrt_eq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private lemma log_div_rpow_quarter_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → Real.log x ≤ C * x ^ (1 / 4 : ℝ) := by
  refine ⟨4, by norm_num, fun x hx => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ))
  rw [Real.log_rpow hx0] at h1
  linarith

private lemma log_sq_div_sqrt_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ 2 / Real.sqrt x ≤ C / x ^ (1 / 4 : ℝ) := by
  refine ⟨64, by norm_num, fun x hx => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 8 : ℝ))
  rw [Real.log_rpow hx0] at h1
  have hlog : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
  have hsq : (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
    have hnn : 0 ≤ Real.log x := Real.log_nonneg hx
    have h2 := pow_le_pow_left₀ hnn hlog 2
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 8 : ℝ)), ← Real.rpow_mul hx0.le] at h2
    norm_num at h2
    exact h2
  have hden : Real.sqrt x = (x ^ (1 / 4 : ℝ)) * (x ^ (1 / 4 : ℝ)) := by
    rw [← sq, rpow_quarter_sq hx0.le]
  rw [hden, div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hx0 _))
    (Real.rpow_pos_of_pos hx0 _)]
  nlinarith [Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ)]

private lemma tendsto_log_sq_div_rpow_quarter :
    Tendsto (fun n : ℕ => (Real.log n) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have hsq := h.mul h
  rw [mul_zero] at hsq
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [Function.comp_apply]
  rw [div_mul_div_comm, ← sq, ← Real.rpow_add hn0]
  norm_num

/-- Expansion of `log x / √x` near `x = A √n`: if `|x - A √n| ≤ K n^(1/4) log n` and
`x ∈ [A √n / 2, 2 A √n]`, then `|log x / √x - log n / (2 √A n^(1/4))| ≤ C / n^(1/4)`. -/
private lemma log_div_sqrt_near {A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      A / 2 * Real.sqrt n ≤ x → x ≤ 2 * A * Real.sqrt n →
      |x - A * Real.sqrt n| ≤ K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n →
      |Real.log x / Real.sqrt x - Real.log n / (2 * Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
        C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C2, hC2, hlog2⟩ := log_sq_div_sqrt_le
  let C := (|Real.log A| + Real.log 2 + 1) / Real.sqrt (A / 2) +
    (1 / (2 * Real.sqrt (A / 2) * A)) * K * C2 + 1
  refine ⟨C, by unfold C; positivity, ?_⟩
  have hsq_tend : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hsq_tend.eventually (eventually_ge_atTop (2 / A))] with n hn hnsq
  intro x hxlo hxhi hdiff
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hq_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hx1 : 1 ≤ x := by
    have : 1 ≤ A / 2 * Real.sqrt n := by
      have := (div_le_iff₀ hA).mp hnsq
      linarith
    linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hAsq_pos : 0 < A * Real.sqrt n := mul_pos hA (Real.sqrt_pos.mpr hn0)
  have hsqrt_Asq : Real.sqrt (A * Real.sqrt n) = Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul hA.le, sqrt_sqrt_eq_rpow_quarter hn0.le]
  have hsqrt_x_lo : Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
    rw [← sqrt_sqrt_eq_rpow_quarter hn0.le, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hxlo
  have hlog_x : Real.log x = Real.log n / 2 + Real.log A + Real.log (x / (A * Real.sqrt n)) := by
    rw [Real.log_div hx0.ne' hAsq_pos.ne', Real.log_mul hA.ne' (Real.sqrt_pos.mpr hn0).ne',
      Real.log_sqrt hn0.le]
    ring
  have hlog_ratio : |Real.log (x / (A * Real.sqrt n))| ≤ Real.log 2 := by
    have hlo : (1 / 2 : ℝ) ≤ x / (A * Real.sqrt n) := by
      rw [div_le_div_iff₀ two_pos hAsq_pos]; linarith
    have hhi : x / (A * Real.sqrt n) ≤ 2 := (div_le_iff₀ hAsq_pos).mpr (by linarith)
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by norm_num) hlo
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at this
      linarith
    · exact Real.log_le_log (div_pos hx0 hAsq_pos) hhi
  have hsplit : Real.log x / Real.sqrt x - Real.log n / (2 * Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ)) =
      (Real.log A + Real.log (x / (A * Real.sqrt n))) / Real.sqrt x +
      (Real.log n / 2) * (1 / Real.sqrt x - 1 / Real.sqrt (A * Real.sqrt n)) := by
    rw [hlog_x, hsqrt_Asq]
    field_simp [(Real.sqrt_pos.mpr hx0).ne', (Real.sqrt_pos.mpr hA).ne', hq_pos.ne']
    ring
  rw [hsplit]
  have hpart1 : |(Real.log A + Real.log (x / (A * Real.sqrt n))) / Real.sqrt x| ≤
      ((|Real.log A| + Real.log 2) / Real.sqrt (A / 2)) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hx0)]
    have hnum : |Real.log A + Real.log (x / (A * Real.sqrt n))| ≤ |Real.log A| + Real.log 2 :=
      (abs_add_le _ _).trans (add_le_add le_rfl hlog_ratio)
    calc
      _ ≤ (|Real.log A| + Real.log 2) / (Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        div_le_div₀ (by positivity) hnum (mul_pos (Real.sqrt_pos.mpr (half_pos hA)) hq_pos) hsqrt_x_lo
      _ = ((|Real.log A| + Real.log 2) / Real.sqrt (A / 2)) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hpart2 : |(Real.log n / 2) * (1 / Real.sqrt x - 1 / Real.sqrt (A * Real.sqrt n))| ≤
      ((1 / (2 * Real.sqrt (A / 2) * A)) * K * C2) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hinv_diff : 1 / Real.sqrt x - 1 / Real.sqrt (A * Real.sqrt n) =
        (A * Real.sqrt n - x) /
          (Real.sqrt x * Real.sqrt (A * Real.sqrt n) * (Real.sqrt (A * Real.sqrt n) + Real.sqrt x)) := by
      have hne1 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      have hne2 : Real.sqrt (A * Real.sqrt n) ≠ 0 := (Real.sqrt_pos.mpr hAsq_pos).ne'
      have hne3 : Real.sqrt (A * Real.sqrt n) + Real.sqrt x ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      have hsq1 : (Real.sqrt (A * Real.sqrt n)) ^ 2 = A * Real.sqrt n := Real.sq_sqrt hAsq_pos.le
      have hsq2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
      nlinarith
    have hden_lo : Real.sqrt (A / 2) * A * (n : ℝ) ^ (3 / 4 : ℝ) ≤
        Real.sqrt x * Real.sqrt (A * Real.sqrt n) * (Real.sqrt (A * Real.sqrt n) + Real.sqrt x) := by
      have h1 : Real.sqrt (A * Real.sqrt n) ≤ Real.sqrt (A * Real.sqrt n) + Real.sqrt x :=
        le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (A * Real.sqrt n) * Real.sqrt (A * Real.sqrt n) = A * Real.sqrt n :=
        Real.mul_self_sqrt hAsq_pos.le
      have h3 : (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n = (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; norm_num
      calc
        Real.sqrt (A / 2) * A * (n : ℝ) ^ (3 / 4 : ℝ)
            = (Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) * (A * Real.sqrt n) := by rw [← h3]; ring
        _ = (Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) *
              (Real.sqrt (A * Real.sqrt n) * Real.sqrt (A * Real.sqrt n)) := by rw [h2]
        _ ≤ Real.sqrt x * (Real.sqrt (A * Real.sqrt n) * (Real.sqrt (A * Real.sqrt n) + Real.sqrt x)) :=
              mul_le_mul hsqrt_x_lo (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
                (by positivity) (Real.sqrt_nonneg _)
        _ = Real.sqrt x * Real.sqrt (A * Real.sqrt n) * (Real.sqrt (A * Real.sqrt n) + Real.sqrt x) := by ring
    rw [hinv_diff, abs_mul, abs_div, abs_div, abs_of_nonneg hlogn_nn, abs_of_pos two_pos,
      abs_of_pos (by positivity : 0 < Real.sqrt x * Real.sqrt (A * Real.sqrt n) * (Real.sqrt (A * Real.sqrt n) + Real.sqrt x)),
      abs_sub_comm]
    have hq3 : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) = 1 / Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, div_eq_div_iff (Real.rpow_pos_of_pos hn0 _).ne' (Real.rpow_pos_of_pos hn0 _).ne',
        one_mul, ← Real.rpow_add hn0]
      norm_num
    calc
      (Real.log n / 2) * (|x - A * Real.sqrt n| /
          (Real.sqrt x * Real.sqrt (A * Real.sqrt n) * (Real.sqrt (A * Real.sqrt n) + Real.sqrt x)))
          ≤ (Real.log n / 2) * ((K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n) /
              (Real.sqrt (A / 2) * A * (n : ℝ) ^ (3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hdiff (by positivity) hden_lo) (div_nonneg hlogn_nn zero_le_two)
      _ = (1 / (2 * Real.sqrt (A / 2) * A)) * K * ((Real.log n) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ))) := by ring
      _ = (1 / (2 * Real.sqrt (A / 2) * A)) * K * ((Real.log n) ^ 2 / Real.sqrt n) := by rw [hq3]; ring
      _ ≤ (1 / (2 * Real.sqrt (A / 2) * A)) * K * (C2 / (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlog2 n hn1) (by positivity)
      _ = ((1 / (2 * Real.sqrt (A / 2) * A)) * K * C2) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  have htri := (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  refine htri.trans ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hq_pos.le
  unfold C
  have h1 : (|Real.log A| + Real.log 2) / Real.sqrt (A / 2) ≤ (|Real.log A| + Real.log 2 + 1) / Real.sqrt (A / 2) :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  linarith

/-- Perturbation bound `|binaryRate D V ε x - D * x| ≤ C * n^(1/4)` for `x ∈ [1, B √n]`. -/
private lemma binaryRate_sub_linear_le {D V ε B : ℝ} (hV : 0 < V) (hB : 0 < B) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x → x ≤ B * Real.sqrt n →
      |binaryRate D V ε x - D * x| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  let b := Real.sqrt V * gaussQinv (1 - ε)
  obtain ⟨Clog, hClog, hlog⟩ := log_div_rpow_quarter_le
  let C := |b| * Real.sqrt B + (|Real.log B| + Clog) + 1
  refine ⟨C, by unfold C; positivity, fun n hn x hx1 hxB => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hq_ge1 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  rw [binaryRate, ite_eq_left hV]
  have heq : D * x + Real.sqrt V * gaussQinv (1 - ε) * Real.sqrt x + 1 / 2 * Real.log x - D * x =
      b * Real.sqrt x + 1 / 2 * Real.log x := by unfold b; ring
  rw [heq]
  have h1 : |b * Real.sqrt x| ≤ |b| * Real.sqrt B * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt x ≤ Real.sqrt B * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← sqrt_sqrt_eq_rpow_quarter hn0.le, ← Real.sqrt_mul hB.le]
      exact Real.sqrt_le_sqrt hxB
    calc
      |b| * Real.sqrt x ≤ |b| * (Real.sqrt B * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg b)
      _ = |b| * Real.sqrt B * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  have h2 : |1 / 2 * Real.log x| ≤ (|Real.log B| + Clog) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (Real.log_nonneg hx1)]
    have hlogx : Real.log x ≤ Real.log B + Real.log n / 2 := by
      have := Real.log_le_log (zero_lt_one.trans_le hx1) hxB
      rwa [Real.log_mul hB.ne' (Real.sqrt_pos.mpr hn0).ne', Real.log_sqrt hn0.le] at this
    have hlogn := hlog n hn1
    have hlogB : Real.log B ≤ |Real.log B| * (n : ℝ) ^ (1 / 4 : ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hq_ge1)
    have hnn1 : 0 ≤ |Real.log B| * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hnn2 : 0 ≤ Clog * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hdist : (|Real.log B| + Clog) * (n : ℝ) ^ (1 / 4 : ℝ) =
        |Real.log B| * (n : ℝ) ^ (1 / 4 : ℝ) + Clog * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
    linarith only [hlogx, hlogn, hlogB, hnn1, hnn2, hdist]
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  unfold C
  have hring : (|b| * Real.sqrt B + (|Real.log B| + Clog) + 1) * (n : ℝ) ^ (1 / 4 : ℝ) =
      |b| * Real.sqrt B * (n : ℝ) ^ (1 / 4 : ℝ) + (|Real.log B| + Clog) * (n : ℝ) ^ (1 / 4 : ℝ) +
      (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  linarith [htri, hq_ge1, hring]

private lemma floorSelf_ge_a {b W x : ℝ} (hW : 0 < W) (hx : 1 ≤ x) :
    stdNormalCDF (b / Real.sqrt W) ≤ floorSelf b W x := by
  unfold floorSelf
  have hmono : Monotone stdNormalCDF := monotone_of_deriv_nonneg
    (fun u => (hasDerivAt_stdNormalCDF u).differentiableAt)
    (fun u => by rw [(hasDerivAt_stdNormalCDF u).deriv]; exact (stdNormalPDF_pos u).le)
  exact hmono (div_le_div_of_nonneg_right
    (by linarith [div_nonneg (Real.log_nonneg hx) (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x)])
    (Real.sqrt_nonneg W))

set_option maxHeartbeats 1600000 in
/-- Abstract achievability parameter selection for both TV and MD above the floor. -/
private lemma superdispersion_ach_step
    {H : ℝ → ℝ → ℝ} {b W χ s_star δ Hs Hr ρtay Ltay Cach : ℝ}
    (hW : 0 < W) (hχ : 0 < χ) (hs : 0 < s_star) (hHs : 0 < Hs) (hHr : Hr < 0)
    (hρtay : 0 < ρtay) (hLtay : 0 < Ltay) (hCach : 0 < Cach)
    (htay : ∀ {s r : ℝ}, |s - s_star| ≤ ρtay → |r - stdNormalCDF (b / Real.sqrt W)| ≤ ρtay →
      |H s r - (δ + Hs * (s - s_star) + Hr * (r - stdNormalCDF (b / Real.sqrt W)))| ≤
        Ltay * ((s - s_star) ^ 2 + (r - stdNormalCDF (b / Real.sqrt W)) ^ 2))
    (W₀ : ℕ) :
    let a := stdNormalCDF (b / Real.sqrt W)
    let c := stdNormalPDF (b / Real.sqrt W) / (2 * Real.sqrt W)
    let A := s_star / Real.sqrt χ
    let β := (-Hr * c) / (2 * Real.sqrt (A * χ) * Hs)
    ∃ Klo > 0, ∀ᶠ n : ℕ in atTop,
      let w := ⌊A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - Klo * (n : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
      W₀ ≤ w ∧ 1 ≤ w ∧ s_star / 2 ≤ s ∧ s ≤ 2 * s_star ∧
      (w : ℝ) ≤ 2 * A * Real.sqrt n ∧
      A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ w ∧
      H s (floorSelf b W w) + Cach / Real.sqrt w ≤ δ := by
  intro a c A β
  have ha0 : 0 < a := (multiTesting_range _).1
  have hc0 : 0 < c := div_pos (stdNormalPDF_pos _) (by positivity)
  have hA : 0 < A := div_pos hs (Real.sqrt_pos.mpr hχ)
  have hHr_pos : 0 < -Hr := neg_pos.mpr hHr
  have hβ : 0 < β := div_pos (mul_pos hHr_pos hc0) (by positivity)
  have hcancel : Hs * (β * Real.sqrt χ) + Hr * (c / (2 * Real.sqrt A)) = 0 := by
    have hsqrt_prod : Real.sqrt (A * χ) = Real.sqrt A * Real.sqrt χ := Real.sqrt_mul hA.le χ
    unfold β; rw [hsqrt_prod]
    field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hχ).ne', hHs.ne']
    ring
  obtain ⟨Clog, hClog, hlog_near⟩ := log_div_sqrt_near hA (by positivity : 0 ≤ β + 1)
  let Klo := ((-Hr) * c * Clog + Cach / Real.sqrt (A / 2) + 2) / (Hs * Real.sqrt χ) + 1
  have hKlo : 0 < Klo := by unfold Klo; positivity
  refine ⟨Klo, hKlo, ?_⟩
  have hlog_over_q : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hsq_tend : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_tend : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let M_r := 2 * c / Real.sqrt (A / 2) + 1
  have hMr_pos : 0 < M_r := by unfold M_r; positivity
  let Cquad := Ltay * (((β + 1) * Real.sqrt χ) ^ 2 + M_r ^ 2) + (-Hr) * (2 / (W * A)) + 1
  have hCquad : 0 < Cquad := by unfold Cquad; positivity
  filter_upwards [eventually_ge_atTop 2, hlog_near,
    hlog_over_q.eventually (eventually_le_nhds (by positivity :
      (0 : ℝ) < min (A / (4 * (β + 1))) (min (W * A / 2) (ρtay / ((β + 1) * Real.sqrt χ + M_r))))),
    hlog_tend.eventually (eventually_ge_atTop (Klo / β + |Real.log (2 * A)| + 1)),
    hsq_tend.eventually (eventually_ge_atTop ((2 * (W₀ : ℝ) + 4) / A)),
    tendsto_log_sq_div_rpow_quarter.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < 1 / Cquad))]
    with n hn hlog_n hsmall hlog_big hsq_big hquad
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hq_ge1 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num)
  have hden_n : Real.sqrt n = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← sq, rpow_quarter_sq hn0.le]
  let x := A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - Klo * (n : ℝ) ^ (1 / 4 : ℝ)
  let w := ⌊x⌋₊
  let s := (w : ℝ) * Real.sqrt χ / Real.sqrt n
  have hβlog : Klo ≤ β * Real.log n := by
    have h1 : Klo / β ≤ Real.log n := by linarith [abs_nonneg (Real.log (2 * A))]
    have := (div_le_iff₀ hβ).mp h1
    linarith
  have hdiff_x : |x - A * Real.sqrt n| ≤ β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
    rw [show x - A * Real.sqrt n = (β * Real.log n - Klo) * (n : ℝ) ^ (1 / 4 : ℝ) by unfold x; ring]
    rw [abs_mul, abs_of_pos hq_pos]
    have h1 : |β * Real.log n - Klo| ≤ β * Real.log n := by
      rw [abs_le]; constructor <;> linarith [hβlog, hKlo]
    nlinarith [h1, hq_pos]
  have hshift_small : (β + 1) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n ≤ A / 4 * Real.sqrt n := by
    have h1 : Real.log n ≤ (A / (4 * (β + 1))) * (n : ℝ) ^ (1 / 4 : ℝ) :=
      (div_le_iff₀ hq_pos).mp (hsmall.trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (β + 1) * (n : ℝ) ^ (1 / 4 : ℝ) by positivity)
    rw [hden_n]
    have heq : (β + 1) * (n : ℝ) ^ (1 / 4 : ℝ) * (A / (4 * (β + 1)) * (n : ℝ) ^ (1 / 4 : ℝ)) =
        A / 4 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
      field_simp [(show 0 < β + 1 by positivity).ne']
    linarith
  have hβ_le_β1 : β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n ≤ (β + 1) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
    have : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := mul_nonneg hq_pos.le (Real.log_nonneg (Nat.one_le_cast.mpr hn1))
    linarith
  have hAsq_big : 2 * (W₀ : ℝ) + 4 ≤ A * Real.sqrt n := by linarith [(div_le_iff₀ hA).mp hsq_big]
  have hx_ge : A / 2 * Real.sqrt n + 1 ≤ x := by linarith [(abs_le.mp hdiff_x).1, hβ_le_β1, hshift_small, hAsq_big]
  have hx_pos : 0 < x := by linarith [mul_pos (half_pos hA) (Real.sqrt_pos.mpr hn0)]
  have hw_le_x : (w : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_w1 : x < (w : ℝ) + 1 := Nat.lt_floor_add_one x
  have hw_ge : A / 2 * Real.sqrt n ≤ (w : ℝ) := by linarith
  have hw_le : (w : ℝ) ≤ 2 * A * Real.sqrt n := by
    linarith [(abs_le.mp hdiff_x).2, hβ_le_β1, hshift_small, mul_pos hA (Real.sqrt_pos.mpr hn0)]
  have hw_W0 : W₀ ≤ w := by exact_mod_cast (show (W₀ : ℝ) ≤ (w : ℝ) by linarith)
  have hw1 : 1 ≤ w := by exact_mod_cast (show (1 : ℝ) ≤ (w : ℝ) by linarith)
  have hw_ge_x1 : A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ w := by
    unfold x at hx_lt_w1; linarith
  have hs_star_eq : s_star = A * Real.sqrt χ := by unfold A; field_simp [(Real.sqrt_pos.mpr hχ).ne']
  have hs_ge : s_star / 2 ≤ s := by
    unfold s; rw [le_div_iff₀ (Real.sqrt_pos.mpr hn0), hs_star_eq]
    nlinarith [hw_ge, Real.sqrt_nonneg χ]
  have hs_le : s ≤ 2 * s_star := by
    unfold s; rw [div_le_iff₀ (Real.sqrt_pos.mpr hn0), hs_star_eq]
    nlinarith [hw_le, Real.sqrt_nonneg χ]
  refine ⟨hw_W0, hw1, hs_ge, hs_le, hw_le, hw_ge_x1, ?_⟩
  have hdiff_w : |(w : ℝ) - A * Real.sqrt n| ≤ (β + 1) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
    have h1 : |(w : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have htri := abs_sub_le (w : ℝ) x (A * Real.sqrt n)
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
      have : (1 : ℝ) ≤ Real.log n := by linarith [hlog_big, div_pos hKlo hβ, abs_nonneg (Real.log (2 * A))]
      nlinarith [hq_ge1]
    linarith [h1, hdiff_x, h1le]
  let r := floorSelf b W w
  have hr_a : a ≤ r := floorSelf_ge_a hW (Nat.one_le_cast.mpr hw1)
  have hr_le1 : r ≤ 1 := (multiTesting_range _).2.le
  have hself := floorSelf_expand (b := b) hW (Nat.one_le_cast.mpr hw1)
  have hlog_w := hlog_n w hw_ge hw_le hdiff_w
  have hs_sub_le : s - s_star ≤
      (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
      (Klo * Real.sqrt χ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      s - s_star = ((w : ℝ) - A * Real.sqrt n) * Real.sqrt χ / Real.sqrt n := by
        unfold s; rw [hs_star_eq]; field_simp [(Real.sqrt_pos.mpr hn0).ne']
      _ ≤ (x - A * Real.sqrt n) * Real.sqrt χ / Real.sqrt n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
          (Klo * Real.sqrt χ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        unfold x; rw [hden_n]; field_simp [hq_pos.ne']; ring
  have hs_abs : |s - s_star| ≤ ((β + 1) * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [show s - s_star = ((w : ℝ) - A * Real.sqrt n) * Real.sqrt χ / Real.sqrt n by
      unfold s; rw [hs_star_eq]; field_simp [(Real.sqrt_pos.mpr hn0).ne']]
    rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hχ), abs_of_pos (Real.sqrt_pos.mpr hn0)]
    calc
      |(w : ℝ) - A * Real.sqrt n| * Real.sqrt χ / Real.sqrt n
          ≤ ((β + 1) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n) * Real.sqrt χ / Real.sqrt n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_w (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = ((β + 1) * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hden_n]; field_simp [hq_pos.ne']
  have hlogw_le : Real.log w ≤ 2 * Real.log n := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hw1) hw_le
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hn0).ne', Real.log_sqrt hn0.le] at h1
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    linarith only [h1, le_abs_self (Real.log (2 * A)), hlog_big, div_pos hKlo hβ, hlogn_nn]
  have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg (Nat.one_le_cast.mpr hw1)
  have hself_rem : (Real.log w) ^ 2 / (4 * W * (w : ℝ)) ≤
      (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by
    have hsq2 : (Real.log w) ^ 2 ≤ 4 * (Real.log n) ^ 2 := by
      have := pow_le_pow_left₀ hlogw_nn hlogw_le 2; linarith
    calc
      (Real.log w) ^ 2 / (4 * W * (w : ℝ))
          ≤ (4 * (Real.log n) ^ 2) / (4 * W * (A / 2 * Real.sqrt n)) :=
        div_le_div₀ (by positivity) hsq2 (by positivity) (by nlinarith [hw_ge])
      _ = (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by
        field_simp [hW.ne', hA.ne', (Real.sqrt_pos.mpr hn0).ne']
  have hsqrt_w_lo : Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt w := by
    rw [← sqrt_sqrt_eq_rpow_quarter hn0.le, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hw_ge
  have hr_abs : |r - a| ≤ M_r * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr_a)]
    have h1 : r - a ≤ c * (Real.log w / Real.sqrt w) + (Real.log w) ^ 2 / (4 * W * (w : ℝ)) := by
      linarith [(abs_le.mp hself).2]
    have h2 : c * (Real.log w / Real.sqrt w) ≤ (2 * c / Real.sqrt (A / 2)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have hdiv : Real.log w / Real.sqrt w ≤ (2 * Real.log n) / (Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        div_le_div₀ (by linarith [hlogw_nn]) hlogw_le (by positivity) hsqrt_w_lo
      have := mul_le_mul_of_nonneg_left hdiv hc0.le
      linarith [show c * ((2 * Real.log n) / (Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) =
        (2 * c / Real.sqrt (A / 2)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) by ring]
    have h3 : (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) ≤ Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
      have hsm : Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) ≤ W * A / 2 :=
        hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [hden_n, sq, mul_div_mul_comm]
      have hm := mul_le_mul_of_nonneg_left hsm (show 0 ≤ (2 / (W * A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) by positivity)
      have heq : (2 / (W * A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) * (W * A / 2) =
          Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) := by field_simp [hW.ne', hA.ne']
      linarith
    unfold M_r
    linarith [h1, h2, hself_rem, h3]
  have hs_rho : |s - s_star| ≤ ρtay := by
    have hsm : Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) ≤ ρtay / ((β + 1) * Real.sqrt χ + M_r) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : ((β + 1) * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        ((β + 1) * Real.sqrt χ + M_r) * (ρtay / ((β + 1) * Real.sqrt χ + M_r)) :=
      mul_le_mul (by linarith) hsm (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn1)) hq_pos.le) (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    exact hs_abs.trans h1
  have hr_rho : |r - a| ≤ ρtay := by
    have hsm : Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) ≤ ρtay / ((β + 1) * Real.sqrt χ + M_r) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : M_r * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        ((β + 1) * Real.sqrt χ + M_r) * (ρtay / ((β + 1) * Real.sqrt χ + M_r)) :=
      mul_le_mul (by linarith [show 0 ≤ (β + 1) * Real.sqrt χ by positivity]) hsm
        (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn1)) hq_pos.le) (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    exact hr_abs.trans h1
  have htay_w := htay hs_rho hr_rho
  -- Bound `Hr * (r - a)` from above (note `Hr < 0`!)
  have hHr_bound : Hr * (r - a) ≤ Hr * (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
      ((-Hr) * c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) +
      (-Hr) * (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by
    have hlo1 : c * (Real.log w / Real.sqrt w) - (Real.log w) ^ 2 / (4 * W * (w : ℝ)) ≤ r - a := by
      linarith [(abs_le.mp hself).1]
    have hlo2 : Real.log n / (2 * Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ)) - Clog / (n : ℝ) ^ (1 / 4 : ℝ) ≤
        Real.log w / Real.sqrt w := by linarith [(abs_le.mp hlog_w).1]
    have hlo : (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
        (c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) - (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) ≤ r - a := by
      have hm := mul_le_mul_of_nonneg_left hlo2 hc0.le
      have heq : c * (Real.log n / (2 * Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ)) - Clog / (n : ℝ) ^ (1 / 4 : ℝ)) =
          (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) - (c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      linarith [hlo1, hself_rem, hm, heq]
    have hmul := mul_le_mul_of_nonpos_left hlo hHr.le
    have hdist : Hr * ((c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
        (c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) - (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n)) =
        Hr * (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
        ((-Hr) * c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) +
        (-Hr) * (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by ring
    linarith only [hmul, hdist]
  -- Bound quadratic Taylor error + `hself_rem` error by `1 / n^(1/4)`
  have hquad_le : Ltay * ((s - s_star) ^ 2 + (r - a) ^ 2) +
      (-Hr) * (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hs2 : (s - s_star) ^ 2 ≤ ((β + 1) * Real.sqrt χ) ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n) := by
      rw [← sq_abs (s - s_star)]
      have h := pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
      rw [mul_pow, div_pow, rpow_quarter_sq hn0.le] at h
      exact h
    have hr2 : (r - a) ^ 2 ≤ M_r ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n) := by
      rw [← sq_abs (r - a)]
      have h := pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
      rw [mul_pow, div_pow, rpow_quarter_sq hn0.le] at h
      exact h
    have hsum_q : Ltay * ((s - s_star) ^ 2 + (r - a) ^ 2) +
        (-Hr) * (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) ≤
        Cquad * ((Real.log n) ^ 2 / Real.sqrt n) := by
      unfold Cquad
      have hnn : 0 ≤ (Real.log n) ^ 2 / Real.sqrt n := by positivity
      have hadd := mul_le_mul_of_nonneg_left (add_le_add hs2 hr2) hLtay.le
      have hring : (Ltay * (((β + 1) * Real.sqrt χ) ^ 2 + M_r ^ 2) + (-Hr) * (2 / (W * A)) + 1) *
            ((Real.log n) ^ 2 / Real.sqrt n) =
          Ltay * (((β + 1) * Real.sqrt χ) ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n) +
            M_r ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n)) +
          (-Hr) * (2 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) +
          (Real.log n) ^ 2 / Real.sqrt n := by ring
      linarith only [hadd, hnn, hring]
    refine hsum_q.trans ?_
    rw [hden_n, ← div_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    have := mul_le_mul_of_nonneg_left hquad hCquad.le
    rwa [mul_one_div, div_self hCquad.ne'] at this
  have hach_err : Cach / Real.sqrt w ≤ (Cach / Real.sqrt (A / 2)) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      Cach / Real.sqrt w ≤ Cach / (Real.sqrt (A / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        div_le_div_of_nonneg_left hCach.le (by positivity) hsqrt_w_lo
      _ = (Cach / Real.sqrt (A / 2)) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hHs_bound : Hs * (s - s_star) ≤
      Hs * (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
      (Hs * Real.sqrt χ * Klo) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hs_sub_le hHs.le
    have hring : Hs * ((β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
        (Klo * Real.sqrt χ) / (n : ℝ) ^ (1 / 4 : ℝ)) =
      Hs * (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
      (Hs * Real.sqrt χ * Klo) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
    linarith only [hm, hring]
  have hKlo_beat : ((-Hr) * c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) +
      (Cach / Real.sqrt (A / 2)) / (n : ℝ) ^ (1 / 4 : ℝ) +
      1 / (n : ℝ) ^ (1 / 4 : ℝ) ≤ (Hs * Real.sqrt χ * Klo) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    have heq : Hs * Real.sqrt χ * Klo = (-Hr) * c * Clog + Cach / Real.sqrt (A / 2) + 2 + Hs * Real.sqrt χ := by
      unfold Klo; field_simp [hHs.ne', (Real.sqrt_pos.mpr hχ).ne']
    linarith only [heq, mul_pos hHs (Real.sqrt_pos.mpr hχ)]
  have hcancel_n : Hs * (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
      Hr * (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) = 0 := by
    rw [← add_mul, hcancel, zero_mul]
  linarith only [(abs_le.mp htay_w).2, hHs_bound, hHr_bound, hquad_le, hach_err, hKlo_beat, hcancel_n]

set_option maxHeartbeats 1600000 in
/-- Abstract converse 2-step Taylor bootstrap for both TV and MD above the floor. -/
private lemma superdispersion_conv_step
    {H : ℝ → ℝ → ℝ} {b W χ s_star δ Hs Hr ρtay Ltay Cconv Amax : ℝ}
    (hW : 0 < W) (hχ : 0 < χ) (hs : 0 < s_star) (hHs : 0 < Hs) (hHr : Hr < 0)
    (hρtay : 0 < ρtay) (hLtay : 0 < Ltay) (hCconv : 0 < Cconv) (hAmax : 0 < Amax)
    (htay : ∀ {s r : ℝ}, |s - s_star| ≤ ρtay → |r - stdNormalCDF (b / Real.sqrt W)| ≤ ρtay →
      |H s r - (δ + Hs * (s - s_star) + Hr * (r - stdNormalCDF (b / Real.sqrt W)))| ≤
        Ltay * ((s - s_star) ^ 2 + (r - stdNormalCDF (b / Real.sqrt W)) ^ 2))
    (hmono : ∀ {r : ℝ}, stdNormalCDF (b / Real.sqrt W) ≤ r → r < 1 → StrictMonoOn (fun s => H s r) (Set.Ici 0))
    (hcont_r : ∀ {s : ℝ}, 0 < s → ContinuousAt (fun r => H s r) (stdNormalCDF (b / Real.sqrt W)))
    (hH0 : H s_star (stdNormalCDF (b / Real.sqrt W)) = δ) :
    let a := stdNormalCDF (b / Real.sqrt W)
    let c := stdNormalPDF (b / Real.sqrt W) / (2 * Real.sqrt W)
    let A := s_star / Real.sqrt χ
    let β := (-Hr * c) / (2 * Real.sqrt (A * χ) * Hs)
    ∃ Khi > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      A / 4 * Real.sqrt n ≤ x → x ≤ Amax * Real.sqrt n →
      H (x * Real.sqrt χ / Real.sqrt n) (floorSelf b W x) ≤ δ + Cconv / Real.sqrt x →
      x ≤ A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + Khi * (n : ℝ) ^ (1 / 4 : ℝ) := by
  intro a c A β
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a < 1 := (multiTesting_range _).2
  have hc0 : 0 < c := div_pos (stdNormalPDF_pos _) (by positivity)
  have hA : 0 < A := div_pos hs (Real.sqrt_pos.mpr hχ)
  have hHr_pos : 0 < -Hr := neg_pos.mpr hHr
  have hβ : 0 < β := div_pos (mul_pos hHr_pos hc0) (by positivity)
  have hcancel : Hs * (β * Real.sqrt χ) + Hr * (c / (2 * Real.sqrt A)) = 0 := by
    have hsqrt_prod : Real.sqrt (A * χ) = Real.sqrt A * Real.sqrt χ := Real.sqrt_mul hA.le χ
    unfold β; rw [hsqrt_prod]
    field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hχ).ne', hHs.ne']
    ring
  let η := min ρtay (min (s_star / 2) (Hs / (2 * Ltay)))
  have hη : 0 < η := lt_min hρtay (lt_min (half_pos hs) (div_pos hHs (by positivity)))
  have hgap : δ < H (s_star + η) a := by
    rw [← hH0]
    exact hmono le_rfl ha1 (Set.mem_Ici.mpr hs.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  obtain ⟨ρ₀, hρ₀, hcont_ρ⟩ := Metric.continuousAt_iff.mp (hcont_r (by linarith : 0 < s_star + η))
    ((H (s_star + η) a - δ) / 2) (half_pos (sub_pos.mpr hgap))
  let ρ := min ρ₀ ρtay
  have hρ : 0 < ρ := lt_min hρ₀ hρtay
  let M_r := 2 * c / Real.sqrt A + 1
  have hMr_pos : 0 < M_r := by unfold M_r; positivity
  let Krough := (2 / Hs) * ((-Hr) * M_r + Cconv / Real.sqrt A + 1) / Real.sqrt χ + 1
  have hKrough : 0 < Krough := by unfold Krough; positivity
  obtain ⟨Clog, hClog, hlog_near⟩ := log_div_sqrt_near hA hKrough.le
  let Khi := ((-Hr) * c * Clog + Cconv / Real.sqrt A + 2) / (Hs * Real.sqrt χ) + 1
  have hKhi : 0 < Khi := by unfold Khi; positivity
  refine ⟨Khi, hKhi, ?_⟩
  have hlog_over_q : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hsq_tend : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hlog_tend : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let Cquad := Ltay * ((Krough * Real.sqrt χ) ^ 2 + M_r ^ 2) + (-Hr) * (1 / (W * A)) + 1
  have hCquad : 0 < Cquad := by unfold Cquad; positivity
  filter_upwards [eventually_ge_atTop 2, hlog_near,
    hlog_over_q.eventually (eventually_le_nhds (by positivity :
      (0 : ℝ) < min (A / (2 * Krough)) (min (W * A) (ρ / (2 * c / Real.sqrt (A / 4) + 1))))),
    hlog_tend.eventually (eventually_ge_atTop (|Real.log Amax| + |Real.log (2 * A)| + 1)),
    hsq_tend.eventually (eventually_ge_atTop (4 / A)),
    hq_tend.eventually (eventually_ge_atTop (2 * Cconv / (Real.sqrt (A / 4) * (H (s_star + η) a - δ)) + 1)),
    tendsto_log_sq_div_rpow_quarter.eventually (eventually_le_nhds (by positivity :
      (0 : ℝ) < min (1 / Cquad) (min (ρ * W * A / 4) (1 / (Ltay * M_r ^ 2 + 1)))))]
    with n hn hlog_n hsmall hlog_big hsq_big hq_big hquad
  intro x hxlo hxhi hHle
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hden_n : Real.sqrt n = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← sq, rpow_quarter_sq hn0.le]
  -- If `x ≤ A √n`, the conclusion holds trivially!
  by_cases hxA : x ≤ A * Real.sqrt n
  · have hnn : 0 ≤ β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + Khi * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1); positivity
    linarith
  push_neg at hxA
  have hx1 : 1 ≤ x := by
    have : 1 ≤ A / 4 * Real.sqrt n := by
      have := (div_le_iff₀ hA).mp hsq_big; linarith
    linarith
  have hs_star_eq : s_star = A * Real.sqrt χ := by unfold A; field_simp [(Real.sqrt_pos.mpr hχ).ne']
  let s := x * Real.sqrt χ / Real.sqrt n
  let r := floorSelf b W x
  have hs_ge : s_star ≤ s := by
    unfold s; rw [le_div_iff₀ (Real.sqrt_pos.mpr hn0), hs_star_eq]
    nlinarith [hxA.le, Real.sqrt_nonneg χ]
  have hr_a : a ≤ r := floorSelf_ge_a hW hx1
  have hr_lt1 : r < 1 := (multiTesting_range _).2
  have hself := floorSelf_expand (b := b) hW hx1
  have hlogx_le : Real.log x ≤ 2 * Real.log n := by
    have h1 := Real.log_le_log (zero_lt_one.trans_le hx1) hxhi
    rw [Real.log_mul hAmax.ne' (Real.sqrt_pos.mpr hn0).ne', Real.log_sqrt hn0.le] at h1
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    linarith only [h1, le_abs_self (Real.log Amax), abs_nonneg (Real.log (2 * A)), hlog_big, hlogn_nn]
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsqrt_x_lo : Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
    rw [← sqrt_sqrt_eq_rpow_quarter hn0.le, ← Real.sqrt_mul hA.le]
    exact Real.sqrt_le_sqrt hxA.le
  have hself_rem : (Real.log x) ^ 2 / (4 * W * x) ≤ (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by
    have hsq2 : (Real.log x) ^ 2 ≤ 4 * (Real.log n) ^ 2 := by
      have := pow_le_pow_left₀ hlogx_nn hlogx_le 2; linarith
    calc
      (Real.log x) ^ 2 / (4 * W * x)
          ≤ (4 * (Real.log n) ^ 2) / (4 * W * (A * Real.sqrt n)) :=
        div_le_div₀ (by positivity) hsq2 (by positivity) (by nlinarith [hxA.le])
      _ = (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by
        field_simp [hW.ne', hA.ne', (Real.sqrt_pos.mpr hn0).ne']
  -- First show `|r - a| < ρ`, hence `s < s_star + η`
  have hr_abs_M : r - a ≤ M_r * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have h1 : r - a ≤ c * (Real.log x / Real.sqrt x) + (Real.log x) ^ 2 / (4 * W * x) := by
      linarith [(abs_le.mp hself).2]
    have h2 : c * (Real.log x / Real.sqrt x) ≤ (2 * c / Real.sqrt A) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have hdiv : Real.log x / Real.sqrt x ≤ (2 * Real.log n) / (Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        div_le_div₀ (by linarith [hlogx_nn]) hlogx_le (by positivity) hsqrt_x_lo
      have := mul_le_mul_of_nonneg_left hdiv hc0.le
      linarith [show c * ((2 * Real.log n) / (Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ))) =
        (2 * c / Real.sqrt A) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) by ring]
    have h3 : (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) ≤ Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hsm : Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) ≤ W * A :=
        hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [hden_n, sq, mul_div_mul_comm]
      have hm := mul_le_mul_of_nonneg_left hsm (show 0 ≤ (1 / (W * A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) by positivity)
      have heq : (1 / (W * A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) * (W * A) =
          Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) := by field_simp [hW.ne', hA.ne']
      linarith
    unfold M_r; linarith [h1, h2, hself_rem, h3]
  have hr_lt_rho : |r - a| < ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr_a)]
    have h1 : M_r ≤ 2 * c / Real.sqrt (A / 4) + 1 := by
      unfold M_r
      have : Real.sqrt (A / 4) ≤ Real.sqrt A := Real.sqrt_le_sqrt (by linarith)
      have := div_le_div_of_nonneg_left (show 0 ≤ 2 * c by positivity) (Real.sqrt_pos.mpr (by positivity)) this
      linarith
    have h2 : M_r * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) ≤ ρ := by
      have hsm : Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) ≤ ρ / (2 * c / Real.sqrt (A / 4) + 1) :=
        hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hm := mul_le_mul h1 hsm (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn1)) hq_pos.le) (by positivity)
      rwa [mul_div_cancel₀ _ (by positivity : (2 * c / Real.sqrt (A / 4) + 1) ≠ 0)] at hm
    -- Actually need strict `< ρ`, so use `r - a ≤ ... < ρ`? Wait: `hcont_ρ` uses `dist r a < ρ`!
    -- Even better: `hsmall` had `ρ / (2*c/√(A/4)+1)`, wait `M_r < 2*c/√(A/4)+1` strictly because `A/4 < A`!
    have h1_lt : M_r < 2 * c / Real.sqrt (A / 4) + 1 := by
      unfold M_r
      have hsq_lt : Real.sqrt (A / 4) < Real.sqrt A := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have := div_lt_div_of_pos_left (show 0 < 2 * c by positivity) (Real.sqrt_pos.mpr (by positivity)) hsq_lt
      linarith
    have hlog_pos : 0 < Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) :=
      div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) hq_pos
    have hsm : Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) ≤ ρ / (2 * c / Real.sqrt (A / 4) + 1) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      r - a ≤ M_r * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := hr_abs_M
      _ < (2 * c / Real.sqrt (A / 4) + 1) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_lt_mul_of_pos_right h1_lt hlog_pos
      _ ≤ (2 * c / Real.sqrt (A / 4) + 1) * (ρ / (2 * c / Real.sqrt (A / 4) + 1)) :=
        mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ρ := mul_div_cancel₀ _ (by positivity)
  have hs_lt_eta : s < s_star + η := by
    by_contra hge
    push_neg at hge
    have h1 : H (s_star + η) r ≤ H s r :=
      (hmono hr_a hr_lt1).monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hge
    have h2 : |H (s_star + η) r - H (s_star + η) a| < (H (s_star + η) a - δ) / 2 := by
      simpa [Real.dist_eq] using hcont_ρ (by simpa [Real.dist_eq] using hr_lt_rho.trans_le (min_le_left _ _))
    have h3 : Cconv / Real.sqrt x < (H (s_star + η) a - δ) / 2 := by
      have hsq4 : Real.sqrt (A / 4) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
        rw [← sqrt_sqrt_eq_rpow_quarter hn0.le, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hxlo
      calc
        Cconv / Real.sqrt x ≤ Cconv / (Real.sqrt (A / 4) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          div_le_div_of_nonneg_left hCconv.le (by positivity) hsq4
        _ < (H (s_star + η) a - δ) / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have hgap_pos : 0 < H (s_star + η) a - δ := sub_pos.mpr hgap
          have hm := mul_lt_mul_of_pos_left
            (show 2 * Cconv / (Real.sqrt (A / 4) * (H (s_star + η) a - δ)) < (n : ℝ) ^ (1 / 4 : ℝ) by linarith)
            (mul_pos (Real.sqrt_pos.mpr (by positivity : 0 < A / 4)) hgap_pos)
          rw [mul_div_cancel₀ _ (by positivity)] at hm
          linarith
    linarith [(abs_lt.mp h2).1, h1, hHle, h3]
  -- Step 1 bootstrap: `s - s_star ≤ Krough * √χ * log n / n^(1/4)`
  have hs_rho : |s - s_star| ≤ ρtay := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs_ge)]
    exact (le_of_lt (by linarith : s - s_star < η)).trans (min_le_left _ _)
  have hr_rho : |r - a| ≤ ρtay := (le_of_lt hr_lt_rho).trans (min_le_right _ _)
  have htay_x := htay hs_rho hr_rho
  have hconv_err : Cconv / Real.sqrt x ≤ (Cconv / Real.sqrt A) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      Cconv / Real.sqrt x ≤ Cconv / (Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        div_le_div_of_nonneg_left hCconv.le (by positivity) hsqrt_x_lo
      _ = (Cconv / Real.sqrt A) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hs_rough : s - s_star ≤ (Krough * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have hsq_s : Ltay * (s - s_star) ^ 2 ≤ (Hs / 2) * (s - s_star) := by
      have hη2 : s - s_star ≤ Hs / (2 * Ltay) :=
        (le_of_lt (by linarith : s - s_star < η)).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hm := mul_le_mul_of_nonneg_left hη2 (mul_nonneg hLtay.le (sub_nonneg.mpr hs_ge))
      have heq : Ltay * (s - s_star) * (Hs / (2 * Ltay)) = (Hs / 2) * (s - s_star) := by
        field_simp [hLtay.ne']
      linarith [show Ltay * (s - s_star) ^ 2 = Ltay * (s - s_star) * (s - s_star) by ring]
    have hsq_r : Ltay * (r - a) ^ 2 ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (r - a) ^ 2 ≤ M_r ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n) := by
        have h := pow_le_pow_left₀ (sub_nonneg.mpr hr_a) hr_abs_M 2
        rw [mul_pow, div_pow, rpow_quarter_sq hn0.le] at h; exact h
      have h2 : Ltay * (r - a) ^ 2 ≤ (Ltay * M_r ^ 2 + 1) * ((Real.log n) ^ 2 / Real.sqrt n) := by
        nlinarith [h1, hLtay, show 0 ≤ (Real.log n) ^ 2 / Real.sqrt n by positivity]
      refine h2.trans ?_
      rw [hden_n, ← div_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hq_pos.le
      have hq3 := hquad.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hm := mul_le_mul_of_nonneg_left hq3 (show 0 ≤ Ltay * M_r ^ 2 + 1 by positivity)
      rwa [mul_one_div, div_self (by positivity)] at hm
    have hlin : (Hs / 2) * (s - s_star) ≤ (-Hr) * (r - a) + Cconv / Real.sqrt x + 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
      linarith [(abs_le.mp htay_x).1, hHle, hsq_s, hsq_r]
    have hlog1 : (1 : ℝ) ≤ Real.log n := by linarith [hlog_big, abs_nonneg (Real.log Amax), abs_nonneg (Real.log (2 * A))]
    have h1q : 1 / (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hlog1 hq_pos.le
    have hlin2 : (Hs / 2) * (s - s_star) ≤
        ((-Hr) * M_r + Cconv / Real.sqrt A + 1) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have hm1 := mul_le_mul_of_nonneg_left hr_abs_M (neg_pos.mpr hHr).le
      have hm2 : (Cconv / Real.sqrt A) / (n : ℝ) ^ (1 / 4 : ℝ) ≤
          (Cconv / Real.sqrt A) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlog1) hq_pos.le
      linarith [hlin, hm1, hconv_err, hm2, h1q]
    have hKeq : (Hs / 2) * (Krough * Real.sqrt χ) =
        ((-Hr) * M_r + Cconv / Real.sqrt A + 1) + (Hs / 2) * Real.sqrt χ := by
      unfold Krough; field_simp [hHs.ne', (Real.sqrt_pos.mpr hχ).ne']
    have hnn : 0 ≤ Real.log n / (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hmul_le : (Hs / 2) * (s - s_star) ≤ (Hs / 2) * ((Krough * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ))) := by
      have hpos_ex : 0 ≤ (Hs / 2) * Real.sqrt χ * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by positivity
      have hring : (Hs / 2) * ((Krough * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ))) =
          ((Hs / 2) * (Krough * Real.sqrt χ)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      rw [hring, hKeq, add_mul]
      linarith only [hlin2, hpos_ex]
    exact le_of_mul_le_mul_left hmul_le (half_pos hHs)
  -- Deduce `|x - A √n| ≤ Krough n^(1/4) log n` and `x ≤ 2 A √n`
  have hx_diff : |x - A * Real.sqrt n| ≤ Krough * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
    rw [abs_of_pos (sub_pos.mpr hxA)]
    have heq : x - A * Real.sqrt n = (s - s_star) * Real.sqrt n / Real.sqrt χ := by
      unfold s; rw [hs_star_eq]; field_simp [(Real.sqrt_pos.mpr hχ).ne', (Real.sqrt_pos.mpr hn0).ne']
    rw [heq]
    calc
      (s - s_star) * Real.sqrt n / Real.sqrt χ
          ≤ ((Krough * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ))) * Real.sqrt n / Real.sqrt χ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs_rough (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = Krough * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
        rw [hden_n]; field_simp [(Real.sqrt_pos.mpr hχ).ne', hq_pos.ne']
  have hx_le_2A : x ≤ 2 * A * Real.sqrt n := by
    have h1 : Real.log n ≤ (A / (2 * Krough)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
      (div_le_iff₀ hq_pos).mp (hsmall.trans (min_le_left _ _))
    have h2 : Krough * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n ≤ A / 2 * Real.sqrt n := by
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Krough * (n : ℝ) ^ (1 / 4 : ℝ) by positivity)
      rw [hden_n]
      have heq : Krough * (n : ℝ) ^ (1 / 4 : ℝ) * (A / (2 * Krough) * (n : ℝ) ^ (1 / 4 : ℝ)) =
          A / 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        field_simp [hKrough.ne']
      linarith only [hm, heq]
    linarith only [(abs_le.mp hx_diff).2, h2, mul_pos hA (Real.sqrt_pos.mpr hn0)]
  -- Step 2 bootstrap: plug `hx_diff` into `hlog_n` and `htay_x` to get exact `β` + `O(n^(1/4))`
  have hlog_x := hlog_n x (by linarith) hx_le_2A hx_diff
  have hr_up : r - a ≤ (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
      (c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) + (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by
    have h1 : r - a ≤ c * (Real.log x / Real.sqrt x) + (Real.log x) ^ 2 / (4 * W * x) := by
      linarith [(abs_le.mp hself).2]
    have h2 : Real.log x / Real.sqrt x ≤ Real.log n / (2 * Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ)) +
        Clog / (n : ℝ) ^ (1 / 4 : ℝ) := by linarith [(abs_le.mp hlog_x).2]
    have hm := mul_le_mul_of_nonneg_left h2 hc0.le
    have heq : c * (Real.log n / (2 * Real.sqrt A * (n : ℝ) ^ (1 / 4 : ℝ)) + Clog / (n : ℝ) ^ (1 / 4 : ℝ)) =
        (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) + (c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
    linarith only [h1, hself_rem, hm, heq]
  have hquad_le : Ltay * ((s - s_star) ^ 2 + (r - a) ^ 2) +
      (-Hr) * (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hs2 : (s - s_star) ^ 2 ≤ (Krough * Real.sqrt χ) ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n) := by
      have h := pow_le_pow_left₀ (sub_nonneg.mpr hs_ge) hs_rough 2
      rw [mul_pow, div_pow, rpow_quarter_sq hn0.le] at h; exact h
    have hr2 : (r - a) ^ 2 ≤ M_r ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n) := by
      have h := pow_le_pow_left₀ (sub_nonneg.mpr hr_a) hr_abs_M 2
      rw [mul_pow, div_pow, rpow_quarter_sq hn0.le] at h; exact h
    have hsum_q : Ltay * ((s - s_star) ^ 2 + (r - a) ^ 2) +
        (-Hr) * (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) ≤
        Cquad * ((Real.log n) ^ 2 / Real.sqrt n) := by
      unfold Cquad
      have hnn : 0 ≤ (Real.log n) ^ 2 / Real.sqrt n := by positivity
      have hadd := mul_le_mul_of_nonneg_left (add_le_add hs2 hr2) hLtay.le
      have hring : (Ltay * ((Krough * Real.sqrt χ) ^ 2 + M_r ^ 2) + (-Hr) * (1 / (W * A)) + 1) *
            ((Real.log n) ^ 2 / Real.sqrt n) =
          Ltay * ((Krough * Real.sqrt χ) ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n) +
            M_r ^ 2 * ((Real.log n) ^ 2 / Real.sqrt n)) +
          (-Hr) * (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) +
          (Real.log n) ^ 2 / Real.sqrt n := by ring
      linarith only [hadd, hnn, hring]
    refine hsum_q.trans ?_
    rw [hden_n, ← div_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    have hq1 := hquad.trans (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left hq1 hCquad.le
    rwa [mul_one_div, div_self hCquad.ne'] at hm
  have hHs_up : Hs * (s - s_star) ≤
      Hs * (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
      (Hs * Real.sqrt χ * Khi) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hHr_up := mul_le_mul_of_nonneg_left hr_up (neg_pos.mpr hHr).le
    have hcancel_n : (-Hr) * (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) =
        Hs * (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have h0 := congrArg (fun z => z * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ))) hcancel
      have h1 : (Hs * (β * Real.sqrt χ) + Hr * (c / (2 * Real.sqrt A))) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) =
          Hs * (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) -
          (-Hr) * (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      linarith only [h0, h1]
    have hKhi_eq : Hs * Real.sqrt χ * Khi = (-Hr) * c * Clog + Cconv / Real.sqrt A + 2 + Hs * Real.sqrt χ := by
      unfold Khi; field_simp [hHs.ne', (Real.sqrt_pos.mpr hχ).ne']
    have hKhi_ge : ((-Hr) * c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) +
        (Cconv / Real.sqrt A) / (n : ℝ) ^ (1 / 4 : ℝ) + 1 / (n : ℝ) ^ (1 / 4 : ℝ) ≤
        (Hs * Real.sqrt χ * Khi) / (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hq_pos.le
      linarith only [hKhi_eq, mul_pos hHs (Real.sqrt_pos.mpr hχ)]
    have hHr_dist : (-Hr) * ((c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
        (c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) + (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n)) =
        (-Hr) * (c / (2 * Real.sqrt A)) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
        ((-Hr) * c * Clog) / (n : ℝ) ^ (1 / 4 : ℝ) +
        (-Hr) * (1 / (W * A)) * ((Real.log n) ^ 2 / Real.sqrt n) := by ring
    linarith only [(abs_le.mp htay_x).1, hHle, hHr_up, hHr_dist, hconv_err, hquad_le, hcancel_n, hKhi_ge]
  have hs_final : s - s_star ≤ (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
      (Khi * Real.sqrt χ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hmul : Hs * (s - s_star) ≤ Hs * ((β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
        (Khi * Real.sqrt χ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      linarith [hHs_up, show Hs * ((β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
        (Khi * Real.sqrt χ) / (n : ℝ) ^ (1 / 4 : ℝ)) =
        Hs * (β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
        (Hs * Real.sqrt χ * Khi) / (n : ℝ) ^ (1 / 4 : ℝ) by ring]
    exact le_of_mul_le_mul_left hmul hHs
  have heq : x - A * Real.sqrt n = (s - s_star) * Real.sqrt n / Real.sqrt χ := by
    unfold s; rw [hs_star_eq]; field_simp [(Real.sqrt_pos.mpr hχ).ne', (Real.sqrt_pos.mpr hn0).ne']
  have hxf : x - A * Real.sqrt n ≤ β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + Khi * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [heq]
    calc
      (s - s_star) * Real.sqrt n / Real.sqrt χ
          ≤ ((β * Real.sqrt χ) * (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) +
              (Khi * Real.sqrt χ) / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt n / Real.sqrt χ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs_final (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + Khi * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hden_n]; field_simp [(Real.sqrt_pos.mpr hχ).ne', hq_pos.ne']
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 4(2) (TV)**: Keyless super-dispersion above the TV detection floor `δ > 1 - a`.
Establishes eventual attainment and the exact expansion
  `log M* = D A √n + (D c Φ(t_* - s_*)) / (2 √(A χ) a φ(t_* - s_*)) * n^(1/4) log n + O(n^(1/4))`,
where `s_* ∈ (0, s₀)` uniquely solves `floorTVH s_* a = δ`, `A = s_* / √χ`, and `t_* = floorTVThresh s_* a`. -/
theorem keyless_above_floor_tv.{u, v} {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hDE : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hVb : 0 < binaryVariance B) (hVw : 0 < binaryVariance W)
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hδlo : 1 - stdNormalCDF (Real.sqrt (binaryVariance B) * gaussQinv (1 - ε) /
      Real.sqrt (binaryVariance W)) < δ)
    (hδhi : δ < 1) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    let b := Real.sqrt (binaryVariance B) * gaussQinv (1 - ε)
    let a := stdNormalCDF (b / Real.sqrt (binaryVariance W))
    let c := stdNormalPDF (b / Real.sqrt (binaryVariance W)) / (2 * Real.sqrt (binaryVariance W))
    let s₀ := 2 * gaussQinv ((1 - δ) / 2)
    ∃ s_star : ℝ, 0 < s_star ∧ s_star < s₀ ∧ floorTVH s_star a = δ ∧
      let A := s_star / Real.sqrt χ
      let t_star := floorTVThresh s_star a
      let coeff := D * c * stdNormalCDF (t_star - s_star) /
        (2 * Real.sqrt (A * χ) * a * stdNormalPDF (t_star - s_star))
      0 < coeff ∧
      ∃ L > 0, ∀ᶠ n : ℕ in atTop,
        let S := {M | KeylessMeasure B W ε n
          (fun R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) M}
        IsGreatest S (sSup S) ∧
        |Real.log ((sSup S : ℕ) : ℝ) -
          (D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n)| ≤
          L * (n : ℝ) ^ (1 / 4 : ℝ) := by
  intro D χ b a c s₀
  have hχ : 0 < χ := chi_pos_of_ne (dmcRow W true) (dmcRow W false) hw hne
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a < 1 := (multiTesting_range _).2
  have hc0 : 0 < c := div_pos (stdNormalPDF_pos _) (by positivity)
  have hδ0 : 0 < δ := by linarith
  obtain ⟨s_star, ⟨hs_pos, hs_lt, hs_eq⟩, _⟩ := floorTVH_unique_root ha0 ha1 hδlo hδhi
  let A := s_star / Real.sqrt χ
  have hA : 0 < A := div_pos hs_pos (Real.sqrt_pos.mpr hχ)
  let t_star := floorTVThresh s_star a
  let Hs := a * stdNormalPDF (t_star - s_star)
  let Hr := -stdNormalCDF (t_star - s_star)
  have hHs : 0 < Hs := mul_pos ha0 (stdNormalPDF_pos _)
  have hHr : Hr < 0 := neg_lt_zero.mpr (multiTesting_range _).1
  have hD' : 0 < D := hD
  have hΦ_pos : 0 < stdNormalCDF (t_star - s_star) := (multiTesting_range _).1
  have hφ_pos : 0 < stdNormalPDF (t_star - s_star) := stdNormalPDF_pos _
  let coeff := D * c * stdNormalCDF (t_star - s_star) /
    (2 * Real.sqrt (A * χ) * a * stdNormalPDF (t_star - s_star))
  have hcoeff : 0 < coeff := by unfold coeff; positivity
  let β := (-Hr * c) / (2 * Real.sqrt (A * χ) * Hs)
  have hDβ : D * β = coeff := by
    unfold β Hr Hs coeff; ring
  refine ⟨s_star, hs_pos, hs_lt, hs_eq, hcoeff, ?_⟩
  obtain ⟨ρtay, hρtay, Ltay, hLtay, _, _, _, htay0⟩ := floorTVH_taylor hs_pos ha0 ha1
  have htay : ∀ {s r : ℝ}, |s - s_star| ≤ ρtay → |r - a| ≤ ρtay →
      |floorTVH s r - (δ + Hs * (s - s_star) + Hr * (r - a))| ≤
        Ltay * ((s - s_star) ^ 2 + (r - a) ^ 2) := by
    intro s r hs' hr'
    have h := htay0 s r hs' hr'
    rwa [hs_eq] at h
  -- Achievability
  obtain ⟨Cach, hCach, Lach, hLach, Wach, Nach, hWach, hNach, hach⟩ :=
    keyless_adaptive_tv_compact B W hb hw hne hD hDE hVb hVw hε hε'
      (half_pos hs_pos) (by linarith : s_star / 2 ≤ 2 * s_star)
  obtain ⟨Klo, hKlo, hach_step⟩ := superdispersion_ach_step hVw hχ hs_pos hHs hHr hρtay hLtay hCach htay Wach
  -- Converse
  let cover := fun (n : ℕ) (R : ProbDist (Fin n → Z)) =>
    finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ
  have hg : 0 < s₀ / Real.sqrt χ := div_pos (multiShell_tv_threshold hδ0 hδhi).1 (Real.sqrt_pos.mpr hχ)
  obtain ⟨Lkey, hLkey, hkey⟩ := keyedTV_thirdOrder petrov_berryEsseen_finite.{u} petrov_berryEsseen_finite.{v}
    B W hb hw hne hD hε hε' hδ0 hδhi
  obtain ⟨Ainv, hAinv, hinv⟩ := floor_inverse hD hVb hg cover
    ⟨Lkey, hLkey, hkey.mono fun n hn => ⟨hn.1, hn.2.1⟩⟩
  let Amax := max Ainv (2 * A)
  have hAmax : 0 < Amax := lt_max_of_lt_left hAinv
  let t₀ := -|Real.log a| / (s_star / 4) - 1
  obtain ⟨Cconv, hCconv, hconv⟩ := floor_tv B W hb hw hD hDE hVb hVw hχ hε hε' hAinv t₀
  obtain ⟨Xconv, hXconv⟩ := eventually_atTop.mp (hconv.and (eventually_ge_atTop 1))
  obtain ⟨Khi, hKhi, hconv_step⟩ := superdispersion_conv_step (Amax := Amax) hVw hχ hs_pos hHs hHr hρtay hLtay
    hCconv hAmax htay (fun hr1 hr2 => floorTVH_strictMono (ha0.trans_le hr1) hr2)
    (fun hs' => (hasDerivAt_floorTVH_r hs' ha0).continuousAt) hs_eq
  obtain ⟨Crate, hCrate, hrate⟩ := binaryRate_sub_linear_le (D := D) (V := binaryVariance B)
    (ε := ε) (B := Amax) hVb hAmax
  let L := max (D * (Klo + 1) + Crate + Lach) (D * Khi + Crate) + 1
  refine ⟨L, by unfold L; positivity, ?_⟩
  have hsq_tend : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max Nach 2), hach_step, hinv, hconv_step,
    hsq_tend.eventually (eventually_ge_atTop (max (4 * max Xconv 1 / A)
      (4 * (|binaryRate D (binaryVariance B) ε Xconv| + 1) / (D * A)))),
    hq_tend.eventually (eventually_ge_atTop (max
      ((Amax * Real.sqrt χ / 2 + |Real.log a| / (s_star / 4) + 1) / Real.sqrt (A / 4) + 1)
      (max (4 * (L + Crate) / (D * A) + 1) (4 * L / (D * A) + 1))))]
    with n hn hach_n hinv_n hconv_n hsq_big hq_big
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hq_ge1 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num)
  have hden_n : Real.sqrt n = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← sq, rpow_quarter_sq hn0.le]
  let S := {M | KeylessMeasure B W ε n (cover n) M}
  have hN0 : cover n (iidDist (dmcRow W false) n) := by
    change finiteTV (iidDist (dmcRow W false) n).pmf (iidDist (dmcRow W false) n).pmf ≤ δ
    simpa [finiteTV] using hδ0.le
  have hmax : IsGreatest S (sSup S) := floor_maximum B W hε.le hε' hN0
  refine ⟨hmax, ?_⟩
  -- Lower bound from `hach_n` and `hach`
  let w := ⌊A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - Klo * (n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  obtain ⟨hw_Wach, hw1, hs_ge, hs_le, hw_le2A, hw_ge_target, hH_ach⟩ := hach_n
  obtain ⟨m, hm_log, hm_code⟩ := hach ((le_max_left _ _).trans hn) hw_Wach hs_ge hs_le
  change |Real.log m - binaryRate D (binaryVariance B) ε w| ≤ Lach at hm_log
  have hm_cov : KeylessMeasure B W ε n (cover n) m := by
    obtain ⟨hmp, enc, dec, herr, hcov⟩ := hm_code
    exact ⟨hmp, enc, dec, herr, hcov.trans hH_ach⟩
  have hm_le_sup : Real.log m ≤ Real.log ((sSup S : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hm_code.1) (Nat.cast_le.mpr (hmax.2 hm_cov))
  have hrate_w := hrate n hn1 (w : ℝ) (Nat.one_le_cast.mpr hw1)
    (hw_le2A.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  have hlo : D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - L * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.log ((sSup S : ℕ) : ℝ) := by
    have h1 : D * (A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        D * (w : ℝ) := mul_le_mul_of_nonneg_left hw_ge_target hD'.le
    have hLach_q : Lach ≤ Lach * (n : ℝ) ^ (1 / 4 : ℝ) := le_mul_of_one_le_right hLach.le hq_ge1
    have hL_ge : D * (Klo + 1) + Crate + Lach ≤ L := by
      unfold L; linarith [le_max_left (D * (Klo + 1) + Crate + Lach) (D * Khi + Crate)]
    have hL_mul := mul_le_mul_of_nonneg_right hL_ge hq_pos.le
    have hDβ_eq : D * (A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ)) =
        D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - D * (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← hDβ]; ring
    linarith [hm_le_sup, (abs_le.mp hm_log).1, (abs_le.mp hrate_w).1, h1, hDβ_eq, hLach_q, hL_mul]
  -- Upper bound from `hinv_n`, `hXconv`, and `hconv_step`
  have hhi : Real.log ((sSup S : ℕ) : ℝ) ≤
      D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + L * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hL_small : (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ D * A * Real.sqrt n / 4 := by
      have hq2 : 4 * (L + Crate) / (D * A) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have := ((le_max_left _ _).trans (le_max_right _ _)).trans hq_big; linarith
      have hmul := (div_le_iff₀ (mul_pos hD' hA)).mp hq2
      have hmul2 := mul_le_mul_of_nonneg_right hmul hq_pos.le
      calc
        (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ)
            = (4 * (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ)) / 4 := by ring
        _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) * (D * A) * (n : ℝ) ^ (1 / 4 : ℝ)) / 4 :=
            div_le_div_of_nonneg_right hmul2 (by norm_num)
        _ = D * A * Real.sqrt n / 4 := by rw [hden_n]; ring
    have hsup_big : binaryRate D (binaryVariance B) ε Xconv ≤ Real.log ((sSup S : ℕ) : ℝ) := by
      have hsq2 : 4 * (|binaryRate D (binaryVariance B) ε Xconv| + 1) / (D * A) ≤ Real.sqrt n :=
        (le_max_right _ _).trans hsq_big
      have hmul := (div_le_iff₀ (mul_pos hD' hA)).mp hsq2
      have hcoeff_nn : 0 ≤ coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
        have : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1); positivity
      have hCrate_nn : 0 ≤ Crate * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hdist : (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ) = L * (n : ℝ) ^ (1 / 4 : ℝ) + Crate * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      have hDA_nn : 0 ≤ D * A * Real.sqrt n := by positivity
      linarith only [hlo, le_abs_self (binaryRate D (binaryVariance B) ε Xconv), hmul, hL_small, hcoeff_nn, hCrate_nn, hdist, hDA_nn,
        show Real.sqrt n * (D * A) = D * A * Real.sqrt n by ring]
    obtain ⟨x, hxX, hxm⟩ := binaryRate_exists_ge hD (hXconv Xconv le_rfl).2 hsup_big
    obtain ⟨hconv_x, hx1⟩ := hXconv x hxX
    obtain ⟨hx_inv, hxn⟩ := hinv_n (sSup S) hmax.1 x hx1 hxm
    change Real.log ((sSup S : ℕ) : ℝ) = binaryRate D (binaryVariance B) ε x at hxm
    have hx_le_Amax : x ≤ Amax * Real.sqrt n :=
      hx_inv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    have hrate_x := hrate n hn1 x hx1 hx_le_Amax
    have hx_ge_A4 : A / 4 * Real.sqrt n ≤ x := by
      have hcoeff_nn : 0 ≤ coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
        have : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1); positivity
      have hdist : (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ) = L * (n : ℝ) ^ (1 / 4 : ℝ) + Crate * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      have hDA_nn : 0 ≤ D * A * Real.sqrt n := by positivity
      have hDx : D * (A / 4 * Real.sqrt n) ≤ D * x := by
        have hring : D * (A / 4 * Real.sqrt n) = D * A * Real.sqrt n / 4 := by ring
        linarith only [hlo, hxm, (abs_le.mp hrate_x).2, hL_small, hcoeff_nn, hdist, hDA_nn, hring]
      exact le_of_mul_le_mul_left hDx hD'
    -- Apply `hconv_x` at `t = floorTVThresh s r`
    let s := x * Real.sqrt χ / Real.sqrt n
    let r := floorSelf b (binaryVariance W) x
    have hs_ge4 : s_star / 4 ≤ s := by
      have hs_eq' : s_star = A * Real.sqrt χ := by unfold A; field_simp [(Real.sqrt_pos.mpr hχ).ne']
      unfold s; rw [le_div_iff₀ (Real.sqrt_pos.mpr hn0), hs_eq']
      nlinarith [hx_ge_A4, Real.sqrt_nonneg χ]
    have hs_le_max : s ≤ Amax * Real.sqrt χ := by
      unfold s; rw [div_le_iff₀ (Real.sqrt_pos.mpr hn0)]
      nlinarith [hx_le_Amax, Real.sqrt_nonneg χ]
    have hr_a : a ≤ r := floorSelf_ge_a hVw hx1
    have hr_le1 : r ≤ 1 := (multiTesting_range _).2.le
    have ht_lo : t₀ ≤ floorTVThresh s r := by
      unfold t₀ floorTVThresh
      have hlogr_le : Real.log r ≤ 0 := Real.log_nonpos (ha0.trans_le hr_a).le hr_le1
      have hdiv_ge : 0 ≤ -Real.log r / s := div_nonneg (neg_nonneg.mpr hlogr_le) (by linarith)
      have ht0_neg : -|Real.log a| / (s_star / 4) - 1 ≤ 0 := by
        have : 0 ≤ |Real.log a| / (s_star / 4) := by positivity
        linarith [show -|Real.log a| / (s_star / 4) = -(|Real.log a| / (s_star / 4)) by ring]
      linarith [show s / 2 - Real.log r / s = s / 2 + (-Real.log r / s) by ring]
    have ht_hi : floorTVThresh s r ≤ Real.sqrt x := by
      unfold floorTVThresh
      have hlogr_ge : Real.log a ≤ Real.log r := Real.log_le_log ha0 hr_a
      have hneg_log : -Real.log r ≤ |Real.log a| := by linarith [neg_abs_le (Real.log a)]
      have hdiv : -Real.log r / s ≤ |Real.log a| / (s_star / 4) :=
        div_le_div₀ (abs_nonneg _) hneg_log (by positivity) hs_ge4
      have hsqx : Real.sqrt (A / 4) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
        rw [← sqrt_sqrt_eq_rpow_quarter hn0.le, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hx_ge_A4
      have hq1 : (Amax * Real.sqrt χ / 2 + |Real.log a| / (s_star / 4) + 1) / Real.sqrt (A / 4) ≤
          (n : ℝ) ^ (1 / 4 : ℝ) := by
        have := (le_max_left _ _).trans hq_big; linarith
      have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < A / 4))).mp hq1
      linarith [show s / 2 - Real.log r / s = s / 2 + (-Real.log r / s) by ring, hs_le_max, hdiv, hmul, hsqx]
    have htv_x := hconv_x hmax.1 hx_inv hxn hxm (floorTVThresh s r) ht_lo ht_hi
    have hH_le : floorTVH s r ≤ δ + Cconv / Real.sqrt x := by
      have hs0 : s ≠ 0 := (by linarith : 0 < s).ne'
      have htv_eq : floorTVH s r = stdNormalCDF (floorTVThresh s r) - r * stdNormalCDF (floorTVThresh s r - s) := by
        simp [floorTVH, hs0]
      rw [htv_eq]
      exact htv_x
    have hx_up := hconv_n x hx_ge_A4 hx_le_Amax hH_le
    have hD_up := mul_le_mul_of_nonneg_left hx_up hD'.le
    have hDβ_eq : D * (A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + Khi * (n : ℝ) ^ (1 / 4 : ℝ)) =
        D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + D * Khi * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← hDβ]; ring
    have hL_ge : D * Khi + Crate ≤ L := by
      unfold L; linarith [le_max_right (D * (Klo + 1) + Crate + Lach) (D * Khi + Crate)]
    have hL_mul := mul_le_mul_of_nonneg_right hL_ge hq_pos.le
    linarith [hxm, (abs_le.mp hrate_x).2, hD_up, hDβ_eq, hL_mul]
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 4(2) (MD, both randomized and deterministic)**: Keyless super-dispersion above the
missed-detection floor `δ > (1 - α)(1 - a)`. Establishes eventual attainment and the exact expansion
  `log M* = D A √n + (D c Φ(t_* - s_*)) / (2 √(A χ) a φ(t_* - s_*)) * n^(1/4) log n + O(n^(1/4))`,
where `s_* ∈ (0, s₀)` uniquely solves `floorMDH α s_* a = δ`, `A = s_* / √χ`, and `t_* = gaussQinv α`. -/
theorem keyless_above_floor_md.{u, v} {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]
    (rand : Bool) (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hDE : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hVb : 0 < binaryVariance B) (hVw : 0 < binaryVariance W)
    {ε α δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hα : 0 < α) (hα' : α < 1)
    (hδlo : (1 - α) * (1 - stdNormalCDF (Real.sqrt (binaryVariance B) * gaussQinv (1 - ε) /
      Real.sqrt (binaryVariance W))) < δ)
    (hδhi : δ < 1 - α) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    let b := Real.sqrt (binaryVariance B) * gaussQinv (1 - ε)
    let a := stdNormalCDF (b / Real.sqrt (binaryVariance W))
    let c := stdNormalPDF (b / Real.sqrt (binaryVariance W)) / (2 * Real.sqrt (binaryVariance W))
    let t_star := gaussQinv α
    let s₀ := t_star - gaussQinv (α + δ)
    ∃ s_star : ℝ, 0 < s_star ∧ s_star < s₀ ∧ floorMDH α s_star a = δ ∧
      let A := s_star / Real.sqrt χ
      let coeff := D * c * stdNormalCDF (t_star - s_star) /
        (2 * Real.sqrt (A * χ) * a * stdNormalPDF (t_star - s_star))
      0 < coeff ∧
      ∃ L > 0, ∀ᶠ n : ℕ in atTop,
        let S := {M | KeylessMeasure B W ε n
          (fun R => 1 - α - δ ≤ testingBeta rand α (iidDist (dmcRow W false) n) R) M}
        IsGreatest S (sSup S) ∧
        |Real.log ((sSup S : ℕ) : ℝ) -
          (D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n)| ≤
          L * (n : ℝ) ^ (1 / 4 : ℝ) := by
  intro D χ b a c t_star s₀
  have hχ : 0 < χ := chi_pos_of_ne (dmcRow W true) (dmcRow W false) hw hne
  have ha0 : 0 < a := (multiTesting_range _).1
  have ha1 : a < 1 := (multiTesting_range _).2
  have hc0 : 0 < c := div_pos (stdNormalPDF_pos _) (by positivity)
  have hδ0 : 0 < δ := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hα'.le) (sub_nonneg.mpr ha1.le)) hδlo
  obtain ⟨s_star, ⟨hs_pos, hs_lt, hs_eq⟩, _⟩ := floorMDH_unique_root hα hα' ha0 ha1 hδlo hδhi
  let A := s_star / Real.sqrt χ
  have hA : 0 < A := div_pos hs_pos (Real.sqrt_pos.mpr hχ)
  let Hs := a * stdNormalPDF (t_star - s_star)
  let Hr := -stdNormalCDF (t_star - s_star)
  have hHs : 0 < Hs := mul_pos ha0 (stdNormalPDF_pos _)
  have hHr : Hr < 0 := neg_lt_zero.mpr (multiTesting_range _).1
  have hD' : 0 < D := hD
  have hΦ_pos : 0 < stdNormalCDF (t_star - s_star) := (multiTesting_range _).1
  have hφ_pos : 0 < stdNormalPDF (t_star - s_star) := stdNormalPDF_pos _
  let coeff := D * c * stdNormalCDF (t_star - s_star) /
    (2 * Real.sqrt (A * χ) * a * stdNormalPDF (t_star - s_star))
  have hcoeff : 0 < coeff := by unfold coeff; positivity
  let β := (-Hr * c) / (2 * Real.sqrt (A * χ) * Hs)
  have hDβ : D * β = coeff := by unfold β Hr Hs coeff; ring
  refine ⟨s_star, hs_pos, hs_lt, hs_eq, hcoeff, ?_⟩
  have htay : ∀ {s r : ℝ}, |s - s_star| ≤ 1 → |r - a| ≤ 1 →
      |floorMDH α s r - (δ + Hs * (s - s_star) + Hr * (r - a))| ≤
        2 * ((s - s_star) ^ 2 + (r - a) ^ 2) := by
    intro s r _ _
    have h := floorMDH_taylor α s_star a s r ha0.le ha1.le
    rwa [hs_eq] at h
  -- Achievability
  obtain ⟨Cach, hCach, Lach, hLach, Wach, Nach, hWach, hNach, hach⟩ :=
    keyless_adaptive_md_compact rand B W hb hw hne hD hDE hVb hVw hε hε' hα hα'
      (half_pos hs_pos) (by linarith : s_star / 2 ≤ 2 * s_star)
  obtain ⟨Klo, hKlo, hach_step⟩ := superdispersion_ach_step hVw hχ hs_pos hHs hHr one_pos two_pos hCach htay Wach
  -- Converse
  let cover := fun (n : ℕ) (R : ProbDist (Fin n → Z)) =>
    1 - α - δ ≤ testingBeta rand α (iidDist (dmcRow W false) n) R
  have hg : 0 < s₀ / Real.sqrt χ := div_pos (multiShell_md_threshold hα hδ0 hδhi).1 (Real.sqrt_pos.mpr hχ)
  obtain ⟨Lkey, hLkey, hkey⟩ := keyedMD_thirdOrder rand petrov_berryEsseen_finite.{u} petrov_berryEsseen_finite.{v}
    B W hb hw hne hD hε hε' hα hδ0 hδhi
  obtain ⟨Ainv, hAinv, hinv⟩ := floor_inverse hD hVb hg cover
    ⟨Lkey, hLkey, hkey.mono fun n hn => ⟨hn.1, hn.2.1⟩⟩
  let Amax := max Ainv (2 * A)
  have hAmax : 0 < Amax := lt_max_of_lt_left hAinv
  obtain ⟨Cconv, hCconv, hconv⟩ := floor_md B W hb hw hD hDE hVb hVw hχ hε hε' hAinv hα hα'
  obtain ⟨Xconv, hXconv⟩ := eventually_atTop.mp (hconv.and (eventually_ge_atTop 1))
  obtain ⟨Khi, hKhi, hconv_step⟩ := superdispersion_conv_step (Amax := Amax) hVw hχ hs_pos hHs hHr one_pos two_pos
    hCconv hAmax htay (fun hr1 _ => (floorMDH_strictMono (ha0.trans_le hr1)).strictMonoOn _)
    (fun _ => (hasDerivAt_floorMDH_r α _ a).continuousAt) hs_eq
  obtain ⟨Crate, hCrate, hrate⟩ := binaryRate_sub_linear_le (D := D) (V := binaryVariance B)
    (ε := ε) (B := Amax) hVb hAmax
  let L := max (D * (Klo + 1) + Crate + Lach) (D * Khi + Crate) + 1
  refine ⟨L, by unfold L; positivity, ?_⟩
  have hsq_tend : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max Nach 2), hach_step, hinv, hconv_step,
    hsq_tend.eventually (eventually_ge_atTop (max (4 * max Xconv 1 / A)
      (4 * (|binaryRate D (binaryVariance B) ε Xconv| + 1) / (D * A)))),
    hq_tend.eventually (eventually_ge_atTop (4 * (L + Crate) / (D * A) + 1))]
    with n hn hach_n hinv_n hconv_n hsq_big hq_big
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hq_ge1 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num)
  have hden_n : Real.sqrt n = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← sq, rpow_quarter_sq hn0.le]
  let S := {M | KeylessMeasure B W ε n (cover n) M}
  have hN0 : cover n (iidDist (dmcRow W false) n) := by
    let P := iidDist (dmcRow W false) n
    have htv : finiteTV P.pmf P.pmf ≤ δ := by simpa [finiteTV] using hδ0.le
    change 1 - α - δ ≤ testingBeta rand α P P
    cases rand
    · exact betaAlpha_ge_of_finiteTV P P hα.le htv
    · exact randomizedBeta_ge_of_finiteTV P P hα.le htv
  have hmax : IsGreatest S (sSup S) := floor_maximum B W hε.le hε' hN0
  refine ⟨hmax, ?_⟩
  -- Lower bound
  let w := ⌊A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - Klo * (n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  obtain ⟨hw_Wach, hw1, hs_ge, hs_le, hw_le2A, hw_ge_target, hH_ach⟩ := hach_n
  obtain ⟨m, hm_log, hm_code⟩ := hach ((le_max_left _ _).trans hn) hw_Wach hs_ge hs_le
  change |Real.log m - binaryRate D (binaryVariance B) ε w| ≤ Lach at hm_log
  have hm_cov : KeylessMeasure B W ε n (cover n) m := by
    obtain ⟨hmp, enc, dec, herr, hcov⟩ := hm_code
    exact ⟨hmp, enc, dec, herr, by linarith⟩
  have hm_le_sup : Real.log m ≤ Real.log ((sSup S : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hm_code.1) (Nat.cast_le.mpr (hmax.2 hm_cov))
  have hrate_w := hrate n hn1 (w : ℝ) (Nat.one_le_cast.mpr hw1)
    (hw_le2A.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  have hlo : D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - L * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.log ((sSup S : ℕ) : ℝ) := by
    have h1 : D * (A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        D * (w : ℝ) := mul_le_mul_of_nonneg_left hw_ge_target hD'.le
    have hLach_q : Lach ≤ Lach * (n : ℝ) ^ (1 / 4 : ℝ) := le_mul_of_one_le_right hLach.le hq_ge1
    have hL_ge : D * (Klo + 1) + Crate + Lach ≤ L := by
      unfold L; linarith [le_max_left (D * (Klo + 1) + Crate + Lach) (D * Khi + Crate)]
    have hL_mul := mul_le_mul_of_nonneg_right hL_ge hq_pos.le
    have hDβ_eq : D * (A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ)) =
        D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n - D * (Klo + 1) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← hDβ]; ring
    linarith [hm_le_sup, (abs_le.mp hm_log).1, (abs_le.mp hrate_w).1, h1, hDβ_eq, hLach_q, hL_mul]
  -- Upper bound
  have hhi : Real.log ((sSup S : ℕ) : ℝ) ≤
      D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + L * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hL_small : (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ D * A * Real.sqrt n / 4 := by
      have hq2 : 4 * (L + Crate) / (D * A) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      have hmul := (div_le_iff₀ (mul_pos hD' hA)).mp hq2
      have hmul2 := mul_le_mul_of_nonneg_right hmul hq_pos.le
      calc
        (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ)
            = (4 * (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ)) / 4 := by ring
        _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) * (D * A) * (n : ℝ) ^ (1 / 4 : ℝ)) / 4 :=
            div_le_div_of_nonneg_right hmul2 (by norm_num)
        _ = D * A * Real.sqrt n / 4 := by rw [hden_n]; ring
    have hsup_big : binaryRate D (binaryVariance B) ε Xconv ≤ Real.log ((sSup S : ℕ) : ℝ) := by
      have hsq2 : 4 * (|binaryRate D (binaryVariance B) ε Xconv| + 1) / (D * A) ≤ Real.sqrt n :=
        (le_max_right _ _).trans hsq_big
      have hmul := (div_le_iff₀ (mul_pos hD' hA)).mp hsq2
      have hcoeff_nn : 0 ≤ coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
        have : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1); positivity
      have hCrate_nn : 0 ≤ Crate * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hdist : (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ) = L * (n : ℝ) ^ (1 / 4 : ℝ) + Crate * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      have hDA_nn : 0 ≤ D * A * Real.sqrt n := by positivity
      linarith only [hlo, le_abs_self (binaryRate D (binaryVariance B) ε Xconv), hmul, hL_small, hcoeff_nn, hCrate_nn, hdist, hDA_nn,
        show Real.sqrt n * (D * A) = D * A * Real.sqrt n by ring]
    obtain ⟨x, hxX, hxm⟩ := binaryRate_exists_ge hD (hXconv Xconv le_rfl).2 hsup_big
    obtain ⟨hconv_x, hx1⟩ := hXconv x hxX
    obtain ⟨hx_inv, hxn⟩ := hinv_n (sSup S) hmax.1 x hx1 hxm
    change Real.log ((sSup S : ℕ) : ℝ) = binaryRate D (binaryVariance B) ε x at hxm
    have hx_le_Amax : x ≤ Amax * Real.sqrt n :=
      hx_inv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    have hrate_x := hrate n hn1 x hx1 hx_le_Amax
    have hx_ge_A4 : A / 4 * Real.sqrt n ≤ x := by
      have hcoeff_nn : 0 ≤ coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n := by
        have : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1); positivity
      have hdist : (L + Crate) * (n : ℝ) ^ (1 / 4 : ℝ) = L * (n : ℝ) ^ (1 / 4 : ℝ) + Crate * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      have hDA_nn : 0 ≤ D * A * Real.sqrt n := by positivity
      have hDx : D * (A / 4 * Real.sqrt n) ≤ D * x := by
        have hring : D * (A / 4 * Real.sqrt n) = D * A * Real.sqrt n / 4 := by ring
        linarith only [hlo, hxm, (abs_le.mp hrate_x).2, hL_small, hcoeff_nn, hdist, hDA_nn, hring]
      exact le_of_mul_le_mul_left hDx hD'
    have hmd_x := hconv_x rand hmax.1 hx_inv hxn hxm
    have hH_le : floorMDH α (x * Real.sqrt χ / Real.sqrt n) (floorSelf b (binaryVariance W) x) ≤
        δ + Cconv / Real.sqrt x := by
      unfold floorMDH; linarith
    have hx_up := hconv_n x hx_ge_A4 hx_le_Amax hH_le
    have hD_up := mul_le_mul_of_nonneg_left hx_up hD'.le
    have hDβ_eq : D * (A * Real.sqrt n + β * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + Khi * (n : ℝ) ^ (1 / 4 : ℝ)) =
        D * A * Real.sqrt n + coeff * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + D * Khi * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← hDβ]; ring
    have hL_ge : D * Khi + Crate ≤ L := by
      unfold L; linarith [le_max_right (D * (Klo + 1) + Crate + Lach) (D * Khi + Crate)]
    have hL_mul := mul_le_mul_of_nonneg_right hL_ge hq_pos.le
    linarith [hxm, (abs_le.mp hrate_x).2, hD_up, hDβ_eq, hL_mul]
  rw [abs_le]
  constructor <;> linarith

end

open Lean in
run_cmd do
  for decl in [``keyless_above_floor_tv, ``keyless_above_floor_md] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
