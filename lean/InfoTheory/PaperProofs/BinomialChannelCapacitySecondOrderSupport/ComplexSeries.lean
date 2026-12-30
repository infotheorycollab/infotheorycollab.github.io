import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Elementary

/-! # Binomial-to-Poisson convergence of weighted sums, uniformly on complex disks -/

open Filter Topology
open scoped BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-- `C(n,s) (z/n)^s (1-z/n)^(n-s)` for complex `z`. -/
noncomputable def Tc (n s : ℕ) (z : ℂ) : ℂ :=
  (n.choose s : ℂ) * (z / n) ^ s * (1 - z / n) ^ (n - s)

/-- `e^{-z} z^s/s!` for complex `z`. -/
noncomputable def kc (s : ℕ) (z : ℂ) : ℂ := Complex.exp (-z) * z ^ s / (s ! : ℂ)

lemma Tc_ofReal (n s : ℕ) (x : ℝ) : Tc n s (x : ℂ) = ((binW n (x / n) s : ℝ) : ℂ) := by
  unfold Tc binW; push_cast; ring

lemma kc_ofReal (s : ℕ) (x : ℝ) : kc s (x : ℂ) = ((kk s x : ℝ) : ℂ) := by
  unfold kc kk; push_cast; ring

/-- Taylor coefficients of `Tc n s`, with index shifted by `s`. -/
noncomputable def coN (n s j : ℕ) : ℝ :=
  (-1) ^ j * ((n.choose s : ℝ) * ((n - s).choose j : ℝ)) / (n : ℝ) ^ (s + j)

/-- Their limits `(-1)^j/(s! j!)`. -/
noncomputable def coL (s j : ℕ) : ℝ := (-1) ^ j / ((s ! : ℝ) * (j ! : ℝ))

lemma abs_coL (s j : ℕ) : |coL s j| = 1 / ((s ! : ℝ) * (j ! : ℝ)) := by
  unfold coL
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

lemma abs_coN_le {n : ℕ} (hn : 1 ≤ n) (s j : ℕ) : |coN n s j| ≤ 1 / ((s ! : ℝ) * (j ! : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold coN
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ (s + j))]
  have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s ! := Nat.choose_le_pow_div s n
  have h2 : ((n - s).choose j : ℝ) ≤ (n : ℝ) ^ j / j ! := by
    refine (Nat.choose_le_pow_div j (n - s)).trans ?_
    gcongr; omega
  rw [div_le_iff₀ (by positivity)]
  calc (n.choose s : ℝ) * ((n - s).choose j : ℝ) ≤ ((n : ℝ) ^ s / s !) * ((n : ℝ) ^ j / j !) := by
        gcongr
    _ = _ := by rw [pow_add]; field_simp

lemma tendsto_coN (s j : ℕ) : Tendsto (fun n => coN n s j) atTop (𝓝 (coL s j)) := by
  have h1 : Tendsto (fun n : ℕ => (n.choose (s + j) : ℝ) * (1 / (n : ℝ)) ^ (s + j)) atTop
      (𝓝 (1 ^ (s + j) / ((s + j) ! : ℝ))) := by
    apply ProbabilityTheory.tendsto_choose_mul_pow_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 := h1.const_mul ((-1 : ℝ) ^ j * ((s + j).choose s : ℝ))
  have e : (-1 : ℝ) ^ j * ((s + j).choose s : ℝ) * (1 ^ (s + j) / ((s + j) ! : ℝ)) = coL s j := by
    unfold coL
    rw [Nat.cast_add_choose ℝ, one_pow]; field_simp
  rw [e] at h2
  refine h2.congr fun n => ?_
  have h3 : (n.choose (s + j) : ℝ) * ((s + j).choose s : ℝ) =
      (n.choose s : ℝ) * ((n - s).choose j : ℝ) := by
    rcases le_or_gt (s + j) n with h | h
    · have := Nat.choose_mul (n := n) (Nat.le_add_right s j)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    · rw [Nat.choose_eq_zero_of_lt h]
      rcases le_or_gt s n with h4 | h4
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - s < j)]; simp
      · rw [Nat.choose_eq_zero_of_lt h4]; simp
  unfold coN
  rw [← h3, one_div, inv_pow]; ring

lemma hasSum_Tc {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (z : ℂ) :
    HasSum (fun j => (coN n s j : ℂ) * z ^ (s + j)) (Tc n s z) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : Tc n s z = ∑ j ∈ Finset.range (n - s + 1), (coN n s j : ℂ) * z ^ (s + j) := by
    unfold Tc coN
    have h1 : (1 - z / n) ^ (n - s) = (-(z / n) + 1) ^ (n - s) := by congr 1; ring
    rw [h1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [one_pow, mul_one, neg_pow, div_pow, div_pow, pow_add, pow_add]
    field_simp
  rw [h]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have : n - s < j := by simpa [Nat.lt_succ_iff] using hj
  simp [coN, Nat.choose_eq_zero_of_lt this]

lemma hasSum_kc (s : ℕ) (z : ℂ) : HasSum (fun j => (coL s j : ℂ) * z ^ (s + j)) (kc s z) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-z)).mul_left (z ^ s / (s ! : ℂ))
  rw [← Complex.exp_eq_exp_ℂ] at h
  have e : z ^ s / (s ! : ℂ) * Complex.exp (-z) = kc s z := by unfold kc; ring
  rw [e] at h
  refine h.congr_fun fun j => ?_
  unfold coL
  push_cast
  rw [neg_pow z, pow_add]
  have h1 : (s ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have h2 : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

/-- `M_s(R) = R^s e^R/s!`. -/
noncomputable def Ms (R : ℝ) (s : ℕ) : ℝ := R ^ s * Real.exp R / (s ! : ℝ)

lemma Ms_nonneg {R : ℝ} (hR : 0 ≤ R) (s : ℕ) : 0 ≤ Ms R s := by unfold Ms; positivity

lemma hasSum_Ms (R : ℝ) (s : ℕ) :
    HasSum (fun j => 1 / ((s ! : ℝ) * (j ! : ℝ)) * R ^ (s + j)) (Ms R s) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) R).mul_left (R ^ s / (s ! : ℝ))
  rw [← Real.exp_eq_exp_ℝ] at h
  have e : R ^ s / (s ! : ℝ) * Real.exp R = Ms R s := by unfold Ms; ring
  rw [e] at h
  refine h.congr_fun fun j => ?_
  rw [pow_add]; field_simp

lemma norm_term_le {c : ℝ} {w : ℂ} {R b : ℝ} (hw : ‖w‖ ≤ R) (hc : |c| ≤ b) (k : ℕ) :
    ‖(c : ℂ) * w ^ k‖ ≤ b * R ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hw k) (by positivity)
    ((abs_nonneg _).trans hc)

lemma norm_Tc_le {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖Tc n s z‖ ≤ Ms R s :=
  (hasSum_Tc hn s z).norm_le_of_bounded (hasSum_Ms R s) fun j =>
    norm_term_le hz (abs_coN_le hn s j) (s + j)

lemma norm_kc_le (s : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : ‖kc s z‖ ≤ Ms R s :=
  (hasSum_kc s z).norm_le_of_bounded (hasSum_Ms R s) fun j =>
    norm_term_le hz (abs_coL s j).le (s + j)

/-- The uniform distance bound between `Tc n s` and `kc s` on `|z| ≤ R`. -/
noncomputable def dl (R : ℝ) (s n : ℕ) : ℝ := ∑' j, |coN n s j - coL s j| * R ^ (s + j)

lemma summable_dl {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) (s : ℕ) :
    Summable fun j => |coN n s j - coL s j| * R ^ (s + j) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((hasSum_Ms R s).summable.mul_left 2)
  have : |coN n s j - coL s j| ≤ 2 * (1 / ((s ! : ℝ) * (j ! : ℝ))) := by
    have h1 := abs_coN_le hn s j
    have h2 := (abs_coL s j).le
    linarith [abs_sub (coN n s j) (coL s j)]
  calc _ ≤ 2 * (1 / ((s ! : ℝ) * (j ! : ℝ))) * R ^ (s + j) := by gcongr
    _ = _ := by ring

lemma dl_nonneg {R : ℝ} (hR : 0 ≤ R) (s n : ℕ) : 0 ≤ dl R s n :=
  tsum_nonneg fun j => by positivity

lemma dl_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) (s : ℕ) : dl R s n ≤ 2 * Ms R s := by
  rw [← ((hasSum_Ms R s).mul_left 2).tsum_eq]
  refine (summable_dl hn hR s).tsum_le_tsum (fun j => ?_) ((hasSum_Ms R s).summable.mul_left 2)
  have : |coN n s j - coL s j| ≤ 2 * (1 / ((s ! : ℝ) * (j ! : ℝ))) := by
    have h1 := abs_coN_le hn s j
    have h2 := (abs_coL s j).le
    linarith [abs_sub (coN n s j) (coL s j)]
  calc _ ≤ 2 * (1 / ((s ! : ℝ) * (j ! : ℝ))) * R ^ (s + j) := by gcongr
    _ = _ := by ring

lemma tendsto_dl {R : ℝ} (hR : 0 ≤ R) (s : ℕ) : Tendsto (dl R s) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n : ℕ) j => |coN n s j - coL s j| * R ^ (s + j)) (g := fun _ => 0)
    (bound := fun j => 2 * (1 / ((s ! : ℝ) * (j ! : ℝ)) * R ^ (s + j)))
    ((hasSum_Ms R s).summable.mul_left 2) (fun j => ?_) ?_
  · simp only [tsum_zero] at h; exact h
  · have := (((tendsto_coN s j).sub_const (coL s j)).abs).mul_const (R ^ (s + j))
    simpa using this
  · filter_upwards [eventually_ge_atTop 1] with n hn j
    rw [Real.norm_of_nonneg (by positivity)]
    have : |coN n s j - coL s j| ≤ 2 * (1 / ((s ! : ℝ) * (j ! : ℝ))) := by
      have h1 := abs_coN_le hn s j
      have h2 := (abs_coL s j).le
      linarith [abs_sub (coN n s j) (coL s j)]
    calc _ ≤ 2 * (1 / ((s ! : ℝ) * (j ! : ℝ))) * R ^ (s + j) := by gcongr
      _ = _ := by ring

lemma norm_Tc_sub_kc_le {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖Tc n s z - kc s z‖ ≤ dl R s n := by
  refine ((hasSum_Tc hn s z).sub (hasSum_kc s z)).norm_le_of_bounded (summable_dl hn hR s).hasSum
    fun j => ?_
  rw [← sub_mul, ← Complex.ofReal_sub]
  exact norm_term_le hz le_rfl (s + j)

lemma summable_sq_Ms (R : ℝ) : Summable fun s : ℕ => ((s : ℝ) + 1) ^ 2 * Ms R s := by
  have h0 := Real.summable_pow_div_factorial R
  have h1 : Summable fun s : ℕ => (s : ℝ) * (R ^ s / s !) := by
    rw [← summable_nat_add_iff 1]
    refine (h0.mul_left R).congr fun s => ?_
    rw [Nat.factorial_succ]; push_cast
    have : (s : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 : Summable fun s : ℕ => (s : ℝ) * ((s : ℝ) * (R ^ s / s !)) := by
    rw [← summable_nat_add_iff 1]
    refine ((h1.add h0).mul_left R).congr fun s => ?_
    rw [Nat.factorial_succ]; push_cast
    have : (s : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ((h2.add ((h1.mul_left 2).add h0)).mul_right (Real.exp R)).congr fun s => ?_
  unfold Ms; ring

/-- Weighted Poisson series `∑_s b_s k_s(z)`. -/
noncomputable def Kser (b : ℕ → ℝ) (z : ℂ) : ℂ := ∑' s, kc s z * (b s : ℂ)

lemma norm_mul_coef_le {w : ℂ} {b M B : ℝ} {s : ℕ} (hw : ‖w‖ ≤ M) (hM : 0 ≤ M)
    (hb : |b| ≤ B * ((s : ℝ) + 1) ^ 2) : ‖w * (b : ℂ)‖ ≤ B * (((s : ℝ) + 1) ^ 2 * M) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖w‖ * |b| ≤ M * (B * ((s : ℝ) + 1) ^ 2) := by gcongr
    _ = _ := by ring

lemma summable_Kser {b : ℕ → ℝ} {B : ℝ} (hb : ∀ s, |b s| ≤ B * ((s : ℝ) + 1) ^ 2) (z : ℂ) :
    Summable fun s => kc s z * (b s : ℂ) :=
  Summable.of_norm_bounded ((summable_sq_Ms ‖z‖).mul_left B) fun s =>
    norm_mul_coef_le (norm_kc_le s le_rfl) (Ms_nonneg (norm_nonneg _) s) (hb s)

/-- **Tannery's theorem on disks**: if `|b_{n,s}| ≤ B (s+1)²` and `b_{n,s} → b_s`, then
`∑_{s ≤ n} b_{n,s} C(n,s)(z/n)^s(1-z/n)^{n-s} → ∑_s b_s e^{-z}z^s/s!` uniformly on `|z| ≤ R`. -/
theorem unif_series {b : ℕ → ℕ → ℝ} {bL : ℕ → ℝ} {B : ℝ}
    (hb : ∀ n s, s ≤ n → |b n s| ≤ B * ((s : ℝ) + 1) ^ 2)
    (hL : ∀ s, |bL s| ≤ B * ((s : ℝ) + 1) ^ 2)
    (hlim : ∀ s, Tendsto (fun n => b n s) atTop (𝓝 (bL s))) {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ R →
      ‖∑ s ∈ Finset.range (n + 1), Tc n s z * (b n s : ℂ) - Kser bL z‖ ≤ δ n := by
  have hB : 0 ≤ B := by have := (abs_nonneg _).trans (hL 0); simpa using this
  set E : ℕ → ℕ → ℝ := fun n s =>
    if s ≤ n then dl R s n * (B * ((s : ℝ) + 1) ^ 2) + Ms R s * |b n s - bL s|
      else B * (((s : ℝ) + 1) ^ 2 * Ms R s) with hE
  have hM := fun s => Ms_nonneg hR s
  have hEb : ∀ n, 1 ≤ n → ∀ s, 0 ≤ E n s ∧ E n s ≤ 4 * B * (((s : ℝ) + 1) ^ 2 * Ms R s) := by
    intro n hn s
    have hp : 0 ≤ B * (((s : ℝ) + 1) ^ 2 * Ms R s) := by have := hM s; positivity
    simp only [hE]
    split_ifs with h
    · have h1 := dl_nonneg hR s n
      have h2 := dl_le hn hR s
      have h3 : |b n s - bL s| ≤ 2 * (B * ((s : ℝ) + 1) ^ 2) := by
        linarith [abs_sub (b n s) (bL s), hb n s h, hL s]
      constructor
      · have := hM s; positivity
      · calc dl R s n * (B * ((s : ℝ) + 1) ^ 2) + Ms R s * |b n s - bL s|
            ≤ (2 * Ms R s) * (B * ((s : ℝ) + 1) ^ 2) + Ms R s * (2 * (B * ((s : ℝ) + 1) ^ 2)) := by
              gcongr; exact hM s
          _ = _ := by ring
    · exact ⟨hp, by nlinarith⟩
  have hsum : Summable fun s : ℕ => 4 * B * (((s : ℝ) + 1) ^ 2 * Ms R s) :=
    (summable_sq_Ms R).mul_left _
  have hEs : ∀ n, 1 ≤ n → Summable (E n) := fun n hn =>
    Summable.of_nonneg_of_le (fun s => (hEb n hn s).1) (fun s => (hEb n hn s).2) hsum
  refine ⟨fun n => ∑' s, E n s, ?_, fun n hn z hz => ?_⟩
  · have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := E) (g := fun _ => 0)
      (bound := fun s : ℕ => 4 * B * (((s : ℝ) + 1) ^ 2 * Ms R s)) hsum (fun s => ?_) ?_
    · simpa using h
    · have h1 : Tendsto (fun n => dl R s n * (B * ((s : ℝ) + 1) ^ 2) + Ms R s * |b n s - bL s|)
          atTop (𝓝 0) := by
        have := ((tendsto_dl hR s).mul_const (B * ((s : ℝ) + 1) ^ 2)).add
          ((((hlim s).sub_const (bL s)).abs).const_mul (Ms R s))
        simpa using this
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop s] with n hn
      simp [hE, hn]
    · filter_upwards [eventually_ge_atTop 1] with n hn s
      rw [Real.norm_of_nonneg (hEb n hn s).1]; exact (hEb n hn s).2
  · have h1 : HasSum (fun s => Tc n s z * (b n s : ℂ))
        (∑ s ∈ Finset.range (n + 1), Tc n s z * (b n s : ℂ)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro s hs
      have : n < s := by simpa [Nat.lt_succ_iff] using hs
      simp [Tc, Nat.choose_eq_zero_of_lt this]
    refine (h1.sub (summable_Kser hL z).hasSum).norm_le_of_bounded (hEs n hn).hasSum fun s => ?_
    simp only [hE]
    split_ifs with h
    · have e : Tc n s z * (b n s : ℂ) - kc s z * (bL s : ℂ) =
          (Tc n s z - kc s z) * (b n s : ℂ) + kc s z * ((b n s - bL s : ℝ) : ℂ) := by
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (norm_Tc_sub_kc_le hn s hR hz) (hb n s h) (abs_nonneg _) (dl_nonneg hR s n)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (norm_kc_le s hz) (abs_nonneg _)
    · have : n < s := not_le.1 h
      rw [show Tc n s z = 0 by simp [Tc, Nat.choose_eq_zero_of_lt this], zero_mul, zero_sub,
        norm_neg]
      exact norm_mul_coef_le (norm_kc_le s hz) (hM s) (hL s)

/-- `Kser b` is entire for `b` of at most quadratic growth. -/
theorem differentiable_Kser {b : ℕ → ℝ} {B : ℝ} (hb : ∀ s, |b s| ≤ B * ((s : ℝ) + 1) ^ 2) :
    Differentiable ℂ (Kser b) := by
  intro z
  have hR : (0 : ℝ) ≤ ‖z‖ + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := unif_series (b := fun _ s => b s) (fun _ s _ => hb s) hb
    (fun s => tendsto_const_nhds) hR
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖z‖ + 1)) := Metric.isOpen_ball
  have h1 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) z => ∑ s ∈ Finset.range (n + 1), Tc n s z * (b s : ℂ)) (Kser b) atTop
      (Metric.ball (0 : ℂ) (‖z‖ + 1)) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hn hn1 w hw
    rw [dist_comm, dist_eq_norm]
    exact (h n hn1 w (by simpa using (mem_ball_zero_iff.1 hw).le)).trans_lt hn
  have h2 := h1.differentiableOn (Eventually.of_forall fun n => by unfold Tc; fun_prop) hU
  exact (h2 z (by simp)).differentiableAt (hU.mem_nhds (by simp))

lemma Kser_ofReal (b : ℕ → ℝ) (x : ℝ) : Kser b (x : ℂ) = ((∑' s, kk s x * b s : ℝ) : ℂ) := by
  unfold Kser
  rw [Complex.ofReal_tsum]
  congr 1; ext s; rw [kc_ofReal]; push_cast; ring

lemma continuous_tsum_kk {b : ℕ → ℝ} {B : ℝ} (hb : ∀ s, |b s| ≤ B * ((s : ℝ) + 1) ^ 2) :
    Continuous fun x : ℝ => ∑' s, kk s x * b s := by
  have h : (fun x : ℝ => ∑' s, kk s x * b s) = fun x : ℝ => (Kser b (x : ℂ)).re := by
    ext x; rw [Kser_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp ((differentiable_Kser hb).continuous.comp Complex.continuous_ofReal)

lemma summable_kk_mul {b : ℕ → ℝ} {B : ℝ} (hb : ∀ s, |b s| ≤ B * ((s : ℝ) + 1) ^ 2) (x : ℝ) :
    Summable fun s => kk s x * b s := by
  have h := summable_Kser hb (x : ℂ)
  have h2 : (fun s => kc s (x : ℂ) * (b s : ℂ)) = fun s => ((kk s x * b s : ℝ) : ℂ) := by
    ext s; rw [kc_ofReal]; push_cast; ring
  rw [h2] at h
  exact Complex.summable_ofReal.1 h

/-- Real form of `unif_series` on `[0,X]`. -/
theorem unif_series_real {b : ℕ → ℕ → ℝ} {bL : ℕ → ℝ} {B : ℝ}
    (hb : ∀ n s, s ≤ n → |b n s| ≤ B * ((s : ℝ) + 1) ^ 2)
    (hL : ∀ s, |bL s| ≤ B * ((s : ℝ) + 1) ^ 2)
    (hlim : ∀ s, Tendsto (fun n => b n s) atTop (𝓝 (bL s))) {X : ℝ} (hX : 0 ≤ X) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n, 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      |∑ s ∈ Finset.range (n + 1), binW n (x / n) s * b n s - ∑' s, kk s x * bL s| ≤ δ n := by
  obtain ⟨δ, hδ, h⟩ := unif_series hb hL hlim hX
  refine ⟨δ, hδ, fun n hn x hx0 hx => ?_⟩
  have h1 := h n hn (x : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hx0])
  rw [Kser_ofReal] at h1
  have e : ∑ s ∈ Finset.range (n + 1), Tc n s (x : ℂ) * (b n s : ℂ) =
      ((∑ s ∈ Finset.range (n + 1), binW n (x / n) s * b n s : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun s _ => by rw [Tc_ofReal]
  rwa [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
