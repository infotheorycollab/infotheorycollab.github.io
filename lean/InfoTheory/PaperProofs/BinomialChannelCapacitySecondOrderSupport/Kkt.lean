import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Uniform
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Limits

/-! # Proposition 2: the Poisson optimality conditions -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-- The Poisson slack function `G(x) = r(x) + ∑_s ln(Kσ(s)/d_s) k_s(x)`. -/
noncomputable def Gst (σ : Measure ℝ) (x : ℝ) : ℝ :=
  rr x + ∑' s : ℕ, kk s x * Real.log (Kop σ s / dd s)

/-- `σ` is the left endpoint limit of the priors `π_n`. -/
structure IsLim (π : ℕ → Measure ℝ) (σ : Measure ℝ) : Prop where
  cap : ∀ n : ℕ, 1 ≤ n → IsCapAch n (π n)
  mem : MemM σ
  fin : FF σ ≠ ⊤
  left : VagueTendsto (fun n => imL n (nuStar n (π n))) atTop σ
  outs : ∀ s : ℕ, Tendsto (fun n => aa n (π n) s) atTop (𝓝 (Kop σ s))

variable {π : ℕ → Measure ℝ} {σ : Measure ℝ}

/-! ### Bounds for the limiting outputs -/

lemma IsLim.Kop_zero (h : IsLim π σ) : Kop σ 0 = 1 := by
  refine tendsto_nhds_unique (h.outs 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (aa_zero hn (h.cap n hn)).symm

lemma IsLim.Kop_ge (h : IsLim π σ) (s : ℕ) :
    Real.exp (-(24 * √((s : ℝ) + 1) * Real.log ((s : ℝ) + 2))) ≤ Kop σ s := by
  refine ge_of_tendsto (h.outs s) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * s))] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hn2 : 2 * s ≤ n := le_of_max_le_right hn
  have hp := aa_pos hn1 (h.cap n hn1) (show s ≤ n by omega)
  rw [← Real.le_log_iff_exp_le hp]
  linarith [neg_log_aa_left hn1 (h.cap n hn1) hn2]

lemma IsLim.Kop_pos (h : IsLim π σ) (s : ℕ) :
    0 < Kop σ s := (Real.exp_pos _).trans_le (h.Kop_ge s)

lemma IsLim.Kop_le (h : IsLim π σ) (s : ℕ) :
    Kop σ s ≤ 42 := by
  refine le_of_tendsto (h.outs s) ?_
  filter_upwards [eventually_ge_atTop (max 1 s)] with n hn
  exact aa_le (le_of_max_le_left hn) (h.cap n (le_of_max_le_left hn)) (le_of_max_le_right hn)

lemma IsLim.neg_log_le (h : IsLim π σ) (s : ℕ) :
    -Real.log (Kop σ s) ≤ 24 * √((s : ℝ) + 1) * Real.log ((s : ℝ) + 2) := by
  have := (Real.le_log_iff_exp_le (h.Kop_pos s)).2 (h.Kop_ge s)
  linarith

/-! ### The limiting coefficients -/

/-- `β_s = -ln s! - ln Kσ(s)`. -/
noncomputable def betL (σ : Measure ℝ) (s : ℕ) : ℝ := -Real.log (s ! : ℝ) - Real.log (Kop σ s)

/-- `β_{n,s}` with a dummy value at `n = 0`. -/
noncomputable def betn' (π : ℕ → Measure ℝ) (n s : ℕ) : ℝ := if 1 ≤ n then betn n (π n) s else 0

lemma IsLim.abs_betn'_le (h : IsLim π σ) (n s : ℕ)
    (hs : s ≤ n) : |betn' π n s| ≤ 31 * ((s : ℝ) + 1) ^ 2 := by
  unfold betn'
  split_ifs with hn
  · exact abs_betn_le hn (h.cap n hn) hs
  · rw [abs_zero]; positivity

lemma IsLim.tendsto_betn' (h : IsLim π σ) (s : ℕ) :
    Tendsto (fun n => betn' π n s) atTop (𝓝 (betL σ s)) := by
  have hf : (0 : ℝ) < (s ! : ℝ) := by positivity
  have h1 : Tendsto (fun n : ℕ => (n.choose s : ℝ) / (n : ℝ) ^ s) atTop (𝓝 (1 / (s ! : ℝ))) := by
    have := tendsto_coN s 0
    simpa [coN, coL] using this
  have h2 := (h1.log (by positivity)).sub ((h.outs s).log (h.Kop_pos s).ne')
  rw [one_div, Real.log_inv] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [betn', hn, betn]

lemma IsLim.abs_betL_le (h : IsLim π σ) (s : ℕ) :
    |betL σ s| ≤ 31 * ((s : ℝ) + 1) ^ 2 := by
  refine le_of_tendsto (h.tendsto_betn' s).abs ?_
  filter_upwards [eventually_ge_atTop s] with n hn using h.abs_betn'_le n s hn

/-! ### Poisson means -/

lemma poisson_mean_of {b : ℕ → ℝ} {B : ℝ} (hb : ∀ s, |b s| ≤ B * ((s : ℝ) + 1) ^ 2) {x L : ℝ}
    (hx : 0 ≤ x)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * b s = L) :
    ∑' s, kk s x * b s = L := by
  obtain ⟨δ, hδ, hu⟩ := unif_series_real (b := fun _ => b) (fun _ s _ => hb s) hb
    (fun s => tendsto_const_nhds) hx
  have h1 : Tendsto (fun _ : ℕ => L - ∑' s, kk s x * b s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hδ
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := hu n hn x hx le_rfl
    rwa [h n hn] at this
  linarith [tendsto_nhds_unique h1 tendsto_const_nhds]

lemma one_le_sq (s : ℕ) : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 2 :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])

lemma tsum_kk {x : ℝ} (hx : 0 ≤ x) : ∑' s, kk s x = 1 := by
  have := poisson_mean_of (b := fun _ => 1) (B := 1) (fun s => by simpa using one_le_sq s) hx
    (L := 1) fun n _ => by simp [binW_sum]
  simpa using this

lemma abs_natCast_le (s : ℕ) : |(s : ℝ)| ≤ 1 * ((s : ℝ) + 1) ^ 2 := by
  rw [abs_of_nonneg (Nat.cast_nonneg s)]; nlinarith [Nat.cast_nonneg (α := ℝ) s]

lemma tsum_kk_mul_nat {x : ℝ} (hx : 0 ≤ x) : ∑' s : ℕ, kk s x * (s : ℝ) = x :=
  poisson_mean_of abs_natCast_le hx fun n hn => by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [binW_mean, mul_div_cancel₀ _ hn0]

/-! ### The second form of `G` -/

/-- The series defining `G` converges. -/
lemma IsLim.summable_log_ratio (h : IsLim π σ) (x : ℝ) :
    Summable fun s => kk s x * Real.log (Kop σ s / dd s) := by
  have s1 := summable_kk_mul (h.abs_betL_le) x
  have s2 := summable_kk_mul abs_hh_le x
  have s3 := summable_kk_mul abs_natCast_le x
  refine (((s3.mul_left (1 + Real.eulerMascheroniConstant)).sub s2).sub s1).congr fun s => ?_
  rw [Real.log_div (h.Kop_pos s).ne' (dd_pos s).ne']
  unfold dd betL
  rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]; ring

/-- `G(x) = -x ln x + x - ∑_s k_s(x) β_s`. -/
theorem IsLim.Gst_eq (h : IsLim π σ) {x : ℝ} (hx : 0 ≤ x) :
    Gst σ x = -(x * Real.log x) + x - ∑' s, kk s x * betL σ s := by
  have s1 := summable_kk_mul (h.abs_betL_le) x
  have s2 := summable_kk_mul abs_hh_le x
  have s3 := summable_kk_mul abs_natCast_le x
  have e : ∀ s, kk s x * Real.log (Kop σ s / dd s) =
      (1 + Real.eulerMascheroniConstant) * (kk s x * (s : ℝ)) - kk s x * hh s -
        kk s x * betL σ s := by
    intro s
    rw [Real.log_div (h.Kop_pos s).ne' (dd_pos s).ne']
    unfold dd betL
    rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]; ring
  unfold Gst
  simp_rw [e]
  rw [((s3.mul_left _).sub s2).tsum_sub s1, (s3.mul_left _).tsum_sub s2, tsum_mul_left,
    tsum_kk_mul_nat hx, rr_closed hx]
  unfold EhP; ring

/-- `G(x) = -∑_s k_s(x) ln (k_s(x)/Kσ(s))` for `x > 0`. -/
theorem IsLim.Gst_eq_entropy (h : IsLim π σ) {x : ℝ}
    (hx : 0 < x) : Gst σ x = -∑' s, kk s x * Real.log (kk s x / Kop σ s) := by
  have s1 := summable_kk_mul (h.abs_betL_le) x
  have s3 := summable_kk_mul abs_natCast_le x
  have s4 := summable_kk_mul (b := fun _ => 1) (B := 1) (fun s => by simpa using one_le_sq s) x
  have e : ∀ s, kk s x * Real.log (kk s x / Kop σ s) =
      Real.log x * (kk s x * (s : ℝ)) - x * (kk s x * 1) + kk s x * betL σ s := by
    intro s
    have hk : 0 < kk s x := by unfold kk; positivity
    rw [Real.log_div hk.ne' (h.Kop_pos s).ne']
    have : Real.log (kk s x) = -x + s * Real.log x - Real.log (s ! : ℝ) := by
      unfold kk
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (Real.exp_ne_zero _)
        (by positivity), Real.log_exp, Real.log_pow]
    rw [this]; unfold betL; ring
  simp_rw [e]
  rw [((s3.mul_left _).sub (s4.mul_left _)).tsum_add s1, (s3.mul_left _).tsum_sub (s4.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_kk_mul_nat hx.le, h.Gst_eq hx.le]
  simp only [mul_one, tsum_kk hx.le]; ring

lemma IsLim.continuousOn_Gst (h : IsLim π σ) :
    ContinuousOn (Gst σ) (Ici 0) := by
  have h1 : Continuous fun x : ℝ => -(x * Real.log x) + x - ∑' s, kk s x * betL σ s :=
    ((Real.continuous_mul_log.neg).add continuous_id).sub (continuous_tsum_kk (h.abs_betL_le))
  exact h1.continuousOn.congr fun x hx => h.Gst_eq hx

/-- `G` is real-analytic on `(0,∞)`. -/
theorem IsLim.analytic_Gst (h : IsLim π σ) :
    AnalyticOnNhd ℝ (Gst σ) (Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hd := differentiable_Kser (h.abs_betL_le)
  have h1 : AnalyticAt ℝ (fun x : ℝ => (Kser (betL σ) (x : ℂ)).re) x :=
    (hd.analyticAt (x : ℂ)).re_ofReal
  have h2 : AnalyticAt ℝ (fun x : ℝ => -(x * Real.log x) + x - (Kser (betL σ) (x : ℂ)).re) x :=
    (((analyticAt_id.mul (analyticAt_log hx0)).neg).add analyticAt_id).sub h1
  refine h2.congr ?_
  filter_upwards [Ioi_mem_nhds hx0] with y hy
  rw [h.Gst_eq (le_of_lt hy), Kser_ofReal, Complex.ofReal_re]

/-! ### The complex error term -/

/-- `e_n(z) = -(n-z) log(1-z/n) - z - (∑_s T_{n,s}(z) β_{n,s} - ∑_s k_s(z) β_s)`. -/
noncomputable def ern (π : ℕ → Measure ℝ) (σ : Measure ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  -((n : ℂ) - z) * Complex.log (1 - z / n) - z -
    (∑ s ∈ Finset.range (n + 1), Tc n s z * (betn' π n s : ℂ) - Kser (betL σ) z)

lemma log_part_le {r : ℝ} {n : ℕ} (hr : 0 ≤ r) (hn1 : 1 ≤ n) (hn : 2 * r ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ r) : ‖-((n : ℂ) - z) * Complex.log (1 - z / n) - z‖ ≤ 3 * r ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set w : ℂ := -(z / n) with hw
  have hwn : ‖w‖ = ‖z‖ / n := by rw [hw, norm_neg, norm_div, Complex.norm_natCast]
  have hw1 : ‖w‖ ≤ r / n := by rw [hwn]; gcongr
  have hw2 : r / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hl := Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)
  have h3 : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3' : 0 ≤ (1 - ‖w‖)⁻¹ := inv_nonneg.2 (by linarith)
  have h4 : ‖Complex.log (1 + w) - w‖ ≤ (r / n) ^ 2 := by
    refine hl.trans ?_
    calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ (r / n) ^ 2 * 2 / 2 := by gcongr
      _ = _ := by ring
  have e : -((n : ℂ) - z) * Complex.log (1 - z / n) - z =
      -(z ^ 2 / n) - ((n : ℂ) - z) * (Complex.log (1 + w) - w) := by
    have : 1 - z / n = 1 + w := by rw [hw]; ring
    rw [this, hw]; field_simp; ring
  rw [e]
  have h5 : ‖(n : ℂ) - z‖ ≤ 2 * n := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast]; linarith
  calc ‖-(z ^ 2 / n) - ((n : ℂ) - z) * (Complex.log (1 + w) - w)‖
      ≤ ‖-(z ^ 2 / n)‖ + ‖((n : ℂ) - z) * (Complex.log (1 + w) - w)‖ := norm_sub_le _ _
    _ ≤ r ^ 2 / n + 2 * n * (r / n) ^ 2 := by
        rw [norm_neg, norm_div, norm_pow, Complex.norm_natCast, norm_mul]
        gcongr
    _ = _ := by field_simp; ring

/-- `e_n → 0` uniformly on disks. -/
lemma IsLim.ern_unif (h : IsLim π σ) {r : ℝ}
    (hr : 0 ≤ r) : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n : ℕ, 1 ≤ n → 2 * r ≤ n →
      ∀ z : ℂ, ‖z‖ ≤ r → ‖ern π σ n z‖ ≤ δ n := by
  obtain ⟨δ, hδ, hu⟩ := unif_series (h.abs_betn'_le) (h.abs_betL_le) (h.tendsto_betn') hr
  refine ⟨fun n => 3 * r ^ 2 / n + δ n, ?_, fun n hn hn2 z hz => ?_⟩
  · simpa using (tendsto_const_div_atTop_nhds_zero_nat (3 * r ^ 2)).add hδ
  · unfold ern
    exact (norm_sub_le _ _).trans (add_le_add (log_part_le hr hn hn2 hz) (hu n hn z hz))

lemma ern_differentiableOn (h : IsLim π σ) {r : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) : DifferentiableOn ℂ (ern π σ n) (Metric.ball 0 r) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := differentiable_Kser (h.abs_betL_le)
  have hlog : DifferentiableOn ℂ (fun z : ℂ => Complex.log (1 - z / n)) (Metric.ball 0 r) := by
    refine DifferentiableOn.clog (by fun_prop) fun z hz => ?_
    refine Or.inl ?_
    have h1 : ‖z‖ < r := mem_ball_zero_iff.1 hz
    have h2 : (z / n).re < 1 := by
      refine (Complex.re_le_norm _).trans_lt ?_
      rw [norm_div, Complex.norm_natCast, div_lt_one hn0]; linarith
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hsum : Differentiable ℂ fun z =>
      ∑ s ∈ Finset.range (n + 1), Tc n s z * (betn' π n s : ℂ) := by unfold Tc; fun_prop
  unfold ern
  exact (((by fun_prop : Differentiable ℂ fun z : ℂ => -((n : ℂ) - z)).differentiableOn.mul hlog).sub
    differentiableOn_id).sub (hsum.sub hd).differentiableOn

/-- `C_n - D(Bin(n,x/n) ‖ Q_n^*) = G(x) + Re e_n(x)` for `0 ≤ x < n`. -/
lemma IsLim.slack_eq (h : IsLim π σ) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x < n) :
    Cap n - kl n (x / n) (out n (π n)) = Gst σ x + (ern π σ n (x : ℂ)).re := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : x / n < 1 := (div_lt_one hn0).2 h1
  rw [Cap_sub_kl hn (h.cap n hn) ⟨div_nonneg h0 hn0.le, hp1.le⟩, Gn_scaled hn (h.cap n hn) h0 h1,
    h.Gst_eq h0]
  have e : ern π σ n (x : ℂ) = ((-((n : ℝ) - x) * Real.log (1 - x / n) - x -
      (∑ s ∈ Finset.range (n + 1), binW n (x / n) s * betn n (π n) s -
        ∑' s, kk s x * betL σ s) : ℝ) : ℂ) := by
    unfold ern
    rw [Kser_ofReal]
    have : (1 : ℂ) - (x : ℂ) / n = ((1 - x / n : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_log (by linarith)]
    simp only [Tc_ofReal, betn', if_pos hn]
    push_cast; ring
  rw [e, Complex.ofReal_re]; ring

/-- **Uniform convergence on `[0,X]`.** -/
theorem IsLim.slack_unif (h : IsLim π σ) {X : ℝ}
    (hX : 0 ≤ X) :
    TendstoUniformlyOn (fun (n : ℕ) x => Cap n - kl n (x / n) (out n (π n))) (Gst σ) atTop
      (Icc 0 X) := by
  obtain ⟨δ, hδ, hu⟩ := h.ern_unif hX
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hδ.eventually (gt_mem_nhds hε), eventually_ge_atTop 1,
    eventually_gt_atTop ⌈2 * X⌉₊] with n h1 h2 h3 x hx
  have h4 : 2 * X < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast h3)
  rw [h.slack_eq h2 hx.1 (by linarith [hx.1, hx.2]), dist_comm, Real.dist_eq, add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans_lt ((hu n h2 h4.le x ?_).trans_lt h1)
  rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2

/-! ### Convergence of derivatives -/

lemma iteratedDeriv_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k f) U := by
  rw [iteratedDeriv_eq_iterate]
  exact ((hf.analyticOnNhd hU).iterated_deriv k).differentiableOn

lemma iteratedDeriv_re {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (k : ℕ) : ∀ x : ℝ, (x : ℂ) ∈ U →
      iteratedDeriv k (fun y : ℝ => (f y).re) x = (iteratedDeriv k f x).re := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hV : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ U :=
      Complex.continuous_ofReal.continuousAt (hU.mem_nhds hx)
    have hE : iteratedDeriv k (fun y : ℝ => (f y).re) =ᶠ[𝓝 x]
        fun y : ℝ => (iteratedDeriv k f y).re := hV.mono fun y hy => ih y hy
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hE.deriv_eq]
    have h1 := (iteratedDeriv_differentiableOn hU hf k).differentiableAt (hU.mem_nhds hx)
    exact h1.hasDerivAt.real_of_complex.deriv

lemma iteratedDeriv_unif {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) U)
    (h : TendstoLocallyUniformlyOn f (fun _ => 0) atTop U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (f n)) (fun _ => 0) atTop U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    have h1 := ih.deriv (hf.mono fun n hn => iteratedDeriv_differentiableOn hU hn k) hU
    have e : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by ext z; simp
    rw [e] at h1
    simpa only [iteratedDeriv_succ, Function.comp_def] using h1

/-- **Convergence of all derivatives** uniformly on compact subsets of `(0,∞)`. -/
theorem IsLim.slack_deriv_unif (h : IsLim π σ) (k : ℕ)
    {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun (n : ℕ) => iteratedDeriv k fun x => Cap n - kl n (x / n) (out n (π n)))
      (iteratedDeriv k (Gst σ)) atTop (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty (not_le.2 hab)]; exact tendstoUniformlyOn_empty
  have hb : 0 < b := ha.trans_le hab
  set U : Set ℂ := Metric.ball 0 (b + 1) with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hbig : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 2 * (b + 1) ≤ n :=
    (eventually_ge_atTop 1).and
      ((eventually_ge_atTop ⌈2 * (b + 1)⌉₊).mono fun n hn => Nat.ceil_le.1 hn)
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (ern π σ n) U :=
    hbig.mono fun n hn => ern_differentiableOn h hn.1 (by linarith [hn.2])
  obtain ⟨δ, hδ, hu⟩ := h.ern_unif (by linarith : 0 ≤ b + 1)
  have h0 : TendstoLocallyUniformlyOn (ern π σ) (fun _ => 0) atTop U := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds hε), hbig] with n h1 h2 z hz
    rw [dist_comm, dist_zero_right]
    exact (hu n h2.1 h2.2 z (mem_ball_zero_iff.1 hz).le).trans_lt h1
  have h1 := iteratedDeriv_unif hU hd h0 k
  have hK : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hKU : (fun x : ℝ => (x : ℂ)) '' Icc a b ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hUdef, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 h1 _ hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at h2 ⊢
  intro ε hε
  filter_upwards [h2 ε hε, hbig, hd] with n h3 h4 h5 x hx
  have hx0 : 0 < x := ha.trans_le hx.1
  have hxU : (x : ℂ) ∈ U := hKU ⟨x, hx, rfl⟩
  have hev : (fun x => Cap n - kl n (x / n) (out n (π n))) =ᶠ[𝓝 x]
      fun x => Gst σ x + (ern π σ n (x : ℂ)).re := by
    filter_upwards [Ioo_mem_nhds hx0 (by linarith [hx.2] : x < b + 1)] with y hy
    exact h.slack_eq h4.1 hy.1.le (by linarith [hy.2, h4.2])
  have c1 : ContDiffAt ℝ k (Gst σ) x := (h.analytic_Gst x hx0).contDiffAt
  have c2 : ContDiffAt ℝ k (fun y : ℝ => (ern π σ n (y : ℂ)).re) x :=
    ((h5.analyticOnNhd hU (x : ℂ) hxU).re_ofReal).contDiffAt
  have e : iteratedDeriv k (fun x => Cap n - kl n (x / n) (out n (π n))) x =
      iteratedDeriv k (Gst σ) x + (iteratedDeriv k (ern π σ n) (x : ℂ)).re := by
    rw [hev.iteratedDeriv_eq, ← iteratedDeriv_re hU h5 k x hxU]
    exact iteratedDeriv_add c1 c2
  rw [e, dist_comm, Real.dist_eq, add_sub_cancel_left]
  have h6 := h3 _ ⟨x, hx, rfl⟩
  rw [dist_comm, dist_zero_right] at h6
  exact (Complex.abs_re_le_norm _).trans_lt h6

/-! ### `G ≥ 0`, and `G = 0` on the support -/

lemma IsLim.slack_tendsto (h : IsLim π σ) {x : ℝ}
    (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => Gn n (π n) (x / n)) atTop (𝓝 (Gst σ x)) := by
  refine ((h.slack_unif hx).tendsto_at (right_mem_Icc.2 hx)).congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈x⌉₊] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact Cap_sub_kl hn (h.cap n hn) ⟨div_nonneg hx hn0.le, (div_le_one hn0).2 (Nat.ceil_le.1 hn2)⟩

theorem IsLim.Gst_nonneg (h : IsLim π σ) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ Gst σ x := by
  refine ge_of_tendsto (h.slack_tendsto hx) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈x⌉₊] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact Gn_nonneg hn (h.cap n hn) ⟨div_nonneg hx hn0.le, (div_le_one hn0).2 (Nat.ceil_le.1 hn2)⟩

/-- `G > 0` near `0`. -/
lemma IsLim.Gst_pos_near (h : IsLim π σ) {x : ℝ}
    (h0 : 0 < x) (h1 : x < c0) : 0 < Gst σ x := by
  refine (lower_pos h0 h1).trans_le (ge_of_tendsto (h.slack_tendsto h0.le) ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := c0_lt_one
  exact Gn_lower hn (h.cap n hn) h0.le (by linarith) (by linarith)

/-- A set avoided by the rescaled support is null for the endpoint image. -/
lemma imL_null {n : ℕ} {ν : Measure ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ p ∈ ν.support, (n : ℝ) * p ∉ S) : imL n (nuStar n ν) S = 0 := by
  unfold imL nuStar
  rw [Measure.map_apply (measurable_scale n) hS, Measure.smul_apply, smul_eq_mul]
  have : ν ((fun p => (n : ℝ) * p) ⁻¹' S) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (mem_ae_iff.1 ν.support_mem_ae)
    exact fun hp2 => h p hp2 hp
  rw [this, mul_zero]

/-- If `μ_n` eventually avoids an interval, the vague limit does. -/
lemma vague_null {μ : ℕ → Measure ℝ} (hσ : IsFiniteMeasureOnCompacts σ)
    (hv : VagueTendsto μ atTop σ) {x δ : ℝ}
    (h : ∀ᶠ n in atTop, μ n (Ioo (x - δ) (x + δ)) = 0) : σ (Ioo (x - δ) (x + δ)) = 0 := by
  set f : ℝ → ℝ := fun y => max 0 (δ - |y - x|) with hf
  have hfc : Continuous f := by fun_prop
  have hsupp : ∀ y, y ∉ Ioo (x - δ) (x + δ) → f y = 0 := by
    intro y hy
    refine max_eq_left ?_
    by_contra hcon
    have h2 : |y - x| < δ := by linarith [not_le.1 hcon]
    have := abs_lt.1 h2
    exact hy ⟨by linarith, by linarith⟩
  have hfs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_Icc (a := x - δ) (b := x + δ)) fun y hy =>
      hsupp y fun h => hy (Ioo_subset_Icc_self h)
  have h1 : ∫ y, f y ∂σ = 0 := by
    refine tendsto_nhds_unique (hv f hfc hfs) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with n hn
    refine (integral_eq_zero_of_ae ?_).symm
    have : ∀ᵐ y ∂(μ n), y ∉ Ioo (x - δ) (x + δ) := by
      rw [ae_iff]; convert hn using 2; ext y; simp
    exact this.mono fun y hy => hsupp y hy
  have h2 := (integral_eq_zero_iff_of_nonneg (fun y => le_max_left _ _)
    (hfc.integrable_of_hasCompactSupport hfs)).1 h1
  have h3 : ∀ᵐ y ∂σ, y ∉ Ioo (x - δ) (x + δ) := by
    filter_upwards [h2] with y hy hy2
    have : 0 < δ - |y - x| := by
      rw [sub_pos, abs_lt]; exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
    exact absurd hy (lt_max_of_lt_right this).ne'
  rw [ae_iff] at h3; convert h3 using 2; ext y; simp

lemma MemM.support_nonneg (hσ : MemM σ) {x : ℝ} (hx : x ∈ σ.support) : 0 ≤ x :=
  Measure.support_subset_of_isClosed isClosed_Ici (hσ.ae_nonneg) hx

theorem IsLim.Gst_eq_zero (h : IsLim π σ) {x : ℝ}
    (hx : x ∈ σ.support) : Gst σ x = 0 := by
  have hx0 := h.mem.support_nonneg hx
  by_contra hne
  have hpos : 0 < Gst σ x := lt_of_le_of_ne (h.Gst_nonneg hx0) (Ne.symm hne)
  have hc := (h.continuousOn_Gst x hx0).eventually (lt_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
  obtain ⟨δ, hδ, hc⟩ := hc
  have hu := h.slack_unif (by linarith : 0 ≤ x + δ)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  have hnull : ∀ᶠ n in atTop, imL n (nuStar n (π n)) (Ioo (x - δ) (x + δ)) = 0 := by
    filter_upwards [hu _ (half_pos hpos), eventually_ge_atTop 1] with n h1 hn
    refine imL_null measurableSet_Ioo fun p hp hpI => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨hp01, hG⟩ := Gn_eq_zero hn (h.cap n hn) hp
    have hy0 : 0 ≤ (n : ℝ) * p := mul_nonneg hn0.le hp01.1
    have h2 := h1 (n * p) ⟨hy0, hpI.2.le⟩
    rw [mul_div_cancel_left₀ _ hn0.ne', Cap_sub_kl hn (h.cap n hn) hp01, hG, Real.dist_eq,
      sub_zero] at h2
    have h3 : Gst σ x / 2 < Gst σ (n * p) := hc (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hpI.1], by linarith [hpI.2]⟩) hy0
    linarith [le_abs_self (Gst σ (n * p))]
  have h1 := vague_null h.mem.finite h.left hnull
  rw [Measure.mem_support_iff_forall] at hx
  exact (hx _ (Ioo_mem_nhds (by linarith) (by linarith))).ne' h1

/-! ### Structure of the support -/

/-- The support of `σ_*` is locally finite. -/
theorem IsLim.support_locallyFinite (h : IsLim π σ)
    (X : ℝ) : (σ.support ∩ Icc 0 X).Finite := by
  by_contra hinf
  have hinf' : (σ.support ∩ Icc c0 X).Infinite := by
    intro hf
    apply hinf
    refine (hf.union (finite_singleton (0 : ℝ))).subset fun x hx => ?_
    rcases hx.2.1.eq_or_lt with h0 | h0
    · exact Or.inr h0.symm
    · refine Or.inl ⟨hx.1, ?_, hx.2.2⟩
      by_contra hcon
      exact (h.Gst_pos_near h0 (not_le.1 hcon)).ne' (h.Gst_eq_zero hx.1)
  obtain ⟨z, hz, hacc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc inter_subset_right
  have hz0 : 0 < z := c0_pos.trans_le hz.1
  have hfreq : ∃ᶠ y in 𝓝[≠] z, Gst σ y = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc.mono fun y hy => h.Gst_eq_zero hy.1
  have hz2 := h.analytic_Gst.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Ioi hz0 hfreq
  have hc := c0_pos
  exact (h.Gst_pos_near (half_pos hc) (half_lt_self hc)).ne' (hz2 (half_pos hc))

lemma not_summable_dd : ¬Summable dd := by
  intro hs
  have h1 : Summable fun s : ℕ => 1 / ((s : ℝ) + 1) := by
    refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_) (hs.mul_left 10)
    have h2 := le_dd s
    have hp : 0 < √((s : ℝ) + 1) := by positivity
    have hle : √((s : ℝ) + 1) ≤ (s : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
    calc 1 / ((s : ℝ) + 1) ≤ 1 / √((s : ℝ) + 1) := by gcongr
      _ = 10 * (1 / (10 * √((s : ℝ) + 1))) := by field_simp
      _ ≤ _ := by gcongr
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  exact h1.congr fun s => by push_cast; rfl

/-- The support of `σ_*` is unbounded. -/
theorem IsLim.support_unbounded (h : IsLim π σ) : ¬BddAbove σ.support := by
  rintro ⟨X₀, hX₀⟩
  set X := max X₀ 0
  have hX0 : 0 ≤ X := le_max_right _ _
  have hfin := h.mem.finite
  have hae : ∀ᵐ x ∂σ, x ∈ Icc (0 : ℝ) X := by
    filter_upwards [h.mem.ae_nonneg, σ.support_mem_ae] with x h1 h2
    exact ⟨h1, (hX₀ h2).trans (le_max_left _ _)⟩
  have hfm : IsFiniteMeasure σ := by
    refine ⟨?_⟩
    have h := Measure.restrict_apply_univ (μ := σ) (Icc (0 : ℝ) X)
    rw [Measure.restrict_eq_self_of_ae_mem hae] at h
    rw [h]; exact isCompact_Icc.measure_lt_top
  have hK : ∀ s, Kop σ s ≤ σ.real univ * (X ^ s / (s ! : ℝ)) := by
    intro s
    have h1 := norm_integral_le_of_norm_le_const (μ := σ) (f := kk s) (C := X ^ s / (s ! : ℝ)) (by
      filter_upwards [hae] with x hx
      rw [Real.norm_of_nonneg (kk_nonneg s hx.1)]
      refine (kk_le_pow s hx.1).trans ?_
      have := hx.1; gcongr; exact hx.2)
    rw [mul_comm]
    exact (le_abs_self _).trans h1
  have hKs : Summable fun s => Kop σ s :=
    Summable.of_nonneg_of_le (fun s => Kop_nonneg h.mem.ae_nonneg s) hK
      ((Real.summable_pow_div_factorial X).mul_left _)
  have hHs := h.mem.FF_ne_top_iff.1 h.fin
  apply not_summable_dd
  refine Summable.of_nonneg_of_le (fun s => (dd_pos s).le) (fun s => ?_)
    ((hKs.mul_left 2).add (hHs.mul_left 2))
  have h1 := sqrt_sub_sq_le_Hent (Kop_nonneg h.mem.ae_nonneg s) (dd_pos s)
  have a := Real.mul_self_sqrt (Kop_nonneg h.mem.ae_nonneg s)
  have b := Real.mul_self_sqrt (dd_pos s).le
  nlinarith [sq_nonneg (2 * √(Kop σ s) - √(dd s))]

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
