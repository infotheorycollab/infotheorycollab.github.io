import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Rate
import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Lower
import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Reversal
import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Penalty

/-! The high-peak constant of the two-tap Poisson channel. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open Set Filter Topology
open scoped ENNReal NNReal

variable {l0 p0 p1 : ℝ}

/-- **The high-peak constant** `κ = log (max(p0,p1) ρ(p0,p1)) - (1/2) log (2 π e)`. -/
def kappa (p0 p1 : ℝ) : ℝ := constOf (max p0 p1) (perronRoot p0 p1)

/-- The error scale `A^{-1/8} log A`. -/
def err (A : ℝ) : ℝ := A ^ (-(1 / 8) : ℝ) * Real.log A

lemma le_ofReal_div {a : ℝ≥0∞} {z : ℝ} {n : ℕ} (hn : 0 < n) (h : a * n ≤ ENNReal.ofReal z) :
    a ≤ ENNReal.ofReal (z / n) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n))).mpr h

lemma ofReal_div_le {a : ℝ≥0∞} {z : ℝ} {n : ℕ} (hn : 0 < n) (h : ENNReal.ofReal z ≤ a * n) :
    ENNReal.ofReal (z / n) ≤ a := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  exact ENNReal.div_le_of_le_mul h

/-- **Dominant first tap** (`p1 ≤ p0`): two-sided bounds for every block length. -/
theorem capN_dominant (h0 : 0 < p0) (h1 : 0 ≤ p1) (h01 : p1 ≤ p0) (hl : 0 ≤ l0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A0 : ℝ, Real.exp 1 ≤ A0 ∧ ∀ A, A0 ≤ A → ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (1 / 2 * Real.log A + kappa p0 p1 - C / Real.sqrt A) ≤
          capN l0 p0 p1 A n ∧
        capN l0 p0 p1 A n ≤
          ENNReal.ofReal (1 / 2 * Real.log A + kappa p0 p1 + C / n + C * err A) := by
  obtain ⟨psi, h⟩ := exists_perronPair h0 h1
  have hk : kappa p0 p1 = constOf p0 (perronRoot p0 p1) := by unfold kappa; rw [max_eq_left h01]
  have hr := h.r_pos
  have hp0 := h.pos 0
  have hp1 := h.pos 1
  obtain ⟨C, hC, a0, ha0, hup⟩ := capN_le_rate h h0 h1 h01 hl
  set L := Real.log (psi 0) - Real.log (psi 1)
  have hL0 : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hp1 (h.le_zero h0 h1 ⟨zero_le_one, le_rfl⟩))
  set c := psi 0 / (perronRoot p0 p1 * psi 1) * lowConst l0 p0 with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ lowConst l0 p0 := by unfold lowConst; positivity
    positivity
  refine ⟨c + L + 2 * C, by positivity, max (Real.exp 1) (a0 ^ 8), le_max_left _ _,
    fun A hA n hn => ?_⟩
  obtain ⟨hA1, hA2⟩ := max_le_iff.mp hA
  have hApos : 0 < A := (Real.exp_pos 1).trans_le hA1
  have hlog : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hA1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsA := Real.sqrt_pos.mpr hApos
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (capN_ge h h0 h1 hl hApos hn)
    have h2 : c / Real.sqrt A ≤ (c + L + 2 * C) / Real.sqrt A := by gcongr; linarith
    rw [hk]; unfold constOf; linarith
  · set a := A ^ (1 / 8 : ℝ) with ha
    have hapos : 0 < a := Real.rpow_pos_of_pos hApos _
    have ha8 : a ^ 8 = A := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hApos.le]; norm_num
    have haa : a0 ≤ a := by
      refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hapos.le ?_
      rw [ha8]; exact hA2
    have hla : Real.log a = Real.log A / 8 := by rw [ha, Real.log_rpow hApos]; ring
    have hinv : 1 / a = A ^ (-(1 / 8) : ℝ) := by rw [ha, Real.rpow_neg hApos.le, one_div]
    have h2 := hup a haa n hn
    rw [ha8] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : (1 + Real.log a) / a ≤ 2 * err A := by
      have : (1 + Real.log a) / a = 1 / a * (1 + Real.log a) := by ring
      rw [this, hinv, hla]
      unfold err
      have h4 : 0 < A ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos hApos _
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hC
    have h5 : L / n ≤ (c + L + 2 * C) / n := by gcongr; linarith
    have h6 : 0 ≤ err A := by
      unfold err; have := Real.rpow_pos_of_pos hApos (-(1 / 8)); positivity
    have h7 : 0 ≤ (c + L) * err A := by positivity
    have e : (c + L + 2 * C) * err A = (c + L) * err A + C * (2 * err A) := by ring
    rw [hla] at h4
    rw [hla, hk, e]; linarith

lemma inv_sqrt_le_err {A : ℝ} (hA : Real.exp 1 ≤ A) : 1 / Real.sqrt A ≤ err A := by
  have hApos : 0 < A := (Real.exp_pos 1).trans_le hA
  have hA1 : 1 ≤ A := (Real.one_le_exp zero_le_one).trans hA
  have hlog : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hA
  have h2 : 1 / Real.sqrt A = A ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hApos.le, ← Real.sqrt_eq_rpow, one_div]
  have h3 : A ^ (-(1 / 2) : ℝ) ≤ A ^ (-(1 / 8) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have h4 : 0 < A ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos hApos _
  rw [h2]; unfold err; nlinarith

lemma err_le_log {A : ℝ} (hA : Real.exp 1 ≤ A) : 0 ≤ err A ∧ err A ≤ Real.log A := by
  have hApos : 0 < A := (Real.exp_pos 1).trans_le hA
  have hA1 : 1 ≤ A := (Real.one_le_exp zero_le_one).trans hA
  have hlog : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hA
  have h3 : A ^ (-(1 / 8) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by norm_num)
  have h4 : 0 < A ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos hApos _
  unfold err; exact ⟨by positivity, by nlinarith⟩

/-- Free initial input, dominant first tap. -/
lemma capFree_dominant (h0 : 0 < p0) (h1 : 0 ≤ p1) (h01 : p1 ≤ p0) (hl : 0 ≤ l0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A0 : ℝ, Real.exp 1 ≤ A0 ∧ ∀ A, A0 ≤ A → ∀ n : ℕ, 0 < n →
      capFree l0 p0 p1 A n ≤ ENNReal.ofReal
        (1 / 2 * Real.log A + kappa p0 p1 + C * err A + C * Real.log A / n) := by
  obtain ⟨C, hC, A0, hA0, hb⟩ := capN_dominant h0 h1 h01 hl
  set k := kappa p0 p1
  refine ⟨3 * C + 1 + |k|, by positivity, A0, hA0, fun A hA n hn => ?_⟩
  have hAe := hA0.trans hA
  have hApos : 0 < A := (Real.exp_pos 1).trans_le hAe
  have hlog : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hAe
  obtain ⟨he0, he1⟩ := err_le_log hAe
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set w := 1 / 2 * Real.log A + k + C / ((n + 1 : ℕ) : ℝ) + C * err A with hw
  have h2 : capFree l0 p0 p1 A n * n ≤ ENNReal.ofReal (w * (n + 1 : ℕ)) := by
    refine (capFree_le_capN hn).trans ?_
    rw [ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
    exact (hb A hA (n + 1) (Nat.succ_pos n)).2
  refine (le_ofReal_div hn h2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk := le_abs_self k
  have h3 : C / ((n + 1 : ℕ) : ℝ) ≤ C / n := by gcongr; push_cast; linarith
  have h4 : C / ((n + 1 : ℕ) : ℝ) ≤ C := div_le_self hC (by push_cast; linarith)
  have h5 : C * err A ≤ C * Real.log A := mul_le_mul_of_nonneg_left he1 hC
  have h6 : C ≤ C * Real.log A := le_mul_of_one_le_right hC hlog
  have h7 : |k| ≤ |k| * Real.log A := le_mul_of_one_le_right (abs_nonneg k) hlog
  have h8 : w ≤ (1 + |k| + 2 * C) * Real.log A := by rw [hw]; nlinarith
  have e : w * (n + 1 : ℕ) / n = w + w / n := by push_cast; field_simp
  have h9 : w / n ≤ (1 + |k| + 2 * C) * Real.log A / n := by gcongr
  have h10 : C / n ≤ C * Real.log A / n := by gcongr
  have h11 : C * err A ≤ (3 * C + 1 + |k|) * err A := by
    refine mul_le_mul_of_nonneg_right ?_ he0; linarith [abs_nonneg k]
  have h12 : (3 * C + 1 + |k|) * Real.log A / n =
      C * Real.log A / n + (1 + |k| + 2 * C) * Real.log A / n := by ring
  rw [e, h12]; rw [hw] at *; linarith

/-- **Main theorem, finite blocks.** For all positive taps, and for `p1 = 0`, both capacities are
`(1/2) log A + κ` up to `C (A^{-1/8} log A + (log A)/n)`. -/
theorem capacity_bounds (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A0 : ℝ, Real.exp 1 ≤ A0 ∧ ∀ A, A0 ≤ A → ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (1 / 2 * Real.log A + kappa p0 p1 - C * err A - C * Real.log A / n) ≤
          capN l0 p0 p1 A n ∧
        capN l0 p0 p1 A n ≤ capFree l0 p0 p1 A n ∧
        capFree l0 p0 p1 A n ≤
          ENNReal.ofReal (1 / 2 * Real.log A + kappa p0 p1 + C * err A + C * Real.log A / n) := by
  rcases le_or_gt p1 p0 with h01 | h01
  · obtain ⟨C, hC, A0, hA0, hb⟩ := capN_dominant h0 h1 h01 hl
    obtain ⟨C', hC', A0', hA0', hb'⟩ := capFree_dominant h0 h1 h01 hl
    refine ⟨C + C', by positivity, max A0 A0', hA0.trans (le_max_left _ _), fun A hA n hn => ?_⟩
    obtain ⟨hA1, hA2⟩ := max_le_iff.mp hA
    have hAe := hA0.trans hA1
    have hApos : 0 < A := (Real.exp_pos 1).trans_le hAe
    have hlog : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hAe
    obtain ⟨he0, -⟩ := err_le_log hAe
    refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) (hb A hA1 n hn).1,
      capN_le_capFree hApos.le n, (hb' A hA2 n hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · have h2 := mul_le_mul_of_nonneg_left (inv_sqrt_le_err hAe) hC
      have h3 : C / Real.sqrt A = C * (1 / Real.sqrt A) := by ring
      have h4 : 0 ≤ (C + C') * Real.log A / n := by positivity
      have h5 : 0 ≤ C' * err A := by positivity
      rw [h3]; linarith
    · have h4 : C' * Real.log A / n ≤ (C + C') * Real.log A / n := by gcongr; linarith
      have h5 : 0 ≤ C * err A := by positivity
      linarith
  · have hp1 : 0 < p1 := h0.trans h01
    have hk : kappa p0 p1 = kappa p1 p0 := by
      unfold kappa; rw [max_comm, perronRoot_symm h0 hp1]
    obtain ⟨C, hC, A0, hA0, hb⟩ := capN_dominant hp1 h0.le h01.le hl
    obtain ⟨C', hC', A0', hA0', hb'⟩ := capFree_dominant hp1 h0.le h01.le hl
    rw [← hk] at hb hb'
    set k := kappa p0 p1
    refine ⟨C + C' + 1 + |k|, by positivity, max A0 A0', hA0.trans (le_max_left _ _),
      fun A hA n hn => ?_⟩
    obtain ⟨hA1, hA2⟩ := max_le_iff.mp hA
    have hAe := hA0.trans hA1
    have hApos : 0 < A := (Real.exp_pos 1).trans_le hAe
    have hlog : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hAe
    obtain ⟨he0, -⟩ := err_le_log hAe
    have hka := le_abs_self k
    have hk0 := abs_nonneg k
    have h7 : |k| ≤ |k| * Real.log A := le_mul_of_one_le_right hk0 hlog
    refine ⟨?_, capN_le_capFree hApos.le n, ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      set v := 1 / 2 * Real.log A + k - C / Real.sqrt A with hv
      have hv1 : v ≤ (1 + |k|) * Real.log A := by
        have : 0 ≤ C / Real.sqrt A := by positivity
        rw [hv]; nlinarith
      have hmain : ENNReal.ofReal (v * j / ((j + 1 : ℕ) : ℝ)) ≤ capN l0 p0 p1 A (j + 1) := by
        refine ofReal_div_le (Nat.succ_pos j) ?_
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · refine le_trans ?_ (capFree_le_capN hj)
          rw [capFree_swap, ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          gcongr
          exact (hb A hA1 j hj).1.trans (capN_le_capFree hApos.le j)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmain
      have hn0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have e : v * j / ((j + 1 : ℕ) : ℝ) = v - v / ((j + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have h2 := mul_le_mul_of_nonneg_left (inv_sqrt_le_err hAe) hC
      have h3 : C / Real.sqrt A = C * (1 / Real.sqrt A) := by ring
      have h4 : v / ((j + 1 : ℕ) : ℝ) ≤ (C + C' + 1 + |k|) * Real.log A / ((j + 1 : ℕ) : ℝ) := by
        gcongr
        refine hv1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
        linarith
      have h5 : C * err A ≤ (C + C' + 1 + |k|) * err A :=
        mul_le_mul_of_nonneg_right (by linarith) he0
      change _ ≤ v * j / ((j + 1 : ℕ) : ℝ)
      rw [e]
      rw [hv, h3] at h4 ⊢
      linarith
    · rw [capFree_swap]
      refine (hb' A hA2 n hn).trans (ENNReal.ofReal_le_ofReal ?_)
      have h4 : C' * Real.log A / n ≤ (C + C' + 1 + |k|) * Real.log A / n := by
        gcongr; linarith
      have h5 : C' * err A ≤ (C + C' + 1 + |k|) * err A :=
        mul_le_mul_of_nonneg_right (by linarith) he0
      linarith

/-- **Main theorem, finite blocks, in real numbers.** -/
theorem capacity_uniform (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A0 : ℝ, Real.exp 1 ≤ A0 ∧ ∀ A, A0 ≤ A → ∀ n : ℕ, 0 < n →
      capN l0 p0 p1 A n ≠ ∞ ∧ capFree l0 p0 p1 A n ≠ ∞ ∧
      |(capN l0 p0 p1 A n).toReal - (1 / 2 * Real.log A + kappa p0 p1)| ≤
          C * (err A + Real.log A / n) ∧
        |(capFree l0 p0 p1 A n).toReal - (1 / 2 * Real.log A + kappa p0 p1)| ≤
          C * (err A + Real.log A / n) := by
  obtain ⟨C, hC, A0, hA0, hb⟩ := capacity_bounds h0 h1 hl
  set k := kappa p0 p1
  refine ⟨C, hC, max A0 (Real.exp (-2 * k)), hA0.trans (le_max_left _ _), fun A hA n hn => ?_⟩
  obtain ⟨hA1, hA2⟩ := max_le_iff.mp hA
  have hAe := hA0.trans hA1
  have hApos : 0 < A := (Real.exp_pos 1).trans_le hAe
  have hlog : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hAe
  have hx : -2 * k ≤ Real.log A := (Real.le_log_iff_exp_le hApos).mpr hA2
  obtain ⟨he0, -⟩ := err_le_log hAe
  obtain ⟨b1, b2, b3⟩ := hb A hA1 n hn
  have hfin2 : capFree l0 p0 p1 A n ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top b3
  have hfin1 : capN l0 p0 p1 A n ≠ ∞ := ne_top_of_le_ne_top hfin2 b2
  have h2 : 0 ≤ C * Real.log A / n := by positivity
  have h3 : 0 ≤ C * err A := by positivity
  have r1 := (ENNReal.ofReal_le_iff_le_toReal hfin1).mp b1
  have r2 := ENNReal.toReal_mono hfin2 b2
  have r3 := ENNReal.toReal_le_of_le_ofReal (by linarith) b3
  have e : C * (err A + Real.log A / n) = C * err A + C * Real.log A / n := by ring
  rw [e]
  refine ⟨hfin1, hfin2, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma err_tendsto : Tendsto err atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with A hA
  unfold err; rw [Real.rpow_neg hA.le]; ring

/-- **Main theorem, limits.** The lower and upper limits in the block length, for both boundary
conditions, equal `(1/2) log A + κ + o(1)` as the peak grows. -/
theorem capacity_limit (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0) :
    Tendsto (fun A => (liminf (fun n => capN l0 p0 p1 A n) atTop).toReal - 1 / 2 * Real.log A)
        atTop (𝓝 (kappa p0 p1)) ∧
      Tendsto (fun A => (limsup (fun n => capN l0 p0 p1 A n) atTop).toReal - 1 / 2 * Real.log A)
        atTop (𝓝 (kappa p0 p1)) ∧
      Tendsto (fun A => (liminf (fun n => capFree l0 p0 p1 A n) atTop).toReal -
        1 / 2 * Real.log A) atTop (𝓝 (kappa p0 p1)) ∧
      Tendsto (fun A => (limsup (fun n => capFree l0 p0 p1 A n) atTop).toReal -
        1 / 2 * Real.log A) atTop (𝓝 (kappa p0 p1)) := by
  obtain ⟨C, hC, A0, hA0, hb⟩ := capacity_bounds h0 h1 hl
  set k := kappa p0 p1
  have hlo : Tendsto (fun A => k - C * err A) atTop (𝓝 k) := by
    simpa using tendsto_const_nhds.sub (err_tendsto.const_mul C)
  have hhi : Tendsto (fun A => k + C * err A) atTop (𝓝 k) := by
    simpa using tendsto_const_nhds.add (err_tendsto.const_mul C)
  -- a quantity between the two limits
  have key : ∀ F : ℝ → ℝ≥0∞, (∀ A, A0 ≤ A →
      ENNReal.ofReal (1 / 2 * Real.log A + k - C * err A) ≤ F A ∧
        F A ≤ ENNReal.ofReal (1 / 2 * Real.log A + k + C * err A)) →
      Tendsto (fun A => (F A).toReal - 1 / 2 * Real.log A) atTop (𝓝 k) := by
    intro F hF
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop A0] with A hA
      obtain ⟨h2, h3⟩ := hF A hA
      have hfin : F A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
      have := (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2
      linarith
    · have hpos : ∀ᶠ A in atTop, 0 ≤ 1 / 2 * Real.log A + k := by
        filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (-2 * k)] with A hA
        linarith
      filter_upwards [eventually_ge_atTop A0, hpos] with A hA hp
      obtain ⟨he0, -⟩ := err_le_log (hA0.trans hA)
      have := ENNReal.toReal_le_of_le_ofReal (by have := mul_nonneg hC he0; linarith) (hF A hA).2
      linarith
  have hlimU : ∀ A : ℝ, Tendsto (fun n : ℕ => ENNReal.ofReal
      (1 / 2 * Real.log A + k + C * err A + C * Real.log A / n)) atTop
      (𝓝 (ENNReal.ofReal (1 / 2 * Real.log A + k + C * err A))) := fun A => by
    refine ENNReal.tendsto_ofReal ?_
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log A))
  have hlimL : ∀ A : ℝ, Tendsto (fun n : ℕ => ENNReal.ofReal
      (1 / 2 * Real.log A + k - C * err A - C * Real.log A / n)) atTop
      (𝓝 (ENNReal.ofReal (1 / 2 * Real.log A + k - C * err A))) := fun A => by
    refine ENNReal.tendsto_ofReal ?_
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log A))
  have hev : ∀ G : ℝ → ℕ → ℝ≥0∞, (∀ A, A0 ≤ A → ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (1 / 2 * Real.log A + k - C * err A - C * Real.log A / n) ≤ G A n ∧
        G A n ≤ ENNReal.ofReal (1 / 2 * Real.log A + k + C * err A + C * Real.log A / n)) →
      (∀ A, A0 ≤ A → ENNReal.ofReal (1 / 2 * Real.log A + k - C * err A) ≤
          liminf (fun n => G A n) atTop) ∧
        ∀ A, A0 ≤ A → limsup (fun n => G A n) atTop ≤
          ENNReal.ofReal (1 / 2 * Real.log A + k + C * err A) := by
    intro G hG
    constructor
    · intro A hA
      rw [← (hlimL A).liminf_eq]
      exact liminf_le_liminf ((eventually_gt_atTop 0).mono fun n hn => (hG A hA n hn).1)
    · intro A hA
      rw [← (hlimU A).limsup_eq]
      exact limsup_le_limsup ((eventually_gt_atTop 0).mono fun n hn => (hG A hA n hn).2)
  have hN := hev (fun A n => capN l0 p0 p1 A n) fun A hA n hn =>
    ⟨(hb A hA n hn).1, (hb A hA n hn).2.1.trans (hb A hA n hn).2.2⟩
  have hF := hev (fun A n => capFree l0 p0 p1 A n) fun A hA n hn =>
    ⟨(hb A hA n hn).1.trans (hb A hA n hn).2.1, (hb A hA n hn).2.2⟩
  exact ⟨key _ fun A hA => ⟨hN.1 A hA, le_trans liminf_le_limsup (hN.2 A hA)⟩,
    key _ fun A hA => ⟨(hN.1 A hA).trans liminf_le_limsup, hN.2 A hA⟩,
    key _ fun A hA => ⟨hF.1 A hA, le_trans liminf_le_limsup (hF.2 A hA)⟩,
    key _ fun A hA => ⟨(hF.1 A hA).trans liminf_le_limsup, hF.2 A hA⟩⟩

/-- **The cost of intersymbol interference.** Compared with the memoryless channel that keeps only
the stronger tap, the capacity loss tends to `penalty (max p0 p1) (min p0 p1)`. -/
theorem capacity_penalty (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0) :
    Tendsto (fun A => (limsup (fun n => capN l0 (max p0 p1) 0 A n) atTop).toReal -
      (limsup (fun n => capN l0 p0 p1 A n) atTop).toReal) atTop
      (𝓝 (penalty (max p0 p1) (min p0 p1))) := by
  have hm : 0 < max p0 p1 := h0.trans_le (le_max_left _ _)
  have h2 := (capacity_limit hm le_rfl hl).2.1
  have h3 := (capacity_limit h0 h1 hl).2.1
  have h4 := h2.sub h3
  have hroot : perronRoot (max p0 p1) (min p0 p1) = perronRoot p0 p1 := by
    rcases le_total p1 p0 with h | h
    · rw [max_eq_left h, min_eq_right h]
    · rw [max_eq_right h, min_eq_left h]
      exact (perronRoot_symm h0 (h0.trans_le h)).symm
  have hr := (perronRoot_spec h0 h1).1
  have hs := Real.sqrt_pos.mpr hm
  have hsq := Real.sq_sqrt hm.le
  have e : kappa (max p0 p1) 0 - kappa p0 p1 = penalty (max p0 p1) (min p0 p1) := by
    unfold kappa penalty constOf
    rw [max_eq_left hm.le, perronRoot_zero hm, hroot, Real.log_mul hm.ne' (by positivity),
      Real.log_mul hm.ne' hr.ne', Real.log_div (by norm_num) hs.ne',
      Real.log_div (by norm_num) (by positivity), Real.log_mul hs.ne' hr.ne']
    ring
  rw [← e]
  refine h4.congr fun A => ?_
  ring

/-- For the memoryless channel every block length gives the same expansion, so `capN` at
`p1 = 0`, `n = 1` is the single-letter capacity with the constant `log (2 √p0) - (1/2) log (2πe)`. -/
theorem kappa_memoryless (h0 : 0 < p0) :
    kappa p0 0 = Real.log (2 * Real.sqrt p0) - 1 / 2 * Real.log (2 * Real.pi * Real.exp 1) := by
  have hs := Real.sqrt_pos.mpr h0
  have hsq := Real.mul_self_sqrt h0.le
  unfold kappa constOf
  rw [max_eq_left h0.le, perronRoot_zero h0]
  congr 2
  rw [mul_div_assoc', div_eq_iff hs.ne']
  linarith

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
