import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxCappedDuality
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Barrier
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonConditional
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.Krawtchouk
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Eventual box-capped spectra from Salmon's concentration hypothesis

The proof uses the vertical majorant and right derivative in (H1)(i) and the transform
bound in (H1)(ii). The inverse distance is continuous on the open rate interval.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Topology

/-- The concentration and one-sided derivative data used for the box-capped spectra theorem. -/
structure SalmonBoxConcentration (dInv : ℝ → ℝ) where
  dInv_continuous : ContinuousOn dInv (Set.Ioo 0 1)
  V : ℝ → ℂ → ℝ
  W : ℝ → ℝ → ℝ
  V_le_W : ∀ r σ η, 0 < r → r < 1 → 0 ≤ σ → V r ⟨σ, η⟩ ≤ W r σ
  W_zero : ∀ r, 0 < r → r < 1 → W r 0 = 0
  W_hasDerivAt_zero : ∀ r, 0 < r → r < 1 →
    HasDerivWithinAt (W r) (1 - 2 * dInv r) (Set.Ici 0) 0
  poly_concentration : ∀ (n : ℕ) (_ : 0 < n) (r : ℝ) (_ : 0 < r) (_ : r < 1)
    (c : Fin (n + 1) → ℝ) (_ : c 0 = 1) (_ : ∀ j, 0 ≤ c j) (lam : ℂ),
    let g : Fin (n + 1) → ℝ := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
    let L : ℝ := ∑ i, binomWeight n i.1 * |g i|
    0 < L → (1 / (n : ℝ)) * log2 (g 0 / L) ≤ r →
    ‖(1 / (L : ℂ)) * ∑ i : Fin (n + 1),
      (binomWeight n i.1 * g i : ℂ) * Complex.exp (lam * ((n : ℝ) - 2 * (i.1 : ℝ)))‖ ≤
      Real.exp ((n : ℝ) * V r lam)

/-- Discrete Fourier extraction with a supplied vertical transform bound. -/
private lemma shell_coefficient_le {n : ℕ} (a : Fin (n + 1) → ℂ) {σ B : ℝ}
    (hB : ∀ η : ℝ, ‖∑ j : Fin (n + 1), a j *
      Complex.exp ((⟨σ, η⟩ : ℂ) * ((n : ℝ) - 2 * (j.1 : ℝ)))‖ ≤ B)
    (i : Fin (n + 1)) : ‖a i‖ * Real.exp (σ * ((n : ℝ) - 2 * (i.1 : ℝ))) ≤ B := by
  let x (j : Fin (n + 1)) : ℝ := (n : ℝ) - 2 * (j.1 : ℝ)
  let θ (k : Fin (n + 1)) : ℝ := Real.pi * (k.1 : ℝ) / ((n : ℝ) + 1)
  let phase (k : Fin (n + 1)) : ℂ := Complex.exp (((-θ k * x i : ℝ) : ℂ) * Complex.I)
  let tilt (j : Fin (n + 1)) : ℂ := a j * Complex.exp (↑(σ * x j) : ℂ)
  let T (k : Fin (n + 1)) : ℂ :=
    ∑ j : Fin (n + 1), a j * Complex.exp ((⟨σ, θ k⟩ : ℂ) * (x j : ℂ))
  have hterm (k j : Fin (n + 1)) :
      a j * Complex.exp ((⟨σ, θ k⟩ : ℂ) * (x j : ℂ)) * phase k = tilt j *
        Complex.exp (Complex.I * (2 * Real.pi * (k.1 : ℝ) *
          ((i.1 : ℝ) - (j.1 : ℝ)) / (n + 1 : ℝ))) := by
    unfold tilt phase
    rw [mul_assoc, ← Complex.exp_add]
    rw [mul_assoc, ← Complex.exp_add, Complex.mk_eq_add_mul_I]
    congr 2
    simp only [θ, x]
    push_cast
    ring
  have hidentity : ∑ k : Fin (n + 1), T k * phase k = ((n : ℂ) + 1) * tilt i := by
    simp only [T, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hterm, ← Finset.mul_sum, discrete_fourier_orthog n i]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have hnorm : ‖((n : ℂ) + 1) * tilt i‖ = ((n : ℝ) + 1) * (‖a i‖ * Real.exp (σ * x i)) := by
    change ‖((n : ℂ) + 1) * (a i * Complex.exp (↑(σ * x i) : ℂ))‖ = _
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal]
    have hncast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hncast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hT (k : Fin (n + 1)) : ‖T k * phase k‖ ≤ B := by
    have hphase : ‖phase k‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θ k * x i)
    rw [norm_mul, hphase, mul_one]
    unfold T x
    have hk := hB (θ k)
    push_cast at hk ⊢
    exact hk
  have hsum_const : (∑ _k : Fin (n + 1), B) = ((n : ℝ) + 1) * B := by
    simp [nsmul_eq_mul, Nat.cast_succ]
  have hupper : ‖∑ k : Fin (n + 1), T k * phase k‖ ≤ ((n : ℝ) + 1) * B := by
    calc
      _ ≤ ∑ k : Fin (n + 1), ‖T k * phase k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (n + 1), B := Finset.sum_le_sum fun k _ => hT k
      _ = _ := hsum_const
  rw [hidentity, hnorm] at hupper
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < (n : ℝ) + 1)).mp hupper

/-- Uniform exponential decay of the weighted norm below the inverse-rate cutoff. -/
theorem low_shell_tail_of_box_concentration {dInv : ℝ → ℝ}
    (H : SalmonBoxConcentration dInv) {r d : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hd : d < dInv r) :
    ∃ ε > 0, ∀ (n : ℕ) (_ : 0 < n) (c : Fin (n + 1) → ℝ) (_ : c 0 = 1) (_ : ∀ j, 0 ≤ c j),
      let g : Fin (n + 1) → ℝ := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
      let L : ℝ := ∑ i, binomWeight n i.1 * |g i|
      0 < L → (1 / (n : ℝ)) * log2 (g 0 / L) ≤ r →
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
        binomWeight n i.1 * |g i| ≤ ((n : ℝ) + 1) * L * Real.exp (-(n : ℝ) * ε) := by
  have hderiv := H.W_hasDerivAt_zero r hr0 hr1
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
  have hlt : 1 - 2 * dInv r < 1 - 2 * d := by linarith
  have hev := hderiv.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ0, hδ⟩ := hev
  let σ : ℝ := δ / 2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hslope : slope (H.W r) 0 σ < 1 - 2 * d := by
    have hdist : dist σ 0 < δ := by
      simp only [σ, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ / 2)]
      linarith
    exact hδ hdist (Set.mem_sdiff_singleton.mpr ⟨hσ.le, hσ.ne'⟩)
  rw [slope_def_field, H.W_zero r hr0 hr1, sub_zero, sub_zero, div_lt_iff₀ hσ] at hslope
  let ε : ℝ := σ * (1 - 2 * d) - H.W r σ
  have hε : 0 < ε := sub_pos.mpr (by rwa [mul_comm σ])
  refine ⟨ε, hε, fun n hn c hc0 hc => ?_⟩
  intro g L hL hrg
  let a : Fin (n + 1) → ℂ := fun i => (binomWeight n i.1 * g i : ℂ)
  have hvertical (η : ℝ) : ‖∑ j : Fin (n + 1), a j *
      Complex.exp ((⟨σ, η⟩ : ℂ) * ((n : ℝ) - 2 * (j.1 : ℝ)))‖ ≤
      L * Real.exp ((n : ℝ) * H.W r σ) := by
    have h := H.poly_concentration n hn r hr0 hr1 c hc0 hc ⟨σ, η⟩ hL hrg
    change ‖(1 / (L : ℂ)) * ∑ j : Fin (n + 1), a j *
      Complex.exp ((⟨σ, η⟩ : ℂ) * ((n : ℝ) - 2 * (j.1 : ℝ)))‖ ≤
      Real.exp ((n : ℝ) * H.V r ⟨σ, η⟩) at h
    rw [one_div_mul_eq_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL] at h
    refine ((div_le_iff₀ hL).mp h).trans ?_
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (H.V_le_W r σ η hr0 hr1 hσ.le)
      (Nat.cast_nonneg n))
  have hterm (i : Fin (n + 1)) (hi : (i.1 : ℝ) < (n : ℝ) * d) :
      binomWeight n i.1 * |g i| ≤ L * Real.exp (-(n : ℝ) * ε) := by
    have h := shell_coefficient_le a hvertical i
    have hweight : 0 ≤ binomWeight n i.1 := by unfold binomWeight; positivity
    have ha : ‖a i‖ = binomWeight n i.1 * |g i| := by
      have hcast : a i = ((binomWeight n i.1 * g i : ℝ) : ℂ) := by
        simp only [a, Complex.ofReal_mul]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hweight]
    rw [ha] at h
    have harg : (n : ℝ) * H.W r σ - σ * ((n : ℝ) - 2 * (i.1 : ℝ)) ≤ -(n : ℝ) * ε := by
      dsimp [ε]
      nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hi.le)]
    calc
      _ ≤ (L * Real.exp ((n : ℝ) * H.W r σ)) /
            Real.exp (σ * ((n : ℝ) - 2 * (i.1 : ℝ))) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr h
      _ = L * Real.exp ((n : ℝ) * H.W r σ - σ * ((n : ℝ) - 2 * (i.1 : ℝ))) := by
        rw [Real.exp_sub, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hL.le
  calc
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
      L * Real.exp (-(n : ℝ) * ε) := Finset.sum_le_sum fun i hi => hterm i (Finset.mem_filter.mp hi).2
    _ ≤ ∑ _i : Fin (n + 1), L * Real.exp (-(n : ℝ) * ε) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_succ, mul_assoc]

private lemma weighted_normKrawtchouk_mean (n : ℕ) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), binomWeight n i.1 * krawtchoukNorm n j.1 i.1 =
      if j = 0 then 1 else 0 := by
  have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
  have h := DelsarteLpAirySecondOrder.normKrawtchouk_orthogonality hj
  have hzero : j.1 = 0 ↔ j = 0 := ⟨fun hv => Fin.ext (by simpa using hv), fun heq => by simp [heq]⟩
  simp only [hzero] at h
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    binomWeight n i * krawtchoukNorm n j.1 i) (n + 1)]
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  unfold binomWeight DelsarteLpAirySecondOrder.binomWeight
  unfold krawtchoukNorm DelsarteLpAirySecondOrder.normKrawtchouk
  have hraw : krawtchouk n j.1 (i : ℝ) = DelsarteLpAirySecondOrder.krawtchouk n j.1 i := by
    unfold krawtchouk DelsarteLpAirySecondOrder.krawtchouk
    simp_rw [← Nat.cast_sub hin, realChoose_nat]
  rw [hraw, inv_pow, div_eq_mul_inv (Nat.choose n i : ℝ), mul_comm (Nat.choose n i : ℝ)]

private lemma box_rate_gap {dInv : ℝ → ℝ} (hcont : ContinuousOn dInv (Set.Ioo 0 1))
    {R d : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hd : d < dInv R) :
    ∃ r, R < r ∧ r < 1 ∧ d < dInv r := by
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp (hcont R ⟨hR0, hR1⟩)
    (dInv R - d) (sub_pos.mpr hd)
  let m := min δ (1 - R)
  have hm : 0 < m := lt_min hδ (sub_pos.mpr hR1)
  have hmδ : m ≤ δ := min_le_left _ _
  have hmR : m ≤ 1 - R := min_le_right _ _
  let r := R + m / 2
  have hRr : R < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hdr : dist r R < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hRr)]
    dsimp [r]
    linarith
  have h := hdist ⟨hR0.trans hRr, hr1⟩ hdr
  rw [Real.dist_eq, abs_lt] at h
  exact ⟨r, hRr, hr1, by linarith [h.1]⟩

/-- A polynomial with constant Krawtchouk coefficient one has unit binomial mean. -/
theorem normalized_krawtchouk_polynomial_mean {n : ℕ} (c : Fin (n + 1) → ℝ) (hc₀ : c 0 = 1) :
    ∑ i : Fin (n + 1), binomWeight n i.1 * (∑ j : Fin (n + 1), c j * krawtchoukNorm n j.1 i.1) = 1 := by
  calc
    _ = ∑ j : Fin (n + 1), c j * ∑ i : Fin (n + 1), binomWeight n i.1 * krawtchoukNorm n j.1 i.1 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 1 := by simp [weighted_normKrawtchouk_mean, mul_ite, hc₀]

/-- An exponential short-shell bound absorbs the number of shells. -/
theorem tendsto_box_concentration_prefactor {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hplus := tendsto_atTop_add_const_right atTop 1 hnat
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ε hε).comp hplus).const_mul
    (Real.exp ε)
  simp only [mul_zero] at hlim
  refine hlim.congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← mul_assoc, mul_comm (Real.exp ε), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Box-capped Delsarte-feasible spectra at every sufficiently large blocklength. -/
theorem box_capped_spectra {dInv : ℝ → ℝ} (H : SalmonBoxConcentration dInv) {R d : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hd0 : 0 < d) (hd : d < dInv R) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n (Mn n R : ℝ) A ∧
      (∀ i, 0 < i.1 → (i.1 : ℝ) < (n : ℝ) * d → A i = 0) ∧
      (∀ i, 0 < i.1 → A i ≤ 2 * (Mn n R : ℝ) * binomWeight n i.1) := by
  obtain ⟨r, hRr, hr1, hd_r⟩ := box_rate_gap H.dInv_continuous hR0 hR1 hd
  have hr0 : 0 < r := hR0.trans hRr
  obtain ⟨ε, hε, htail⟩ := low_shell_tail_of_box_concentration H hr0 hr1 hd_r
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgap_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (r - R) :=
    (hnat.atTop_mul_const (sub_pos.mpr hRr)).eventually (eventually_ge_atTop 1)
  have hsmall_ev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε) < 1 / 2 :=
    (tendsto_box_concentration_prefactor hε).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hgap_ev, hsmall_ev] with n hn hgap hsmall
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hn0.le hR0.le)
  have hM : 1 ≤ (Mn n R : ℝ) := hx.trans (Nat.le_ceil _)
  have hM_rate : (Mn n R : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) := by
    calc
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) * 2 := by linarith
      _ = (2 : ℝ) ^ ((n : ℝ) * R + 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  apply box_capped_primal_of_dual_lower hn hM hd0
  intro c hc0 hc g
  have hmean : ∑ i : Fin (n + 1), binomWeight n i.1 * g i = 1 := normalized_krawtchouk_polynomial_mean c hc0
  let L : ℝ := ∑ i, binomWeight n i.1 * |g i|
  have hL_one : 1 ≤ L := by
    rw [← hmean]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) ?_
    unfold binomWeight
    positivity
  have hL : 0 < L := by linarith
  have hg0_one : 1 ≤ g 0 := by
    have hk (j : Fin (n + 1)) : krawtchoukNorm n j.1 0 = 1 := by
      simp [krawtchoukNorm_zero, Nat.le_of_lt_succ j.2]
    change 1 ≤ ∑ j : Fin (n + 1), c j * krawtchoukNorm n j.1 0
    simp only [hk, mul_one]
    rw [← hc0]
    exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ 0)
  by_cases hgM : (Mn n R : ℝ) ≤ g 0
  · refine hgM.trans (le_add_of_nonneg_right ?_)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (by unfold binomWeight; positivity) (le_max_right _ _)
  · have hgM' : g 0 < (Mn n R : ℝ) := lt_of_not_ge hgM
    have hratio : g 0 / L ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
      (div_le_self (by linarith) hL_one).trans (hgM'.le.trans hM_rate)
    have hlog := Real.log_le_log (show 0 < g 0 / L from div_pos (by linarith) hL) hratio
    rw [Real.log_rpow (by norm_num : 0 < (2 : ℝ))] at hlog
    have hrg : (1 / (n : ℝ)) * log2 (g 0 / L) ≤ r := by
      unfold log2
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hn0, div_le_iff₀ (Real.log_pos one_lt_two)]
      simpa [mul_comm r (n : ℝ)] using hlog
    exact box_capped_dual_lower (by positivity) hmean (htail n hn c hc0 hc hL hrg) hsmall.le
      (by linarith)

/-- The existing full conditional input supplies the concentration data used in Theorem 6. -/
def SalmonHypothesisH1.boxConcentration (H : SalmonHypothesisH1) : SalmonBoxConcentration H.dInv where
  dInv_continuous := H.dInv_continuous
  V := H.V
  W := H.W
  V_le_W := H.V_le_W
  W_zero := H.W_zero
  W_hasDerivAt_zero := H.W_hasDerivAt_zero
  poly_concentration := H.poly_concentration

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let axioms ← collectAxioms ``box_capped_spectra
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "box_capped_spectra depends on disallowed axioms: {extra}"
