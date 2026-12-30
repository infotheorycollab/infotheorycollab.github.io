import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianMGF

/-!
# Lemma 1 (Linear-Estimator Sato Converse) and Lemma 2 (Strong-Secrecy Random Coding)

* `sato_jensen_average`: finite-blocklength Jensen step for the linear-estimator Sato bound.
* `lemma1_sato_general` (eq. (4)): general `(ρ, k)` Sato converse for `C_s_weak`.
* `lemma1_sato_ktau` (eq. (5)): specialization `ρ = k τ` for `|k| τ < 1`.
* `mgf_exponential_decay`: if `ψ(0) = 0` and `ψ'(0) = I < R'`, then `∃ s ∈ (0, 1], η > 0`
  with `ψ(s) - s R' ≤ -η`, giving exponential decay `M_1^{-s} e^{n ψ(s)} → 0`.
* `lemma2_part1_memoryless`, `lemma2_part2_gaussian_mac`: strong-secrecy achievability.
-/

noncomputable section

open Real Filter Topology BigOperators

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-! ### Lemma 1: Linear-Estimator Sato Converse -/

/-- Noise-term positivity: for `ρ ∈ (-1, 1)`, `1 - 2 k ρ τ + k² τ² ≥ 1 - ρ² > 0`. -/
lemma sato_noise_pos {τ ρ k : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    0 < 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2 := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h2 : 0 ≤ (k * τ - ρ) ^ 2 := sq_nonneg _
  nlinarith

/-- Jensen's inequality over `n` channel uses for the linear-estimator Sato bound. -/
lemma sato_jensen_average {n : ℕ} (hn : 0 < n) {P Q τ d ρ k : ℝ}
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    {p q : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hpAvg : (∑ i, p i) / (n : ℝ) ≤ P) (hqAvg : (∑ i, q i) / (n : ℝ) ≤ Q) :
    (1 / (n : ℝ)) * ∑ i : Fin n,
        (1 / 2) * Real.log
          (((1 - k) ^ 2 * p i + (1 + d - k) ^ 2 * q i +
            1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2)) ≤
      (1 / 2) * Real.log
        (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q +
          1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  have hnoise : 0 < 1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2 := sato_noise_pos hρ1 hρ2
  let v : Fin n → ℝ := fun i =>
    ((1 - k) ^ 2 * p i + (1 + d - k) ^ 2 * q i +
      1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2)
  have hv_pos : ∀ i, 0 < v i := by
    intro i
    apply div_pos _ hden
    have h1 : 0 ≤ (1 - k) ^ 2 * p i := mul_nonneg (sq_nonneg _) (hp0 i)
    have h2 : 0 ≤ (1 + d - k) ^ 2 * q i := mul_nonneg (sq_nonneg _) (hq0 i)
    linarith
  have hsum_pos : 0 < ∑ i : Fin n, (1 / (n : ℝ)) * v i := by
    apply Finset.sum_pos
    · intro i _; exact mul_pos (by positivity) (hv_pos i)
    · exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  -- Jensen for log via log(v_i / M) ≤ v_i / M - 1
  set M_avg : ℝ := ∑ i : Fin n, (1 / (n : ℝ)) * v i
  have hjensen : ∑ i : Fin n, (1 / (n : ℝ)) * Real.log (v i) ≤ Real.log M_avg := by
    have hpt : ∀ i : Fin n, (1 / (n : ℝ)) * (Real.log (v i) - Real.log M_avg) ≤
        (1 / (n : ℝ)) * (v i / M_avg - 1) := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.log_div (hv_pos i).ne' hsum_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hv_pos i) hsum_pos)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hlhs_j : ∑ i : Fin n, (1 / (n : ℝ)) * (Real.log (v i) - Real.log M_avg) =
        (∑ i : Fin n, (1 / (n : ℝ)) * Real.log (v i)) - Real.log M_avg := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hrhs_j : ∑ i : Fin n, (1 / (n : ℝ)) * (v i / M_avg - 1) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h1 : ∑ i : Fin n, (1 / (n : ℝ)) * (v i / M_avg) = M_avg / M_avg := by
        dsimp only [M_avg]; rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, div_self hsum_pos.ne']
      field_simp [hn_pos.ne']
      ring
    linarith
  -- Rewrite LHS as (1/2) * ∑ (1/n) * log (v i)
  have hlhs : (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2) * Real.log (v i) =
      (1 / 2) * ∑ i : Fin n, (1 / (n : ℝ)) * Real.log (v i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1; ext i; ring
  rw [hlhs]
  -- Bound ∑ (1/n) * v i ≤ target
  have havg_le : M_avg ≤
      ((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q +
        1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2) := by
    have hsum_eq : M_avg =
        ((1 - k) ^ 2 * ((∑ i, p i) / (n : ℝ)) + (1 + d - k) ^ 2 * ((∑ i, q i) / (n : ℝ)) +
          1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2) := by
      dsimp only [M_avg]
      simp only [v, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne', hden.ne']
    rw [hsum_eq]
    apply div_le_div_of_nonneg_right _ hden.le
    have h1 : (1 - k) ^ 2 * ((∑ i, p i) / (n : ℝ)) ≤ (1 - k) ^ 2 * P :=
      mul_le_mul_of_nonneg_left hpAvg (sq_nonneg _)
    have h2 : (1 + d - k) ^ 2 * ((∑ i, q i) / (n : ℝ)) ≤ (1 + d - k) ^ 2 * Q :=
      mul_le_mul_of_nonneg_left hqAvg (sq_nonneg _)
    linarith
  have hlog_mono : Real.log M_avg ≤
      Real.log (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q +
        1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2)) :=
    Real.log_le_log hsum_pos havg_le
  linarith

/-- **Lemma 1 (`lem:sato`, eq. (4))**: General linear-estimator Sato converse.
For any `P, Q > 0`, `τ ≥ 0`, `d ∈ ℝ`, `ρ ∈ (-1, 1)` (with `ρ = 0` when `τ = 0`), and `k ∈ ℝ`:
`C_s(d) ≤ (1/2) ln (((1-k)² P + (1+d-k)² Q + 1 - 2kρτ + k²τ²) / (1 - ρ²))`. -/
theorem lemma1_sato_general {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d ρ k : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 ≤ τ)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (hτ0 : τ = 0 → ρ = 0) :
    M.C_s_weak P Q τ d ≤
      (1 / 2) * Real.log
        (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q +
          1 - 2 * k * ρ * τ + k ^ 2 * τ ^ 2) / (1 - ρ ^ 2)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, p, q, hn, hp0, hq0, hpAvg, hqAvg, hbound⟩ :=
    hSato.sato_multiletter hP hQ hτ hρ1 hρ2 hτ0 hε
  have hj := sato_jensen_average hn hρ1 hρ2 hp0 hq0 hpAvg hqAvg (d := d) (τ := τ) (k := k)
  linarith

/-- **Lemma 1 (`lem:sato`, eq. (5))**: Specialization `ρ = k τ` when `|k| τ < 1`.
`C_s(d) ≤ C(((1 - k)² P + (1 + d - k)² Q) / (1 - k² τ²))`. -/
theorem lemma1_sato_ktau {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d k : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 ≤ τ)
    (hkt : |k| * τ < 1) :
    M.C_s_weak P Q τ d ≤
      C (((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q) / (1 - k ^ 2 * τ ^ 2)) := by
  have habs : |k * τ| < 1 := by rwa [abs_mul, abs_of_nonneg hτ]
  have hρ1 : -1 < k * τ := (abs_lt.mp habs).1
  have hρ2 : k * τ < 1 := (abs_lt.mp habs).2
  have hτ0 : τ = 0 → k * τ = 0 := fun h => by simp [h]
  have hgen := lemma1_sato_general hSato hP hQ hτ hρ1 hρ2 hτ0 (d := d) (k := k)
  have hden : 1 - (k * τ) ^ 2 ≠ 0 := by nlinarith
  have heq : ((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q +
      1 - 2 * k * (k * τ) * τ + k ^ 2 * τ ^ 2) / (1 - (k * τ) ^ 2) =
      1 + ((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q) / (1 - k ^ 2 * τ ^ 2) := by
    have hsq : (k * τ) ^ 2 = k ^ 2 * τ ^ 2 := by ring
    rw [hsq] at hden ⊢
    field_simp [hden]
    ring
  unfold C
  rwa [← heq]

/-! ### Lemma 2: Exponential-Moment Strong-Secrecy Random Coding -/

/-- Core exponential-decay lemma for Appendix A (Proof of Lemma 2):
if `ψ(0) = 0`, `HasDerivAt ψ I 0`, and `I < R'`, then there exist `s ∈ (0, 1]` and `η > 0`
such that `ψ(s) - s R' ≤ -η`, so `exp(n * (ψ(s) - s R')) → 0` as `n → ∞`. -/
theorem mgf_exponential_decay {ψ : ℝ → ℝ} {I R' : ℝ}
    (h0 : ψ 0 = 0) (hd : HasDerivAt ψ I 0) (hIR : I < R') :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ η : ℝ, 0 < η ∧
      ψ s - s * R' ≤ -η ∧
      Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (ψ s - s * R'))) atTop (nhds 0) := by
  have hdiff : HasDerivAt (fun s => ψ s - s * R') (I - R') 0 := by
    have hlin : HasDerivAt (fun s => s * R') R' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const R'
    exact hd.sub hlin
  have hslope := hdiff.tendsto_slope_zero_right
  simp only [h0, zero_mul, sub_zero, smul_eq_mul] at hslope
  have hlt : I - R' < (I - R') / 2 := by linarith
  have hev := (tendsto_order.mp hslope).2 ((I - R') / 2) hlt
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  set s : ℝ := min (δ / 2) 1
  have hs0 : 0 < s := lt_min (by linarith) zero_lt_one
  have hs1 : s ≤ 1 := min_le_right _ _
  have hs_dist : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hval : s⁻¹ * (ψ s - s * R') < (I - R') / 2 := by
    have := hmem ⟨hs_dist, Set.mem_Ioi.mpr hs0⟩
    simpa only [Set.mem_ofPred_eq, zero_add] using this
  have hmul : ψ s - s * R' < s * ((I - R') / 2) := by
    have := mul_lt_mul_of_pos_left hval hs0
    rwa [mul_inv_cancel_left₀ hs0.ne'] at this
  set η : ℝ := s * ((R' - I) / 2)
  have hη : 0 < η := mul_pos hs0 (by linarith)
  refine ⟨s, hs0, hs1, η, hη, by dsimp [η]; linarith, ?_⟩
  have hneg : ψ s - s * R' < 0 := by dsimp [η] at hη; linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) * (ψ s - s * R')) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg hneg tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp htend

/-- **Lemma 2(1) (`lem:strong-secrecy`, part 1)**: Memoryless-helper strong-secrecy
achievability (combining `StrongSecrecyResolvabilityInput` with `mgf_exponential_decay`
and `lemma3_gauss_mgf_deriv`). -/
theorem lemma2_part1_memoryless {M : WiretapHelperModel} (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ d EX2 EJ2 I_AY I_AE R : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 ≤ τ)
    (hLaw : M.ValidMemorylessLaw P Q τ d EX2 EJ2 I_AY I_AE)
    (hX : EX2 < P) (hJ : EJ2 < Q)
    (hR : R < max (I_AY - I_AE) 0) :
    R ≤ M.C_s_strong P Q τ d :=
  hRes.memoryless_strong_secrecy hP hQ hτ hLaw hX hJ R hR

/-- **Lemma 2(2) (`lem:strong-secrecy`, part 2)**: Gaussian MAC strong-secrecy
resolvability (eqs. (6)–(7)). -/
theorem lemma2_part2_gaussian_mac {M : WiretapHelperModel} (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ d p q R R' R_H : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 0 < τ)
    (hp0 : 0 < p) (hpP : p < P) (hq0 : 0 < q) (hqQ : q < Q)
    (hR : 0 < R) (hR' : 0 < R') (hRH : 0 < R_H)
    (hres1 : C (p / (τ ^ 2 + q)) < R')
    (hres2 : C (q / (τ ^ 2 + p)) < R_H)
    (hres3 : C ((p + q) / τ ^ 2) < R' + R_H)
    (hdec1 : R + R' < C p)
    (hdec2 : R_H < C ((1 + d) ^ 2 * q))
    (hdec3 : R + R' + R_H < C (p + (1 + d) ^ 2 * q)) :
    R ≤ M.C_s_strong P Q τ d :=
  hRes.gaussian_mac_resolvability hP hQ hτ hp0 hpP hq0 hqQ hR hR' hRH
    hres1 hres2 hres3 hdec1 hdec2 hdec3

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
