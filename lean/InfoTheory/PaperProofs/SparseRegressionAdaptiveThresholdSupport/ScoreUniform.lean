import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.ScoreLaw
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Tail

/-! Proposition 1(b), first half: `max_j |W_j - (μ + g_j)| = o_P(1/√ℓ)`, and the
concentration of `‖y‖²/(nk)` at scale `o(a)`. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

variable {n p : ℕ}

theorem real_preimage_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [IsFiniteMeasure ν] {f : α → β} (hf : MeasurePreserving f μ ν) (E : Set β) :
    μ.real (f ⁻¹' E) ≤ ν.real E :=
  ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le E)

theorem scoreNoise_preserving {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) (S : Finset (Fin p)) :
    MeasurePreserving (scoreNoise (n := n) σ S) (regressionMeasure n p σ) (stdPi S) :=
  (measurePreserving_snd (μ := gaussianRows n) (ν := stdPi S)).comp (score_joint_law hσ hn S)

theorem scaledObservation_preserving {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) (S : Finset (Fin p)) :
    MeasurePreserving (scaledObservation (n := n) σ S) (regressionMeasure n p σ) (gaussianRows n) :=
  (measurePreserving_fst (μ := gaussianRows n) (ν := stdPi S)).comp (score_joint_law hσ hn S)

/-- Energy of `y`, the maximum of `|g_j|` and the normalized sum of `g`. -/
def ScoreEvent (σ τ u s : ℝ) (S : Finset (Fin p)) : Set (Sample n p) :=
  {ω | |‖observation S ω‖^2 / ((S.card : ℝ) + σ^2) / n - 1| < τ ∧
    (∀ j, |scoreNoise σ S ω j| < u) ∧ |∑ j, scoreNoise σ S ω j| / √(S.card : ℝ) < s}

theorem scoreEvent_compl_le {σ τ u s : ℝ} (hσ : 0 < σ) (hn : 0 < n) {S : Finset (Fin p)}
    (hS : 0 < S.card) (hτ : 0 < τ) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    (regressionMeasure n p σ).real (ScoreEvent (n := n) σ τ u s S)ᶜ ≤
      2 * exp (-((n:ℝ)/8 * min (τ^2) τ)) + S.card * (2 * exp (-u^2/2)) + 2 * exp (-s^2/2) := by
  have hkR : (0:ℝ) < S.card := by exact_mod_cast hS
  have hK : 0 < (S.card : ℝ) + σ^2 := by positivity
  let E₁ : Set (Fin n → ℝ) := {x | τ ≤ |rowEnergy x / n - 1|}
  let E₂ (j : S) : Set (S → ℝ) := (fun g : S → ℝ => g j) ⁻¹' {x | u ≤ |x|}
  let E₃ : Set (S → ℝ) := (fun g : S → ℝ => ∑ j, g j * (√(S.card : ℝ))⁻¹) ⁻¹' {x | s ≤ |x|}
  have hsub : (ScoreEvent (n := n) σ τ u s S)ᶜ ⊆ (scaledObservation σ S ⁻¹' E₁ ∪
      ⋃ j ∈ (univ : Finset S), scoreNoise σ S ⁻¹' E₂ j) ∪ scoreNoise σ S ⁻¹' E₃ := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_preimage] at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    apply hω
    refine ⟨?_, fun j => ?_, ?_⟩
    · have h1' : ¬ τ ≤ |rowEnergy (scaledObservation σ S ω) / n - 1| := h1
      rw [rowEnergy_scaledObservation S ω hK] at h1'
      exact not_le.mp h1'
    · exact not_le.mp (h2 j (mem_univ j))
    · have h3' : ¬ s ≤ |∑ j, scoreNoise σ S ω j * (√(S.card : ℝ))⁻¹| := h3
      rw [← sum_mul, ← div_eq_mul_inv, abs_div, abs_of_nonneg (sqrt_nonneg _)] at h3'
      exact not_le.mp h3'
  have hP := scoreNoise_preserving (n := n) hσ hn S
  have b1 : (regressionMeasure n p σ).real (scaledObservation σ S ⁻¹' E₁) ≤
      2 * exp (-((n:ℝ)/8 * min (τ^2) τ)) :=
    (real_preimage_le (scaledObservation_preserving hσ hn S) E₁).trans (chiSquare_two_sided hn hτ)
  have b2 (j : S) : (regressionMeasure n p σ).real (scoreNoise σ S ⁻¹' E₂ j) ≤ 2 * exp (-u^2/2) :=
    (real_preimage_le hP _).trans ((real_preimage_le
      (measurePreserving_eval (fun _ : S => gaussianReal 0 1) j) _).trans (gaussian_abs_tail hu))
  have b3 : (regressionMeasure n p σ).real (scoreNoise σ S ⁻¹' E₃) ≤ 2 * exp (-s^2/2) := by
    have hv : ∑ _j : S, ((√(S.card : ℝ))⁻¹)^2 = 1 := by
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, inv_pow, sq_sqrt hkR.le]
      field_simp
    have hd : MeasurePreserving (fun g : S → ℝ => ∑ j, g j * (√(S.card : ℝ))⁻¹) (stdPi S)
        (gaussianReal 0 1) := ⟨measurable_dot _, map_dot_unit hv⟩
    exact (real_preimage_le hP _).trans ((real_preimage_le hd _).trans (gaussian_abs_tail hs))
  have b4 : (regressionMeasure n p σ).real (⋃ j ∈ (univ : Finset S), scoreNoise σ S ⁻¹' E₂ j) ≤
      S.card * (2 * exp (-u^2/2)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => b2 j).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add b1 b4) b3

/-- `|‖y‖²/(nk) - 1| ≤ 2τ + σ²/k` when `‖y‖²/(Kn)` is within `τ` of one. -/
theorem energy_ratio {k : ℕ} (hk : 0 < k) (hn : 0 < n) {σ τ Y : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (h : |Y / ((k:ℝ) + σ^2) / n - 1| ≤ τ) : |Y / ((n:ℝ) * k) - 1| ≤ 2*τ + σ^2/k := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hK : 0 < (k:ℝ) + σ^2 := by positivity
  have hs : σ^2/k ≤ 1 := (div_le_one hk0).mpr (by nlinarith)
  have hs0 : 0 ≤ σ^2/k := by positivity
  set T := Y / ((k:ℝ) + σ^2) / n with hT
  have e : Y / ((n:ℝ) * k) - 1 = (T-1)*(1+σ^2/k) + σ^2/k := by
    rw [hT]; field_simp; ring
  rw [e]
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h
  calc _ ≤ |(T-1)*(1+σ^2/k)| + |σ^2/k| := abs_add_le _ _
    _ = |T-1| * (1+σ^2/k) + σ^2/k := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1+σ^2/k), abs_of_nonneg hs0]
    _ ≤ τ*2 + σ^2/k := by gcongr; linarith
    _ = _ := by ring

theorem abs_sub_one_le_sq {r : ℝ} (hr : 0 ≤ r) : |r - 1| ≤ |r^2 - 1| := by
  rw [show r^2-1 = (r-1)*(r+1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- The explicit error of the approximation `W_j ≈ μ + g_j`. -/
theorem score_error {k : ℕ} (hk : 0 < k) (hn : 0 < n) {σ τ u s : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p} (hω : ω ∈ ScoreEvent σ τ u s S)
    (hτ : τ < 1) (j : S) :
    |initialScore k S ω j.1 - (parMu n k + scoreNoise σ S ω j)| ≤
      parMu n k * τ + (2*τ + σ^2/k) * (u + s/√(k:ℝ)) + s/√(k:ℝ) := by
  obtain ⟨h1, h2, h3⟩ := hω
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [hS] at h1 h3
  have hK : 0 < (k:ℝ) + σ^2 := by positivity
  have hy : observation S ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    norm_num at h1
    linarith
  have hid := score_identity hσ (by rw [hS]; exact hk) ω hy j
  rw [hS] at hid
  set y := observation S ω
  set g := scoreNoise σ S ω
  have hNN : √((n:ℝ)*k) * √((n:ℝ)*k) = n*k := mul_self_sqrt (by positivity)
  have hN : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
  set γ := 1 - σ/√((k:ℝ) + σ^2) with hγ
  have hγ0 : 0 ≤ γ := by
    have : σ/√((k:ℝ) + σ^2) ≤ 1 :=
      (div_le_one (sqrt_pos.mpr hK)).mpr (le_sqrt_of_sq_le (by linarith))
    linarith
  have hγ1 : γ ≤ 1 := by
    have : 0 ≤ σ/√((k:ℝ) + σ^2) := by positivity
    linarith
  set m := (k:ℝ)⁻¹ * ∑ i, g i with hm
  have hmb : |m| ≤ s/√(k:ℝ) := by
    rw [hm, abs_mul, abs_of_pos (inv_pos.mpr hkR), le_div_iff₀ (sqrt_pos.mpr hkR)]
    have e : (k:ℝ)⁻¹ * |∑ i, g i| * √(k:ℝ) = |∑ i, g i| / √(k:ℝ) := by
      rw [div_eq_mul_inv, ← div_sqrt, inv_div]
      have := mul_self_sqrt hkR.le
      field_simp
      rw [sq, this]; ring
    rw [e]; exact h3.le
  have hgmb : |γ * m| ≤ s/√(k:ℝ) := by
    rw [abs_mul, abs_of_nonneg hγ0]
    calc γ * |m| ≤ 1 * |m| := by gcongr
      _ ≤ _ := by rwa [one_mul]
  set T := ‖y‖^2 / ((k:ℝ) + σ^2) / n
  have hTmu : ‖y‖^2 / ((k:ℝ) + σ^2) / √((n:ℝ)*k) = T * parMu n k := by
    have : parMu n k = n / √((n:ℝ)*k) := by
      unfold parMu
      rw [sqrt_div hnR.le, sqrt_mul hnR.le]
      have h5 : √(n:ℝ) * √(n:ℝ) = n := mul_self_sqrt hnR.le
      have h6 : 0 < √(n:ℝ) := sqrt_pos.mpr hnR
      have h7 : 0 < √(k:ℝ) := sqrt_pos.mpr hkR
      field_simp
      rw [sq, h5]
    rw [this]; simp only [T]; field_simp
  set ρ := ‖y‖ / √((n:ℝ)*k) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ2 : ρ^2 = ‖y‖^2 / ((n:ℝ)*k) := by rw [hρ, div_pow, sq_sqrt (by positivity)]
  have hρ1 : |ρ - 1| ≤ 2*τ + σ^2/k := by
    refine (abs_sub_one_le_sq hρ0).trans ?_
    rw [hρ2]
    exact energy_ratio hk hn hσ.le hσ1 h1.le
  have hW : initialScore k S ω j.1 - (parMu n k + g j) =
      parMu n k * (T - 1) + (ρ - 1) * (g j - γ * m) - γ * m := by
    unfold initialScore
    rw [hid, add_div, hTmu, mul_div_right_comm]
    ring
  rw [hW]
  have hμ : 0 ≤ parMu n k := sqrt_nonneg _
  have b1 : |parMu n k * (T-1)| ≤ parMu n k * τ := by
    rw [abs_mul, abs_of_nonneg hμ]; exact mul_le_mul_of_nonneg_left h1.le hμ
  have b2 : |(ρ - 1) * (g j - γ * m)| ≤ (2*τ + σ^2/k) * (u + s/√(k:ℝ)) := by
    rw [abs_mul]
    refine mul_le_mul hρ1 ?_ (abs_nonneg _) ((abs_nonneg _).trans hρ1)
    exact (abs_sub _ _).trans (add_le_add (h2 j).le hgmb)
  calc _ ≤ |parMu n k * (T - 1) + (ρ - 1) * (g j - γ * m)| + |γ * m| := abs_sub _ _
    _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) hgmb

/-- The event with `τ = √(ℓ/n)`, `u = 2√(ln k)`, `s = √ℓ`. -/
def BasicScoreEvent (σ : ℝ) (k : ℕ) (S : Finset (Fin p)) : Set (Sample n p) :=
  ScoreEvent σ √(parEll p k / n) (2*√(log k)) √(parEll p k) S

theorem basicScore_whp {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (c : ℝ) :
    Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => BasicScoreEvent (noiseLevel α p) (k p) S) := by
  have hell := h.ell_top
  have e1 : Tendsto (fun p => 2 * exp (-(parEll p (k p)/8)) + 2/(k p : ℝ) +
      2 * exp (-(parEll p (k p)/2))) atTop (𝓝 0) := by
    have a1 : Tendsto (fun p => exp (-(parEll p (k p)/8))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hell.atTop_div_const (by norm_num))
    have a2 : Tendsto (fun p => exp (-(parEll p (k p)/2))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hell.atTop_div_const (by norm_num))
    have a3 : Tendsto (fun p => 2/(k p:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h.kR_top
    have := ((a1.const_mul 2).add a3).add (a2.const_mul 2)
    simpa using this
  refine Whp.of_bound e1 ?_
  filter_upwards [h.k_pos, h.L_top.eventually_ge_atTop 1, hell.eventually_gt_atTop 0,
    sampleSize_large h.L_top h.k_pos c, eventually_ge_atTop 1] with p hk hL hl hn hp S hS
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hLn : parL p (k p) ≤ sampleSize c p (k p) := by nlinarith
  have hn0 : (0:ℝ) < sampleSize c p (k p) := by linarith
  have hn0' : 0 < sampleSize c p (k p) := by exact_mod_cast hn0
  have hle : parEll p (k p) ≤ sampleSize c p (k p) := by
    refine le_trans ?_ hLn
    exact (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hb := scoreEvent_compl_le (n := sampleSize c p (k p)) (τ := √(parEll p (k p) / sampleSize c p (k p)))
    (u := 2*√(log (k p))) (s := √(parEll p (k p))) (noiseLevel_pos α hp) hn0' (S := S)
    (by rw [hS]; exact hk) (sqrt_pos.mpr (by positivity)) (by positivity) (by positivity)
  refine hb.trans ?_
  have hlogk : 0 ≤ log (k p : ℝ) := log_nonneg hkR
  have t1 : √(parEll p (k p) / sampleSize c p (k p)) ≤ 1 :=
    sqrt_le_one.mpr ((div_le_one hn0).mpr hle)
  have t2 : min (√(parEll p (k p) / sampleSize c p (k p))^2) √(parEll p (k p) / sampleSize c p (k p)) =
      parEll p (k p) / sampleSize c p (k p) := by
    rw [min_eq_left (by nlinarith [sqrt_nonneg (parEll p (k p) / sampleSize c p (k p))]),
      sq_sqrt (by positivity)]
  have t3 : (sampleSize c p (k p) : ℝ)/8 * (parEll p (k p) / sampleSize c p (k p)) = parEll p (k p)/8 := by
    field_simp
  have t4 : (k p : ℝ) * (2 * exp (-(2*√(log (k p)))^2/2)) = 2/(k p) := by
    rw [mul_pow, sq_sqrt hlogk, show -(2^2 * log (k p:ℝ))/2 = -log (k p) + -log (k p) by ring, exp_add,
      exp_neg, exp_log (by linarith)]
    field_simp
  rw [t2, t3, hS, t4, sq_sqrt hl.le, neg_div]

/-- `√ℓ` times the approximation error is at most `5ℓ/√k + 6ℓ/√L`. -/
theorem score_error_scaled {k n p : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ parL p k) (hl : 1 ≤ parEll p k)
    (hn : (k:ℝ) * (parL p k + 1) ≤ n) (hlk : parEll p k ≤ k) {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    √(parEll p k) * (parMu n k * √(parEll p k / n) + (2*√(parEll p k / n) + σ^2/k) *
      (2*√(log k) + √(parEll p k)/√(k:ℝ)) + √(parEll p k)/√(k:ℝ)) ≤
      5 * (parEll p k / √(k:ℝ)) + 6 * (parEll p k / √(parL p k)) := by
  set ell := parEll p k
  set L := parL p k
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by nlinarith
  have hkL : (k:ℝ) * L ≤ n := by nlinarith
  have s0 : 0 < √ell := sqrt_pos.mpr (by linarith)
  have sk : 1 ≤ √(k:ℝ) := one_le_sqrt.mpr hkR
  have sL : 1 ≤ √L := one_le_sqrt.mpr hL
  have hll : √ell * √ell = ell := mul_self_sqrt (by linarith)
  have hkk : √(k:ℝ) * √(k:ℝ) = k := mul_self_sqrt (by linarith)
  have hsl : √ell ≤ ell := by nlinarith [one_le_sqrt.mpr hl]
  have m1 : parMu n k * √(ell/n) = √ell/√(k:ℝ) := by
    unfold parMu
    rw [← sqrt_mul (by positivity), ← sqrt_div (by linarith)]
    congr 1
    field_simp
  have m2 : √(ell/n) ≤ √ell/(√(k:ℝ)*√L) := by
    rw [← sqrt_mul (by linarith), ← sqrt_div (by linarith)]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_left (by linarith) (by positivity) hkL)
  have m3 : 2*√(log k) + √ell/√(k:ℝ) ≤ 3*√(k:ℝ) := by
    have h1 : √(log k) ≤ √(k:ℝ) :=
      sqrt_le_sqrt ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : √ell/√(k:ℝ) ≤ √(k:ℝ) := by
      rw [div_le_iff₀ (by linarith), hkk]
      exact hsl.trans hlk
    linarith
  have m4 : σ^2/k ≤ 1/(√(k:ℝ)*√(k:ℝ)) := by
    rw [hkk]; exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have b2 : (2*√(ell/n) + σ^2/k) * (2*√(log k) + √ell/√(k:ℝ)) ≤
      (2*(√ell/(√(k:ℝ)*√L)) + 1/(√(k:ℝ)*√(k:ℝ))) * (3*√(k:ℝ)) := by
    refine mul_le_mul (by linarith) m3 (by positivity) (by positivity)
  have b3 : (2*(√ell/(√(k:ℝ)*√L)) + 1/(√(k:ℝ)*√(k:ℝ))) * (3*√(k:ℝ)) = 6*(√ell/√L) + 3/√(k:ℝ) := by
    have : 0 < √(k:ℝ) := by linarith
    have : 0 < √L := by linarith
    field_simp
    ring
  rw [b3] at b2
  rw [m1]
  calc _ ≤ √ell * (√ell/√(k:ℝ) + (6*(√ell/√L) + 3/√(k:ℝ)) + √ell/√(k:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) s0.le
    _ = 2*((√ell*√ell)/√(k:ℝ)) + 6*((√ell*√ell)/√L) + 3*(√ell/√(k:ℝ)) := by ring
    _ ≤ 2*(ell/√(k:ℝ)) + 6*(ell/√L) + 3*(ell/√(k:ℝ)) := by rw [hll]; gcongr
    _ = _ := by ring

theorem score_scale_tendsto {k : ℕ → ℕ} (h : Regime k) :
    Tendsto (fun p => 5 * (parEll p (k p) / √(k p : ℝ)) + 6 * (parEll p (k p) / √(parL p (k p))))
      atTop (𝓝 0) := by
  have h1 := (h.ell_pow_div_sqrt_k 1).const_mul 5
  have h2 := (ell_pow_div_sqrtL h.L_top 1).const_mul 6
  simp only [pow_one, mul_zero] at h1 h2
  simpa using h1.add h2

/-- Proposition 1(b), (17): `max_{j ∈ S} |W_j - (μ + g_j)| = o_P(1/√ℓ)`. For every `η > 0` the
maximum is at most `η/√ℓ` with probability `1 - o(1)`, uniformly over the supports. -/
theorem score_uniform_approx {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (c : ℝ) {η : ℝ}
    (hη : 0 < η) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | ∀ j : S, |initialScore (k p) S ω j.1 -
        (parMu (sampleSize c p (k p)) (k p) + scoreNoise (noiseLevel α p) S ω j)| ≤
          η / √(parEll p (k p))}) := by
  refine (basicScore_whp h (α := α) c).mono ?_
  have hlk : ∀ᶠ p in atTop, parEll p (k p) ≤ k p := by
    filter_upwards [(h.ell_pow_div_k 1).eventually (gt_mem_nhds one_pos), h.k_pos] with p h1 h2
    have h3 : (0:ℝ) < k p := by exact_mod_cast h2
    rw [pow_one, div_lt_one h3] at h1
    exact h1.le
  filter_upwards [h.k_pos, h.L_top.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1,
    sampleSize_large h.L_top h.k_pos c, eventually_ge_atTop 1, hlk,
    (score_scale_tendsto h).eventually (gt_mem_nhds hη)] with p hk hL hl hn hp hlk hsmall S hS ω hω j
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hn0 : (0:ℝ) < sampleSize c p (k p) := by nlinarith
  have hn0' : 0 < sampleSize c p (k p) := by exact_mod_cast hn0
  have hell_lt : parEll p (k p) < sampleSize c p (k p) := by nlinarith
  have hτ : √(parEll p (k p) / sampleSize c p (k p)) < 1 := by
    rw [sqrt_lt' one_pos, one_pow, div_lt_one hn0]; exact hell_lt
  have he := score_error hk hn0' (noiseLevel_pos α hp) (noiseLevel_le_one hα hp) hS hω hτ j
  have hs := score_error_scaled hk hL hl hn hlk (noiseLevel_nonneg α p) (noiseLevel_le_one hα hp)
  have hsl : 0 < √(parEll p (k p)) := sqrt_pos.mpr (by linarith)
  refine he.trans ?_
  rw [le_div_iff₀ hsl, mul_comm]
  exact hs.trans hsmall.le

/-- `|‖y‖²/(nk) - 1| ≤ η a` with probability `1 - o(1)`, for every `η > 0`. -/
theorem energy_whp {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (c : ℝ) {η : ℝ}
    (hη : 0 < η) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | |‖observation S ω‖^2 / ((sampleSize c p (k p) : ℝ) * k p) - 1| ≤
        η * parA p (k p)}) := by
  refine (basicScore_whp h (α := α) c).mono ?_
  have hlim : Tendsto (fun p => 2*(parEll p (k p) / √(k p : ℝ)) + 1/((k p : ℝ) * parA p (k p)))
      atTop (𝓝 0) := by
    have h1 := (h.ell_pow_div_sqrt_k 1).const_mul 2
    simp only [pow_one, mul_zero] at h1
    have h2 := h1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h.large)
    rwa [add_zero] at h2
  filter_upwards [h.k_pos, h.L_top.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1,
    sampleSize_large h.L_top h.k_pos c, eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds hη)] with p hk hL hl hn hp hsmall S hS ω hω
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k p := by linarith
  have hn0 : (0:ℝ) < sampleSize c p (k p) := by nlinarith
  have hn0' : 0 < sampleSize c p (k p) := by exact_mod_cast hn0
  have h1 := hω.1
  rw [hS] at h1
  have h2 := energy_ratio hk hn0' (noiseLevel_nonneg α p) (noiseLevel_le_one hα hp) h1.le
  refine h2.trans ?_
  set ell := parEll p (k p)
  set L := parL p (k p)
  have ha : parA p (k p) = √2/(√L*√ell) := by
    unfold parA; rw [sqrt_div two_pos.le, sqrt_mul (by linarith)]
  have sL : 0 < √L := sqrt_pos.mpr (by linarith)
  have sl : 0 < √ell := sqrt_pos.mpr (by linarith)
  have sk : 0 < √(k p:ℝ) := sqrt_pos.mpr hk0
  have ha0 : 0 < parA p (k p) := by rw [ha]; positivity
  have m2 : √(ell/sampleSize c p (k p)) ≤ √ell/(√(k p:ℝ)*√L) := by
    rw [← sqrt_mul hk0.le, ← sqrt_div (by linarith)]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith))
  have m3 : √ell/(√(k p:ℝ)*√L) ≤ (ell/√(k p:ℝ)) * parA p (k p) := by
    rw [ha]
    have h2' : 1 ≤ √(2:ℝ) := one_le_sqrt.mpr one_le_two
    have hll : √ell * √ell = ell := mul_self_sqrt (by linarith)
    calc √ell/(√(k p:ℝ)*√L) ≤ √2 * (√ell/(√(k p:ℝ)*√L)) := le_mul_of_one_le_left (by positivity) h2'
      _ = ((√ell*√ell)/√(k p:ℝ)) * (√2/(√L*√ell)) := by field_simp
      _ = _ := by rw [hll]
  have m4 : (noiseLevel α p)^2/(k p) ≤ (1/((k p:ℝ) * parA p (k p))) * parA p (k p) := by
    have e : (1/((k p:ℝ) * parA p (k p))) * parA p (k p) = 1/(k p) := by field_simp
    rw [e]
    have h5 := noiseLevel_nonneg α p
    have h6 := noiseLevel_le_one hα hp
    exact div_le_div_of_nonneg_right (by nlinarith) hk0.le
  calc _ ≤ 2*((ell/√(k p:ℝ)) * parA p (k p)) + (1/((k p:ℝ) * parA p (k p))) * parA p (k p) := by
        linarith [m2.trans m3]
    _ = (2*(ell/√(k p:ℝ)) + 1/((k p:ℝ) * parA p (k p))) * parA p (k p) := by ring
    _ ≤ _ := by gcongr

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
