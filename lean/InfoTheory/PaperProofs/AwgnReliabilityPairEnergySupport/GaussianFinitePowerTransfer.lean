import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianDistanceDominance
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianBinaryTesting
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianPowerProjection
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianVoronoi
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianTailThreshold
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.ConePairEnergy

/-! Same-rate finite-block power transfer after projection and expurgation. -/

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel InfoTheory.Problems.AwgnReliabilityLowRate

private theorem awgn_avg_error_le_conditional_bound {n M : ℕ} (hM : 1 ≤ M)
    (C : AwgnCode n M) {b : ℝ} (h : ∀ i, (awgnErrorProb C 1 i).toReal ≤ b) :
    (awgnAvgErrorProb C 1).toReal ≤ b := by
  have hMPos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [awgnAvgErrorProb_toReal]
  calc
    _ ≤ (1 / (M : ℝ)) * ∑ _ : Fin M, b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = b := by simp [hMPos.ne']

private theorem awgn_tail_threshold_distance {d : ℝ} (hd : 0 ≤ d) {a : ℝ} (ha : 0 < a)
    (h : Q_tail (Real.sqrt d / 2) ≤ Q_tail a) : 4 * a ^ 2 ≤ d := by
  have h₁ : a ≤ Real.sqrt d / 2 := (Q_tail_strictAnti.le_iff_ge).mp h
  nlinarith only [Real.sq_sqrt hd, sq_nonneg (Real.sqrt d - 2 * a),
    mul_nonneg (show 0 ≤ Real.sqrt d - 2 * a by linarith) ha.le]

/-- Project out `k` coordinates and transfer to a higher power at the same
rate, using only Gaussian enlargement as an external premise. -/
theorem awgn_finite_power_transfer_of_code (hIso : GaussianIsoperimetricEnlargement)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {R P₁ P₂ a : ℝ}
    (hR : 0 < R) (hP₁ : 0 < P₁) (ha : 0 < a) (hkR : Real.log 16 ≤ (k : ℝ) * R)
    (hLoss : 8 * (k : ℝ) * P₁ < 4 * a ^ 2)
    (hScale : (n : ℝ) * P₁ / (1 - 8 * (k : ℝ) * P₁ / (4 * a ^ 2)) <
      ((n - k : ℕ) : ℝ) * P₂)
    (C : AwgnCode n (Mn n R)) (hC : C.SatisfiesPower P₁)
    (hTail : 4 * (awgnAvgErrorProb C 1).toReal ≤ Q_tail a) :
    let s := Real.sqrt (((n - k : ℕ) : ℝ) * P₂ /
      ((n : ℝ) * P₁ / (1 - 8 * (k : ℝ) * P₁ / (4 * a ^ 2))))
    (awgnMinError (n - k) (Mn (n - k) R) P₂).toReal ≤ Q_tail (s * a) := by
  let M := Mn n R
  let m := n - k
  let d := 4 * a ^ 2
  let scaleFactor := 1 - 8 * (k : ℝ) * P₁ / d
  let E := (n : ℝ) * P₁ / scaleFactor
  let s := Real.sqrt ((m : ℝ) * P₂ / E)
  let p := (awgnAvgErrorProb C 1).toReal
  change (awgnMinError m (Mn m R) P₂).toReal ≤ Q_tail (s * a)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := by dsimp [d]; positivity
  have hFactor : 0 < scaleFactor := sub_pos.mpr ((div_lt_one hd).mpr hLoss)
  have hE : 0 < E := div_pos (mul_pos hn' hP₁) hFactor
  have hs : 1 < s := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ < s := Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hE).mpr hScale)
  have hm : 1 ≤ Mn m R := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hM₂ : 2 ≤ M := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  obtain ⟨L₁, e₁, C₁, hL₁, hEnc₁, hErr₁⟩ := awgn_exists_half_subcode (by omega : 1 ≤ M) C
  have hPower₁ (i : Fin L₁) : sqNorm (C₁.encoder i) ≤ (n : ℝ) * P₁ := by
    rw [hEnc₁]
    exact hC (e₁ i)
  have hDist₁ (i j : Fin L₁) (hij : i ≠ j) : d ≤ sqDist (C₁.encoder i) (C₁.encoder j) := by
    refine awgn_tail_threshold_distance (sqDist_nonneg _ _) ha ?_
    have hPair := awgn_pair_conditional_error_ge_gaussian_tail C₁ hij
    have hQ : 0 ≤ Q_tail a := (by positivity : 0 ≤ 4 * (awgnAvgErrorProb C 1).toReal).trans hTail
    linarith only [hPair, hErr₁ i, hErr₁ j, hTail, hQ]
  obtain ⟨L₂, e₂, y, hL₂, hPower₂, hDist₂⟩ :=
    awgn_project_half_with_distance hn hk hP₁.le hd hLoss C₁.encoder hPower₁ hDist₁
  have hL₂Pos : 1 ≤ L₂ := by omega
  obtain ⟨C₁', hEnc₁', hErr₁'⟩ := awgn_restrict_code hL₂Pos C₁ e₂
  have hAvg₁' : (awgnAvgErrorProb C₁' 1).toReal ≤ 2 * p := by
    refine awgn_avg_error_le_conditional_bound hL₂Pos C₁' fun j => ?_
    have hFinite :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (awgnErrorProb_le_one C₁ 1 (e₂ j))
    exact (ENNReal.toReal_mono hFinite (hErr₁' j)).trans (hErr₁ (e₂ j))
  have hPe : PeML C₁'.encoder ≤ (awgnAvgErrorProb C₁' 1).toReal :=
    ENNReal.toReal_mono (awgnAvgErrorProb_ne_top hL₂Pos C₁' 1)
      (sInf_le ⟨C₁'.decoder, C₁'.measurable_decoder, rfl⟩)
  have hCompare : PeML y ≤ PeML C₁'.encoder := by
    apply lemma3_distance_dominance hL₂Pos
    simpa [hEnc₁'] using hDist₂
  obtain ⟨C₂, hEnc₂, hMax₂⟩ := exists_awgn_likelihood_maximizing_code hL₂Pos y
  have hAvg₂ : (awgnAvgErrorProb C₂ 1).toReal ≤ 2 * p := by
    rw [← awgn_maximizing_code_optimal hL₂Pos C₂ hMax₂, hEnc₂]
    exact hCompare.trans (hPe.trans hAvg₁')
  let f (i : Fin L₂) := (awgnErrorProb C₂ 1 i).toReal
  have hSum : (∑ i, f i) ≤ (L₂ : ℝ) * (2 * p) := by
    have hNonzero : (L₂ : ℝ) ≠ 0 := by exact_mod_cast (show L₂ ≠ 0 by omega)
    have hAvg : (∑ i, f i) = (L₂ : ℝ) * (awgnAvgErrorProb C₂ 1).toReal := by
      rw [awgnAvgErrorProb_toReal]
      dsimp [f]
      rw [← mul_assoc, mul_one_div_cancel hNonzero, one_mul]
    exact hAvg.le.trans (mul_le_mul_of_nonneg_left hAvg₂ (by positivity))
  obtain ⟨L₃, e₃, hL₃, hF⟩ := exists_half_indices_le_twice_average f
    (fun _ => ENNReal.toReal_nonneg) (by dsimp [p]; positivity) hSum
  have hCount : Mn m R ≤ L₃ := awgn_shifted_count_le_of_three_halves hR hk hkR hL₁ hL₂ hL₃
  let e₄ : Fin (Mn m R) ↪ Fin L₂ :=
    (Fin.castLEEmb hCount).trans e₃
  let y₃ := C₂.encoder ∘ e₄
  obtain ⟨C₃, hEnc₃, hMax₃⟩ := exists_awgn_likelihood_maximizing_code hm y₃
  have hDisty (i j : Fin L₂) (hij : i ≠ j) : d ≤ sqDist (y i) (y j) :=
    (hDist₁ _ _ (e₂.injective.ne hij)).trans (hDist₂ i j)
  have hDistinct₂ (i j : Fin L₂) (hij : i ≠ j) :
      0 < sqDist (C₂.encoder i) (C₂.encoder j) := by
    rw [hEnc₂]
    exact hd.trans_le (hDisty i j hij)
  have hErr₃ (i : Fin (Mn m R)) : (awgnErrorProb C₃ 1 i).toReal ≤ Q_tail a := by
    have hMono := awgn_maximizing_subcode_error_le C₂ C₃ e₄ hEnc₃ hDistinct₂ hMax₂ hMax₃ i
    have hEach : (awgnErrorProb C₂ 1 (e₄ i)).toReal ≤ 2 * (2 * p) := hF (Fin.castLE hCount i)
    exact hMono.trans (hEach.trans (by linarith [hTail]))
  have hSep₃ (i j : Fin (Mn m R)) (hij : i ≠ j) :
      a ≤ Real.sqrt (sqDist (C₃.encoder i) (C₃.encoder j)) / 2 := by
    simp only [hEnc₃, y₃, Function.comp_apply, hEnc₂]
    have hDist := hDisty (e₄ i) (e₄ j) (e₄.injective.ne hij)
    have hDroot := Real.sqrt_le_sqrt hDist
    have hsqa : Real.sqrt d = 2 * a := by
      unfold d
      rw [show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hsqa] at hDroot
    linarith only [hDroot]
  obtain ⟨C₄, hEnc₄, hMax₄⟩ :=
    exists_awgn_likelihood_maximizing_code hm (fun i c => s * C₃.encoder i c)
  have hPower₄ : C₄.SatisfiesPower P₂ := by
    intro i
    have hNorm : sqNorm (C₄.encoder i) = s ^ 2 * sqNorm (C₃.encoder i) := by
      rw [hEnc₄]
      unfold sqNorm
      simp_rw [mul_pow, ← Finset.mul_sum]
    have hC₃ : sqNorm (C₃.encoder i) ≤ E := by
      simpa only [hEnc₃, y₃, Function.comp_apply, hEnc₂] using hPower₂ (e₄ i)
    have hs₂ : s ^ 2 = (m : ℝ) * P₂ / E :=
      Real.sq_sqrt (div_nonneg (hE.le.trans hScale.le) hE.le)
    change sqNorm (C₄.encoder i) ≤ _
    rw [hNorm, hs₂]
    exact (mul_le_mul_of_nonneg_left hC₃ (div_nonneg (hE.le.trans hScale.le) hE.le)).trans_eq
      (div_mul_cancel₀ _ hE.ne')
  have hAvg₄ := awgn_avg_error_le_conditional_bound hm C₄ (fun i =>
    awgn_scaled_conditional_error_le hIso C₃ C₄ i hs ha (hSep₃ i) hEnc₄ hMax₃ hMax₄ (hErr₃ i))
  have hOpt : awgnMinError m (Mn m R) P₂ ≤ awgnAvgErrorProb C₄ 1 :=
    sInf_le ⟨C₄, hPower₄, rfl⟩
  exact (ENNReal.toReal_mono (awgnAvgErrorProb_ne_top hm C₄ 1) hOpt).trans hAvg₄

/-- The exact exponent that the finite-block power transfer yields. The
projected power normalization cancels the ambient-dimension factor. -/
theorem awgn_finite_power_transfer_normalized (hIso : GaussianIsoperimetricEnlargement)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {R P₁ P₂ a : ℝ}
    (hR : 0 < R) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (ha : 0 < a)
    (hkR : Real.log 16 ≤ (k : ℝ) * R)
    (hLoss : 8 * (k : ℝ) * P₁ < 4 * a ^ 2)
    (hScale : (n : ℝ) * P₁ / (1 - 8 * (k : ℝ) * P₁ / (4 * a ^ 2)) <
      ((n - k : ℕ) : ℝ) * P₂)
    (C : AwgnCode n (Mn n R)) (hC : C.SatisfiesPower P₁)
    (hTail : 4 * (awgnAvgErrorProb C 1).toReal ≤ Q_tail a) :
    a ^ 2 / (2 * (n : ℝ) * P₁) - (k : ℝ) / (n : ℝ) ≤
      Fn (n - k) R P₂ / P₂ := by
  let m := n - k
  let p := (awgnMinError m (Mn m R) P₂).toReal
  let scaleFactor := 1 - 8 * (k : ℝ) * P₁ / (4 * a ^ 2)
  let E := (n : ℝ) * P₁ / scaleFactor
  let s := Real.sqrt ((m : ℝ) * P₂ / E)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hFactor : 0 < scaleFactor := sub_pos.mpr ((div_lt_one (by positivity)).mpr hLoss)
  have hE : 0 < E := div_pos (mul_pos hn' hP₁) hFactor
  have hmP : 0 < (m : ℝ) * P₂ := hE.trans hScale
  have hm' : 0 < (m : ℝ) := pos_of_mul_pos_left hmP hP₂.le
  have hm : 1 ≤ m := by exact_mod_cast hm'
  have hM : 2 ≤ Mn m R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hm hR
  have hp : 0 < p := by
    have hFin : awgnMinError m (Mn m R) P₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (awgnMinError_le_one_local hP₂.le (by omega))
    have hLower := ENNReal.toReal_mono hFin
      (InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := m) (P := P₂) hM)
    rw [ENNReal.toReal_ofReal (by positivity)] at hLower
    exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-(4 * ((m : ℝ) * P₂) + 2))).trans_le hLower
  have hTail₂ : p ≤ Q_tail (s * a) :=
    awgn_finite_power_transfer_of_code hIso hn hk hR hP₁ ha hkR hLoss hScale C hC hTail
  have ha₂ : 0 ≤ s * a := mul_nonneg (Real.sqrt_nonneg _) ha.le
  have hExp := hTail₂.trans (lemma1_gaussian_tail ha₂).2
  have hLog := Real.log_le_log hp hExp
  rw [Real.log_exp] at hLog
  have hSquare : s ^ 2 = (m : ℝ) * P₂ / E :=
    Real.sq_sqrt (div_nonneg hmP.le hE.le)
  calc
    _ = (s * a) ^ 2 / (2 * (m : ℝ) * P₂) := by
      rw [mul_pow, hSquare]
      dsimp [E, scaleFactor]
      field_simp [ha.ne', hn'.ne', hP₁.ne', hP₂.ne', hm'.ne', hFactor.ne']
      ring
    _ ≤ Fn (n - k) R P₂ / P₂ := by
      change (s * a) ^ 2 / (2 * (m : ℝ) * P₂) ≤ -(1 / (m : ℝ)) * Real.log p / P₂
      field_simp [hm'.ne', hP₂.ne']
      linarith

/-- The manuscript's same-rate finite-block power transfer, with logarithmic
loss and no assumed coding-theoretic transfer statement. -/
theorem awgn_isoperimetric_power_transfer (hIso : GaussianIsoperimetricEnlargement)
    {R P₁ P₂ η : ℝ} (hR : 0 < R) (hP₁ : 0 < P₁) (hP : P₁ < P₂) (hη : 0 < η) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧
      ∀ n : ℕ, N ≤ n → η ≤ Fn n R P₁ →
        let k := Nat.ceil (Real.log 16 / R)
        Fn n R P₁ / P₁ - K * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ Fn (n - k) R P₂ / P₂ := by
  let k := Nat.ceil (Real.log 16 / R)
  let B := 2 * (4 * P₁ + 2 + Real.log 2)
  let C₀ := 8 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2)
  let C₁ := max 1 C₀
  let reserve (n : ℕ) := Real.log (C₁ * (1 + Real.sqrt (B * (n : ℝ))))
  have hP₂ := hP₁.trans hP
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 1 ≤ C₁ := le_max_left _ _
  obtain ⟨K₀, hK₀, hBound⟩ := gaussian_tail_reserve_logarithmic
    (zero_lt_one.trans_le hC₁) hB
  have hSmall : ∀ᶠ n : ℕ in atTop, K₀ * Real.log ((n : ℝ) + 1) / (n : ℝ) < η / 2 := by
    have hLim : Tendsto (fun n : ℕ => K₀ * Real.log ((n : ℝ) + 1) / (n : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, mul_div_assoc] using tendsto_log_add_one_div_nat.const_mul K₀
    exact hLim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hSmall
  obtain ⟨N₂, hN₂⟩ := awgn_eventual_projection_power_window k hP₁ hP hη
  let K := K₀ / P₁ + (k : ℝ) / Real.log 2
  refine ⟨K, max N₁ N₂, by dsimp [K]; positivity, fun n hn hRel => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  obtain ⟨hnPos, hk, hWindow⟩ := hN₂ n hn₂
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnge : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have hLogn : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hReserve₀ : 0 ≤ reserve n := by
    apply Real.log_nonneg
    refine one_le_mul_of_one_le_of_one_le hC₁ ?_
    linarith [Real.sqrt_nonneg (B * (n : ℝ))]
  have hReserve : reserve n ≤ K₀ * Real.log ((n : ℝ) + 1) := hBound n hnPos
  have hReserveSmall : reserve n < (n : ℝ) * (η / 2) := by
    apply hReserve.trans_lt
    simpa only [mul_comm (η / 2) (n : ℝ)] using (div_lt_iff₀ hn').mp (hN₁ n hn₁)
  let A := (n : ℝ) * Fn n R P₁
  let a := Real.sqrt (2 * (A - reserve n))
  have ha₀ : 0 < 2 * (A - reserve n) := by
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hRel hn'.le, mul_pos hn' hη]
  have ha : 0 < a := Real.sqrt_pos.mpr ha₀
  have haSq : a ^ 2 = 2 * (A - reserve n) := Real.sq_sqrt ha₀.le
  have haLin : (n : ℝ) * η ≤ a ^ 2 := by
    rw [haSq]
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hRel hn'.le]
  have haBound : a ≤ Real.sqrt (B * (n : ℝ)) := by
    have hF := Fn_le_four_mul_add hnPos hR hP₁
    have hDiv : (2 + Real.log 2) / (n : ℝ) ≤ 2 + Real.log 2 :=
      div_le_self (by positivity) hnge
    have hF' : Fn n R P₁ ≤ B / 2 := by dsimp [B]; linarith
    change Real.sqrt (2 * (A - reserve n)) ≤ _
    exact Real.sqrt_le_sqrt (by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_left hF' hn'.le])
  let M := Mn n R
  let p := awgnMinError n M P₁
  have hM : 2 ≤ M := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hnPos hR
  have hpFin : p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (awgnMinError_le_one_local hP₁.le (by omega))
  have hp : 0 < p.toReal := by
    have h := ENNReal.toReal_mono hpFin
      (InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := n) (P := P₁) hM)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-(4 * ((n : ℝ) * P₁) + 2))).trans_le h
  have hExpA : Real.exp (-A) = p.toReal := by
    have hA : -A = Real.log p.toReal := by dsimp [A, Fn, p, M]; field_simp [hn'.ne']
    rw [hA, Real.exp_log hp]
  have hResForm : Real.log (8 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) *
        (1 + Real.sqrt (B * (n : ℝ)))) ≤ reserve n :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hQ : 8 * p.toReal ≤ Q_tail a := by
    rw [← hExpA]
    refine exp_neg_mul_le_Q_tail_of_reserve (by norm_num) ha.le haBound ?_
    rw [haSq]
    linarith
  have hNear : p < ENNReal.ofReal (2 * p.toReal) := by
    calc
      p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpFin).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨_, ⟨C, hC, rfl⟩, hErr⟩ := sInf_lt_iff.mp hNear
  have hCavg : (awgnAvgErrorProb C 1).toReal ≤ 2 * p.toReal :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hErr.le
  have hTail : 4 * (awgnAvgErrorProb C 1).toReal ≤ Q_tail a := by linarith
  have hkR : Real.log 16 ≤ (k : ℝ) * R := (div_le_iff₀ hR).mp (Nat.le_ceil _)
  obtain ⟨hLoss, hScale⟩ := hWindow a haLin
  have hTransfer := awgn_finite_power_transfer_normalized hIso hnPos hk hR hP₁ hP₂ ha
    hkR hLoss hScale C hC hTail
  have hPenalty : reserve n / P₁ + (k : ℝ) ≤ K * Real.log ((n : ℝ) + 1) := by
    have h₁ := div_le_div_of_nonneg_right hReserve hP₁.le
    have h₂ := mul_le_mul_of_nonneg_left hLogn (by positivity : 0 ≤ (k : ℝ) / Real.log 2)
    rw [div_mul_cancel₀ _ hLog2.ne'] at h₂
    dsimp [K]
    rw [add_mul, div_mul_eq_mul_div]
    exact add_le_add h₁ h₂
  calc
    _ ≤ Fn n R P₁ / P₁ - (reserve n / P₁ + (k : ℝ)) / (n : ℝ) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hPenalty hn'.le) _
    _ = a ^ 2 / (2 * (n : ℝ) * P₁) - (k : ℝ) / (n : ℝ) := by
      rw [haSq]
      dsimp [A]
      field_simp [hn'.ne', hP₁.ne']
      ring
    _ ≤ _ := hTransfer

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
