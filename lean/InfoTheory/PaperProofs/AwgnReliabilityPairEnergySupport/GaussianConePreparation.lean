import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.ConePairEnergy
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianLiftedExpurgation
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianTailThreshold

/-! Preparation of a nearly optimal code for the finite-block cone bound. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel InfoTheory.Problems.AwgnReliabilityLowRate

/-- At blocklengths with positive finite reliability, a nearly optimal code
admits a spherical ML half-subcode with uniformly small conditional error
and a separation exponent within a logarithmic loss of optimal. -/
theorem awgn_cone_lift_near_optimal {R P η : ℝ} (hR : 0 < R) (hP : 0 < P) (hη : 0 < η) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ ∀ n ≥ N, η ≤ Fn n R P →
      ∃ (L : ℕ) (D : AwgnCode (n + 1) L) (Ftilde : ℝ),
        (Mn n R + 1) / 2 ≤ L ∧ L ≤ Mn n R ∧ 2 * (n + 1) < L ∧
        (∀ i, sqNorm (D.encoder i) = (n : ℝ) * P) ∧
        (∀ z j, awgnBlockLLR 1 1 (D.encoder j) z ≤
          awgnBlockLLR 1 1 (D.encoder (D.decoder z)) z) ∧
        (∀ i, (awgnErrorProb D 1 i).toReal ≤ 4 * Real.exp (-(n : ℝ) * Fn n R P)) ∧
        (∀ i j, i ≠ j → 8 * (n : ℝ) * Ftilde ≤ sqDist (D.encoder i) (D.encoder j)) ∧
        η / 2 ≤ Ftilde ∧ Ftilde < P / 4 ∧ Ftilde ≤ Fn n R P ∧
        Fn n R P - Ftilde ≤ K * Real.log ((n : ℝ) + 1) / (n : ℝ) := by
  let B := 2 * (4 * P + 2 + Real.log 2)
  let C₀ := 4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2)
  let C₁ := max 1 C₀
  let reserve (n : ℕ) := Real.log (C₁ * (1 + Real.sqrt (B * (n : ℝ))))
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
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (awgn_half_count_eventually_gt_twice_dimension hR)
  refine ⟨K₀, max (max N₁ N₂) 1, hK₀, fun n hn hRel => ?_⟩
  have hn₁ : N₁ ≤ n := by omega
  have hn₂ : N₂ ≤ n := by omega
  have hnPos : 1 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnge : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have hReserve₀ : 0 ≤ reserve n := by
    apply Real.log_nonneg
    refine one_le_mul_of_one_le_of_one_le hC₁ ?_
    linarith [Real.sqrt_nonneg (B * (n : ℝ))]
  have hReserve : reserve n ≤ K₀ * Real.log ((n : ℝ) + 1) := hBound n hnPos
  have hReserveSmall : reserve n < (n : ℝ) * (η / 2) := by
    apply hReserve.trans_lt
    simpa only [mul_comm (η / 2) (n : ℝ)] using (div_lt_iff₀ hn').mp (hN₁ n hn₁)
  let A := (n : ℝ) * Fn n R P
  let a := Real.sqrt (2 * (A - reserve n))
  have ha₀ : 0 < 2 * (A - reserve n) := by
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hRel hn'.le, mul_pos hn' hη]
  have ha : 0 < a := Real.sqrt_pos.mpr ha₀
  have haSq : a ^ 2 = 2 * (A - reserve n) := Real.sq_sqrt ha₀.le
  have haBound : a ≤ Real.sqrt (B * (n : ℝ)) := by
    have hF := Fn_le_four_mul_add hnPos hR hP
    have hDiv : (2 + Real.log 2) / (n : ℝ) ≤ 2 + Real.log 2 :=
      div_le_self (by positivity) hnge
    have hF' : Fn n R P ≤ B / 2 := by dsimp [B]; linarith
    change Real.sqrt (2 * (A - reserve n)) ≤ _
    exact Real.sqrt_le_sqrt (by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_left hF' hn'.le])
  let M := Mn n R
  let p := awgnMinError n M P
  have hM : 2 ≤ M := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hnPos hR
  have hpFin : p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (awgnMinError_le_one_local hP.le (by omega))
  have hp : 0 < p.toReal := by
    have h := ENNReal.toReal_mono hpFin
      (InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := n) (P := P) hM)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-(4 * ((n : ℝ) * P) + 2))).trans_le h
  have hExpA : Real.exp (-A) = p.toReal := by
    have hA : -A = Real.log p.toReal := by dsimp [A, Fn, p, M]; field_simp [hn'.ne']
    rw [hA, Real.exp_log hp]
  have hResForm : Real.log (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) *
        (1 + Real.sqrt (B * (n : ℝ)))) ≤ reserve n :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hQ : 4 * p.toReal ≤ Q_tail a := by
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
  obtain ⟨L, D, hLCount, hLUpper, hDPower, hDErr, hDDist, hDMax⟩ :=
    awgn_lifted_ml_half_code (by omega : 1 ≤ M) C hC ha (by linarith [hQ, hCavg])
  have hLBig : 2 * (n + 1) < L := (hN₂ n hn₂).trans_le hLCount
  let Ftilde := a ^ 2 / (2 * (n : ℝ))
  have hFT : Ftilde = Fn n R P - reserve n / (n : ℝ) := by
    dsimp [Ftilde]
    rw [haSq]
    dsimp [A]
    field_simp [hn'.ne']
  have hScale : 8 * (n : ℝ) * Ftilde = 4 * a ^ 2 := by
    dsimp [Ftilde]
    field_simp [hn'.ne'] <;> ring
  have hF25 : Ftilde < P / 4 := by
    obtain ⟨i, j, hij, hDUpper⟩ := gaussian_spherical_rankin_pair (by omega : 1 ≤ n + 1) hLBig
      D.encoder (mul_pos hn' hP) hDPower
    rw [← hScale] at hDDist
    have hBound := (hDDist i j hij).trans_lt hDUpper
    rw [show 8 * (n : ℝ) * Ftilde = (n : ℝ) * (8 * Ftilde) by ring,
      show 2 * ((n : ℝ) * P) = (n : ℝ) * (2 * P) by ring] at hBound
    by_contra! hNot
    have hScaleBound := mul_le_mul_of_nonneg_left
      (show 2 * P ≤ 8 * Ftilde by linarith only [hNot]) hn'.le
    exact not_lt_of_ge hScaleBound hBound
  have hErr' (i : Fin L) :
      (awgnErrorProb D 1 i).toReal ≤ 4 * Real.exp (-(n : ℝ) * Fn n R P) := by
    have h := hDErr i
    have hA : -(n : ℝ) * Fn n R P = -A := by dsimp [A]; ring
    rw [hA, hExpA]
    linarith only [h, hCavg]
  have hLoss : Fn n R P - Ftilde ≤ K₀ * Real.log ((n : ℝ) + 1) / (n : ℝ) := by
    rw [hFT, sub_sub_cancel]
    exact div_le_div_of_nonneg_right hReserve hn'.le
  have hLower : η / 2 ≤ Ftilde := by
    rw [hFT]
    have h := (div_lt_iff₀ hn').mpr (show reserve n < η / 2 * (n : ℝ) by
      simpa only [mul_comm (η / 2) (n : ℝ)] using hReserveSmall)
    linarith only [hRel, h]
  refine ⟨L, D, Ftilde, hLCount, hLUpper, hLBig, hDPower, hDMax, hErr', ?_, hLower,
    hF25, ?_, hLoss⟩
  · simpa only [hScale] using hDDist
  · rw [hFT]
    exact sub_le_self _ (div_nonneg hReserve₀ hn'.le)

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
