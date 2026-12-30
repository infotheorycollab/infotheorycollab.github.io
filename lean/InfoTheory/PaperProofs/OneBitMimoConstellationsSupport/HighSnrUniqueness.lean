import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrStrictConvexity
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityPrice

/-! High-SNR uniqueness, full orthant occupancy, and central symmetry for full-row-rank MIMO. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology BigOperators

variable {n r : ℕ}

/-- Sign orthant of a transmit vector under `H`. -/
noncomputable def receiveSignVec (H : Matrix (Fin r) (Fin n) ℝ) (x : Fin n → ℝ) : Fin r → Bool :=
  fun i => decide (0 ≤ (H *ᵥ x) i)

/-- Coordinatewise absolute receive margins of a transmit vector under `H`. -/
noncomputable def receiveAbsMargins (H : Matrix (Fin r) (Fin n) ℝ) (x : Fin n → ℝ) : Fin r → ℝ :=
  fun i => |(H *ᵥ x) i|

theorem signedReceiveMargins_receiveSignVec_abs (H : Matrix (Fin r) (Fin n) ℝ) (x : Fin n → ℝ) :
    signedReceiveMargins (receiveSignVec H x) (receiveAbsMargins H x) = H *ᵥ x := by
  funext i
  unfold signedReceiveMargins receiveSignVec receiveAbsMargins
  by_cases h : 0 ≤ (H *ᵥ x) i
  · simp [h, outputSign, abs_of_nonneg h]
  · simp [h, outputSign, abs_of_neg (lt_of_not_ge h)]

theorem receiveSignVec_of_signedReceiveMargins (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (t : Fin r → ℝ) (ht : ∀ i, 0 < t i) :
    receiveSignVec H (receiveInverseGram H *ᵥ signedReceiveMargins y t) = y := by
  funext i
  unfold receiveSignVec
  rw [receiveInverseGram_rightInverse H hH]
  unfold signedReceiveMargins
  cases hy : y i
  · simp only [outputSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, decide_eq_false_iff_not]
    linarith [ht i]
  · simp only [outputSign, ↓reduceIte, one_mul, decide_eq_true_eq]
    exact (ht i).le

private theorem mulVec_injective_of_row_diag_dom {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (hdom : ∀ y, (∑ z ∈ Finset.univ.erase y, |B y z|) < B y y) :
    Function.Injective B.mulVec := by
  refine (LinearMap.ker_eq_bot (f := B.mulVecLin)).mp ?_
  rw [Submodule.eq_bot_iff]
  intro u hu
  change B *ᵥ u = 0 at hu
  by_contra hne
  obtain ⟨y₁, hy₁⟩ : ∃ y, u y ≠ 0 := Function.ne_iff.mp hne
  obtain ⟨y₀, _, hy₀max⟩ := Finset.exists_max_image Finset.univ (fun y => |u y|) ⟨y₁, Finset.mem_univ y₁⟩
  have hu₀ : 0 < |u y₀| := (abs_pos.mpr hy₁).trans_le (hy₀max y₁ (Finset.mem_univ y₁))
  have hrow : (B *ᵥ u) y₀ = 0 := congrFun hu y₀
  have hsplit : (B *ᵥ u) y₀ = B y₀ y₀ * u y₀ + ∑ z ∈ Finset.univ.erase y₀, B y₀ z * u z := by
    change ∑ z : α, B y₀ z * u z = _
    rw [← Finset.add_sum_erase Finset.univ (fun z => B y₀ z * u z) (Finset.mem_univ y₀)]
  have heq : B y₀ y₀ * u y₀ = -(∑ z ∈ Finset.univ.erase y₀, B y₀ z * u z) := by linarith
  have hBpos : 0 < B y₀ y₀ :=
    (Finset.sum_nonneg fun z _ => abs_nonneg (B y₀ z)).trans_lt (hdom y₀)
  have h1 : B y₀ y₀ * |u y₀| = |∑ z ∈ Finset.univ.erase y₀, B y₀ z * u z| := by
    rw [← abs_of_pos hBpos, ← abs_mul, heq, abs_neg]
  have h2 : |∑ z ∈ Finset.univ.erase y₀, B y₀ z * u z| ≤
      (∑ z ∈ Finset.univ.erase y₀, |B y₀ z|) * |u y₀| := by
    calc
      _ ≤ ∑ z ∈ Finset.univ.erase y₀, |B y₀ z * u z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Finset.univ.erase y₀, |B y₀ z| * |u y₀| := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hy₀max z (Finset.mem_univ z)) (abs_nonneg _)
      _ = (∑ z ∈ Finset.univ.erase y₀, |B y₀ z|) * |u y₀| := (Finset.sum_mul _ _ _).symm
  have h3 : (∑ z ∈ Finset.univ.erase y₀, |B y₀ z|) * |u y₀| < B y₀ y₀ * |u y₀| :=
    mul_lt_mul_of_pos_right (hdom y₀) hu₀
  linarith

/-- A strictly column diagonally dominant square real matrix has injective `mulVec`. -/
theorem mulVec_injective_of_col_diag_dom {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (hdom : ∀ y, (∑ z ∈ Finset.univ.erase y, |A z y|) < A y y) :
    Function.Injective A.mulVec := by
  have hT : Function.Injective Aᵀ.mulVec :=
    mulVec_injective_of_row_diag_dom Aᵀ fun y => by simpa [transpose_apply] using hdom y
  have hdetT : Aᵀ.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Aᵀ)).mpr h0
    exact hv (hT (hAv.trans (mulVec_zero Aᵀ).symm))
  have hdet : A.det ≠ 0 := by rwa [Matrix.det_transpose] at hdetT
  intro u v huv
  by_contra hne
  have h0 : A *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := A)).mp ⟨u - v, sub_ne_zero.mpr hne, h0⟩)

private theorem gaussianMimoMass_diag_ge (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (t : Fin r → ℝ) {M : ℝ}
    (ht : ∀ i, M ≤ t i) :
    gaussianPlus M ^ r ≤
      gaussianMimoMass (H : Fin r → Fin n → ℝ) (receiveInverseGram H *ᵥ signedReceiveMargins y t) y := by
  have hHx := receiveInverseGram_rightInverse H hH (signedReceiveMargins y t)
  have hmono : Monotone gaussianPlus := by
    intro a b hab
    exact ProbabilityTheory.monotone_cdf (gaussianReal 0 1) hab
  have hpos : 0 ≤ gaussianPlus M := ProbabilityTheory.cdf_nonneg _ _
  have hterm (i : Fin r) :
      gaussianPlus M ≤
        gaussianPlus (if y i then rowReadout (H i) (receiveInverseGram H *ᵥ signedReceiveMargins y t)
          else -rowReadout (H i) (receiveInverseGram H *ᵥ signedReceiveMargins y t)) := by
    have hrow : rowReadout (H i) (receiveInverseGram H *ᵥ signedReceiveMargins y t) =
        outputSign (y i) * t i := by
      change (H *ᵥ (receiveInverseGram H *ᵥ signedReceiveMargins y t)) i = signedReceiveMargins y t i
      rw [hHx]
    rw [hrow]
    cases y i <;> simp [outputSign] <;> exact hmono (ht i)
  unfold gaussianMimoMass
  calc
    gaussianPlus M ^ r = ∏ _i : Fin r, gaussianPlus M := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
      gcongr with i _
      exact hterm i

private theorem reflectInput_optimal (H : Matrix (Fin r) (Fin n) ℝ) {P : ℝ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hC : gaussianMimoInformation (H : Fin r → Fin n → ℝ) μ = gaussianMimoCapacity H P) :
    μ.map Neg.neg ∈ powerFeasible n P ∧
      gaussianMimoInformation (H : Fin r → Fin n → ℝ) (μ.map Neg.neg) = gaussianMimoCapacity H P := by
  have hfeas : μ.map Neg.neg ∈ powerFeasible n P := by
    have hc : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
    change (∫⁻ x, ENNReal.ofReal (inputPower x) ∂(μ.toMeasure.map Neg.neg)) ≤ ENNReal.ofReal P
    have hmap := lintegral_map (μ := μ.toMeasure) (g := (Neg.neg : (Fin n → ℝ) → Fin n → ℝ))
      (f := fun x => ENNReal.ofReal (inputPower x)) (ENNReal.continuous_ofReal.comp hc).measurable
      continuous_neg.measurable
    rw [hmap]
    simpa only [powerFeasible, Set.mem_ofPred_eq, inputPower, Pi.neg_apply, neg_sq] using hμ
  have hmass (x : Fin n → ℝ) (y : Fin r → Bool) :
      gaussianMimoMass (H : Fin r → Fin n → ℝ) (-x) y =
        gaussianMimoMass (H : Fin r → Fin n → ℝ) x (reverseSigns y) := by
    unfold gaussianMimoMass
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [rowReadout_neg]
    cases hy : y i <;> simp [reverseSigns, hy]
  have hout (y : Fin r → Bool) :
      gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (μ.map Neg.neg) y =
        gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ (reverseSigns y) := by
    unfold gaussianMimoOutputMass
    rw [show (μ.map Neg.neg).toMeasure = μ.toMeasure.map Neg.neg from rfl]
    rw [integral_map continuous_neg.measurable.aemeasurable
      (gaussianMimoMass_integrable (H : Fin r → Fin n → ℝ) (μ.map Neg.neg) y).aestronglyMeasurable]
    simp_rw [hmass]
  have hcond (x : Fin n → ℝ) :
      conditionalSignEntropy (H : Fin r → Fin n → ℝ) (-x) =
        conditionalSignEntropy (H : Fin r → Fin n → ℝ) x := by
    unfold conditionalSignEntropy
    simp_rw [hmass]
    exact Fintype.sum_equiv reverseSigns _ _ (fun _ => rfl)
  have hinfo : gaussianMimoInformation (H : Fin r → Fin n → ℝ) (μ.map Neg.neg) =
      gaussianMimoInformation (H : Fin r → Fin n → ℝ) μ := by
    unfold gaussianMimoInformation
    simp only [hout]
    have hsum : (∑ y, Real.negMulLog (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ (reverseSigns y))) =
        ∑ y, Real.negMulLog (gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ y) :=
      Fintype.sum_equiv reverseSigns _ _ (fun _ => rfl)
    rw [hsum, show (μ.map Neg.neg).toMeasure = μ.toMeasure.map Neg.neg from rfl,
      integral_map continuous_neg.measurable.aemeasurable
        (conditionalSignEntropy_integrable (H : Fin r → Fin n → ℝ) (μ.map Neg.neg)).aestronglyMeasurable]
    simp_rw [hcond]
  exact ⟨hfeas, hinfo.trans hC⟩

/-- Theorem 4 (Part 1): For all sufficiently large power, the capacity-achieving input
distribution for a full-row-rank channel is unique, supported on exactly `2^r` minimum-power
points (one per open receive orthant) with positive weights, and centrally symmetric. -/
theorem gaussianMimo_highSnr_unique_optimizer (H : Matrix (Fin r) (Fin n) ℝ)
    (hr : 0 < r) (hH : Function.Surjective H.mulVec) :
    ∀ᶠ P in atTop, 0 < P ∧
      ∃ μ : ProbabilityMeasure (Fin n → ℝ),
        μ ∈ powerFeasible n P ∧
        gaussianMimoInformation (H : Fin r → Fin n → ℝ) μ = gaussianMimoCapacity H P ∧
        (∀ ν : ProbabilityMeasure (Fin n → ℝ), ν ∈ powerFeasible n P →
          gaussianMimoInformation (H : Fin r → Fin n → ℝ) ν = gaussianMimoCapacity H P → ν = μ) ∧
        ∃ (t : (Fin r → Bool) → (Fin r → ℝ)) (w : (Fin r → Bool) → ℝ),
          (∀ y i, (3/2 : ℝ) < t y i) ∧
          (∀ y, 0 < w y) ∧
          (∑ y, w y = 1) ∧
          (∀ y, w (reverseSigns y) = w y) ∧
          (∀ y, t (reverseSigns y) = t y) ∧
          (let x := fun y => receiveInverseGram H *ᵥ signedReceiveMargins y (t y)
           Function.Injective x ∧
           μ.toMeasure.support = Set.range x ∧
           (∀ y, (μ.toMeasure {x y}).toReal = w y) ∧
           ∀ (hw : ∀ y, 0 ≤ w y) (hsum : ∑ y, w y = 1),
             μ = atomicInput x w hw hsum) := by
  classical
  -- Choose margin threshold M ≥ 3/2 so that 1 - Φ(M)^r < min(1/2, 1 / (4 * 2^r))
  have hplus_lim : Tendsto (fun M : ℝ => gaussianPlus M ^ r) atTop (𝓝 1) := by
    have h1 : Tendsto gaussianPlus atTop (𝓝 1) :=
      ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)
    simpa only [one_pow] using h1.pow r
  let δM : ℝ := min (1/2) (1 / (4 * (2 : ℝ) ^ r))
  have hδM : 0 < δM := lt_min (by norm_num) (by positivity)
  have hM_ev : ∀ᶠ M : ℝ in atTop, 1 - δM < gaussianPlus M ^ r :=
    (tendsto_order.1 hplus_lim).1 (1 - δM) (by linarith)
  obtain ⟨M, hM_prob, hM_ge⟩ := (hM_ev.and (eventually_ge_atTop (3/2 : ℝ))).exists
  -- Choose log-ratio threshold b small enough for strict convexity and output positivity
  let b : ℝ := min (log 2 / 2) (1 / (2 * (2 + 4 * (r : ℝ))))
  have hb_pos : 0 < b := lt_min (div_pos (log_pos one_lt_two) (by norm_num)) (by positivity)
  have hb_small : b * (2 + 4 * (r : ℝ)) < 7 / 10 := by
    have h1 : b ≤ 1 / (2 * (2 + 4 * (r : ℝ))) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 + 4 * (r : ℝ) := by positivity
    have h2 : b * (2 + 4 * (r : ℝ)) ≤ 1 / 2 := by
      calc b * (2 + 4 * (r : ℝ)) ≤ 1 / (2 * (2 + 4 * (r : ℝ))) * (2 + 4 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 / 2 := by field_simp [hpos.ne']
    linarith
  have hb_log2 : b < log 2 := (min_le_left _ _).trans_lt (half_lt_self (log_pos one_lt_two))
  obtain ⟨η, hη, houtput⟩ := gaussianMimoOutput_log_small_of_deficit (n := n) r hb_pos
  have hH' : Function.Surjective (fun v : Fin n → ℝ => fun i : Fin r => rowReadout (H i) v) := hH
  have hgap_lim : Tendsto (fun P => (r : ℝ) * log 2 - gaussianMimoCapacity (H : Fin r → Fin n → ℝ) P)
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (r : ℝ) * log 2)).sub
      (gaussianMimoCapacity_tendsto_fullRowRank (H : Fin r → Fin n → ℝ) hH')
  have hgap_ev := (tendsto_order.1 hgap_lim).2 η hη
  have hmarg_ev := gaussianMimo_highSnr_support_margins (H : Fin r → Fin n → ℝ) hr hH'
    (by linarith : (0 : ℝ) ≤ M)
  filter_upwards [hmarg_ev, hgap_ev] with P ⟨hP, hmarg⟩ hgap
  refine ⟨hP, ?_⟩
  obtain ⟨μ, hμ, hCμ⟩ := gaussianMimoCapacity_attained (H : Fin r → Fin n → ℝ) hP.le
  obtain ⟨price, hp₀, hp⟩ := gaussianMimoCapacity_has_supergradient (H : Fin r → Fin n → ℝ) hP
  have hprice_pos : 0 < price :=
    gaussianMimoCapacity_fullRowRank_price_pos (H : Fin r → Fin n → ℝ) hr hH' hP.le hp
  let q := gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ
  have hq_bound : ∀ z, |log (q z * (2 : ℝ) ^ r)| ≤ b := by
    have hdef : gaussianSignOutputDeficit (H : Fin r → Fin n → ℝ) μ ≤ η := by
      have h1 := gaussianSignOutputDeficit_le_gap (H : Fin r → Fin n → ℝ) μ
      rw [hCμ] at h1
      exact h1.trans hgap.le
    exact fun z => (houtput (H : Fin r → Fin n → ℝ) μ hdef z).le
  have hq_lb (z : Fin r → Bool) : (2 * (2 : ℝ) ^ r)⁻¹ < q z := by
    have hlog : -log 2 < log (q z * (2 : ℝ) ^ r) := by
      linarith [(abs_le.mp (hq_bound z)).1, hb_log2]
    have hexp := exp_lt_exp.mpr hlog
    have hqz_pos : 0 < q z * (2 : ℝ) ^ r := mul_pos (gaussianMimoOutputMass_pos _ μ z) (by positivity)
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), exp_log hqz_pos] at hexp
    rw [mul_inv]
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hmul : (2 : ℝ)⁻¹ * ((2 : ℝ) ^ r)⁻¹ < q z := by
      have := mul_lt_mul_of_pos_right hexp (inv_pos.mpr h2r)
      rwa [mul_assoc, mul_inv_cancel₀ h2r.ne', mul_one] at this
    exact hmul
  have hstrict (y : Fin r → Bool) :=
    strictConvexOn_orthantDualPayoff H q hprice_pos.le hb_pos.le hb_small hq_bound y
  -- Any support point of ANY optimizer is a minimum-power minimizer of orthantDualPayoff on [3/2, ∞)^r
  have hsupp_min : ∀ (ν : ProbabilityMeasure (Fin n → ℝ)), ν ∈ powerFeasible n P →
      gaussianMimoInformation (H : Fin r → Fin n → ℝ) ν = gaussianMimoCapacity H P →
      ∀ x ∈ ν.toMeasure.support,
        (∀ i, M < receiveAbsMargins H x i) ∧
        x = receiveInverseGram H *ᵥ signedReceiveMargins (receiveSignVec H x) (receiveAbsMargins H x) ∧
        IsMinOn (orthantDualPayoff H q price (receiveSignVec H x))
          {u : Fin r → ℝ | ∀ i, (3/2 : ℝ) ≤ u i} (receiveAbsMargins H x) := by
    intro ν hν hCν x hx
    have hout : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) ν = q :=
      gaussianMimoOutput_unique (H : Fin r → Fin n → ℝ) hP.le hν hμ hCν hCμ
    have hm_x : ∀ i, M < receiveAbsMargins H x i := fun i => hmarg ν hν hCν price hp₀ hp x hx i
    have hmin_pow := (gaussianMimo_positivePrice_minPower (H : Fin r → Fin n → ℝ)
      hP.le hprice_pos hp hν hCν).2 x hx
    have hpre := receiveInverseGram_minPower_unique H hH (x := x) (y := H *ᵥ x) rfl
    have hHx_eq : ∀ i, rowReadout (H i) (receiveInverseGram H *ᵥ (H *ᵥ x)) = rowReadout (H i) x := by
      intro i
      change (H *ᵥ (receiveInverseGram H *ᵥ (H *ᵥ x))) i = (H *ᵥ x) i
      rw [receiveInverseGram_rightInverse H hH]
    have hx_eq : x = receiveInverseGram H *ᵥ signedReceiveMargins (receiveSignVec H x) (receiveAbsMargins H x) := by
      rw [signedReceiveMargins_receiveSignVec_abs]
      exact hpre.2.mp (le_antisymm hpre.1 (hmin_pow _ hHx_eq))
    refine ⟨hm_x, hx_eq, ?_⟩
    intro u hu
    let y := receiveSignVec H x
    let t := receiveAbsMargins H x
    have ht0 : ∀ i, 0 ≤ t i := fun i => abs_nonneg _
    have hu0 : ∀ i, 0 ≤ u i := fun i => by linarith [hu i]
    have hKx := gaussianMimo_kkt_support (H : Fin r → Fin n → ℝ) hP.le hp₀ hp hν hCν hx
    have hKu := gaussianMimo_kkt_upper (H : Fin r → Fin n → ℝ) hP.le hp₀ hp hν hCν
      (receiveInverseGram H *ᵥ signedReceiveMargins y u)
    have h1 := kkt_eq_sub_orthantDualPayoff H hH ν price y t ht0
    have h2 := kkt_eq_sub_orthantDualPayoff H hH ν price y u hu0
    dsimp only at h1 h2
    rw [show gaussianMimoOutputMass H ν = q from hout] at h1 h2
    rw [← hx_eq] at h1
    change gaussianMimoConditionalKl (H : Fin r → Fin n → ℝ) ν x - price * inputPower x =
      (r : ℝ) * log 2 - orthantDualPayoff H q price y t at h1
    change gaussianMimoConditionalKl (H : Fin r → Fin n → ℝ) ν
      (receiveInverseGram H *ᵥ signedReceiveMargins y u) -
      price * inputPower (receiveInverseGram H *ᵥ signedReceiveMargins y u) =
      (r : ℝ) * log 2 - orthantDualPayoff H q price y u at h2
    change orthantDualPayoff H q price y t ≤ orthantDualPayoff H q price y u
    linarith
  -- Construct one representative per orthant: the support point of μ if present, else a fallback
  let fallback (y : Fin r → Bool) : Fin r → ℝ := fun _ => M + 1
  let t : (Fin r → Bool) → (Fin r → ℝ) := fun y =>
    if h : ∃ x ∈ μ.toMeasure.support, receiveSignVec H x = y then
      receiveAbsMargins H (Classical.choose h)
    else fallback y
  have ht_gt_M (y : Fin r → Bool) (i : Fin r) : M < t y i := by
    dsimp only [t]
    split_ifs with h
    · exact (hsupp_min μ hμ hCμ _ (Classical.choose_spec h).1).1 i
    · dsimp only [fallback]; linarith
  have ht_gt_32 (y : Fin r → Bool) (i : Fin r) : (3/2 : ℝ) < t y i :=
    hM_ge.trans_lt (ht_gt_M y i)
  let x : (Fin r → Bool) → (Fin n → ℝ) := fun y =>
    receiveInverseGram H *ᵥ signedReceiveMargins y (t y)
  have hx_sign (y : Fin r → Bool) : receiveSignVec H (x y) = y :=
    receiveSignVec_of_signedReceiveMargins H hH y (t y) fun i => by linarith [ht_gt_32 y i]
  have hx_inj : Function.Injective x := fun y₁ y₂ h => by
    have := congrArg (receiveSignVec H) h
    rwa [hx_sign, hx_sign] at this
  have hμ_cover : μ.toMeasure.support ⊆ Set.range x := by
    intro z hz
    let y := receiveSignVec H z
    refine ⟨y, ?_⟩
    have hex : ∃ v ∈ μ.toMeasure.support, receiveSignVec H v = y := ⟨z, hz, rfl⟩
    let v := Classical.choose hex
    have hv_spec : v ∈ μ.toMeasure.support ∧ receiveSignVec H v = y := Classical.choose_spec hex
    have ht_y : t y = receiveAbsMargins H v := by simp only [t, hex, ↓reduceDIte, v]
    have hz_min := hsupp_min μ hμ hCμ z hz
    have hv_min := hsupp_min μ hμ hCμ v hv_spec.1
    rw [hv_spec.2] at hv_min
    have hteq : receiveAbsMargins H v = receiveAbsMargins H z :=
      (hstrict y).eq_of_isMinOn hv_min.2.2 hz_min.2.2
        (fun i => hM_ge.trans (hv_min.1 i).le) (fun i => hM_ge.trans (hz_min.1 i).le)
    calc
      x y = receiveInverseGram H *ᵥ signedReceiveMargins y (receiveAbsMargins H v) := by
        simp only [x, ht_y]
      _ = receiveInverseGram H *ᵥ signedReceiveMargins y (receiveAbsMargins H z) := by rw [hteq]
      _ = z := hz_min.2.1.symm
  let w : (Fin r → Bool) → ℝ := fun y => (μ.toMeasure {x y}).toReal
  obtain ⟨hw_nonneg, hw_sum, hμ_atomic⟩ :=
    atomicInput_eq_of_support_subset_range μ x hx_inj hμ_cover
  -- Show every orthant has strictly positive weight w y > 0
  have hw_pos : ∀ y, 0 < w y := by
    intro y
    by_contra hle
    have hw0 : w y = 0 := le_antisymm (le_of_not_gt hle) (hw_nonneg y)
    have hqy : q y = ∑ z : Fin r → Bool, w z * gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y := by
      change gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ y = _
      rw [← hμ_atomic]
      unfold gaussianMimoOutputMass
      exact atomicInput_integral x w hw_nonneg hw_sum _
    have hoff (z : Fin r → Bool) (hzy : z ≠ y) :
        gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y ≤ 1 - gaussianPlus M ^ r := by
      have hdiag := gaussianMimoMass_diag_ge H hH z (t z) (fun i => (ht_gt_M z i).le)
      have hsum1 := gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (x z)
      have hle_sum : gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) y +
          gaussianMimoMass (H : Fin r → Fin n → ℝ) (x z) z ≤ 1 := by
        rw [← hsum1]
        have hsub : ({y, z} : Finset (Fin r → Bool)) ⊆ Finset.univ := Finset.subset_univ _
        have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun u _ _ => (gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x z) u).le)
        rwa [Finset.sum_pair hzy.symm] at hpair
      linarith
    have hqy_ub : q y ≤ 1 - gaussianPlus M ^ r := by
      rw [hqy, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y), hw0, zero_mul, zero_add]
      calc
        _ ≤ ∑ z ∈ Finset.univ.erase y, w z * (1 - gaussianPlus M ^ r) :=
          Finset.sum_le_sum fun z hz =>
            mul_le_mul_of_nonneg_left (hoff z (Finset.ne_of_mem_erase hz)) (hw_nonneg z)
        _ = (∑ z ∈ Finset.univ.erase y, w z) * (1 - gaussianPlus M ^ r) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (1 - gaussianPlus M ^ r) := by
          have hsub : ∑ z ∈ Finset.univ.erase y, w z ≤ 1 := by
            rw [← hw_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset y _) (fun z _ _ => hw_nonneg z)
          have h1m : 0 ≤ 1 - gaussianPlus M ^ r := by
            have hle1 : gaussianPlus M ≤ 1 := ProbabilityTheory.cdf_le_one _ _
            have hpow : gaussianPlus M ^ r ≤ 1 := pow_le_one₀ (ProbabilityTheory.cdf_nonneg _ _) hle1
            linarith
          exact mul_le_mul_of_nonneg_right hsub h1m
        _ = 1 - gaussianPlus M ^ r := one_mul _
    have hlt_q : 1 - gaussianPlus M ^ r < q y := by
      have h1 : 1 - gaussianPlus M ^ r < δM := by linarith [hM_prob]
      have h2 : δM ≤ 1 / (4 * (2 : ℝ) ^ r) := min_le_right _ _
      have h3 : 1 / (4 * (2 : ℝ) ^ r) < (2 * (2 : ℝ) ^ r)⁻¹ := by
        rw [one_div]
        exact inv_strictAnti₀ (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) r])
      linarith [hq_lb y]
    linarith
  have hsupp_eq : μ.toMeasure.support = Set.range x := by
    apply Subset.antisymm hμ_cover
    rintro _ ⟨y, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hy : 0 < μ.toMeasure {x y} := (ENNReal.toReal_pos_iff.mp (hw_pos y)).1
    exact hy.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  -- Uniqueness of the optimizer μ
  have huniq : ∀ ν : ProbabilityMeasure (Fin n → ℝ), ν ∈ powerFeasible n P →
      gaussianMimoInformation (H : Fin r → Fin n → ℝ) ν = gaussianMimoCapacity H P → ν = μ := by
    intro ν hν hCν
    have hν_cover : ν.toMeasure.support ⊆ Set.range x := by
      intro z hz
      let y := receiveSignVec H z
      refine ⟨y, ?_⟩
      have hz_min := hsupp_min ν hν hCν z hz
      have hxy_supp : x y ∈ μ.toMeasure.support := hsupp_eq.symm ▸ ⟨y, rfl⟩
      have hx_min := hsupp_min μ hμ hCμ (x y) hxy_supp
      rw [hx_sign y] at hx_min
      have hteq : receiveAbsMargins H (x y) = receiveAbsMargins H z :=
        (hstrict y).eq_of_isMinOn hx_min.2.2 hz_min.2.2
          (fun i => hM_ge.trans (hx_min.1 i).le) (fun i => hM_ge.trans (hz_min.1 i).le)
      calc
        x y = receiveInverseGram H *ᵥ signedReceiveMargins y (receiveAbsMargins H (x y)) := hx_min.2.1
        _ = receiveInverseGram H *ᵥ signedReceiveMargins y (receiveAbsMargins H z) := by rw [hteq]
        _ = z := hz_min.2.1.symm
    let w' : (Fin r → Bool) → ℝ := fun y => (ν.toMeasure {x y}).toReal
    obtain ⟨hw'_nonneg, hw'_sum, hν_atomic⟩ :=
      atomicInput_eq_of_support_subset_range ν x hx_inj hν_cover
    let A : Matrix (Fin r → Bool) (Fin r → Bool) ℝ :=
      fun z y => gaussianMimoMass (H : Fin r → Fin n → ℝ) (x y) z
    have hA_dom : ∀ y, (∑ z ∈ Finset.univ.erase y, |A z y|) < A y y := by
      intro y
      have hsum1 : ∑ z : Fin r → Bool, A z y = 1 := gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (x y)
      have hpos (z : Fin r → Bool) : 0 < A z y := gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x y) z
      have hsum_erase : ∑ z ∈ Finset.univ.erase y, |A z y| = 1 - A y y := by
        have habs : ∀ z ∈ Finset.univ.erase y, |A z y| = A z y := fun z _ => abs_of_pos (hpos z)
        rw [Finset.sum_congr rfl habs]
        have hsplit := Finset.add_sum_erase Finset.univ (fun z => A z y) (Finset.mem_univ y)
        linarith
      have hdiag : (1/2 : ℝ) < A y y := by
        have h1 := gaussianMimoMass_diag_ge H hH y (t y) (fun i => (ht_gt_M y i).le)
        have h2 : (1/2 : ℝ) < gaussianPlus M ^ r := by
          have : δM ≤ 1/2 := min_le_left _ _
          linarith [hM_prob]
        linarith
      linarith
    have hAw : A *ᵥ w' = A *ᵥ w := by
      funext z
      have hout := congrFun (gaussianMimoOutput_unique (H : Fin r → Fin n → ℝ) hP.le hν hμ hCν hCμ) z
      have h1 : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) ν z = (A *ᵥ w') z := by
        rw [← hν_atomic]
        unfold gaussianMimoOutputMass
        rw [atomicInput_integral x w' hw'_nonneg hw'_sum]
        simp only [mulVec, dotProduct, A]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
      have h2 : gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) μ z = (A *ᵥ w) z := by
        rw [← hμ_atomic]
        unfold gaussianMimoOutputMass
        rw [atomicInput_integral x w hw_nonneg hw_sum]
        simp only [mulVec, dotProduct, A]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
      linarith
    have hw_eq : w' = w := mulVec_injective_of_col_diag_dom A hA_dom hAw
    have htrans (u : (Fin r → Bool) → ℝ) (hu : u = w) (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∑ y, u y = 1) :
        atomicInput x u hu0 hu1 = atomicInput x w hw_nonneg hw_sum := by
      subst u; rfl
    exact hν_atomic.symm.trans ((htrans w' hw_eq hw'_nonneg hw'_sum).trans hμ_atomic)
  -- Central symmetry via uniqueness of the reflected optimizer
  have href_eq : μ.map Neg.neg = μ := by
    obtain ⟨hfeas, hinfo⟩ := reflectInput_optimal H hμ hCμ
    exact huniq _ hfeas hinfo
  have hx_symm (y : Fin r → Bool) : -(x y) = x (reverseSigns y) := by
    have hxy_supp : x y ∈ μ.toMeasure.support := hsupp_eq.symm ▸ ⟨y, rfl⟩
    have hneg_supp : -(x y) ∈ μ.toMeasure.support := by
      have hset : (Neg.neg : (Fin n → ℝ) → Fin n → ℝ) ⁻¹' {-(x y)} = {x y} := by
        ext v; simp
      have hmeas : μ.toMeasure {-(x y)} = μ.toMeasure {x y} := by
        have h1 : (μ.map Neg.neg).toMeasure {-(x y)} = μ.toMeasure {x y} := by
          rw [show (μ.map Neg.neg).toMeasure = μ.toMeasure.map Neg.neg from rfl,
            Measure.map_apply continuous_neg.measurable (measurableSet_singleton _), hset]
        rwa [href_eq] at h1
      rw [Measure.mem_support_iff_forall]
      intro U hU
      have hy : 0 < μ.toMeasure {-(x y)} := by
        rw [hmeas]
        exact (ENNReal.toReal_pos_iff.mp (hw_pos y)).1
      exact hy.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    obtain ⟨y', hy'⟩ := hμ_cover hneg_supp
    have hsign_neg : receiveSignVec H (-(x y)) = reverseSigns y := by
      funext i
      change decide (0 ≤ (H *ᵥ -(x y)) i) = !(y i)
      have hrow : (H *ᵥ -(x y)) i = -(outputSign (y i) * t y i) := by
        rw [mulVec_neg, Pi.neg_apply, show (H *ᵥ x y) i = signedReceiveMargins y (t y) i from
          congrFun (receiveInverseGram_rightInverse H hH _) i]
        rfl
      rw [hrow]
      cases hy : y i
      · simp only [outputSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg,
          Bool.not_false, decide_eq_true_eq]
        linarith [ht_gt_32 y i]
      · simp only [outputSign, ↓reduceIte, one_mul, Bool.not_true, decide_eq_false_iff_not]
        linarith [ht_gt_32 y i]
    have hy'eq : y' = reverseSigns y := by
      rw [← hx_sign y', hy', hsign_neg]
    rw [← hy'eq, hy']
  have ht_symm (y : Fin r → Bool) : t (reverseSigns y) = t y := by
    funext i
    have h1 := congrFun (congrArg H.mulVec (hx_symm y)) i
    rw [mulVec_neg, Pi.neg_apply] at h1
    have h2 : (H *ᵥ x y) i = outputSign (y i) * t y i :=
      congrFun (receiveInverseGram_rightInverse H hH _) i
    have h3 : (H *ᵥ x (reverseSigns y)) i = outputSign (reverseSigns y i) * t (reverseSigns y) i :=
      congrFun (receiveInverseGram_rightInverse H hH _) i
    rw [h2, h3] at h1
    cases hy : y i
    · have hrev : reverseSigns y i = true := by simp [reverseSigns, hy]
      rw [hy, hrev] at h1
      simp only [outputSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] at h1
      exact h1.symm
    · have hrev : reverseSigns y i = false := by simp [reverseSigns, hy]
      rw [hy, hrev] at h1
      simp only [outputSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h1
      linarith
  have hw_symm (y : Fin r → Bool) : w (reverseSigns y) = w y := by
    dsimp only [w]
    rw [← hx_symm y]
    have hset : (Neg.neg : (Fin n → ℝ) → Fin n → ℝ) ⁻¹' {-(x y)} = {x y} := by
      ext v; simp
    have hmeas : (μ.map Neg.neg).toMeasure {-(x y)} = μ.toMeasure {x y} := by
      rw [show (μ.map Neg.neg).toMeasure = μ.toMeasure.map Neg.neg from rfl,
        Measure.map_apply continuous_neg.measurable (measurableSet_singleton _), hset]
    rw [href_eq] at hmeas
    rw [hmeas]
  refine ⟨μ, hμ, hCμ, huniq, t, w, ht_gt_32, hw_pos, hw_sum, hw_symm, ht_symm,
    hx_inj, hsupp_eq, fun _ => rfl, ?_⟩
  intro hw' hsum'
  exact hμ_atomic.symm

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``signedReceiveMargins_receiveSignVec_abs,
      ``receiveSignVec_of_signedReceiveMargins,
      ``mulVec_injective_of_col_diag_dom,
      ``gaussianMimo_highSnr_unique_optimizer] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
