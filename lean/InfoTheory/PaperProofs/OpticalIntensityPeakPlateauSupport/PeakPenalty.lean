import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.PeakPenaltyKKT
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.CitedInputs

/-! # Sharp peak-penalty law and near-optimal support bounds (Theorem 3)

This module completes the proof of Theorem 3 of the manuscript:
1. **Step 2 (Signed mass restoration upper bound):** From the unit-interval mass bound of
   `PeakPenaltyKKT`, `P*` has tail mass `p_R = O(e^{-λ R})` and tail first moment
   `b_R = O((1 + R)e^{-λ R})`. Restoring mass and mean on two fixed bounded sets `S₁, S₂`
   yields `C_A(m) - F_R(m) = O_m(e^{-λ R})`.
2. **Step 3 (Double smoothing, Hellinger–KL bound, and empty-interval contradiction):**
   Convolving once more with `φ` gives `g_Q = q_Q * φ = Q * φ^{(2)}`, satisfying
   `c e^{-λ x} ≤ g_{P*}(x) ≤ B e^{-λ x}` and `|√g_Q(x) - √g_{P*}(x)|² ≤ ‖φ‖_∞ D(q_Q ‖ q_{P*})`.
   This yields:
   - `C_A(m) - F_R(m) = Ω_m(e^{-λ R})` (completing Theorem 3(1): `Θ_m(e^{-λ R})`),
   - bounded support gaps `≤ 2D` and sharp tail mass `P*([R, ∞)) = Θ_m(e^{-λ R})`,
   - near-optimal support cardinality lower bound `K_min(m, ε) = Ω_m(ln(1/ε))` (Theorem 3(2)).
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### KL divergence formula for output densities -/

lemma klDiv_output_eq_lintegral_klFun (Q P : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    klDiv (output Q) (output P) =
      ∫⁻ y, ENNReal.ofReal (dens P y * klFun (dens Q y / dens P y)) := by
  have hQ_eq := output_eq_law Q
  have hP_eq := output_eq_law P
  rw [hQ_eq, hP_eq]
  have hmQ : Measurable (fun y => ENNReal.ofReal (dens Q y)) :=
    (dens_continuous Q).measurable.ennreal_ofReal
  have hmP : Measurable (fun y => ENNReal.ofReal (dens P y)) :=
    (dens_continuous P).measurable.ennreal_ofReal
  have hP_ne0 : ∀ y, ENNReal.ofReal (dens P y) ≠ 0 :=
    fun y => (ENNReal.ofReal_pos.mpr (dens_pos P y)).ne'
  have hac : law (dens Q) ≪ law (dens P) := by
    refine (withDensity_absolutelyContinuous volume _).trans ?_
    exact withDensity_absolutelyContinuous' hmP.aemeasurable (ae_of_all _ hP_ne0)
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hrn : (law (dens Q)).rnDeriv (law (dens P)) =ᵐ[volume]
      fun y => ENNReal.ofReal (dens Q y / dens P y) := by
    have h1 := Measure.rnDeriv_withDensity_right (law (dens Q)) volume hmP.aemeasurable
      (ae_of_all _ hP_ne0) (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
    have h2 := Measure.rnDeriv_withDensity volume hmQ
    filter_upwards [h1, h2] with y hy1 hy2
    change (law (dens Q)).rnDeriv (volume.withDensity (fun y => ENNReal.ofReal (dens P y))) y = _
    rw [hy1]
    change (ENNReal.ofReal (dens P y))⁻¹ * (volume.withDensity (fun y => ENNReal.ofReal (dens Q y))).rnDeriv volume y = _
    rw [hy2, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (dens_pos P y).le),
      ENNReal.ofReal_inv_of_pos (dens_pos P y)]
  have hrnP : (law (dens Q)).rnDeriv (law (dens P)) =ᵐ[law (dens P)]
      fun y => ENNReal.ofReal (dens Q y / dens P y) :=
    (withDensity_absolutelyContinuous volume _).ae_le hrn
  have hcongr : ∫⁻ y, ENNReal.ofReal (klFun ((law (dens Q)).rnDeriv (law (dens P)) y).toReal) ∂(law (dens P)) =
      ∫⁻ y, ENNReal.ofReal (klFun (dens Q y / dens P y)) ∂(law (dens P)) := by
    refine lintegral_congr_ae (hrnP.mono fun y hy => ?_)
    dsimp only
    rw [hy, ENNReal.toReal_ofReal (div_nonneg (dens_pos Q y).le (dens_pos P y).le)]
  rw [hcongr]
  unfold law
  have hmg : Measurable (fun y => ENNReal.ofReal (klFun (dens Q y / dens P y))) :=
    (InformationTheory.measurable_klFun.comp
      ((dens_continuous Q).div (dens_continuous P) (fun y => (dens_pos P y).ne')).measurable).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hmP hmg]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (dens_pos P y).le]

lemma klFun_le_sq_sub_one {u : ℝ} (hu : 0 ≤ u) : klFun u ≤ (u - 1) ^ 2 := by
  unfold klFun
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hlog := Real.log_le_sub_one_of_pos hpos
    nlinarith

lemma sq_sqrt_sub_one_le_klFun {u : ℝ} (hu : 0 ≤ u) : (Real.sqrt u - 1) ^ 2 ≤ klFun u := by
  unfold klFun
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · set r := Real.sqrt u
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hsq : r ^ 2 = u := Real.sq_sqrt hu
    have hlog_inv : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at hlog_inv
    have hlog_u : Real.log u = 2 * Real.log r := by
      rw [← hsq, Real.log_pow]; norm_num
    have hmul : r ^ 2 * (1 - r⁻¹) ≤ r ^ 2 * Real.log r :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
    have hsimp : r ^ 2 * (1 - r⁻¹) = r ^ 2 - r := by field_simp [hr.ne']
    rw [hlog_u, ← hsq]
    nlinarith

/-! ### Step 2: Tail mass, tail moment, and signed mass restoration upper bound -/

lemma tail_mass_and_moment_upper {P : Measure ℝ} [IsProbabilityMeasure P] {a l : ℝ}
    (hl : 0 < l) (hmem : ∀ᵐ x ∂P, x ∈ Ici 0)
    (hunit : ∀ u ≥ 0, P.real (Icc u (u + 1)) ≤ Real.exp (1 / 2 - a - l * u)) :
    let C₁ := Real.exp (1 / 2 - a) / (1 - Real.exp (-l))
    let C₂ := Real.exp (1 / 2 - a) * (2 / l * Real.exp (l / 2)) / (1 - Real.exp (-l / 2))
    0 < C₁ ∧ 0 < C₂ ∧
    (∀ R ≥ 0, P.real (Ioi R) ≤ C₁ * Real.exp (-l * R)) ∧
    (∀ R ≥ 0, ∫ x in Ioi R, x ∂P ≤ C₂ * (1 + R) * Real.exp (-l * R)) := by
  intro C₁ C₂
  have h1l : 0 < 1 - Real.exp (-l) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  have h1l2 : 0 < 1 - Real.exp (-l / 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hC₁ : 0 < C₁ := div_pos (Real.exp_pos _) h1l
  have hC₂ : 0 < C₂ := div_pos (mul_pos (Real.exp_pos _) (mul_pos (div_pos two_pos hl) (Real.exp_pos _))) h1l2
  have hmass : ∀ R ≥ 0, P.real (Ioi R) ≤ C₁ * Real.exp (-l * R) := by
    intro R hR
    have hcov : Ioi R ⊆ ⋃ j : ℕ, Icc (R + j) (R + j + 1) := by
      intro x hx
      rw [mem_iUnion]
      refine ⟨Nat.floor (x - R), ?_, ?_⟩
      · have hnn : 0 ≤ x - R := sub_nonneg.mpr hx.le
        have := Nat.floor_le hnn; linarith
      · have := Nat.lt_floor_add_one (x - R); linarith
    have hle : P (Ioi R) ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (1 / 2 - a - l * (R + j))) := by
      calc P (Ioi R) ≤ P (⋃ j : ℕ, Icc (R + j) (R + j + 1)) := measure_mono hcov
        _ ≤ ∑' j : ℕ, P (Icc (R + j) (R + j + 1)) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (1 / 2 - a - l * (R + j))) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal (hunit (R + j) (by positivity))
    have hsum : HasSum (fun j : ℕ => Real.exp (1 / 2 - a - l * (R + j)))
        (C₁ * Real.exp (-l * R)) := by
      have hgeom : HasSum (fun j : ℕ => (Real.exp (-l)) ^ j) (1 - Real.exp (-l))⁻¹ :=
        hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
      have hmul := hgeom.mul_left (Real.exp (1 / 2 - a) * Real.exp (-l * R))
      have hsum' : HasSum (fun j : ℕ => Real.exp (1 / 2 - a - l * (R + j)))
          (Real.exp (1 / 2 - a) * Real.exp (-l * R) * (1 - Real.exp (-l))⁻¹) :=
        hmul.congr_fun fun j => by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      convert hsum' using 1; simp only [C₁]; ring
    have htsum_eq : ∑' j : ℕ, ENNReal.ofReal (Real.exp (1 / 2 - a - l * (R + j))) =
        ENNReal.ofReal (C₁ * Real.exp (-l * R)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum.summable, hsum.tsum_eq]
    rw [htsum_eq] at hle
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC₁.le (Real.exp_pos _).le)] at htr
  have hmom : ∀ R ≥ 0, ∫ x in Ioi R, x ∂P ≤ C₂ * (1 + R) * Real.exp (-l * R) := by
    intro R hR
    have hcov : Ioi R ⊆ ⋃ j : ℕ, Icc (R + j) (R + j + 1) := by
      intro x hx
      rw [mem_iUnion]
      refine ⟨Nat.floor (x - R), ?_, ?_⟩
      · have hnn : 0 ≤ x - R := sub_nonneg.mpr hx.le
        have := Nat.floor_le hnn; linarith
      · have := Nat.lt_floor_add_one (x - R); linarith
    have hlint : ∫⁻ x in Ioi R, ENNReal.ofReal x ∂P ≤
        ∑' j : ℕ, ENNReal.ofReal ((R + j + 1) * Real.exp (1 / 2 - a - l * (R + j))) := by
      calc ∫⁻ x in Ioi R, ENNReal.ofReal x ∂P
          ≤ ∫⁻ x in (⋃ j : ℕ, Icc (R + j) (R + j + 1)), ENNReal.ofReal x ∂P :=
            lintegral_mono_set hcov
        _ ≤ ∑' j : ℕ, ∫⁻ x in Icc (R + j) (R + j + 1), ENNReal.ofReal x ∂P :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal ((R + j + 1) * Real.exp (1 / 2 - a - l * (R + j))) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            have hle1 : ∫⁻ x in Icc (R + j) (R + j + 1), ENNReal.ofReal x ∂P ≤
                ∫⁻ _ in Icc (R + j) (R + j + 1), ENNReal.ofReal (R + j + 1) ∂P :=
              setLIntegral_mono_ae measurable_const.aemeasurable
                (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal hx.2)
            rw [setLIntegral_const] at hle1
            refine hle1.trans ?_
            rw [ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul' le_rfl ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal (hunit (R + j) (by positivity))
    -- Pointwise bound `(R + j + 1) * exp(-l * j) ≤ (1 + R) * (2 / l * exp(l / 2)) * (exp(-l / 2)) ^ j`:
    have hpt : ∀ j : ℕ, (R + j + 1) * Real.exp (1 / 2 - a - l * (R + j)) ≤
        (1 + R) * Real.exp (1 / 2 - a) * (2 / l * Real.exp (l / 2)) * Real.exp (-l * R) *
          (Real.exp (-l / 2)) ^ j := by
      intro j
      have hj1 : (j : ℝ) + 1 ≤ (2 / l) * Real.exp (l / 2 * ((j : ℝ) + 1)) := by
        have h := Real.add_one_le_exp (l / 2 * ((j : ℝ) + 1))
        have hmul := mul_le_mul_of_nonneg_left (show l / 2 * ((j : ℝ) + 1) ≤ Real.exp (l / 2 * ((j : ℝ) + 1)) by linarith)
          (show 0 ≤ 2 / l by positivity)
        have hsimp : 2 / l * (l / 2 * ((j : ℝ) + 1)) = (j : ℝ) + 1 := by field_simp [hl.ne']
        linarith
      have hRj : R + j + 1 ≤ (1 + R) * ((j : ℝ) + 1) := by nlinarith
      have hexp : Real.exp (l / 2 * ((j : ℝ) + 1)) * Real.exp (1 / 2 - a - l * (R + j)) =
          Real.exp (1 / 2 - a) * Real.exp (l / 2) * Real.exp (-l * R) * (Real.exp (-l / 2)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc (R + j + 1) * Real.exp (1 / 2 - a - l * (R + j))
          ≤ ((1 + R) * ((2 / l) * Real.exp (l / 2 * ((j : ℝ) + 1)))) *
              Real.exp (1 / 2 - a - l * (R + j)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact hRj.trans (mul_le_mul_of_nonneg_left hj1 (by linarith))
        _ = (1 + R) * (2 / l) * (Real.exp (l / 2 * ((j : ℝ) + 1)) *
              Real.exp (1 / 2 - a - l * (R + j))) := by ring
        _ = (1 + R) * (2 / l) * (Real.exp (1 / 2 - a) * Real.exp (l / 2) *
              Real.exp (-l * R) * (Real.exp (-l / 2)) ^ j) := by rw [hexp]
        _ = _ := by ring
    have hsum : HasSum (fun j : ℕ => (1 + R) * Real.exp (1 / 2 - a) *
        (2 / l * Real.exp (l / 2)) * Real.exp (-l * R) * (Real.exp (-l / 2)) ^ j)
        (C₂ * (1 + R) * Real.exp (-l * R)) := by
      have hgeom : HasSum (fun j : ℕ => (Real.exp (-l / 2)) ^ j) (1 - Real.exp (-l / 2))⁻¹ :=
        hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      have hmul := hgeom.mul_left ((1 + R) * Real.exp (1 / 2 - a) * (2 / l * Real.exp (l / 2)) * Real.exp (-l * R))
      convert hmul using 1
      simp only [C₂]; ring
    have hlint2 : ∫⁻ x in Ioi R, ENNReal.ofReal x ∂P ≤
        ENNReal.ofReal (C₂ * (1 + R) * Real.exp (-l * R)) := by
      refine hlint.trans ?_
      calc ∑' j : ℕ, ENNReal.ofReal ((R + j + 1) * Real.exp (1 / 2 - a - l * (R + j)))
          ≤ ∑' j : ℕ, ENNReal.ofReal ((1 + R) * Real.exp (1 / 2 - a) *
              (2 / l * Real.exp (l / 2)) * Real.exp (-l * R) * (Real.exp (-l / 2)) ^ j) :=
            ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hpt j)
        _ = ENNReal.ofReal (C₂ * (1 + R) * Real.exp (-l * R)) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq]
    have hint_ioi : IntegrableOn (fun x : ℝ => x) (Ioi R) P := by
      refine ⟨continuous_id.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        (hR.trans hx.le))]
      exact lt_of_le_of_lt hlint2 ENNReal.ofReal_lt_top
    have hreal : ENNReal.ofReal (∫ x in Ioi R, x ∂P) = ∫⁻ x in Ioi R, ENNReal.ofReal x ∂P :=
      ofReal_integral_eq_lintegral_ofReal hint_ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => hR.trans hx.le)
    rw [← hreal] at hlint2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint2
  exact ⟨hC₁, hC₂, hmass, hmom⟩

private lemma exists_two_disjoint_sets {m : ℝ} {P : Measure ℝ} (hm : 0 < m)
    (hP : Feasible (Ici 0) m P) (hopt : info P = capMean m) (hmean : ∫ x, x ∂P = m) :
    ∃ N : ℕ, 0 < P.real (Icc 0 m) ∧ 0 < P.real (Ioc m (m + N + 1)) ∧
      (∫ x in Icc 0 m, x ∂P) / P.real (Icc 0 m) ≤ m ∧
      m < (∫ x in Ioc m (m + N + 1), x ∂P) / P.real (Ioc m (m + N + 1)) := by
  have := hP.prob
  have hS1_pos : 0 < P (Icc 0 m) := by
    by_contra h0; push Not at h0
    have hP0 : P (Icc 0 m) = 0 := nonpos_iff_eq_zero.mp h0
    have hnot : ∀ᵐ x ∂P, x ∉ Icc 0 m := by rw [ae_iff]; convert hP0 using 1; congr 1; ext x; simp
    have hgt : ∀ᵐ x ∂P, m < x := by
      filter_upwards [hP.mem, hnot] with x hx1 hx2
      by_contra hle; push Not at hle; exact hx2 ⟨hx1, hle⟩
    have hdiff_int : Integrable (fun x => x - m) P := hP.integrable.sub (integrable_const m)
    have hdiff_0 : ∫ x, (x - m) ∂P = 0 := by
      rw [integral_sub hP.integrable (integrable_const m), hmean, integral_const, probReal_univ, one_smul, sub_self]
    have hzero := (integral_eq_zero_iff_of_nonneg_ae (hgt.mono fun x hx => by simp; linarith) hdiff_int).mp hdiff_0
    have hcontr : ∀ᵐ x ∂P, False := (hgt.and hzero).mono fun x ⟨h1, h2⟩ => by
      simp only [Pi.zero_apply] at h2; linarith
    have h0' : P univ = 0 := by have := ae_iff.mp hcontr; simpa using this
    simp at h0'
  have hIoi_pos : 0 < P (Ioi m) := by
    by_contra h0; push Not at h0
    have hP0 : P (Ioi m) = 0 := nonpos_iff_eq_zero.mp h0
    have hnot : ∀ᵐ x ∂P, x ∉ Ioi m := by rw [ae_iff]; convert hP0 using 1; congr 1; ext x; simp
    have hle_ae : ∀ᵐ x ∂P, x ≤ m := hnot.mono fun x hx => not_lt.mp hx
    have hdiff_int : Integrable (fun x => m - x) P := (integrable_const m).sub hP.integrable
    have hdiff_0 : ∫ x, (m - x) ∂P = 0 := by
      rw [integral_sub (integrable_const m) hP.integrable, integral_const, probReal_univ, one_smul, hmean, sub_self]
    have hae_m : ∀ᵐ x ∂P, x = m :=
      ((integral_eq_zero_iff_of_nonneg_ae (hle_ae.mono fun x hx => by simp; linarith) hdiff_int).mp hdiff_0).mono
        fun x hx => by simp only [Pi.zero_apply] at hx; linarith
    have hP_dir : P = Measure.dirac m := by
      ext s hs
      rw [Measure.dirac_apply' m hs]
      by_cases hms : m ∈ s
      · rw [Set.indicator_of_mem hms, Pi.one_apply]
        have hsub : ∀ᵐ x ∂P, x ∈ s := hae_m.mono fun x hx => by rwa [hx]
        have hcompl : P sᶜ = 0 := by rw [ae_iff] at hsub; exact hsub
        have hadd := measure_add_measure_compl (μ := P) hs
        rw [hcompl, add_zero, measure_univ] at hadd; exact hadd
      · rw [Set.indicator_of_notMem hms]
        have hsub : ∀ᵐ x ∂P, x ∉ s := hae_m.mono fun x hx => by rwa [hx]
        rw [ae_iff] at hsub; convert hsub using 1; congr 1; ext x; simp
    have hinfo0 : info P = 0 := by
      rw [hP_dir, info_eq_lintegral, lintegral_dirac]
      have : output (Measure.dirac m) = gaussianReal m 1 := by
        ext s hs; rw [output, Measure.bind_apply hs channel.measurable.aemeasurable, lintegral_dirac, channel_apply]
      rw [this, klDiv_self]
    have hpos := capMean_pos hm
    rw [← hopt, hinfo0, ENNReal.toReal_zero] at hpos; linarith
  obtain ⟨N, hS2_pos⟩ : ∃ N : ℕ, 0 < P (Ioc m (m + N + 1)) := by
    by_contra hnone; push Not at hnone
    have hu : Ioi m = ⋃ N : ℕ, Ioc m (m + N + 1) := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      refine ⟨fun hx => ?_, fun ⟨_, h1, _⟩ => h1⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (x - m)
      exact ⟨N, hx, by linarith⟩
    have h0 : P (Ioi m) = 0 := by
      rw [hu]; exact measure_iUnion_null fun N => nonpos_iff_eq_zero.mp (hnone N)
    exact hIoi_pos.ne' h0
  have hp₁ : 0 < P.real (Icc 0 m) := ENNReal.toReal_pos hS1_pos.ne' (measure_ne_top _ _)
  have hp₂ : 0 < P.real (Ioc m (m + N + 1)) := ENNReal.toReal_pos hS2_pos.ne' (measure_ne_top _ _)
  refine ⟨N, hp₁, hp₂, ?_, ?_⟩
  · rw [div_le_iff₀ hp₁]
    have h1 : ∫ x in Icc 0 m, x ∂P ≤ ∫ _ in Icc 0 m, m ∂P :=
      setIntegral_mono_on hP.integrable.integrableOn (integrableOn_const (measure_ne_top _ _))
        measurableSet_Icc fun x hx => hx.2
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith
  · rw [lt_div_iff₀ hp₂]
    have hdiff_pos : 0 < ∫ x in Ioc m (m + N + 1), (x - m) ∂P := by
      have hgt : ∀ᵐ x ∂(P.restrict (Ioc m (m + N + 1))), 0 < x - m :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => sub_pos.mpr hx.1
      have hnn : 0 ≤ ∫ x in Ioc m (m + N + 1), (x - m) ∂P := integral_nonneg_of_ae (hgt.mono fun _ h => h.le)
      rcases eq_or_lt_of_le hnn with heq | hpos
      · exfalso
        have hzero := (integral_eq_zero_iff_of_nonneg_ae (hgt.mono fun _ h => h.le)
          (hP.integrable.sub (integrable_const m)).integrableOn).mp heq.symm
        have hfalse : ∀ᵐ x ∂(P.restrict (Ioc m (m + N + 1))), False := (hgt.and hzero).mono fun x ⟨h1, h2⟩ => by
          simp only [Pi.zero_apply] at h2; linarith
        have h0 : P.restrict (Ioc m (m + N + 1)) univ = 0 := by have := ae_iff.mp hfalse; simpa using this
        rw [Measure.restrict_apply_univ] at h0
        exact hS2_pos.ne' h0
      · exact hpos
    rw [integral_sub hP.integrable.integrableOn (integrableOn_const (measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul] at hdiff_pos
    linarith

private lemma klDiv_withDensity_output_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    {Mw : ℝ} (hMw : ∀ x, |w x - 1| ≤ Mw)
    (hQ_prob : IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (w x)))) :
    klDiv (output (P.withDensity (fun x => ENNReal.ofReal (w x)))) (output P) ≤
      ∫⁻ x, ENNReal.ofReal ((w x - 1) ^ 2) ∂P := by
  set Q := P.withDensity (fun x => ENNReal.ofReal (w x))
  rw [klDiv_output_eq_lintegral_klFun Q P]
  have hdensQ : ∀ y : ℝ, dens Q y = ∫ x, w x * normalPdf (y - x) ∂P := fun y => by
    unfold dens
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul])
  have hpt_y : ∀ y : ℝ, dens P y * klFun (dens Q y / dens P y) ≤
      ∫ x, (w x - 1) ^ 2 * normalPdf (y - x) ∂P := fun y => by
    have h1 : dens P y * klFun (dens Q y / dens P y) ≤
        dens P y * (dens Q y / dens P y - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (klFun_le_sq_sub_one (div_nonneg (dens_pos Q y).le (dens_pos P y).le))
        (dens_pos P y).le
    have h2 : dens P y * (dens Q y / dens P y - 1) ^ 2 = (dens Q y - dens P y) ^ 2 / dens P y := by
      field_simp [(dens_pos P y).ne']
    have hdiff_y : dens Q y - dens P y = ∫ x, (w x - 1) * normalPdf (y - x) ∂P := by
      rw [hdensQ y, dens, ← integral_sub ?_ (dens_integrable P y)]
      · refine integral_congr_ae (ae_of_all _ fun x => by ring)
      · refine Integrable.mono' (integrable_const ((Mw + 1) * peakDensity))
          (hw_meas.aestronglyMeasurable.mul
            (continuous_normalPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x), abs_of_pos (normalPdf_pos _)]
        have hw_le : w x ≤ Mw + 1 := by linarith [(abs_le.mp (hMw x)).2]
        exact mul_le_mul hw_le (normalPdf_le _) (normalPdf_pos _).le (by linarith [hw_nn x])
    have hcs : (∫ x, (w x - 1) * normalPdf (y - x) ∂P) ^ 2 ≤
        (∫ x, (w x - 1) ^ 2 * normalPdf (y - x) ∂P) * dens P y := by
      set A := ∫ x, (w x - 1) ^ 2 * normalPdf (y - x) ∂P
      set B := ∫ x, (w x - 1) * normalPdf (y - x) ∂P
      set C := dens P y
      have hC : 0 < C := dens_pos P y
      have hintA : Integrable (fun x => (w x - 1) ^ 2 * normalPdf (y - x)) P := by
        refine Integrable.mono' (integrable_const (Mw ^ 2 * peakDensity))
          (((hw_meas.sub measurable_const).pow_const 2).aestronglyMeasurable.mul
            (continuous_normalPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (normalPdf_pos _).le)]
        have hsq : (w x - 1) ^ 2 ≤ Mw ^ 2 := by
          rw [← sq_abs (w x - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMw x) 2
        exact mul_le_mul hsq (normalPdf_le _) (normalPdf_pos _).le (sq_nonneg _)
      have hintB : Integrable (fun x => (w x - 1) * normalPdf (y - x)) P := by
        refine Integrable.mono' (integrable_const (Mw * peakDensity))
          ((hw_meas.sub measurable_const).aestronglyMeasurable.mul
            (continuous_normalPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (normalPdf_pos _)]
        exact mul_le_mul (hMw x) (normalPdf_le _) (normalPdf_pos _).le (le_trans (abs_nonneg _) (hMw x))
      set t := B / C
      have hquad : 0 ≤ ∫ x, ((w x - 1) - t) ^ 2 * normalPdf (y - x) ∂P :=
        integral_nonneg fun x => mul_nonneg (sq_nonneg _) (normalPdf_pos _).le
      have hexp : ∫ x, ((w x - 1) - t) ^ 2 * normalPdf (y - x) ∂P = A - 2 * t * B + t ^ 2 * C := by
        have heq : (fun x => ((w x - 1) - t) ^ 2 * normalPdf (y - x)) =
            fun x => ((w x - 1) ^ 2 * normalPdf (y - x) - (2 * t) * ((w x - 1) * normalPdf (y - x))) +
              t ^ 2 * normalPdf (y - x) := by ext x; ring
        rw [heq, integral_add (f := fun x => (w x - 1) ^ 2 * normalPdf (y - x) - (2 * t) * ((w x - 1) * normalPdf (y - x)))
            (g := fun x => t ^ 2 * normalPdf (y - x))
            (hintA.sub (hintB.const_mul (2 * t))) ((dens_integrable P y).const_mul (t ^ 2)),
          integral_sub (f := fun x => (w x - 1) ^ 2 * normalPdf (y - x))
            (g := fun x => (2 * t) * ((w x - 1) * normalPdf (y - x)))
            hintA (hintB.const_mul (2 * t)),
          integral_const_mul, integral_const_mul]
        rfl
      rw [hexp] at hquad
      have hsimp : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
        field_simp [hC.ne']; ring
      rw [show t = B / C from rfl, hsimp, div_nonneg_iff] at hquad
      rcases hquad with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
    rw [h2, hdiff_y] at h1
    exact h1.trans ((div_le_iff₀ (dens_pos P y)).mpr hcs)
  calc ∫⁻ y, ENNReal.ofReal (dens P y * klFun (dens Q y / dens P y))
      ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((w x - 1) ^ 2 * normalPdf (y - x)) ∂P := by
        refine lintegral_mono fun y => ?_
        refine (ENNReal.ofReal_le_ofReal (hpt_y y)).trans ?_
        rw [ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (normalPdf_pos _).le)]
        refine Integrable.mono' (integrable_const (Mw ^ 2 * peakDensity))
          (((hw_meas.sub measurable_const).pow_const 2).aestronglyMeasurable.mul
            (continuous_normalPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (normalPdf_pos _).le)]
        have hsq : (w x - 1) ^ 2 ≤ Mw ^ 2 := by
          rw [← sq_abs (w x - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMw x) 2
        exact mul_le_mul hsq (normalPdf_le _) (normalPdf_pos _).le (sq_nonneg _)
    _ = ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((w x - 1) ^ 2 * normalPdf (y - x))) ∂P := by
        have hm_prod : Measurable (Function.uncurry fun y x : ℝ => ENNReal.ofReal ((w x - 1) ^ 2 * normalPdf (y - x))) :=
          ((((hw_meas.comp measurable_snd).sub measurable_const).pow_const 2).mul
            (continuous_normalPdf.measurable.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
        exact lintegral_lintegral_swap hm_prod.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal ((w x - 1) ^ 2) ∂P := by
        refine lintegral_congr fun x => ?_
        simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
        have hm_n : Measurable (fun y : ℝ => ENNReal.ofReal (normalPdf (y - x))) :=
          (continuous_normalPdf.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
        rw [lintegral_const_mul _ hm_n]
        have hnorm : ∫⁻ y, ENNReal.ofReal (normalPdf (y - x)) = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_normalPdf.comp_sub_right x)
            (ae_of_all _ fun _ => (normalPdf_pos _).le),
            integral_sub_right_eq_self (μ := volume) normalPdf x, integral_normalPdf, ENNReal.ofReal_one]
        rw [hnorm, mul_one]

/-- **Step 2 (Upper bound `C_A(m) - F_R(m) = O_m(e^{-λ R})`) via signed mass restoration.** -/
theorem peak_penalty_upper {m l : ℝ} {P : Measure ℝ} (hm : 0 < m) (hl : 0 < l)
    (hP : Feasible (Ici 0) m P) (hopt : info P = capMean m)
    (hmean : ∫ x, x ∂P = m)
    (hae : ∀ᵐ x ∂P, divergence (dens P) x = ((capMean m).toReal - l * m) + l * x) :
    ∃ C > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      (capMean m).toReal - (capPeak R m).toReal ≤ C * Real.exp (-l * R) := by
  have := hP.prob
  set a := (capMean m).toReal - l * m
  have hunit : ∀ u ≥ 0, P.real (Icc u (u + 1)) ≤ Real.exp (1 / 2 - a - l * u) :=
    fun u _ => unit_interval_mass_le hl hae
  set C₁ := Real.exp (1 / 2 - a) / (1 - Real.exp (-l))
  set C₂ := Real.exp (1 / 2 - a) * (2 / l * Real.exp (l / 2)) / (1 - Real.exp (-l / 2))
  obtain ⟨hC₁, hC₂, hmass, hmom⟩ := tail_mass_and_moment_upper hl hP.mem hunit
  obtain ⟨N, hp₁, hp₂, hu₁_le, hu₂_gt⟩ := exists_two_disjoint_sets hm hP hopt hmean
  set S₁ : Set ℝ := Icc 0 m
  set S₂ : Set ℝ := Ioc m (m + N + 1)
  set p₁ := P.real S₁
  set p₂ := P.real S₂
  set u₁ := (∫ x in S₁, x ∂P) / p₁
  set u₂ := (∫ x in S₂, x ∂P) / p₂
  have hu_diff : 0 < u₂ - u₁ := by linarith
  have hu₁_nn : 0 ≤ u₁ := div_nonneg (setIntegral_nonneg measurableSet_Icc fun x hx => hx.1) hp₁.le
  have hu₂_pos : 0 < u₂ := by linarith
  set K_c := (u₂ * C₁ + C₂) / (u₂ - u₁)
  have hKc : 0 < K_c := div_pos (add_pos (mul_pos hu₂_pos hC₁) hC₂) hu_diff
  have hlim_c : Tendsto (fun R : ℝ => K_c * (1 + R) * Real.exp (-l * R)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have h2 : Tendsto (fun R : ℝ => (l * R) * Real.exp (-(l * R))) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop hl)
    have h3 : Tendsto (fun R : ℝ => Real.exp (-(l * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hl)).congr
        fun R => by simp [neg_mul])
    have h4 : Tendsto (fun R : ℝ => (1 + R) * Real.exp (-l * R)) atTop (𝓝 0) := by
      have := (h3.add (h2.const_mul (1 / l)))
      rw [mul_zero, add_zero] at this
      refine this.congr fun R => ?_
      rw [show -l * R = -(l * R) by ring]
      field_simp [hl.ne']
    simpa [mul_assoc] using h4.const_mul K_c
  have hlim_sq : Tendsto (fun R : ℝ => (1 + R) ^ 2 * Real.exp (-l * R)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hadd : Tendsto (fun R : ℝ => 1 + R) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr fun R => by
        dsimp only [id]; ring
    have h2 : Tendsto (fun R : ℝ => (l * (1 + R)) ^ 2 * Real.exp (-(l * (1 + R)))) atTop (𝓝 0) :=
      h1.comp (hadd.const_mul_atTop hl)
    have h3 := h2.const_mul (Real.exp l / l ^ 2)
    rw [mul_zero] at h3
    refine h3.congr fun R => ?_
    have hexp : Real.exp l * Real.exp (-(l * (1 + R))) = Real.exp (-l * R) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp l / l ^ 2 * ((l * (1 + R)) ^ 2 * Real.exp (-(l * (1 + R))))
        = (1 + R) ^ 2 * (Real.exp l * Real.exp (-(l * (1 + R)))) := by field_simp [hl.ne']
      _ = (1 + R) ^ 2 * Real.exp (-l * R) := by rw [hexp]
  obtain ⟨R₁, hR₁⟩ := (hlim_c.eventually (gt_mem_nhds (lt_min hp₁ hp₂))).exists_forall_of_atTop
  obtain ⟨R₂, hR₂⟩ := (hlim_sq.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  set R₀ := max (max R₁ R₂) (m + N + 2)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C₁ + K_c ^ 2 / p₁ + K_c ^ 2 / p₂, by positivity, R₀, hR₀_pos, fun R hR => ?_⟩
  have hR_ge1 : R₁ ≤ R := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hR
  have hR_ge2 : R₂ ≤ R := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hR
  have hR_gt : m + N + 1 < R := by linarith [(le_max_right _ _).trans hR]
  have hR_nn : 0 ≤ R := hR₀_pos.le.trans hR
  set pR := P.real (Ioi R)
  set bR := ∫ x in Ioi R, x ∂P
  set c₁ := (u₂ * pR - bR) / (u₂ - u₁)
  set c₂ := (bR - u₁ * pR) / (u₂ - u₁)
  have hpR_nn : 0 ≤ pR := ENNReal.toReal_nonneg
  have hbR_nn : 0 ≤ bR := setIntegral_nonneg measurableSet_Ioi fun x hx => hR_nn.trans hx.le
  have hpR_le : pR ≤ C₁ * Real.exp (-l * R) := hmass R hR_nn
  have hbR_le : bR ≤ C₂ * (1 + R) * Real.exp (-l * R) := hmom R hR_nn
  have hc1_abs : |c₁| ≤ K_c * (1 + R) * Real.exp (-l * R) := by
    rw [abs_div, abs_of_pos hu_diff]
    have h1 : |u₂ * pR - bR| ≤ u₂ * pR + bR := by
      have hup : 0 ≤ u₂ * pR := mul_nonneg hu₂_pos.le hpR_nn
      rw [abs_le]; constructor <;> linarith
    have h2 : u₂ * pR ≤ u₂ * C₁ * (1 + R) * Real.exp (-l * R) := by
      have h1R : (1 : ℝ) ≤ 1 + R := by linarith
      have hle1 : u₂ * pR ≤ u₂ * (C₁ * Real.exp (-l * R)) := mul_le_mul_of_nonneg_left hpR_le hu₂_pos.le
      have hle2 : u₂ * (C₁ * Real.exp (-l * R)) * 1 ≤ u₂ * (C₁ * Real.exp (-l * R)) * (1 + R) :=
        mul_le_mul_of_nonneg_left h1R (mul_nonneg hu₂_pos.le (mul_nonneg hC₁.le (Real.exp_pos _).le))
      linarith
    calc |u₂ * pR - bR| / (u₂ - u₁)
        ≤ ((u₂ * C₁ + C₂) * (1 + R) * Real.exp (-l * R)) / (u₂ - u₁) :=
          div_le_div_of_nonneg_right (by linarith) hu_diff.le
      _ = K_c * (1 + R) * Real.exp (-l * R) := by simp only [K_c]; ring
  have hc2_abs : |c₂| ≤ K_c * (1 + R) * Real.exp (-l * R) := by
    rw [abs_div, abs_of_pos hu_diff]
    have h1 : |bR - u₁ * pR| ≤ bR + u₁ * pR := by
      have hup : 0 ≤ u₁ * pR := mul_nonneg hu₁_nn hpR_nn
      rw [abs_le]; constructor <;> linarith
    have h2 : u₁ * pR ≤ u₂ * C₁ * (1 + R) * Real.exp (-l * R) := by
      have h1R : (1 : ℝ) ≤ 1 + R := by linarith
      have hle0 : u₁ * pR ≤ u₂ * pR := mul_le_mul_of_nonneg_right (by linarith) hpR_nn
      have hle1 : u₂ * pR ≤ u₂ * (C₁ * Real.exp (-l * R)) := mul_le_mul_of_nonneg_left hpR_le hu₂_pos.le
      have hle2 : u₂ * (C₁ * Real.exp (-l * R)) * 1 ≤ u₂ * (C₁ * Real.exp (-l * R)) * (1 + R) :=
        mul_le_mul_of_nonneg_left h1R (mul_nonneg hu₂_pos.le (mul_nonneg hC₁.le (Real.exp_pos _).le))
      linarith
    calc |bR - u₁ * pR| / (u₂ - u₁)
        ≤ ((u₂ * C₁ + C₂) * (1 + R) * Real.exp (-l * R)) / (u₂ - u₁) :=
          div_le_div_of_nonneg_right (by linarith) hu_diff.le
      _ = K_c * (1 + R) * Real.exp (-l * R) := by simp only [K_c]; ring
  have hc1_lt : |c₁| < p₁ := lt_of_le_of_lt hc1_abs ((hR₁ R hR_ge1).trans_le (min_le_left _ _))
  have hc2_lt : |c₂| < p₂ := lt_of_le_of_lt hc2_abs ((hR₁ R hR_ge1).trans_le (min_le_right _ _))
  have h1c1 : 0 ≤ 1 + c₁ / p₁ := by
    have : -c₁ / p₁ ≤ 1 := (div_le_one hp₁).mpr (by linarith [(abs_le.mp hc1_lt.le).1])
    rw [neg_div] at this; linarith
  have h1c2 : 0 ≤ 1 + c₂ / p₂ := by
    have : -c₂ / p₂ ≤ 1 := (div_le_one hp₂).mpr (by linarith [(abs_le.mp hc2_lt.le).1])
    rw [neg_div] at this; linarith
  set w : ℝ → ℝ := fun x =>
    (Iic R).indicator (fun _ => (1 : ℝ)) x +
    S₁.indicator (fun _ => c₁ / p₁) x +
    S₂.indicator (fun _ => c₂ / p₂) x
  have hS1_sub : S₁ ⊆ Iic R := fun x hx => hx.2.trans (by linarith)
  have hS2_sub : S₂ ⊆ Iic R := fun x hx => hx.2.trans hR_gt.le
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2.1
  have hw_nn : ∀ x, 0 ≤ w x := fun x => by
    simp only [w]
    by_cases h1 : x ∈ S₁
    · have h2 : x ∉ S₂ := Set.disjoint_left.mp hdisj h1
      rw [Set.indicator_of_mem (hS1_sub h1), Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
      exact h1c1
    · by_cases h2 : x ∈ S₂
      · rw [Set.indicator_of_mem (hS2_sub h2), Set.indicator_of_notMem h1, Set.indicator_of_mem h2, add_zero]
        exact h1c2
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, add_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hw_meas : Measurable w :=
    ((measurable_const.indicator measurableSet_Iic).add
      (measurable_const.indicator measurableSet_Icc)).add
      (measurable_const.indicator measurableSet_Ioc)
  have hw_int : Integrable w P :=
    (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).add
      ((integrable_const (c₁ / p₁)).indicator measurableSet_Icc)).add
      ((integrable_const (c₂ / p₂)).indicator measurableSet_Ioc)
  have hc_sum : c₁ + c₂ = pR := by simp only [c₁, c₂]; field_simp [hu_diff.ne']; ring
  have hc_mom : u₁ * c₁ + u₂ * c₂ = bR := by simp only [c₁, c₂]; field_simp [hu_diff.ne']; ring
  have hw_integral : ∫ x, w x ∂P = 1 := by
    simp only [w]
    rw [integral_add (f := fun x => (Iic R).indicator (fun _ => (1 : ℝ)) x + S₁.indicator (fun _ => c₁ / p₁) x)
        (g := fun x => S₂.indicator (fun _ => c₂ / p₂) x)
        (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).add
          ((integrable_const (c₁ / p₁)).indicator measurableSet_Icc))
        ((integrable_const (c₂ / p₂)).indicator measurableSet_Ioc),
      integral_add (f := fun x => (Iic R).indicator (fun _ => (1 : ℝ)) x)
        (g := fun x => S₁.indicator (fun _ => c₁ / p₁) x)
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        ((integrable_const (c₁ / p₁)).indicator measurableSet_Icc),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Ioc,
      setIntegral_const, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    have hmul1 : p₁ * (c₁ / p₁) = c₁ := mul_div_cancel₀ _ hp₁.ne'
    have hmul2 : p₂ * (c₂ / p₂) = c₂ := mul_div_cancel₀ _ hp₂.ne'
    have hpart : P.real (Iic R) + pR = 1 := by
      have hadd := measure_add_measure_compl (μ := P) (measurableSet_Iic (a := R))
      rw [compl_Iic, measure_univ] at hadd
      have := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at this
      exact this
    change P.real (Iic R) + p₁ * (c₁ / p₁) + p₂ * (c₂ / p₂) = 1
    rw [hmul1, hmul2]; linarith
  set Q := P.withDensity (fun x => ENNReal.ofReal (w x))
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nn), hw_integral, ENNReal.ofReal_one]
  have hQ_ac : Q ≪ P := withDensity_absolutelyContinuous P _
  have hmean_Q : ∫ x, x ∂Q = m := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun x => (ENNReal.ofReal (w x)).toReal • x) = fun x =>
        (Iic R).indicator (fun y => y) x +
        S₁.indicator (fun y => (c₁ / p₁) * y) x +
        S₂.indicator (fun y => (c₂ / p₂) * y) x := by
      ext x; rw [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul]
      simp only [w, add_mul]
      rw [show (Iic R).indicator (fun _ => (1 : ℝ)) x * x = (Iic R).indicator (fun y => y) x by
          by_cases h : x ∈ Iic R <;> simp [Set.indicator, h],
        show S₁.indicator (fun _ => c₁ / p₁) x * x = S₁.indicator (fun y => (c₁ / p₁) * y) x by
          by_cases h : x ∈ S₁ <;> simp [Set.indicator, h],
        show S₂.indicator (fun _ => c₂ / p₂) x * x = S₂.indicator (fun y => (c₂ / p₂) * y) x by
          by_cases h : x ∈ S₂ <;> simp [Set.indicator, h]]
    rw [hrew, integral_add (f := fun x => (Iic R).indicator (fun y => y) x + S₁.indicator (fun y => (c₁ / p₁) * y) x)
        (g := fun x => S₂.indicator (fun y => (c₂ / p₂) * y) x)
        ((hP.integrable.indicator measurableSet_Iic).add
          ((hP.integrable.const_mul (c₁ / p₁)).indicator measurableSet_Icc))
        ((hP.integrable.const_mul (c₂ / p₂)).indicator measurableSet_Ioc),
      integral_add (f := fun x => (Iic R).indicator (fun y => y) x)
        (g := fun x => S₁.indicator (fun y => (c₁ / p₁) * y) x)
        (hP.integrable.indicator measurableSet_Iic)
        ((hP.integrable.const_mul (c₁ / p₁)).indicator measurableSet_Icc),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Ioc, integral_const_mul, integral_const_mul]
    have hpart : (∫ x in Iic R, x ∂P) + bR = m := by
      have h := integral_add_compl (measurableSet_Iic (a := R)) hP.integrable
      rw [compl_Iic, hmean] at h; exact h
    have hm1 : c₁ / p₁ * ∫ x in S₁, x ∂P = u₁ * c₁ := by simp only [u₁]; field_simp [hp₁.ne']
    have hm2 : c₂ / p₂ * ∫ x in S₂, x ∂P = u₂ * c₂ := by simp only [u₂]; field_simp [hp₂.ne']
    rw [hm1, hm2]; linarith
  have hQ_feas : Feasible (Icc 0 R) m Q := by
    refine ⟨hQ_prob, ?_, ?_, hmean_Q.le⟩
    · have h0 : ∀ᵐ x ∂Q, 0 ≤ x := hQ_ac.ae_le hP.mem
      have hR_ae : ∀ᵐ x ∂Q, x ≤ R := by
        rw [ae_iff]
        have hsub : {x : ℝ | ¬x ≤ R} = Ioi R := by ext x; simp
        rw [hsub, withDensity_apply _ measurableSet_Ioi]
        refine (setLIntegral_eq_zero_iff measurableSet_Ioi (hw_meas.ennreal_ofReal)).mpr (ae_of_all _ fun x hx => ?_)
        have h1 : x ∉ Iic R := not_le.mpr (show R < x from hx)
        have h2 : x ∉ S₁ := fun h => h1 (hS1_sub h)
        have h3 : x ∉ S₂ := fun h => h1 (hS2_sub h)
        simp [w, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
      exact (h0.and hR_ae)
    · have hwx_int : Integrable (fun x => w x * x) P := by
        have hrew : (fun x => w x * x) = fun x =>
            (Iic R).indicator (fun y => y) x +
            S₁.indicator (fun y => (c₁ / p₁) * y) x +
            S₂.indicator (fun y => (c₂ / p₂) * y) x := by
          ext x; simp only [w, add_mul]
          rw [show (Iic R).indicator (fun _ => (1 : ℝ)) x * x = (Iic R).indicator (fun y => y) x by
              by_cases h : x ∈ Iic R <;> simp [Set.indicator, h],
            show S₁.indicator (fun _ => c₁ / p₁) x * x = S₁.indicator (fun y => (c₁ / p₁) * y) x by
              by_cases h : x ∈ S₁ <;> simp [Set.indicator, h],
            show S₂.indicator (fun _ => c₂ / p₂) x * x = S₂.indicator (fun y => (c₂ / p₂) * y) x by
              by_cases h : x ∈ S₂ <;> simp [Set.indicator, h]]
        rw [hrew]
        exact ((hP.integrable.indicator measurableSet_Iic).add
          ((hP.integrable.const_mul (c₁ / p₁)).indicator measurableSet_Icc)).add
          ((hP.integrable.const_mul (c₂ / p₂)).indicator measurableSet_Ioc)
      rw [integrable_withDensity_iff hw_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact hwx_int.congr (ae_of_all _ fun x => by
        dsimp only; rw [ENNReal.toReal_ofReal (hw_nn x), mul_comm])
  have hw_bd : ∀ x, |w x - 1| ≤ 1 + |c₁ / p₁| + |c₂ / p₂| := fun x => by
    simp only [w]
    have h1 : |(Iic R).indicator (fun _ => (1 : ℝ)) x - 1| ≤ 1 := by
      by_cases hx : x ≤ R
      · rw [Set.indicator_of_mem (show x ∈ Iic R from hx), sub_self, abs_zero]; exact zero_le_one
      · rw [Set.indicator_of_notMem (show x ∉ Iic R from hx), zero_sub, abs_neg, abs_one]
    have h2 : |S₁.indicator (fun _ => c₁ / p₁) x| ≤ |c₁ / p₁| := by
      by_cases hx : x ∈ S₁
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
    have h3 : |S₂.indicator (fun _ => c₂ / p₂) x| ≤ |c₂ / p₂| := by
      by_cases hx : x ∈ S₂
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
    have hrew : (Iic R).indicator (fun _ => (1 : ℝ)) x + S₁.indicator (fun _ => c₁ / p₁) x +
        S₂.indicator (fun _ => c₂ / p₂) x - 1 =
        ((Iic R).indicator (fun _ => (1 : ℝ)) x - 1) +
        S₁.indicator (fun _ => c₁ / p₁) x + S₂.indicator (fun _ => c₂ / p₂) x := by ring
    rw [hrew]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  have hkl_le : klDiv (output Q) (output P) ≤ ENNReal.ofReal (pR + c₁ ^ 2 / p₁ + c₂ ^ 2 / p₂) := by
    refine (klDiv_withDensity_output_le hw_meas hw_nn hw_bd hQ_prob).trans ?_
    have hsq_eq : (fun x => (w x - 1) ^ 2) = fun x =>
        (Ioi R).indicator (fun _ => (1 : ℝ)) x +
        S₁.indicator (fun _ => (c₁ / p₁) ^ 2) x +
        S₂.indicator (fun _ => (c₂ / p₂) ^ 2) x := by
      ext x; simp only [w]
      by_cases h1 : x ∈ S₁
      · have h2 : x ∉ S₂ := Set.disjoint_left.mp hdisj h1
        have h3 : x ∉ Ioi R := not_lt.mpr (show x ≤ R from hS1_sub h1)
        simp only [Set.indicator_of_mem (hS1_sub h1), Set.indicator_of_mem h1,
          Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]; ring
      · by_cases h2 : x ∈ S₂
        · have h3 : x ∉ Ioi R := not_lt.mpr (show x ≤ R from hS2_sub h2)
          simp only [Set.indicator_of_mem (hS2_sub h2), Set.indicator_of_notMem h1,
            Set.indicator_of_mem h2, Set.indicator_of_notMem h3]; ring
        · by_cases h3 : x ≤ R
          · have h3' : x ∉ Ioi R := not_lt.mpr h3
            simp only [Set.indicator_of_mem (show x ∈ Iic R from h3), Set.indicator_of_notMem h1,
              Set.indicator_of_notMem h2, Set.indicator_of_notMem h3']; ring
          · have h3' : x ∈ Ioi R := not_le.mp h3
            simp only [Set.indicator_of_notMem (show x ∉ Iic R from h3), Set.indicator_of_notMem h1,
              Set.indicator_of_notMem h2, Set.indicator_of_mem h3']; ring
    have hint_sq : Integrable (fun x => (w x - 1) ^ 2) P := by
      rw [hsq_eq]
      exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).add
        ((integrable_const _).indicator measurableSet_Icc)).add
        ((integrable_const _).indicator measurableSet_Ioc)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ => sq_nonneg _), hsq_eq,
      integral_add (f := fun x => (Ioi R).indicator (fun _ => (1 : ℝ)) x + S₁.indicator (fun _ => (c₁ / p₁) ^ 2) x)
        (g := fun x => S₂.indicator (fun _ => (c₂ / p₂) ^ 2) x)
        (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).add
          ((integrable_const _).indicator measurableSet_Icc))
        ((integrable_const _).indicator measurableSet_Ioc),
      integral_add (f := fun x => (Ioi R).indicator (fun _ => (1 : ℝ)) x)
        (g := fun x => S₁.indicator (fun _ => (c₁ / p₁) ^ 2) x)
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
        ((integrable_const _).indicator measurableSet_Icc),
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Ioc,
      setIntegral_const, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    apply le_of_eq; congr 1
    change pR + p₁ * (c₁ / p₁) ^ 2 + p₂ * (c₂ / p₂) ^ 2 = pR + c₁ ^ 2 / p₁ + c₂ ^ 2 / p₂
    field_simp [hp₁.ne', hp₂.ne']
  have hcomp : info Q + klDiv (output Q) (output P) = capMean m := by
    rw [info_add_klDiv_output Q (output P)]
    have hae_Q : ∀ᵐ x ∂Q, klDiv (gaussianReal x 1) (output P) = ENNReal.ofReal (a + l * x) := by
      filter_upwards [hQ_ac.ae_le hae] with x hx
      rw [klDiv_output P x, hx]
    rw [lintegral_congr_ae hae_Q]
    have hint_aff : Integrable (fun x => a + l * x) Q :=
      (integrable_const a).add (hQ_feas.integrable.const_mul l)
    have hnn_aff : 0 ≤ᵐ[Q] fun x => a + l * x := by
      filter_upwards [hQ_ac.ae_le hae] with x hx
      simp only [Pi.zero_apply]; rw [← hx]; exact infoDens_nonneg P x
    rw [← ofReal_integral_eq_lintegral_ofReal hint_aff hnn_aff,
      integral_add (integrable_const a) (hQ_feas.integrable.const_mul l),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean_Q]
    simp only [a, sub_add_cancel, ENNReal.ofReal_toReal (capMean_ne_top m)]
  have hinfo_le_peak : info Q ≤ capPeak R m := info_le_capacityOn hQ_feas
  have hQ_fin : info Q ≠ ∞ := ne_top_of_le_ne_top (capPeak_ne_top R m) hinfo_le_peak
  have hkl_fin : klDiv (output Q) (output P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have htr_comp := congrArg ENNReal.toReal hcomp
  rw [ENNReal.toReal_add hQ_fin hkl_fin] at htr_comp
  have htr_peak := ENNReal.toReal_mono (capPeak_ne_top R m) hinfo_le_peak
  have htr_kl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
  rw [ENNReal.toReal_ofReal (by positivity)] at htr_kl
  have hsq_R : (1 + R) ^ 2 * Real.exp (-l * R) ≤ 1 := (hR₂ R hR_ge2).le
  have hsq_bound : ∀ c_val : ℝ, |c_val| ≤ K_c * (1 + R) * Real.exp (-l * R) →
      c_val ^ 2 ≤ K_c ^ 2 * Real.exp (-l * R) := by
    intro c_val hc_abs
    have hab : c_val ^ 2 ≤ (K_c * (1 + R) * Real.exp (-l * R)) ^ 2 := by
      rw [← sq_abs c_val]; exact pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
    have hmul : K_c ^ 2 * ((1 + R) ^ 2 * Real.exp (-l * R)) * Real.exp (-l * R) ≤
        K_c ^ 2 * 1 * Real.exp (-l * R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_R (sq_nonneg K_c)) (Real.exp_pos _).le
    linarith [show (K_c * (1 + R) * Real.exp (-l * R)) ^ 2 =
      K_c ^ 2 * ((1 + R) ^ 2 * Real.exp (-l * R)) * Real.exp (-l * R) by ring]
  have hc1_sq : c₁ ^ 2 / p₁ ≤ (K_c ^ 2 / p₁) * Real.exp (-l * R) := by
    calc c₁ ^ 2 / p₁ ≤ (K_c ^ 2 * Real.exp (-l * R)) / p₁ :=
          div_le_div_of_nonneg_right (hsq_bound c₁ hc1_abs) hp₁.le
      _ = (K_c ^ 2 / p₁) * Real.exp (-l * R) := by ring
  have hc2_sq : c₂ ^ 2 / p₂ ≤ (K_c ^ 2 / p₂) * Real.exp (-l * R) := by
    calc c₂ ^ 2 / p₂ ≤ (K_c ^ 2 * Real.exp (-l * R)) / p₂ :=
          div_le_div_of_nonneg_right (hsq_bound c₂ hc2_abs) hp₂.le
      _ = (K_c ^ 2 / p₂) * Real.exp (-l * R) := by ring
  linarith

/-! ### Step 3: Double smoothing, Hellinger–KL bound, support gaps, and lower bounds -/

/-- Variance-2 Gaussian density `φ^{(2)}(z) := (4π)^{-1/2} exp(-z² / 4)`. -/
def doubleNormalPdf (z : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 4)

lemma doubleNormalPdf_pos (z : ℝ) : 0 < doubleNormalPdf z := by
  unfold doubleNormalPdf; positivity

lemma doubleNormalPdf_le_one (z : ℝ) : doubleNormalPdf z ≤ 1 := by
  unfold doubleNormalPdf
  have h1 : Real.exp (-z ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  have h2 : (Real.sqrt (4 * Real.pi))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right
    have : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    exact Real.one_le_sqrt.mpr this
  exact mul_le_one₀ h2 (Real.exp_pos _).le h1

lemma conv_normalPdf_eq_doubleNormalPdf (d : ℝ) :
    ∫ y, normalPdf (d - y) * normalPdf y = doubleNormalPdf d := by
  have hrew : ∀ y : ℝ, normalPdf (d - y) * normalPdf y =
      doubleNormalPdf d * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(y - d / 2) ^ 2)) := fun y => by
    rw [normalPdf_formula, normalPdf_formula, doubleNormalPdf]
    have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt Real.pi)⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2; ring
    have hexp : Real.exp (-(1 / 2) * (d - y) ^ 2) * Real.exp (-(1 / 2) * y ^ 2) =
        Real.exp (-d ^ 2 / 4) * Real.exp (-(y - d / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (d - y) ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * y ^ 2))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-(1 / 2) * (d - y) ^ 2) * Real.exp (-(1 / 2) * y ^ 2)) := by ring
      _ = ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt Real.pi)⁻¹) *
          (Real.exp (-d ^ 2 / 4) * Real.exp (-(y - d / 2) ^ 2)) := by rw [hsqrt, hexp]
      _ = _ := by ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun u => Real.exp (-u ^ 2)) (d / 2)]
  have hgauss : ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi := by
    simpa [neg_mul, one_mul] using integral_gaussian (1 : ℝ)
  rw [hgauss, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos), mul_one]

/-- Double-smoothed density `g_Q(x) := (q_Q * φ)(x) = E_Z[q_Q(x + Z)]`. -/
def doubleDens (Q : Measure ℝ) (x : ℝ) : ℝ := ∫ z, dens Q (x + z) ∂noise

lemma doubleDens_eq_conv (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : ℝ) :
    doubleDens Q x = ∫ y, normalPdf (x - y) * dens Q y := by
  unfold doubleDens
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsub := integral_sub_right_eq_self (μ := volume) (fun y => normalPdf (x - y) * dens Q y) (-x)
  rw [← hsub]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [normalPdf, smul_eq_mul, sub_neg_eq_add]
  rw [show x - (z + x) = -z by ring, show z + x = x + z by ring]
  have hsym : gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
    change normalPdf (-z) = normalPdf z; exact normalPdf_neg z
  rw [hsym]

lemma doubleDens_eq_integral_input (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : ℝ) :
    doubleDens Q x = ∫ t, doubleNormalPdf (x - t) ∂Q := by
  rw [doubleDens_eq_conv Q x]
  have hnn : ∀ y t, 0 ≤ normalPdf (x - y) * normalPdf (y - t) :=
    fun y t => mul_nonneg (normalPdf_pos _).le (normalPdf_pos _).le
  have hint_double : Integrable (fun t => doubleNormalPdf (x - t)) Q :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (Continuous.mul continuous_const (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).pow 2).neg.div_const 4))).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (doubleNormalPdf_pos _).le]; exact doubleNormalPdf_le_one _)
  have hint_conv : Integrable (fun y => normalPdf (x - y) * dens Q y) volume :=
    Integrable.mono' ((integrable_normalPdf.comp_sub_left x).mul_const peakDensity)
      ((continuous_normalPdf.comp (continuous_const.sub continuous_id)).mul (dens_continuous Q)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (normalPdf_pos _).le (dens_pos Q y).le)]
        exact mul_le_mul_of_nonneg_left (dens_le Q y) (normalPdf_pos _).le)
  have h1 : ENNReal.ofReal (∫ y, normalPdf (x - y) * dens Q y) =
      ENNReal.ofReal (∫ t, doubleNormalPdf (x - t) ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_conv (ae_of_all _ fun y => mul_nonneg (normalPdf_pos _).le (dens_pos Q y).le),
      ofReal_integral_eq_lintegral_ofReal hint_double (ae_of_all _ fun t => (doubleNormalPdf_pos _).le)]
    have hinner : ∀ y : ℝ, ENNReal.ofReal (normalPdf (x - y) * dens Q y) =
        ∫⁻ t, ENNReal.ofReal (normalPdf (x - y) * normalPdf (y - t)) ∂Q := fun y => by
      rw [dens, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal ((dens_integrable Q y).const_mul _) (ae_of_all _ fun t => hnn y t)]
    simp_rw [hinner]
    rw [lintegral_lintegral_swap ((continuous_normalPdf.measurable.comp (measurable_const.sub measurable_fst)).mul
      (continuous_normalPdf.measurable.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun t => ?_
    have hint_y : Integrable (fun y => normalPdf (x - y) * normalPdf (y - t)) volume :=
      Integrable.mono' ((integrable_normalPdf.comp_sub_left x).mul_const peakDensity)
        ((continuous_normalPdf.comp (continuous_const.sub continuous_id)).mul
          (continuous_normalPdf.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (hnn y t)]
          exact mul_le_mul_of_nonneg_left (normalPdf_le _) (normalPdf_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun y => hnn y t)]
    congr 1
    have hsub := integral_add_right_eq_self (μ := volume) (fun y => normalPdf (x - y) * normalPdf (y - t)) t
    rw [← hsub]
    have heq : (fun y => normalPdf (x - (y + t)) * normalPdf (y + t - t)) =
        fun y => normalPdf ((x - t) - y) * normalPdf y := by
      ext y; rw [add_sub_cancel_right, show x - (y + t) = (x - t) - y by ring]
    rw [heq, conv_normalPdf_eq_doubleNormalPdf (x - t)]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => mul_nonneg (normalPdf_pos _).le (dens_pos Q _).le)
    (integral_nonneg fun _ => (doubleNormalPdf_pos _).le)).mp h1

lemma doubleDens_pos (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : ℝ) : 0 < doubleDens Q x := by
  rw [doubleDens_eq_integral_input Q x]
  have hint : Integrable (fun t => doubleNormalPdf (x - t)) Q :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (Continuous.mul continuous_const (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).pow 2).neg.div_const 4))).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (doubleNormalPdf_pos _).le]; exact doubleNormalPdf_le_one _)
  have hnn : 0 ≤ ∫ t, doubleNormalPdf (x - t) ∂Q := integral_nonneg fun t => (doubleNormalPdf_pos _).le
  rcases eq_or_lt_of_le hnn with heq | hpos
  · exfalso
    have h0 := (integral_eq_zero_iff_of_nonneg (fun t => (doubleNormalPdf_pos _).le) hint).mp heq.symm
    have hfalse : ∀ᵐ t ∂Q, False := h0.mono fun t ht => (doubleNormalPdf_pos (x - t)).ne' ht
    have hQ0 : Q univ = 0 := by have := ae_iff.mp hfalse; simpa using this
    simp at hQ0
  · exact hpos

lemma doubleDens_opt_bounds {P : Measure ℝ} [IsProbabilityMeasure P] {a l : ℝ} (hl : 0 < l)
    (hmem : ∀ᵐ x ∂P, x ∈ Ici 0)
    (hkkt : ∀ x ≥ 0, divergence (dens P) x ≤ a + l * x)
    (hunit : ∀ u ≥ 0, P.real (Icc u (u + 1)) ≤ Real.exp (1 / 2 - a - l * u)) :
    let c := Real.exp (-normalEntropy - a)
    0 < c ∧ (∀ x ≥ 0, c * Real.exp (-l * x) ≤ doubleDens P x) ∧
    ∃ B > 0, ∀ x ≥ 0, doubleDens P x ≤ B * Real.exp (-l * x) := by
  intro c
  have hc : 0 < c := Real.exp_pos _
  -- Lower bound by Jensen on `exp`:
  have hlow : ∀ x ≥ 0, c * Real.exp (-l * x) ≤ doubleDens P x := by
    intro x hx
    have hdiv := hkkt x hx
    rw [divergence_eq_neg_normalEntropy (log_dens_integrable P x)] at hdiv
    have hlog_ge : -normalEntropy - a - l * x ≤ ∫ z, Real.log (dens P (x + z)) ∂noise := by linarith
    have hint_d : Integrable (fun z => dens P (x + z)) noise :=
      Integrable.mono' (integrable_const peakDensity)
        ((dens_continuous P).comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (dens_pos P _).le]; exact dens_le P _)
    have hjens := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (log_dens_integrable P x)
      (hint_d.congr (ae_of_all _ fun z => (Real.exp_log (dens_pos P (x + z))).symm))
    have hrew : ∫ z, Real.exp (Real.log (dens P (x + z))) ∂noise = doubleDens P x :=
      integral_congr_ae (ae_of_all _ fun z => Real.exp_log (dens_pos P (x + z)))
    rw [hrew] at hjens
    have h1 := (Real.exp_le_exp.mpr hlog_ge).trans hjens
    rw [show -normalEntropy - a - l * x = (-normalEntropy - a) + (-l * x) by ring, Real.exp_add] at h1
    exact h1
  -- Upper bound by splitting `[0, ∞)` into `[j, j + 1]` and using `doubleNormalPdf_le` + `hunit`:
  -- On `[j, j + 1]`, `l * (x - j) - (x - j - 1)² / 4`? Even simpler:
  -- For EVERY `x, t ≥ 0`: `l * (x - t) - (x - t)² / 4 ≤ l² + 1 - (x - t)² / 8`?
  -- Wait: `l * u - u² / 8 ≤ 2 * l²` (completing the square!), so
  -- `l * (x - t) - (x - t)² / 4 ≤ 2 * l² - (x - t)² / 8`!
  -- And on `t ∈ [j, j + 1]`, `l * (x - j) ≤ l * (x - t) + l`, and `-(x - t)² / 8`:
  -- Summing `∫_{t ∈ [j, j+1]} exp(-(x-t)²/8)`? Wait: `doubleNormalPdf (x - t) ≤ exp(-(x - t)²/4)`!
  -- Even simpler: for any `x, t ≥ 0`, `exp (l * x) * doubleNormalPdf (x - t) * exp (-l * j) ≤ exp(l) * exp (l * (x - t) - (x - t)²/4) ≤ exp(l + 2*l²) * exp(-(x - t)²/8)`!
  -- And on `[j, j + 1]`, `(|x - j| - 1)_+ ≤ |x - t|`, so `exp (-(x - t)²/8) ≤ exp (-(|x - j| - 1)²/8)` when `|x - j| ≥ 1`, and `≤ 1` otherwise!
  -- Better yet: `(x - t)² ≥ (x - j)² / 2 - 1` for ALL `t ∈ [j, j + 1]` (since `(x - j)² = ((x - t) + (t - j))² ≤ 2 (x - t)² + 2 (t - j)² ≤ 2 (x - t)² + 2`)!!
  -- OH! THAT'S SO CLEAN! NO CASE SPLIT AT ALL!!
  -- Then `exp (-(x - t)² / 8) ≤ exp (1/8) * exp (-(x - j)² / 16)`, and `∑_{j : ℤ} exp (-(x - j)² / 16)` is bounded uniformly in `x` by `∑_{k : ℤ} exp (-(|k| - 1)²/16)` (or `2 * (1 + ∑_{n : ℕ} exp (-n²/16))`)!
  have hB : ∃ B > 0, ∀ x ≥ 0, doubleDens P x ≤ B * Real.exp (-l * x) := by
    have h1_16 : 0 < 1 - Real.exp (-1 / 16) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    set Csum := 3 + 2 * (1 - Real.exp (-1 / 16))⁻¹
    set B := Real.exp (1 / 2 - a + l + 2 * l ^ 2 + 1 / 8) * Csum
    have hB_pos : 0 < B := by positivity
    refine ⟨B, hB_pos, fun x hx => ?_⟩
    rw [doubleDens_eq_integral_input P x]
    have hint_d : Integrable (fun t => doubleNormalPdf (x - t)) P :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (Continuous.mul continuous_const (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).pow 2).neg.div_const 4))).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (doubleNormalPdf_pos _).le]; exact doubleNormalPdf_le_one _)
    have hcov : Ici (0 : ℝ) ⊆ ⋃ j : ℕ, Icc (j : ℝ) ((j : ℝ) + 1) := by
      intro t ht; rw [mem_iUnion]
      exact ⟨Nat.floor t, Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
    -- On `t ∈ [j, j + 1]`: `doubleNormalPdf (x - t) * exp(1/2 - a - l*j) ≤ exp(-l*x) * exp(1/2 - a + l + 2*l² + 1/8) * exp(-(x - j)² / 16)`
    have hpt_j : ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) ((j : ℝ) + 1),
        doubleNormalPdf (x - t) ≤
          Real.exp (-l * x + l * (j : ℝ) + l + 2 * l ^ 2 + 1 / 8 - (x - (j : ℝ)) ^ 2 / 16) := by
      intro j t ht
      have h1 : doubleNormalPdf (x - t) ≤ Real.exp (-(x - t) ^ 2 / 4) := by
        unfold doubleNormalPdf
        have hsqrt : (Real.sqrt (4 * Real.pi))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right
          exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
        exact mul_le_of_le_one_left (Real.exp_pos _).le hsqrt
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hsq_tri : (x - (j : ℝ)) ^ 2 ≤ 2 * (x - t) ^ 2 + 2 := by
        have ht1 : (t - (j : ℝ)) ^ 2 ≤ 1 := by
          have : 0 ≤ t - (j : ℝ) := by linarith [ht.1]
          have : t - (j : ℝ) ≤ 1 := by linarith [ht.2]
          nlinarith
        nlinarith [sq_nonneg ((x - t) - (t - (j : ℝ)))]
      have hcs : l * (x - t) - (x - t) ^ 2 / 8 ≤ 2 * l ^ 2 := by
        nlinarith [sq_nonneg ((x - t) - 4 * l)]
      have hlj : l * (t - (j : ℝ)) ≤ l := by nlinarith [ht.2]
      linarith
    have hlint : ENNReal.ofReal (∫ t, doubleNormalPdf (x - t) ∂P) ≤
        ∑' j : ℕ, ENNReal.ofReal (Real.exp (-l * x) * Real.exp (1 / 2 - a + l + 2 * l ^ 2 + 1 / 8) *
          Real.exp (-(x - (j : ℝ)) ^ 2 / 16)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_d (ae_of_all _ fun _ => (doubleNormalPdf_pos _).le)]
      have hrestrict : ∫⁻ t, ENNReal.ofReal (doubleNormalPdf (x - t)) ∂P =
          ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (doubleNormalPdf (x - t)) ∂P := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr_ae (hmem.mono fun t ht => ?_)
        rw [Set.indicator_of_mem ht]
      rw [hrestrict]
      calc ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (doubleNormalPdf (x - t)) ∂P
          ≤ ∫⁻ t in (⋃ j : ℕ, Icc (j : ℝ) ((j : ℝ) + 1)), ENNReal.ofReal (doubleNormalPdf (x - t)) ∂P :=
            lintegral_mono_set hcov
        _ ≤ ∑' j : ℕ, ∫⁻ t in Icc (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal (doubleNormalPdf (x - t)) ∂P :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-l * x) * Real.exp (1 / 2 - a + l + 2 * l ^ 2 + 1 / 8) *
              Real.exp (-(x - (j : ℝ)) ^ 2 / 16)) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            have h1 : ∫⁻ t in Icc (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal (doubleNormalPdf (x - t)) ∂P ≤
                ∫⁻ _ in Icc (j : ℝ) ((j : ℝ) + 1),
                  ENNReal.ofReal (Real.exp (-l * x + l * (j : ℝ) + l + 2 * l ^ 2 + 1 / 8 - (x - (j : ℝ)) ^ 2 / 16)) ∂P :=
              setLIntegral_mono_ae measurable_const.aemeasurable
                (ae_of_all _ fun t ht => ENNReal.ofReal_le_ofReal (hpt_j j t ht))
            rw [setLIntegral_const] at h1
            refine h1.trans ?_
            have hpj : P (Icc (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (Real.exp (1 / 2 - a - l * (j : ℝ))) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
              exact ENNReal.ofReal_le_ofReal (hunit (j : ℝ) (Nat.cast_nonneg j))
            calc _ ≤ ENNReal.ofReal (Real.exp (-l * x + l * (j : ℝ) + l + 2 * l ^ 2 + 1 / 8 - (x - (j : ℝ)) ^ 2 / 16)) *
                    ENNReal.ofReal (Real.exp (1 / 2 - a - l * (j : ℝ))) := mul_le_mul' le_rfl hpj
              _ = ENNReal.ofReal (Real.exp (-l * x) * Real.exp (1 / 2 - a + l + 2 * l ^ 2 + 1 / 8) *
                    Real.exp (-(x - (j : ℝ)) ^ 2 / 16)) := by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                  congr 2; ring
    -- Bound `∑' j : ℕ, exp(-(x - j)² / 16) ≤ Csum = 3 + 2 * (1 - exp(-1/16))⁻¹`:
    have hsum_j : ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(x - (j : ℝ)) ^ 2 / 16)) ≤
        ENNReal.ofReal Csum := by
      -- For every `j : ℕ`, let `k := Nat.floor x`.
      -- If `j ≤ k`, `(x - j)² ≥ (k - j)² ≥ k - j` (as real); if `j ≥ k + 1`, `(x - j)² ≥ (j - (k + 1))² ≥ j - (k + 1)`!
      set k := Nat.floor x
      have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx
      have hk_gt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have hgeom : HasSum (fun n : ℕ => Real.exp (-(n : ℝ) / 16)) (1 - Real.exp (-1 / 16))⁻¹ := by
        have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-1 / 16)).le
          (Real.exp_lt_one_iff.mpr (by norm_num))
        refine hg.congr_fun fun n => ?_
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hpt_bound : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(x - (j : ℝ)) ^ 2 / 16)) ≤
          ENNReal.ofReal (if j ≤ k then Real.exp (-((k - j : ℕ) : ℝ) / 16) else 0) +
          ENNReal.ofReal (if k + 1 ≤ j then Real.exp (-((j - (k + 1) : ℕ) : ℝ) / 16) else 0) := by
        intro j
        by_cases hjk : j ≤ k
        · have hnot : ¬ k + 1 ≤ j := by omega
          simp only [hjk, ↓reduceIte, hnot, ENNReal.ofReal_zero, add_zero]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hd : ((k - j : ℕ) : ℝ) ≤ x - (j : ℝ) := by
            rw [Nat.cast_sub hjk]; linarith
          have hnn : (0 : ℝ) ≤ ((k - j : ℕ) : ℝ) := Nat.cast_nonneg _
          have hsq : ((k - j : ℕ) : ℝ) ≤ ((k - j : ℕ) : ℝ) ^ 2 := by
            rcases eq_or_lt_of_le (Nat.zero_le (k - j)) with h0 | hpos
            · rw [← h0]; norm_num
            · have h1 : (1 : ℝ) ≤ ((k - j : ℕ) : ℝ) := by exact_mod_cast hpos
              nlinarith
          have hsq2 : ((k - j : ℕ) : ℝ) ^ 2 ≤ (x - (j : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hd 2
          linarith
        · have hk1 : k + 1 ≤ j := by omega
          simp only [hjk, ↓reduceIte, hk1, ENNReal.ofReal_zero, zero_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hd : ((j - (k + 1) : ℕ) : ℝ) ≤ (j : ℝ) - x := by
            rw [Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one]; linarith
          have hnn : (0 : ℝ) ≤ ((j - (k + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
          have hsq : ((j - (k + 1) : ℕ) : ℝ) ≤ ((j - (k + 1) : ℕ) : ℝ) ^ 2 := by
            rcases eq_or_lt_of_le (Nat.zero_le (j - (k + 1))) with h0 | hpos
            · rw [← h0]; norm_num
            · have h1 : (1 : ℝ) ≤ ((j - (k + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
              nlinarith
          have hsq2 : ((j - (k + 1) : ℕ) : ℝ) ^ 2 ≤ ((j : ℝ) - x) ^ 2 := pow_le_pow_left₀ hnn hd 2
          linarith [show ((j : ℝ) - x) ^ 2 = (x - (j : ℝ)) ^ 2 by ring]
      have hleft : ∑' j : ℕ, ENNReal.ofReal (if j ≤ k then Real.exp (-((k - j : ℕ) : ℝ) / 16) else 0) ≤
          ENNReal.ofReal (1 - Real.exp (-1 / 16))⁻¹ := by
        rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj => by
          have : ¬ j ≤ k := by simp at hj; omega
          simp [this]]
        have hfin : ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (if j ≤ k then Real.exp (-((k - j : ℕ) : ℝ) / 16) else 0) =
            ∑ n ∈ Finset.range (k + 1), ENNReal.ofReal (Real.exp (-(n : ℝ) / 16)) := by
          have h1 : ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (if j ≤ k then Real.exp (-((k - j : ℕ) : ℝ) / 16) else 0) =
              ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (Real.exp (-((k - j : ℕ) : ℝ) / 16)) :=
            Finset.sum_congr rfl fun j hj => by
              have : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              simp [this]
          rw [h1]
          simpa [Nat.succ_sub_succ] using Finset.sum_range_reflect (fun n => ENNReal.ofReal (Real.exp (-(n : ℝ) / 16))) (k + 1)
        rw [hfin, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal ((hgeom.summable.sum_le_tsum (Finset.range (k + 1))
          (fun _ _ => (Real.exp_pos _).le)).trans_eq hgeom.tsum_eq)
      have hright : ∑' j : ℕ, ENNReal.ofReal (if k + 1 ≤ j then Real.exp (-((j - (k + 1) : ℕ) : ℝ) / 16) else 0) ≤
          ENNReal.ofReal (1 - Real.exp (-1 / 16))⁻¹ := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        have hfilt : ∑ j ∈ s, ENNReal.ofReal (if k + 1 ≤ j then Real.exp (-((j - (k + 1) : ℕ) : ℝ) / 16) else 0) =
            ∑ j ∈ s.filter (fun j => k + 1 ≤ j), ENNReal.ofReal (Real.exp (-((j - (k + 1) : ℕ) : ℝ) / 16)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : k + 1 ≤ j <;> simp [h]
        rw [hfilt]
        set t := (s.filter (fun j => k + 1 ≤ j)).image (fun j => j - (k + 1))
        have hinj : Set.InjOn (fun j => j - (k + 1)) (s.filter (fun j => k + 1 ≤ j)) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
          dsimp only at heq
          omega
        have himg : ∑ j ∈ s.filter (fun j => k + 1 ≤ j), ENNReal.ofReal (Real.exp (-((j - (k + 1) : ℕ) : ℝ) / 16)) =
            ∑ n ∈ t, ENNReal.ofReal (Real.exp (-(n : ℝ) / 16)) :=
          (Finset.sum_image (f := fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ) / 16))) hinj).symm
        rw [himg, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal ((hgeom.summable.sum_le_tsum t
          (fun _ _ => (Real.exp_pos _).le)).trans_eq hgeom.tsum_eq)
      calc ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(x - (j : ℝ)) ^ 2 / 16))
          ≤ ∑' j : ℕ, (ENNReal.ofReal (if j ≤ k then Real.exp (-((k - j : ℕ) : ℝ) / 16) else 0) +
              ENNReal.ofReal (if k + 1 ≤ j then Real.exp (-((j - (k + 1) : ℕ) : ℝ) / 16) else 0)) :=
            ENNReal.tsum_le_tsum hpt_bound
        _ = _ + _ := ENNReal.tsum_add
        _ ≤ ENNReal.ofReal (1 - Real.exp (-1 / 16))⁻¹ + ENNReal.ofReal (1 - Real.exp (-1 / 16))⁻¹ :=
            add_le_add hleft hright
        _ ≤ ENNReal.ofReal Csum := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by simp only [Csum]; linarith)
    have hfinal : ENNReal.ofReal (∫ t, doubleNormalPdf (x - t) ∂P) ≤
        ENNReal.ofReal (B * Real.exp (-l * x)) := by
      refine hlint.trans ?_
      simp_rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      rw [ENNReal.tsum_mul_left]
      calc _ ≤ ENNReal.ofReal (Real.exp (-l * x) * Real.exp (1 / 2 - a + l + 2 * l ^ 2 + 1 / 8)) *
              ENNReal.ofReal Csum := mul_le_mul' le_rfl hsum_j
        _ = ENNReal.ofReal (B * Real.exp (-l * x)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [B]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal
  exact ⟨hc, hlow, hB⟩

/-- Hellinger–KL bound on double-smoothed densities:
`|√(g_Q(x)) - √(g_P(x))|² ≤ peakDensity * (klDiv (output Q) (output P)).toReal`. -/
lemma hellinger_doubleDens_le_kl (Q P : Measure ℝ) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hfin : klDiv (output Q) (output P) ≠ ∞) (x : ℝ) :
    (Real.sqrt (doubleDens Q x) - Real.sqrt (doubleDens P x)) ^ 2 ≤
      peakDensity * (klDiv (output Q) (output P)).toReal := by
  have hQ_pos : 0 < doubleDens Q x := doubleDens_pos Q x
  have hP_pos : 0 < doubleDens P x := doubleDens_pos P x
  -- Step A: Cauchy-Schwarz gives `∫ φ(x - y) √(q_Q(y) q_P(y)) dy ≤ √(g_Q(x)) √(g_P(x))`,
  -- hence `(√g_Q - √g_P)² ≤ ∫ φ(x - y) (√q_Q(y) - √q_P(y))² dy`:
  have hint_Q : Integrable (fun y => normalPdf (x - y) * dens Q y) volume :=
    Integrable.mono' ((integrable_normalPdf.comp_sub_left x).mul_const peakDensity)
      ((continuous_normalPdf.comp (continuous_const.sub continuous_id)).mul (dens_continuous Q)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (normalPdf_pos _).le (dens_pos Q y).le)]
        exact mul_le_mul_of_nonneg_left (dens_le Q y) (normalPdf_pos _).le)
  have hint_P : Integrable (fun y => normalPdf (x - y) * dens P y) volume :=
    Integrable.mono' ((integrable_normalPdf.comp_sub_left x).mul_const peakDensity)
      ((continuous_normalPdf.comp (continuous_const.sub continuous_id)).mul (dens_continuous P)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (normalPdf_pos _).le (dens_pos P y).le)]
        exact mul_le_mul_of_nonneg_left (dens_le P y) (normalPdf_pos _).le)
  have hint_mid : Integrable (fun y => normalPdf (x - y) * Real.sqrt (dens Q y * dens P y)) volume :=
    Integrable.mono' ((integrable_normalPdf.comp_sub_left x).mul_const peakDensity)
      ((continuous_normalPdf.comp (continuous_const.sub continuous_id)).mul
        (((dens_continuous Q).mul (dens_continuous P)).sqrt)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (normalPdf_pos _).le (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (normalPdf_pos _).le
        exact (Real.sqrt_le_sqrt (mul_le_mul (dens_le Q y) (dens_le P y) (dens_pos P y).le peakDensity_pos.le)).trans_eq
          (Real.sqrt_mul_self peakDensity_pos.le))
  have hcs : ∫ y, normalPdf (x - y) * Real.sqrt (dens Q y * dens P y) ≤
      Real.sqrt (doubleDens Q x) * Real.sqrt (doubleDens P x) := by
    set t := Real.sqrt (doubleDens Q x) / Real.sqrt (doubleDens P x)
    have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hQ_pos) (Real.sqrt_pos.mpr hP_pos)
    have hpt : ∀ y : ℝ, 2 * (normalPdf (x - y) * Real.sqrt (dens Q y * dens P y)) ≤
        t⁻¹ * (normalPdf (x - y) * dens Q y) + t * (normalPdf (x - y) * dens P y) := fun y => by
      have hsq : 0 ≤ (Real.sqrt (t⁻¹ * dens Q y) - Real.sqrt (t * dens P y)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (t⁻¹ * dens Q y) * Real.sqrt (t * dens P y) =
          Real.sqrt (dens Q y * dens P y) := by
        rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr ht.le) (dens_pos Q y).le)]
        congr 1; field_simp [ht.ne']
      have hexp : (Real.sqrt (t⁻¹ * dens Q y) - Real.sqrt (t * dens P y)) ^ 2 =
          t⁻¹ * dens Q y + t * dens P y - 2 * Real.sqrt (dens Q y * dens P y) := by
        have h1 : Real.sqrt (t⁻¹ * dens Q y) ^ 2 = t⁻¹ * dens Q y :=
          Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht.le) (dens_pos Q y).le)
        have h2 : Real.sqrt (t * dens P y) ^ 2 = t * dens P y :=
          Real.sq_sqrt (mul_nonneg ht.le (dens_pos P y).le)
        nlinarith
      have hle : 2 * Real.sqrt (dens Q y * dens P y) ≤ t⁻¹ * dens Q y + t * dens P y := by linarith
      nlinarith [normalPdf_pos (x - y)]
    have hint_le := integral_mono (hint_mid.const_mul 2)
      ((hint_Q.const_mul t⁻¹).add (hint_P.const_mul t)) hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_const_mul, integral_add (f := fun y => t⁻¹ * (normalPdf (x - y) * dens Q y))
        (g := fun y => t * (normalPdf (x - y) * dens P y)) (hint_Q.const_mul t⁻¹) (hint_P.const_mul t),
      integral_const_mul, integral_const_mul, ← doubleDens_eq_conv Q x, ← doubleDens_eq_conv P x] at hint_le
    have hval : t⁻¹ * doubleDens Q x + t * doubleDens P x =
        2 * (Real.sqrt (doubleDens Q x) * Real.sqrt (doubleDens P x)) := by
      set rQ := Real.sqrt (doubleDens Q x)
      set rP := Real.sqrt (doubleDens P x)
      have hrQ : 0 < rQ := Real.sqrt_pos.mpr hQ_pos
      have hrP : 0 < rP := Real.sqrt_pos.mpr hP_pos
      have hsqQ : doubleDens Q x = rQ ^ 2 := (Real.sq_sqrt hQ_pos.le).symm
      have hsqP : doubleDens P x = rP ^ 2 := (Real.sq_sqrt hP_pos.le).symm
      have ht_eq : t = rQ / rP := rfl
      calc t⁻¹ * doubleDens Q x + t * doubleDens P x
          = (rQ / rP)⁻¹ * rQ ^ 2 + (rQ / rP) * rP ^ 2 := by rw [ht_eq, hsqQ, hsqP]
        _ = (rP / rQ) * rQ ^ 2 + (rQ / rP) * rP ^ 2 := by rw [inv_div]
        _ = 2 * (rQ * rP) := by field_simp [hrQ.ne', hrP.ne']; ring
    linarith
  have hstep1 : (Real.sqrt (doubleDens Q x) - Real.sqrt (doubleDens P x)) ^ 2 ≤
      ∫ y, normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2 := by
    have hsq1 : (Real.sqrt (doubleDens Q x) - Real.sqrt (doubleDens P x)) ^ 2 =
        doubleDens Q x + doubleDens P x - 2 * (Real.sqrt (doubleDens Q x) * Real.sqrt (doubleDens P x)) := by
      have := Real.sq_sqrt hQ_pos.le; have := Real.sq_sqrt hP_pos.le; nlinarith
    have hrew : (fun y => normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2) =
        fun y => (normalPdf (x - y) * dens Q y + normalPdf (x - y) * dens P y) -
          2 * (normalPdf (x - y) * Real.sqrt (dens Q y * dens P y)) := by
      ext y
      have h1 := Real.sq_sqrt (dens_pos Q y).le
      have h2 := Real.sq_sqrt (dens_pos P y).le
      rw [Real.sqrt_mul (dens_pos Q y).le]
      calc normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2
          = normalPdf (x - y) * (Real.sqrt (dens Q y) ^ 2 + Real.sqrt (dens P y) ^ 2 -
              2 * (Real.sqrt (dens Q y) * Real.sqrt (dens P y))) := by ring
        _ = normalPdf (x - y) * (dens Q y + dens P y -
              2 * (Real.sqrt (dens Q y) * Real.sqrt (dens P y))) := by rw [h1, h2]
        _ = _ := by ring
    rw [hrew, integral_sub (f := fun y => normalPdf (x - y) * dens Q y + normalPdf (x - y) * dens P y)
        (g := fun y => 2 * (normalPdf (x - y) * Real.sqrt (dens Q y * dens P y)))
        (hint_Q.add hint_P) (hint_mid.const_mul 2),
      integral_add hint_Q hint_P, integral_const_mul, ← doubleDens_eq_conv Q x, ← doubleDens_eq_conv P x]
    linarith
  -- Step B: `normalPdf (x - y) * (√q_Q - √q_P)² ≤ peakDensity * dens P y * klFun (dens Q y / dens P y)`:
  have hpt_kl : ∀ y : ℝ, normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2 ≤
      peakDensity * (dens P y * klFun (dens Q y / dens P y)) := fun y => by
    have h1 := mul_le_mul_of_nonneg_right (normalPdf_le (x - y)) (sq_nonneg (Real.sqrt (dens Q y) - Real.sqrt (dens P y)))
    have h2 : (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2 =
        dens P y * (Real.sqrt (dens Q y / dens P y) - 1) ^ 2 := by
      rw [Real.sqrt_div (dens_pos Q y).le]
      have hPne : Real.sqrt (dens P y) ≠ 0 := (Real.sqrt_pos.mpr (dens_pos P y)).ne'
      have hsqP : Real.sqrt (dens P y) ^ 2 = dens P y := Real.sq_sqrt (dens_pos P y).le
      calc (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2
          = Real.sqrt (dens P y) ^ 2 * (Real.sqrt (dens Q y) / Real.sqrt (dens P y) - 1) ^ 2 := by
            field_simp [hPne]
        _ = dens P y * (Real.sqrt (dens Q y) / Real.sqrt (dens P y) - 1) ^ 2 := by rw [hsqP]
    have h3 : (Real.sqrt (dens Q y / dens P y) - 1) ^ 2 ≤ klFun (dens Q y / dens P y) :=
      sq_sqrt_sub_one_le_klFun (div_nonneg (dens_pos Q y).le (dens_pos P y).le)
    exact h1.trans (mul_le_mul_of_nonneg_left (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (dens_pos P y).le) peakDensity_pos.le)
  have hint_hell : Integrable (fun y => normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2) volume := by
    have hrew : (fun y => normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2) =
        fun y => (normalPdf (x - y) * dens Q y + normalPdf (x - y) * dens P y) -
          2 * (normalPdf (x - y) * Real.sqrt (dens Q y * dens P y)) := by
      ext y; have h1 := Real.sq_sqrt (dens_pos Q y).le; have h2 := Real.sq_sqrt (dens_pos P y).le
      rw [Real.sqrt_mul (dens_pos Q y).le]
      calc normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2
          = normalPdf (x - y) * (Real.sqrt (dens Q y) ^ 2 + Real.sqrt (dens P y) ^ 2 -
              2 * (Real.sqrt (dens Q y) * Real.sqrt (dens P y))) := by ring
        _ = normalPdf (x - y) * (dens Q y + dens P y -
              2 * (Real.sqrt (dens Q y) * Real.sqrt (dens P y))) := by rw [h1, h2]
        _ = _ := by ring
    rw [hrew]; exact (hint_Q.add hint_P).sub (hint_mid.const_mul 2)
  have hlint : ENNReal.ofReal (∫ y, normalPdf (x - y) * (Real.sqrt (dens Q y) - Real.sqrt (dens P y)) ^ 2) ≤
      ENNReal.ofReal peakDensity * klDiv (output Q) (output P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_hell (ae_of_all _ fun _ => mul_nonneg (normalPdf_pos _).le (sq_nonneg _)),
      klDiv_output_eq_lintegral_klFun Q P, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul peakDensity_pos.le]
    exact ENNReal.ofReal_le_ofReal (hpt_kl y)
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hlint
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (normalPdf_pos _).le (sq_nonneg _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal peakDensity_pos.le] at htr
  exact hstep1.trans htr

/-- Empty-interval inequality for `doubleNormalPdf`:
if `x' ∉ (x - D, x + D)` (with `D > 0`), then
`φ^{(2)}(x - x') ≤ e^{-D²/4} (φ^{(2)}(x - D - x') + φ^{(2)}(x + D - x'))`. -/
lemma doubleNormalPdf_outside_le {x D x' : ℝ} (hD : 0 < D) (hout : x' ∉ Ioo (x - D) (x + D)) :
    doubleNormalPdf (x - x') ≤
      Real.exp (-D ^ 2 / 4) * (doubleNormalPdf (x - D - x') + doubleNormalPdf (x + D - x')) := by
  have hcases : x' ≤ x - D ∨ x + D ≤ x' := by
    by_contra h; push Not at h; exact hout h
  unfold doubleNormalPdf
  rcases hcases with hle | hge
  · -- `x - x' ≥ D`: `(x - x')² = (x - D - x')² + 2 D (x - D - x') + D² ≥ (x - D - x')² + D²`
    have h1 : Real.exp (-(x - x') ^ 2 / 4) ≤ Real.exp (-D ^ 2 / 4) * Real.exp (-(x - D - x') ^ 2 / 4) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith
    have hnn : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(x + D - x') ^ 2 / 4) := by positivity
    have hpos : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹ := by positivity
    nlinarith [Real.exp_pos (-D ^ 2 / 4)]
  · -- `x' - x ≥ D`: `(x - x')² = (x + D - x')² + 2 D (x' - x - D) + D² ≥ (x + D - x')² + D²`
    have h1 : Real.exp (-(x - x') ^ 2 / 4) ≤ Real.exp (-D ^ 2 / 4) * Real.exp (-(x + D - x') ^ 2 / 4) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith
    have hnn : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(x - D - x') ^ 2 / 4) := by positivity
    have hpos : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹ := by positivity
    nlinarith [Real.exp_pos (-D ^ 2 / 4)]

private lemma empty_interval_contradiction {m l c B D : ℝ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] (hl : 0 < l) (hc_pos : 0 < c) (hB_pos : 0 < B) (hD_pos : 0 < D)
    (hD_lt : 4 * B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)) < c / 4)
    (hg_low : ∀ x ≥ 0, c * Real.exp (-l * x) ≤ doubleDens P x)
    (hg_up : ∀ x ≥ 0, doubleDens P x ≤ B * Real.exp (-l * x))
    (hgap_kl : info Q + klDiv (output Q) (output P) ≤ capMean m)
    (hQ : Feasible (Ici 0) m Q) {U x : ℝ} (hxD : D ≤ x) (hxU : x + D ≤ U)
    (hδ : (capMean m).toReal - (info Q).toReal ≤ c * Real.exp (-l * U) / (4 * peakDensity)) :
    0 < Q (Ioo (x - D) (x + D)) := by
  have := hQ.prob
  have hQ_fin : info Q ≠ ∞ := ne_top_of_le_ne_top (capMean_ne_top m) (info_le_capacityOn hQ)
  have hkl_fin : klDiv (output Q) (output P) ≠ ∞ :=
    ne_top_of_le_ne_top (capMean_ne_top m) (le_add_self.trans hgap_kl)
  have hkl_le : (klDiv (output Q) (output P)).toReal ≤ (capMean m).toReal - (info Q).toReal := by
    have htr := ENNReal.toReal_mono (capMean_ne_top m) hgap_kl
    rw [ENNReal.toReal_add hQ_fin hkl_fin] at htr; linarith
  have hU_bounds : ∀ y ∈ Icc 0 U,
      (c / 4) * Real.exp (-l * y) ≤ doubleDens Q y ∧ doubleDens Q y ≤ 4 * B * Real.exp (-l * y) := by
    intro y hy
    have hhell := hellinger_doubleDens_le_kl Q P hkl_fin y
    have hgap_y : peakDensity * (klDiv (output Q) (output P)).toReal ≤ (c / 4) * Real.exp (-l * y) := by
      have h1 : Real.exp (-l * U) ≤ Real.exp (-l * y) := Real.exp_le_exp.mpr (by nlinarith [hy.2])
      have h2 : peakDensity * (c * Real.exp (-l * U) / (4 * peakDensity)) = (c / 4) * Real.exp (-l * U) := by
        field_simp [peakDensity_pos.ne']
      nlinarith [peakDensity_pos]
    have hdiff_sq : (Real.sqrt (doubleDens Q y) - Real.sqrt (doubleDens P y)) ^ 2 ≤ (c / 4) * Real.exp (-l * y) :=
      hhell.trans hgap_y
    have hlowP := hg_low y hy.1
    have hupP := hg_up y hy.1
    have hrt_low : Real.sqrt (c * Real.exp (-l * y)) ≤ Real.sqrt (doubleDens P y) := Real.sqrt_le_sqrt hlowP
    have hrt_diff : |Real.sqrt (doubleDens Q y) - Real.sqrt (doubleDens P y)| ≤
        Real.sqrt (c * Real.exp (-l * y)) / 2 := by
      have hsq : |Real.sqrt (doubleDens Q y) - Real.sqrt (doubleDens P y)| ^ 2 ≤
          (Real.sqrt (c * Real.exp (-l * y)) / 2) ^ 2 := by
        rw [sq_abs, div_pow, Real.sq_sqrt (mul_nonneg hc_pos.le (Real.exp_pos _).le)]; linarith
      nlinarith [abs_nonneg (Real.sqrt (doubleDens Q y) - Real.sqrt (doubleDens P y)),
        Real.sqrt_nonneg (c * Real.exp (-l * y))]
    have hrtQ_ge : Real.sqrt (c * Real.exp (-l * y)) / 2 ≤ Real.sqrt (doubleDens Q y) := by
      linarith [(abs_le.mp hrt_diff).1]
    have hrtQ_le : Real.sqrt (doubleDens Q y) ≤ 2 * Real.sqrt (B * Real.exp (-l * y)) := by
      have hrtP_le : Real.sqrt (doubleDens P y) ≤ Real.sqrt (B * Real.exp (-l * y)) := Real.sqrt_le_sqrt hupP
      have hcB : c ≤ B := le_of_mul_le_mul_right (hlowP.trans hupP) (Real.exp_pos _)
      have hrt_cB : Real.sqrt (c * Real.exp (-l * y)) ≤ Real.sqrt (B * Real.exp (-l * y)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcB (Real.exp_pos _).le)
      linarith [(abs_le.mp hrt_diff).2]
    constructor
    · have hsq := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) hrtQ_ge 2
      rw [div_pow, Real.sq_sqrt (mul_nonneg hc_pos.le (Real.exp_pos _).le), Real.sq_sqrt (doubleDens_pos Q y).le] at hsq
      linarith
    · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrtQ_le 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hB_pos.le (Real.exp_pos _).le), Real.sq_sqrt (doubleDens_pos Q y).le] at hsq
      linarith
  by_contra h0; push Not at h0
  have hQ0 : Q (Ioo (x - D) (x + D)) = 0 := nonpos_iff_eq_zero.mp h0
  have hae_out : ∀ᵐ x' ∂Q, x' ∉ Ioo (x - D) (x + D) := by rw [ae_iff]; convert hQ0 using 1; congr 1; ext t; simp
  have hint_d : ∀ z : ℝ, Integrable (fun x' => doubleNormalPdf (z - x')) Q := fun z =>
    Integrable.mono' (integrable_const (1 : ℝ))
      (Continuous.mul continuous_const (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).pow 2).neg.div_const 4))).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (doubleNormalPdf_pos _).le]; exact doubleNormalPdf_le_one _)
  have hle_int := integral_mono_ae (hint_d x)
    (((hint_d (x - D)).add (hint_d (x + D))).const_mul (Real.exp (-D ^ 2 / 4)))
    (hae_out.mono fun x' hx' => doubleNormalPdf_outside_le hD_pos hx')
  simp only [Pi.add_apply] at hle_int
  rw [integral_const_mul, integral_add (f := fun x' => doubleNormalPdf (x - D - x'))
      (g := fun x' => doubleNormalPdf (x + D - x')) (hint_d (x - D)) (hint_d (x + D)),
    ← doubleDens_eq_integral_input Q x, ← doubleDens_eq_integral_input Q (x - D),
    ← doubleDens_eq_integral_input Q (x + D)] at hle_int
  have h1 := (hU_bounds x ⟨by linarith, by linarith⟩).1
  have h2 := (hU_bounds (x - D) ⟨by linarith, by linarith⟩).2
  have h3 := (hU_bounds (x + D) ⟨by linarith, by linarith⟩).2
  have hexp_sum : 4 * B * Real.exp (-l * (x - D)) + 4 * B * Real.exp (-l * (x + D)) =
      4 * B * (Real.exp (l * D) + Real.exp (-l * D)) * Real.exp (-l * x) := by
    rw [show -l * (x - D) = l * D + (-l * x) by ring, show -l * (x + D) = -l * D + (-l * x) by ring,
      Real.exp_add, Real.exp_add]; ring
  have hstrict : Real.exp (-D ^ 2 / 4) * (4 * B * Real.exp (-l * (x - D)) + 4 * B * Real.exp (-l * (x + D))) <
      (c / 4) * Real.exp (-l * x) := by
    rw [hexp_sum]
    have hmul := mul_lt_mul_of_pos_right hD_lt (Real.exp_pos (-l * x))
    linarith [show Real.exp (-D ^ 2 / 4) * (4 * B * (Real.exp (l * D) + Real.exp (-l * D)) * Real.exp (-l * x)) =
      4 * B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)) * Real.exp (-l * x) by ring]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) (Real.exp_pos (-D ^ 2 / 4)).le]

/-- **Theorem 3 (Sharp Peak-Penalty Law, Bounded Support Gaps, Tail Mass, and Support Lower Bound).**
Conditional on the cited published existence of a Model A capacity-achieving distribution at `m > 0`. -/
theorem peak_penalty_and_support {m : ℝ} (hm : 0 < m) (hex : ModelAOptimizerExists m) :
    ∃ P : Measure ℝ, ∃ l > 0,
      IsUniqueOptimal (Ici 0) m P ∧
      HasDerivAt (fun t => (capMean t).toReal) l m ∧
      (∃ D > 0, ∀ x ≥ D, 0 < P (Ioo (x - D) (x + D))) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ R ≥ 0,
        c₁ * Real.exp (-l * R) ≤ P.real (Ici R) ∧ P.real (Ici R) ≤ c₂ * Real.exp (-l * R)) ∧
      (∃ c₃ > 0, ∃ c₄ > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
        c₃ * Real.exp (-l * R) ≤ (capMean m).toReal - (capPeak R m).toReal ∧
        (capMean m).toReal - (capPeak R m).toReal ≤ c₄ * Real.exp (-l * R)) ∧
      (∃ c₅ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ (S : Finset ℝ) (Q : Measure ℝ),
        Feasible (Ici 0) m Q → (∀ᵐ x ∂Q, x ∈ (S : Set ℝ)) →
        (capMean m).toReal - (info Q).toReal ≤ ε →
        c₅ * Real.log (1 / ε) ≤ (S.card : ℝ)) := by
  obtain ⟨P, hP, hopt⟩ := hex
  have := hP.prob
  have huniq : IsUniqueOptimal (Ici 0) m P :=
    ⟨hP, hopt, fun Q hQ hQopt => optimal_unique hP hQ hopt hQopt (capMean_ne_top m)⟩
  obtain ⟨l, hl, ha_nn, hderiv, hmean, hkkt, hae, hgap_kl⟩ := modelA_kkt_and_deriv hm hP hopt
  set a := (capMean m).toReal - l * m
  have hunit : ∀ u ≥ 0, P.real (Icc u (u + 1)) ≤ Real.exp (1 / 2 - a - l * u) :=
    fun u _ => unit_interval_mass_le hl hae
  set C₁ := Real.exp (1 / 2 - a) / (1 - Real.exp (-l))
  obtain ⟨hC₁, _, hmass_ioi, _⟩ := tail_mass_and_moment_upper hl hP.mem hunit
  obtain ⟨c₄, hc₄, R₀_up, hR₀_up, hpen_up⟩ := peak_penalty_upper hm hl hP hopt hmean hae
  obtain ⟨hc_pos, hg_low, B, hB_pos, hg_up⟩ := doubleDens_opt_bounds hl hP.mem hkkt hunit
  set c := Real.exp (-normalEntropy - a)
  have hD_exists : ∃ D > 0, 4 * B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)) < c / 4 := by
    have hlim : Tendsto (fun D : ℝ => 4 * B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun D : ℝ => Real.exp (-(D ^ 2 / 4 - l * D))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        refine tendsto_neg_atBot_iff.mpr (tendsto_atTop_atTop.mpr fun M => ?_)
        refine ⟨max (4 * l + 4) (max M 1), fun D hD => ?_⟩
        have hD1 : 4 * l + 4 ≤ D := (le_max_left _ _).trans hD
        have hD2 : M ≤ D := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hD
        have hD3 : 1 ≤ D := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hD
        have hlin : 1 ≤ D / 4 - l := by linarith
        nlinarith
      have h2 : Tendsto (fun D : ℝ => 8 * B * Real.exp (-(D ^ 2 / 4 - l * D))) atTop (𝓝 0) := by
        simpa using h1.const_mul (8 * B)
      refine squeeze_zero' (Eventually.of_forall fun D => by positivity)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with D hD
            have hle : Real.exp (-l * D) ≤ Real.exp (l * D) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have hexp : Real.exp (-D ^ 2 / 4) * Real.exp (l * D) = Real.exp (-(D ^ 2 / 4 - l * D)) := by
              rw [← Real.exp_add]; congr 1; ring
            have h1' : 4 * B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)) ≤
                4 * B * Real.exp (-D ^ 2 / 4) * (2 * Real.exp (l * D)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            calc 4 * B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D))
                ≤ 4 * B * Real.exp (-D ^ 2 / 4) * (2 * Real.exp (l * D)) := h1'
              _ = 8 * B * (Real.exp (-D ^ 2 / 4) * Real.exp (l * D)) := by ring
              _ = 8 * B * Real.exp (-(D ^ 2 / 4 - l * D)) := by rw [hexp]) h2
    obtain ⟨D₁, hD₁⟩ := (hlim.eventually (gt_mem_nhds (div_pos hc_pos (by norm_num : (0 : ℝ) < 4)))).exists_forall_of_atTop
    exact ⟨max D₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hD₁ (max D₁ 1) (le_max_left _ _)⟩
  obtain ⟨D, hD_pos, hD_lt⟩ := hD_exists
  have hempty : ∀ (Q : Measure ℝ) (U x : ℝ), Feasible (Ici 0) m Q →
      D ≤ x → x + D ≤ U →
      (capMean m).toReal - (info Q).toReal ≤ c * Real.exp (-l * U) / (4 * peakDensity) →
      0 < Q (Ioo (x - D) (x + D)) :=
    fun Q U x hQ hxD hxU hδ =>
      empty_interval_contradiction hl hc_pos hB_pos hD_pos hD_lt hg_low hg_up (hgap_kl Q hQ) hQ hxD hxU hδ
  -- 1. Support gaps of `P`:
  have hgaps : ∃ D > 0, ∀ x ≥ D, 0 < P (Ioo (x - D) (x + D)) :=
    ⟨D, hD_pos, fun x hx => hempty P (x + D) x hP hx le_rfl (by
      rw [hopt, sub_self]; exact div_nonneg (mul_nonneg hc_pos.le (Real.exp_pos _).le)
        (mul_nonneg (by norm_num) peakDensity_pos.le))⟩
  -- 2. Sharp tail mass `P.real (Ici R) = Θ(e^{-l R})`:
  have htail : ∃ c₁ > 0, ∃ c₂ > 0, ∀ R ≥ 0,
      c₁ * Real.exp (-l * R) ≤ P.real (Ici R) ∧ P.real (Ici R) ≤ c₂ * Real.exp (-l * R) := by
    -- Lower bound: at `x = R + D`, `doubleDens P x = ∫_{Ioo (x-D) (x+D)} + ∫_{outside} ≥ c e^{-l x}`,
    -- and outside part ≤ `(c/4) e^{-l x}` (since `g_P ≤ B e^{-l y} ≤ 4 B e^{-l y}`),
    -- so `P.real (Ioo R (R + 2D)) ≥ (3 c / 4) e^{-l (R + D)} = ((3 c / 4) e^{-l D}) e^{-l R}`!
    set c₁ := (3 * c / 4) * Real.exp (-l * D)
    set c₂ := Real.exp (1 / 2 - a) + C₁
    refine ⟨c₁, mul_pos (by linarith) (Real.exp_pos _), c₂, add_pos (Real.exp_pos _) hC₁, fun R hR => ⟨?_, ?_⟩⟩
    · set x := R + D
      have hxD : D ≤ x := by simp only [x]; linarith
      have hint_d : ∀ z : ℝ, Integrable (fun x' => doubleNormalPdf (z - x')) P := fun z =>
        Integrable.mono' (integrable_const (1 : ℝ))
          (Continuous.mul continuous_const (Real.continuous_exp.comp
            (((continuous_const.sub continuous_id).pow 2).neg.div_const 4))).aestronglyMeasurable
          (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (doubleNormalPdf_pos _).le]; exact doubleNormalPdf_le_one _)
      have hsplit := (integral_add_compl (measurableSet_Ioo (a := x - D) (b := x + D)) (hint_d x)).symm
      rw [← doubleDens_eq_integral_input P x] at hsplit
      have hin : ∫ x' in Ioo (x - D) (x + D), doubleNormalPdf (x - x') ∂P ≤ P.real (Ioo (x - D) (x + D)) := by
        have h1 : ∫ x' in Ioo (x - D) (x + D), doubleNormalPdf (x - x') ∂P ≤
            ∫ _ in Ioo (x - D) (x + D), (1 : ℝ) ∂P :=
          setIntegral_mono_on (hint_d x).integrableOn (integrableOn_const (measure_ne_top _ _))
            measurableSet_Ioo fun x' _ => doubleNormalPdf_le_one _
        simpa [Measure.real] using h1
      have hout : ∫ x' in (Ioo (x - D) (x + D))ᶜ, doubleNormalPdf (x - x') ∂P ≤
          (c / 4) * Real.exp (-l * x) := by
        have h1 : ∫ x' in (Ioo (x - D) (x + D))ᶜ, doubleNormalPdf (x - x') ∂P ≤
            ∫ x' in (Ioo (x - D) (x + D))ᶜ,
              Real.exp (-D ^ 2 / 4) * (doubleNormalPdf (x - D - x') + doubleNormalPdf (x + D - x')) ∂P :=
          setIntegral_mono_on (hint_d x).integrableOn
            (((hint_d (x - D)).add (hint_d (x + D))).const_mul _).integrableOn
            measurableSet_Ioo.compl fun x' hx' => doubleNormalPdf_outside_le hD_pos hx'
        have h2 : ∫ x' in (Ioo (x - D) (x + D))ᶜ,
              Real.exp (-D ^ 2 / 4) * (doubleNormalPdf (x - D - x') + doubleNormalPdf (x + D - x')) ∂P ≤
            ∫ x', Real.exp (-D ^ 2 / 4) * (doubleNormalPdf (x - D - x') + doubleNormalPdf (x + D - x')) ∂P :=
          setIntegral_le_integral (((hint_d (x - D)).add (hint_d (x + D))).const_mul _)
            (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (doubleNormalPdf_pos _).le (doubleNormalPdf_pos _).le))
        have hfull : ∫ x', Real.exp (-D ^ 2 / 4) * (doubleNormalPdf (x - D - x') + doubleNormalPdf (x + D - x')) ∂P =
            Real.exp (-D ^ 2 / 4) * (doubleDens P (x - D) + doubleDens P (x + D)) := by
          rw [integral_const_mul, integral_add (f := fun x' => doubleNormalPdf (x - D - x'))
              (g := fun x' => doubleNormalPdf (x + D - x')) (hint_d (x - D)) (hint_d (x + D)),
            ← doubleDens_eq_integral_input P (x - D), ← doubleDens_eq_integral_input P (x + D)]
        rw [hfull] at h2
        have hup1 := hg_up (x - D) (by linarith)
        have hup2 := hg_up (x + D) (by linarith)
        have hsum_b : Real.exp (-D ^ 2 / 4) * (B * Real.exp (-l * (x - D)) + B * Real.exp (-l * (x + D))) ≤
            (c / 4) * Real.exp (-l * x) := by
          have hrew : B * Real.exp (-l * (x - D)) + B * Real.exp (-l * (x + D)) =
              B * (Real.exp (l * D) + Real.exp (-l * D)) * Real.exp (-l * x) := by
            rw [show -l * (x - D) = l * D + (-l * x) by ring, show -l * (x + D) = -l * D + (-l * x) by ring,
              Real.exp_add, Real.exp_add]; ring
          rw [hrew]
          have : B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)) < c / 4 := by
            have hpos_t : 0 < B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)) := by positivity
            linarith
          have hmul := mul_le_mul_of_nonneg_right this.le (Real.exp_pos (-l * x)).le
          linarith [show Real.exp (-D ^ 2 / 4) * (B * (Real.exp (l * D) + Real.exp (-l * D)) * Real.exp (-l * x)) =
            B * Real.exp (-D ^ 2 / 4) * (Real.exp (l * D) + Real.exp (-l * D)) * Real.exp (-l * x) by ring]
        exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left (add_le_add hup1 hup2) (Real.exp_pos _).le).trans hsum_b)
      have hlow := hg_low x (by linarith)
      have hsub_meas : P.real (Ioo (x - D) (x + D)) ≤ P.real (Ici R) :=
        measureReal_mono (fun t ht => by show R ≤ t; linarith [ht.1]) (measure_ne_top _ _)
      have heq_c1 : c₁ * Real.exp (-l * R) = (3 * c / 4) * Real.exp (-l * x) := by
        simp only [c₁, x]; rw [show -l * (R + D) = -l * D + (-l * R) by ring, Real.exp_add]; ring
      linarith
    · -- Upper bound: `Ici R ⊆ Icc R (R + 1) ∪ Ioi R`, so `P.real (Ici R) ≤ P.real (Icc R (R + 1)) + P.real (Ioi R)`
      have hsub : Ici R ⊆ Icc R (R + 1) ∪ Ioi R := fun t ht => by
        rcases eq_or_lt_of_le (show R ≤ t from ht) with rfl | hgt
        · left; exact ⟨le_rfl, by linarith⟩
        · right; exact hgt
      have h1 : P (Ici R) ≤ P (Icc R (R + 1)) + P (Ioi R) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
      have hu := hunit R hR
      have hm_ioi := hmass_ioi R hR
      have hexp_u : Real.exp (1 / 2 - a - l * R) = Real.exp (1 / 2 - a) * Real.exp (-l * R) := by
        rw [show 1 / 2 - a - l * R = (1 / 2 - a) + (-l * R) by ring, Real.exp_add]
      change P.real (Ici R) ≤ P.real (Icc R (R + 1)) + P.real (Ioi R) at htr
      simp only [c₂]; linarith
  -- 3. Sharp peak penalty `C_A(m) - F_R(m) = Θ(e^{-l R})` (Theorem 3(1)):
  have hpenalty : ∃ c₃ > 0, ∃ c₄ > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      c₃ * Real.exp (-l * R) ≤ (capMean m).toReal - (capPeak R m).toReal ∧
      (capMean m).toReal - (capPeak R m).toReal ≤ c₄ * Real.exp (-l * R) := by
    set c₃ := c * Real.exp (-2 * l * D) / (4 * peakDensity)
    refine ⟨c₃, div_pos (mul_pos hc_pos (Real.exp_pos _)) (mul_pos (by norm_num) peakDensity_pos), c₄, hc₄, R₀_up, hR₀_up, fun R hR => ⟨?_, hpen_up R hR⟩⟩
    have hQ_ub : ∀ Q : Measure ℝ, Feasible (Icc 0 R) m Q →
        info Q ≤ ENNReal.ofReal ((capMean m).toReal - c₃ * Real.exp (-l * R)) := by
      intro Q hQ
      have hQ_A : Feasible (Ici 0) m Q := ⟨hQ.prob, hQ.mem.mono fun _ hx => hx.1, hQ.integrable, hQ.mean⟩
      have hQ0 : Q (Ioo (R + D - D) (R + D + D)) = 0 := by
        have hsub : Ioo (R + D - D) (R + D + D) ⊆ (Icc 0 R)ᶜ := fun t ht hmem => by
          linarith [ht.1, hmem.2]
        have hQm := hQ.mem
        have hcompl : Q (Icc 0 R)ᶜ = 0 := by rw [ae_iff] at hQm; exact hQm
        exact measure_mono_null hsub hcompl
      have hgt : c * Real.exp (-l * (R + 2 * D)) / (4 * peakDensity) < (capMean m).toReal - (info Q).toReal := by
        by_contra hle; push Not at hle
        have hpos := hempty Q (R + 2 * D) (R + D) hQ_A (by linarith [hR₀_up, hR]) (by linarith) hle
        exact hpos.ne' hQ0
      have heq_c3 : c₃ * Real.exp (-l * R) = c * Real.exp (-l * (R + 2 * D)) / (4 * peakDensity) := by
        simp only [c₃]; rw [show -l * (R + 2 * D) = (-2 * l * D) + (-l * R) by ring, Real.exp_add]; ring
      have hfinQ : info Q ≠ ∞ := ne_top_of_le_ne_top (capMean_ne_top m) (info_le_capacityOn hQ_A)
      rw [← ENNReal.ofReal_toReal hfinQ]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hcap_le : capPeak R m ≤ ENNReal.ofReal ((capMean m).toReal - c₃ * Real.exp (-l * R)) :=
      iSup₂_le hQ_ub
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap_le
    -- Note `(capMean m).toReal - c₃ * exp(-l * R) ≥ 0` since `Measure.dirac 0` is feasible on `[0, R]` with `info = 0`!
    have hdir_feas : Feasible (Icc 0 R) m (Measure.dirac 0) :=
      ⟨Measure.dirac.isProbabilityMeasure,
        (ae_dirac_iff measurableSet_Icc).mpr ⟨le_rfl, (hR₀_up.trans_le hR).le⟩,
        integrable_dirac (by norm_num), by rw [integral_dirac]; exact hm.le⟩
    have hnn : 0 ≤ (capMean m).toReal - c₃ * Real.exp (-l * R) := by
      have h0 := hQ_ub (Measure.dirac 0) hdir_feas
      have hinfo0 : info (Measure.dirac 0) = 0 := by
        rw [info_eq_lintegral, lintegral_dirac]
        have : output (Measure.dirac 0) = gaussianReal 0 1 := by
          ext s hs; rw [output, Measure.bind_apply hs channel.measurable.aemeasurable, lintegral_dirac, channel_apply]
        rw [this, klDiv_self]
      -- Wait: `ENNReal.ofReal_le_ofReal` isn't needed; use `hempty` on `Measure.dirac 0`!
      have hQ_A : Feasible (Ici 0) m (Measure.dirac 0) :=
        ⟨hdir_feas.prob, hdir_feas.mem.mono fun _ hx => hx.1, hdir_feas.integrable, hdir_feas.mean⟩
      have hQ0 : (Measure.dirac 0) (Ioo (R + D - D) (R + D + D)) = 0 := by
        rw [Measure.dirac_apply' 0 measurableSet_Ioo, Set.indicator_of_notMem (by
          intro h; linarith [h.1, hR₀_up, hR])]
      have hgt : c * Real.exp (-l * (R + 2 * D)) / (4 * peakDensity) < (capMean m).toReal - (info (Measure.dirac 0)).toReal := by
        by_contra hle; push Not at hle
        exact (hempty (Measure.dirac 0) (R + 2 * D) (R + D) hQ_A (by linarith [hR₀_up, hR]) (by linarith) hle).ne' hQ0
      rw [hinfo0, ENNReal.toReal_zero, sub_zero] at hgt
      have heq_c3 : c₃ * Real.exp (-l * R) = c * Real.exp (-l * (R + 2 * D)) / (4 * peakDensity) := by
        simp only [c₃]; rw [show -l * (R + 2 * D) = (-2 * l * D) + (-l * R) by ring, Real.exp_add]; ring
      linarith
    rw [ENNReal.toReal_ofReal hnn] at htr
    linarith
  -- 4. Support cardinality lower bound `K_min(m, ε) = Ω_m(ln(1/ε))` (Theorem 3(2)):
  have hcard : ∃ c₅ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ (S : Finset ℝ) (Q : Measure ℝ),
      Feasible (Ici 0) m Q → (∀ᵐ x ∂Q, x ∈ (S : Set ℝ)) →
      (capMean m).toReal - (info Q).toReal ≤ ε →
      c₅ * Real.log (1 / ε) ≤ (S.card : ℝ) := by
    -- Choose `ε₀ := min (c / (4 * peakDensity) * exp(-4 * l * D)) (1 / Real.exp 1)`!
    -- Wait: with `U = l⁻¹ * log (c / (4 * peakDensity * ε))`, when `ε < ε₀`:
    -- `U ≥ 4 * D`, and `U / (2 * D) - 1 ≥ U / (4 * D) ≥ c₅ * log(1 / ε)`!
    set A₀ := c / (4 * peakDensity)
    have hA₀ : 0 < A₀ := div_pos hc_pos (mul_pos (by norm_num) peakDensity_pos)
    -- Choose `ε₀ > 0` so that for all `ε ∈ (0, ε₀)`:
    -- (a) `log(1/ε) > 0`, (b) `U = (log A₀ + log(1/ε)) / l ≥ (1 / (2 * l)) * log(1/ε) ≥ 4 * D`!
    set M₀ := max (max (2 * |Real.log A₀|) (8 * l * D)) 1
    set ε₀ := Real.exp (-M₀)
    have hε₀ : 0 < ε₀ := Real.exp_pos _
    refine ⟨1 / (8 * l * D), by positivity, ε₀, hε₀, fun ε hε S Q hQ hQ_supp hδ => ?_⟩
    have hlog_ge : M₀ < Real.log (1 / ε) := by
      have h1 := Real.log_lt_log hε.1 hε.2
      rw [Real.log_exp] at h1
      rw [one_div, Real.log_inv]; linarith
    have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hlog_ge.le
    set U := (Real.log A₀ + Real.log (1 / ε)) / l
    have hU_ge : Real.log (1 / ε) / (2 * l) ≤ U := by
      have h1 : 2 * |Real.log A₀| ≤ M₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : -Real.log A₀ ≤ |Real.log A₀| := neg_le_abs _
      simp only [U]
      rw [div_le_div_iff₀ (by positivity) hl]
      nlinarith
    have hU_ge4D : 4 * D ≤ U := by
      have h1 : 8 * l * D ≤ M₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      have : 4 * D ≤ Real.log (1 / ε) / (2 * l) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    have hε_eq : c * Real.exp (-l * U) / (4 * peakDensity) = ε := by
      have hrew : -l * U = -(Real.log A₀ + Real.log (1 / ε)) := by simp only [U]; field_simp [hl.ne']
      rw [hrew, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hA₀,
        Real.exp_log (div_pos one_pos hε.1), one_div, inv_inv]
      simp only [A₀]; field_simp [peakDensity_pos.ne', hc_pos.ne']
    -- Pack `N := Nat.floor (U / (2 * D))` disjoint open intervals `I_k = Ioo (2 * k * D) (2 * (k + 1) * D)` in `[0, U]`:
    set N := Nat.floor (U / (2 * D))
    have hN_ge : U / (2 * D) - 1 < (N : ℝ) := Nat.sub_one_lt_floor (U / (2 * D))
    -- Each interval `I_k` (`k < N`) contains at least one element of `S`!
    have hpick : ∀ k : Fin N, ∃ s ∈ S, s ∈ Ioo (2 * (k : ℝ) * D) (2 * ((k : ℕ) + 1 : ℝ) * D) := by
      intro k
      set x := (2 * (k : ℝ) + 1) * D
      have hxD : D ≤ x := by simp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
      have hxU : x + D ≤ U := by
        have hk1 : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
        have hN_le : (N : ℝ) ≤ U / (2 * D) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * D)).mp (hk1.trans hN_le)
        simp only [x]; linarith
      have hpos := hempty Q U x hQ hxD hxU (by rw [hε_eq]; exact hδ)
      have hIoo_eq : Ioo (x - D) (x + D) = Ioo (2 * (k : ℝ) * D) (2 * ((k : ℕ) + 1 : ℝ) * D) := by
        simp only [x]; congr 1 <;> ring
      rw [hIoo_eq] at hpos
      by_contra hnone; push Not at hnone
      have hsub : Ioo (2 * (k : ℝ) * D) (2 * ((k : ℕ) + 1 : ℝ) * D) ⊆ (S : Set ℝ)ᶜ :=
        fun s hs hmem => hnone s hmem hs
      have hcompl : Q (S : Set ℝ)ᶜ = 0 := by rw [ae_iff] at hQ_supp; exact hQ_supp
      exact hpos.ne' (measure_mono_null hsub hcompl)
    choose f hfS hfI using hpick
    have hinj : Function.Injective f := by
      intro k₁ k₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : ((k₁ : ℕ) + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have h1 := (hfI k₁).2
        have h2 := (hfI k₂).1
        rw [heq] at h1
        nlinarith
      · have hle : ((k₂ : ℕ) + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have h1 := (hfI k₂).2
        have h2 := (hfI k₁).1
        rw [heq] at h2
        nlinarith
    have hcard_ge : N ≤ S.card := by
      have h1 : (Finset.univ.image f).card ≤ S.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ => hfS k)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hcard_real : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
    -- Finally, `U / (2 * D) - 1 ≥ U / (4 * D) ≥ (1 / (8 * l * D)) * log(1 / ε)`:
    have h1 : U / (4 * D) ≤ U / (2 * D) - 1 := by
      have : 1 ≤ U / (4 * D) := (one_le_div (by positivity)).mpr hU_ge4D
      linarith [show U / (2 * D) = 2 * (U / (4 * D)) by ring]
    have h2 : 1 / (8 * l * D) * Real.log (1 / ε) ≤ U / (4 * D) := by
      have hdiv := div_le_div_of_nonneg_right hU_ge (show 0 ≤ 4 * D by positivity)
      linarith [show Real.log (1 / ε) / (2 * l) / (4 * D) = 1 / (8 * l * D) * Real.log (1 / ε) by
        field_simp [hl.ne', hD_pos.ne']; ring]
    linarith
  exact ⟨P, l, hl, huniq, hderiv, hgaps, htail, hpenalty, hcard⟩

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau

