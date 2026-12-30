/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CellAndLikelihood
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetIntegral

/-!
# Lemma 2 (Part 1): Modified Digamma Mixing Measure `ρ` and Uniform Cell-Mass Bound

Closes Handover item 3 for Lemma 2(1) (`lem:digamma-mix`) of
`paper/poisson-channel-support-bounds/main.tex`:

Given the cited infinitely divisible law `h : DigammaInfDivInput` (`E[exp(s Z)] = exp(s ψ(s) - s + 1)`):
1. `digammaMeasure h`: the positive Borel measure `dρ(u) = e^{u - 1} dP_U(u)` where `U = exp Z`.
2. `digammaMeasure_Iic_zero`: `ρ((-∞, 0]) = 0` (and in particular `ρ({0}) = 0`).
3. `digammaMeasure_poisson_integral`: `∫ u in Ioi 0, p_u(y) dρ(u) = q(y)` for every `y : ℕ`.
4. `digammaWeight_le_poissonPmf_diag`: `q(y) ≤ p_y(y)` for every `y ≥ 1` (from Binet's formula
   `ψ(y) < log y`).
5. `digammaMeasure_unitCell_le`: `ρ(unitCell j) ≤ ENNReal.ofReal (Real.exp 4)` for all `j : ℕ`,
   so `sup_{j ≥ 0} ρ(J_j) ≤ e^4 < ∞` and `ρ` is locally finite on `ℝ`.
-/

open scoped BigOperators Topology Classical
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Construction of `ρ` and basic support properties -/

/-- The positive Borel mixing measure `dρ(u) = exp(u - 1) dP_U(u)` with `U = exp Z`. -/
noncomputable def digammaMeasure (h : DigammaInfDivInput) : Measure ℝ :=
  (Measure.map Real.exp h.P_Z).withDensity (fun u => ENNReal.ofReal (Real.exp (u - 1)))

/-- `ρ` assigns measure zero to `(-∞, 0]`, and in particular `ρ({0}) = 0`. -/
lemma digammaMeasure_Iic_zero (h : DigammaInfDivInput) :
    digammaMeasure h (Set.Iic (0 : ℝ)) = 0 := by
  unfold digammaMeasure
  rw [withDensity_apply _ measurableSet_Iic]
  have hnull : Measure.map Real.exp h.P_Z (Set.Iic (0 : ℝ)) = 0 := by
    rw [Measure.map_apply Real.measurable_exp measurableSet_Iic]
    have hempty : Real.exp ⁻¹' Set.Iic (0 : ℝ) = ∅ := by
      ext z; simp [not_le.mpr (Real.exp_pos z)]
    rw [hempty, measure_empty]
  exact setLIntegral_measure_zero (Set.Iic (0 : ℝ)) _ hnull

lemma digammaMeasure_singleton_zero (h : DigammaInfDivInput) :
    digammaMeasure h {0} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl)) (digammaMeasure_Iic_zero h)

/-! ### Part 2: Poisson mixture identity `∫ p_u(y) dρ(u) = q(y)` -/

/-- Exact lintegral identity: `∫⁻ u, ENNReal.ofReal (p_u(y)) dρ(u) = ENNReal.ofReal (q(y))`
    for every `y : ℕ`. -/
theorem digammaMeasure_poisson_lintegral (h : DigammaInfDivInput) (y : ℕ) :
    ∫⁻ u, ENNReal.ofReal (poissonPmf u y) ∂(digammaMeasure h) =
      ENNReal.ofReal (digammaWeight y) := by
  unfold digammaMeasure
  have hmeas_dens : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (u - 1))) := by
    fun_prop
  have hmeas_pmf : Measurable (fun u : ℝ => ENNReal.ofReal (poissonPmf u y)) := by
    unfold poissonPmf; fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_dens hmeas_pmf,
    lintegral_map (hmeas_dens.mul hmeas_pmf) Real.measurable_exp]
  have hpt : ∀ z : ℝ,
      ENNReal.ofReal (Real.exp (Real.exp z - 1)) * ENNReal.ofReal (poissonPmf (Real.exp z) y) =
      ENNReal.ofReal (Real.exp (-1) / (y.factorial : ℝ) * Real.exp ((y : ℝ) * z)) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold poissonPmf
    have hpow : (Real.exp z) ^ y = Real.exp ((y : ℝ) * z) := by
      rw [← Real.exp_nat_mul]
    rw [hpow]
    have hexp_cancel : Real.exp (Real.exp z - 1) * Real.exp (-Real.exp z) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (Real.exp z - 1) * (Real.exp (-Real.exp z) * Real.exp ((y : ℝ) * z) / (y.factorial : ℝ))
        = (Real.exp (Real.exp z - 1) * Real.exp (-Real.exp z)) * Real.exp ((y : ℝ) * z) / (y.factorial : ℝ) := by ring
      _ = Real.exp (-1) * Real.exp ((y : ℝ) * z) / (y.factorial : ℝ) := by rw [hexp_cancel]
      _ = Real.exp (-1) / (y.factorial : ℝ) * Real.exp ((y : ℝ) * z) := by ring
  simp_rw [Pi.mul_apply, hpt]
  have hint : Integrable (fun z : ℝ => Real.exp (-1) / (y.factorial : ℝ) * Real.exp ((y : ℝ) * z)) h.P_Z :=
    (h.exp_integrable (y : ℝ) (Nat.cast_nonneg y)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => by positivity)]
  congr 1
  rw [integral_const_mul]
  cases y with
  | zero =>
    haveI := h.isProb
    have h1 : ∫ z : ℝ, Real.exp (((0 : ℕ) : ℝ) * z) ∂h.P_Z = 1 := by
      simp [measure_univ]
    rw [h1]
    simp [digammaWeight]
  | succ m =>
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [h.laplace_real_eq hm_pos]
    unfold digammaWeight
    have hexp : Real.exp (-1) * Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) =
        Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-1) / ((m + 1).factorial : ℝ) *
          Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1)
        = (Real.exp (-1) *
            Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1)) /
            ((m + 1).factorial : ℝ) := by ring
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) /
            ((m + 1).factorial : ℝ) := by rw [hexp]

/-- `poissonPmf · y` is integrable with respect to `digammaMeasure h` on `ℝ` and on `(0, ∞)`. -/
lemma digammaMeasure_poisson_integrable (h : DigammaInfDivInput) (y : ℕ) :
    Integrable (fun u : ℝ => poissonPmf u y) (digammaMeasure h) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => poissonPmf u y) (digammaMeasure h) := by
    unfold poissonPmf; exact (by fun_prop : Measurable _).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hnonneg : ∀ᵐ u ∂(digammaMeasure h), 0 ≤ poissonPmf u y := by
    have hpos : ∀ᵐ u ∂(digammaMeasure h), u ∈ Set.Ioi (0 : ℝ) := by
      rw [ae_iff]
      have hcompl : {u : ℝ | ¬ u ∈ Set.Ioi (0 : ℝ)} = Set.Iic (0 : ℝ) := by
        ext u; simp [not_lt]
      rw [hcompl]; exact digammaMeasure_Iic_zero h
    filter_upwards [hpos] with u hu
    exact poissonPmf_nonneg hu.le y
  have hlint : ∫⁻ u, ‖poissonPmf u y‖ₑ ∂(digammaMeasure h) =
      ∫⁻ u, ENNReal.ofReal (poissonPmf u y) ∂(digammaMeasure h) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hnonneg] with u hu
    rw [Real.enorm_eq_ofReal hu]
  rw [HasFiniteIntegral, hlint, digammaMeasure_poisson_lintegral h y]
  exact ENNReal.ofReal_lt_top

/-- **Lemma 2(1) — Poisson Mixture Identity:**
    For every `y : ℕ`, `∫ u in Ioi 0, p_u(y) dρ(u) = q(y)` (and also over all of `ℝ`). -/
theorem digammaMeasure_poisson_integral (h : DigammaInfDivInput) (y : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), poissonPmf u y ∂(digammaMeasure h) = digammaWeight y := by
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := by ext u; simp [not_lt]
  have hzero : digammaMeasure h (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    rw [hcompl]; exact digammaMeasure_Iic_zero h
  have hset_eq : ∫ u in Set.Ioi (0 : ℝ), poissonPmf u y ∂(digammaMeasure h) =
      ∫ u, poissonPmf u y ∂(digammaMeasure h) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hzero] with u hu
    exact Set.indicator_of_mem (by rwa [compl_compl] at hu) (fun u => poissonPmf u y)
  rw [hset_eq]
  -- Direct via ofReal_integral_eq_lintegral_ofReal
  have hnonneg : ∀ᵐ u ∂(digammaMeasure h), 0 ≤ poissonPmf u y := by
    filter_upwards [compl_mem_ae_iff.mpr hzero] with u hu
    rw [compl_compl] at hu
    exact poissonPmf_nonneg (Set.mem_Ioi.mp hu).le y
  have h1 := ofReal_integral_eq_lintegral_ofReal (digammaMeasure_poisson_integrable h y) hnonneg
  rw [digammaMeasure_poisson_lintegral h y] at h1
  have h2 : 0 ≤ ∫ u, poissonPmf u y ∂(digammaMeasure h) :=
    integral_nonneg_of_ae hnonneg
  exact (ENNReal.ofReal_eq_ofReal_iff h2 (digammaWeight_pos y).le).mp h1

/-! ### Part 3: Uniform Root-Cell Mass Bound `ρ(J_j) ≤ exp 4` -/

/-- For every `y ≥ 1`, `digammaWeight y ≤ poissonPmf y y` (since `ψ(y) < log y` by Binet). -/
lemma digammaWeight_le_poissonPmf_diag {y : ℕ} (hy : 1 ≤ y) :
    digammaWeight y ≤ poissonPmf (y : ℝ) y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hbinet := binet_digamma_nat (Nat.succ_pos m)
  rw [Nat.succ_eq_add_one] at hbinet
  have hint_nn : 0 ≤ ∫ v in Set.Ioi (0 : ℝ), binetH v * Real.exp (-((m + 1 : ℕ) : ℝ) * v) := by
    refine setIntegral_nonneg measurableSet_Ioi fun v hv => ?_
    exact mul_nonneg (binetH_nonneg hv) (Real.exp_pos _).le
  have hpsi_le : realDigamma ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    have hinv : 0 < 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
    linarith
  unfold digammaWeight poissonPmf
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hpow : (((m + 1 : ℕ) : ℝ)) ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos]; ring_nf
  rw [hpow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul : ((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hpsi_le hm_pos.le
  linarith

/-- **Lemma 2(1) — Uniform Root-Cell Mass Bound:**
    For every `j : ℕ`, `ρ(J_j) ≤ ENNReal.ofReal (Real.exp 4)`. -/
theorem digammaMeasure_unitCell_le (h : DigammaInfDivInput) (j : ℕ) :
    digammaMeasure h (unitCell j) ≤ ENNReal.ofReal (Real.exp 4) := by
  cases j with
  | zero =>
    -- On unitCell 0 = [0, 1/4), p_u(0) = e^{-u} ≥ e^{-1/4}, while ∫ p_u(0) dρ = e^{-1}
    have hlow : ∀ u ∈ unitCell 0, ENNReal.ofReal (Real.exp (-1 / 4)) ≤ ENNReal.ofReal (poissonPmf u 0) := by
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      unfold poissonPmf
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      have hu_lt : u < 1 / 4 := by
        have hsqrt : Real.sqrt u < 1 / 2 := by
          have := hu.2.2; unfold rootCoord at this; push_cast at this; linarith
        have hsq := pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg u) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt hu.1] at hsq; norm_num at hsq; exact hsq
      exact Real.exp_le_exp.mpr (by linarith)
    have hineq : ENNReal.ofReal (Real.exp (-1 / 4)) * digammaMeasure h (unitCell 0) ≤
        ENNReal.ofReal (Real.exp (-1)) := by
      calc ENNReal.ofReal (Real.exp (-1 / 4)) * digammaMeasure h (unitCell 0)
          = ∫⁻ _u in unitCell 0, ENNReal.ofReal (Real.exp (-1 / 4)) ∂(digammaMeasure h) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ u in unitCell 0, ENNReal.ofReal (poissonPmf u 0) ∂(digammaMeasure h) :=
            setLIntegral_mono_ae (by unfold poissonPmf; fun_prop) (Eventually.of_forall fun u hu => hlow u hu)
        _ ≤ ∫⁻ u, ENNReal.ofReal (poissonPmf u 0) ∂(digammaMeasure h) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (Real.exp (-1)) := by
            simpa [digammaWeight] using digammaMeasure_poisson_lintegral h 0
    have hpos : ENNReal.ofReal (Real.exp (-1 / 4)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have htop : ENNReal.ofReal (Real.exp (-1 / 4)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv : digammaMeasure h (unitCell 0) ≤
        ENNReal.ofReal (Real.exp (-1)) / ENNReal.ofReal (Real.exp (-1 / 4)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).mpr (by rwa [mul_comm])
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by norm_num)
  | succ m =>
    let j : ℕ := m + 1
    let y : ℕ := j ^ 2 / 4 + 1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hy1 : 1 ≤ y := Nat.le_add_left 1 _
    have hlow : ∀ u ∈ unitCell j,
        ENNReal.ofReal (digammaWeight y * Real.exp (-4)) ≤ ENNReal.ofReal (poissonPmf u y) := by
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      -- On unitCell j: j^2 / 4 ≤ u < (j + 1)^2 / 4
      have hu_lo : (j : ℝ) ^ 2 / 4 ≤ u := by
        have h1 : (j : ℝ) ≤ 2 * Real.sqrt u := hu.2.1
        have hsq := pow_le_pow_left₀ hj_pos.le h1 2
        rw [mul_pow, Real.sq_sqrt hu.1] at hsq; linarith
      have hu_hi : u < ((j : ℝ) + 1) ^ 2 / 4 := by
        have h1 : 2 * Real.sqrt u < (j : ℝ) + 1 := hu.2.2
        have hsq := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 2 ≠ 0)
        rw [mul_pow, Real.sq_sqrt hu.1] at hsq; linarith
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
      -- Bound |y - u| ≤ j: (j^2)/4 ≤ y ≤ (j^2)/4 + 1
      have hy_lo : (j : ℝ) ^ 2 / 4 ≤ (y : ℝ) := by
        have hnat : j ^ 2 ≤ 4 * (j ^ 2 / 4 + 1) := by omega
        have hreal : (j : ℝ) ^ 2 ≤ 4 * (y : ℝ) := by exact_mod_cast hnat
        linarith
      have hy_hi : (y : ℝ) ≤ (j : ℝ) ^ 2 / 4 + 1 := by
        have hnat : 4 * (j ^ 2 / 4) ≤ j ^ 2 := Nat.mul_div_le (j ^ 2) 4
        have hreal : 4 * ((j ^ 2 / 4 : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast hnat
        have hy_cast : (y : ℝ) = ((j ^ 2 / 4 : ℕ) : ℝ) + 1 := by dsimp [y]; push_cast; rfl
        linarith
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      have hdiff_le : |(y : ℝ) - u| ≤ (j : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith
      have hratio_le : ((y : ℝ) - u) ^ 2 / u ≤ 4 := by
        rw [div_le_iff₀ hu_pos]
        have hsq : ((y : ℝ) - u) ^ 2 ≤ (j : ℝ) ^ 2 := by
          rw [← sq_abs ((y : ℝ) - u)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
        linarith
      have hdiag := diag_exp_le_poissonPmf hu_pos y
      have hq_le := digammaWeight_le_poissonPmf_diag hy1
      calc digammaWeight y * Real.exp (-4)
          ≤ poissonPmf (y : ℝ) y * Real.exp (-4) :=
            mul_le_mul_of_nonneg_right hq_le (Real.exp_pos _).le
        _ ≤ poissonPmf (y : ℝ) y * Real.exp (-((y : ℝ) - u) ^ 2 / u) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
              (poissonPmf_nonneg (Nat.cast_nonneg y) y)
        _ ≤ poissonPmf u y := hdiag
    have hineq : ENNReal.ofReal (digammaWeight y * Real.exp (-4)) * digammaMeasure h (unitCell j) ≤
        ENNReal.ofReal (digammaWeight y) := by
      calc ENNReal.ofReal (digammaWeight y * Real.exp (-4)) * digammaMeasure h (unitCell j)
          = ∫⁻ _u in unitCell j, ENNReal.ofReal (digammaWeight y * Real.exp (-4)) ∂(digammaMeasure h) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ u in unitCell j, ENNReal.ofReal (poissonPmf u y) ∂(digammaMeasure h) :=
            setLIntegral_mono_ae (by unfold poissonPmf; fun_prop) (Eventually.of_forall fun u hu => hlow u hu)
        _ ≤ ∫⁻ u, ENNReal.ofReal (poissonPmf u y) ∂(digammaMeasure h) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (digammaWeight y) := digammaMeasure_poisson_lintegral h y
    have hpos_c : 0 < digammaWeight y * Real.exp (-4) := mul_pos (digammaWeight_pos y) (Real.exp_pos _)
    have hpos : ENNReal.ofReal (digammaWeight y * Real.exp (-4)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpos_c).ne'
    have htop : ENNReal.ofReal (digammaWeight y * Real.exp (-4)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv : digammaMeasure h (unitCell j) ≤
        ENNReal.ofReal (digammaWeight y) / ENNReal.ofReal (digammaWeight y * Real.exp (-4)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).mpr (by rwa [mul_comm])
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hpos_c]
    apply ENNReal.ofReal_le_ofReal
    have hq_ne : digammaWeight y ≠ 0 := (digammaWeight_pos y).ne'
    have hcalc : digammaWeight y / (digammaWeight y * Real.exp (-4)) = Real.exp 4 := by
      rw [Real.exp_neg]; field_simp
    rw [hcalc]

/-- Any bounded interval `[0, B]` has finite `ρ`-measure `≤ (⌈2√B⌉ + 1) * e^4`. -/
theorem digammaMeasure_Icc_lt_top (h : DigammaInfDivInput) (B : ℝ) :
    digammaMeasure h (Set.Icc 0 B) < ⊤ := by
  let N : ℕ := Nat.ceil (rootCoord (max B 0)) + 1
  have hsub : Set.Icc (0 : ℝ) B ⊆ ⋃ j ∈ Finset.range N, unitCell j := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hr_nn : 0 ≤ rootCoord u := by unfold rootCoord; positivity
    let j : ℕ := Nat.floor (rootCoord u)
    have hj_lt : j < N := by
      have h1 : (j : ℝ) ≤ rootCoord u := Nat.floor_le hr_nn
      have h2 : rootCoord u ≤ rootCoord (max B 0) := by
        unfold rootCoord
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu.2.trans (le_max_left B 0))) (by norm_num)
      have h3 : (j : ℝ) ≤ (Nat.ceil (rootCoord (max B 0)) : ℝ) := (h1.trans h2).trans (Nat.le_ceil _)
      have h4 : j ≤ Nat.ceil (rootCoord (max B 0)) := by exact_mod_cast h3
      omega
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    exact ⟨hu0, Nat.floor_le hr_nn, Nat.lt_floor_add_one (rootCoord u)⟩
  calc digammaMeasure h (Set.Icc 0 B)
      ≤ digammaMeasure h (⋃ j ∈ Finset.range N, unitCell j) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range N, digammaMeasure h (unitCell j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (Real.exp 4) :=
        Finset.sum_le_sum fun j _ => digammaMeasure_unitCell_le h j
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
