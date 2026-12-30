import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Vague

/-! # Lemma 6: the cutoff lemma -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-- The cutoff `χ_R`: `1` for `√x ≤ R`, `2 - √x/R` for `R ≤ √x ≤ 2R`, `0` for `√x ≥ 2R`. -/
noncomputable def chi (R x : ℝ) : ℝ := max 0 (min 1 (2 - √x / R))

lemma continuous_chi (R : ℝ) : Continuous (chi R) := by unfold chi; fun_prop

lemma chi_nonneg (R x : ℝ) : 0 ≤ chi R x := le_max_left _ _

lemma chi_le_one (R x : ℝ) : chi R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma chi_eq_one {R x : ℝ} (hR : 0 < R) (h : √x ≤ R) : chi R x = 1 := by
  have : √x / R ≤ 1 := (div_le_one hR).2 h
  unfold chi; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma chi_eq_zero {R x : ℝ} (hR : 0 < R) (h : 2 * R ≤ √x) : chi R x = 0 := by
  have : 2 ≤ √x / R := by rw [le_div_iff₀ hR]; exact h
  unfold chi; exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- `χ_R` is `1/R`-Lipschitz in `√x`. -/
lemma chi_lipschitz {R : ℝ} (hR : 0 < R) (x y : ℝ) : |chi R x - chi R y| ≤ |√x - √y| / R := by
  unfold chi
  have h1 := abs_max_sub_max_le_abs (min 1 (2 - √x / R)) (min 1 (2 - √y / R)) 0
  rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h1
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (2 - √x / R) 1 (2 - √y / R)
  have h3 : |2 - √x / R - (2 - √y / R)| = |√x - √y| / R := by
    rw [show 2 - √x / R - (2 - √y / R) = -((√x - √y) / R) by ring, abs_neg, abs_div,
      abs_of_pos hR]
  rw [h3, sub_self, abs_zero, max_eq_right (by positivity)] at h2
  exact h1.trans h2

/-- Uniformly in `R`: `|χ_R(x) - χ_R(s)| ≤ 5 (1 + |√x-√s|)/√(s+1)`. -/
lemma chi_sub_le {R : ℝ} (hR : 0 < R) (x : ℝ) (s : ℕ) :
    |chi R x - chi R s| ≤ 5 * (1 + |√x - √(s : ℝ)|) / √((s : ℝ) + 1) := by
  have h1 : |chi R x - chi R s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [chi_nonneg R x, chi_nonneg R (s : ℝ), chi_le_one R x,
      chi_le_one R (s : ℝ)]
  have ha := abs_nonneg (√x - √(s : ℝ))
  have hp : 0 < √((s : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hp]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [CharP.cast_eq_zero, zero_add, Real.sqrt_one, mul_one] at h1 ha ⊢
    linarith
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    set v := √(s : ℝ) with hv
    have hv1 : 1 ≤ v := Real.one_le_sqrt.2 hs1
    have hq : √((s : ℝ) + 1) ≤ 3 / 2 * v := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hv, Real.sq_sqrt (by linarith)]
      linarith
    have key : |chi R x - chi R s| * v ≤ 3 * |√x - v| := by
      rcases le_or_gt v (3 * R) with h | h
      · have h2 := chi_lipschitz hR x s
        rw [le_div_iff₀ hR] at h2
        calc |chi R x - chi R s| * v ≤ |chi R x - chi R s| * (3 * R) := by gcongr
          _ = 3 * (|chi R x - chi R s| * R) := by ring
          _ ≤ _ := by linarith
      · have h0 : chi R s = 0 := chi_eq_zero hR (by linarith)
        rcases le_or_gt (2 * R) (√x) with h2 | h2
        · rw [chi_eq_zero hR h2, h0]; simp
        · have h3 : v / 3 ≤ |√x - v| := by
            rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
          nlinarith
    calc |chi R x - chi R s| * √((s : ℝ) + 1) ≤ |chi R x - chi R s| * (3 / 2 * v) := by gcongr
      _ = 3 / 2 * (|chi R x - chi R s| * v) := by ring
      _ ≤ 5 * (1 + |√x - v|) := by linarith

/-! ### Kernel integrals of measures in `𝓜` -/

/-- `∑_{k ∈ ℤ} e^{2-|k|}`. -/
noncomputable def Kz : ℝ≥0∞ := ∑' k : ℤ, ENNReal.ofReal (Real.exp (2 - |(k : ℝ)|))

lemma Kz_ne_top : Kz ≠ ⊤ := by
  unfold Kz
  have h0 : Summable fun j : ℕ => Real.exp (2 - (j : ℝ)) := by
    have := (Real.summable_exp_nat_mul_iff.2 (by norm_num : (-1 : ℝ) < 0)).mul_left (Real.exp 2)
    exact this.congr fun j => by rw [← Real.exp_add]; congr 1; ring
  have h : Summable fun k : ℤ => Real.exp (2 - |(k : ℝ)|) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · exact h0.congr fun j => by simp
    · exact h0.congr fun j => by simp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => Real.exp_nonneg _) h]
  exact ENNReal.ofReal_ne_top

/-- The weight `(1 + |√x-√s|) k_s(x)`. -/
noncomputable def wk (s : ℕ) (x : ℝ) : ℝ := (1 + |√x - √(s : ℝ)|) * kk s x

lemma continuous_wk (s : ℕ) : Continuous (wk s) := by
  have := continuous_kk s
  unfold wk; fun_prop

lemma wk_nonneg (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wk s x := by
  have := kk_nonneg s hx
  unfold wk; positivity

lemma wk_le (s : ℕ) {j : ℕ} {x : ℝ} (hx : x ∈ JJ j) :
    wk s x ≤ 1 / √((s : ℝ) + 1) *
      Real.exp (2 - |(((j : ℤ) - (⌊√(s : ℝ)⌋₊ : ℤ) : ℤ) : ℝ)|) := by
  obtain ⟨h0, h1, h2⟩ := hx
  set u := |√x - √(s : ℝ)| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hk := kk_le_gauss s h0
  have hsq : (√x - √(s : ℝ)) ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [hsq] at hk
  have m1 := Nat.floor_le (Real.sqrt_nonneg (s : ℝ))
  have m2 := Nat.lt_floor_add_one (√(s : ℝ))
  have h3 : |(((j : ℤ) - (⌊√(s : ℝ)⌋₊ : ℤ) : ℤ) : ℝ)| ≤ u + 1 := by
    push_cast
    have a := le_abs_self (√x - √(s : ℝ))
    have b := neg_abs_le (√x - √(s : ℝ))
    rw [abs_le]; constructor <;> linarith
  have h4 : (1 + u) * Real.exp (-u ^ 2) ≤ Real.exp (1 - u) := by
    calc (1 + u) * Real.exp (-u ^ 2) ≤ Real.exp u * Real.exp (-u ^ 2) := by
          gcongr; linarith [Real.add_one_le_exp u]
      _ = Real.exp (u - u ^ 2) := by rw [← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ _ := by rw [Real.exp_le_exp]; nlinarith [sq_nonneg (u - 1)]
  have h5 : Real.exp (1 - u) ≤ Real.exp (2 - |(((j : ℤ) - (⌊√(s : ℝ)⌋₊ : ℤ) : ℤ) : ℝ)|) := by
    rw [Real.exp_le_exp]; linarith
  unfold wk
  calc (1 + u) * kk s x ≤ (1 + u) * (1 / √((s : ℝ) + 1) * Real.exp (-u ^ 2)) := by gcongr
    _ = 1 / √((s : ℝ) + 1) * ((1 + u) * Real.exp (-u ^ 2)) := by ring
    _ ≤ _ := by gcongr; exact h4.trans h5

/-- `∫ (1 + |√x-√s|) k_s(x) dσ ≤ C_σ (s+1)^{-1/2}` for `σ ∈ 𝓜`. -/
lemma exists_wk_bound {σ : Measure ℝ} (h : MemM σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ,
    Integrable (wk s) σ ∧ ∫ x, wk s x ∂σ ≤ C / √((s : ℝ) + 1) := by
  obtain ⟨h0, C, hC⟩ := h
  have hae : ∀ᵐ x ∂σ, 0 ≤ x := by rw [ae_iff]; convert h0 using 2; ext x; simp
  have hfin : Kz * ENNReal.ofReal C ≠ ⊤ := ENNReal.mul_ne_top Kz_ne_top ENNReal.ofReal_ne_top
  refine ⟨(Kz * ENNReal.ofReal C).toReal, ENNReal.toReal_nonneg, fun s => ?_⟩
  have hp : (0 : ℝ) ≤ 1 / √((s : ℝ) + 1) := by positivity
  have key : ∫⁻ x, ENNReal.ofReal (wk s x) ∂σ ≤
      ENNReal.ofReal (1 / √((s : ℝ) + 1)) * (Kz * ENNReal.ofReal C) := by
    refine (lintegral_le_JJ h0 fun j x hx => ENNReal.ofReal_le_ofReal (wk_le s hx)).trans ?_
    calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (1 / √((s : ℝ) + 1)) *
          (ENNReal.ofReal (Real.exp (2 - |(((j : ℤ) - (⌊√(s : ℝ)⌋₊ : ℤ) : ℤ) : ℝ)|)) *
            ENNReal.ofReal C) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [ENNReal.ofReal_mul hp, mul_assoc]
          gcongr; exact hC j
      _ = ENNReal.ofReal (1 / √((s : ℝ) + 1)) *
          ((∑' j : ℕ, ENNReal.ofReal (Real.exp (2 - |(((j : ℤ) - (⌊√(s : ℝ)⌋₊ : ℤ) : ℤ) : ℝ)|))) *
            ENNReal.ofReal C) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ _ := by
          gcongr
          exact tsum_comp_le_tsum_of_injective (f := fun j : ℕ => (j : ℤ) - (⌊√(s : ℝ)⌋₊ : ℤ))
            (fun a b hab => by simpa using hab)
            (fun k : ℤ => ENNReal.ofReal (Real.exp (2 - |(k : ℝ)|)))
  have hnn : 0 ≤ᵐ[σ] wk s := hae.mono fun x hx => wk_nonneg s hx
  have hm := (continuous_wk s).aestronglyMeasurable (μ := σ)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn]
    exact key.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) key).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp]
    exact le_of_eq (by ring)

lemma kk_le_wk (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : kk s x ≤ wk s x := by
  unfold wk
  have := kk_nonneg s hx
  nlinarith [abs_nonneg (√x - √(s : ℝ))]

lemma MemM.ae_nonneg {σ : Measure ℝ} (h : MemM σ) : ∀ᵐ x ∂σ, 0 ≤ x := by
  rw [ae_iff]; convert h.1 using 2; ext x; simp

lemma MemM.integrable_kk {σ : Measure ℝ} (h : MemM σ) (s : ℕ) : Integrable (kk s) σ := by
  obtain ⟨C, _, hC⟩ := exists_wk_bound h
  refine (hC s).1.mono' (continuous_kk s).aestronglyMeasurable ?_
  filter_upwards [h.ae_nonneg] with x hx
  rw [Real.norm_of_nonneg (kk_nonneg s hx)]; exact kk_le_wk s hx

lemma Kop_nonneg {σ : Measure ℝ} (h : ∀ᵐ x ∂σ, 0 ≤ x) (s : ℕ) : 0 ≤ Kop σ s :=
  integral_nonneg_of_ae (h.mono fun _ hx => kk_nonneg s hx)

/-! ### The spliced measure -/

/-- `σ_R = (1-χ_R) ρ + χ_R σ`. -/
noncomputable def splice (ρ σ : Measure ℝ) (R : ℝ) : Measure ℝ :=
  ρ.withDensity (fun x => ENNReal.ofReal (1 - chi R x)) +
    σ.withDensity (fun x => ENNReal.ofReal (chi R x))

lemma integral_withDensity_ofReal {ν : Measure ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ν.withDensity fun x => ENNReal.ofReal (w x)) = ∫ x, w x * f x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]

lemma integrable_withDensity_ofReal {ν : Measure ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable f (ν.withDensity fun x => ENNReal.ofReal (w x)) := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine hf.norm.mono' ((hw.measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable
    (μ := ν)).smul hf.1) (Eventually.of_forall fun x => ?_)
  rw [ENNReal.toReal_ofReal (hw0 _), norm_smul, Real.norm_of_nonneg (hw0 x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw1 x)

lemma integrable_mul_weight {ν : Measure ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => w x * f x) ν := by
  refine hf.norm.mono' (hw.aestronglyMeasurable.mul hf.1) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hw0 x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw1 x)

lemma one_sub_chi_nonneg (R x : ℝ) : 0 ≤ 1 - chi R x := by linarith [chi_le_one R x]
lemma one_sub_chi_le_one (R x : ℝ) : 1 - chi R x ≤ 1 := by linarith [chi_nonneg R x]
lemma continuous_one_sub_chi (R : ℝ) : Continuous fun x => 1 - chi R x :=
  continuous_const.sub (continuous_chi R)

/-- `Kσ_R(s) = Kρ(s) + ∫ χ_R k_s dσ - ∫ χ_R k_s dρ`. -/
lemma Kop_splice {ρ σ : Measure ℝ} (hρ : MemM ρ) (hσ : MemM σ) (R : ℝ) (s : ℕ) :
    Kop (splice ρ σ R) s =
      Kop ρ s + (∫ x, chi R x * kk s x ∂σ - ∫ x, chi R x * kk s x ∂ρ) := by
  have i1 := hρ.integrable_kk s
  have i2 := hσ.integrable_kk s
  unfold Kop splice
  rw [integral_add_measure
    (integrable_withDensity_ofReal (continuous_one_sub_chi R) (one_sub_chi_nonneg R)
      (one_sub_chi_le_one R) i1)
    (integrable_withDensity_ofReal (continuous_chi R) (chi_nonneg R) (chi_le_one R) i2),
    integral_withDensity_ofReal (continuous_one_sub_chi R) (one_sub_chi_nonneg R),
    integral_withDensity_ofReal (continuous_chi R) (chi_nonneg R)]
  have e : ∫ x, (1 - chi R x) * kk s x ∂ρ = ∫ x, kk s x ∂ρ - ∫ x, chi R x * kk s x ∂ρ := by
    rw [← integral_sub i1 (integrable_mul_weight (continuous_chi R) (chi_nonneg R)
      (chi_le_one R) i1)]
    congr 1; ext x; ring
  rw [e]; ring

/-- `|Kσ_R(s) - d_s - χ_R(s)(Kσ(s) - d_s)| ≤ C/(s+1)`, uniformly in `R`. -/
lemma splice_error {ρ σ : Measure ℝ} (hρ : MemM ρ) (hσ : MemM σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : ℕ,
      |Kop (splice ρ σ R) s - Kop ρ s - chi R s * (Kop σ s - Kop ρ s)| ≤ C / ((s : ℝ) + 1) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_wk_bound hρ
  obtain ⟨C₂, hC₂, h2⟩ := exists_wk_bound hσ
  refine ⟨5 * (C₁ + C₂), by positivity, fun R hR s => ?_⟩
  have hp : 0 < √((s : ℝ) + 1) := by positivity
  have key : ∀ ν : Measure ℝ, MemM ν → ∀ C : ℝ, Integrable (wk s) ν →
      ∫ x, wk s x ∂ν ≤ C / √((s : ℝ) + 1) →
      |∫ x, chi R x * kk s x ∂ν - chi R s * Kop ν s| ≤ 5 * C / ((s : ℝ) + 1) := by
    intro ν hν C hi hb
    have ik := hν.integrable_kk s
    have e : ∫ x, chi R x * kk s x ∂ν - chi R s * Kop ν s =
        ∫ x, (chi R x - chi R s) * kk s x ∂ν := by
      unfold Kop
      rw [← integral_const_mul, ← integral_sub (integrable_mul_weight (continuous_chi R)
        (chi_nonneg R) (chi_le_one R) ik) (ik.const_mul _)]
      congr 1; ext x; ring
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul (5 / √((s : ℝ) + 1))) ?_).trans ?_
    · filter_upwards [hν.ae_nonneg] with x hx
      have hk := kk_nonneg s hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hk]
      calc |chi R x - chi R s| * kk s x
          ≤ 5 * (1 + |√x - √(s : ℝ)|) / √((s : ℝ) + 1) * kk s x := by
            gcongr; exact chi_sub_le hR x s
        _ = _ := by unfold wk; ring
    · rw [integral_const_mul]
      calc 5 / √((s : ℝ) + 1) * ∫ x, wk s x ∂ν ≤ 5 / √((s : ℝ) + 1) * (C / √((s : ℝ) + 1)) := by
            gcongr
        _ = 5 * C / (√((s : ℝ) + 1) * √((s : ℝ) + 1)) := by field_simp
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
  have a := key ρ hρ C₁ (h1 s).1 (h1 s).2
  have b := key σ hσ C₂ (h2 s).1 (h2 s).2
  rw [Kop_splice hρ hσ]
  have e : Kop ρ s + (∫ x, chi R x * kk s x ∂σ - ∫ x, chi R x * kk s x ∂ρ) - Kop ρ s -
      chi R s * (Kop σ s - Kop ρ s) =
      (∫ x, chi R x * kk s x ∂σ - chi R s * Kop σ s) -
        (∫ x, chi R x * kk s x ∂ρ - chi R s * Kop ρ s) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add b a).trans (le_of_eq ?_))
  ring

lemma tendsto_chi (x : ℝ) : Tendsto (fun R : ℝ => chi R x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (√x), eventually_gt_atTop 0] with R h1 h2
  rw [chi_eq_one h2 h1]

lemma tendsto_integral_chi {ν : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f ν) :
    Tendsto (fun R : ℝ => ∫ x, chi R x * f x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun R => (continuous_chi R).aestronglyMeasurable.mul hf.1)
    (Eventually.of_forall fun R => Eventually.of_forall fun x => ?_) hf.norm
    (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (chi_nonneg R x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (chi_le_one R x)
  · simpa using (tendsto_chi x).mul_const (f x)

/-- The square-summable majorant used in Lemma 6. -/
lemma summable_sq_of_FF {σ : Measure ℝ} (hσ : MemM σ) (hF : FF σ ≠ ⊤) :
    Summable fun s : ℕ => (Kop σ s - dd s) ^ 2 / dd s := by
  obtain ⟨C, hC0, hC⟩ := exists_wk_bound hσ
  have h1 : Summable fun s : ℕ => Hent (Kop σ s) (dd s) := by
    have h2 : ∑' s : ℕ, ENNReal.ofReal (Hent (Kop σ s) (dd s)) ≠ ⊤ :=
      (ENNReal.add_ne_top.1 hF).1
    exact (ENNReal.summable_toReal h2).congr fun s =>
      ENNReal.toReal_ofReal (Hent_nonneg (Kop_nonneg hσ.ae_nonneg s) (dd_pos s))
  refine Summable.of_nonneg_of_le (fun s => div_nonneg (sq_nonneg _) (dd_pos s).le) (fun s => ?_)
    (h1.mul_left ((1 + √(10 * C)) ^ 2))
  refine sq_le_Hent (Kop_nonneg hσ.ae_nonneg s) (dd_pos s) (by positivity) ?_
  have h3 : Kop σ s ≤ ∫ x, wk s x ∂σ := by
    refine integral_mono_ae (hσ.integrable_kk s) (hC s).1 ?_
    filter_upwards [hσ.ae_nonneg] with x hx using kk_le_wk s hx
  have h4 := le_dd s
  calc Kop σ s ≤ C / √((s : ℝ) + 1) := h3.trans (hC s).2
    _ = 10 * C * (1 / (10 * √((s : ℝ) + 1))) := by field_simp
    _ ≤ _ := by gcongr

lemma summable_inv_sq : Summable fun s : ℕ => 1 / ((s : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
  exact h.congr fun s => by push_cast; rfl

/-- **Lemma 6 (cutoff)**: `F(σ_R) → F(σ)` as `R → ∞`, for `σ ∈ 𝓜` with `F(σ) < ∞` and `Kρ = d`. -/
theorem cutoff {ρ σ : Measure ℝ} (hρ : MemM ρ) (hd : ∀ s, Kop ρ s = dd s) (hσ : MemM σ)
    (hF : FF σ ≠ ⊤) : Tendsto (fun R : ℝ => FF (splice ρ σ R)) atTop (𝓝 (FF σ)) := by
  obtain ⟨C, hC0, hC⟩ := splice_error hρ hσ
  have hz := summable_sq_of_FF hσ hF
  unfold FF
  refine Tendsto.add ?_ ?_
  · -- outputs
    set bd : ℕ → ℝ := fun s => 2 * ((Kop σ s - dd s) ^ 2 / dd s) +
      20 * C ^ 2 * (1 / ((s : ℝ) + 1) ^ (3 / 2 : ℝ)) with hbd
    have hbs : Summable bd := (hz.mul_left 2).add (summable_inv_sq.mul_left _)
    have hKn : ∀ R s, 0 ≤ Kop (splice ρ σ R) s := fun R s => by
      apply Kop_nonneg
      unfold splice
      rw [ae_add_measure_iff]
      exact ⟨(withDensity_absolutelyContinuous _ _).ae_le hρ.ae_nonneg,
        (withDensity_absolutelyContinuous _ _).ae_le hσ.ae_nonneg⟩
    have hle : ∀ R : ℝ, 0 < R → ∀ s, Hent (Kop (splice ρ σ R) s) (dd s) ≤ bd s := by
      intro R hR s
      have hds := dd_pos s
      refine (Hent_le_sq (hKn R s) hds).trans ?_
      have h1 := hC R hR s
      rw [hd] at h1
      set z := Kop σ s - dd s
      set y := Kop (splice ρ σ R) s - dd s
      set ε := y - chi R s * z with hε
      have h2 : y ^ 2 ≤ 2 * z ^ 2 + 2 * ε ^ 2 := by
        have hc0 := chi_nonneg R (s : ℝ)
        have hc1 := chi_le_one R (s : ℝ)
        have e : y = chi R s * z + ε := by rw [hε]; ring
        have h3 : (chi R s * z) ^ 2 ≤ z ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc0 hc1)
        rw [e]; nlinarith [sq_nonneg (chi R s * z - ε)]
      have h4 : ε ^ 2 ≤ (C / ((s : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs ε]; gcongr
      have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have h5 : (C / ((s : ℝ) + 1)) ^ 2 / dd s ≤ 10 * C ^ 2 * (1 / ((s : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
        have h6 := le_dd s
        have hp : 0 < √((s : ℝ) + 1) := by positivity
        have h7 : ((s : ℝ) + 1) ^ (3 / 2 : ℝ) = ((s : ℝ) + 1) * √((s : ℝ) + 1) := by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs1,
            Real.rpow_one]
        rw [div_le_iff₀ hds, h7]
        calc (C / ((s : ℝ) + 1)) ^ 2
            = 10 * C ^ 2 * (1 / (((s : ℝ) + 1) * √((s : ℝ) + 1))) * (1 / (10 * √((s : ℝ) + 1))) := by
              have := Real.mul_self_sqrt hs1.le
              have h8 : √((s : ℝ) + 1) ^ 2 = (s : ℝ) + 1 := Real.sq_sqrt hs1.le
              field_simp
              rw [h8]
          _ ≤ _ := by gcongr
      calc y ^ 2 / dd s ≤ (2 * z ^ 2 + 2 * (C / ((s : ℝ) + 1)) ^ 2) / dd s := by
            gcongr; linarith
        _ = 2 * (z ^ 2 / dd s) + 2 * ((C / ((s : ℝ) + 1)) ^ 2 / dd s) := by ring
        _ ≤ bd s := by simp only [hbd]; linarith
    have hK : ∀ s, Tendsto (fun R => Kop (splice ρ σ R) s) atTop (𝓝 (Kop σ s)) := by
      intro s
      have h1 := ((tendsto_integral_chi (hσ.integrable_kk s)).sub
        (tendsto_integral_chi (hρ.integrable_kk s))).const_add (Kop ρ s)
      have e : Kop ρ s + (∫ x, kk s x ∂σ - ∫ x, kk s x ∂ρ) = Kop σ s := by unfold Kop; ring
      rw [e] at h1
      exact h1.congr fun R => (Kop_splice hρ hσ R s).symm
    have hH : ∀ s, Tendsto (fun R => Hent (Kop (splice ρ σ R) s) (dd s)) atTop
        (𝓝 (Hent (Kop σ s) (dd s))) := fun s =>
      ((continuous_Hent (dd_pos s)).tendsto _).comp (hK s)
    have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ)) hbs hH (by
      filter_upwards [eventually_gt_atTop 0] with R hR s
      rw [Real.norm_of_nonneg (Hent_nonneg (hKn R s) (dd_pos s))]
      exact hle R hR s)
    have hs0 : Summable fun s : ℕ => Hent (Kop σ s) (dd s) :=
      Summable.of_nonneg_of_le (fun s => Hent_nonneg (Kop_nonneg hσ.ae_nonneg s) (dd_pos s))
        (fun s => Hent_le_sq (Kop_nonneg hσ.ae_nonneg s) (dd_pos s)) hz
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun s => Hent_nonneg (Kop_nonneg hσ.ae_nonneg s) (dd_pos s)) hs0]
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hlim).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp]
    exact ENNReal.ofReal_tsum_of_nonneg (fun s => Hent_nonneg (hKn R s) (dd_pos s))
      (Summable.of_nonneg_of_le (fun s => Hent_nonneg (hKn R s) (dd_pos s)) (hle R hR) hbs)
  · -- penalty
    have hrm : ∀ ν : Measure ℝ, MemM ν → AEMeasurable rr ν := fun ν hν => by
      have : ν.restrict (Ici 0) = ν := Measure.restrict_eq_self_of_ae_mem hν.ae_nonneg
      rw [← this]; exact continuousOn_rr.aemeasurable measurableSet_Ici
    have hrfin : ∫⁻ x, ENNReal.ofReal (rr x) ∂ρ ≠ ⊤ := by
      obtain ⟨D, hD, hw⟩ := hρ.exists_WB
      refine ((lintegral_mono_ae ?_).trans_lt (hw.2.trans_lt hD.lt_top)).ne
      filter_upwards [hρ.ae_nonneg] with x hx
      refine ENNReal.ofReal_le_ofReal ((rr_lt_exp hx).le.trans ?_)
      rw [Real.exp_le_exp]; linarith
    have e : ∀ R, ∫⁻ x, ENNReal.ofReal (rr x) ∂(splice ρ σ R) =
        ∫⁻ x, ENNReal.ofReal (1 - chi R x) * ENNReal.ofReal (rr x) ∂ρ +
          ∫⁻ x, ENNReal.ofReal (chi R x) * ENNReal.ofReal (rr x) ∂σ := by
      intro R
      have m1 : Measurable fun x => ENNReal.ofReal (1 - chi R x) :=
        (continuous_one_sub_chi R).measurable.ennreal_ofReal
      have m2 : Measurable fun x => ENNReal.ofReal (chi R x) :=
        (continuous_chi R).measurable.ennreal_ofReal
      unfold splice
      rw [lintegral_add_measure,
        lintegral_withDensity_eq_lintegral_mul₀ m1.aemeasurable (hrm ρ hρ).ennreal_ofReal,
        lintegral_withDensity_eq_lintegral_mul₀ m2.aemeasurable (hrm σ hσ).ennreal_ofReal]
      rfl
    simp_rw [e]
    -- a measurable version of the penalty
    set G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (rr (max x 0)) with hG
    have hGm : Measurable G := by
      have : Continuous fun x : ℝ => rr (max x 0) :=
        continuousOn_rr.comp_continuous (by fun_prop) fun x => mem_Ici.2 (le_max_right _ _)
      exact this.measurable.ennreal_ofReal
    have hGe : ∀ ν : Measure ℝ, MemM ν → ∀ w : ℝ → ℝ≥0∞,
        ∫⁻ x, w x * ENNReal.ofReal (rr x) ∂ν = ∫⁻ x, w x * G x ∂ν := fun ν hν w => by
      refine lintegral_congr_ae ?_
      filter_upwards [hν.ae_nonneg] with x hx
      simp only [hG]; rw [max_eq_left hx]
    have hGe' : ∀ ν : Measure ℝ, MemM ν →
        ∫⁻ x, ENNReal.ofReal (rr x) ∂ν = ∫⁻ x, G x ∂ν := fun ν hν => by
      simpa using hGe ν hν fun _ => 1
    have hrfin' : ∫⁻ x, G x ∂ρ ≠ ⊤ := by rw [← hGe' ρ hρ]; exact hrfin
    have hsfin' : ∫⁻ x, G x ∂σ ≠ ⊤ := by
      rw [← hGe' σ hσ]; exact (ENNReal.add_ne_top.1 hF).2
    simp_rw [hGe ρ hρ, hGe σ hσ, hGe' σ hσ]
    have l1 : Tendsto (fun R : ℝ => ∫⁻ x, ENNReal.ofReal (1 - chi R x) * G x ∂ρ)
        atTop (𝓝 (∫⁻ _, 0 ∂ρ)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence G
        (Eventually.of_forall fun R => (continuous_one_sub_chi R).measurable.ennreal_ofReal.mul hGm)
        (Eventually.of_forall fun R => Eventually.of_forall fun x => ?_) hrfin'
        (Eventually.of_forall fun x => ?_)
      · refine mul_le_of_le_one_left zero_le ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_sub_chi_le_one R x)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (√x), eventually_gt_atTop 0] with R h1 h2
        rw [chi_eq_one h2 h1]; simp
    have l2 : Tendsto (fun R : ℝ => ∫⁻ x, ENNReal.ofReal (chi R x) * G x ∂σ)
        atTop (𝓝 (∫⁻ x, G x ∂σ)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence G
        (Eventually.of_forall fun R => (continuous_chi R).measurable.ennreal_ofReal.mul hGm)
        (Eventually.of_forall fun R => Eventually.of_forall fun x => ?_)
        hsfin' (Eventually.of_forall fun x => ?_)
      · refine mul_le_of_le_one_left zero_le ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (chi_le_one R x)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (√x), eventually_gt_atTop 0] with R h1 h2
        rw [chi_eq_one h2 h1]; simp
    simpa using l1.add l2

/-- `σ_R ∈ 𝓜`. -/
lemma MemM_splice {ρ σ : Measure ℝ} (hρ : MemM ρ) (hσ : MemM σ) (R : ℝ) : MemM (splice ρ σ R) := by
  obtain ⟨a0, C₁, h1⟩ := hρ
  obtain ⟨b0, C₂, h2⟩ := hσ
  have hle : ∀ (ν : Measure ℝ) (w : ℝ → ℝ), (∀ x, w x ≤ 1) → ∀ s, MeasurableSet s →
      ν.withDensity (fun x => ENNReal.ofReal (w x)) s ≤ ν s := by
    intro ν w hw s hs
    rw [withDensity_apply _ hs]
    calc _ ≤ ∫⁻ x in s, 1 ∂ν := lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hw x)
      _ = ν s := by simp
  refine ⟨?_, max C₁ 0 + max C₂ 0, fun j => ?_⟩
  · unfold splice
    rw [Measure.add_apply]
    exact add_eq_zero.2 ⟨withDensity_absolutelyContinuous _ _ a0,
      withDensity_absolutelyContinuous _ _ b0⟩
  · unfold splice
    rw [Measure.add_apply, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    refine add_le_add ?_ ?_
    · exact (hle ρ _ (one_sub_chi_le_one R) _ (measurableSet_JJ j)).trans
        ((h1 j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    · exact (hle σ _ (chi_le_one R) _ (measurableSet_JJ j)).trans
        ((h2 j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
