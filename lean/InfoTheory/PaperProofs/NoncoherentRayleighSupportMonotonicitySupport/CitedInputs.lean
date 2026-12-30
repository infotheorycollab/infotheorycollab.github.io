import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.ContactSaturation

/-!
# Cited Literature Inputs and Canonical Channel Objects

Packages the external cited/numeric inputs per §1.6 of the manuscript standards (as explicit
hypothesis structures, never global `axiom` declarations), together with the canonical definitions
of channel capacity `rayleighCapacity P` (`C(P)`) and optimal support cardinality `opt.card P`
(`K*(P)`):

1. `CitedOptimalLaw` (Proposition 1, Part 1 — Abou-Faycal, Trott, and Shamai 2001;
   Favano, Barletta, Dytso, and Kramer 2025): existence of a finite discrete capacity-achieving
   input law `μ_P` containing the zero-amplitude atom `r₁ = 1` for every `P > 0`.
   (Both `K*(P) ≥ 2` and uniqueness of `μ_P` are proved in Lean rather than assumed.)
2. `CertifiedFirstTransition` (Theorem 4 — certified exact integer-grid interval arithmetic):
   existence of a binary (`m = 2`) contact-test boundary solution with `r₂ = λ` and power
   `0.4578432399 < P₂ < 0.4578432400`.
3. Non-vacuity and basic sanity lemmas: explicit admissible binary input achieving `I > 0`
   at every `P > 0`, `C(0) = 0`, `0 < C(P) ≤ log(1 + P)`, `C(P) = I(μ_P)`, `K*(P) ≥ 2`,
   and `0 < eulerLogConstant`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Canonical Ordered Finite Rate Inputs and Capacity -/

/-- A canonical ordered finite discrete input distribution in exponential-rate coordinates:
`1 = r₀ > r₁ > ⋯ > r_{m-1} > 0` with strictly positive masses summing to `1`. -/
structure OrderedFiniteRateInput (m : ℕ) extends FiniteRateInput m where
  hr_anti : StrictAnti r
  hr_zero_atom : ∀ (h : 0 < m), r ⟨0, h⟩ = 1

/-- The set of mutual information values achievable by finite discrete inputs with
mean output power `𝔼[1/r] ≤ 1 + P`. -/
def achievableFiniteMI (P : ℝ) : Set ℝ :=
  { y : ℝ | ∃ (m : ℕ) (_ : NeZero m) (μ : FiniteRateInput m),
      finiteMeanPower μ ≤ 1 + P ∧ finiteMutualInfo μ = y }

/-- Channel capacity `C(P) = sup { I(μ) : μ finite discrete on (0, 1], 𝔼[1/r] ≤ 1 + P }`. -/
noncomputable def rayleighCapacity (P : ℝ) : ℝ :=
  sSup (achievableFiniteMI P)

/-! ### Cited and Numeric Hypothesis Structures -/

/-- **Cited Input (Proposition 1, Part 1 — Abou-Faycal–Trott–Shamai 2001,
Favano–Barletta–Dytso–Kramer 2025):**
For every average power `P > 0`, there exists a capacity-achieving finite discrete input law
`μ_P` on `(0, 1]` whose support contains `r₁ = 1` (zero amplitude).
Note: `2 ≤ card P` and uniqueness of `μ_P` are proved from this without being assumed. -/
structure CitedOptimalLaw where
  /-- Support cardinality `K*(P)` for `P > 0`. -/
  card : ℝ → ℕ
  /-- The ordered capacity-achieving finite discrete input law `μ_P` for `P > 0`. -/
  law : ∀ P : ℝ, 0 < P → OrderedFiniteRateInput (card P)
  /-- Nonempty support: `K*(P) ≥ 1`. -/
  card_pos : ∀ {P : ℝ}, 0 < P → 0 < card P
  /-- Power feasibility: `𝔼_{μ_P}[1/r] ≤ 1 + P`. -/
  feasible : ∀ {P : ℝ} (hP : 0 < P), finiteMeanPower (law P hP).toFiniteRateInput ≤ 1 + P
  /-- Global optimality over all finite discrete inputs with `𝔼[1/r] ≤ 1 + P`. -/
  optimal : ∀ {P : ℝ} (hP : 0 < P) {n : ℕ} [NeZero n] (ν : FiniteRateInput n),
    finiteMeanPower ν ≤ 1 + P →
    finiteMutualInfo ν ≤ finiteMutualInfo (law P hP).toFiniteRateInput

/-- **Numeric Certificate Input (Theorem 4 — Certified Interval Arithmetic):**
Certified by exact integer-grid outward-rounded interval arithmetic (`first_transition.py`):
there exists a binary (`m = 2`) boundary solution of `ContactTest` with `r₀ = 1`, `r₁ = λ₂`,
whose induced average power `P₂` lies in `(0.4578432399, 0.4578432400)`. -/
structure CertifiedFirstTransition where
  lam₂ : ℝ
  hlam₂_pos : 0 < lam₂
  hlam₂_lt_one : lam₂ < 1
  a : Fin 2 → ℝ
  ha_pos : ∀ i, 0 < a i
  r : Fin 2 → ℝ
  hr0 : r 0 = 1
  hr1 : r 1 = lam₂
  hct : ContactTest (by norm_num : 2 ≤ 2) a r lam₂
  hP₂_lo : (0.4578432399 : ℝ) <
    (a 0 / (r 0 ^ 2) + a 1 / (r 1 ^ 2)) / (a 0 / r 0 + a 1 / r 1) - 1
  hP₂_hi :
    (a 0 / (r 0 ^ 2) + a 1 / (r 1 ^ 2)) / (a 0 / r 0 + a 1 / r 1) - 1 < (0.4578432400 : ℝ)

/-! ### Basic Properties and Non-Vacuity Witnesses -/

/-- The trivial 1-point input at `r = 1` (zero amplitude), achieving `I = 0` at `P = 0`. -/
noncomputable def zeroAmplitudeInput : OrderedFiniteRateInput 1 where
  p := fun _ => 1
  r := fun _ => 1
  hp_pos := fun _ => one_pos
  hp_sum := by simp
  hr_pos := fun _ => one_pos
  hr_le_one := fun _ => le_refl 1
  hr_anti := fun i j hij => by omega
  hr_zero_atom := fun _ => rfl

lemma finiteMeanPower_zeroAmplitudeInput :
    finiteMeanPower zeroAmplitudeInput.toFiniteRateInput = 1 := by
  simp [finiteMeanPower, zeroAmplitudeInput]

lemma finiteMeanPower_ge_one {m : ℕ} (μ : FiniteRateInput m) :
    1 ≤ finiteMeanPower μ := by
  unfold finiteMeanPower
  calc (1 : ℝ) = ∑ i, μ.p i := μ.hp_sum.symm
    _ ≤ ∑ i, μ.p i / μ.r i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [le_div_iff₀ (μ.hr_pos i)]
        nlinarith [μ.hp_pos i, μ.hr_le_one i]

/-- Explicit admissible binary (`m = 2`) ordered input at any `P > 0` with `r = ![1, 1/(1 + 2P)]`,
`p = ![1/2, 1/2]`, exact mean output power `1 + P`, and strictly positive mutual information. -/
noncomputable def admissibleBinaryInput {P : ℝ} (hP : 0 < P) : OrderedFiniteRateInput 2 where
  p := fun _ => 1 / 2
  r := ![1, (1 + 2 * P)⁻¹]
  hp_pos := fun _ => by norm_num
  hp_sum := by norm_num [Fin.sum_univ_two]
  hr_pos := fun i => by
    fin_cases i
    · norm_num
    · exact inv_pos.mpr (by linarith)
  hr_le_one := fun i => by
    fin_cases i
    · norm_num
    · exact inv_le_one_of_one_le₀ (by linarith)
  hr_anti := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all
    exact inv_lt_one_of_one_lt₀ (by linarith)
  hr_zero_atom := fun _ => rfl

lemma finiteMeanPower_admissibleBinaryInput {P : ℝ} (hP : 0 < P) :
    finiteMeanPower (admissibleBinaryInput hP).toFiniteRateInput = 1 + P := by
  simp only [finiteMeanPower, admissibleBinaryInput, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, div_inv_eq_mul]
  ring

lemma finiteMutualInfo_admissibleBinaryInput_pos {P : ℝ} (hP : 0 < P) :
    0 < finiteMutualInfo (admissibleBinaryInput hP).toFiniteRateInput := by
  refine binary_mutualInfo_pos (admissibleBinaryInput hP).toFiniteRateInput ⟨0, 1, ?_⟩
  simp only [admissibleBinaryInput, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ne_of_gt (inv_lt_one_of_one_lt₀ (by linarith))

lemma achievableFiniteMI_nonempty {P : ℝ} (hP : 0 ≤ P) :
    (achievableFiniteMI P).Nonempty := by
  refine ⟨0, 1, ⟨by omega⟩, zeroAmplitudeInput.toFiniteRateInput, ?_,
    one_point_mutualInfo_zero zeroAmplitudeInput.toFiniteRateInput⟩
  rw [finiteMeanPower_zeroAmplitudeInput]; linarith

lemma achievableFiniteMI_bddAbove {P : ℝ} (hP : 0 ≤ P) :
    BddAbove (achievableFiniteMI P) := by
  refine ⟨Real.log (1 + P), ?_⟩
  rintro y ⟨m, hm, μ, hpow, rfl⟩
  exact finiteMutualInfo_le_log_B μ hpow

lemma rayleighCapacity_le_log_B {P : ℝ} (hP : 0 ≤ P) :
    rayleighCapacity P ≤ Real.log (1 + P) :=
  csSup_le (achievableFiniteMI_nonempty hP) fun _ ⟨_, _, μ, hpow, hy⟩ =>
    hy ▸ finiteMutualInfo_le_log_B μ hpow

lemma rayleighCapacity_ge_of_admissible {P : ℝ} (hP : 0 ≤ P) {m : ℕ} [NeZero m]
    (μ : FiniteRateInput m) (hpow : finiteMeanPower μ ≤ 1 + P) :
    finiteMutualInfo μ ≤ rayleighCapacity P :=
  le_csSup (achievableFiniteMI_bddAbove hP) ⟨m, inferInstance, μ, hpow, rfl⟩

lemma rayleighCapacity_pos {P : ℝ} (hP : 0 < P) : 0 < rayleighCapacity P :=
  lt_of_lt_of_le (finiteMutualInfo_admissibleBinaryInput_pos hP)
    (rayleighCapacity_ge_of_admissible hP.le (admissibleBinaryInput hP).toFiniteRateInput
      (finiteMeanPower_admissibleBinaryInput hP).le)

lemma rayleighCapacity_nonneg {P : ℝ} (hP : 0 ≤ P) : 0 ≤ rayleighCapacity P := by
  have h0 : (0 : ℝ) ∈ achievableFiniteMI P :=
    ⟨1, ⟨by omega⟩, zeroAmplitudeInput.toFiniteRateInput,
      by rw [finiteMeanPower_zeroAmplitudeInput]; linarith,
      one_point_mutualInfo_zero zeroAmplitudeInput.toFiniteRateInput⟩
  exact le_csSup (achievableFiniteMI_bddAbove hP) h0

lemma rayleighCapacity_zero : rayleighCapacity 0 = 0 := by
  refine le_antisymm ?_ (rayleighCapacity_nonneg le_rfl)
  simpa using rayleighCapacity_le_log_B le_rfl

/-- Non-vacuity witness at `P = 0`: `zeroAmplitudeInput` is an `OrderedFiniteRateInput 1`
attaining `rayleighCapacity 0 = 0`. -/
theorem optimalAtZero_witness :
    ∃ μ : OrderedFiniteRateInput 1,
      finiteMeanPower μ.toFiniteRateInput ≤ 1 + 0 ∧
      finiteMutualInfo μ.toFiniteRateInput = rayleighCapacity 0 :=
  ⟨zeroAmplitudeInput, by rw [finiteMeanPower_zeroAmplitudeInput]; linarith,
    by rw [rayleighCapacity_zero]; exact one_point_mutualInfo_zero _⟩

/-- For any `CitedOptimalLaw`, `C(P) = I(μ_P)` for all `P > 0`. -/
theorem rayleighCapacity_eq_optimal (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    rayleighCapacity P = finiteMutualInfo (opt.law P hP).toFiniteRateInput := by
  have : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le (achievableFiniteMI_nonempty hP.le) fun _ ⟨_, _, ν, hpow, hy⟩ =>
      hy ▸ opt.optimal hP ν hpow
  · exact rayleighCapacity_ge_of_admissible hP.le (opt.law P hP).toFiniteRateInput (opt.feasible hP)

/-- **Proposition 1, Part 1 (`K*(P) ≥ 2`):**
For every `P > 0`, the optimal support cardinality satisfies `2 ≤ K*(P)`. -/
theorem optimal_card_ge_two (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    2 ≤ opt.card P := by
  have hpos := opt.card_pos hP
  by_contra hlt
  have h1 : opt.card P = 1 := by omega
  have hC_pos : 0 < rayleighCapacity P := rayleighCapacity_pos hP
  rw [rayleighCapacity_eq_optimal opt hP] at hC_pos
  let μ₁ : FiniteRateInput 1 :=
    { p := fun i => (opt.law P hP).p (i.cast h1.symm)
      r := fun i => (opt.law P hP).r (i.cast h1.symm)
      hp_pos := fun i => (opt.law P hP).hp_pos _
      hp_sum := by
        have := (opt.law P hP).hp_sum
        rw [← Equiv.sum_comp (finCongr h1.symm)] at this
        exact this
      hr_pos := fun i => (opt.law P hP).hr_pos _
      hr_le_one := fun i => (opt.law P hP).hr_le_one _ }
  have hmi_eq : finiteMutualInfo (opt.law P hP).toFiniteRateInput = finiteMutualInfo μ₁ := by
    have hpdf : finiteOutputPdf (opt.law P hP).toFiniteRateInput = finiteOutputPdf μ₁ := by
      ext t
      unfold finiteOutputPdf
      rw [← Equiv.sum_comp (finCongr h1.symm)]
      rfl
    unfold finiteMutualInfo
    rw [hpdf, ← Equiv.sum_comp (finCongr h1.symm)]
    rfl
  rw [hmi_eq, one_point_mutualInfo_zero μ₁] at hC_pos
  exact lt_irrefl 0 hC_pos

/-- Euler's constant `γ = -∫₀^∞ e^{-t} log t dt` is strictly positive
(since `log t < t - 1` for all `t ∈ (0, ∞) \ {1}`, while `∫₀^∞ e^{-t} (t - 1) dt = 0`). -/
theorem eulerLogConstant_pos : 0 < eulerLogConstant := by
  unfold eulerLogConstant
  rw [neg_pos]
  -- Show ∫₀^∞ e^{-t} (t - 1 - log t) dt > 0, and ∫₀^∞ e^{-t} (t - 1) dt = 0
  let g : ℝ → ℝ := fun t => Real.exp (-t) * (t - 1 - Real.log t)
  have hg_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht =>
    mul_nonneg (Real.exp_nonneg _) (by linarith [Real.log_le_sub_one_of_pos ht])
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    have heq : g = fun t => (Real.exp (-1 * t) * t - Real.exp (-1 * t)) -
        Real.exp (-1 * t) * Real.log t := by
      ext t; simp [g]; ring
    rw [heq]
    exact ((integrable_time_exp_rate one_pos).sub (integrable_exp_rate one_pos)).sub
      (integrable_log_exp_rate one_pos)
  have hg_val : ∫ t in Ioi (0 : ℝ), g t = -(∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.log t) := by
    have heq : g = fun t => (Real.exp (-1 * t) * t - Real.exp (-1 * t)) -
        Real.exp (-1 * t) * Real.log t := by
      ext t; simp [g]; ring
    have h12 : IntegrableOn (fun t => Real.exp (-1 * t) * t - Real.exp (-1 * t)) (Ioi (0 : ℝ)) :=
      (integrable_time_exp_rate one_pos).sub (integrable_exp_rate one_pos)
    rw [heq, integral_sub h12 (integrable_log_exp_rate one_pos),
      integral_sub (integrable_time_exp_rate one_pos) (integrable_exp_rate one_pos),
      integral_time_exp_rate one_pos, integral_exp_rate one_pos]
    simp
  have hg_pos : 0 < ∫ t in Ioi (0 : ℝ), g t := by
    have hsub : Icc (2 : ℝ) 3 ⊆ Ioi (0 : ℝ) := fun t ht => show (0 : ℝ) < t by linarith [ht.1]
    have h1 : ∫ t in Icc (2 : ℝ) 3, g t ≤ ∫ t in Ioi (0 : ℝ), g t :=
      setIntegral_mono_set hg_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hg_nn t ht)
        (Eventually.of_forall hsub)
    -- On [2, 3], t - 1 - log t ≥ 1 - log 2 > 0 (since log 2 ≤ 2/3 < 1? Better: log t ≤ t/2 for t ≥ 2?
    -- Actually log t = log(t/2) + log 2 ≤ (t/2 - 1) + (2/3?) Wait: log 2 < 1 since 2 < exp 1!)
    -- Even simpler: on [2, 3], t - 1 - log t = (t - 2) + (1 - log 2) - log(t/2)
    -- Better: by log_le_sub_one_of_pos on t/2: log(t/2) ≤ t/2 - 1, so log t ≤ t/2 - 1 + log 2.
    -- Even simpler: log t = 2 log(√t) ≤ 2(√t - 1), or just at t ∈ [2, 3]:
    -- exp(t - 1) ≥ 1 + (t - 1) + (t - 1)^2 / 2, wait: Real.log_lt_sub_one_of_pos at t=2 gives
    -- c = 2 - 1 - log 2 > 0, and g is continuous on [2, 3] with derivative of (t - 1 - log t) = 1 - 1/t > 0!
    have hc_pos : 0 < 2 - 1 - Real.log 2 := by
      have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    have h2 : Real.exp (-3) * (2 - 1 - Real.log 2) ≤ ∫ t in Icc (2 : ℝ) 3, g t := by
      have hconst : ∫ _t in Icc (2 : ℝ) 3, (Real.exp (-3) * (2 - 1 - Real.log 2)) =
          Real.exp (-3) * (2 - 1 - Real.log 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
        (hg_int.mono_set hsub) measurableSet_Icc fun t ht => ?_
      have hexp : Real.exp (-3) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have hmono : 2 - 1 - Real.log 2 ≤ t - 1 - Real.log t := by
        -- log t - log 2 = log(t/2) ≤ t/2 - 1 ≤ t - 2 since t ≥ 2
        have ht_pos : 0 < t := by linarith [ht.1]
        have hdiv : Real.log t - Real.log 2 = Real.log (t / 2) :=
          (Real.log_div ht_pos.ne' (by norm_num)).symm
        have hle : Real.log (t / 2) ≤ t / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith [ht.1])
        linarith [ht.1]
      exact mul_le_mul hexp hmono hc_pos.le (Real.exp_nonneg _)
    linarith [mul_pos (Real.exp_pos (-3)) hc_pos]
  linarith

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
