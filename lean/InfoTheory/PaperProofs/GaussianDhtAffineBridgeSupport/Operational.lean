import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.HopSteps
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Gibbs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Distributed hypothesis testing with one rate-limited terminal

Rates and exponents are in nats. The observations may live in arbitrary measurable spaces. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The law of `n` independent pairs, with the two terminals separated. -/
def blockLaw (P : Measure (X × Y)) (n : ℕ) : Measure ((Fin n → X) × (Fin n → Y)) :=
  (Measure.pi fun _ : Fin n => P).map fun z => (fun i => (z i).1, fun i => (z i).2)

theorem measurable_unzip (n : ℕ) :
    Measurable fun z : Fin n → X × Y => (fun i => (z i).1, fun i => (z i).2) := by fun_prop

instance (P : Measure (X × Y)) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (blockLaw P n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_unzip n).aemeasurable).mpr
    inferInstance

/-- A test with a randomized encoder into `M` messages and a randomized decision. -/
structure RandTest (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (n M : ℕ) where
  /-- The encoder. -/
  enc : Kernel (Fin n → X) (Fin M)
  markov : IsMarkovKernel enc
  /-- The probability of accepting the null hypothesis. -/
  acc : Fin M × (Fin n → Y) → ℝ
  measurable_acc : Measurable acc
  acc_nonneg : ∀ q, 0 ≤ acc q
  acc_le_one : ∀ q, acc q ≤ 1

attribute [instance] RandTest.markov

/-- The probability that the test accepts when the pairs have law `P`. -/
def RandTest.accept {n M : ℕ} (T : RandTest X Y n M) (P : Measure (X × Y)) : ℝ :=
  ∫ q, T.acc q ∂degrade T.enc (blockLaw P n)

/-- A deterministic test. -/
structure DetTest (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (n M : ℕ) where
  /-- The encoder. -/
  enc : (Fin n → X) → Fin M
  measurable_enc : Measurable enc
  /-- The acceptance region. -/
  region : Set (Fin M × (Fin n → Y))
  measurableSet_region : MeasurableSet region

/-- The probability that a deterministic test accepts when the pairs have law `P`. -/
def DetTest.accept {n M : ℕ} (T : DetTest X Y n M) (P : Measure (X × Y)) : ℝ :=
  (blockLaw P n).real {z | (T.enc z.1, z.2) ∈ T.region}

/-- The type-II exponent `E` is achievable at rate `r` with randomized tests. -/
def RandAchievable (P Q : Measure (X × Y)) (r E : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (M : ℕ) (T : RandTest X Y n M),
    (M : ℝ) ≤ exp (n * r) ∧ 1 - ε ≤ T.accept P ∧ T.accept Q ≤ exp (-(n * (E - ε)))

/-- The type-II exponent `E` is achievable at rate `r` with deterministic tests. -/
def DetAchievable (P Q : Measure (X × Y)) (r E : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (M : ℕ) (T : DetTest X Y n M),
    (M : ℝ) ≤ exp (n * r) ∧ 1 - ε ≤ T.accept P ∧ T.accept Q ≤ exp (-(n * (E - ε)))

/-- A deterministic test as a randomized one. -/
def DetTest.toRand {n M : ℕ} (T : DetTest X Y n M) : RandTest X Y n M where
  enc := Kernel.deterministic T.enc T.measurable_enc
  markov := inferInstance
  acc := T.region.indicator fun _ => 1
  measurable_acc := measurable_const.indicator T.measurableSet_region
  acc_nonneg q := indicator_nonneg (fun _ _ => zero_le_one) q
  acc_le_one q := indicator_le_self' (fun _ _ => zero_le_one) q

theorem degrade_deterministic {B W : Type*} [MeasurableSpace B] [MeasurableSpace W] {g : X → B}
    (hg : Measurable g) (J : Measure (X × W)) :
    degrade (Kernel.deterministic g hg) J = J.map fun z => (g z.1, z.2) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_degrade _ _ hf, lintegral_map hf (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rw [Kernel.deterministic_apply, lintegral_dirac' _ (by fun_prop)]

theorem DetTest.accept_toRand {n M : ℕ} (T : DetTest X Y n M) (P : Measure (X × Y)) :
    T.toRand.accept P = T.accept P := by
  have hm : Measurable fun z : (Fin n → X) × (Fin n → Y) => (T.enc z.1, z.2) :=
    (T.measurable_enc.comp measurable_fst).prodMk measurable_snd
  change ∫ q, T.region.indicator (fun _ => (1 : ℝ)) q
    ∂degrade (Kernel.deterministic T.enc T.measurable_enc) (blockLaw P n) = _
  rw [degrade_deterministic, integral_indicator_const _ T.measurableSet_region,
    map_measureReal_apply hm T.measurableSet_region, smul_eq_mul, mul_one]
  rfl

theorem DetAchievable.rand {P Q : Measure (X × Y)} {r E : ℝ} (h : DetAchievable P Q r E) :
    RandAchievable P Q r E := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, T, h1, h2, h3⟩ := hN n hn
  exact ⟨M, T.toRand, h1, by rwa [T.accept_toRand], by rwa [T.accept_toRand]⟩

/-- The change-of-measure inequality for one test. -/
theorem mul_accept_le {n M : ℕ} (T : RandTest X Y n M) {P Q : Measure (X × Y)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : klDiv (degrade T.enc (blockLaw P n)) (degrade T.enc (blockLaw Q n)) ≠ ∞)
    {L : ℝ} (hL : 0 ≤ L) (hq : exp L * T.accept Q ≤ 1) :
    L * T.accept P ≤
      (klDiv (degrade T.enc (blockLaw P n)) (degrade T.enc (blockLaw Q n))).toReal + log 2 := by
  let μ := degrade T.enc (blockLaw P n)
  let ν := degrade T.enc (blockLaw Q n)
  have hbd (ρ : Measure (Fin M × (Fin n → Y))) [IsProbabilityMeasure ρ] : Integrable T.acc ρ :=
    Integrable.of_bound T.measurable_acc.aestronglyMeasurable 1 (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (T.acc_nonneg q)]; exact T.acc_le_one q)
  have hexp : Integrable (fun q => exp (L * T.acc q)) ν :=
    Integrable.of_bound (T.measurable_acc.const_mul L).exp.aestronglyMeasurable (exp L)
      (ae_of_all _ fun q => by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.mpr (mul_le_of_le_one_right hL (T.acc_le_one q)))
  have hdv := integral_le_klDiv_add_log_exp hfin (T.measurable_acc.const_mul L)
    ((hbd μ).const_mul L) hexp
  have hexp2 : ∫ q, exp (L * T.acc q) ∂ν ≤ 2 := by
    have h1 : ∫ q, exp (L * T.acc q) ∂ν ≤ ∫ q, (1 + (exp L - 1) * T.acc q) ∂ν := by
      refine integral_mono hexp ((integrable_const _).add ((hbd ν).const_mul _)) fun q => ?_
      have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ L)
        (sub_nonneg.mpr (T.acc_le_one q)) (T.acc_nonneg q) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
      rw [mul_comm L]
      linarith
    have h2 : ∫ q, (1 + (exp L - 1) * T.acc q) ∂ν = 1 + (exp L - 1) * T.accept Q := by
      rw [integral_add (integrable_const _) ((hbd ν).const_mul _), integral_const_mul]
      simp [RandTest.accept, ν]
    have h3 : 0 ≤ T.accept Q := integral_nonneg T.acc_nonneg
    rw [h2] at h1
    linarith
  have hlog := log_le_log (integral_exp_pos hexp) hexp2
  rw [integral_const_mul] at hdv
  have hp : ∫ q, T.acc q ∂μ = T.accept P := rfl
  rw [hp] at hdv
  linarith

/-- **Converse for a single test.** The acceptance probability under the null times the type-II
exponent is at most the divergence of the received data plus `log 2`. -/
theorem accept_mul_log_le {n M : ℕ} (T : RandTest X Y n M) {P Q : Measure (X × Y)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : klDiv (degrade T.enc (blockLaw P n)) (degrade T.enc (blockLaw Q n)) ≠ ∞)
    (hq : 0 < T.accept Q) :
    T.accept P * log (1 / T.accept Q) ≤
      (klDiv (degrade T.enc (blockLaw P n)) (degrade T.enc (blockLaw Q n))).toReal + log 2 := by
  have hq1 : T.accept Q ≤ 1 := by
    have h := integral_mono (μ := degrade T.enc (blockLaw Q n)) (f := T.acc) (g := fun _ => 1)
      (Integrable.of_bound T.measurable_acc.aestronglyMeasurable 1 (ae_of_all _ fun q => by
        rw [Real.norm_of_nonneg (T.acc_nonneg q)]; exact T.acc_le_one q))
      (integrable_const _) T.acc_le_one
    simpa [RandTest.accept] using h
  have hL : 0 ≤ log (1 / T.accept Q) := log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  have h := mul_accept_le T hfin hL (by rw [exp_log (by positivity)]; field_simp; exact le_rfl)
  linarith

/-- **Converse from divergence.** If every rate-`r` message leaves divergence at most `n G`, then
no exponent above `G` is achievable, even with randomized tests. -/
theorem le_of_randAchievable {P Q : Measure (X × Y)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {r G E : ℝ} (hG : 0 ≤ G)
    (hkl : ∀ (n M : ℕ) (T : RandTest X Y n M), (M : ℝ) ≤ exp (n * r) →
      klDiv (degrade T.enc (blockLaw P n)) (degrade T.enc (blockLaw Q n)) ≤
        ENNReal.ofReal (n * G))
    (hE : RandAchievable P Q r E) : E ≤ G := by
  by_contra hlt
  push_neg at hlt
  have hE0 : 0 < E := hG.trans_lt hlt
  let ε := min (1 / 2) ((E - G) / (2 * (1 + E)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε * (1 + E) ≤ (E - G) / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((E - G) / (2 * (1 + E))))
      (show 0 ≤ 1 + E by linarith)
    calc ε * (1 + E) ≤ (E - G) / (2 * (1 + E)) * (1 + E) := h
      _ = (E - G) / 2 := by have : (1 + E) ≠ 0 := by linarith
                            field_simp
  have hεE : 0 < E - ε := by nlinarith
  have hgap : (E - G) / 2 ≤ (1 - ε) * (E - ε) - G := by nlinarith [sq_nonneg ε]
  obtain ⟨N, hN⟩ := hE ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (log 2 / ((E - G) / 2))
  let n := max N n₀
  obtain ⟨M, T, hM, hp, hq⟩ := hN n (le_max_left _ _)
  let μ := degrade T.enc (blockLaw P n)
  let ν := degrade T.enc (blockLaw Q n)
  have hle := hkl n M T hM
  have hfin : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hKL : (klDiv μ ν).toReal ≤ n * G := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  let L : ℝ := n * (E - ε)
  have hL : 0 ≤ L := by positivity
  have h4 : exp L * T.accept Q ≤ 1 := by
    calc exp L * T.accept Q ≤ exp L * exp (-L) := mul_le_mul_of_nonneg_left hq (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have hdv := mul_accept_le T hfin hL h4
  have h5 := mul_le_mul_of_nonneg_left hp hL
  have h6 : (n : ℝ) * ((1 - ε) * (E - ε) - G) ≤ log 2 := by
    have : L * (1 - ε) = n * ((1 - ε) * (E - ε)) := by simp only [L]; ring
    linarith
  have hn : log 2 / ((E - G) / 2) < n := hn₀.trans_le (by exact_mod_cast le_max_right N n₀)
  rw [div_lt_iff₀ (by linarith)] at hn
  have h7 := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) n)
  linarith

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
