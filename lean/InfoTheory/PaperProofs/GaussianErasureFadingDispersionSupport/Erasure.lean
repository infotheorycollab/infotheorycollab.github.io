import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.SecondOrder
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Formula
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.ErasureEquivalence

/-! # The Gaussian erasure channel -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology
open InfoTheory.Problems.GaussianErasureChannelDispersion

/-- Law of an on-off gain that equals one with probability `p`. -/
noncomputable def onOff (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

lemma onOff_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (onOff p) := by
  constructor
  simp only [onOff, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma integrable_onOff (p : ℝ) (f : ℝ → ℝ) : Integrable f (onOff p) := by
  have h (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  exact ((h 1).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((h 0).smul_measure ENNReal.ofReal_ne_top)

lemma integral_onOff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ h, f h ∂onOff p = p * f 1 + (1 - p) * f 0 := by
  have h (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  rw [onOff, integral_add_measure ((h 1).smul_measure ENNReal.ofReal_ne_top)
    ((h 0).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith)]
  simp

lemma onOff_zero_lt {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) : onOff p {0} < 1 := by
  have := onOff_prob h0.le h1
  have e : onOff p {0} = ENNReal.ofReal (1 - p) := by
    simp [onOff]
  rw [e, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)

/-- Pairing a gain pattern with a noise vector. -/
def pairUp {n : ℕ} (h : Activity n) (z : Fin n → ℝ) : Fin n → ℝ × ℝ := fun i => (gain h i, z i)

lemma measurable_pairUp {n : ℕ} (h : Activity n) : Measurable (pairUp h) :=
  Measurable.of_eval fun i => measurable_const.prodMk (measurable_pi_apply i)

lemma useLaw_onOff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    useLaw (onOff p) s = ∑ b : Bool, ENNReal.ofReal (if b then p else 1 - p) *
      gaussianReal 0 1 (Prod.mk (if b then (1 : ℝ) else 0) ⁻¹' s) := by
  have := onOff_prob h0 h1
  rw [useLaw, Measure.prod_apply hs, onOff, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp

/-- The block law is a mixture over gain patterns. -/
lemma blockLaw_onOff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    blockLaw (onOff p) n = ∑ h : Activity n,
      ENNReal.ofReal (activityWeight p h) • (stdGaussN n).map (pairUp h) := by
  have := onOff_prob h0 h1
  unfold blockLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.finsetSum_apply]
  have e2 : ∏ i, useLaw (onOff p) (s i) = ∑ h : Activity n, ∏ i,
      (ENNReal.ofReal (if h i then p else 1 - p) *
        gaussianReal 0 1 (Prod.mk (if h i then (1 : ℝ) else 0) ⁻¹' s i)) := by
    simp_rw [useLaw_onOff h0 h1 (hs _)]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e2]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_pairUp h)
    (MeasurableSet.pi countable_univ fun i _ => hs i), Finset.prod_mul_distrib, activityWeight,
    ENNReal.ofReal_prod_of_nonneg fun i _ => by split_ifs <;> linarith]
  congr 1
  have e3 : pairUp h ⁻¹' Set.pi univ s =
      Set.pi univ fun i => Prod.mk (if h i then (1 : ℝ) else 0) ⁻¹' s i := by
    ext z; simp [pairUp, gain, Set.mem_pi]
  rw [e3, stdGaussN, Measure.pi_pi]

/-- Splitting a block of pairs into its gains and its outputs. -/
def zipUp {n : ℕ} (o : CoherentObservation n) : Fin n → ℝ × ℝ := fun i => (o.1 i, o.2 i)
def unzip {n : ℕ} (o : Fin n → ℝ × ℝ) : CoherentObservation n := (fun i => (o i).1, fun i => (o i).2)

lemma measurable_zipUp {n : ℕ} : Measurable (zipUp (n := n)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)
lemma measurable_unzip {n : ℕ} : Measurable (unzip (n := n)) :=
  (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))

lemma errorProb_onOff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n M : ℕ} (enc : Fin M → Fin n → ℝ)
    {dec : (Fin n → ℝ × ℝ) → Fin M} (hdec : Measurable dec) (m : Fin M) :
    errorProb (onOff p) enc dec m = ∑ h : Activity n, activityWeight p h *
      (stdGaussN n).real {z | dec (zipUp (coherentOutput (enc m) h z)) ≠ m} := by
  have hS : MeasurableSet {ω : Fin n → ℝ × ℝ | dec (received (enc m) ω) ≠ m} :=
    ((hdec.comp (measurable_received (enc m))) (measurableSet_singleton m)).compl
  have hw (h : Activity n) : 0 ≤ activityWeight p h :=
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have : IsProbabilityMeasure (stdGaussN n) := by unfold stdGaussN; infer_instance
  rw [errorProb, measureReal_def, blockLaw_onOff h0 h1, Measure.finsetSum_apply,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw h),
      Measure.map_apply (measurable_pairUp h) hS, measureReal_def]
    rfl
  · intro h _
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_pairUp h) hS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

lemma integral_errorIndicator {n M : ℕ} {dec : (Fin n → ℝ) → Fin M} (hdec : Measurable dec)
    (m : Fin M) :
    ∫ z, errorIndicator dec m z ∂stdGaussN n = (stdGaussN n).real {z | dec z ≠ m} := by
  have hS : MeasurableSet {z | dec z ≠ m} := (hdec (measurableSet_singleton m)).compl
  rw [← integral_indicator_one hS]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases h : dec z = m
  · have h' : z ∉ {z | dec z ≠ m} := fun hn => hn h
    simp only [errorIndicator, if_pos h, indicator_of_notMem h']
  · have h' : z ∈ {z | dec z ≠ m} := h
    simp only [errorIndicator, if_neg h, indicator_of_mem h', Pi.one_apply]

lemma measurable_coherent {n : ℕ} (x : Fin n → ℝ) (h : Activity n) :
    Measurable (coherentOutput x h) := by
  unfold coherentOutput; fun_prop

lemma averageError_coherent {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n M : ℕ}
    (enc : Fin M → Fin n → ℝ) {dec : (Fin n → ℝ × ℝ) → Fin M} (hdec : Measurable dec) :
    averageError p enc coherentOutput (dec ∘ zipUp) = avgError (onOff p) enc dec := by
  unfold averageError avgError
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [errorProb_onOff h0 h1 enc hdec]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact congrArg (activityWeight p h * ·) (integral_errorIndicator
    (hdec.comp (measurable_zipUp.comp (measurable_coherent (enc m) h))) m)

/-- Power rule attached to the Boolean flag of the erasure model. -/
def ruleOf (shell : Bool) : PowerRule := if shell then .exactly else .atMost

/-- **Side information about the erasures is free.**  A receiver that sees only
`Y = H (X + Z)` supports exactly the same code sizes as one that also sees `H`. -/
theorem erasure_iff_fading {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n M : ℕ} (P ε : ℝ) (shell : Bool) :
    IsAchievable (gecOut (n := n)) M p P ε shell ↔
      Achievable (onOff p) P ε (ruleOf shell) .average n M := by
  rw [achievable_erasure_iff_coherent]
  constructor
  · rintro ⟨hM, enc, dec, hdec, hpow, herr⟩
    refine ⟨enc, dec ∘ unzip, hdec.comp measurable_unzip, fun m => ?_, ?_⟩
    · have := hpow m
      cases shell <;> simpa [ruleOf, PowerRule.Holds] using this
    · show avgError (onOff p) enc (dec ∘ unzip) ≤ ε
      rw [← averageError_coherent h0 h1 enc (hdec.comp measurable_unzip)]
      exact herr
  · rintro ⟨enc, dec, hdec, hpow, herr⟩
    have hM : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h; exact (dec fun _ => 0).elim0
      · exact h
    refine ⟨hM, enc, dec ∘ zipUp, hdec.comp measurable_zipUp, fun m => ?_, ?_⟩
    · have := hpow m
      cases shell <;> simpa [ruleOf, PowerRule.Holds] using this
    · rw [averageError_coherent h0 h1 enc hdec]; exact herr

/-- Largest code size over the erasure channel `Y = H (X + Z)`, average error. -/
noncomputable def erasureMstar (p P ε : ℝ) (shell : Bool) (n : ℕ) : ℕ :=
  sSup {M | IsAchievable (gecOut (n := n)) M p P ε shell}

theorem erasureMstar_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P ε : ℝ) (shell : Bool) (n : ℕ) :
    erasureMstar p P ε shell n = Mstar (onOff p) P ε (ruleOf shell) .average n := by
  unfold erasureMstar Mstar
  congr 1
  ext M
  exact erasure_iff_fading h0 h1 P ε shell

/-- Dispersion of the Gaussian erasure channel with survival probability `p`. -/
noncomputable def erasureV (p P : ℝ) : ℝ :=
  p * (1 - p) / 4 * Real.log (1 + P) ^ 2 + p * P / (1 + P) - p ^ 2 * P ^ 2 / (2 * (1 + P) ^ 2)

lemma capacity_onOff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : ℝ) :
    capacity (onOff p) P = p / 2 * Real.log (1 + P) := by
  rw [capacity, integral_onOff h0 h1]
  simp [cfun]; ring

lemma dispersion_onOff {p P : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hP : 0 < P) :
    dispersion (onOff p) P = erasureV p P := by
  have h : (1 + P) ≠ 0 := by positivity
  rw [dispersion, disp, bbar, integral_onOff h0 h1, integral_onOff h0 h1, integral_onOff h0 h1]
  simp only [cfun, bfun, erasureV, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, Real.log_one, zero_div]
  field_simp
  ring

/-- **Theorem (Gaussian erasure channel, average error).**  Second- and third-order expansion for
the channel without gain information at the receiver. -/
theorem erasure_expansion {p P : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hP : 0 < P) {ε : ℝ} (e0 : 0 < ε)
    (e1 : ε < 1) (shell : Bool) :
    ∃ (K : ℝ) (N : ℕ), ∀ n, N ≤ n →
      |Real.log (erasureMstar p P ε shell n) - (n * (p / 2 * Real.log (1 + P)) +
        √(n * erasureV p P) * quantile ε + Real.log n / 2)| ≤ K := by
  have := onOff_prob h0.le h1
  have h := third_order hP (onOff_zero_lt h0 h1) (integrable_onOff p _) e0 e1
    (ruleOf shell) .average
  simpa only [capacity_onOff h0.le h1, dispersion_onOff h0.le h1 hP,
    erasureMstar_eq h0.le h1] using h

/-! ### Maximal error without gain information -/

/-- Error probability of message `m` over the erasure channel. -/
noncomputable def erasureError {n M : ℕ} (p : ℝ) (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ) → Fin M) (m : Fin M) : ℝ :=
  ∑ h : Activity n, activityWeight p h *
    ∫ z, errorIndicator (fun w => dec (gecOut (enc m) h w)) m z ∂stdGaussN n

lemma averageError_eq {n M : ℕ} (p : ℝ) (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M) :
    averageError p enc gecOut dec = (∑ m, erasureError p enc dec m) / M := rfl

/-- `M` messages can be sent over the erasure channel with maximal error at most `ε`. -/
def IsAchievableMax (p P ε : ℝ) (shell : Bool) (n M : ℕ) : Prop :=
  1 ≤ M ∧ ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M), Measurable dec ∧
    (∀ m, (ruleOf shell).Holds P (enc m)) ∧ ∀ m, erasureError p enc dec m ≤ ε

/-- Largest code size over the erasure channel `Y = H (X + Z)`, maximal error. -/
noncomputable def erasureMstarMax (p P ε : ℝ) (shell : Bool) (n : ℕ) : ℕ :=
  sSup {M | IsAchievableMax p P ε shell n M}

/-- Maximal error at most `ε` implies average error at most `ε`. -/
lemma IsAchievableMax.average {p P ε : ℝ} {shell : Bool} {n M : ℕ}
    (h : IsAchievableMax p P ε shell n M) : IsAchievable (gecOut (n := n)) M p P ε shell := by
  obtain ⟨hM, enc, dec, hd, hp, he⟩ := h
  refine ⟨hM, enc, dec, hd, fun m => ?_, ?_⟩
  · have := hp m
    cases shell <;> simpa [ruleOf, PowerRule.Holds] using this
  · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    rw [averageError_eq, div_le_iff₀ hMr]
    calc _ ≤ ∑ _m : Fin M, ε := Finset.sum_le_sum fun m _ => he m
      _ = _ := by simp; ring

lemma measurable_gec {n : ℕ} (x : Fin n → ℝ) (h : Activity n) : Measurable (gecOut x h) := by
  refine Measurable.of_eval fun i => ?_
  cases hi : h i <;> simp [gecOut, hi]
  fun_prop

lemma ae_active_ne_zero {n : ℕ} (x : Fin n → ℝ) : ∀ᵐ z ∂stdGaussN n, ∀ i, x i + z i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hnull : ∀ᵐ t ∂gaussianReal 0 1, t ≠ -x i := by
    rw [ae_iff]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  have heval := (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)).eventually hnull
  exact heval.mono fun t ht hz => ht (by change t i = -x i; linarith)

/-- **A blind decoder runs on the erasure output.**  Every message error is unchanged. -/
theorem erasure_of_blind {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n M : ℕ} (enc : Fin M → Fin n → ℝ)
    {dec : (Fin n → ℝ × ℝ) → Fin M} (hdec : Measurable dec) (hb : Blind dec) :
    ∃ d : (Fin n → ℝ) → Fin M, Measurable d ∧
      ∀ m, erasureError p enc d m = errorProb (onOff p) enc dec m := by
  let q : (Fin n → ℝ) → (Fin n → ℝ × ℝ) := fun y i => (if y i = 0 then 0 else 1, y i)
  have hq : Measurable q := by
    refine Measurable.of_eval fun i => ?_
    have h2 : Measurable fun y : Fin n → ℝ => y i := measurable_pi_apply i
    exact (Measurable.ite (h2 (measurableSet_singleton 0)) measurable_const
      measurable_const).prodMk h2
  refine ⟨fun y => dec (q y), hdec.comp hq, fun m => ?_⟩
  rw [errorProb_onOff h0 h1 enc hdec]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hI : ∫ z, errorIndicator (fun w => dec (q (gecOut (enc m) h w))) m z ∂stdGaussN n =
      (stdGaussN n).real {z | dec (q (gecOut (enc m) h z)) ≠ m} :=
    integral_errorIndicator ((hdec.comp hq).comp (measurable_gec (enc m) h)) m
  rw [hI]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [ae_active_ne_zero (enc m)] with z hz
  have e : dec (q (gecOut (enc m) h z)) = dec (zipUp (coherentOutput (enc m) h z)) := by
    refine hb _ _ fun i => ?_
    cases hi : h i <;> simp [q, zipUp, gecOut, coherentOutput, gain, hi, hz i]
  show dec (q (gecOut (enc m) h z)) ≠ m ↔ dec (zipUp (coherentOutput (enc m) h z)) ≠ m
  rw [e]

/-- **Theorem (Gaussian erasure channel, maximal error).**  The same expansion. -/
theorem erasure_expansion_maximal {p P : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hP : 0 < P) {ε : ℝ}
    (e0 : 0 < ε) (e1 : ε < 1) (shell : Bool) :
    ∃ (K : ℝ) (N : ℕ), ∀ n, N ≤ n →
      |Real.log (erasureMstarMax p P ε shell n) - (n * (p / 2 * Real.log (1 + P)) +
        √(n * erasureV p P) * quantile ε + Real.log n / 2)| ≤ K := by
  have := onOff_prob h0.le h1
  obtain ⟨K1, N1, hup⟩ := converse_third hP (onOff_zero_lt h0 h1) (integrable_onOff p _) e0 e1
  obtain ⟨K2, h⟩ := third_lower hP (onOff_zero_lt h0 h1) (integrable_onOff p _) e0 e1
    (ruleOf shell)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 h
  rw [capacity_onOff h0.le h1, dispersion_onOff h0.le h1 hP] at hup hN2
  refine ⟨max K1 K2, max N1 N2, fun n hn => ?_⟩
  obtain ⟨M, enc, dec, hM, hd, hb, hp, he, hl⟩ := hN2 n ((le_max_right _ _).trans hn)
  obtain ⟨d, hdm, hde⟩ := erasure_of_blind h0.le h1 enc hd hb
  have hach : IsAchievableMax p P ε shell n M :=
    ⟨hM, enc, d, hdm, hp, fun m => (hde m).trans_le (he m)⟩
  have hu (M' : ℕ) (h' : IsAchievableMax p P ε shell n M') := hup n ((le_max_left _ _).trans hn)
    _ _ M' h'.1 ((erasure_iff_fading h0.le h1 P ε shell).1 h'.average)
  set S := {M | IsAchievableMax p P ε shell n M} with hS
  have hbdd : BddAbove S := by
    refine ⟨⌈Real.exp (n * (p / 2 * Real.log (1 + P)) + √(n * erasureV p P) * quantile ε +
      Real.log n / 2 + K1)⌉₊, fun M' h' => ?_⟩
    have h2 := (Real.log_le_iff_le_exp (by exact_mod_cast h'.1 : (0 : ℝ) < M')).1 (hu M' h')
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have h3 := hu _ (Nat.sSup_mem ⟨M, hach⟩ hbdd)
  have h4 : Real.log M ≤ Real.log (sSup S : ℕ) :=
    Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast le_csSup hbdd hach)
  show |Real.log (sSup S : ℕ) - _| ≤ _
  rw [abs_le]
  constructor
  · linarith [le_max_right K1 K2]
  · linarith [le_max_left K1 K2]

/-- At erasure probability one half the dispersion exceeds the information variance of a symbol of
amplitude `√P` (see `erasure_flat`) by `P ^ 2 / (8 (1 + P) ^ 2)`. -/
theorem erasure_gap {P : ℝ} (hP : 0 < P) :
    erasureV (1 / 2) P - gecShellDispersion P = P ^ 2 / (8 * (1 + P) ^ 2) := by
  have h : (1 + P) ≠ 0 := by positivity
  unfold erasureV gecShellDispersion
  field_simp
  ring

/-- The value in the frozen statement is the information variance of a symbol of amplitude `√P`. -/
theorem erasure_flat {P : ℝ} (hP : 0 < P) :
    Var[fun o => idens P (cfun P) (√P) (receive (√P) o); useLaw (onOff (1 / 2))] =
      gecShellDispersion P := by
  have hh0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have := onOff_prob hh0 hh1
  have h : (1 + P) ≠ 0 := by positivity
  rw [flat_variance hP (integrable_onOff (1 / 2) _), dispersion_onOff hh0 hh1 hP,
    integral_onOff hh0 hh1, integral_onOff hh0 hh1]
  simp only [sfun, erasureV, gecShellDispersion]
  field_simp
  ring

lemma gecAvgError_eq {n M : ℕ} (hM : 1 ≤ M) (enc : Fin M → Fin n → ℝ)
    {dec : (Fin n → ℝ) → Fin M} (hdec : Measurable dec) :
    gecAvgError n M enc dec = averageError (1 / 2) enc gecOut dec := by
  have hM0 : M ≠ 0 := by omega
  rw [gecAvgError, if_neg hM0, averageError, one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hm : Measurable (gecOut (enc m) h) := by
    refine Measurable.of_eval fun i => ?_
    cases hi : h i <;> simp [gecOut, hi]
    fun_prop
  have hI : ∫ z, errorIndicator (fun w => dec (gecOut (enc m) h w)) m z ∂stdGaussN n =
      (stdGaussN n).real {z | dec (gecOut (enc m) h z) ≠ m} :=
    integral_errorIndicator (hdec.comp hm) m
  rw [hI, measureReal_def]
  congr 1
  have : activityWeight (1 / 2) h = ∏ _i : Fin n, (1 / 2 : ℝ) := by
    unfold activityWeight
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> norm_num
  rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp

lemma isGec_iff {n M : ℕ} (hM : 1 ≤ M) (P ε : ℝ) :
    IsGecCodeAchievable n M P ε ↔ IsAchievable (gecOut (n := n)) M (1 / 2) P ε false := by
  constructor
  · rintro ⟨enc, dec, hd, hp, he⟩
    exact ⟨hM, enc, dec, hd, by simpa using hp, by rwa [← gecAvgError_eq hM enc hd]⟩
  · rintro ⟨_, enc, dec, hd, hp, he⟩
    exact ⟨enc, dec, hd, by simpa using hp, by rwa [gecAvgError_eq hM enc hd]⟩

/-- The frozen logarithmic code size agrees with `log erasureMstar` once the sizes are bounded. -/
lemma gecLogMaxM_eq {P ε : ℝ} (hP : 0 < P) (e0 : 0 < ε) (e1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, gecLogMaxM n P ε = Real.log (Mstar (onOff (1 / 2)) P ε .atMost .average n) := by
  have hh0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have := onOff_prob hh0 hh1
  have hup := converse_second hP (onOff_zero_lt (by norm_num) hh1)
    (integrable_onOff (1 / 2) _) e0 e1 one_pos
  filter_upwards [hup] with n hu
  have hiff {M : ℕ} (hM : 1 ≤ M) : IsGecCodeAchievable n M P ε ↔
      Achievable (onOff (1 / 2)) P ε .atMost .average n M :=
    (isGec_iff hM P ε).trans (erasure_iff_fading hh0 hh1 P ε false)
  have hone : Achievable (onOff (1 / 2)) P ε .atMost .average n 1 := by
    refine ⟨fun _ _ => 0, fun _ => 0, measurable_const, fun m => ?_, ?_⟩
    · show ∑ i : Fin n, (0 : ℝ) ^ 2 ≤ n * P
      simp; positivity
    · show avgError (onOff (1 / 2)) _ _ ≤ ε
      have : ∀ m : Fin 1, errorProb (onOff (1 / 2)) (fun _ (_ : Fin n) => (0 : ℝ)) (fun _ => 0) m
          = 0 := fun m => by
        have hm : (0 : Fin 1) = m := Subsingleton.elim _ _
        simp [errorProb, hm]
      simp only [avgError, this]
      simpa using e0.le
  obtain ⟨m1, m2, _⟩ := Mstar_spec le_rfl hone (hu _ _)
  refine IsGreatest.csSup_eq ⟨⟨_, m1, (hiff m1).2 m2, rfl⟩, ?_⟩
  rintro _ ⟨M, hM, hach, rfl⟩
  have h3 := (Mstar_spec hM ((hiff hM).1 hach) (hu _ _)).2.2
  exact Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast h3)

lemma gaussQinv_eq {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) : gaussQinv ε = -quantile ε := by
  have h : Phi (-quantile ε) = 1 - ε := by rw [Phi_neg, Phi_quantile e0 e1]
  have e : stdNormalCDF = Phi := funext fun t => (Phi_eq t).symm
  have h2 : gaussQinv ε = quantile (1 - ε) := by rw [gaussQinv, e, quantile]
  rw [h2]; exact quantile_unique h

lemma quantile_neg {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1 / 2) : quantile ε < 0 := by
  by_contra h
  push Not at h
  have h1 := Phi_mono h
  rw [Phi_quantile e0 (by linarith)] at h1
  have h2 := Phi_neg 0
  rw [neg_zero] at h2
  linarith

/-- **Normalized backoff of the fair Gaussian erasure channel.** -/
theorem erasure_backoff {P ε : ℝ} (hP : 0 < P) (e0 : 0 < ε) (e1 : ε < 1 / 2) :
    Tendsto (fun n : ℕ => ((n : ℝ) * gecCapacity P - gecLogMaxM n P ε) /
      (√(n : ℝ) * gaussQinv ε)) atTop (𝓝 √(erasureV (1 / 2) P)) := by
  have hh0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have := onOff_prob hh0 hh1
  have hq := quantile_neg e0 e1
  have hQ := gaussQinv_eq e0 (by linarith : ε < 1)
  have h := (second_order hP (onOff_zero_lt (by norm_num) hh1) (integrable_onOff (1 / 2) _) e0
    (by linarith : ε < 1) .atMost .average).div_const (quantile ε)
  rw [dispersion_onOff hh0 hh1 hP, mul_div_cancel_right₀ _ hq.ne] at h
  refine h.congr' ?_
  filter_upwards [gecLogMaxM_eq hP e0 (by linarith : ε < 1)] with n hn
  have hC : capacity (onOff (1 / 2)) P = gecCapacity P := by
    rw [capacity_onOff hh0 hh1, gecCapacity]; ring
  rw [hn, hQ, hC, div_div, mul_neg, div_neg, ← neg_div, neg_sub]

/-- At survival probability one half, `erasureV` is the published dispersion `gecDispersion`. -/
lemma erasureV_half {P : ℝ} (hP : 0 < P) : erasureV (1 / 2) P = gecDispersion P := by
  have h := erasure_gap hP
  unfold gecDispersion
  unfold gecShellDispersion at h
  linarith

/-- The wording of the catalog statement that was in use before 2026-12-23 is false.  That
wording is written out here in full.  It took `gecShellDispersion`, the information variance of a
symbol of constant energy, as the dispersion.  This was an encoding error of the catalog and not a
claim of the literature; the current `Statement` uses the published value `gecDispersion`. -/
theorem erasure_statement_before_2026_12_23_false :
    ¬ ∀ P : ℝ, 0 < P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ => ((n : ℝ) * gecCapacity P - gecLogMaxM n P ε) /
        (√(n : ℝ) * gaussQinv ε)) atTop (𝓝 √(gecShellDispersion P)) := by
  intro h
  have h1 := h 1 one_pos (1 / 4) (by norm_num) (by norm_num)
  have h2 := erasure_backoff (P := 1) (ε := 1 / 4) one_pos (by norm_num) (by norm_num)
  have h3 := tendsto_nhds_unique h1 h2
  have h4 := erasure_gap (P := 1) one_pos
  have h5 : 0 ≤ gecShellDispersion 1 := by unfold gecShellDispersion; positivity
  have h6 : gecShellDispersion 1 < erasureV (1 / 2) 1 := by
    have : (0 : ℝ) < 1 ^ 2 / (8 * (1 + 1) ^ 2) := by norm_num
    linarith
  exact absurd h3 (Real.sqrt_lt_sqrt h5 h6).ne

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
