import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The coherent scalar fading channel, its codes, and the change of measure

One channel use has a gain `H` with law `μH` and an independent standard Gaussian noise `Z`.
The receiver observes the pairs `(H i, H i * x i + Z i)`.  There is no peak-power limit anywhere.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Joint law of the gain and the noise in one channel use. -/
noncomputable def useLaw (μH : Measure ℝ) : Measure (ℝ × ℝ) := μH.prod (gaussianReal 0 1)

/-- Law of `n` independent gain-noise pairs. -/
noncomputable def blockLaw (μH : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => useLaw μH

/-- One received symbol: the gain together with the noisy scaled input. -/
def receive (x : ℝ) (o : ℝ × ℝ) : ℝ × ℝ := (o.1, o.1 * x + o.2)

/-- The received block. -/
def received {n : ℕ} (x : Fin n → ℝ) (ω : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun i => receive (x i) (ω i)

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

instance : IsProbabilityMeasure (useLaw μH) := by unfold useLaw; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (blockLaw μH n) := by unfold blockLaw; infer_instance

lemma measurable_receive (x : ℝ) : Measurable (receive x) := by unfold receive; fun_prop

lemma measurable_received {n : ℕ} (x : Fin n → ℝ) : Measurable (received x) :=
  Measurable.of_eval fun i => (measurable_receive (x i)).comp (measurable_pi_apply i)

/-- Probability that the message `m` is decoded incorrectly. -/
noncomputable def errorProb (μH : Measure ℝ) {n M : ℕ} (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ × ℝ) → Fin M) (m : Fin M) : ℝ :=
  (blockLaw μH n).real {ω | dec (received (enc m) ω) ≠ m}

/-- Average error probability over equiprobable messages. -/
noncomputable def avgError (μH : Measure ℝ) {n M : ℕ} (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ × ℝ) → Fin M) : ℝ :=
  (∑ m, errorProb μH enc dec m) / M

/-- Likelihood ratio of the output at input `x` against the output at input zero. -/
noncomputable def lr (x : ℝ) (o : ℝ × ℝ) : ℝ := Real.exp (o.1 * x * o.2 - (o.1 * x) ^ 2 / 2)

lemma measurable_lr (x : ℝ) : Measurable (lr x) := by unfold lr; fun_prop

lemma gaussian_shift (m : ℝ) :
    (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (Real.exp (m * y - m ^ 2 / 2)))
      = gaussianReal m 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext y
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

lemma useLaw_map (x : ℝ) :
    (useLaw μH).map (receive x) = (useLaw μH).withDensity (fun o => ENNReal.ofReal (lr x o)) := by
  ext s hs
  rw [Measure.map_apply (measurable_receive x) hs, withDensity_apply _ hs, useLaw,
    Measure.prod_apply ((measurable_receive x) hs), ← lintegral_indicator hs,
    lintegral_prod _ (((measurable_lr x).ennreal_ofReal.indicator hs).aemeasurable)]
  refine lintegral_congr fun h => ?_
  have hs' : MeasurableSet (Prod.mk h ⁻¹' s) := measurable_prodMk_left hs
  have e1 : (gaussianReal 0 1) (Prod.mk h ⁻¹' (receive x ⁻¹' s)) =
      (gaussianReal (h * x) 1) (Prod.mk h ⁻¹' s) := by
    have := gaussianReal_map_const_add (μ := 0) (v := 1) (h * x)
    rw [zero_add] at this
    rw [← this, Measure.map_apply (by fun_prop) hs']
    rfl
  rw [e1, ← gaussian_shift (h * x), withDensity_apply _ hs', ← lintegral_indicator hs']
  rfl

section Pi
variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

theorem lintegral_pi_prod {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂(μ i) := by
  have h1 : iIndepFun (fun i (x : ∀ i, α i) => f i (x i)) (Measure.pi μ) :=
    iIndepFun_pi fun i => (hf i).aemeasurable
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ∀ i, α i) => f i (x i)) h1 fun i => (hf i).comp (measurable_pi_apply i)
  rw [h2]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

theorem pi_withDensity {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : ∀ x : ∀ i, α i, (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x =
      ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [this]
  rw [lintegral_pi_prod fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

end Pi

/-- The received block has density `∏ lr` against the zero-input block. -/
lemma blockLaw_map {n : ℕ} (x : Fin n → ℝ) :
    (blockLaw μH n).map (received x) =
      (blockLaw μH n).withDensity (fun o => ∏ i, ENNReal.ofReal (lr (x i) (o i))) := by
  have hprob (i : Fin n) : IsProbabilityMeasure ((useLaw μH).map (receive (x i))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_receive _).aemeasurable).2 inferInstance
  have hprob' (i : Fin n) : IsProbabilityMeasure
      ((useLaw μH).withDensity (fun o => ENNReal.ofReal (lr (x i) o))) := by
    rw [← useLaw_map]; exact hprob i
  rw [blockLaw, ← pi_withDensity (μ := fun _ : Fin n => useLaw μH)
    (f := fun i o => ENNReal.ofReal (lr (x i) o)) fun i => (measurable_lr (x i)).ennreal_ofReal]
  simp_rw [← useLaw_map]
  exact Measure.pi_map_pi (μ := fun _ : Fin n => useLaw μH) (f := fun i => receive (x i))
    fun i => (measurable_receive _).aemeasurable

/-- Change of measure: probability of a received event as an integral at zero input. -/
lemma blockLaw_received {n : ℕ} (x : Fin n → ℝ) {A : Set (Fin n → ℝ × ℝ)} (hA : MeasurableSet A) :
    (blockLaw μH n) {ω | received x ω ∈ A} =
      ∫⁻ o in A, ∏ i, ENNReal.ofReal (lr (x i) (o i)) ∂blockLaw μH n := by
  rw [← withDensity_apply _ hA, ← blockLaw_map, Measure.map_apply (measurable_received x) hA]
  rfl

/-- **Finite-code likelihood converse with several product references.**  Every message may be
compared with its own member of a finite family of codeword-independent sub-probability product
references `r k`. -/
theorem code_converse {n M : ℕ} {κ : Type*} [Fintype κ] {r : κ → ℝ × ℝ → ℝ≥0∞}
    (hr : ∀ k, Measurable (r k)) (hr1 : ∀ k, ∫⁻ o, r k o ∂useLaw μH ≤ 1)
    (enc : Fin M → Fin n → ℝ) {dec : (Fin n → ℝ × ℝ) → Fin M} (hdec : Measurable dec)
    (k : Fin M → κ) {U : Fin M → (Fin n → ℝ × ℝ) → ℝ} (hU : ∀ m, Measurable (U m))
    (hdom : ∀ m o, ∏ i, ENNReal.ofReal (lr (enc m i) (o i)) ≤
      ENNReal.ofReal (Real.exp (U m o)) * ∏ i, r (k m) (o i))
    {a ε δ : ℝ}
    (hlow : ∀ m, ε + δ ≤ (blockLaw μH n).real {ω | U m (received (enc m) ω) ≤ a})
    (herr : avgError μH enc dec ≤ ε) :
    M * δ ≤ Fintype.card κ * Real.exp a := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  set P := blockLaw μH n
  let D : Fin M → Set (Fin n → ℝ × ℝ) := fun m => {o | dec o = m}
  have hD (m) : MeasurableSet (D m) := hdec (measurableSet_singleton m)
  let R : κ → (Fin n → ℝ × ℝ) → ℝ≥0∞ := fun k o => ∏ i, r k (o i)
  have hR (k) : Measurable (R k) :=
    Finset.measurable_fun_prod _ fun i _ => (hr k).comp (measurable_pi_apply i)
  have hRint (k) : ∫⁻ o, R k o ∂P ≤ 1 := by
    have := lintegral_pi_prod (μ := fun _ : Fin n => useLaw μH) (f := fun _ => r k) fun _ => hr k
    show ∫⁻ o, ∏ i, r k (o i) ∂Measure.pi _ ≤ 1
    rw [this]
    exact Finset.prod_le_one' fun i _ => hr1 k
  -- the hit part of each lower-tail event
  have hhit (m) : P {ω | received (enc m) ω ∈ D m ∩ {o | U m o ≤ a}} ≤
      ENNReal.ofReal (Real.exp a) * ∑ k, ∫⁻ o in D m, R k o ∂P := by
    have hA : MeasurableSet (D m ∩ {o | U m o ≤ a}) :=
      (hD m).inter (measurableSet_le (hU m) measurable_const)
    rw [blockLaw_received _ hA]
    calc _ ≤ ∫⁻ o in D m ∩ {o | U m o ≤ a}, ENNReal.ofReal (Real.exp a) * R (k m) o ∂P := by
          refine setLIntegral_mono ((hR _).const_mul _) fun o ho => (hdom m o).trans ?_
          gcongr
          exact ho.2
      _ ≤ ∫⁻ o in D m, ENNReal.ofReal (Real.exp a) * R (k m) o ∂P :=
          lintegral_mono_set inter_subset_left
      _ = ENNReal.ofReal (Real.exp a) * ∫⁻ o in D m, R (k m) o ∂P :=
          lintegral_const_mul _ (hR _)
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun k => ∫⁻ o in D m, R k o ∂P)
            (fun _ _ => zero_le) (Finset.mem_univ (k m))
  have hpart (k) : ∑ m, ∫⁻ o in D m, R k o ∂P ≤ 1 := by
    calc ∑ m, ∫⁻ o in D m, R k o ∂P = ∫⁻ o, ∑ m, (D m).indicator (R k) o ∂P := by
          rw [lintegral_finsetSum _ fun m _ => (hR k).indicator (hD m)]
          exact Finset.sum_congr rfl fun m _ => (lintegral_indicator (hD m) _).symm
      _ = ∫⁻ o, R k o ∂P := by
          refine lintegral_congr fun o => ?_
          rw [Finset.sum_eq_single (dec o)]
          · exact indicator_of_mem (show o ∈ D (dec o) from rfl) _
          · exact fun m _ hm => indicator_of_notMem (fun h => hm (show dec o = m from h).symm) _
          · simp
      _ ≤ 1 := hRint k
  have hsum : ∑ m, P {ω | received (enc m) ω ∈ D m ∩ {o | U m o ≤ a}} ≤
      ENNReal.ofReal (Fintype.card κ * Real.exp a) := by
    calc _ ≤ ∑ m, ENNReal.ofReal (Real.exp a) * ∑ k, ∫⁻ o in D m, R k o ∂P :=
          Finset.sum_le_sum fun m _ => hhit m
      _ = ENNReal.ofReal (Real.exp a) * ∑ k, ∑ m, ∫⁻ o in D m, R k o ∂P := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ENNReal.ofReal (Real.exp a) * ∑ _k : κ, 1 := by
          gcongr with k; exact hpart k
      _ = _ := by
          rw [mul_comm (Fintype.card κ : ℝ), ENNReal.ofReal_mul (Real.exp_pos a).le]
          simp
  have hsum' : ∑ m, P.real {ω | received (enc m) ω ∈ D m ∩ {o | U m o ≤ a}} ≤
      Fintype.card κ * Real.exp a := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun m _ => measure_ne_top _ _]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum
  have hsplit (m) : P.real {ω | U m (received (enc m) ω) ≤ a} ≤ errorProb μH enc dec m +
      P.real {ω | received (enc m) ω ∈ D m ∩ {o | U m o ≤ a}} := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases h : dec (received (enc m) ω) = m
    · exact Or.inr ⟨h, hω⟩
    · exact Or.inl h
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have herr' : ∑ m, errorProb μH enc dec m ≤ M * ε := by
    rw [avgError, div_le_iff₀ hMpos] at herr
    linarith
  have h1 : ∑ m : Fin M, (ε + δ) ≤ ∑ m, (errorProb μH enc dec m +
      P.real {ω | received (enc m) ω ∈ D m ∩ {o | U m o ≤ a}}) :=
    Finset.sum_le_sum fun m _ => (hlow m).trans (hsplit m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_add_distrib] at h1
  linarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
