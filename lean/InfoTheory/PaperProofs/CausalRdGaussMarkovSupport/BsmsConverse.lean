import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.BsmsCurve

/-!
# Converse for the binary symmetric Markov source

Every (possibly randomized) causal coder, with any countable-range reproductions whose distortion
satisfies `d(0,y) + d(1,y) ≥ 1`, obeys `rate + λ · distortion ≥ γ` for every `(λ, γ)` lying below the
Lagrangians of all periodic reveal-and-hold coders.
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Mass of `{history = s, X_t = b}` where the history has length `n`. -/
noncomputable def mass (μ : Measure Ω) (X : ℕ → Ω → Bool) (Y : ℕ → Ω → 𝒴) (n t : ℕ) (b : Bool)
    (s : Fin n → 𝒴) : ℝ := μ.real (hist Y n ⁻¹' {s} ∩ X t ⁻¹' {b})

variable {X : ℕ → Ω → Bool} {Y : ℕ → Ω → 𝒴} {p lam gam : ℝ}

omit [IsProbabilityMeasure μ] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] in
lemma mass_nonneg (n t : ℕ) (b : Bool) (s : Fin n → 𝒴) : 0 ≤ mass μ X Y n t b s :=
  measureReal_nonneg

lemma bool_split (hX : ∀ t, Measurable (X t)) (t : ℕ) (E : Set Ω) :
    μ.real E = μ.real (E ∩ X t ⁻¹' {true}) + μ.real (E ∩ X t ⁻¹' {false}) := by
  have h := measureReal_inter_add_diff (μ := μ) (s := E) (hX t (measurableSet_singleton true))
  rw [← h]
  congr 2
  ext ω; simp

lemma mass_add (hX : ∀ t, Measurable (X t)) (n t : ℕ) (s : Fin n → 𝒴) :
    mass μ X Y n t true s + mass μ X Y n t false s = μ.real (hist Y n ⁻¹' {s}) :=
  (bool_split hX t _).symm

/-- One Markov step of the predictive masses. -/
lemma mass_step (hX : IsBSMS μ p X) (hY : ∀ t, Measurable (Y t)) (t : ℕ)
    (hind : IndepFun (fun ω => (X t ω, hist Y (t + 1) ω)) (fun ω => xor (X (t + 1) ω) (X t ω)) μ)
    (s : Fin (t + 1) → 𝒴) :
    mass μ X Y (t + 1) (t + 1) true s
      = mass μ X Y (t + 1) t true s * (1 - p) + mass μ X Y (t + 1) t false s * p := by
  have hs : MeasurableSet ({s} : Set (Fin (t + 1) → 𝒴)) := measurableSet_singleton s
  have hx : Measurable (fun ω => xor (X (t + 1) ω) (X t ω)) :=
    (measurable_of_finite (fun z : Bool × Bool => xor z.1 z.2)).comp
      ((hX.measurable (t + 1)).prodMk (hX.measurable t))
  have key : ∀ b c : Bool, μ.real ((hist Y (t + 1) ⁻¹' {s} ∩ X t ⁻¹' {b}) ∩
      (fun ω => xor (X (t + 1) ω) (X t ω)) ⁻¹' {c})
      = mass μ X Y (t + 1) t b s * μ.real ((fun ω => xor (X (t + 1) ω) (X t ω)) ⁻¹' {c}) := by
    intro b c
    have h := hind.measure_inter_preimage_eq_mul ({b} ×ˢ {s}) {c}
      ((measurableSet_singleton b).prod hs) (measurableSet_singleton c)
    have e : (fun ω => (X t ω, hist Y (t + 1) ω)) ⁻¹' ({b} ×ˢ {s})
        = hist Y (t + 1) ⁻¹' {s} ∩ X t ⁻¹' {b} := by ext ω; simp [and_comm]
    rw [e] at h
    unfold mass
    simp only [measureReal_def, h, ENNReal.toReal_mul]
  have hflip : μ.real ((fun ω => xor (X (t + 1) ω) (X t ω)) ⁻¹' {true}) = p := by
    rw [← hX.flip t]; congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    cases X (t + 1) ω <;> cases X t ω <;> simp
  have hstay : μ.real ((fun ω => xor (X (t + 1) ω) (X t ω)) ⁻¹' {false}) = 1 - p := by
    have h := probReal_add_probReal_compl (μ := μ) (hx (measurableSet_singleton true))
    rw [hflip] at h
    have e : ((fun ω => xor (X (t + 1) ω) (X t ω)) ⁻¹' {true})ᶜ
        = (fun ω => xor (X (t + 1) ω) (X t ω)) ⁻¹' {false} := by ext ω; simp
    rw [e] at h; linarith
  unfold mass at *
  rw [bool_split hX.measurable t (hist Y (t + 1) ⁻¹' {s} ∩ X (t + 1) ⁻¹' {true})]
  have k1 := key true false
  have k2 := key false true
  rw [hstay] at k1
  rw [hflip] at k2
  rw [← k1, ← k2]
  congr 2
  · ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    cases X (t + 1) ω <;> cases X t ω <;> simp
  · ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    cases X (t + 1) ω <;> cases X t ω <;> simp

/-- Potential: expected value function of the decoder's prediction of `X_t`. -/
noncomputable def pot (μ : Measure Ω) (X : ℕ → Ω → Bool) (Y : ℕ → Ω → 𝒴) (p lam gam : ℝ) (t : ℕ) :
    ℝ≥0∞ := ∑' s, ENNReal.ofReal ((mass μ X Y t t true s + mass μ X Y t t false s)
      * valJ p lam gam (mass μ X Y t t true s / (mass μ X Y t t true s + mass μ X Y t t false s)))

lemma ratio_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

lemma mul_min_ratio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * min (a / (a + b)) (1 - a / (a + b)) = min a b := by
  rcases eq_or_lt_of_le (show 0 ≤ a + b by positivity) with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2]
  · have e : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
    rw [e, mul_min_of_nonneg _ _ h.le, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']

/-- Per-symbol distortion lower bound. -/
lemma dist_ge (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) {d : Bool → 𝒴 → ℝ}
    (hd0 : ∀ x y, 0 ≤ d x y) (hd : ∀ y, 1 ≤ d false y + d true y) (t : ℕ) (s : Fin t → 𝒴) (k : 𝒴) :
    ENNReal.ofReal (min (mass μ X Y (t + 1) t true (Fin.snoc s k))
        (mass μ X Y (t + 1) t false (Fin.snoc s k)))
      ≤ ∫⁻ ω in hist Y t ⁻¹' {s} ∩ Y t ⁻¹' {k}, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ := by
  have hE : MeasurableSet (hist Y t ⁻¹' {s} ∩ Y t ⁻¹' {k}) :=
    ((measurable_hist hY t) (measurableSet_singleton s)).inter (hY t (measurableSet_singleton k))
  set E := hist Y t ⁻¹' {s} ∩ Y t ⁻¹' {k} with hEdef
  have hb : ∀ b : Bool, ENNReal.ofReal (d b k) * μ (E ∩ X t ⁻¹' {b})
      ≤ ∫⁻ ω in E ∩ X t ⁻¹' {b}, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ := by
    intro b
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (hE.inter (hX t (measurableSet_singleton b))) fun ω hω => ?_
    have h1 : X t ω = b := hω.2
    have h2 : Y t ω = k := hω.1.2
    rw [h1, h2]
  have hsplit := lintegral_inter_add_diff (μ := μ) (fun ω => ENNReal.ofReal (d (X t ω) (Y t ω))) E
    (hX t (measurableSet_singleton true))
  have hdiff : E \ X t ⁻¹' {true} = E ∩ X t ⁻¹' {false} := by ext ω; simp
  rw [hdiff] at hsplit
  rw [← hsplit]
  refine le_trans ?_ (add_le_add (hb true) (hb false))
  have hm : ∀ b, μ (E ∩ X t ⁻¹' {b}) = ENNReal.ofReal (mass μ X Y (t + 1) t b (Fin.snoc s k)) := by
    intro b
    unfold mass
    rw [hist_succ_preimage, ofReal_measureReal]
  rw [hm, hm, ← ENNReal.ofReal_mul (hd0 _ _), ← ENNReal.ofReal_mul (hd0 _ _),
    ← ENNReal.ofReal_add (mul_nonneg (hd0 _ _) (mass_nonneg _ _ _ _))
      (mul_nonneg (hd0 _ _) (mass_nonneg _ _ _ _))]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := mass μ X Y (t + 1) t true (Fin.snoc s k)
  set b := mass μ X Y (t + 1) t false (Fin.snoc s k)
  have h1 : 0 ≤ min a b := le_min (mass_nonneg _ _ _ _) (mass_nonneg _ _ _ _)
  have h2 := mul_le_mul_of_nonneg_left (min_le_left a b) (hd0 true k)
  have h3 := mul_le_mul_of_nonneg_left (min_le_right a b) (hd0 false k)
  nlinarith [hd k]

/-- **One-step converse inequality.** -/
theorem bsms_step (hX : IsBSMS μ p X) (hY : ∀ t, Measurable (Y t))
    (hYc : ∀ t, (Set.range (Y t)).Countable) (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam)
    (hg : 0 ≤ gam) (h : SubLagrangian p lam gam) (t : ℕ)
    (hind : IndepFun (fun ω => (X t ω, hist Y (t + 1) ω)) (fun ω => xor (X (t + 1) ω) (X t ω)) μ)
    {d : Bool → 𝒴 → ℝ} (hd0 : ∀ x y, 0 ≤ d x y) (hd : ∀ y, 1 ≤ d false y + d true y) :
    discEntropy μ (hist Y t) + pot μ X Y p lam gam t + ENNReal.ofReal gam
      ≤ discEntropy μ (hist Y (t + 1))
        + ENNReal.ofReal lam * ∫⁻ ω, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ
        + pot μ X Y p lam gam (t + 1) := by
  classical
  have hXm := hX.measurable
  -- notation
  set a : (Fin t → 𝒴) → ℝ := mass μ X Y t t true with ha
  set b : (Fin t → 𝒴) → ℝ := mass μ X Y t t false with hb
  set a' : (Fin t → 𝒴) → 𝒴 → ℝ := fun s k => mass μ X Y (t + 1) t true (Fin.snoc s k) with ha'
  set b' : (Fin t → 𝒴) → 𝒴 → ℝ := fun s k => mass μ X Y (t + 1) t false (Fin.snoc s k) with hb'
  have na : ∀ s, 0 ≤ a s := fun s => mass_nonneg _ _ _ _
  have nb : ∀ s, 0 ≤ b s := fun s => mass_nonneg _ _ _ _
  have na' : ∀ s k, 0 ≤ a' s k := fun s k => mass_nonneg _ _ _ _
  have nb' : ∀ s k, 0 ≤ b' s k := fun s k => mass_nonneg _ _ _ _
  have hsumb : ∀ (c : Bool) (s : Fin t → 𝒴),
      HasSum (fun k => mass μ X Y (t + 1) t c (Fin.snoc s k)) (mass μ X Y t t c s) := by
    intro c s
    have h1 := hasSum_measureReal_inter (μ := μ) (hY t) (hYc t) (hist Y t ⁻¹' {s} ∩ X t ⁻¹' {c})
      (((measurable_hist hY t) (measurableSet_singleton s)).inter
        (hXm t (measurableSet_singleton c)))
    have e : (fun k => mass μ X Y (t + 1) t c (Fin.snoc s k))
        = fun k => μ.real ((hist Y t ⁻¹' {s} ∩ X t ⁻¹' {c}) ∩ Y t ⁻¹' {k}) := by
      funext k
      unfold mass
      rw [hist_succ_preimage]
      congr 1; ext ω; simp only [Set.mem_inter_iff]; tauto
    rw [e]; exact h1
  have hsa : ∀ s, HasSum (a' s) (a s) := hsumb true
  have hsb : ∀ s, HasSum (b' s) (b s) := hsumb false
  have hab : ∀ s, a s + b s = μ.real (hist Y t ⁻¹' {s}) := fun s => mass_add hXm t t s
  have hm : ∀ s k, a' s k + b' s k = μ.real (hist Y t ⁻¹' {s} ∩ Y t ⁻¹' {k}) := by
    intro s k
    rw [← hist_succ_preimage]
    exact mass_add hXm (t + 1) t _
  set F : (Fin t → 𝒴) → 𝒴 → ℝ := fun s k => negMulLog (a' s k + b' s k)
    + (a' s k + b' s k) * postW p lam gam (a' s k / (a' s k + b' s k)) with hF
  have hm0 : ∀ s k, 0 ≤ a' s k + b' s k := fun s k => add_nonneg (na' s k) (nb' s k)
  have hm1 : ∀ s k, a' s k + b' s k ≤ 1 := fun s k => by rw [hm]; exact measureReal_le_one
  have hent : ∀ s k, 0 ≤ negMulLog (a' s k + b' s k) := fun s k =>
    negMulLog_nonneg (hm0 s k) (hm1 s k)
  have hF0 : ∀ s k, 0 ≤ F s k := fun s k => add_nonneg (hent s k)
    (mul_nonneg (hm0 s k) (postW_nonneg hp hp2 hl h (ratio_mem (na' s k) (nb' s k))))
  have h10 : postW p lam gam 1 = postW p lam gam 0 := by
    have := postW_symm (p := p) (lam := lam) (gam := gam) 0
    simpa using this
  -- determinism lemma for every history
  have hdet : ∀ s, ENNReal.ofReal (negMulLog (a s + b s) + (a s + b s)
      * valJ p lam gam (a s / (a s + b s))) ≤ ∑' k, ENNReal.ofReal (F s k) := by
    intro s
    by_cases h00 : a s = 0 ∧ b s = 0
    · simp [h00.1, h00.2]
    have za : a s = 0 → ∀ k, a' s k = 0 := by
      intro h0
      have := hsa s
      rw [h0, hasSum_zero_iff_of_nonneg (na' s)] at this
      exact fun k => congrFun this k
    have zb : b s = 0 → ∀ k, b' s k = 0 := by
      intro h0
      have := hsb s
      rw [h0, hasSum_zero_iff_of_nonneg (nb' s)] at this
      exact fun k => congrFun this k
    have ua : a s ≠ 0 → HasSum (fun k => a' s k / a s) 1 := by
      intro h0
      have := (hsa s).div_const (a s)
      rwa [div_self h0] at this
    have ub : b s ≠ 0 → HasSum (fun k => b' s k / b s) 1 := by
      intro h0
      have := (hsb s).div_const (b s)
      rwa [div_self h0] at this
    have hr := ratio_mem (na s) (nb s)
    have hc1 := mul_le_mul_of_nonneg_left (valJ_le_reveal hp hp2 hl h hr)
      (add_nonneg (na s) (nb s))
    have hc2 := mul_le_mul_of_nonneg_left (valJ_le_postW hp hp2 hl h hr)
      (add_nonneg (na s) (nb s))
    by_cases ha0 : a s = 0
    · have hb0 : b s ≠ 0 := fun h => h00 ⟨ha0, h⟩
      refine splitting_ge (postW_concave hp hp2 hl h) h10 (na s) (nb s)
        (u := fun k => b' s k / b s) (v := fun k => b' s k / b s)
        (fun k => div_nonneg (nb' s k) (nb s)) (fun k => div_nonneg (nb' s k) (nb s))
        (ub hb0) (ub hb0) hc1 hc2 (hF0 s) (fun k => le_of_eq ?_)
      simp only [hF, ha0, mul_zero, za ha0 k, div_mul_cancel₀ _ hb0]
    · by_cases hb0 : b s = 0
      · refine splitting_ge (postW_concave hp hp2 hl h) h10 (na s) (nb s)
          (u := fun k => a' s k / a s) (v := fun k => a' s k / a s)
          (fun k => div_nonneg (na' s k) (na s)) (fun k => div_nonneg (na' s k) (na s))
          (ua ha0) (ua ha0) hc1 hc2 (hF0 s) (fun k => le_of_eq ?_)
        simp only [hF, hb0, mul_zero, zb hb0 k, div_mul_cancel₀ _ ha0]
      · refine splitting_ge (postW_concave hp hp2 hl h) h10 (na s) (nb s)
          (u := fun k => a' s k / a s) (v := fun k => b' s k / b s)
          (fun k => div_nonneg (na' s k) (na s)) (fun k => div_nonneg (nb' s k) (nb s))
          (ua ha0) (ub hb0) hc1 hc2 (hF0 s) (fun k => le_of_eq ?_)
        simp only [hF, div_mul_cancel₀ _ ha0, div_mul_cancel₀ _ hb0]
  -- cost identity for every symbol
  set P : (Fin t → 𝒴) → 𝒴 → ℝ≥0∞ := fun s k => ENNReal.ofReal
    ((mass μ X Y (t + 1) (t + 1) true (Fin.snoc s k)
        + mass μ X Y (t + 1) (t + 1) false (Fin.snoc s k))
      * valJ p lam gam (mass μ X Y (t + 1) (t + 1) true (Fin.snoc s k)
        / (mass μ X Y (t + 1) (t + 1) true (Fin.snoc s k)
          + mass μ X Y (t + 1) (t + 1) false (Fin.snoc s k)))) with hP
  have hid : ∀ s k, ENNReal.ofReal (F s k) + ENNReal.ofReal (gam * (a' s k + b' s k))
      = ENNReal.ofReal (negMulLog (a' s k + b' s k)) + ENNReal.ofReal (lam * min (a' s k) (b' s k))
        + P s k := by
    intro s k
    have hA : mass μ X Y (t + 1) (t + 1) true (Fin.snoc s k) = a' s k * (1 - p) + b' s k * p :=
      mass_step hX hY t hind _
    have hAB : mass μ X Y (t + 1) (t + 1) true (Fin.snoc s k)
        + mass μ X Y (t + 1) (t + 1) false (Fin.snoc s k) = a' s k + b' s k := by
      rw [mass_add hXm, ← mass_add hXm (t + 1) t]
    have hmin : 0 ≤ min (a' s k) (b' s k) := le_min (na' s k) (nb' s k)
    have hr := ratio_mem (na' s k) (nb' s k)
    have hJ := valJ_nonneg hp hp2 hl h (step_mem hp hp2 hr)
    have hPeq : P s k = ENNReal.ofReal ((a' s k + b' s k) * valJ p lam gam
        (a' s k / (a' s k + b' s k) * (1 - p) + (1 - a' s k / (a' s k + b' s k)) * p)) := by
      simp only [hP]
      rw [hAB, hA]
      rcases eq_or_lt_of_le (hm0 s k) with h0 | h0
      · rw [← h0]; simp
      · congr 4
        field_simp; ring
    rw [hPeq, ← ENNReal.ofReal_add (hF0 s k) (mul_nonneg hg (hm0 s k)),
      ← ENNReal.ofReal_add (hent s k) (mul_nonneg hl hmin),
      ← ENNReal.ofReal_add (add_nonneg (hent s k) (mul_nonneg hl hmin)) (mul_nonneg (hm0 s k) hJ)]
    congr 1
    rw [← mul_min_ratio (na' s k) (nb' s k)]
    simp only [hF, postW]
    ring
  -- assemble
  have hL : discEntropy μ (hist Y t) + pot μ X Y p lam gam t
      ≤ ∑' s, ∑' k, ENNReal.ofReal (F s k) := by
    unfold discEntropy pot
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun s => ?_
    refine le_trans (le_of_eq ?_) (hdet s)
    rw [← hab s, ← ENNReal.ofReal_add]
    · rw [hab]; exact negMulLog_nonneg_of_prob _
    · exact mul_nonneg (add_nonneg (na s) (nb s))
        (valJ_nonneg hp hp2 hl h (ratio_mem (na s) (nb s)))
  have hG : ENNReal.ofReal gam = ∑' s, ∑' k, ENNReal.ofReal (gam * (a' s k + b' s k)) := by
    have h1 := tsum_measure_inter_preimage (μ := μ) (measurable_hist hY (t + 1))
      (countable_range_hist hYc (t + 1)) Set.univ MeasurableSet.univ
    rw [tsum_hist_succ, measure_univ] at h1
    have h2 : ∀ s k, ENNReal.ofReal (gam * (a' s k + b' s k))
        = ENNReal.ofReal gam * μ (Set.univ ∩ hist Y (t + 1) ⁻¹' {Fin.snoc s k}) := by
      intro s k
      rw [ENNReal.ofReal_mul hg, hm, ofReal_measureReal, Set.univ_inter, hist_succ_preimage]
    simp_rw [h2, ENNReal.tsum_mul_left]
    rw [h1, mul_one]
  have hD : ∑' s, ∑' k, ENNReal.ofReal (lam * min (a' s k) (b' s k))
      ≤ ENNReal.ofReal lam * ∫⁻ ω, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ := by
    have h1 := tsum_measure_inter_preimage
      (μ := μ.withDensity fun ω => ENNReal.ofReal (d (X t ω) (Y t ω))) (measurable_hist hY (t + 1))
      (countable_range_hist hYc (t + 1)) Set.univ MeasurableSet.univ
    rw [tsum_hist_succ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [← h1]
    simp_rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun s => ENNReal.tsum_le_tsum fun k => ?_
    rw [ENNReal.ofReal_mul hl, Set.univ_inter,
      withDensity_apply _ ((measurable_hist hY (t + 1)) (measurableSet_singleton _)),
      hist_succ_preimage]
    gcongr
    exact dist_ge hXm hY hd0 hd t s k
  have hR : discEntropy μ (hist Y (t + 1)) = ∑' s, ∑' k, ENNReal.ofReal (negMulLog (a' s k + b' s k)) := by
    rw [discEntropy_hist_succ]
    simp_rw [hm]
  have hQ : pot μ X Y p lam gam (t + 1) = ∑' s, ∑' k, P s k := by
    unfold pot
    rw [tsum_hist_succ]
  calc discEntropy μ (hist Y t) + pot μ X Y p lam gam t + ENNReal.ofReal gam
      ≤ ∑' s, ∑' k, ENNReal.ofReal (F s k)
        + ∑' s, ∑' k, ENNReal.ofReal (gam * (a' s k + b' s k)) := by rw [← hG]; gcongr
    _ = ∑' s, ∑' k, ENNReal.ofReal (negMulLog (a' s k + b' s k))
        + ∑' s, ∑' k, ENNReal.ofReal (lam * min (a' s k) (b' s k)) + ∑' s, ∑' k, P s k := by
        simp_rw [← ENNReal.tsum_add, hid]
    _ ≤ _ := by rw [hR, hQ]; gcongr

/-- **Telescoped converse.** -/
theorem bsms_telescope (hX : IsBSMS μ p X) (hY : ∀ t, Measurable (Y t))
    (hYc : ∀ t, (Set.range (Y t)).Countable) (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam)
    (hg : 0 ≤ gam) (h : SubLagrangian p lam gam)
    (hind : ∀ t, IndepFun (fun ω => (X t ω, hist Y (t + 1) ω))
      (fun ω => xor (X (t + 1) ω) (X t ω)) μ)
    {d : Bool → 𝒴 → ℝ} (hd0 : ∀ x y, 0 ≤ d x y) (hd : ∀ y, 1 ≤ d false y + d true y) (n : ℕ) :
    n * ENNReal.ofReal gam ≤ discEntropy μ (hist Y n) + ENNReal.ofReal lam *
        ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ
      + pot μ X Y p lam gam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := bsms_step hX hY hYc hp hp2 hl hg h n (hind n) hd0 hd
    rw [Finset.sum_range_succ, mul_add]
    set S := ENNReal.ofReal lam * ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ
    push_cast
    calc ((n : ℝ≥0∞) + 1) * ENNReal.ofReal gam = n * ENNReal.ofReal gam + ENNReal.ofReal gam := by ring
      _ ≤ discEntropy μ (hist Y n) + S + pot μ X Y p lam gam n + ENNReal.ofReal gam := by gcongr
      _ = (discEntropy μ (hist Y n) + pot μ X Y p lam gam n + ENNReal.ofReal gam) + S := by ring
      _ ≤ _ := by
        refine (add_le_add_left h1 S).trans (le_of_eq ?_)
        ring

/-- The potential is bounded by `ln 2`. -/
lemma pot_le (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hYc : ∀ t, (Set.range (Y t)).Countable) (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam)
    (h : SubLagrangian p lam gam) (t : ℕ) : pot μ X Y p lam gam t ≤ ENNReal.ofReal (log 2) := by
  have h1 := tsum_measure_inter_preimage (μ := μ) (measurable_hist hY t)
    (countable_range_hist hYc t) Set.univ MeasurableSet.univ
  rw [measure_univ] at h1
  calc pot μ X Y p lam gam t
      ≤ ∑' s, ENNReal.ofReal (log 2) * μ (Set.univ ∩ hist Y t ⁻¹' {s}) := by
        refine ENNReal.tsum_le_tsum fun s => ?_
        rw [Set.univ_inter, ← ofReal_measureReal, ← ENNReal.ofReal_mul (log_nonneg one_le_two),
          ← mass_add hX t t s, mul_comm (log 2)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
          (add_nonneg (mass_nonneg _ _ _ _) (mass_nonneg _ _ _ _)))
        exact (valJ_le_entropy hp hp2 hl h (ratio_mem (mass_nonneg _ _ _ _)
          (mass_nonneg _ _ _ _))).trans binEntropy_le_log_two
    _ = ENNReal.ofReal (log 2) := by rw [ENNReal.tsum_mul_left, h1, mul_one]

/-- **Lagrangian converse**: rate (nats) plus `λ` times distortion is at least `γ`. -/
theorem bsms_lagrangian (hX : IsBSMS μ p X) (hY : ∀ t, Measurable (Y t))
    (hYc : ∀ t, (Set.range (Y t)).Countable) (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hl : 0 ≤ lam)
    (hg : 0 ≤ gam) (h : SubLagrangian p lam gam)
    (hind : ∀ t, IndepFun (fun ω => (X t ω, hist Y (t + 1) ω))
      (fun ω => xor (X (t + 1) ω) (X t ω)) μ)
    {d : Bool → 𝒴 → ℝ} (hd0 : ∀ x y, 0 ≤ d x y) (hd : ∀ y, 1 ≤ d false y + d true y) :
    ENNReal.ofReal gam ≤ rateNats μ Y + ENNReal.ofReal lam * avgDist μ d X Y := by
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (log 2) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
      (Or.inr (ENNReal.ofReal_ne_top (r := log 2)))
    simpa using this
  have hn : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal gam ≤ discEntropy μ (hist Y n) / n
      + ENNReal.ofReal lam * ((∑ t ∈ Finset.range n,
        ∫⁻ ω, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ) / n) + ENNReal.ofReal (log 2) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h1 := (bsms_telescope hX hY hYc hp hp2 hl hg h hind hd0 hd n).trans
      (add_le_add_right (pot_le hX.measurable hY hYc hp hp2 hl h n) _)
    have h2 := ENNReal.div_le_div_right h1 (n : ℝ≥0∞)
    rw [mul_comm, ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top n)] at h2
    refine h2.trans (le_of_eq ?_)
    simp only [div_eq_mul_inv]; ring
  have h3 : ENNReal.ofReal gam ≤ limsup (fun n : ℕ => discEntropy μ (hist Y n) / n
      + ENNReal.ofReal lam * ((∑ t ∈ Finset.range n,
        ∫⁻ ω, ENNReal.ofReal (d (X t ω) (Y t ω)) ∂μ) / n) + ENNReal.ofReal (log 2) / n) atTop := by
    refine le_trans (le_of_eq ?_) (limsup_le_limsup hn)
    simp
  refine h3.trans ((limsup_add_le_nat _ _).trans ?_)
  rw [hzero.limsup_eq, add_zero]
  refine (limsup_add_le_nat _ _).trans ?_
  rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  rfl

end InfoTheory.PaperProofs.CausalRdGaussMarkov
