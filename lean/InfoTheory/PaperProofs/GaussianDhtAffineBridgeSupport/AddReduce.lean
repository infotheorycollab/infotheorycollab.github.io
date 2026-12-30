import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddShare
import Mathlib.Probability.Moments.Variance

/-! # Reduction to equal marginals

If the alternative is multiplied by a function of `x` and a function of `y`, the exponent changes by
a constant at every positive rate. The encoder and the detector check the empirical means of the two
logarithms, and the encoder reports a failure with the least likely message. -/

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The weak law of large numbers, for the upper tail and with an explicit bound. -/
theorem upper_tail {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {g : Z → ℝ} (hg : MemLp g 2 μ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => μ).real {w | n * (∫ z, g z ∂μ + δ) < ∑ i, g (w i)} ≤
      Var[g; μ] / (n * δ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let S : (Fin n → Z) → ℝ := ∑ i, fun w => g (w i)
  have hi (i : Fin n) : MemLp (fun w : Fin n → Z => g (w i)) 2 (Measure.pi fun _ : Fin n => μ) :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hS : MemLp S 2 (Measure.pi fun _ : Fin n => μ) := memLp_finsetSum' _ fun i _ => hi i
  have hV : Var[S; Measure.pi fun _ : Fin n => μ] = n * Var[g; μ] := by
    have := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => g) fun _ => hg
    simpa using this
  have hE : ∫ w, S w ∂(Measure.pi fun _ : Fin n => μ) = n * ∫ z, g z ∂μ := by
    have h1 (i : Fin n) : ∫ w : Fin n → Z, g (w i) ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ z, g z ∂μ := by
      have h2 := (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
      have h3 := integral_map (μ := Measure.pi fun _ : Fin n => μ) (φ := fun w => w i) (f := g)
        (measurable_pi_apply i).aemeasurable (by
          have h4 : (Measure.pi fun _ : Fin n => μ).map (fun w => w i) = μ := h2
          rw [h4]; exact hg.aestronglyMeasurable)
      have h4 : (Measure.pi fun _ : Fin n => μ).map (fun w => w i) = μ := h2
      rw [h4] at h3
      exact h3.symm
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hi i).integrable (by norm_num)]
    simp [h1]
  have hc := meas_ge_le_variance_div_sq hS (mul_pos hn' hδ)
  rw [hE, hV] at hc
  have h0 : 0 ≤ n * Var[g; μ] / (n * δ) ^ 2 :=
    div_nonneg (mul_nonneg hn'.le (variance_nonneg _ _)) (sq_nonneg _)
  have h1 : (Measure.pi fun _ : Fin n => μ).real {w | n * (∫ z, g z ∂μ + δ) < ∑ i, g (w i)} ≤
      n * Var[g; μ] / (n * δ) ^ 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal h0]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono fun w hw => ?_).trans hc)
    have h2 : S w = ∑ i, g (w i) := by simp [S]
    change n * δ ≤ |S w - _|
    refine le_trans ?_ (le_abs_self _)
    have : n * (∫ z, g z ∂μ + δ) < ∑ i, g (w i) := hw
    rw [h2]; linarith
  refine h1.trans (le_of_eq ?_)
  field_simp

section Guard

variable {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {n M M' : ℕ}

open Classical in
/-- The encoder reports a failure with the message `m₀` when `x` is outside `A`. The detector
rejects this message, and it rejects when `y` is outside `B`. -/
def DetTest.guard (T : DetTest X Y n M) (h : M ≤ M') (m₀ : Fin M') (A : Set (Fin n → X))
    (B : Set (Fin n → Y)) : DetTest X Y n M' where
  enc x := if x ∈ A then Fin.castLE h (T.enc x) else m₀
  measurable_enc := measurable_of_finite _
  region := {q | q.1 ≠ m₀ ∧ q.2 ∈ B ∧ ∃ m, Fin.castLE h m = q.1 ∧ (m, q.2) ∈ T.region}
  measurableSet_region := (Set.toFinite _).measurableSet

theorem DetTest.mem_guard (T : DetTest X Y n M) (h : M ≤ M') (m₀ : Fin M') (A : Set (Fin n → X))
    (B : Set (Fin n → Y)) (w : Fin n → X × Y) : w ∈ (T.guard h m₀ A B).accSet ↔
      (fun i => (w i).1) ∈ A ∧ Fin.castLE h (T.enc fun i => (w i).1) ≠ m₀ ∧
        (fun i => (w i).2) ∈ B ∧ w ∈ T.accSet := by
  by_cases hA : (fun i => (w i).1) ∈ A
  · simp only [DetTest.accSet, DetTest.guard, Set.mem_setOf_eq, hA, if_true, true_and]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun hw => ⟨_, rfl, hw⟩⟩
    rintro ⟨m, hm, hw⟩
    rwa [Fin.castLE_injective h hm] at hw
  · simp [DetTest.accSet, DetTest.guard, hA]

end Guard

section Tilt

variable {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

theorem real_pi_singleton {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {f : Z → ℝ} (h0 : ∀ z, 0 ≤ f z) (h1 : ∑ z, f z = 1) {n : ℕ} (w : Fin n → Z) :
    (Measure.pi fun _ : Fin n => pmfLaw f).real {w} = ∏ i, f (w i) := by
  have := isProbabilityMeasure_pmfLaw h0 h1
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => by rw [pmfLaw_singleton, ENNReal.toReal_ofReal (h0 _)]

/-- **One direction of the reduction.** -/
theorem DetAchievable.tilt {P : Measure (X × Y)} [IsProbabilityMeasure P] {Q₁ Q₂ : X × Y → ℝ}
    (h1 : ∀ z, 0 < Q₁ z) (h2 : ∀ z, 0 < Q₂ z) (s1 : ∑ z, Q₁ z = 1) (s2 : ∑ z, Q₂ z = 1)
    {a : X → ℝ} {b : Y → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (hab : ∀ x y, Q₂ (x, y) = a x * b y * Q₁ (x, y)) {R E : ℝ} (hR : 0 < R)
    (hE : DetAchievable P (pmfLaw Q₁) R E) :
    DetAchievable P (pmfLaw Q₂) R
      (E - (∫ z, log (a z.1) ∂P + ∫ z, log (b z.2) ∂P)) := by
  intro ε hε
  let f (z : X × Y) : ℝ := log (a z.1)
  let g (z : X × Y) : ℝ := log (b z.2)
  let cX := ∫ z, f z ∂P
  let cY := ∫ z, g z ∂P
  let δ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := hE δ hδ
  have hf : MemLp f 2 P := MemLp.of_discrete
  have hg : MemLp g 2 P := MemLp.of_discrete
  refine ⟨max (max N ⌈Var[f; P] / δ ^ 3⌉₊) (max ⌈Var[g; P] / δ ^ 3⌉₊ (⌈1 / (R * δ)⌉₊ + 1)),
    fun n hn => ?_⟩
  have n1 : N ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have n2 : Var[f; P] / δ ^ 3 ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans hn))
  have n3 : Var[g; P] / δ ^ 3 ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
  have n4' : ⌈1 / (R * δ)⌉₊ + 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have n4 : 1 / (R * δ) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨M, T, t1, t2, t3⟩ := hN n n1
  let M' := ⌊exp (n * R)⌋₊
  have hMM : M ≤ M' := Nat.le_floor t1
  have hM' : n * R < M' := by
    have q1 := Nat.lt_floor_add_one (exp (n * R))
    have q2 := add_one_le_exp (n * R)
    change _ < ((⌊exp (n * R)⌋₊ : ℕ) : ℝ)
    linarith
  have hM0 : (0 : ℝ) < M' := (mul_pos hn' hR).trans hM'
  have hinv : 1 / (M' : ℝ) ≤ δ := by
    rw [div_le_iff₀ (mul_pos hR hδ)] at n4
    rw [div_le_iff₀ hM0]
    have := mul_lt_mul_of_pos_left hM' hδ
    linarith
  let μ := Measure.pi fun _ : Fin n => P
  let en (w : Fin n → X × Y) : Fin M' := Fin.castLE hMM (T.enc fun i => (w i).1)
  have hen : Measurable en := measurable_of_finite _
  -- the least likely message
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, μ.real {w | en w = m₀} ≤ 1 / M' := by
    have : Nonempty (Fin M') := ⟨⟨0, by exact_mod_cast hM0⟩⟩
    have : IsProbabilityMeasure (μ.map en) :=
      (Measure.isProbabilityMeasure_map_iff hen.aemeasurable).mpr inferInstance
    have q1 : ∑ m : Fin M', (μ.map en).real {m} ≤ ∑ _m : Fin M', 1 / (M' : ℝ) := by
      rw [sum_measureReal_singleton, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hM0.ne']
      exact measureReal_le_one
    obtain ⟨m₀, -, q2⟩ := exists_le_of_sum_le univ_nonempty q1
    rw [map_measureReal_apply hen (measurableSet_singleton m₀)] at q2
    exact ⟨m₀, q2⟩
  let A : Set (Fin n → X) := {x | ∑ i, log (a (x i)) ≤ n * (cX + δ)}
  let B : Set (Fin n → Y) := {y | ∑ i, log (b (y i)) ≤ n * (cY + δ)}
  let T' := T.guard hMM m₀ A B
  have tail {h : X × Y → ℝ} (hh : MemLp h 2 P) (hv : Var[h; P] / δ ^ 3 ≤ n) :
      μ.real {w | n * (∫ z, h z ∂P + δ) < ∑ i, h (w i)} ≤ δ := by
    refine (upper_tail P hh hn0 hδ).trans ?_
    rw [div_le_iff₀ (by positivity)] at hv ⊢
    calc _ ≤ n * δ ^ 3 := hv
      _ = _ := by ring
  refine ⟨M', T', Nat.floor_le (exp_pos _).le, ?_, ?_⟩
  · rw [DetTest.accept_eq] at t2 ⊢
    have hsub : T.accSet ⊆ T'.accSet ∪ ({w | n * (∫ z, f z ∂P + δ) < ∑ i, f (w i)} ∪
        ({w | n * (∫ z, g z ∂P + δ) < ∑ i, g (w i)} ∪ {w | en w = m₀})) := by
      intro w hw
      by_cases c1 : n * (∫ z, f z ∂P + δ) < ∑ i, f (w i)
      · exact Or.inr (Or.inl c1)
      by_cases c2 : n * (∫ z, g z ∂P + δ) < ∑ i, g (w i)
      · exact Or.inr (Or.inr (Or.inl c2))
      by_cases c3 : en w = m₀
      · exact Or.inr (Or.inr (Or.inr c3))
      exact Or.inl ((T.mem_guard hMM m₀ A B w).mpr ⟨not_lt.mp c1, c3, not_lt.mp c2, hw⟩)
    have q0 := measureReal_mono (μ := μ) hsub
    have q1 := q0.trans (measureReal_union_le _ _)
    have q2 := measureReal_union_le (μ := μ) {w | n * (∫ z, f z ∂P + δ) < ∑ i, f (w i)}
      ({w | n * (∫ z, g z ∂P + δ) < ∑ i, g (w i)} ∪ {w | en w = m₀})
    have q3 := measureReal_union_le (μ := μ) {w | n * (∫ z, g z ∂P + δ) < ∑ i, g (w i)}
      {w | en w = m₀}
    have q4 := tail hf n2
    have q5 := tail hg n3
    have q6 : 4 * δ = ε := by simp only [δ]; ring
    change 1 - δ ≤ μ.real T.accSet at t2
    change 1 - ε ≤ μ.real T'.accSet
    linarith
  · have p1 := isProbabilityMeasure_pmfLaw (fun z => (h1 z).le) s1
    have p2 := isProbabilityMeasure_pmfLaw (fun z => (h2 z).le) s2
    rw [DetTest.accept_eq] at t3 ⊢
    have hpt (w : Fin n → X × Y) (hw : w ∈ T'.accSet) :
        (Measure.pi fun _ : Fin n => pmfLaw Q₂).real {w} ≤
          exp (n * (cX + δ) + n * (cY + δ)) * (Measure.pi fun _ : Fin n => pmfLaw Q₁).real {w} := by
      obtain ⟨w1, -, w2, -⟩ := (T.mem_guard hMM m₀ A B w).mp hw
      rw [real_pi_singleton (fun z => (h2 z).le) s2, real_pi_singleton (fun z => (h1 z).le) s1]
      have q1 : ∏ i, Q₂ (w i) = exp (∑ i, log (a (w i).1) + ∑ i, log (b (w i).2)) *
          ∏ i, Q₁ (w i) := by
        rw [← sum_add_distrib, exp_sum, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [exp_add, exp_log (ha _), exp_log (hb _), ← hab]
      rw [q1]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add w1 w2))
        (prod_nonneg fun i _ => (h1 _).le)
    have hset (ν : Measure (Fin n → X × Y)) [IsProbabilityMeasure ν] (s : Set (Fin n → X × Y)) :
        ν.real s = ∑ w ∈ s.toFinite.toFinset, ν.real {w} := by
      rw [sum_measureReal_singleton, Set.Finite.coe_toFinset]
    have q2 : (Measure.pi fun _ : Fin n => pmfLaw Q₂).real T'.accSet ≤
        exp (n * (cX + δ) + n * (cY + δ)) *
          (Measure.pi fun _ : Fin n => pmfLaw Q₁).real T.accSet := by
      rw [hset _ T'.accSet]
      refine (sum_le_sum fun w hw => hpt w ((Set.Finite.mem_toFinset _).mp hw)).trans ?_
      rw [← mul_sum, ← hset _ T'.accSet]
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono fun w hw => ((T.mem_guard hMM m₀ A B w).mp hw).2.2.2) (exp_pos _).le
    refine q2.trans ((mul_le_mul_of_nonneg_left t3 (exp_pos _).le).trans ?_)
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have q3 : ε = 4 * δ := by simp only [δ]; ring
    have q4 : 0 ≤ n * δ := (mul_pos hn' hδ).le
    change n * (cX + δ) + n * (cY + δ) + -(n * (E - δ)) ≤ -(n * (E - (cX + cY) - ε))
    rw [q3]
    linarith

theorem integral_pmfLaw {P : X × Y → ℝ} (h0 : ∀ z, 0 ≤ P z) (h1 : ∑ z, P z = 1)
    (f : X × Y → ℝ) : ∫ z, f z ∂pmfLaw P = ∑ z, P z * f z := by
  have := isProbabilityMeasure_pmfLaw h0 h1
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul, Measure.real, pmfLaw_singleton, ENNReal.toReal_ofReal (h0 z)]

/-- **Reduction to equal marginals.** Let `Q'` have the marginals of `P` and be a rescaling
`A(x) B(y) Q(x,y)` of `Q`. Replacing `Q'` by `Q` shifts the exponent by `D(Q'‖Q)` at every positive
rate. -/
theorem marginalReduction {P Q Q' : X × Y → ℝ} {A : X → ℝ} {B : Y → ℝ} (hP : ∀ z, 0 < P z)
    (hQ : ∀ z, 0 < Q z) (hP1 : ∑ z, P z = 1) (hQ1 : ∑ z, Q z = 1) (hA : ∀ x, 0 < A x)
    (hB : ∀ y, 0 < B y) (hf : ∀ x y, Q' (x, y) = A x * B y * Q (x, y))
    (m1 : ∀ x, ∑ y, Q' (x, y) = ∑ y, P (x, y)) (m2 : ∀ y, ∑ x, Q' (x, y) = ∑ x, P (x, y))
    {R E : ℝ} (hR : 0 < R) : DetAchievable (pmfLaw P) (pmfLaw Q') R E ↔
      DetAchievable (pmfLaw P) (pmfLaw Q) R (E + ∑ z, rl (Q' z) (Q z)) := by
  have iP := isProbabilityMeasure_pmfLaw (fun z => (hP z).le) hP1
  have q0 (z) : 0 < Q' z := by
    obtain ⟨x, y⟩ := z; rw [hf]; exact mul_pos (mul_pos (hA x) (hB y)) (hQ _)
  have q1 : ∑ z, Q' z = 1 := by
    rw [← hP1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => m1 x
  have hD : ∑ z, rl (Q' z) (Q z) =
      ∫ z, log (A z.1) ∂pmfLaw P + ∫ z, log (B z.2) ∂pmfLaw P := by
    rw [integral_pmfLaw (fun z => (hP z).le) hP1, integral_pmfLaw (fun z => (hP z).le) hP1]
    have e1 (z : X × Y) : rl (Q' z) (Q z) = Q' z * log (A z.1) + Q' z * log (B z.2) := by
      obtain ⟨x, y⟩ := z
      have : Q' (x, y) / Q (x, y) = A x * B y := by
        rw [hf, mul_div_assoc, div_self (hQ _).ne', mul_one]
      rw [rl, this, log_mul (hA x).ne' (hB y).ne', mul_add]
    simp_rw [e1, sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      simp only [← sum_mul, m1]
    · rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun y _ => ?_
      simp only [← sum_mul, m2]
  constructor
  · intro h
    have := h.tilt (a := fun x => (A x)⁻¹) (b := fun y => (B y)⁻¹) q0 hQ q1 hQ1
      (fun x => inv_pos.mpr (hA x)) (fun y => inv_pos.mpr (hB y)) (fun x y => by
        have := (hA x).ne'; have := (hB y).ne'
        rw [hf]; field_simp) hR
    simp only [log_inv, integral_neg] at this
    rw [hD]
    convert this using 1
    ring
  · intro h
    have := h.tilt hQ q0 hQ1 q1 hA hB hf hR
    rwa [hD, add_sub_cancel_right] at this

end Tilt

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
