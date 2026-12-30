import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.MaxEntropy
import InfoTheory.Problems.GaussianInterferenceChannel

/-!
# From operational achievability to entropy inequalities (Fano)
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge InformationTheory
open InfoTheory.Problems.GaussianInterferenceChannel
open scoped ENNReal NNReal BigOperators

variable {n : ℕ}

/-- Law of a uniformly chosen codeword. -/
def unif {M : ℕ} (x : Fin M → Vec n) : Measure (Vec n) :=
  (M : ℝ≥0∞)⁻¹ • ∑ m, Measure.dirac (x m)

lemma lintegral_unif {M : ℕ} (x : Fin M → Vec n) (f : Vec n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂(unif x) = (M : ℝ≥0∞)⁻¹ * ∑ m, f (x m) := by
  rw [unif, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp_rw [lintegral_dirac' _ hf]

instance {M : ℕ} [NeZero M] (x : Fin M → Vec n) : IsProbabilityMeasure (unif x) := by
  constructor
  have := lintegral_unif x (fun _ => 1) measurable_const
  rw [lintegral_one] at this
  rw [this]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne M) (ENNReal.natCast_ne_top M)

lemma integrable_unif {M : ℕ} (x : Fin M → Vec n) (f : Vec n → ℝ) (hf : Measurable f) :
    Integrable f (unif x) := by
  by_cases h : M = 0
  · subst h; simp [unif]
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (by exact_mod_cast h))
    exact integrable_finsetSum_measure.mpr fun m _ => integrable_dirac' hf.stronglyMeasurable
      (by simp)

lemma integral_unif {M : ℕ} (x : Fin M → Vec n) (f : Vec n → ℝ) (hf : Measurable f) :
    ∫ y, f y ∂(unif x) = 1 / M * ∑ m, f (x m) := by
  rw [unif, integral_smul_measure, integral_finsetSum_measure fun m _ => integrable_dirac'
    hf.stronglyMeasurable (by simp)]
  simp_rw [integral_dirac' _ _ hf.stronglyMeasurable]
  simp [ENNReal.toReal_inv]

lemma scl_unif {M : ℕ} (c : ℝ) (x : Fin M → Vec n) : scl c (unif x) = unif fun m => c • x m := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [scl, lintegral_map hf (by fun_prop), lintegral_unif _ _ (by fun_prop), lintegral_unif _ _ hf]

lemma unif_second {M : ℕ} [NeZero M] (x : Fin M → Vec n) {E : ℝ} (h : ∀ m, sqn (x m) ≤ E) :
    ∫ y, sqn y ∂(unif x) ≤ E := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [integral_unif _ _ (by fun_prop), one_div, inv_mul_le_iff₀ M0]
  refine (Finset.sum_le_sum fun m _ => h m).trans_eq ?_
  simp

set_option maxHeartbeats 1000000 in
/-- Fano's inequality for one receiver of an additive channel with independent uniformly coded
interference. -/
theorem fano_one {M K : ℕ} [NeZero M] [NeZero K] (x : Fin M → Vec n) (w : Fin K → Vec n)
    (dec : Vec n → Fin M) (hdec : Measurable dec) {ε : ℝ}
    (herr : 1 / (M : ℝ) * (1 / (K : ℝ)) * ∑ m, ∑ k,
      (awgnNoise n 1 {z | dec (x m + w k + z) ≠ m}).toReal ≤ ε) :
    (1 - ε) * log M ≤ H (unif x ∗ unif w) 1 - H (unif w) 1 + 1 := by
  have M0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have sw : Integrable sqn (unif w) := integrable_unif w _ (by fun_prop)
  have sx : Integrable sqn (unif x) := integrable_unif x _ (by fun_prop)
  have sxw := conv_sqn sx sw
  set N := out (unif w) 1 with hN
  set r := dens (unif w) 1 with hr
  set q := dens (unif x ∗ unif w) 1 with hq
  set Q := out (unif x ∗ unif w) 1 with hQ
  have rn : Nice r := dens_nice one_pos sw
  have qn : Nice q := dens_nice one_pos sxw
  have rm := rn.meas
  have qm := qn.meas
  have sN : Integrable sqn N := out_sqn sw 1
  let P : Fin M → Measure (Vec n) := fun m => N.map fun z => x m + z
  haveI : ∀ m, IsProbabilityMeasure (P m) := fun m => by
    change IsProbabilityMeasure (N.map _); infer_instance
  have Pd (m : Fin M) : P m = volume.withDensity fun y => ENNReal.ofReal (r (y - x m)) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    change ∫⁻ y, f y ∂(N.map _) = _
    rw [lintegral_map hf (by fun_prop), hN, out_eq one_pos,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
      ← lintegral_add_left_eq_self _ (-(x m))]
    refine lintegral_congr fun y => ?_
    simp [sub_eq_add_neg, add_comm, hr]
  have Psq (m : Fin M) : Integrable sqn (P m) := by
    change Integrable sqn (N.map _)
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    refine Integrable.mono' ((integrable_const (2 * sqn (x m))).add (sN.const_mul 2))
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
    simp only [Function.comp]
    rw [norm_of_nonneg (sqn_nonneg _)]
    exact sqn_add_le _ _
  let L : Fin M → Vec n → ℝ := fun m y => log (r (y - x m)) - log (q y)
  have Lm (m : Fin M) : Measurable (L m) := by change Measurable fun y => _; fun_prop
  have pr (m : Fin M) : (P m).map (fun y => y - x m) = N := by
    change (N.map _).map _ = N
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : (fun y => y - x m) ∘ (fun z => x m + z) = id := by funext z; simp
    rw [this, Measure.map_id]
  have i1 (m : Fin M) : Integrable (fun y => log (r (y - x m))) (P m) :=
    push_integrable (by fun_prop) (pr m) rm.log (rn.integrable sN)
  have i2 (m : Fin M) : Integrable (fun y => log (q y)) (P m) := qn.integrable (Psq m)
  have QP (m : Fin M) : Q = (P m).withDensity fun y => ENNReal.ofReal (exp (-L m y)) := by
    rw [Pd m, ← withDensity_mul _ (by fun_prop) (by fun_prop), hQ, out_eq one_pos]
    congr 1
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (rn.pos _).le]
    congr 1
    change q y = r (y - x m) * exp (-(log (r (y - x m)) - log (q y)))
    rw [neg_sub, exp_sub, exp_log (qn.pos _), exp_log (rn.pos _), mul_div_cancel₀ _ (rn.pos _).ne']
  have k := meta_converse_avg_error (by rw [Fintype.card_fin]; exact M0) P Q dec hdec L Lm
    (fun m => (i1 m).sub (i2 m)) QP
  simp only [Fintype.card_fin] at k
  have s1 (m : Fin M) : ∫ y, L m y ∂(P m) = -H (unif w) 1 - ∫ z, log (q (x m + z)) ∂N := by
    have a0 : ∫ y, L m y ∂(P m) = ∫ y, log (r (y - x m)) ∂(P m) - ∫ y, log (q y) ∂(P m) :=
      integral_sub (i1 m) (i2 m)
    have a1 : ∫ y, log (r (y - x m)) ∂(P m) = -H (unif w) 1 :=
      (push_integral (φ := fun y => log (r y)) (by fun_prop) (pr m) rm.log).trans
        (out_int one_pos sw)
    have a2 : ∫ y, log (q y) ∂(P m) = ∫ z, log (q (x m + z)) ∂N :=
      (push_integral (f := fun z => x m + z) (φ := fun y => log (q y)) (by fun_prop) rfl
        qm.log).symm
    rw [a0, a1, a2]
  have s2 : 1 / (M : ℝ) * ∑ m, ∫ z, log (q (x m + z)) ∂N = -H (unif x ∗ unif w) 1 := by
    have e : Q = unif x ∗ N := (conv_out 1).symm
    have iq : Integrable (fun y => log (q y)) (unif x ∗ N) := qn.integrable (conv_sqn sx sN)
    have lm : AEStronglyMeasurable (fun y => log (q y))
        (((unif x).prod N).map fun z : Vec n × Vec n => z.1 + z.2) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    have iq' : Integrable (fun z : Vec n × Vec n => log (q (z.1 + z.2))) ((unif x).prod N) :=
      (integrable_map_measure lm (by fun_prop)).1 iq
    have step : ∫ y, log (q y) ∂(unif x ∗ N) =
        ∫ z : Vec n × Vec n, log (q (z.1 + z.2)) ∂((unif x).prod N) :=
      integral_map (by fun_prop) lm
    have o : ∫ y, log (q y) ∂Q = -H (unif x ∗ unif w) 1 := out_int one_pos sxw
    rw [← o, e, step, integral_prod _ iq', integral_unif]
    have : StronglyMeasurable (Function.uncurry fun (x z : Vec n) => log (q (x + z))) :=
      Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop)
    exact this.integral_prod_right.measurable
  have s3 : 1 / (M : ℝ) * ∑ m, ∫ y, L m y ∂(P m) =
      H (unif x ∗ unif w) 1 - H (unif w) 1 := by
    simp_rw [s1]
    rw [Finset.sum_sub_distrib, mul_sub, s2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [s3] at k
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_trans (le_of_eq ?_) herr) 1)
    (log_nonneg (by exact_mod_cast M0))) k
  have pm (m : Fin M) : P m {y | dec y ≠ m} =
      (K : ℝ≥0∞)⁻¹ * ∑ k, awgnNoise n 1 {z | dec (x m + w k + z) ≠ m} := by
    have hs : MeasurableSet {y | dec y ≠ m} := (hdec (measurableSet_singleton m)).compl
    rw [← lintegral_indicator_one hs]
    have fm : Measurable ({y | dec y ≠ m}.indicator (1 : Vec n → ℝ≥0∞)) :=
      measurable_one.indicator hs
    change ∫⁻ y, _ ∂(N.map _) = _
    rw [lintegral_map fm (by fun_prop), hN, out, Measure.lintegral_conv (by fun_prop),
      lintegral_unif]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs' : MeasurableSet {z | dec (x m + w k + z) ≠ m} :=
        (hdec.comp (by fun_prop : Measurable fun z => x m + w k + z)
          (measurableSet_singleton m)).compl
      rw [← lintegral_indicator_one hs']
      refine lintegral_congr fun z => ?_
      simp [Set.indicator, add_assoc]
    · exact Measurable.lintegral_prod_right' (f := fun p : Vec n × Vec n =>
        {y | dec y ≠ m}.indicator (1 : Vec n → ℝ≥0∞) (x m + (p.1 + p.2))) (by fun_prop)
  simp_rw [pm]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun m _ => ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne K))
    (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
  rw [← Finset.mul_sum]
  simp [ENNReal.toReal_inv, mul_assoc]

lemma lintegral_gd {t : ℝ} (ht : 0 < t) : ∫⁻ z : Vec n, ENNReal.ofReal (gd t z) = 1 := by
  have : awgnNoise n t Set.univ = 1 := measure_univ
  rwa [noise_eq ht, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

/-- The joint error probability dominates each receiver's error probability. -/
lemma joint_err {A B : Vec n → Prop} (hA : MeasurableSet {z | A z}) (hB : MeasurableSet {z | B z})
    [DecidablePred A] [DecidablePred B] :
    (awgnNoise n 1 {z | A z}).toReal ≤ (∫⁻ z₁ : Vec n, ∫⁻ z₂ : Vec n,
      if A z₁ ∨ B z₂ then ENNReal.ofReal (gd 1 z₁ * gd 1 z₂) else 0).toReal ∧
    (awgnNoise n 1 {z | B z}).toReal ≤ (∫⁻ z₁ : Vec n, ∫⁻ z₂ : Vec n,
      if A z₁ ∨ B z₂ then ENNReal.ofReal (gd 1 z₁ * gd 1 z₂) else 0).toReal := by
  have mg : Measurable fun z : Vec n => ENNReal.ofReal (gd 1 z) := by fun_prop
  have fin : (∫⁻ z₁ : Vec n, ∫⁻ z₂ : Vec n,
      if A z₁ ∨ B z₂ then ENNReal.ofReal (gd 1 z₁ * gd 1 z₂) else 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc _ ≤ ∫⁻ z₁ : Vec n, ∫⁻ z₂ : Vec n, ENNReal.ofReal (gd 1 z₁) * ENNReal.ofReal (gd 1 z₂) := by
          refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
          simp only
          rw [← ENNReal.ofReal_mul (gd_pos one_pos _).le]
          split_ifs
          · exact le_rfl
          · exact bot_le
      _ = 1 := by
          simp_rw [lintegral_const_mul _ mg, lintegral_gd one_pos, mul_one]
          exact lintegral_gd one_pos
  have pA {A : Vec n → Prop} [DecidablePred A] (hA : MeasurableSet {z | A z}) :
      awgnNoise n 1 {z | A z} = ∫⁻ z, if A z then ENNReal.ofReal (gd 1 z) else 0 := by
    rw [noise_eq one_pos, withDensity_apply _ hA, ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    simp [Set.indicator]
  constructor
  · refine ENNReal.toReal_mono fin ?_
    rw [pA hA]
    refine lintegral_mono fun z₁ => ?_
    by_cases h : A z₁
    · simp only [h, true_or, if_true]
      simp_rw [ENNReal.ofReal_mul (gd_pos one_pos z₁).le]
      rw [lintegral_const_mul _ mg, lintegral_gd one_pos, mul_one]
    · simp [h]
  · refine ENNReal.toReal_mono fin ?_
    rw [pA hB, ← one_mul (∫⁻ z, _), ← lintegral_gd (n := n) one_pos,
      ← lintegral_mul_const _ mg]
    refine lintegral_mono fun z₁ => ?_
    have mB : Measurable fun z => if B z then ENNReal.ofReal (gd 1 z) else 0 :=
      Measurable.ite hB mg measurable_const
    simp only
    rw [← lintegral_const_mul _ mB]
    refine lintegral_mono fun z₂ => ?_
    by_cases h : B z₂
    · simp [h, ENNReal.ofReal_mul (gd_pos one_pos z₁).le]
    · simp [h]

/-- `I(X₁; X₁ + a X₂ + Z)` in nats for independent `X₁ ∼ μ₁`, `X₂ ∼ μ₂`. -/
def I1 (a : ℝ) (μ₁ μ₂ : Measure (Vec n)) : ℝ := H (μ₁ ∗ scl a μ₂) 1 - H (scl a μ₂) 1

/-- Independent codeword laws of total powers at most `n P₁`, `n P₂`. -/
structure Inputs (P₁ P₂ : ℝ) (μ₁ μ₂ : Measure (Vec n)) : Prop where
  p1 : IsProbabilityMeasure μ₁
  p2 : IsProbabilityMeasure μ₂
  s1 : Integrable sqn μ₁
  s2 : Integrable sqn μ₂
  e1 : ∫ x, sqn x ∂μ₁ ≤ n * P₁
  e2 : ∫ x, sqn x ∂μ₂ ≤ n * P₂

/-- Fano's inequality at both receivers for a fixed code. -/
lemma fano_block {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] {a b δ : ℝ} (x : Fin M₁ → Vec n)
    (y : Fin M₂ → Vec n) (dx : Vec n → Fin M₁) (dy : Vec n → Fin M₂) (mx : Measurable dx)
    (my : Measurable dy)
    (he : 1 / ((M₁ * M₂ : ℕ) : ℝ) * ∑ i, ∑ k, (∫⁻ z₁ : Vec n, ∫⁻ z₂ : Vec n,
      if dx (fun j => x i j + a * y k j + z₁ j) ≠ i ∨ dy (fun j => b * x i j + y k j + z₂ j) ≠ k
        then ENNReal.ofReal (gd 1 z₁ * gd 1 z₂) else 0).toReal ≤ δ) :
    (1 - δ) * log M₁ ≤ I1 a (unif x) (unif y) + 1 ∧
      (1 - δ) * log M₂ ≤ I1 b (unif y) (unif x) + 1 := by
  have m1 (i : Fin M₁) (c : Vec n) : MeasurableSet {z | dx (c + z) ≠ i} := by
    have h : Measurable fun z => dx (c + z) := mx.comp (by fun_prop)
    exact (h (measurableSet_singleton i)).compl
  have m2 (i : Fin M₂) (c : Vec n) : MeasurableSet {z | dy (c + z) ≠ i} := by
    have h : Measurable fun z => dy (c + z) := my.comp (by fun_prop)
    exact (h (measurableSet_singleton i)).compl
  have J (i : Fin M₁) (k : Fin M₂) := joint_err (n := n) (A := fun z => dx (x i + a • y k + z) ≠ i)
    (B := fun z => dy (y k + b • x i + z) ≠ k) (m1 i _) (m2 k _)
  have q1 (i : Fin M₁) (k : Fin M₂) (z : Vec n) :
      x i + a • y k + z = fun j => x i j + a * y k j + z j := rfl
  have q2 (i : Fin M₁) (k : Fin M₂) (z : Vec n) :
      y k + b • x i + z = fun j => b * x i j + y k j + z j := by
    funext j; simp [add_comm]
  simp only [q1, q2] at J
  have e1 : 1 / (M₁ : ℝ) * (1 / (M₂ : ℝ)) * ∑ i, ∑ k,
      (awgnNoise n 1 {z | dx (x i + a • y k + z) ≠ i}).toReal ≤ δ := by
    refine le_trans ?_ he
    rw [Nat.cast_mul, one_div_mul_one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
      (by positivity)
    simp only [q1]
    exact (J i k).1
  have e2 : 1 / (M₂ : ℝ) * (1 / (M₁ : ℝ)) * ∑ k, ∑ i,
      (awgnNoise n 1 {z | dy (y k + b • x i + z) ≠ k}).toReal ≤ δ := by
    refine le_trans ?_ he
    rw [Nat.cast_mul, one_div_mul_one_div, Finset.sum_comm, mul_comm (M₂ : ℝ)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
      (by positivity)
    simp only [q2]
    exact (J i k).2
  have f1 := fano_one x (fun k => a • y k) dx mx e1
  have f2 := fano_one y (fun i => b • x i) dy my e2
  rw [← scl_unif] at f1 f2
  exact ⟨f1, f2⟩

/-- Fano for the interference channel: both rates are controlled by the same input pair. -/
theorem fano_pair {a b P₁ P₂ R₁ R₂ : ℝ} (h : InGaussianICAchievable a b P₁ P₂ R₁ R₂) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, δ ≤ 1 → ∃ μ₁ μ₂ : Measure (Vec n), Inputs P₁ P₂ μ₁ μ₂ ∧
      (1 - δ) * ((n * R₁ - 1) * log 2) ≤ I1 a μ₁ μ₂ + 1 ∧
      (1 - δ) * ((n * R₂ - 1) * log 2) ≤ I1 b μ₂ μ₁ + 1 := by
  obtain ⟨-, -, h⟩ := h
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn hδ1 => ?_⟩
  obtain ⟨x, y, dx, dy, mx, my, px, py, he⟩ := hN n hn
  haveI : NeZero (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))) :=
    ⟨(lt_of_lt_of_le one_pos (le_max_left _ _)).ne'⟩
  haveI : NeZero (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))) :=
    ⟨(lt_of_lt_of_le one_pos (le_max_left _ _)).ne'⟩
  obtain ⟨f1, f2⟩ := fano_block (a := a) (b := b) (δ := δ) x y dx dy mx my he
  refine ⟨unif x, unif y, ⟨inferInstance, inferInstance, integrable_unif x _ (by fun_prop),
    integrable_unif y _ (by fun_prop), unif_second x px, unif_second y py⟩, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (log_max_one_floor_rpow_two_ge n R₁)
      (by linarith)) f1
  · exact le_trans (mul_le_mul_of_nonneg_left (log_max_one_floor_rpow_two_ge n R₂)
      (by linarith)) f2

/-- Weighted-sum converse from a uniform bound on the entropy expressions. -/
theorem converse_weighted {a b P₁ P₂ R₁ R₂ : ℝ} (h : InGaussianICAchievable a b P₁ P₂ R₁ R₂)
    {K : ℝ}
    (hK : ∀ n : ℕ, 0 < n → ∀ μ₁ μ₂ : Measure (Vec n), Inputs P₁ P₂ μ₁ μ₂ →
      I1 a μ₁ μ₂ + I1 b μ₂ μ₁ ≤ n * (K * log 2)) : R₁ + R₂ ≤ K := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have step (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : (1 - δ) * (R₁ + R₂) ≤ K := by
    obtain ⟨N, hN⟩ := fano_pair h hδ
    by_contra hc
    push Not at hc
    set η := (1 - δ) * (R₁ + R₂) - K with hη
    have η0 : 0 < η := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * log 2 + 2) / (η * log 2))
    set m := max n (max N 1)
    have hm : (n : ℝ) ≤ m := by exact_mod_cast le_max_left _ _
    have m1 : 0 < m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨μ₁, μ₂, hi, f1, f2⟩ := hN m ((le_max_left _ _).trans (le_max_right _ _)) hδ1
    have k := hK m m1 μ₁ μ₂ hi
    have q : 2 * log 2 + 2 < m * (η * log 2) := by
      rw [div_lt_iff₀ (by positivity)] at hn
      nlinarith [mul_pos η0 l2]
    have : (m : ℝ) * (η * log 2) ≤ 2 * ((1 - δ) * log 2) + 2 := by
      have : (m : ℝ) * (η * log 2) = (1 - δ) * ((m * R₁ - 1) * log 2) +
        (1 - δ) * ((m * R₂ - 1) * log 2) + 2 * ((1 - δ) * log 2) - m * (K * log 2) := by
        rw [hη]; ring
      linarith
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set S := |R₁ + R₂| + 1
  have S0 : 0 < S := by positivity
  set δ := min 1 (ε / S)
  have d0 : 0 < δ := lt_min one_pos (div_pos hε S0)
  have k := step δ d0 (min_le_left _ _)
  have : δ * (R₁ + R₂) ≤ ε := by
    have a1 : δ * (R₁ + R₂) ≤ δ * S :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (R₁ + R₂)]) d0.le
    have a2 : δ * S ≤ ε / S * S := mul_le_mul_of_nonneg_right (min_le_right _ _) S0.le
    rw [div_mul_cancel₀ _ S0.ne'] at a2
    linarith
  linarith

/-! ### Sum capacities -/

/-- Operational capacity region (closure of the achievable rate pairs). -/
def capRegion (a b P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  closure {p : ℝ × ℝ | InGaussianICAchievable a b P₁ P₂ p.1 p.2}

/-- Operational sum capacity `S(a, b, P₁, P₂)`. -/
def sumCap (a b P₁ P₂ : ℝ) : ℝ := sSup ((fun p : ℝ × ℝ => p.1 + p.2) '' capRegion a b P₁ P₂)

/-- Maximum sum rate `S_G(a, b, P₁, P₂)` of the Gaussian Han--Kobayashi region with coded time
sharing and power control. -/
def sumHK (a b P₁ P₂ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => p.1 + p.2) '' {p | InGaussianHKRegion a b P₁ P₂ p.1 p.2})

lemma capRegion_bound {a b P₁ P₂ K : ℝ}
    (hK : ∀ n : ℕ, 0 < n → ∀ μ₁ μ₂ : Measure (Vec n), Inputs P₁ P₂ μ₁ μ₂ →
      I1 a μ₁ μ₂ + I1 b μ₂ μ₁ ≤ n * (K * log 2)) {p : ℝ × ℝ} (hp : p ∈ capRegion a b P₁ P₂) :
    p.1 + p.2 ≤ K := by
  have c : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ K} := isClosed_le (by fun_prop) continuous_const
  exact closure_minimal (fun q hq => converse_weighted hq hK) c hp

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
