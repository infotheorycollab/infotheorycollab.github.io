import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Polar
import Mathlib.Probability.ConditionalProbability

/-!
# Gaussian words conditioned on a thin energy shell

The shell has constant energy width.  Its Gaussian probability is at least a constant times
`1 / √n`, and conditioning on it does not increase the mean of any nonnegative homogeneous
function.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Words whose energy lies in `[(n-2) P, n P]`. -/
def shell (P : ℝ) (n : ℕ) : Set (Fin n → ℝ) := {g | (n - 2) * P ≤ energy g ∧ energy g ≤ n * P}

lemma measurableSet_shell (P : ℝ) (n : ℕ) : MeasurableSet (shell P n) :=
  (measurableSet_le measurable_const measurable_energy).inter
    (measurableSet_le measurable_energy measurable_const)

/-! ### Moments of one Gaussian coordinate -/

lemma integral_gaussP {P : ℝ} (hP : 0 ≤ P) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g, f g ∂gaussP P = ∫ z, f (√P * z) ∂gaussianReal 0 1 := by
  have h : gaussP P = (gaussianReal 0 1).map (fun z => √P * z) := by
    rw [gaussianReal_map_const_mul, gaussP, mul_zero, mul_one]
    congr 1
    ext
    show ((Real.toNNReal P : ℝ≥0) : ℝ) = √P ^ 2
    rw [Real.sq_sqrt hP, Real.coe_toNNReal P hP]
  rw [h, integral_map (by fun_prop) hf.aestronglyMeasurable]

lemma integrable_pow_gaussP (P : ℝ) (k : ℕ) : Integrable (fun z : ℝ => z ^ k) (gaussP P) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal P) (k : ℝ≥0∞)
    (by simp)).integrable_norm_pow'
  exact (integrable_norm_iff (by fun_prop)).1 (by simpa [gaussP] using h)

lemma gaussP_moments {P : ℝ} (hP : 0 ≤ P) :
    ∫ g, g ^ 2 ∂gaussP P = P ∧ ∫ g, g ^ 4 ∂gaussP P = 3 * P ^ 2 := by
  obtain ⟨-, h2, -, h4, -, -⟩ := standardGaussian_first_six
  constructor
  · rw [integral_gaussP hP (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul, h2, Real.sq_sqrt hP, mul_one]
  · rw [integral_gaussP hP (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul, h4, show √P ^ 4 = (√P ^ 2) ^ 2 by ring, Real.sq_sqrt hP]; ring

lemma measurePreserving_coord (P : ℝ) {n : ℕ} (i : Fin n) :
    MeasurePreserving (Function.eval i) (gaussBlock P n) (gaussP P) :=
  measurePreserving_eval (fun _ : Fin n => gaussP P) i

/-- Mean and variance of a sum of one function of the coordinates. -/
lemma block_sum_moments (P : ℝ) {n : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (gaussP P)) :
    MemLp (fun g : Fin n → ℝ => ∑ i, f (g i)) 2 (gaussBlock P n) ∧
    ∫ g, ∑ i, f (g i) ∂gaussBlock P n = n * ∫ z, f z ∂gaussP P ∧
    Var[fun g : Fin n → ℝ => ∑ i, f (g i); gaussBlock P n] = n * Var[f; gaussP P] := by
  have h1 (i : Fin n) : MemLp (fun g : Fin n → ℝ => f (g i)) 2 (gaussBlock P n) :=
    hf2.comp_measurePreserving (measurePreserving_coord P i)
  have hi (i : Fin n) : ∫ g : Fin n → ℝ, f (g i) ∂gaussBlock P n = ∫ z, f z ∂gaussP P := by
    have h2 := integral_map (μ := gaussBlock P n) (φ := Function.eval i)
      (measurable_pi_apply i).aemeasurable (f := f) hf.aestronglyMeasurable
    rw [(measurePreserving_coord P i).map_eq] at h2
    exact h2.symm
  refine ⟨memLp_finsetSum _ fun i _ => h1 i, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => (h1 i).integrable (by norm_num)]
    simp_rw [hi]; simp
  · have h3 := variance_sum_pi (μ := fun _ : Fin n => gaussP P) (X := fun _ => f) fun _ => hf2
    have h4 : (∑ i : Fin n, fun g : Fin n → ℝ => f (g i)) = fun g : Fin n → ℝ => ∑ i, f (g i) := by
      ext g; simp
    rw [h4] at h3
    rw [gaussBlock, h3]; simp

lemma memLp_pow_gaussP (P : ℝ) (k : ℕ) : MemLp (fun z : ℝ => z ^ k) 2 (gaussP P) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simpa only [← pow_mul] using integrable_pow_gaussP P (k * 2)

lemma energy_moments {P : ℝ} (hP : 0 ≤ P) (n : ℕ) :
    MemLp (energy : (Fin n → ℝ) → ℝ) 2 (gaussBlock P n) ∧
    ∫ g, energy g ∂gaussBlock P n = n * P ∧
    Var[(energy : (Fin n → ℝ) → ℝ); gaussBlock P n] = 2 * n * P ^ 2 := by
  obtain ⟨m2, m4⟩ := gaussP_moments hP
  obtain ⟨h1, h2, h3⟩ := block_sum_moments P (n := n) (f := fun z => z ^ 2) (by fun_prop)
    (memLp_pow_gaussP P 2)
  refine ⟨h1, h2.trans (congrArg (fun q => (n : ℝ) * q) m2), ?_⟩
  have h4 : Var[fun z : ℝ => z ^ 2; gaussP P] = 2 * P ^ 2 := by
    rw [variance_eq_sub (memLp_pow_gaussP P 2)]
    simp only [Pi.pow_apply, ← pow_mul]
    rw [m2, m4]; ring
  rw [h4] at h3
  exact h3.trans (by ring)

/-! ### Radial estimates -/

/-- The radial weight. -/
noncomputable def rad (P : ℝ) (k : ℕ) (r : ℝ) : ℝ := r ^ k * Real.exp (-r ^ 2 / (2 * P))

lemma rad_le_max {P : ℝ} (hP : 0 < P) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    rad P k r ≤ rad P k (√(k * P)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 0 < (k : ℝ) * P := by positivity
  refine (pow_le_pow_iff_left₀ (n := 2) (by unfold rad; positivity) (by unfold rad; positivity)
    two_ne_zero).1 ?_
  have e : ∀ r : ℝ, rad P k r ^ 2 = (r ^ 2) ^ k * Real.exp (-r ^ 2 / P) := fun r => by
    rw [rad, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, ← Real.exp_nat_mul]
    congr 2; push_cast; field_simp
  rw [e, e, Real.sq_sqrt ha.le]
  have h1 : r ^ 2 / (k * P) ≤ Real.exp (r ^ 2 / (k * P) - 1) := by
    linarith [Real.add_one_le_exp (r ^ 2 / (k * P) - 1)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 k
  rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul] at h2
  calc _ ≤ Real.exp (k * (r ^ 2 / (k * P) - 1)) * (k * P) ^ k * Real.exp (-r ^ 2 / P) := by gcongr
    _ = (k * P) ^ k * (Real.exp (k * (r ^ 2 / (k * P) - 1)) * Real.exp (-r ^ 2 / P)) := by ring
    _ = _ := by
        rw [← Real.exp_add]; congr 2; field_simp; ring

lemma rad_ge_max {P : ℝ} (hP : 0 < P) {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (h1 : (k - 1) * P ≤ r ^ 2) (h2 : r ^ 2 ≤ (k + 1) * P) :
    Real.exp (-1) * rad P k (√(k * P)) ≤ rad P k r := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < (k : ℝ) * P := by positivity
  refine (pow_le_pow_iff_left₀ (n := 2) (by unfold rad; positivity) (by unfold rad; positivity)
    two_ne_zero).1 ?_
  have e : ∀ r : ℝ, rad P k r ^ 2 = (r ^ 2) ^ k * Real.exp (-r ^ 2 / P) := fun r => by
    rw [rad, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, ← Real.exp_nat_mul]
    congr 2; push_cast; field_simp
  rw [mul_pow, e, e, Real.sq_sqrt ha.le, ← Real.exp_nat_mul]
  have hr2 : 0 < r ^ 2 := (mul_pos (by linarith) hP).trans_le h1
  have hrne : r ≠ 0 := fun h => by simp [h] at hr2
  have h3 : k * P / r ^ 2 ≤ Real.exp (k * P / r ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (k * P / r ^ 2 - 1)]
  have h4 := pow_le_pow_left₀ (by positivity) h3 k
  rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul] at h4
  calc _ ≤ Real.exp ((2 : ℕ) * -1) * ((Real.exp (k * (k * P / r ^ 2 - 1)) * (r ^ 2) ^ k) *
        Real.exp (-(k * P) / P)) := by gcongr
    _ = (r ^ 2) ^ k * Real.exp ((2 : ℕ) * -1 + k * (k * P / r ^ 2 - 1) + -(k * P) / P) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        push_cast
        have h5 : k * (k * P / r ^ 2 - 1) - k + r ^ 2 / P ≤ 2 := by
          have e1 : k * (k * P / r ^ 2 - 1) - k + r ^ 2 / P = (r ^ 2 - k * P) ^ 2 / (P * r ^ 2) := by
            field_simp; ring
          rw [e1, div_le_iff₀ (by positivity)]
          have h6 : (r ^ 2 - k * P) ^ 2 ≤ P ^ 2 := by apply sq_le_sq' <;> linarith
          have h7 : P * P ≤ P * r ^ 2 := by gcongr; nlinarith
          nlinarith
        have e2 : -(k * P) / P = -(k : ℝ) := by field_simp
        have e3 : -r ^ 2 / P = -(r ^ 2 / P) := by ring
        rw [e2, e3]; linarith

/-- The shell has Gaussian probability of order at least `1 / √n`. -/
theorem shell_prob {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 4 ≤ n) :
    1 / (24 * √n) ≤ (gaussBlock P n).real (shell P n) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  have hsn3 : 2 ≤ √(n : ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]; linarith
  obtain ⟨σ, -, hpol⟩ := polar hP (show 1 ≤ n by omega)
  have hpol1 := hpol (fun _ => 1) measurable_const 0 (fun r _ g => by simp)
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul,
    add_zero] at hpol1
  set w := σ univ
  set k := n - 1 with hk
  have hk2 : 2 ≤ k := by omega
  have hkn : (k : ℝ) = n - 1 := by rw [hk, Nat.cast_sub (by omega)]; simp
  set f0 := rad P k (√(k * P)) with hf0
  have hf00 : 0 ≤ f0 := by rw [hf0]; unfold rad; positivity
  -- bulk set
  set a := √((n - 2 * √n) * P) with ha
  set b := √((n + 2 * √n) * P) with hb
  have hq0 : 0 ≤ (n - 2 * √n) * P := by
    apply mul_nonneg _ hP.le; nlinarith
  have hq1 : 0 ≤ (n + 2 * √n) * P := by positivity
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b - a ≤ 4 * √P := by
    have h1 : a ^ 2 = (n - 2 * √n) * P := Real.sq_sqrt hq0
    have h2 : b ^ 2 = (n + 2 * √n) * P := Real.sq_sqrt hq1
    have h3 : √n * √P ≤ b := by
      rw [hb, ← Real.sqrt_mul (by linarith)]
      apply Real.sqrt_le_sqrt; gcongr; linarith
    have h4 : 0 < √P := Real.sqrt_pos.2 hP
    have h5 : √P ^ 2 = P := Real.sq_sqrt hP.le
    have h6 : (b - a) * (√n * √P) ≤ 4 * √P * (√n * √P) := by
      have h7 : a ≤ b := Real.sqrt_le_sqrt (by gcongr; linarith)
      calc _ ≤ (b - a) * (a + b) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
        _ = 4 * √n * P := by linear_combination h2 - h1
        _ = _ := by linear_combination (-4 * √n) * h5
    exact le_of_mul_le_mul_right h6 (by positivity)
  have hbulk : (1 / 2 : ℝ≥0∞) ≤ gaussBlock P n {g | √(energy g) ∈ Icc a b} := by
    obtain ⟨hm, hE, hV⟩ := energy_moments hP.le n
    have hc := meas_ge_le_variance_div_sq hm (c := 2 * √n * P) (by positivity)
    rw [hV, hE] at hc
    have h1 : 2 * n * P ^ 2 / (2 * √n * P) ^ 2 = 1 / 2 := by
      rw [mul_pow, mul_pow, hsn2]; field_simp
    rw [h1] at hc
    have h2 : {g : Fin n → ℝ | √(energy g) ∈ Icc a b}ᶜ ⊆
        {g | 2 * √n * P ≤ |energy g - n * P|} := by
      intro g hg
      by_contra h
      apply hg
      simp only [mem_ofPred_eq, not_le, abs_lt] at h
      constructor
      · exact Real.sqrt_le_sqrt (by linarith)
      · exact Real.sqrt_le_sqrt (by linarith)
    have h3 := (measure_mono h2).trans hc
    have hmE : MeasurableSet {g : Fin n → ℝ | √(energy g) ∈ Icc a b} :=
      measurable_energy.sqrt measurableSet_Icc
    have h4 := prob_add_prob_compl (μ := gaussBlock P n) hmE
    have h5 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    rw [h5] at h3
    by_contra hlt
    push Not at hlt
    have : gaussBlock P n {g | √(energy g) ∈ Icc a b} +
        gaussBlock P n {g | √(energy g) ∈ Icc a b}ᶜ < 1 / 2 + 1 / 2 :=
      ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h3) hlt h3
    rw [h4, ENNReal.add_halves] at this
    exact lt_irrefl _ this
  -- upper bound of the bulk
  have hradC : radial P k (Icc a b) ≤ ENNReal.ofReal (f0 * (4 * √P)) := by
    calc radial P k (Icc a b) ≤ ∫⁻ r in Ioi (0 : ℝ),
          (Icc a b).indicator (fun _ => ENNReal.ofReal f0) r := by
          refine setLIntegral_mono ((measurable_const).indicator measurableSet_Icc) fun r hr => ?_
          by_cases h : r ∈ Icc a b
          · rw [indicator_of_mem h, indicator_of_mem h]
            exact ENNReal.ofReal_le_ofReal (rad_le_max hP (by omega) (le_of_lt hr))
          · rw [indicator_of_notMem h, indicator_of_notMem h]
      _ ≤ ∫⁻ r : ℝ, (Icc a b).indicator (fun _ => ENNReal.ofReal f0) r := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal f0 * ENNReal.ofReal (b - a) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hf00]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
  -- lower bound of the shell
  set a' := √((n - 2) * P) with ha'
  set b' := √(n * P) with hb'
  have hq2 : 0 ≤ (n - 2) * P := mul_nonneg (by linarith) hP.le
  have hq3 : 0 ≤ (n : ℝ) * P := by positivity
  have ha'0 : 0 < a' := Real.sqrt_pos.2 (mul_pos (by linarith) hP)
  have hab' : √P / √n ≤ b' - a' := by
    have h1 : a' ^ 2 = (n - 2) * P := Real.sq_sqrt hq2
    have h2 : b' ^ 2 = n * P := Real.sq_sqrt hq3
    have h3 : b' = √n * √P := Real.sqrt_mul (by linarith) _
    have h5 : √P ^ 2 = P := Real.sq_sqrt hP.le
    have h7 : a' ≤ b' := Real.sqrt_le_sqrt (by gcongr; linarith)
    rw [div_le_iff₀ hsn]
    have h4 : 0 < √P := Real.sqrt_pos.2 hP
    have h6 : √P * √P ≤ (b' - a') * √n * √P := by
      calc √P * √P = (b' - a') * (a' + b') / 2 := by linear_combination h5 + (h2 - h1) / 2 * (-1)
        _ ≤ (b' - a') * (b' + b') / 2 := by
            have := mul_le_mul_of_nonneg_left (add_le_add_left h7 b') (sub_nonneg.2 h7)
            linarith
        _ = _ := by rw [h3]; ring
    exact le_of_mul_le_mul_right h6 h4
  have hradE : ENNReal.ofReal (Real.exp (-1) * f0 * (√P / √n)) ≤ radial P k (Icc a' b') := by
    calc ENNReal.ofReal (Real.exp (-1) * f0 * (√P / √n)) ≤
          ENNReal.ofReal (Real.exp (-1) * f0) * ENNReal.ofReal (b' - a') := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
      _ = ∫⁻ r in Icc a' b', ENNReal.ofReal (Real.exp (-1) * f0) := by
          rw [setLIntegral_const, Real.volume_Icc]
      _ ≤ ∫⁻ r in Icc a' b', ENNReal.ofReal (rad P k r) := by
          refine setLIntegral_mono (by unfold rad; fun_prop) fun r hr => ?_
          have hr0 : 0 ≤ r := ha'0.le.trans hr.1
          refine ENNReal.ofReal_le_ofReal (rad_ge_max hP hk2 hr0 ?_ ?_)
          · have := pow_le_pow_left₀ ha'0.le hr.1 2
            rw [ha', Real.sq_sqrt hq2] at this
            rw [hkn]; linarith
          · have := pow_le_pow_left₀ hr0 hr.2 2
            rw [hb', Real.sq_sqrt hq3] at this
            rw [hkn]; linarith
      _ = ∫⁻ r in Icc a' b', (Icc a' b').indicator (fun r => ENNReal.ofReal (rad P k r)) r :=
          setLIntegral_congr_fun measurableSet_Icc fun r hr => by
            simp only [indicator_of_mem hr]
      _ ≤ _ := lintegral_mono_set fun r hr => ha'0.trans_le hr.1
  have hset : {g : Fin n → ℝ | √(energy g) ∈ Icc a' b'} = shell P n := by
    ext g
    show a' ≤ √(energy g) ∧ √(energy g) ≤ b' ↔ _
    rw [ha', hb', Real.sqrt_le_sqrt_iff (energy_nonneg g), Real.sqrt_le_sqrt_iff hq3]
    rfl
  have h1 := hpol1 (Icc a b) measurableSet_Icc
  have h2 := hpol1 (Icc a' b') measurableSet_Icc
  rw [hset] at h2
  have hq : 1 / (24 * √n) ≤ 1 / 2 * (Real.exp (-1) / (4 * √n)) := by
    have : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (Real.exp_pos _)
      linarith [Real.exp_one_lt_d9]
    calc _ = 1 / 2 * ((1 / 3) / (4 * √n)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hfin : ENNReal.ofReal (1 / 2 * (Real.exp (-1) / (4 * √n))) ≤ gaussBlock P n (shell P n) := by
    calc _ = 1 / 2 * ENNReal.ofReal (Real.exp (-1) / (4 * √n)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos two_pos]; simp
      _ ≤ (w * ENNReal.ofReal (f0 * (4 * √P))) * ENNReal.ofReal (Real.exp (-1) / (4 * √n)) := by
          gcongr
          exact hbulk.trans (h1.le.trans (by gcongr))
      _ = w * ENNReal.ofReal (Real.exp (-1) * f0 * (√P / √n)) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
      _ ≤ _ := by rw [h2]; gcongr
  calc _ ≤ _ := hq
    _ = (ENNReal.ofReal (1 / 2 * (Real.exp (-1) / (4 * √n)))).toReal :=
        (ENNReal.toReal_ofReal (by positivity)).symm
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) hfin

/-- Law of the random codeword. -/
noncomputable def shellLaw (P : ℝ) (n : ℕ) : Measure (Fin n → ℝ) := (gaussBlock P n)[|shell P n]

lemma shell_ne_zero {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 4 ≤ n) : gaussBlock P n (shell P n) ≠ 0 := by
  intro h
  have h1 := shell_prob hP hn
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  have : 0 < 1 / (24 * √(n : ℝ)) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  linarith

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

/-- Conditioning on the shell does not increase the mean of a nonnegative homogeneous function. -/
theorem shell_lintegral_le {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 4 ≤ n) {W : (Fin n → ℝ) → ℝ≥0∞}
    (hW : Measurable W) (k : ℕ)
    (hom : ∀ r : ℝ, 0 < r → ∀ g, W (fun i => r * g i) = ENNReal.ofReal (r ^ (2 * k)) * W g) :
    ∫⁻ g, W g ∂shellLaw P n ≤ ∫⁻ g, W g ∂gaussBlock P n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnP : 0 < (n : ℝ) * P := by positivity
  obtain ⟨σ, hσ, hpol⟩ := polar hP (show 1 ≤ n by omega)
  set A := Icc (√((n - 2) * P)) (√(n * P))
  have hset : {g : Fin n → ℝ | √(energy g) ∈ A} = shell P n := by
    ext g
    show √((n - 2) * P) ≤ √(energy g) ∧ √(energy g) ≤ √(n * P) ↔ _
    rw [Real.sqrt_le_sqrt_iff (energy_nonneg g), Real.sqrt_le_sqrt_iff hnP.le]
    rfl
  have hen : Measurable (fun g : Fin n → ℝ => ENNReal.ofReal (energy g ^ k)) :=
    (measurable_energy.pow_const k).ennreal_ofReal
  have henh : ∀ r : ℝ, 0 < r → ∀ g : Fin n → ℝ, ENNReal.ofReal (energy (fun i => r * g i) ^ k) =
      ENNReal.ofReal (r ^ (2 * k)) * ENNReal.ofReal (energy g ^ k) := fun r hr g => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : energy (fun i => r * g i) = r ^ 2 * energy g := by
      simp only [energy, mul_pow, Finset.mul_sum]
    rw [this, mul_pow, pow_mul]
  have a1 := hpol W hW (2 * k) hom A measurableSet_Icc
  have a2 := hpol W hW (2 * k) hom univ MeasurableSet.univ
  have a3 := hpol _ hen (2 * k) henh A measurableSet_Icc
  have a4 := hpol _ hen (2 * k) henh univ MeasurableSet.univ
  rw [hset] at a1 a3
  simp only [mem_univ, ofPred_true, Measure.restrict_univ] at a2 a4
  set x := ∫⁻ θ, W θ ∂σ
  set y := ∫⁻ θ, ENNReal.ofReal (energy θ ^ k) ∂σ
  set jA := radial P (n - 1 + 2 * k) A
  set jU := radial P (n - 1 + 2 * k) univ
  set q := ENNReal.ofReal ((n * P) ^ k) with hq
  have hq0 : q ≠ 0 := by rw [hq]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  -- energy moments
  have hlow : q ≤ y * jU := by
    rw [← a4]
    obtain ⟨hm, hE, -⟩ := energy_moments hP.le n
    have hi : Integrable (energy : (Fin n → ℝ) → ℝ) (gaussBlock P n) := hm.integrable (by norm_num)
    have hpt : ∀ g : Fin n → ℝ, (n * P) ^ k * (1 + k * (energy g / (n * P) - 1)) ≤ energy g ^ k :=
      fun g => by
        have h0 : 0 ≤ energy g / (n * P) := div_nonneg (energy_nonneg g) hnP.le
        have := one_add_mul_le_pow (a := energy g / (n * P) - 1) (by linarith) k
        have e : energy g ^ k = (n * P) ^ k * (1 + (energy g / (n * P) - 1)) ^ k := by
          rw [← mul_pow]; congr 1; field_simp; ring
        rw [e]; gcongr
    have hi2 : Integrable (fun g : Fin n → ℝ => (n * P) ^ k * (1 + k * (energy g / (n * P) - 1)))
        (gaussBlock P n) :=
      ((integrable_const _).add (((hi.div_const _).sub (integrable_const _)).const_mul _)).const_mul _
    have hI : ∫ g : Fin n → ℝ, (n * P) ^ k * (1 + k * (energy g / (n * P) - 1)) ∂gaussBlock P n =
        (n * P) ^ k := by
      have b1 : Integrable (fun g : Fin n → ℝ => energy g / (n * P) - 1) (gaussBlock P n) :=
        (hi.div_const _).sub (integrable_const _)
      rw [integral_const_mul, integral_add (integrable_const _) (b1.const_mul _),
        integral_const_mul, integral_sub (hi.div_const _) (integrable_const _), integral_div, hE]
      simp [hnP.ne', div_self]
    rw [hq, ← hI]
    refine (ofReal_integral_le hi2).trans ?_
    exact lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpt g)
  have hup : y * jA ≤ q * gaussBlock P n (shell P n) := by
    rw [← a3, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun g hg => ?_
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (energy_nonneg g) hg.2 k)
  have key : q * (x * jA) ≤ q * (x * jU * gaussBlock P n (shell P n)) := by
    calc q * (x * jA) ≤ (y * jU) * (x * jA) := by gcongr
      _ = (x * jU) * (y * jA) := by ring
      _ ≤ (x * jU) * (q * gaussBlock P n (shell P n)) := by gcongr
      _ = _ := by ring
  have key2 := (ENNReal.mul_le_mul_iff_right hq0 hqt).1 key
  rw [shellLaw, ProbabilityTheory.cond, lintegral_smul_measure, a1, a2, smul_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul key2

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
