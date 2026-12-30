import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Posterior
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.NormalCdf

/-! # A two-dimensional smoothing bound for the score and the input energy -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal BigOperators

/-- Law of a block of independent Gaussian inputs. -/
noncomputable def gaussBlock (P : ℝ) (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussP P

instance (P : ℝ) (n : ℕ) : IsProbabilityMeasure (gaussBlock P n) := by
  unfold gaussBlock; infer_instance

/-- Block score of an input word. -/
noncomputable def blockScore (P : ℝ) {n : ℕ} (o : Fin n → ℝ × ℝ) (g : Fin n → ℝ) : ℝ :=
  ∑ i, score P (g i) (o i)
/-- Energy of a word. -/
noncomputable def energy {n : ℕ} (g : Fin n → ℝ) : ℝ := ∑ i, g i ^ 2

lemma measurable_energy {n : ℕ} : Measurable (energy : (Fin n → ℝ) → ℝ) := by
  unfold energy; fun_prop

lemma measurable_score (P : ℝ) : Measurable (fun p : ℝ × (ℝ × ℝ) => score P p.1 p.2) := by
  have m1 : Measurable fun p : ℝ × (ℝ × ℝ) => p.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun p : ℝ × (ℝ × ℝ) => p.2.2 := measurable_snd.comp measurable_snd
  have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => cfun P p.2.1 := (measurable_cfun P).comp m1
  have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => sfun P p.2.1 := (measurable_sfun P).comp m1
  show Measurable fun p : ℝ × (ℝ × ℝ) => cfun P p.2.1 + p.2.2 ^ 2 / (2 * sfun P p.2.1) -
    (p.2.2 - p.2.1 * p.1) ^ 2 / 2
  exact (h1.add ((m2.pow_const 2).div (h2.const_mul 2))).sub
    (((m2.sub (m1.mul measurable_fst)).pow_const 2).div_const 2)

attribute [local irreducible] score in
lemma measurable_blockScore (P : ℝ) {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => blockScore P p.2 p.1) := by
  have h (i : Fin n) : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) =>
      score P (p.1 i) (p.2 i) := by
    have h1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => p.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have h3 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => (p.1 i, p.2 i) := h1.prodMk h2
    have h4 := (measurable_score P).comp h3
    simp only [Function.comp_def] at h4
    exact h4
  exact Finset.measurable_fun_sum Finset.univ fun i _ => h i

attribute [local irreducible] score in
lemma measurable_blockScore_left (P : ℝ) {n : ℕ} (o : Fin n → ℝ × ℝ) :
    Measurable (blockScore P o) := by
  have h (i : Fin n) : Measurable fun g : Fin n → ℝ => score P (g i) (o i) := by
    have h1 : Measurable fun g : Fin n → ℝ => g i := measurable_pi_apply i
    have h3 : Measurable fun g : Fin n → ℝ => (g i, o i) := h1.prodMk measurable_const
    have h4 := (measurable_score P).comp h3
    simp only [Function.comp_def] at h4
    exact h4
  exact Finset.measurable_fun_sum Finset.univ fun i _ => h i

lemma score_le (P g : ℝ) (o : ℝ × ℝ) :
    score P g o ≤ cfun P o.1 + o.2 ^ 2 / (2 * sfun P o.1) := by
  unfold score idens; have := sq_nonneg (o.2 - o.1 * g); linarith

/-- Coordinates at which the posterior transform decays. -/
noncomputable def goodSet (h1 h2 : ℝ) {n : ℕ} (o : Fin n → ℝ × ℝ) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun i => h1 ≤ |(o i).1| ∧ |(o i).1| ≤ h2 ∧ 1 ≤ |(o i).2|

lemma gaussian_kernel (v : ℝ) :
    ∫ t : ℝ, cexp ((t * v : ℝ) * I) ∂gaussianReal 0 1 = (Real.exp (-v ^ 2 / 2) : ℝ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) v
  rw [charFun_apply_real] at h
  rw [show (fun t : ℝ => cexp ((t * v : ℝ) * I)) = fun t : ℝ => cexp (v * t * I) by
    ext t; push_cast; congr 1; ring, h]
  push_cast
  congr 1
  simp
  ring

lemma gaussian_cauchy_integral {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => 1 / (1 + b * t ^ 2)) (gaussianReal 0 1) ∧
    ∫ t : ℝ, 1 / (1 + b * t ^ 2) ∂gaussianReal 0 1 ≤ Real.pi / √b := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have e : ∀ t : ℝ, 1 / (1 + b * t ^ 2) = (1 + (√b * t) ^ 2)⁻¹ := fun t => by
    rw [mul_pow, Real.sq_sqrt hb.le, one_div]
  have hm : Measurable (fun t : ℝ => 1 / (1 + b * t ^ 2)) := by fun_prop
  constructor
  · refine .of_bound hm.aestronglyMeasurable 1 (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    have : 0 ≤ b * t ^ 2 := by positivity
    linarith
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [e]
    have hi : Integrable (fun t : ℝ => (1 + (√b * t) ^ 2)⁻¹) := integrable_inv_one_add_mul_sq hsb.ne'
    calc _ ≤ ∫ t : ℝ, (1 + (√b * t) ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg (.of_forall fun t => ?_) hi (.of_forall fun t => ?_)
          · exact smul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)
          · exact mul_le_of_le_one_left (by positivity) (pdf_le_one t)
      _ = _ := by rw [integral_univ_inv_one_add_mul_sq, abs_of_pos hsb]

set_option maxHeartbeats 2000000 in
/-- **Joint smoothing bound.**  When at least `8 m` coordinates are good, the posterior mass near
any point of the (score, energy) plane is `O(1 / m)`. -/
theorem smooth_box {P : ℝ} (hP : 0 < P) {h1 h2 : ℝ} (hh1 : 0 < h1) :
    ∃ K > 0, ∀ (n m : ℕ), 1 ≤ m → ∀ o : Fin n → ℝ × ℝ, 8 * m ≤ (goodSet h1 h2 o).card →
      ∀ c1 c2 : ℝ, ∫ g, Real.exp (blockScore P o g) *
        (Real.exp (-(blockScore P o g - c1) ^ 2 / 2) * Real.exp (-(energy g - c2) ^ 2 / 2))
          ∂gaussBlock P n ≤ K / m := by
  classical
  obtain ⟨k, hk, hgood⟩ := norm_postChar_good hP (h2 := h2) hh1
  refine ⟨Real.pi ^ 2 / k, by positivity, fun n m hm o ho c1 c2 => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set S := blockScore P o with hS
  have hSm : Measurable S := measurable_blockScore_left P o
  have hEm : Measurable (energy : (Fin n → ℝ) → ℝ) := measurable_energy
  -- integrability of the likelihood
  set B := ∑ i, (cfun P (o i).1 + (o i).2 ^ 2 / (2 * sfun P (o i).1)) with hB
  have hSB : ∀ g, S g ≤ B := fun g => Finset.sum_le_sum fun i _ => score_le P (g i) (o i)
  have iS : Integrable (fun g => Real.exp (S g)) (gaussBlock P n) :=
    .of_bound hSm.exp.aestronglyMeasurable (Real.exp B) (.of_forall fun g => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hSB g))
  -- block transform
  let Ψ : ℝ × ℝ → (Fin n → ℝ) → ℂ := fun p g =>
    cexp (((p.1 * (S g - c1) : ℝ) : ℂ) * I) * cexp (((p.2 * (energy g - c2) : ℝ) : ℂ) * I) *
      (Real.exp (S g) : ℝ)
  have hΨn : ∀ p g, ‖Ψ p g‖ = Real.exp (S g) := fun p g => by
    simp only [Ψ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  have hΨm : Measurable (Function.uncurry Ψ) := by
    simp only [Ψ, Function.uncurry_def]
    have a1 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ) => S p.2 := hSm.comp measurable_snd
    have a2 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ) => energy p.2 := hEm.comp measurable_snd
    have a3 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ) => p.1.1 := by fun_prop
    have a4 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ) => p.1.2 := by fun_prop
    exact (((Complex.measurable_ofReal.comp (a3.mul (a1.sub_const c1))).mul_const I).cexp.mul
      ((Complex.measurable_ofReal.comp (a4.mul (a2.sub_const c2))).mul_const I).cexp).mul
      (Complex.measurable_ofReal.comp a1.exp)
  set γ := (gaussianReal 0 1).prod (gaussianReal 0 1) with hγ
  have iΨ : Integrable (Function.uncurry Ψ) (γ.prod (gaussBlock P n)) := by
    have i1 : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => (1 : ℝ) * Real.exp (S p.2))
        (γ.prod (gaussBlock P n)) := (integrable_const (1 : ℝ)).mul_prod iS
    refine i1.mono' hΨm.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [one_mul]; exact (hΨn p.1 p.2).le
  have hswap := integral_integral_swap iΨ
  have hinner : ∀ g, ∫ p, Ψ p g ∂γ = ((Real.exp (S g) *
      (Real.exp (-(S g - c1) ^ 2 / 2) * Real.exp (-(energy g - c2) ^ 2 / 2)) : ℝ) : ℂ) := fun g => by
    simp only [Ψ]
    rw [integral_mul_const, hγ,
      integral_prod_mul (fun t : ℝ => cexp (((t * (S g - c1) : ℝ) : ℂ) * I))
        (fun t : ℝ => cexp (((t * (energy g - c2) : ℝ) : ℂ) * I)),
      gaussian_kernel, gaussian_kernel]
    push_cast; ring
  simp_rw [hinner] at hswap
  rw [integral_complex_ofReal] at hswap
  -- modulus of the block transform
  have hchar : ∀ p : ℝ × ℝ, ‖∫ g, Ψ p g ∂gaussBlock P n‖ ≤
      1 / (1 + m * k * p.1 ^ 2) * (1 / (1 + m * k * p.2 ^ 2)) := fun p => by
    obtain ⟨t, u⟩ := p
    have e1 : ∀ g, Ψ (t, u) g = cexp (((-(t * c1 + u * c2) : ℝ) : ℂ) * I) *
        ∏ i, cexp ((score P (g i) (o i) : ℂ) +
          ((t * score P (g i) (o i) + u * g i ^ 2 : ℝ) : ℂ) * I) := fun g => by
      rw [← Complex.exp_sum]
      simp only [Ψ, Complex.ofReal_exp]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      have a1 : (∑ i, (score P (g i) (o i) : ℂ)) = (S g : ℂ) := by
        rw [hS]; simp [blockScore]
      have a2 : (∑ i, ((t * score P (g i) (o i) + u * g i ^ 2 : ℝ) : ℂ)) =
          (t * S g + u * energy g : ℂ) := by
        rw [hS]; push_cast [blockScore, energy]
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      rw [a1, a2]; push_cast; ring
    have e2 : ∫ g, Ψ (t, u) g ∂gaussBlock P n =
        cexp (((-(t * c1 + u * c2) : ℝ) : ℂ) * I) * ∏ i, postChar P (o i) t u := by
      simp_rw [e1]
      rw [integral_const_mul]
      congr 1
      exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => gaussP P)
        (fun i (g : ℝ) => cexp ((score P g (o i) : ℂ) +
          ((t * score P g (o i) + u * g ^ 2 : ℝ) : ℂ) * I))
    rw [e2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    set r := 1 / (1 + k * (t ^ 2 + u ^ 2)) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_one (by positivity)]
      have : 0 ≤ k * (t ^ 2 + u ^ 2) := by positivity
      linarith
    have h4 : (∏ i, ‖postChar P (o i) t u‖) ^ 4 ≤ (r ^ (2 * m)) ^ 4 := by
      rw [← Finset.prod_pow]
      calc ∏ i, ‖postChar P (o i) t u‖ ^ 4 ≤ ∏ i, (if i ∈ goodSet h1 h2 o then r else 1) := by
            refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
            split_ifs with hi
            · simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact hgood (o i) hi.1 hi.2.1 hi.2.2 t u
            · exact pow_le_one₀ (norm_nonneg _) (norm_postChar_le_one hP _ _ _)
        _ = r ^ (goodSet h1 h2 o).card := by
            rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        _ ≤ r ^ (8 * m) := pow_le_pow_of_le_one hr0.le hr1 ho
        _ = _ := by rw [← pow_mul]; congr 1; ring
    have h5 : ∏ i, ‖postChar P (o i) t u‖ ≤ r ^ (2 * m) :=
      (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        (by norm_num)).1 h4
    refine h5.trans ?_
    have b1 : (1 + m * k * t ^ 2) ≤ (1 + k * t ^ 2) ^ m := by
      have := one_add_mul_le_pow (a := k * t ^ 2) (by
        have : 0 ≤ k * t ^ 2 := by positivity
        linarith) m
      linarith
    have b2 : (1 + m * k * u ^ 2) ≤ (1 + k * u ^ 2) ^ m := by
      have := one_add_mul_le_pow (a := k * u ^ 2) (by
        have : 0 ≤ k * u ^ 2 := by positivity
        linarith) m
      linarith
    have b3 : (1 + k * t ^ 2) * (1 + k * u ^ 2) ≤ (1 + k * (t ^ 2 + u ^ 2)) ^ 2 := by
      have : 0 ≤ k * t ^ 2 := by positivity
      have : 0 ≤ k * u ^ 2 := by positivity
      nlinarith
    rw [hr, div_pow, one_pow, div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    calc _ ≤ (1 + k * t ^ 2) ^ m * (1 + k * u ^ 2) ^ m := by gcongr
      _ = ((1 + k * t ^ 2) * (1 + k * u ^ 2)) ^ m := by rw [mul_pow]
      _ ≤ ((1 + k * (t ^ 2 + u ^ 2)) ^ 2) ^ m := by gcongr
      _ = _ := by rw [← pow_mul]
  obtain ⟨j1, j2⟩ := gaussian_cauchy_integral (b := m * k) (by positivity)
  have hbound : ‖∫ p, ∫ g, Ψ p g ∂gaussBlock P n ∂γ‖ ≤ (Real.pi / √(m * k)) ^ 2 := by
    refine (norm_integral_le_of_norm_le (j1.mul_prod j1) (.of_forall hchar)).trans ?_
    rw [integral_prod_mul (fun t : ℝ => 1 / (1 + m * k * t ^ 2))
      (fun t : ℝ => 1 / (1 + m * k * t ^ 2)), sq]
    have : 0 ≤ ∫ t : ℝ, 1 / (1 + m * k * t ^ 2) ∂gaussianReal 0 1 :=
      integral_nonneg fun t => by positivity
    gcongr
  rw [hswap, Complex.norm_real] at hbound
  refine (le_abs_self _).trans (hbound.trans_eq ?_)
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

set_option maxHeartbeats 2000000 in
/-- **Pairwise bound.**  An independent Gaussian word of energy in a window of constant width
exceeds the score `T` with probability at most `K exp (-T) / m`. -/
theorem pairwise_gauss {P : ℝ} (hP : 0 < P) {h1 h2 : ℝ} (hh1 : 0 < h1) :
    ∃ K > 0, ∀ (n m : ℕ), 1 ≤ m → ∀ o : Fin n → ℝ × ℝ, 8 * m ≤ (goodSet h1 h2 o).card →
      ∀ T : ℝ, (gaussBlock P n).real {g | T ≤ blockScore P o g ∧
        (n - 2) * P ≤ energy g ∧ energy g ≤ n * P} ≤ K / m * Real.exp (-T) := by
  obtain ⟨K, hK, hbox⟩ := smooth_box hP (h2 := h2) hh1
  set e0 := Real.exp ((1 + P ^ 2) / 2) with he0
  have he0p : 0 < e0 := Real.exp_pos _
  refine ⟨2 * (e0 * K), by positivity, fun n m hm o ho T => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set S := blockScore P o with hS
  have hSm : Measurable S := measurable_blockScore_left P o
  have hEm : Measurable (energy : (Fin n → ℝ) → ℝ) := measurable_energy
  let W : ℕ → Set (Fin n → ℝ) := fun j => {g | (T + j ≤ S g ∧ S g ≤ T + j + 1) ∧
    (n - 2) * P ≤ energy g ∧ energy g ≤ n * P}
  have hWm (j) : MeasurableSet (W j) :=
    ((measurableSet_le measurable_const hSm).inter (measurableSet_le hSm measurable_const)).inter
      ((measurableSet_le measurable_const hEm).inter (measurableSet_le hEm measurable_const))
  set B := e0 * K / m * Real.exp (-T) with hB
  have hB0 : 0 ≤ B := by positivity
  have hW (j : ℕ) : (gaussBlock P n).real (W j) ≤ B * Real.exp (-1) ^ j := by
    set f : (Fin n → ℝ) → ℝ := fun g => Real.exp (S g) *
        (Real.exp (-(S g - (T + j)) ^ 2 / 2) * Real.exp (-(energy g - (n - 1) * P) ^ 2 / 2)) with hf
    set BB := ∑ i, (cfun P (o i).1 + (o i).2 ^ 2 / (2 * sfun P (o i).1)) with hBB
    have hSB : ∀ g, S g ≤ BB := fun g => Finset.sum_le_sum fun i _ => score_le P (g i) (o i)
    have hf0 : ∀ g, 0 ≤ f g := fun g => by positivity
    have if' : Integrable f (gaussBlock P n) := by
      refine .of_bound (C := Real.exp BB) ?_ (.of_forall fun g => ?_)
      · have : Measurable f := by simp only [hf]; fun_prop
        exact this.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hf0 g)]
        have a1 : Real.exp (-(S g - (T + j)) ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (S g - (T + j))])
        have a2 : Real.exp (-(energy g - (n - 1) * P) ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (energy g - (n - 1) * P)])
        calc f g ≤ Real.exp BB * (1 * 1) := by
              simp only [hf]; gcongr; exact hSB g
          _ = _ := by ring
    have h1 : (gaussBlock P n).real (W j) ≤
        ∫ g, e0 * Real.exp (-(T + j)) * f g ∂gaussBlock P n := by
      rw [← integral_indicator_one (hWm j)]
      refine integral_mono_of_nonneg (.of_forall fun g => indicator_nonneg (fun _ _ => zero_le_one) _)
        (if'.const_mul _) (.of_forall fun g => ?_)
      by_cases hg : g ∈ W j
      · rw [indicator_of_mem hg]
        obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hg
        simp only [hf, Pi.one_apply, he0]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.one_le_exp
        have a1 : (S g - (T + j)) ^ 2 ≤ 1 := by nlinarith
        have a2 : (energy g - (n - 1) * P) ^ 2 ≤ P ^ 2 := by
          apply sq_le_sq'
          · linarith
          · linarith
        linarith
      · rw [indicator_of_notMem hg]; positivity
    refine h1.trans ?_
    rw [integral_const_mul]
    calc _ ≤ e0 * Real.exp (-(T + j)) * (K / m) := by
          gcongr; exact hbox n m hm o ho _ _
      _ = _ := by
          rw [← Real.exp_nat_mul, hB, show -(T + (j : ℝ)) = -T + j * (-1) by ring, Real.exp_add]
          ring
  have hcover : {g | T ≤ S g ∧ (n - 2) * P ≤ energy g ∧ energy g ≤ n * P} ⊆ ⋃ j, W j := by
    rintro g ⟨g1, g2, g3⟩
    refine mem_iUnion.2 ⟨⌊S g - T⌋₊, ⟨?_, ?_⟩, g2, g3⟩
    · linarith [Nat.floor_le (sub_nonneg.2 g1)]
    · linarith [Nat.lt_floor_add_one (S g - T)]
  have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hq1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le two_pos
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : Summable fun j : ℕ => B * Real.exp (-1) ^ j :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left B
  have h2 : (gaussBlock P n) (⋃ j, W j) ≤ ENNReal.ofReal (2 * B) := by
    calc _ ≤ ∑' j, (gaussBlock P n) (W j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (B * Real.exp (-1) ^ j) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hW j)
      _ = ENNReal.ofReal (∑' j : ℕ, B * Real.exp (-1) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith), mul_comm]
          gcongr
          rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h3 : (gaussBlock P n).real (⋃ j, W j) ≤ 2 * B :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  calc _ ≤ (gaussBlock P n).real (⋃ j, W j) := measureReal_mono hcover
    _ ≤ 2 * B := h3
    _ = _ := by rw [hB]; ring

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
