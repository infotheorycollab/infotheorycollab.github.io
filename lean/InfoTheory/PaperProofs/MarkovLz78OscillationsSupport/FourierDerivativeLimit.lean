import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv

/-! Fourier coefficients pass to the limit in the equation `f'' + f' = g`
for locally uniform limits of periodic translates. Polynomial blending on
one period cancels both endpoint terms before passing to the limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem mul_left_tendstoUniformlyOn_Icc {a b : ℝ} {F : ℕ → ℝ → ℂ} {f m : ℝ → ℂ}
    (hm : ContinuousOn m (Icc a b)) (hF : TendstoUniformlyOn F f atTop (Icc a b)) :
    TendstoUniformlyOn (fun n x => m x * F n x) (fun x => m x * f x) atTop (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hm.norm
  let B := max C 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF (ε / B) (div_pos hε hB)] with n hn
  intro x hx
  have hbound : ‖m x‖ ≤ B := (hC ⟨x, hx, rfl⟩).trans (by dsimp [B]; linarith [le_max_left C 0])
  have hd := hn x hx
  rw [dist_eq_norm] at hd ⊢
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ B * ‖f x - F n x‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ < ε := by rwa [mul_comm, ← lt_div_iff₀ hB]

private theorem tendsto_fourierCoeffOn_of_uniform {d : ℝ} (hd : 0 < d) (k : ℤ)
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hcont : ∀ n, ContinuousOn (F n) (Icc 0 d))
    (hF : TendstoUniformlyOn F f atTop (Icc 0 d)) :
    Tendsto (fun n => fourierCoeffOn hd (F n) k) atTop (𝓝 (fourierCoeffOn hd f k)) := by
  let m := fun x : ℝ => fourier (-k) (x : AddCircle d)
  have hm : Continuous m := (fourier (-k)).continuous.comp (AddCircle.continuous_mk' d)
  have h := mul_left_tendstoUniformlyOn_Icc hm.continuousOn hF
  have h' := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := volume) (a := 0) (b := d)
    (.of_forall fun n => by rw [uIcc_of_le hd.le]; exact hm.continuousOn.mul (hcont n))
    (by rwa [uIcc_of_le hd.le])
  simp_rw [fourierCoeffOn_zero_eq_integral hd]
  exact h'.const_smul (1 / d)

/-- Fourier coefficients are additive on continuous interval profiles. -/
theorem fourierCoeffOn_add_on_Icc {d : ℝ} (hd : 0 < d) (k : ℤ) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 d)) (hg : ContinuousOn g (Icc 0 d)) :
    fourierCoeffOn hd (fun x => f x + g x) k = fourierCoeffOn hd f k + fourierCoeffOn hd g k := by
  have hm : Continuous (fun x : ℝ => fourier (-k) (x : AddCircle d)) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' d)
  have hInt := intervalIntegral.integral_add (μ := volume)
    ((hm.continuousOn.mul hf).intervalIntegrable_of_Icc hd.le)
    ((hm.continuousOn.mul hg).intervalIntegrable_of_Icc hd.le)
  simp only [Pi.mul_apply] at hInt
  simp_rw [fourierCoeffOn_zero_eq_integral hd, mul_add]
  rw [hInt, smul_add]

private theorem cubic_cutoff_hasDerivatives (d x : ℝ) :
    let h := fun t : ℝ => ((3 * t ^ 2 / d ^ 2 - 2 * t ^ 3 / d ^ 3 : ℝ) : ℂ)
    let h₁ := fun t : ℝ => ((6 * t / d ^ 2 - 6 * t ^ 2 / d ^ 3 : ℝ) : ℂ)
    let h₂ := fun t : ℝ => ((6 / d ^ 2 - 12 * t / d ^ 3 : ℝ) : ℂ)
    HasDerivAt h (h₁ x) x ∧ HasDerivAt h₁ (h₂ x) x := by
  constructor
  · apply HasDerivAt.ofReal_comp
    convert ((((hasDerivAt_pow 2 x).const_mul 3).div_const (d ^ 2)).sub
      (((hasDerivAt_pow 3 x).const_mul 2).div_const (d ^ 3))) using 1 <;> ring
  · apply HasDerivAt.ofReal_comp
    convert ((((hasDerivAt_id x).const_mul 6).div_const (d ^ 2)).sub
      (((hasDerivAt_pow 2 x).const_mul 6).div_const (d ^ 3))) using 1
    · funext y
      simp only [Pi.sub_apply, id_eq]
    · ring

/-- If adjacent translates agree at both endpoints and their values and
ODE right-hand sides converge uniformly over one period, the limiting
values retain the second-plus-first derivative Fourier multiplier. -/
theorem fourierCoeffOn_second_add_first_of_uniform {d : ℝ} (hd : 0 < d) {k : ℤ} (hk : k ≠ 0)
    {F F₁ F₂ G : ℕ → ℝ → ℂ} {f g : ℝ → ℂ}
    (hF₁ : ∀ n x, HasDerivAt (F n) (F₁ n x) x)
    (hF₂ : ∀ n x, HasDerivAt (F₁ n) (F₂ n x) x)
    (hF₂cont : ∀ n, Continuous (F₂ n))
    (hG : ∀ n x, F₂ n x + F₁ n x = G n x)
    (hEnd : ∀ n, F n d = F (n + 1) 0) (hEnd₁ : ∀ n, F₁ n d = F₁ (n + 1) 0)
    (hlimF : TendstoUniformlyOn F f atTop (Icc 0 d))
    (hlimG : TendstoUniformlyOn G g atTop (Icc 0 d)) :
    let u : ℝ := 2 * Real.pi * (k : ℝ) / d
    fourierCoeffOn hd g k =
      (Complex.I * (u : ℂ)) * (1 + Complex.I * (u : ℂ)) * fourierCoeffOn hd f k := by
  let h := fun t : ℝ => ((3 * t ^ 2 / d ^ 2 - 2 * t ^ 3 / d ^ 3 : ℝ) : ℂ)
  let h₁ := fun t : ℝ => ((6 * t / d ^ 2 - 6 * t ^ 2 / d ^ 3 : ℝ) : ℂ)
  let h₂ := fun t : ℝ => ((6 / d ^ 2 - 12 * t / d ^ 3 : ℝ) : ℂ)
  let m : ℂ := Complex.I * ((2 * Real.pi * (k : ℝ) / d : ℝ) : ℂ)
  let D := fun n x => F n x - F (n + 1) x
  let blend := fun (A : ℕ → ℝ → ℂ) n x => h x * A n x + (1 - h x) * A (n + 1) x
  let Q := fun n x => h₁ x * D n x
  let Q₁ := fun n x => h₂ x * D n x + h₁ x * (F₁ n x - F₁ (n + 1) x)
  let E := fun n x => (h₁ x - h₂ x) * D n x
  have hh₀ : h 0 = 0 := by norm_num [h]
  have hhd : h d = 1 := by
    change ((3 * d ^ 2 / d ^ 2 - 2 * d ^ 3 / d ^ 3 : ℝ) : ℂ) = (1 : ℂ)
    exact_mod_cast (show 3 * d ^ 2 / d ^ 2 - 2 * d ^ 3 / d ^ 3 = 1 by field_simp [hd.ne'] <;> ring)
  have hh₁₀ : h₁ 0 = 0 := by norm_num [h₁]
  have hh₁d : h₁ d = 0 := by
    change ((6 * d / d ^ 2 - 6 * d ^ 2 / d ^ 3 : ℝ) : ℂ) = (0 : ℂ)
    exact_mod_cast (show 6 * d / d ^ 2 - 6 * d ^ 2 / d ^ 3 = 0 by field_simp [hd.ne'] <;> ring)
  have hder (x : ℝ) : HasDerivAt h (h₁ x) x := (cubic_cutoff_hasDerivatives d x).1
  have hder₁ (x : ℝ) : HasDerivAt h₁ (h₂ x) x := (cubic_cutoff_hasDerivatives d x).2
  have hFcont (n : ℕ) : Continuous (F n) := continuous_iff_continuousAt.2 fun x => (hF₁ n x).continuousAt
  have hF₁cont (n : ℕ) : Continuous (F₁ n) := continuous_iff_continuousAt.2 fun x => (hF₂ n x).continuousAt
  have hGcont (n : ℕ) : Continuous (G n) := by
    have he : G n = fun x => F₂ n x + F₁ n x := funext fun x => (hG n x).symm
    rw [he]
    exact (hF₂cont n).add (hF₁cont n)
  have hc (A : ℕ → ℝ → ℂ) (hA : ∀ n, Continuous (A n)) (n : ℕ) :
      Continuous (blend A n) := by dsimp only [blend]; fun_prop
  have hshift {A : ℕ → ℝ → ℂ} {a : ℝ → ℂ}
      (hA : TendstoUniformlyOn A a atTop (Icc 0 d)) :
      TendstoUniformlyOn (fun n x => A (n + 1) x) a atTop (Icc 0 d) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (tendsto_add_atTop_nat 1).eventually (Metric.tendstoUniformlyOn_iff.mp hA ε hε)
  have hlimBlend (A : ℕ → ℝ → ℂ) (a : ℝ → ℂ)
      (hA : TendstoUniformlyOn A a atTop (Icc 0 d)) :
      TendstoUniformlyOn (blend A) a atTop (Icc 0 d) := by
    have hs := hshift hA
    have ha := mul_left_tendstoUniformlyOn_Icc (m := h) (by dsimp only [h]; fun_prop) hA
    have hb := mul_left_tendstoUniformlyOn_Icc (m := fun x => 1 - h x) (by dsimp only [h]; fun_prop) hs
    exact (ha.add hb).congr_right fun x _ => by
      change h x * a x + (1 - h x) * a x = a x
      ring
  have hlimD : TendstoUniformlyOn D (0 : ℝ → ℂ) atTop (Icc 0 d) := by
    have hs := hshift hlimF
    exact (hlimF.sub hs).congr_right fun x _ => sub_self (f x)
  have hlimQ : TendstoUniformlyOn Q (0 : ℝ → ℂ) atTop (Icc 0 d) :=
    (mul_left_tendstoUniformlyOn_Icc (m := h₁) (by dsimp only [h₁]; fun_prop) hlimD).congr_right
      fun x _ => mul_zero (h₁ x)
  have hlimE : TendstoUniformlyOn E (0 : ℝ → ℂ) atTop (Icc 0 d) :=
    (mul_left_tendstoUniformlyOn_Icc (m := fun x => h₁ x - h₂ x) (by dsimp only [h₁, h₂]; fun_prop)
      hlimD).congr_right fun x _ => mul_zero (h₁ x - h₂ x)
  have hidentity (n : ℕ) : fourierCoeffOn hd (blend G n) k +
      2 * m * fourierCoeffOn hd (Q n) k + fourierCoeffOn hd (E n) k =
      m * (1 + m) * fourierCoeffOn hd (blend F n) k := by
    let Fblend₁ := fun x => blend F₁ n x + Q n x
    let Fblend₂ := fun x => blend F₂ n x + h₁ x * (F₁ n x - F₁ (n + 1) x) + Q₁ n x
    have hDiff (A A₁ : ℕ → ℝ → ℂ) (ha : ∀ n x, HasDerivAt (A n) (A₁ n x) x) (x : ℝ) :
        HasDerivAt (blend A n) (blend A₁ n x + h₁ x * (A n x - A (n + 1) x)) x := by
      convert ((hder x).mul (ha n x)).add (((hasDerivAt_const x (1 : ℂ)).sub (hder x)).mul (ha (n + 1) x))
        using 1 <;> simp only [blend, Pi.sub_apply] <;> ring
    have hQder (x : ℝ) : HasDerivAt (Q n) (Q₁ n x) x := by
      convert (hder₁ x).mul ((hF₁ n x).sub (hF₁ (n + 1) x)) using 1
    have h₁' (x : ℝ) : HasDerivAt (blend F n) (Fblend₁ x) x := hDiff F F₁ hF₁ x
    have h₂' (x : ℝ) : HasDerivAt Fblend₁ (Fblend₂ x) x := (hDiff F₁ F₂ hF₂ x).add (hQder x)
    have hQ₁cont : Continuous (Q₁ n) := by dsimp only [Q₁, D, h₁, h₂]; fun_prop
    have hFb₁cont : Continuous Fblend₁ := continuous_iff_continuousAt.2 fun x => (h₂' x).continuousAt
    have hFb₂cont : Continuous Fblend₂ := by
      dsimp only [Fblend₂]
      exact ((hc _ hF₂cont _).add (by dsimp only [h₁]; fun_prop)).add hQ₁cont
    have hEcont : Continuous (E n) := by dsimp only [E, D, h₁, h₂]; fun_prop
    have hp : blend F n d = blend F n 0 := by simp only [blend, hhd, hh₀, sub_self, one_mul,
      zero_mul, add_zero, sub_zero, zero_add, hEnd]
    have hp₁ : Fblend₁ d = Fblend₁ 0 := by simp only [Fblend₁, blend, Q, hhd, hh₀, hh₁₀, hh₁d,
      sub_self, one_mul, zero_mul, add_zero, sub_zero, zero_add, hEnd₁]
    have hpQ : Q n d = Q n 0 := by simp only [Q, hh₁d, hh₁₀, zero_mul]
    have hsum : (fun x => Fblend₂ x + Fblend₁ x) = fun x => blend G n x + 2 * Q₁ n x + E n x := by
      funext x
      dsimp only [Fblend₁, Fblend₂, blend, Q, Q₁, D, E]
      rw [← hG n x, ← hG (n + 1) x]
      ring
    have hMain := fourierCoeffOn_second_add_first hd hk (fun x _ => h₁' x) (fun x _ => h₂' x)
      (hFb₁cont.intervalIntegrable _ _) (hFb₂cont.intervalIntegrable _ _) hp hp₁
    have hQmult := fourierCoeffOn_deriv_periodic hd hk (fun x _ => hQder x)
      (hQ₁cont.intervalIntegrable _ _) hpQ
    have hContG : Continuous (blend G n) := hc _ hGcont n
    have hContQ : Continuous (fun x => 2 * Q₁ n x) := hQ₁cont.const_mul 2
    have hSplit₁ := fourierCoeffOn_add_on_Icc hd k
      (f := fun x => blend G n x + 2 * Q₁ n x) (hContG.add hContQ).continuousOn hEcont.continuousOn
    have hSplit₂ := fourierCoeffOn_add_on_Icc hd k (g := fun x => 2 * Q₁ n x) hContG.continuousOn hContQ.continuousOn
    rw [← fourierCoeffOn_add_on_Icc hd k hFb₂cont.continuousOn hFb₁cont.continuousOn, hsum,
      hSplit₁, hSplit₂, fourierCoeffOn.const_mul, hQmult] at hMain
    have hm : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (d : ℂ) = m := by dsimp only [m]; push_cast; ring
    rw [hm] at hMain
    convert hMain using 1 <;> dsimp only [m] <;> ring
  have hFc := tendsto_fourierCoeffOn_of_uniform hd k (fun n => (hc _ hFcont n).continuousOn) (hlimBlend F f hlimF)
  have hGc := tendsto_fourierCoeffOn_of_uniform hd k (fun n => (hc _ hGcont n).continuousOn) (hlimBlend G g hlimG)
  have hQc := tendsto_fourierCoeffOn_of_uniform hd k (fun n => (show Continuous (Q n) by dsimp only [Q, h₁, D]; fun_prop).continuousOn) hlimQ
  have hEc := tendsto_fourierCoeffOn_of_uniform hd k (fun n => (show Continuous (E n) by dsimp only [E, h₁, h₂, D]; fun_prop).continuousOn) hlimE
  have hleft := (hGc.add (hQc.const_mul (2 * m))).add hEc
  have hright := (hFc.const_mul (m * (1 + m))).congr' (.of_forall fun n => (hidentity n).symm)
  have heq := tendsto_nhds_unique hleft hright
  simp only [fourierCoeffOn_zero_eq_integral hd, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero,
    smul_zero, mul_zero, add_zero] at heq
  simpa only [m, fourierCoeffOn_zero_eq_integral hd] using heq

end InfoTheory.PaperProofs.MarkovLz78Oscillations
