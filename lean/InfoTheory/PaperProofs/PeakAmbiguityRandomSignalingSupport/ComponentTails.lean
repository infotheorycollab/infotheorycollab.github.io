import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Uniform Component Tails via Hoeffding Chord Bound and Decoupling (Appendix A)

This module proves the uniform sub-Gaussian tail bound in Appendix A of `main.tex`:
1. Elementary inequality `cosh y ≤ exp(y² / 2)` and Hoeffding's chord bound for centered
   bounded finite-support variables.
2. Product MGF bounds for diagonal energy sums `∑_i H_{ii} (|s_i|² - 1)` and linear complex
   sums `∑_i Re(a_i s_i)` under `μ.payloadMeasure N`.
3. Exact decoupling identity for off-diagonal Hermitian quadratic forms over uniform random
   subsets `I ⊆ Fin N`.
4. Uniform sub-Gaussian tail bound `P(|Re(sᴴ H s)| / √N > u) ≤ 4 exp(-c u²)` for every
   traceless Hermitian contraction `H`, with `c = 1 / (64 (b² + 1)²)` depending only on `μ`.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Hoeffding Chord Bound -/

/-- Elementary inequality `cosh y ≤ exp(y² / 2)` for all real `y`. -/
lemma cosh_le_exp_half_sq (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  suffices h : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · rw [← Real.cosh_neg, ← neg_sq y]
      exact h (-y) (neg_nonneg.mpr hy)
  intro x hx
  -- Show f(x) = x²/2 - log(cosh x) ≥ 0 for x ≥ 0, via f'(x) = x - tanh x ≥ 0
  let f : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (Real.cosh t)
  have hcosh_pos : ∀ t : ℝ, 0 < Real.cosh t := Real.cosh_pos
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t - Real.sinh t / Real.cosh t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (hp.div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t :=
      (Real.hasDerivAt_cosh t).log (hcosh_pos t).ne'
    exact h1.fun_sub h2
  have hdiff_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sinh t / Real.cosh t := by
    intro t ht
    rw [sub_nonneg, div_le_iff₀ (hcosh_pos t)]
    -- Show g(t) = t * cosh t - sinh t ≥ 0 for t ≥ 0; g'(t) = t * sinh t ≥ 0
    let g : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => u * Real.cosh u) (1 * Real.cosh s + s * Real.sinh s) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
      exact (h1.fun_sub (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [interior_Ici] at hs
      rw [(hg_deriv s).deriv]
      exact mul_nonneg (le_of_lt hs) (Real.sinh_nonneg_iff.mpr (le_of_lt hs))
    have hg0 : g 0 = 0 := by simp [g]
    have := hg_mono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    rw [hg0] at this
    dsimp [g] at this
    linarith
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    exact hdiff_nonneg t (le_of_lt ht)
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by
    rw [← hf0]
    exact hf_mono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  have hlog : Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by dsimp [f] at hfx; linarith
  calc Real.cosh x = Real.exp (Real.log (Real.cosh x)) := (Real.exp_log (hcosh_pos x)).symm
    _ ≤ Real.exp (x ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- Hoeffding's chord bound for a centered bounded finite-support distribution:
if `∑ w_c = 1`, `∑ w_c X_c = 0`, and `|X_c| ≤ B`, then `∑ w_c exp(t X_c) ≤ exp(t² B² / 2)`. -/
lemma hoeffding_chord_bound {α : Type*} {S : Finset α} {w X : α → ℝ} {B : ℝ}
    (hw_nn : ∀ c ∈ S, 0 ≤ w c) (hw_sum : ∑ c ∈ S, w c = 1)
    (hmean : ∑ c ∈ S, w c * X c = 0) (hB : 0 ≤ B) (hbound : ∀ c ∈ S, |X c| ≤ B) (t : ℝ) :
    ∑ c ∈ S, w c * Real.exp (t * X c) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hX0 : ∀ c ∈ S, X c = 0 := fun c hc => abs_nonpos_iff.mp (hbound c hc)
    have hsum : ∑ c ∈ S, w c * Real.exp (t * X c) = 1 := by
      calc ∑ c ∈ S, w c * Real.exp (t * X c)
          = ∑ c ∈ S, w c := Finset.sum_congr rfl fun c hc => by simp [hX0 c hc]
        _ = 1 := hw_sum
    simp [hsum]
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hchord : ∀ c ∈ S,
        Real.exp (t * X c) ≤
          ((B - X c) / (2 * B)) * Real.exp (-t * B) + ((B + X c) / (2 * B)) * Real.exp (t * B) := by
      intro c hc
      have hXc := abs_le.mp (hbound c hc)
      have ha : 0 ≤ (B - X c) / (2 * B) := div_nonneg (by linarith [hXc.2]) (by positivity)
      have hb : 0 ≤ (B + X c) / (2 * B) := div_nonneg (by linarith [hXc.1]) (by positivity)
      have hab : (B - X c) / (2 * B) + (B + X c) / (2 * B) = 1 := by field_simp [hBpos.ne']; ring
      have hcomb : ((B - X c) / (2 * B)) * (-t * B) + ((B + X c) / (2 * B)) * (t * B) = t * X c := by
        field_simp [hBpos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (-t * B)) (Set.mem_univ (t * B)) ha hb hab
      simpa only [smul_eq_mul, hcomb] using hconv
    calc ∑ c ∈ S, w c * Real.exp (t * X c)
        ≤ ∑ c ∈ S, w c * (((B - X c) / (2 * B)) * Real.exp (-t * B) +
            ((B + X c) / (2 * B)) * Real.exp (t * B)) :=
          Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hchord c hc) (hw_nn c hc)
      _ = Real.cosh (t * B) := by
          have hlin : ∑ c ∈ S, w c * (((B - X c) / (2 * B)) * Real.exp (-t * B) +
                ((B + X c) / (2 * B)) * Real.exp (t * B)) =
              ((Real.exp (t * B) + Real.exp (-t * B)) / 2) * (∑ c ∈ S, w c) +
              ((Real.exp (t * B) - Real.exp (-t * B)) / (2 * B)) * (∑ c ∈ S, w c * X c) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            field_simp [hBpos.ne']
            ring
          rw [hlin, hw_sum, hmean, mul_one, mul_zero, add_zero, Real.cosh_eq]
          ring_nf
      _ ≤ Real.exp ((t * B) ^ 2 / 2) := cosh_le_exp_half_sq (t * B)
      _ = Real.exp (t ^ 2 * B ^ 2 / 2) := by rw [mul_pow]

/-! ### 2. Product Expectation and MGF Bounds under `μ.payloadMeasure N` -/

/-- `μ.payloadMeasure N` is the finite weighted sum of Dirac masses on `μ.payloadSupp N`. -/
lemma payloadMeasure_eq_sum_dirac (μ : SymbolLaw) (N : ℕ) :
    μ.payloadMeasure N =
      Measure.sum fun s : μ.payloadSupp N =>
        ENNReal.ofReal (μ.payloadWeight N s.1) • Measure.dirac s.1 := by
  classical
  unfold SymbolLaw.payloadMeasure
  refine Measure.pi_eq (μ := fun _ : Fin N => μ.toMeasure) fun A hA => ?_
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hA), tsum_fintype, Finset.univ_eq_attach]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hA)]
  have hterm : ∀ s : μ.payloadSupp N,
      ENNReal.ofReal (μ.payloadWeight N s.1) *
        Set.indicator (Set.univ.pi A) 1 s.1 =
      ENNReal.ofReal (∏ i : Fin N, if s.1 i ∈ A i then μ.weight (s.1 i) else 0) := by
    intro s
    by_cases hs : s.1 ∈ Set.univ.pi A
    · simp only [Set.indicator_of_mem hs, Pi.one_apply, mul_one]
      congr 1
      unfold SymbolLaw.payloadWeight
      refine Finset.prod_congr rfl fun i _ => by simp [hs i trivial]
    · simp only [Set.indicator_of_notMem hs, mul_zero]
      have hex : ∃ i : Fin N, s.1 i ∉ A i := by
        by_contra hall; push Not at hall; exact hs (fun i _ => hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (∏ i : Fin N, if s.1 i ∈ A i then μ.weight (s.1 i) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [h0, ENNReal.ofReal_zero]
  simp_rw [hterm]
  rw [Finset.sum_attach (s := μ.payloadSupp N)
    (f := fun s => ENNReal.ofReal (∏ i : Fin N, if s i ∈ A i then μ.weight (s i) else 0))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Finset.prod_nonneg fun i _ => by
    split_ifs <;> [exact μ.weight_nonneg _; exact le_refl 0])]
  rw [SymbolLaw.payloadSupp,
    ← Finset.prod_univ_sum (t := fun _ : Fin N => μ.supp)
      (f := fun i c => if c ∈ A i then μ.weight c else 0),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.sum_nonneg fun c _ => by
      split_ifs <;> [exact μ.weight_nonneg c; exact le_refl 0])]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold SymbolLaw.toMeasure
  rw [Measure.sum_apply _ (hA i), tsum_fintype, Finset.univ_eq_attach]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA i)]
  have hcoord : ∀ c : μ.supp,
      ENNReal.ofReal (μ.weight c.1) * Set.indicator (A i) 1 c.1 =
      ENNReal.ofReal (if c.1 ∈ A i then μ.weight c.1 else 0) := by
    intro c
    by_cases hc : c.1 ∈ A i <;> simp [hc]
  simp_rw [hcoord]
  rw [Finset.sum_attach (s := μ.supp)
    (f := fun c => ENNReal.ofReal (if c ∈ A i then μ.weight c else 0)),
    ← ENNReal.ofReal_sum_of_nonneg (fun c _ => by split_ifs <;> [exact μ.weight_nonneg c; exact le_refl 0])]

/-- Expectation of a function of a payload `Fin N → ℂ` under `μ.payloadMeasure N` equals the
finite weighted sum over `μ.payloadSupp N`. -/
lemma integral_payloadMeasure {μ : SymbolLaw} {N : ℕ} (f : (Fin N → ℂ) → ℝ) :
    ∫ s, f s ∂(μ.payloadMeasure N) = ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s * f s := by
  rw [payloadMeasure_eq_sum_dirac]
  have hint : Integrable f
      (Measure.sum fun s : μ.payloadSupp N =>
        ENNReal.ofReal (μ.payloadWeight N s.1) • Measure.dirac s.1) := by
    rw [integrable_sum_measure_iff]
    exact ⟨fun s => (integrable_dirac (by simp)).smul_measure (by simp), Summable.of_finite⟩
  rw [integral_sum_measure hint, tsum_fintype, Finset.univ_eq_attach]
  have hterm : ∀ s : μ.payloadSupp N,
      ∫ x, f x ∂(ENNReal.ofReal (μ.payloadWeight N s.1) • Measure.dirac s.1) =
        μ.payloadWeight N s.1 * f s.1 := by
    intro s
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (μ.payloadWeight_nonneg N s.1),
      smul_eq_mul]
  simp_rw [hterm]
  exact Finset.sum_attach (s := μ.payloadSupp N) (f := fun s => μ.payloadWeight N s * f s)

/-! ### 3. Product MGF Bounds (Direct Finite-Sum Form) -/

/-- Exact product formula for MGF of a sum of coordinate functions over `μ.payloadSupp N`. -/
lemma sum_payloadWeight_exp_sum {μ : SymbolLaw} {N : ℕ} (g : Fin N → ℂ → ℝ) :
    ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s * Real.exp (∑ i : Fin N, g i (s i)) =
      ∏ i : Fin N, ∑ c ∈ μ.supp, μ.weight c * Real.exp (g i c) := by
  unfold SymbolLaw.payloadSupp SymbolLaw.payloadWeight
  simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]

/-- MGF bound for a diagonal energy sum `∑_i c_i (|s_i|² - 1)` over `μ.payloadSupp N`. -/
lemma mgf_diag_sum_le {μ : SymbolLaw} {N : ℕ} (c : Fin N → ℝ) (t : ℝ) :
    ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
        Real.exp (t * ∑ i : Fin N, c i * (‖s i‖ ^ 2 - 1)) ≤
      Real.exp (t ^ 2 * (μ.maxModulus ^ 2 + 1) ^ 2 * (∑ i : Fin N, (c i) ^ 2) / 2) := by
  have hrew : ∀ s : Fin N → ℂ,
      t * ∑ i : Fin N, c i * (‖s i‖ ^ 2 - 1) = ∑ i : Fin N, (t * c i) * (‖s i‖ ^ 2 - 1) := by
    intro s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hrew]
  rw [sum_payloadWeight_exp_sum (fun i z => (t * c i) * (‖z‖ ^ 2 - 1))]
  have hcoord : ∀ i : Fin N,
      ∑ z ∈ μ.supp, μ.weight z * Real.exp ((t * c i) * (‖z‖ ^ 2 - 1)) ≤
        Real.exp ((t * c i) ^ 2 * (μ.maxModulus ^ 2 + 1) ^ 2 / 2) := by
    intro i
    refine hoeffding_chord_bound (fun z _ => μ.weight_nonneg z) μ.sum_weight ?_ (by positivity) ?_ (t * c i)
    · have hsub : ∑ z ∈ μ.supp, μ.weight z * (‖z‖ ^ 2 - 1) =
          (∑ z ∈ μ.supp, μ.weight z * ‖z‖ ^ 2) - ∑ z ∈ μ.supp, μ.weight z := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hsub, μ.unit_power, μ.sum_weight, sub_self]
    · intro z hz
      have hnorm : ‖z‖ ≤ μ.maxModulus := μ.norm_le_maxModulus hz
      have hsq : ‖z‖ ^ 2 ≤ μ.maxModulus ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖z‖, sq_nonneg μ.maxModulus]
  calc ∏ i : Fin N, ∑ z ∈ μ.supp, μ.weight z * Real.exp ((t * c i) * (‖z‖ ^ 2 - 1))
      ≤ ∏ i : Fin N, Real.exp ((t * c i) ^ 2 * (μ.maxModulus ^ 2 + 1) ^ 2 / 2) := by
        gcongr with i
        · intro i _
          exact Finset.sum_nonneg fun z _ => mul_nonneg (μ.weight_nonneg z) (Real.exp_nonneg _)
        · exact hcoord i
    _ = Real.exp (∑ i : Fin N, (t * c i) ^ 2 * (μ.maxModulus ^ 2 + 1) ^ 2 / 2) := by
        rw [← Real.exp_sum]
    _ = Real.exp (t ^ 2 * (μ.maxModulus ^ 2 + 1) ^ 2 * (∑ i : Fin N, (c i) ^ 2) / 2) := by
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- MGF bound for a linear complex sum `∑_i Re(a_i s_i)` over `μ.payloadSupp N`. -/
lemma mgf_linear_re_sum_le {μ : SymbolLaw} {N : ℕ} (a : Fin N → ℂ) (t : ℝ) :
    ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
        Real.exp (t * ∑ i : Fin N, (a i * s i).re) ≤
      Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ i : Fin N, ‖a i‖ ^ 2) / 2) := by
  have hrew : ∀ s : Fin N → ℂ,
      t * ∑ i : Fin N, (a i * s i).re = ∑ i : Fin N, t * (a i * s i).re := by
    intro s; rw [Finset.mul_sum]
  simp_rw [hrew]
  rw [sum_payloadWeight_exp_sum (fun i z => t * (a i * z).re)]
  have hcoord : ∀ i : Fin N,
      ∑ z ∈ μ.supp, μ.weight z * Real.exp (t * (a i * z).re) ≤
        Real.exp (t ^ 2 * (‖a i‖ * μ.maxModulus) ^ 2 / 2) := by
    intro i
    refine hoeffding_chord_bound (fun z _ => μ.weight_nonneg z) μ.sum_weight ?_
      (mul_nonneg (norm_nonneg _) μ.maxModulus_pos.le) ?_ t
    · have hlin : ∑ z ∈ μ.supp, μ.weight z * (a i * z).re =
          (a i).re * (∑ z ∈ μ.supp, μ.weight z * z.re) -
          (a i).im * (∑ z ∈ μ.supp, μ.weight z * z.im) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => by simp [Complex.mul_re]; ring
      rw [hlin, μ.expect_re_zero, μ.expect_im_zero, mul_zero, mul_zero, sub_self]
    · intro z hz
      calc |(a i * z).re| ≤ ‖a i * z‖ := Complex.abs_re_le_norm _
        _ = ‖a i‖ * ‖z‖ := norm_mul _ _
        _ ≤ ‖a i‖ * μ.maxModulus := mul_le_mul_of_nonneg_left (μ.norm_le_maxModulus hz) (norm_nonneg _)
  calc ∏ i : Fin N, ∑ z ∈ μ.supp, μ.weight z * Real.exp (t * (a i * z).re)
      ≤ ∏ i : Fin N, Real.exp (t ^ 2 * (‖a i‖ * μ.maxModulus) ^ 2 / 2) := by
        gcongr with i
        · intro i _
          exact Finset.sum_nonneg fun z _ => mul_nonneg (μ.weight_nonneg z) (Real.exp_nonneg _)
        · exact hcoord i
    _ = Real.exp (∑ i : Fin N, t ^ 2 * (‖a i‖ * μ.maxModulus) ^ 2 / 2) := by
        rw [← Real.exp_sum]
    _ = Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ i : Fin N, ‖a i‖ ^ 2) / 2) := by
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring

/-! ### 4. Decoupling Identity and Off-Diagonal Quadratic Form MGF (Appendix A) -/

/-- Combinatorial identity: for distinct `i ≠ j` in `Fin N`, exactly `2^(N - 2)` subsets
`I ⊆ Fin N` satisfy `i ∈ I ∧ j ∉ I`, so `4 * #{I | i ∈ I ∧ j ∉ I} = 2^N`. -/
lemma four_mul_card_subsets_mem_notMem {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    4 * ((Finset.univ : Finset (Fin N)).powerset.filter (fun I => i ∈ I ∧ j ∉ I)).card = 2 ^ N := by
  let rest : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hbij : ((Finset.univ : Finset (Fin N)).powerset.filter (fun I => i ∈ I ∧ j ∉ I)).card =
      rest.powerset.card := by
    refine Finset.card_bij (fun I _ => I.erase i) ?_ ?_ ?_
    · intro I hI
      obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hI
      rw [Finset.mem_powerset]
      intro x hx
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      have hxI : x ∈ I := (Finset.mem_erase.mp hx).2
      have hxj : x ≠ j := fun h => hj (h ▸ hxI)
      exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
    · intro I₁ hI₁ I₂ hI₂ heq
      have hi₁ := (Finset.mem_filter.mp hI₁).2.1
      have hi₂ := (Finset.mem_filter.mp hI₂).2.1
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
    · intro J hJ
      have hJsub : J ⊆ rest := Finset.mem_powerset.mp hJ
      have hiJ : i ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hJsub h)).2).1 rfl
      have hjJ : j ∉ J := fun h => (Finset.mem_erase.mp (hJsub h)).1 rfl
      refine ⟨insert i J, ?_, Finset.erase_insert hiJ⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_insert_self i J, fun h => ?_⟩
      rcases Finset.mem_insert.mp h with hji | hj'
      · exact hij hji.symm
      · exact hjJ hj'
  rw [hbij, Finset.card_powerset]
  have hcard_rest : rest.card + 2 = N := by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h1 : rest.card + 1 = ((Finset.univ : Finset (Fin N)).erase i).card :=
      Finset.card_erase_add_one hj_mem
    have h2 : ((Finset.univ : Finset (Fin N)).erase i).card + 1 = (Finset.univ : Finset (Fin N)).card :=
      Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  calc 4 * 2 ^ rest.card = 2 ^ 2 * 2 ^ rest.card := by norm_num
    _ = 2 ^ (rest.card + 2) := by rw [← pow_add, add_comm]
    _ = 2 ^ N := by rw [hcard_rest]

/-- Exact decoupling identity for an off-diagonal quadratic form:
`Re(sᴴ (O H) s) = (4 / 2^N) ∑_{I ⊆ Fin N} Re(∑_{i ∈ I, j ∉ I} conj(s_i) H_{ij} s_j)`. -/
lemma decoupling_identity {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℂ) :
    (dotProduct (star s) ((offDiagMat H).mulVec s)).re =
      (4 / (2 : ℝ) ^ N) *
        ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset,
          (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re := by
  have h2N_ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  -- Expand both sides as sums over (i, j)
  have hlhs : (dotProduct (star s) ((offDiagMat H).mulVec s)).re =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (star (s i) * H i j * s j).re else 0 := by
    simp only [dotProduct, Matrix.mulVec, offDiagMat, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, mul_assoc]
  have hrhs_inner : ∀ I : Finset (Fin N),
      (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re =
        ∑ i : Fin N, ∑ j : Fin N, if i ∈ I ∧ j ∉ I then (star (s i) * H i j * s j).re else 0 := by
    intro I
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    symm
    have hsplit_i : ∀ i : Fin N,
        (∑ j : Fin N, if i ∈ I ∧ j ∉ I then (star (s i) * H i j * s j).re else 0) =
        if i ∈ I then ∑ j ∈ Iᶜ, (star (s i) * H i j * s j).re else 0 := by
      intro i
      by_cases hi : i ∈ I
      · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter]
        congr 1; ext j; simp
      · simp [hi]
    simp_rw [hsplit_i]
    rw [← Finset.sum_filter]
    congr 1; ext i; simp
  simp_rw [hrhs_inner]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)).powerset) (t := Finset.univ)]
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have h0 : ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset,
        (if i ∈ I ∧ i ∉ I then (star (s i) * H i i * s i).re else 0) = 0 :=
      Finset.sum_eq_zero fun I _ => by simp
    rw [h0, mul_zero]
  · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (4 : ℝ) * (((Finset.univ : Finset (Fin N)).powerset.filter
        (fun I => i ∈ I ∧ j ∉ I)).card : ℝ) = (2 : ℝ) ^ N := by
      exact_mod_cast four_mul_card_subsets_mem_notMem hij
    calc (star (s i) * H i j * s j).re
        = ((2 : ℝ) ^ N / (2 : ℝ) ^ N) * (star (s i) * H i j * s j).re := by
            rw [div_self h2N_ne, one_mul]
      _ = (4 / (2 : ℝ) ^ N) *
            ((((Finset.univ : Finset (Fin N)).powerset.filter (fun I => i ∈ I ∧ j ∉ I)).card : ℝ) *
              (star (s i) * H i j * s j).re) := by
            rw [← hcard]; ring

/-- Uniform off-diagonal quadratic form MGF bound (Appendix A): for any contraction `H`
(`∀ v, ∑ i, ‖(H.mulVec v) i‖² ≤ ∑ i, ‖v i‖²`) and any `t : ℝ`,
`E[exp(t Re(sᴴ (O H) s))] ≤ exp(8 t² b⁴ N)`. -/
lemma mgf_offdiag_quadForm_le {μ : SymbolLaw} {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH_op : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖H.mulVec v i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (t : ℝ) :
    ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
        Real.exp (t * (dotProduct (star s) ((offDiagMat H).mulVec s)).re) ≤
      Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) := by
  let P := (Finset.univ : Finset (Fin N)).powerset
  have hP_card : (P.card : ℝ) = (2 : ℝ) ^ N := by
    simp [P]
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  -- Step 1: Decoupling + finite Jensen over uniform subsets I ∈ P
  have hjensen : ∀ s : Fin N → ℂ,
      Real.exp (t * (dotProduct (star s) ((offDiagMat H).mulVec s)).re) ≤
        ((2 : ℝ) ^ N)⁻¹ * ∑ I ∈ P,
          Real.exp (4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re) := by
    intro s
    rw [decoupling_identity H s]
    have hrew : t * ((4 / (2 : ℝ) ^ N) * ∑ I ∈ P, (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re) =
        ∑ I ∈ P, ((2 : ℝ) ^ N)⁻¹ * (4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hrew]
    have hconv := convexOn_exp.map_sum_le (t := P)
      (w := fun _ => ((2 : ℝ) ^ N)⁻¹)
      (p := fun I => 4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re)
      (fun _ _ => by positivity)
      (by simp [hP_card])
      (fun _ _ => Set.mem_univ _)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hconv
  -- Step 2: For each fixed subset I ∈ P, condition on s|_{Iᶜ} and apply Hoeffding to s|_I
  have hfixedI : ∀ I ∈ P,
      ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
          Real.exp (4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re) ≤
        Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) := by
    intro I _
    -- Biject payloadSupp N with (I → μ.supp) × (Iᶜ → μ.supp) via Finset.sum_bij / product split
    let eI : (Fin N → ℂ) ≃ ({i // i ∈ I} → ℂ) × ({j // j ∈ Iᶜ} → ℂ) :=
      { toFun := fun s => (fun i => s i.1, fun j => s j.1)
        invFun := fun p k => if hk : k ∈ I then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩
        left_inv := fun s => by ext k; by_cases hk : k ∈ I <;> simp [hk]
        right_inv := fun p => by
          ext ⟨k, hk⟩
          · simp [hk]
          · have hnot : k ∉ I := Finset.mem_compl.mp hk
            simp [hnot] }
    let S₁ : Finset ({i // i ∈ I} → ℂ) := Fintype.piFinset fun _ => μ.supp
    let S₂ : Finset ({j // j ∈ Iᶜ} → ℂ) := Fintype.piFinset fun _ => μ.supp
    have hsplit_sum :
        ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
            Real.exp (4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re) =
        ∑ s₂ ∈ S₂, (∏ j : {j // j ∈ Iᶜ}, μ.weight (s₂ j)) *
          (∑ s₁ ∈ S₁, (∏ i : {i // i ∈ I}, μ.weight (s₁ i)) *
            Real.exp (∑ i : {i // i ∈ I},
              4 * t * (star (s₁ i) * (∑ j : {j // j ∈ Iᶜ}, H i.1 j.1 * s₂ j)).re)) := by
      have hbij : ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
            Real.exp (4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re) =
          ∑ p ∈ S₁ ×ˢ S₂,
            (∏ i : {i // i ∈ I}, μ.weight (p.1 i)) * (∏ j : {j // j ∈ Iᶜ}, μ.weight (p.2 j)) *
              Real.exp (∑ i : {i // i ∈ I},
                4 * t * (star (p.1 i) * (∑ j : {j // j ∈ Iᶜ}, H i.1 j.1 * p.2 j)).re) := by
        refine Finset.sum_bij (fun s _ => eI s) ?_ ?_ ?_ ?_
        · intro s hs
          rw [SymbolLaw.payloadSupp, Fintype.mem_piFinset] at hs
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => hs i.1,
            Fintype.mem_piFinset.mpr fun j => hs j.1⟩
        · intro s₁ _ s₂ _ h; exact eI.injective h
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          rw [Fintype.mem_piFinset] at hp1 hp2
          refine ⟨eI.symm p, ?_, eI.apply_symm_apply p⟩
          rw [SymbolLaw.payloadSupp, Fintype.mem_piFinset]
          intro k
          by_cases hk : k ∈ I
          · simp [eI, hk, hp1 ⟨k, hk⟩]
          · simp [eI, hk, hp2 ⟨k, Finset.mem_compl.mpr hk⟩]
        · intro s _
          have hw : μ.payloadWeight N s =
              (∏ i : {i // i ∈ I}, μ.weight (s i.1)) * (∏ j : {j // j ∈ Iᶜ}, μ.weight (s j.1)) := by
            unfold SymbolLaw.payloadWeight
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => k ∈ I)]
            congr 1
            · rw [Finset.prod_coe_sort I (fun k => μ.weight (s k))]
              congr 1; ext k; simp
            · rw [Finset.prod_coe_sort Iᶜ (fun k => μ.weight (s k))]
              congr 1; ext k; simp
          have hexp : 4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re =
              ∑ i : {i // i ∈ I},
                4 * t * (star (s i.1) * (∑ j : {j // j ∈ Iᶜ}, H i.1 j.1 * s j.1)).re := by
            rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_coe_sort I]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 2
            rw [Finset.mul_sum, ← Finset.sum_coe_sort Iᶜ]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hw, hexp]
          rfl
      rw [hbij, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ => by ring
    rw [hsplit_sum]
    -- Bound inner sum over s₁ ∈ S₁ for each fixed s₂ ∈ S₂
    have hinner_le : ∀ s₂ ∈ S₂,
        ∑ s₁ ∈ S₁, (∏ i : {i // i ∈ I}, μ.weight (s₁ i)) *
            Real.exp (∑ i : {i // i ∈ I},
              4 * t * (star (s₁ i) * (∑ j : {j // j ∈ Iᶜ}, H i.1 j.1 * s₂ j)).re) ≤
          Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) := by
      intro s₂ hs₂
      let a : {i // i ∈ I} → ℂ := fun i => ∑ j : {j // j ∈ Iᶜ}, H i.1 j.1 * s₂ j
      have hprod : ∑ s₁ ∈ S₁, (∏ i : {i // i ∈ I}, μ.weight (s₁ i)) *
            Real.exp (∑ i : {i // i ∈ I}, 4 * t * (star (s₁ i) * a i).re) =
          ∏ i : {i // i ∈ I}, ∑ z ∈ μ.supp, μ.weight z * Real.exp (4 * t * (star z * a i).re) := by
        simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
        exact (Finset.prod_univ_sum (t := fun _ : {i // i ∈ I} => μ.supp)
          (f := fun i z => μ.weight z * Real.exp (4 * t * (star z * a i).re))).symm
      rw [hprod]
      have hcoord : ∀ i : {i // i ∈ I},
          ∑ z ∈ μ.supp, μ.weight z * Real.exp (4 * t * (star z * a i).re) ≤
            Real.exp ((4 * t) ^ 2 * (‖a i‖ * μ.maxModulus) ^ 2 / 2) := by
        intro i
        refine hoeffding_chord_bound (fun z _ => μ.weight_nonneg z) μ.sum_weight ?_
          (mul_nonneg (norm_nonneg _) μ.maxModulus_pos.le) ?_ (4 * t)
        · have hlin : ∑ z ∈ μ.supp, μ.weight z * (star z * a i).re =
              (a i).re * (∑ z ∈ μ.supp, μ.weight z * z.re) +
              (a i).im * (∑ z ∈ μ.supp, μ.weight z * z.im) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => by
              simp [Complex.mul_re]; ring
          rw [hlin, μ.expect_re_zero, μ.expect_im_zero, mul_zero, mul_zero, add_zero]
        · intro z hz
          calc |(star z * a i).re| ≤ ‖star z * a i‖ := Complex.abs_re_le_norm _
            _ = ‖z‖ * ‖a i‖ := by rw [norm_mul, norm_star]
            _ ≤ μ.maxModulus * ‖a i‖ := mul_le_mul_of_nonneg_right (μ.norm_le_maxModulus hz) (norm_nonneg _)
            _ = ‖a i‖ * μ.maxModulus := mul_comm _ _
      -- Bound ∑_{i ∈ I} ‖a i‖² ≤ ∑_k ‖H (s₂_ext) k‖² ≤ ∑_k ‖s₂_ext k‖² ≤ b² N
      let v : Fin N → ℂ := fun k => if hk : k ∈ Iᶜ then s₂ ⟨k, hk⟩ else 0
      have ha_eq : ∀ i : {i // i ∈ I}, a i = H.mulVec v i.1 := by
        intro i
        dsimp [a, Matrix.mulVec, dotProduct]
        symm
        calc ∑ j : Fin N, H i.1 j * v j
            = ∑ j ∈ Iᶜ, H i.1 j * v j := by
                rw [← Finset.sum_subset (Finset.subset_univ Iᶜ)]
                intro j _ hj; simp only [v, hj, ↓reduceDIte, mul_zero]
          _ = ∑ j : {j // j ∈ Iᶜ}, H i.1 j.1 * s₂ j := by
                rw [← Finset.sum_coe_sort Iᶜ]
                refine Finset.sum_congr rfl fun j _ => by
                  have hj : (j : Fin N) ∈ Iᶜ := j.2
                  simp only [v, hj, ↓reduceDIte]
      have hnorm_a : ∑ i : {i // i ∈ I}, ‖a i‖ ^ 2 ≤ μ.maxModulus ^ 2 * (N : ℝ) := by
        have h1 : ∑ i : {i // i ∈ I}, ‖a i‖ ^ 2 ≤ ∑ k : Fin N, ‖H.mulVec v k‖ ^ 2 := by
          simp_rw [ha_eq]
          rw [Finset.sum_coe_sort I (fun k => ‖H.mulVec v k‖ ^ 2)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have h2 : ∑ k : Fin N, ‖v k‖ ^ 2 ≤ μ.maxModulus ^ 2 * (N : ℝ) := by
          calc ∑ k : Fin N, ‖v k‖ ^ 2
              ≤ ∑ _k : Fin N, μ.maxModulus ^ 2 := by
                refine Finset.sum_le_sum fun k _ => ?_
                by_cases hk : k ∈ Iᶜ
                · simp only [v, hk, ↓reduceDIte]
                  have hmem : s₂ ⟨k, hk⟩ ∈ μ.supp := (Fintype.mem_piFinset.mp hs₂) ⟨k, hk⟩
                  exact pow_le_pow_left₀ (norm_nonneg _) (μ.norm_le_maxModulus hmem) 2
                · simp only [v, hk, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                    not_false_eq_true, zero_pow]
                  exact sq_nonneg _
            _ = μ.maxModulus ^ 2 * (N : ℝ) := by simp [mul_comm]
        exact (h1.trans (hH_op v)).trans h2
      calc ∏ i : {i // i ∈ I}, ∑ z ∈ μ.supp, μ.weight z * Real.exp (4 * t * (star z * a i).re)
          ≤ ∏ i : {i // i ∈ I}, Real.exp ((4 * t) ^ 2 * (‖a i‖ * μ.maxModulus) ^ 2 / 2) := by
            gcongr with i
            · intro i _
              exact Finset.sum_nonneg fun z _ => mul_nonneg (μ.weight_nonneg z) (Real.exp_nonneg _)
            · exact hcoord i
        _ = Real.exp (∑ i : {i // i ∈ I}, (4 * t) ^ 2 * (‖a i‖ * μ.maxModulus) ^ 2 / 2) := by
            rw [← Real.exp_sum]
        _ = Real.exp (8 * t ^ 2 * μ.maxModulus ^ 2 * ∑ i : {i // i ∈ I}, ‖a i‖ ^ 2) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ Real.exp (8 * t ^ 2 * μ.maxModulus ^ 2 * (μ.maxModulus ^ 2 * (N : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm_a (by positivity))
        _ = Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) := by congr 1; ring
    have hsum_S2 : ∑ s₂ ∈ S₂, (∏ j : {j // j ∈ Iᶜ}, μ.weight (s₂ j)) = 1 := by
      have h := Finset.prod_univ_sum (t := fun _ : {j // j ∈ Iᶜ} => μ.supp)
        (f := fun (_ : {j // j ∈ Iᶜ}) (z : ℂ) => μ.weight z)
      rw [← h]
      simp [μ.sum_weight]
    calc ∑ s₂ ∈ S₂, (∏ j : {j // j ∈ Iᶜ}, μ.weight (s₂ j)) *
            (∑ s₁ ∈ S₁, (∏ i : {i // i ∈ I}, μ.weight (s₁ i)) *
              Real.exp (∑ i : {i // i ∈ I},
                4 * t * (star (s₁ i) * (∑ j : {j // j ∈ Iᶜ}, H i.1 j.1 * s₂ j)).re))
        ≤ ∑ s₂ ∈ S₂, (∏ j : {j // j ∈ Iᶜ}, μ.weight (s₂ j)) *
            Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) :=
          Finset.sum_le_sum fun s₂ hs₂ =>
            mul_le_mul_of_nonneg_left (hinner_le s₂ hs₂)
              (Finset.prod_nonneg fun j _ => μ.weight_nonneg _)
      _ = (∑ s₂ ∈ S₂, (∏ j : {j // j ∈ Iᶜ}, μ.weight (s₂ j))) *
            Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) := by rw [← Finset.sum_mul]
      _ = Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) := by rw [hsum_S2, one_mul]
  -- Step 3: Average over I ∈ P
  calc ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
          Real.exp (t * (dotProduct (star s) ((offDiagMat H).mulVec s)).re)
      ≤ ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
          (((2 : ℝ) ^ N)⁻¹ * ∑ I ∈ P,
            Real.exp (4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hjensen s) (μ.payloadWeight_nonneg N s)
    _ = ((2 : ℝ) ^ N)⁻¹ * ∑ I ∈ P, ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
          Real.exp (4 * t * (∑ i ∈ I, ∑ j ∈ Iᶜ, star (s i) * H i j * s j).re) := by
        simp_rw [← mul_assoc, mul_comm (μ.payloadWeight N _) (((2 : ℝ) ^ N)⁻¹), mul_assoc,
          ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ _I ∈ P, Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I hI => hfixedI I hI) (by positivity)
    _ = Real.exp (8 * t ^ 2 * μ.maxModulus ^ 4 * (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hP_card, ← mul_assoc,
          inv_mul_cancel₀ h2N_pos.ne', one_mul]

/-- **Appendix A (Uniform Component Tail Bound):** For any traceless Hermitian contraction `H`
and `u ≥ 0`, the weighted tail probability of `|Re(sᴴ H s)| / √N > u` is at most
`4 exp(-u² / (64 (b² + 1)²))`, uniformly in `N` and `H`. -/
theorem appendixA_component_tail_le {μ : SymbolLaw} {N : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH_tr : Matrix.trace H = 0)
    (hH_op : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖H.mulVec v i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ s ∈ (μ.payloadSupp N).filter (fun s => |(dotProduct (star s) (H.mulVec s)).re| / Real.sqrt N > u),
        μ.payloadWeight N s ≤
      4 * Real.exp (-u ^ 2 / (128 * (μ.maxModulus ^ 2 + 1) ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  -- Decompose Re(sᴴ H s) = ∑_i (H_{ii}).re * (|s_i|² - 1) + Re(sᴴ (O H) s)
  have hdecomp : ∀ s : Fin N → ℂ,
      (dotProduct (star s) (H.mulVec s)).re =
        (∑ i : Fin N, (H i i).re * (‖s i‖ ^ 2 - 1)) +
        (dotProduct (star s) ((offDiagMat H).mulVec s)).re := by
    intro s
    have htr_re : ∑ i : Fin N, (H i i).re = 0 := by
      have := congr_arg Complex.re hH_tr
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using this
    have hsplit : dotProduct (star s) (H.mulVec s) =
        dotProduct (star s) ((diagPartMat H).mulVec s) +
        dotProduct (star s) ((offDiagMat H).mulVec s) := by
      conv_lhs => rw [← offDiag_add_diagPart H]
      rw [Matrix.add_mulVec, dotProduct_add, add_comm]
    rw [hsplit, Complex.add_re]
    congr 1
    have hdiag : (dotProduct (star s) ((diagPartMat H).mulVec s)).re =
        ∑ i : Fin N, (H i i).re * ‖s i‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, diagPartMat, Matrix.of_apply, Complex.re_sum,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hmul : star (s i) * (H i i * s i) = H i i * ((‖s i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← mul_assoc, mul_comm ((starRingEnd ℂ) (s i)), mul_assoc,
            Complex.conj_mul']
          norm_cast
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hdiag]
    have hsub : ∑ i : Fin N, (H i i).re * (‖s i‖ ^ 2 - 1) =
        (∑ i : Fin N, (H i i).re * ‖s i‖ ^ 2) - ∑ i : Fin N, (H i i).re := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, htr_re, sub_zero]
  -- Bound |(H i i).re| ≤ 1 from operator norm ≤ 1
  have hHii_le : ∀ i : Fin N, ((H i i).re) ^ 2 ≤ 1 := by
    intro i
    let e : Fin N → ℂ := fun k => if k = i then 1 else 0
    have he := hH_op e
    have hlhs : ‖H i i‖ ^ 2 ≤ ∑ k : Fin N, ‖H.mulVec e k‖ ^ 2 := by
      have hval : H.mulVec e i = H i i := by
        simp [Matrix.mulVec, dotProduct, e]
      rw [← hval]
      exact Finset.single_le_sum (f := fun k : Fin N => ‖H.mulVec e k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hrhs : ∑ k : Fin N, ‖e k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro k _ hki; simp [e, hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hnorm1 : ‖H i i‖ ^ 2 ≤ 1 := (hlhs.trans he).trans (le_of_eq hrhs)
    have hre_le : |(H i i).re| ≤ ‖H i i‖ := Complex.abs_re_le_norm _
    calc ((H i i).re) ^ 2 = |(H i i).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖H i i‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      _ ≤ 1 := hnorm1
  -- Chernoff helper: for any f with E[exp(t f)] ≤ exp(t² σ² / 2), tail P(f > v) ≤ exp(-v² / (2 σ²))
  have chernoff : ∀ (f : (Fin N → ℂ) → ℝ) (σsq v : ℝ), 0 < σsq → 0 ≤ v →
      (∀ t : ℝ, ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s * Real.exp (t * f s) ≤
        Real.exp (t ^ 2 * σsq / 2)) →
      ∑ s ∈ (μ.payloadSupp N).filter (fun s => f s > v), μ.payloadWeight N s ≤
        Real.exp (-v ^ 2 / (2 * σsq)) := by
    intro f σsq v hσ hv hmgf
    let t := v / σsq
    have ht : 0 ≤ t := div_nonneg hv hσ.le
    have hmarkov : Real.exp (t * v) *
        ∑ s ∈ (μ.payloadSupp N).filter (fun s => f s > v), μ.payloadWeight N s ≤
        ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s * Real.exp (t * f s) := by
      rw [Finset.mul_sum]
      calc ∑ s ∈ (μ.payloadSupp N).filter (fun s => f s > v), Real.exp (t * v) * μ.payloadWeight N s
          ≤ ∑ s ∈ (μ.payloadSupp N).filter (fun s => f s > v), μ.payloadWeight N s * Real.exp (t * f s) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hfs : v < f s := (Finset.mem_filter.mp hs).2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfs.le ht))
              (μ.payloadWeight_nonneg N s)
        _ ≤ ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s * Real.exp (t * f s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun s _ _ => mul_nonneg (μ.payloadWeight_nonneg N s) (Real.exp_nonneg _)
    have hle := hmarkov.trans (hmgf t)
    have hdiv := (le_div_iff₀' (Real.exp_pos (t * v))).mpr hle
    refine hdiv.trans (le_of_eq ?_)
    rw [← Real.exp_sub]
    congr 1
    dsimp [t]
    field_simp [hσ.ne']
    ring
  let B := μ.maxModulus ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  let D : (Fin N → ℂ) → ℝ := fun s => (∑ i : Fin N, (H i i).re * (‖s i‖ ^ 2 - 1)) / Real.sqrt N
  let Q : (Fin N → ℂ) → ℝ := fun s => (dotProduct (star s) ((offDiagMat H).mulVec s)).re / Real.sqrt N
  have hD_mgf : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ t : ℝ,
      ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s * Real.exp (t * (sgn * D s)) ≤
        Real.exp (t ^ 2 * (16 * B ^ 2) / 2) := by
    intro sgn hsgn t
    have hrew : ∀ s, t * (sgn * D s) = (t * sgn / Real.sqrt N) * ∑ i : Fin N, (H i i).re * (‖s i‖ ^ 2 - 1) := by
      intro s; dsimp [D]; ring
    simp_rw [hrew]
    refine (mgf_diag_sum_le (fun i => (H i i).re) (t * sgn / Real.sqrt N)).trans (Real.exp_le_exp.mpr ?_)
    have hsum_H : ∑ i : Fin N, ((H i i).re) ^ 2 ≤ (N : ℝ) := by
      calc ∑ i : Fin N, ((H i i).re) ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hHii_le i
        _ = (N : ℝ) := by simp
    rw [div_pow, mul_pow, hsgn, mul_one, Real.sq_sqrt hNpos.le]
    have h1 : t ^ 2 / (N : ℝ) * (μ.maxModulus ^ 2 + 1) ^ 2 * (∑ i : Fin N, ((H i i).re) ^ 2) / 2 ≤
        t ^ 2 / (N : ℝ) * (μ.maxModulus ^ 2 + 1) ^ 2 * (N : ℝ) / 2 := by
      have hfac : 0 ≤ t ^ 2 / (N : ℝ) * (μ.maxModulus ^ 2 + 1) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_H hfac) (by norm_num)
    have h2 : t ^ 2 / (N : ℝ) * (μ.maxModulus ^ 2 + 1) ^ 2 * (N : ℝ) / 2 = t ^ 2 * B ^ 2 / 2 := by
      dsimp [B]; field_simp [hNpos.ne']
    have h3 : t ^ 2 * B ^ 2 / 2 ≤ t ^ 2 * (16 * B ^ 2) / 2 := by nlinarith [sq_nonneg t, sq_nonneg B]
    exact (h1.trans (le_of_eq h2)).trans h3
  have hQ_mgf : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ t : ℝ,
      ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s * Real.exp (t * (sgn * Q s)) ≤
        Real.exp (t ^ 2 * (16 * B ^ 2) / 2) := by
    intro sgn hsgn t
    have hrew : ∀ s, t * (sgn * Q s) = (t * sgn / Real.sqrt N) * (dotProduct (star s) ((offDiagMat H).mulVec s)).re := by
      intro s; dsimp [Q]; ring
    simp_rw [hrew]
    refine (mgf_offdiag_quadForm_le H hH_op (t * sgn / Real.sqrt N)).trans (Real.exp_le_exp.mpr ?_)
    rw [div_pow, mul_pow, hsgn, mul_one, Real.sq_sqrt hNpos.le]
    have h4 : μ.maxModulus ^ 4 ≤ B ^ 2 := by
      dsimp [B]; nlinarith [sq_nonneg μ.maxModulus]
    have h1 : 8 * (t ^ 2 / (N : ℝ)) * μ.maxModulus ^ 4 * (N : ℝ) = 8 * t ^ 2 * μ.maxModulus ^ 4 := by
      field_simp [hNpos.ne']
    rw [h1]
    nlinarith [sq_nonneg t]
  -- Union bound: |D + Q| > u implies D > u/2 or -D > u/2 or Q > u/2 or -Q > u/2
  let S := μ.payloadSupp N
  have hsub : S.filter (fun s => |(dotProduct (star s) (H.mulVec s)).re| / Real.sqrt N > u) ⊆
      S.filter (fun s => 1 * D s > u / 2) ∪ S.filter (fun s => (-1) * D s > u / 2) ∪
      S.filter (fun s => 1 * Q s > u / 2) ∪ S.filter (fun s => (-1) * Q s > u / 2) := by
    intro s hs
    obtain ⟨hsS, hgt⟩ := Finset.mem_filter.mp hs
    have hsum_eq : (dotProduct (star s) (H.mulVec s)).re / Real.sqrt N = D s + Q s := by
      rw [hdecomp s]; dsimp [D, Q]; ring
    have habs : |D s + Q s| > u := by
      rw [← hsum_eq, abs_div, abs_of_pos hsqrtN_pos]; exact hgt
    have htri : |D s| + |Q s| > u := lt_of_lt_of_le habs (abs_add_le _ _)
    by_cases hD : |D s| > u / 2
    · rcases le_total 0 (D s) with h | h
      · rw [abs_of_nonneg h] at hD
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hsS, by linarith⟩)))
      · rw [abs_of_nonpos h] at hD
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hsS, by linarith⟩)))
    · have hQ : |Q s| > u / 2 := by linarith
      rcases le_total 0 (Q s) with h | h
      · rw [abs_of_nonneg h] at hQ
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hsS, by linarith⟩))
      · rw [abs_of_nonpos h] at hQ
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hsS, by linarith⟩)
  have h1 := chernoff (fun s => 1 * D s) (16 * B ^ 2) (u / 2) (by positivity) (by linarith) (hD_mgf 1 (by norm_num))
  have h2 := chernoff (fun s => (-1) * D s) (16 * B ^ 2) (u / 2) (by positivity) (by linarith) (hD_mgf (-1) (by norm_num))
  have h3 := chernoff (fun s => 1 * Q s) (16 * B ^ 2) (u / 2) (by positivity) (by linarith) (hQ_mgf 1 (by norm_num))
  have h4 := chernoff (fun s => (-1) * Q s) (16 * B ^ 2) (u / 2) (by positivity) (by linarith) (hQ_mgf (-1) (by norm_num))
  have hexp_eq : Real.exp (-(u / 2) ^ 2 / (2 * (16 * B ^ 2))) =
      Real.exp (-u ^ 2 / (128 * (μ.maxModulus ^ 2 + 1) ^ 2)) := by
    congr 1; dsimp [B]; field_simp [hB_pos.ne']; ring
  rw [hexp_eq] at h1 h2 h3 h4
  have hunion : ∀ A B' : Finset (Fin N → ℂ),
      ∑ s ∈ A ∪ B', μ.payloadWeight N s ≤
        (∑ s ∈ A, μ.payloadWeight N s) + ∑ s ∈ B', μ.payloadWeight N s := by
    intro A B'
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B') (f := μ.payloadWeight N)
    have hnn : 0 ≤ ∑ s ∈ A ∩ B', μ.payloadWeight N s :=
      Finset.sum_nonneg fun s _ => μ.payloadWeight_nonneg N s
    linarith
  calc ∑ s ∈ S.filter (fun s => |(dotProduct (star s) (H.mulVec s)).re| / Real.sqrt N > u),
          μ.payloadWeight N s
      ≤ ∑ s ∈ S.filter (fun s => 1 * D s > u / 2) ∪ S.filter (fun s => (-1) * D s > u / 2) ∪
          S.filter (fun s => 1 * Q s > u / 2) ∪ S.filter (fun s => (-1) * Q s > u / 2),
          μ.payloadWeight N s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => μ.payloadWeight_nonneg N s
    _ ≤ _ := (hunion _ _).trans (add_le_add ((hunion _ _).trans (add_le_add (hunion _ _) le_rfl)) le_rfl)
    _ ≤ 4 * Real.exp (-u ^ 2 / (128 * (μ.maxModulus ^ 2 + 1) ^ 2)) := by linarith

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
