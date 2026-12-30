import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.CollisionEntropy
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Asymptotics and Monotonicity of `C_{1,k}^*` (Proposition 3, Part 1)

This module proves the general `k`-summand part of **Proposition 3 (`prop:ksum`)**:
* `variance1D_le_entropyScale_sq`: for any 1D log-concave density `f`,
  `Var(Z) ≤ G_Z^2 ≤ s_Z^2 = e^{2 h(Z) - 2}` (proved directly from Lemma 8 + Theorem 2!).
* `entropyPower_convTuple_le` / `ksumConstant_le_two_pi_div_e`: `C_{1,k}^* ≤ 2π / e`.
* `ksumConstant_mono`: `C_{1,k}^* ≤ C_{1,k+1}^*` for all `k ≥ 1`.
* `ksumConstant_tendsto`: `C_{1,k}^* → 2π / e` as `k → ∞` (via `Gamma(k, 1)` and Stirling).
-/

open InfoTheory MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### `k`-fold convolution and the `k`-summand constant `C_{1,k}^*` -/

/-- `(k + 1)`-fold convolution of a tuple of 1D densities. -/
noncomputable def convTuple : (k : ℕ) → (Fin (k + 1) → Density 1) → Density 1
  | 0, fs => fs 0
  | k + 1, fs => Bridge.convDensity (convTuple k (fun i => fs i.castSucc)) (fs (Fin.last (k + 1)))

lemma logConcave_convTuple : ∀ (k : ℕ) (fs : Fin (k + 1) → Density 1),
    (∀ i, LogConcaveLineDensity (fs i)) → LogConcaveLineDensity (convTuple k fs)
  | 0, fs, hfs => hfs 0
  | k + 1, fs, hfs => logConcave_conv (logConcave_convTuple k _ (fun i => hfs i.castSucc)) (hfs (Fin.last (k + 1)))

/-- The sharp reverse-EPI constant `C_{1,k}^*` for `k` independent log-concave summands
(defined as `0` for `k = 0`). -/
noncomputable def ksumConstant : ℕ → ℝ
  | 0 => 0
  | k + 1 => sSup {r : ℝ | ∃ (fs : Fin (k + 1) → Density 1),
      (∀ i, LogConcaveLineDensity (fs i)) ∧
      r = entropyPower (convTuple k fs) / ∑ i : Fin (k + 1), entropyPower (fs i)}

/-! ### Variance bound `Var(Z) ≤ G_Z^2 ≤ s_Z^2` and `C_{1,k}^* ≤ 2π / e` -/

/-- Variance of a 1D density via its symmetrized difference:
`Var(Z) = (1 / 2) * E[(Z - Z')^2]`. -/
noncomputable def variance1D (f : Density 1) : ℝ :=
  (1 / 2) * ∫ z : ℝ, z ^ 2 * pdf1 (diffDensity f) z

/-- Mean of a 1D density: `μ = ∫ x * f(x) dx`. -/
noncomputable def mean1D (f : Density 1) : ℝ :=
  ∫ x : ℝ, x * pdf1 f x

private lemma logConcave_sq_integrable {f : Density 1} (hf : LogConcaveLineDensity f) :
    Integrable (fun x : ℝ => x ^ 2 * pdf1 f x) volume := by
  obtain ⟨⟨κ, hκ, hexp_int⟩, _, _, _, _⟩ := logConcave_basic_integrability hf
  refine (hexp_int.const_mul (2 / κ ^ 2)).mono'
    (((continuous_pow 2).measurable.mul (logConcave_measurable hf)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (pdf1_nonneg f x))]
  have h1 : (κ * |x|) ^ 2 / 2 ≤ Real.exp (κ * |x|) := by
    have h := Real.sum_le_exp_of_nonneg (mul_nonneg hκ.le (abs_nonneg x)) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    nlinarith [mul_nonneg hκ.le (abs_nonneg x)]
  have h2 : x ^ 2 ≤ (2 / κ ^ 2) * Real.exp (κ * |x|) := by
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
    rw [mul_pow, sq_abs] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ2]; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (pdf1_nonneg f x)
  rwa [mul_assoc] at h3

private lemma logConcave_first_integrable {f : Density 1} (hf : LogConcaveLineDensity f) :
    Integrable (fun x : ℝ => x * pdf1 f x) volume := by
  obtain ⟨_, _, _, h1_int, _⟩ := logConcave_basic_integrability hf
  refine h1_int.mono' ((continuous_id.measurable.mul (logConcave_measurable hf)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pdf1_nonneg f x)]

set_option maxHeartbeats 800000 in
/-- Second central moment equals `variance1D f` for any log-concave density `f`. -/
lemma variance1D_eq_central_second_moment {f : Density 1} (hf : LogConcaveLineDensity f) :
    Integrable (fun x : ℝ => x ^ 2 * pdf1 f x) volume ∧
    Integrable (fun x : ℝ => (x - mean1D f) ^ 2 * pdf1 f x) volume ∧
    variance1D f = ∫ x : ℝ, (x - mean1D f) ^ 2 * pdf1 f x := by
  have h2_int : Integrable (fun x : ℝ => x ^ 2 * pdf1 f x) volume := logConcave_sq_integrable hf
  have hx_int : Integrable (fun x : ℝ => x * pdf1 f x) volume := logConcave_first_integrable hf
  have hcent_int : Integrable (fun x : ℝ => (x - mean1D f) ^ 2 * pdf1 f x) volume := by
    have heq : (fun x : ℝ => (x - mean1D f) ^ 2 * pdf1 f x) =
        fun x => (x ^ 2 * pdf1 f x - 2 * mean1D f * (x * pdf1 f x)) + mean1D f ^ 2 * pdf1 f x := by
      funext x; ring
    rw [heq]
    exact (h2_int.sub (hx_int.const_mul _)).add ((pdf1_integrable f).const_mul _)
  have hΔ := logConcave_diffDensity hf
  have h2_Δ : Integrable (fun z : ℝ => z ^ 2 * pdf1 (diffDensity f) z) volume := logConcave_sq_integrable hΔ
  have hprod_int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * pdf1 f p.1 * pdf1 f p.2) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => 2 * ((p.1 ^ 2 * pdf1 f p.1) * pdf1 f p.2) +
        2 * (pdf1 f p.1 * (p.2 ^ 2 * pdf1 f p.2))) (volume.prod volume) :=
      ((h2_int.mul_prod (pdf1_integrable f)).const_mul 2).add (((pdf1_integrable f).mul_prod h2_int).const_mul 2)
    refine hdom.mono' (((((continuous_fst.sub continuous_snd).pow 2).aestronglyMeasurable).mul
      ((logConcave_measurable hf).comp measurable_fst).aestronglyMeasurable).mul
      ((logConcave_measurable hf).comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pdf1_nonneg f _)) (pdf1_nonneg f _))]
    have hsq : (p.1 - p.2) ^ 2 ≤ 2 * p.1 ^ 2 + 2 * p.2 ^ 2 := by nlinarith [sq_nonneg (p.1 + p.2)]
    nlinarith [mul_nonneg (pdf1_nonneg f p.1) (pdf1_nonneg f p.2)]
  have hprod_z : Integrable (fun p : ℝ × ℝ => p.2 ^ 2 * (pdf1 f p.1 * pdf1 f (p.1 - p.2))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.2 ^ 2 * (pdf1 f p.1 * pdf1 f (p.1 - p.2))) (volume.prod volume) :=
      ((continuous_snd.pow 2).aestronglyMeasurable).mul
        (((logConcave_measurable hf).comp measurable_fst).aestronglyMeasurable.mul
          ((logConcave_measurable hf).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have h1' : (fun p : ℝ × ℝ => ‖p.2 ^ 2 * (pdf1 f p.1 * pdf1 f (p.1 - p.2))‖ₑ) =
        fun p => ENNReal.ofReal (p.2 ^ 2 * (pdf1 f p.1 * pdf1 f (p.1 - p.2))) := by
      funext p; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
    have hm_of : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2 * (pdf1 f p.1 * pdf1 f (p.1 - p.2)))) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_snd.pow 2).measurable).mul
          (((logConcave_measurable hf).comp measurable_fst).mul
            ((logConcave_measurable hf).comp (measurable_fst.sub measurable_snd))))
    rw [h1', lintegral_prod_symm _ hm_of.aemeasurable]
    have hslice : ∀ z : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (z ^ 2 * (pdf1 f x * pdf1 f (x - z)))) =
        ENNReal.ofReal (z ^ 2 * pdf1 (diffDensity f) z) := fun z => by
      have hint : Integrable (fun x : ℝ => pdf1 f x * pdf1 f (x - z)) volume :=
        ((pdf1_integrable f).const_mul (supPdf f)).mono'
          (((logConcave_measurable hf).mul ((logConcave_measurable hf).comp (measurable_id.sub measurable_const))).aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _))]
            nlinarith [pdf1_le_supPdf hf (x - z), pdf1_nonneg f x])
      rw [pdf1_diffDensity, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hint.const_mul (z ^ 2))
          (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
    simp_rw [hslice]
    rw [← ofReal_integral_eq_lintegral_ofReal h2_Δ (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (pdf1_nonneg _ _))]
    exact ENNReal.ofReal_lt_top
  have hvar_eq : ∫ z : ℝ, z ^ 2 * pdf1 (diffDensity f) z =
      ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * pdf1 f p.1 * pdf1 f p.2 ∂(volume.prod volume) := by
    have h1 : ∫ z : ℝ, z ^ 2 * pdf1 (diffDensity f) z =
        ∫ p : ℝ × ℝ, p.2 ^ 2 * (pdf1 f p.1 * pdf1 f (p.1 - p.2)) ∂(volume.prod volume) := by
      rw [MeasureTheory.integral_prod_symm _ hprod_z]
      congr 1; funext z; dsimp only; rw [integral_const_mul, pdf1_diffDensity]
    rw [h1, MeasureTheory.integral_prod _ hprod_z, MeasureTheory.integral_prod _ hprod_int]
    congr 1; funext x
    have hsub := integral_sub_left_eq_self (fun y : ℝ => (x - y) ^ 2 * pdf1 f x * pdf1 f y) volume x
    rw [← hsub]; congr 1; funext z; simp [sub_sub_cancel]; ring
  have hprod_eval : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * pdf1 f p.1 * pdf1 f p.2 ∂(volume.prod volume) =
      2 * ∫ x : ℝ, (x - mean1D f) ^ 2 * pdf1 f x := by
    have hexp1 : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * pdf1 f p.1 * pdf1 f p.2) =
        fun p => ((p.1 ^ 2 * pdf1 f p.1) * pdf1 f p.2 - 2 * ((p.1 * pdf1 f p.1) * (p.2 * pdf1 f p.2))) +
          pdf1 f p.1 * (p.2 ^ 2 * pdf1 f p.2) := by funext p; ring
    have ha : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * pdf1 f p.1) * pdf1 f p.2) (volume.prod volume) :=
      h2_int.mul_prod (pdf1_integrable f)
    have hb : Integrable (fun p : ℝ × ℝ => 2 * ((p.1 * pdf1 f p.1) * (p.2 * pdf1 f p.2))) (volume.prod volume) :=
      (hx_int.mul_prod hx_int).const_mul 2
    have hab : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * pdf1 f p.1) * pdf1 f p.2 -
        2 * ((p.1 * pdf1 f p.1) * (p.2 * pdf1 f p.2))) (volume.prod volume) := ha.sub hb
    have hc : Integrable (fun p : ℝ × ℝ => pdf1 f p.1 * (p.2 ^ 2 * pdf1 f p.2)) (volume.prod volume) :=
      (pdf1_integrable f).mul_prod h2_int
    rw [hexp1, integral_add hab hc, integral_sub ha hb, integral_const_mul,
      integral_prod_mul (fun x => x ^ 2 * pdf1 f x) (pdf1 f),
      integral_prod_mul (fun x => x * pdf1 f x) (fun y => y * pdf1 f y),
      integral_prod_mul (pdf1 f) (fun y => y ^ 2 * pdf1 f y),
      pdf1_integral_one, mul_one, one_mul]
    have hexp2 : (fun x : ℝ => (x - mean1D f) ^ 2 * pdf1 f x) =
        fun x => (x ^ 2 * pdf1 f x - 2 * mean1D f * (x * pdf1 f x)) + mean1D f ^ 2 * pdf1 f x := by
      funext x; ring
    have h2sub : Integrable (fun x : ℝ => x ^ 2 * pdf1 f x - 2 * mean1D f * (x * pdf1 f x)) volume :=
      h2_int.sub (hx_int.const_mul _)
    rw [hexp2, integral_add h2sub ((pdf1_integrable f).const_mul _),
      integral_sub h2_int (hx_int.const_mul _), integral_const_mul, integral_const_mul,
      pdf1_integral_one, mul_one]
    change (∫ x : ℝ, x ^ 2 * pdf1 f x) - 2 * (mean1D f * mean1D f) + (∫ y : ℝ, y ^ 2 * pdf1 f y) =
      2 * ((∫ x : ℝ, x ^ 2 * pdf1 f x) - 2 * mean1D f * mean1D f + mean1D f ^ 2)
    ring
  refine ⟨h2_int, hcent_int, ?_⟩
  unfold variance1D; rw [hvar_eq, hprod_eval]; ring

set_option maxHeartbeats 800000 in
/-- `variance1D (Bridge.convDensity f g) = variance1D f + variance1D g`. -/
lemma variance1D_convDensity {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    variance1D (Bridge.convDensity f g) = variance1D f + variance1D g := by
  have hS := logConcave_conv hf hg
  obtain ⟨_, hcx, hvf⟩ := variance1D_eq_central_second_moment hf
  obtain ⟨_, hcy, hvg⟩ := variance1D_eq_central_second_moment hg
  obtain ⟨_, hcs, hvs⟩ := variance1D_eq_central_second_moment hS
  have h1x : Integrable (fun x : ℝ => x * pdf1 f x) volume := logConcave_first_integrable hf
  have h1y : Integrable (fun y : ℝ => y * pdf1 g y) volume := logConcave_first_integrable hg
  have hconv_mom : ∀ (F : ℝ → ℝ), Continuous F →
      Integrable (fun z : ℝ => F z * pdf1 (Bridge.convDensity f g) z) volume →
      Integrable (fun p : ℝ × ℝ => F (p.1 + p.2) * (pdf1 f p.1 * pdf1 g p.2)) (volume.prod volume) →
      (∫ z : ℝ, F z * pdf1 (Bridge.convDensity f g) z) =
        ∫ p : ℝ × ℝ, F (p.1 + p.2) * (pdf1 f p.1 * pdf1 g p.2) ∂(volume.prod volume) := by
    intro F hF_cont hF_S hF_prod
    have hza : Integrable (fun p : ℝ × ℝ => F p.1 * (pdf1 f p.2 * pdf1 g (p.1 - p.2))) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1 * (pdf1 f p.2 * pdf1 g (p.1 - p.2))) (volume.prod volume) :=
        (hF_cont.comp continuous_fst).aestronglyMeasurable.mul
          (((logConcave_measurable hf).comp measurable_snd).aestronglyMeasurable.mul
            ((logConcave_measurable hg).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral]
      have h1 : (fun p : ℝ × ℝ => ‖F p.1 * (pdf1 f p.2 * pdf1 g (p.1 - p.2))‖ₑ) =
          fun p => ENNReal.ofReal (|F p.1| * (pdf1 f p.2 * pdf1 g (p.1 - p.2))) := by
        funext p; rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg g _))]
      have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|F p.1| * (pdf1 f p.2 * pdf1 g (p.1 - p.2)))) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.comp (hF_cont.comp continuous_fst)).measurable.mul
            (((logConcave_measurable hf).comp measurable_snd).mul
              ((logConcave_measurable hg).comp (measurable_fst.sub measurable_snd))))
      rw [h1, lintegral_prod_symm _ hm1.aemeasurable]
      have hsh : ∀ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (|F z| * (pdf1 f x * pdf1 g (z - x)))) =
          ∫⁻ y : ℝ, ENNReal.ofReal (|F (x + y)| * (pdf1 f x * pdf1 g y)) := fun x => by
        have hs := lintegral_add_left_eq_self (μ := volume)
          (fun z : ℝ => ENNReal.ofReal (|F z| * (pdf1 f x * pdf1 g (z - x)))) x
        rw [← hs]; congr 1; funext y; rw [add_sub_cancel_left]
      simp_rw [hsh]
      have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|F (p.1 + p.2)| * (pdf1 f p.1 * pdf1 g p.2))) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.comp (hF_cont.comp (continuous_fst.add continuous_snd))).measurable.mul
            (((logConcave_measurable hf).comp measurable_fst).mul
              ((logConcave_measurable hg).comp measurable_snd)))
      rw [← lintegral_prod _ hm2.aemeasurable]
      have hnorm : (fun p : ℝ × ℝ => ENNReal.ofReal (|F (p.1 + p.2)| * (pdf1 f p.1 * pdf1 g p.2))) =
          fun p => ‖F (p.1 + p.2) * (pdf1 f p.1 * pdf1 g p.2)‖ₑ := by
        funext p; rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg g _))]
      rw [hnorm]; exact hF_prod.2
    have heq1 : (∫ z : ℝ, F z * pdf1 (Bridge.convDensity f g) z) =
        ∫ z : ℝ, ∫ x : ℝ, F z * (pdf1 f x * pdf1 g (z - x)) := by
      congr 1; funext z; rw [pdf1_convDensity, ← integral_const_mul]
    rw [heq1, ← MeasureTheory.integral_prod _ hza, MeasureTheory.integral_prod_symm _ hza,
      MeasureTheory.integral_prod _ hF_prod]
    congr 1; funext x
    have hs := integral_add_left_eq_self (μ := volume) (fun z : ℝ => F z * (pdf1 f x * pdf1 g (z - x))) x
    rw [← hs]; congr 1; funext y; rw [add_sub_cancel_left]
  have hmean : mean1D (Bridge.convDensity f g) = mean1D f + mean1D g := by
    have h1S : Integrable (fun z : ℝ => z * pdf1 (Bridge.convDensity f g) z) volume := logConcave_first_integrable hS
    have hprod1 : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) * (pdf1 f p.1 * pdf1 g p.2)) (volume.prod volume) := by
      have heq : (fun p : ℝ × ℝ => (p.1 + p.2) * (pdf1 f p.1 * pdf1 g p.2)) =
          fun p => (p.1 * pdf1 f p.1) * pdf1 g p.2 + pdf1 f p.1 * (p.2 * pdf1 g p.2) := by funext p; ring
      rw [heq]; exact (h1x.mul_prod (pdf1_integrable g)).add ((pdf1_integrable f).mul_prod h1y)
    unfold mean1D
    rw [hconv_mom (fun z => z) continuous_id h1S hprod1]
    have heq : (fun p : ℝ × ℝ => (p.1 + p.2) * (pdf1 f p.1 * pdf1 g p.2)) =
        fun p => (p.1 * pdf1 f p.1) * pdf1 g p.2 + pdf1 f p.1 * (p.2 * pdf1 g p.2) := by funext p; ring
    rw [heq, integral_add (h1x.mul_prod (pdf1_integrable g)) ((pdf1_integrable f).mul_prod h1y),
      integral_prod_mul (fun x => x * pdf1 f x) (pdf1 g),
      integral_prod_mul (pdf1 f) (fun y => y * pdf1 g y),
      pdf1_integral_one, pdf1_integral_one, mul_one, one_mul]
  rw [hvs, hvf, hvg, hmean]
  have hcx1 : Integrable (fun x : ℝ => (x - mean1D f) * pdf1 f x) volume := by
    have heq1 : (fun x : ℝ => (x - mean1D f) * pdf1 f x) = fun x => x * pdf1 f x - mean1D f * pdf1 f x := by funext x; ring
    rw [heq1]; exact h1x.sub ((pdf1_integrable f).const_mul _)
  have hcy1 : Integrable (fun y : ℝ => (y - mean1D g) * pdf1 g y) volume := by
    have heq1 : (fun y : ℝ => (y - mean1D g) * pdf1 g y) = fun y => y * pdf1 g y - mean1D g * pdf1 g y := by funext y; ring
    rw [heq1]; exact h1y.sub ((pdf1_integrable g).const_mul _)
  have hprod2 : Integrable (fun p : ℝ × ℝ => (p.1 + p.2 - (mean1D f + mean1D g)) ^ 2 * (pdf1 f p.1 * pdf1 g p.2))
      (volume.prod volume) := by
    have heq : (fun p : ℝ × ℝ => (p.1 + p.2 - (mean1D f + mean1D g)) ^ 2 * (pdf1 f p.1 * pdf1 g p.2)) =
        fun p => (((p.1 - mean1D f) ^ 2 * pdf1 f p.1) * pdf1 g p.2 +
          2 * (((p.1 - mean1D f) * pdf1 f p.1) * ((p.2 - mean1D g) * pdf1 g p.2))) +
          pdf1 f p.1 * ((p.2 - mean1D g) ^ 2 * pdf1 g p.2) := by funext p; ring
    rw [heq]
    exact ((hcx.mul_prod (pdf1_integrable g)).add ((hcx1.mul_prod hcy1).const_mul 2)).add ((pdf1_integrable f).mul_prod hcy)
  rw [hconv_mom (fun z => (z - (mean1D f + mean1D g)) ^ 2) ((continuous_id.sub continuous_const).pow 2)
    (by simpa [hmean] using hcs) hprod2]
  have hmx0 : ∫ x : ℝ, (x - mean1D f) * pdf1 f x = 0 := by
    have heq1 : (fun x : ℝ => (x - mean1D f) * pdf1 f x) = fun x => x * pdf1 f x - mean1D f * pdf1 f x := by funext x; ring
    rw [heq1, integral_sub h1x ((pdf1_integrable f).const_mul _), integral_const_mul, pdf1_integral_one, mul_one]
    exact sub_self _
  have heq : (fun p : ℝ × ℝ => (p.1 + p.2 - (mean1D f + mean1D g)) ^ 2 * (pdf1 f p.1 * pdf1 g p.2)) =
      fun p => (((p.1 - mean1D f) ^ 2 * pdf1 f p.1) * pdf1 g p.2 +
        2 * (((p.1 - mean1D f) * pdf1 f p.1) * ((p.2 - mean1D g) * pdf1 g p.2))) +
        pdf1 f p.1 * ((p.2 - mean1D g) ^ 2 * pdf1 g p.2) := by funext p; ring
  have hterm12 : Integrable (fun p : ℝ × ℝ => ((p.1 - mean1D f) ^ 2 * pdf1 f p.1) * pdf1 g p.2 +
      2 * (((p.1 - mean1D f) * pdf1 f p.1) * ((p.2 - mean1D g) * pdf1 g p.2))) (volume.prod volume) :=
    (hcx.mul_prod (pdf1_integrable g)).add ((hcx1.mul_prod hcy1).const_mul 2)
  rw [heq, integral_add hterm12 ((pdf1_integrable f).mul_prod hcy),
    integral_add (hcx.mul_prod (pdf1_integrable g)) ((hcx1.mul_prod hcy1).const_mul 2),
    integral_const_mul,
    integral_prod_mul (fun x => (x - mean1D f) ^ 2 * pdf1 f x) (pdf1 g),
    integral_prod_mul (fun x => (x - mean1D f) * pdf1 f x) (fun y => (y - mean1D g) * pdf1 g y),
    integral_prod_mul (pdf1 f) (fun y => (y - mean1D g) ^ 2 * pdf1 g y),
    pdf1_integral_one, pdf1_integral_one, hmx0, zero_mul, mul_zero, mul_one, one_mul, add_zero]

set_option maxHeartbeats 800000 in
/-- **Single-crossing variance bound:** For any 1D log-concave density `f`,
`variance1D f ≤ (giniMean f)^2 ≤ (entropyScale f)^2`. -/
theorem variance1D_le_entropyScale_sq {f : Density 1} (hf : LogConcaveLineDensity f) :
    variance1D f ≤ (giniMean f) ^ 2 ∧ (giniMean f) ^ 2 ≤ (entropyScale f) ^ 2 := by
  have hΔ := logConcave_diffDensity hf
  obtain ⟨hU_int, hU_val⟩ := integral_symSurv_eq_giniMean hf
  have hG_pos : 0 < giniMean f := by
    have h1 := survivalOverlap_pos hf hf
    have hle : survivalOverlap f f ≤ giniMean f := by
      rw [← hU_val]; exact setIntegral_mono_on (survivalOverlap_integrable hf) hU_int measurableSet_Ioi fun t ht => by
        nlinarith [symSurv_nonneg f t, symSurv_le_one f (Set.mem_Ioi.mp ht).le]
    linarith
  have h2_Δ : Integrable (fun z : ℝ => z ^ 2 * pdf1 (diffDensity f) z) volume := logConcave_sq_integrable hΔ
  have htU_int_val : IntegrableOn (fun t : ℝ => t * symSurv f t) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), t * symSurv f t = variance1D f := by
    have heven : variance1D f = ∫ z in Ioi (0 : ℝ), z ^ 2 * pdf1 (diffDensity f) z := by
      unfold variance1D
      have hL : ∫ z in Iio (0 : ℝ), z ^ 2 * pdf1 (diffDensity f) z =
          ∫ z in Ioi (0 : ℝ), z ^ 2 * pdf1 (diffDensity f) z := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← integral_neg_eq_self ((Iio (0 : ℝ)).indicator (fun z => z ^ 2 * pdf1 (diffDensity f) z)) volume]
        congr 1; funext z; by_cases hz : 0 < z
        · have h1 : -z ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hz
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz), neg_sq, pdf1_diffDensity_even]
        · have h1 : -z ∉ Iio (0 : ℝ) := by change ¬(-z < 0); linarith
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz)]
      have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) =ᵐ[volume] univ := by
        have hdiff : (univ \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))) ⊆ {0} := fun x hx => by
          rcases lt_trichotomy x 0 with h | rfl | h
          · exact False.elim (hx.2 (Or.inl h))
          · rfl
          · exact False.elim (hx.2 (Or.inr h))
        exact ae_eq_set.mpr ⟨by simp, measure_mono_null hdiff Real.volume_singleton⟩
      have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [show x < 0 from h1, show 0 < x from h2]
      rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
        setIntegral_union hdisj measurableSet_Ioi h2_Δ.integrableOn h2_Δ.integrableOn, hL]; ring
    set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hton : ∫⁻ t : ℝ, ENNReal.ofReal (t * symSurv f t) ∂μ =
        ENNReal.ofReal (∫ z in Ioi (0 : ℝ), z ^ 2 * pdf1 (diffDensity f) z) := by
      have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t * symSurv f t) =
          ∫⁻ z : ℝ, (if t < z then ENNReal.ofReal (2 * t * pdf1 (diffDensity f) z) else 0) ∂μ := fun t ht => by
        unfold symSurv tailFunc
        have heq : t * (2 * ∫ z in Ioi t, pdf1 (diffDensity f) z) =
            ∫ z in Ioi t, 2 * t * pdf1 (diffDensity f) z := by
          rw [integral_const_mul]; ring
        rw [heq, ofReal_integral_eq_lintegral_ofReal ((pdf1_integrable _).integrableOn.const_mul _)
          (Eventually.of_forall fun z => mul_nonneg (mul_nonneg (by norm_num) (Set.mem_Ioi.mp ht).le) (pdf1_nonneg _ _))]
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        congr 1; funext z
        by_cases htz : t < z
        · have hz0 : 0 < z := lt_trans (Set.mem_Ioi.mp ht) htz
          simp [Set.indicator_of_mem (show z ∈ Ioi t from htz), Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz0), htz]
        · by_cases hz0 : 0 < z
          · simp [Set.indicator_of_notMem (show z ∉ Ioi t from htz), Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz0), htz]
          · simp [Set.indicator_of_notMem (show z ∉ Ioi t from htz), Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz0)]
      rw [setLIntegral_congr_fun measurableSet_Ioi h1]
      have hm : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then ENNReal.ofReal (2 * p.1 * pdf1 (diffDensity f) p.2) else 0) := by
        have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
        have heq : (fun p : ℝ × ℝ => if p.1 < p.2 then ENNReal.ofReal (2 * p.1 * pdf1 (diffDensity f) p.2) else 0) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => ENNReal.ofReal (2 * p.1 * pdf1 (diffDensity f) p.2)) := by
          funext p; by_cases h : p.1 < p.2 <;> simp [h]
        rw [heq]
        exact (ENNReal.measurable_ofReal.comp
          ((measurable_const.mul measurable_fst).mul ((logConcave_measurable hΔ).comp measurable_snd))).indicator hS
      rw [← lintegral_prod _ hm.aemeasurable, lintegral_prod_symm _ hm.aemeasurable]
      have hinner : ∀ z ∈ Ioi (0 : ℝ),
          (∫⁻ t : ℝ, (if t < z then ENNReal.ofReal (2 * t * pdf1 (diffDensity f) z) else 0) ∂μ) =
            ENNReal.ofReal (z ^ 2 * pdf1 (diffDensity f) z) := fun z hz => by
        have hz0 : 0 < z := hz
        have hset : (fun t : ℝ => (Ioi (0 : ℝ)).indicator (fun t => if t < z then ENNReal.ofReal (2 * t * pdf1 (diffDensity f) z) else 0) t) =
            (Ioo 0 z).indicator (fun t => ENNReal.ofReal (2 * t * pdf1 (diffDensity f) z)) := by
          funext t; by_cases ht0 : 0 < t
          · by_cases htz : t < z
            · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), Set.indicator_of_mem (show t ∈ Ioo 0 z from ⟨ht0, htz⟩), htz]
            · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), Set.indicator_of_notMem (show t ∉ Ioo 0 z from fun h => htz h.2), htz]
          · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0), Set.indicator_of_notMem (show t ∉ Ioo 0 z from fun h => ht0 h.1)]
        rw [← lintegral_indicator measurableSet_Ioi, hset, lintegral_indicator measurableSet_Ioo]
        have hint_t : IntegrableOn (fun t : ℝ => 2 * t * pdf1 (diffDensity f) z) (Ioo 0 z) volume :=
          ((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact mul_nonneg (mul_nonneg (by norm_num) ht.1.le) (pdf1_nonneg _ _))]
        congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz0.le]
        have hd : ∀ t ∈ uIcc (0 : ℝ) z, HasDerivAt (fun s => s ^ 2 * pdf1 (diffDensity f) z) (2 * t * pdf1 (diffDensity f) z) t := fun t _ => by
          simpa using ((hasDerivAt_pow 2 t).mul_const (pdf1 (diffDensity f) z))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 z)]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
        ← ofReal_integral_eq_lintegral_ofReal h2_Δ.integrableOn (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (pdf1_nonneg _ _))]
    have hint : IntegrableOn (fun t : ℝ => t * symSurv f t) (Ioi (0 : ℝ)) volume := by
      refine ⟨(continuous_id.measurable.mul (symSurv_antitone f).measurable).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ t : ℝ, ‖t * symSurv f t‖ₑ ∂μ) = ∫⁻ t : ℝ, ENNReal.ofReal (t * symSurv f t) ∂μ :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Set.mem_Ioi.mp ht).le (symSurv_nonneg f t))]
      rw [heq, hton]; exact ENNReal.ofReal_lt_top
    have hval : ∫ t in Ioi (0 : ℝ), t * symSurv f t = ∫ z in Ioi (0 : ℝ), z ^ 2 * pdf1 (diffDensity f) z := by
      have hof : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t * symSurv f t) =
          ENNReal.ofReal (∫ z in Ioi (0 : ℝ), z ^ 2 * pdf1 (diffDensity f) z) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Set.mem_Ioi.mp ht).le (symSurv_nonneg f t))]
        exact hton
      exact (ENNReal.ofReal_eq_ofReal_iff
        (setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Set.mem_Ioi.mp ht).le (symSurv_nonneg f t))
        (setIntegral_nonneg measurableSet_Ioi fun z _ => mul_nonneg (sq_nonneg _) (pdf1_nonneg _ _))).mp hof
    exact ⟨hint, hval.trans heven.symm⟩
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-t / giniMean f)) (Ioi (0 : ℝ)) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -(giniMean f)⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hG_pos)) 0
    exact h.congr_fun (fun t _ => by show Real.exp (-(giniMean f)⁻¹ * t) = Real.exp (-t / giniMean f); rw [neg_mul, inv_mul_eq_div, neg_div]) measurableSet_Ioi
  have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-t / giniMean f) = giniMean f := by
    have h := integral_exp_mul_Ioi (a := -(giniMean f)⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hG_pos)) 0
    have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-t / giniMean f)) = ∫ t in Ioi (0 : ℝ), Real.exp (-(giniMean f)⁻¹ * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 1; ring
    rw [heq, h, mul_zero, Real.exp_zero]; field_simp [hG_pos.ne']
  have htexp_int : IntegrableOn (fun t : ℝ => t * Real.exp (-t / giniMean f)) (Ioi (0 : ℝ)) volume := by
    have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    have h1 : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi (0 : ℝ)) volume := by
      refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
      norm_num [Real.rpow_one]; ring
    have hcomp := (h1.integrable_indicator measurableSet_Ioi).comp_mul_left' (inv_ne_zero hG_pos.ne')
    refine ((hcomp.const_mul (giniMean f)).integrableOn).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have htg : 0 < (giniMean f)⁻¹ * t := mul_pos (inv_pos.mpr hG_pos) (Set.mem_Ioi.mp ht)
    change giniMean f * (Ioi (0 : ℝ)).indicator (fun u => u * Real.exp (-u)) ((giniMean f)⁻¹ * t) = _
    rw [Set.indicator_of_mem (show (giniMean f)⁻¹ * t ∈ Ioi (0 : ℝ) from htg)]
    have harg : -((giniMean f)⁻¹ * t) = -t / giniMean f := by ring
    rw [harg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hG_pos.ne', one_mul]
  have htexp_val : ∫ t in Ioi (0 : ℝ), t * Real.exp (-t / giniMean f) = (giniMean f) ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := (giniMean f)⁻¹) (by norm_num) (inv_pos.mpr hG_pos)
    norm_num [Real.Gamma_two] at h
    have heq : (∫ t in Ioi (0 : ℝ), t * Real.exp (-t / giniMean f)) =
        ∫ t in Ioi (0 : ℝ), t * Real.exp (-((giniMean f)⁻¹ * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 1; ring
    rw [heq]
    have h' : (∫ t in Ioi (0 : ℝ), t * Real.exp (-((giniMean f)⁻¹ * t))) = ((giniMean f)⁻¹ ^ 2)⁻¹ := by
      simpa [mul_comm, Real.rpow_two] using h
    rw [h', inv_pow, inv_inv]
  have hvar_le_G2 : variance1D f ≤ (giniMean f) ^ 2 := by
    rw [← htU_int_val.2, ← htexp_val]
    have hdown : ∀ s t : ℝ, 0 ≤ t → t ≤ s → Real.exp (-s / giniMean f) ≤ symSurv f s →
        Real.exp (-t / giniMean f) ≤ symSurv f t := by
      intro s t ht hts hWs
      rcases eq_or_lt_of_le (ht.trans hts) with rfl | hs_pos
      · have ht0 : t = 0 := le_antisymm hts ht
        subst ht0; rw [symSurv_zero]; norm_num
      · have h0_mem : (0 : ℝ) ∈ {x : ℝ | 0 < symSurv f x} := by change 0 < symSurv f 0; rw [symSurv_zero]; exact zero_lt_one
        have hs_mem : s ∈ {x : ℝ | 0 < symSurv f x} := lt_of_lt_of_le (Real.exp_pos _) hWs
        set θ := t / s
        have hθ0 : 0 ≤ θ := div_nonneg ht hs_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one hs_pos).mpr hts
        have hcomb : (1 - θ) • (0 : ℝ) + θ • s = t := by
          simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ t hs_pos.ne'
        have ht_mem : t ∈ {x : ℝ | 0 < symSurv f x} :=
          hcomb ▸ (symSurv_logConcave hf).1 h0_mem hs_mem (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
        have hlog := (symSurv_logConcave hf).2 h0_mem hs_mem (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hlog; dsimp only at hlog
        rw [symSurv_zero, Real.log_one, mul_zero, zero_add] at hlog
        have hlog_s : -s / giniMean f ≤ Real.log (symSurv f s) := by
          rw [← Real.log_exp (-s / giniMean f)]; exact Real.log_le_log (Real.exp_pos _) hWs
        have hlog_t : -t / giniMean f ≤ Real.log (symSurv f t) := by
          calc -t / giniMean f = θ * (-s / giniMean f) := by dsimp only [θ]; field_simp [hs_pos.ne', hG_pos.ne']
            _ ≤ θ * Real.log (symSurv f s) := mul_le_mul_of_nonneg_left hlog_s hθ0
            _ ≤ Real.log (symSurv f t) := hlog
        rw [← Real.exp_log (show 0 < symSurv f t from ht_mem)]; exact Real.exp_le_exp.mpr hlog_t
    by_cases hall : ∀ t : ℝ, 0 ≤ t → Real.exp (-t / giniMean f) ≤ symSurv f t
    · have hdiff_zero : ∫ t in Ioi (0 : ℝ), (symSurv f t - Real.exp (-t / giniMean f)) = 0 := by
        rw [integral_sub hU_int hexp_int, hU_val, hexp_val, sub_self]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact sub_nonneg.mpr (hall t (Set.mem_Ioi.mp ht).le))
        (hU_int.sub hexp_int)).mp hdiff_zero
      have hcongr : (fun t => t * symSurv f t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => t * Real.exp (-t / giniMean f) := by
        filter_upwards [hae0] with t ht
        have : symSurv f t = Real.exp (-t / giniMean f) := sub_eq_zero.mp ht
        rw [this]
      exact (integral_congr_ae hcongr).le
    · push Not at hall
      obtain ⟨t₁, ht₁_nn, ht₁_lt⟩ := hall
      set S := {t : ℝ | 0 ≤ t ∧ Real.exp (-t / giniMean f) ≤ symSurv f t}
      have hS_ne : S.Nonempty := ⟨0, le_rfl, by rw [symSurv_zero]; norm_num⟩
      have hS_bdd : BddAbove S := ⟨t₁, fun s hs => by
        by_contra hgt; push Not at hgt
        exact not_lt.mpr (hdown s t₁ ht₁_nn hgt.le hs.2) ht₁_lt⟩
      set tstar := sSup S
      have hprod_np : ∀ t ∈ Ioi (0 : ℝ), (symSurv f t - Real.exp (-t / giniMean f)) * (t - tstar) ≤ 0 := fun t ht => by
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        rcases lt_trichotomy t tstar with hlt | rfl | hgt
        · obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hS_ne hlt
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hdown s t ht0 hts.le hs.2)) (by linarith)
        · rw [sub_self, mul_zero]
        · have hnotS : t ∉ S := fun h => not_le.mpr hgt (le_csSup hS_bdd h)
          have hW_lt : symSurv f t < Real.exp (-t / giniMean f) := not_le.mp fun h => hnotS ⟨ht0, h⟩
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hW_lt.le) (by linarith)
      have hle0 : ∫ t in Ioi (0 : ℝ), (symSurv f t - Real.exp (-t / giniMean f)) * (t - tstar) ≤ 0 :=
        setIntegral_nonpos measurableSet_Ioi hprod_np
      have h1 : (fun t => (symSurv f t - Real.exp (-t / giniMean f)) * (t - tstar)) =
          fun t => (t * symSurv f t - t * Real.exp (-t / giniMean f)) -
            tstar * (symSurv f t - Real.exp (-t / giniMean f)) := by funext t; ring
      have hsub1 : IntegrableOn (fun t => t * symSurv f t - t * Real.exp (-t / giniMean f)) (Ioi (0 : ℝ)) volume :=
        htU_int_val.1.sub htexp_int
      have hsub2 : IntegrableOn (fun t => tstar * (symSurv f t - Real.exp (-t / giniMean f))) (Ioi (0 : ℝ)) volume :=
        (hU_int.sub hexp_int).const_mul tstar
      rw [h1, integral_sub hsub1 hsub2, integral_sub htU_int_val.1 htexp_int, integral_const_mul,
        integral_sub hU_int hexp_int, hU_val, hexp_val, sub_self, mul_zero, sub_zero] at hle0
      linarith
  obtain ⟨_, hG_le, _⟩ := gini_entropy_inequality hf
  have hG_le_s : giniMean f ≤ entropyScale f := by
    have : 1 - max (1 - entropyScale f * collisionFunc f) 0 ^ 2 / 9 ≤ 1 := by
      nlinarith [sq_nonneg (max (1 - entropyScale f * collisionFunc f) 0)]
    nlinarith [entropyScale_pos f]
  exact ⟨hvar_le_G2, pow_le_pow_left₀ hG_pos.le hG_le_s 2⟩

/-- **Gaussian maximum-entropy bound for log-concave densities:** `N(X) ≤ Var(X)`. -/
lemma entropyPower_le_variance1D {f : Density 1} (hf : LogConcaveLineDensity f) :
    entropyPower f ≤ variance1D f := by
  obtain ⟨_, hcent_int, hvar_eq⟩ := variance1D_eq_central_second_moment hf
  have hv_pos : 0 < variance1D f := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ variance1D f := by
      rw [hvar_eq]; exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (pdf1_nonneg f x)
    have hv0 : ∫ x : ℝ, (x - mean1D f) ^ 2 * pdf1 f x = 0 := by linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (pdf1_nonneg f x)) hcent_int).mp hv0
    have hpdf0 : ∀ᵐ x : ℝ, pdf1 f x = 0 := by
      filter_upwards [hae0, ae_iff.mpr (show volume {x : ℝ | ¬x ≠ mean1D f} = 0 by
        have : {x : ℝ | ¬x ≠ mean1D f} = {mean1D f} := by ext x; simp
        rw [this]; exact Real.volume_singleton)] with x hx hne
      have hsq : (x - mean1D f) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
      exact (mul_eq_zero.mp hx).resolve_left hsq
    have h1 := pdf1_integral_one f
    have h2 : ∫ x : ℝ, pdf1 f x = 0 := by rw [integral_congr_ae hpdf0, integral_zero]
    linarith
  set f0 := shiftDensity (-mean1D f) f
  have hf0_ent : HasFiniteDiffEntropy f0 := by
    have hfin := logConcave_entropy_integrable hf
    unfold HasFiniteDiffEntropy
    have hiff := Bridge.integrable_fin1_iff (g := fun z => if pdf1 f0 z ≤ 0 then 0 else -pdf1 f0 z * Real.log (pdf1 f0 z))
    change Integrable (fun x : Fin 1 → ℝ => if pdf1 f0 (x 0) ≤ 0 then 0 else -pdf1 f0 (x 0) * Real.log (pdf1 f0 (x 0))) volume
    rw [hiff]
    dsimp only [f0]; simp_rw [pdf1_shiftDensity, sub_neg_eq_add]
    exact hfin.comp_add_right (mean1D f)
  have hf0_m2 : HasFiniteSecondMoment f0 := by
    unfold HasFiniteSecondMoment
    simp only [Fin.sum_univ_one]
    change Integrable (fun x : Fin 1 → ℝ => (x 0) ^ 2 * pdf1 f0 (x 0)) volume
    rw [Bridge.integrable_fin1_iff (g := fun z => z ^ 2 * pdf1 f0 z)]
    dsimp only [f0]; simp_rw [pdf1_shiftDensity, sub_neg_eq_add]
    have h := hcent_int.comp_add_right (mean1D f)
    exact h.congr (Eventually.of_forall fun z => by simp [add_sub_cancel_right])
  have hf0_var : ∫ x : Fin 1 → ℝ, (x 0) ^ 2 * f0.pdf x ≤ variance1D f := by
    change ∫ x : Fin 1 → ℝ, (x 0) ^ 2 * pdf1 f0 (x 0) ≤ variance1D f
    rw [Bridge.integral_fin1_eq (fun z => z ^ 2 * pdf1 f0 z)]
    dsimp only [f0]; simp_rw [pdf1_shiftDensity, sub_neg_eq_add]
    have h := integral_add_right_eq_self (μ := volume) (fun z : ℝ => (z - mean1D f) ^ 2 * pdf1 f z) (mean1D f)
    have h1 : (∫ z : ℝ, z ^ 2 * pdf1 f (z + mean1D f)) = ∫ z : ℝ, (z - mean1D f) ^ 2 * pdf1 f z := by
      rw [← h]; congr 1; funext z; rw [add_sub_cancel_right]
    rw [h1, ← hvar_eq]
  have hgauss := Bridge.diffEntropy_le_gaussian f0 hf0_ent hf0_m2 hv_pos hf0_var
  rw [diffEntropy_shiftDensity] at hgauss
  unfold entropyPower; simp only [Nat.cast_one, div_one]
  have h2pie : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  calc 1 / (2 * Real.pi * Real.exp 1) * Real.exp (2 * diffEntropy f)
      ≤ 1 / (2 * Real.pi * Real.exp 1) * Real.exp (Real.log (2 * Real.pi * Real.exp 1 * variance1D f)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = variance1D f := by rw [Real.exp_log (by positivity)]; field_simp [h2pie.ne']

/-- **Upper bound `C_{1,k}^* ≤ 2π / e`:** for any `k + 1` independent log-concave densities,
`N(X_0 + ... + X_k) ≤ (2π / e) * ∑ N(X_i)`. -/
theorem entropyPower_convTuple_le (k : ℕ) (fs : Fin (k + 1) → Density 1)
    (hfs : ∀ i, LogConcaveLineDensity (fs i)) :
    entropyPower (convTuple k fs) ≤ (2 * Real.pi / Real.exp 1) * ∑ i : Fin (k + 1), entropyPower (fs i) := by
  have hvar_sum : ∀ (m : ℕ) (gs : Fin (m + 1) → Density 1), (∀ i, LogConcaveLineDensity (gs i)) →
      variance1D (convTuple m gs) = ∑ i : Fin (m + 1), variance1D (gs i) := by
    intro m; induction m with
    | zero => intro gs _; simp [convTuple]
    | succ m ih =>
      intro gs hgs
      simp only [convTuple]
      rw [variance1D_convDensity (logConcave_convTuple m _ (fun i => hgs i.castSucc)) (hgs (Fin.last (m + 1))),
        ih _ (fun i => hgs i.castSucc)]
      exact (Fin.sum_univ_castSucc (fun i => variance1D (gs i))).symm
  have hS_lc := logConcave_convTuple k fs hfs
  calc entropyPower (convTuple k fs)
      ≤ variance1D (convTuple k fs) := entropyPower_le_variance1D hS_lc
    _ = ∑ i : Fin (k + 1), variance1D (fs i) := hvar_sum k fs hfs
    _ ≤ ∑ i : Fin (k + 1), (entropyScale (fs i)) ^ 2 :=
        Finset.sum_le_sum fun i _ => (variance1D_le_entropyScale_sq (hfs i)).1.trans (variance1D_le_entropyScale_sq (hfs i)).2
    _ = (2 * Real.pi / Real.exp 1) * ∑ i : Fin (k + 1), entropyPower (fs i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [entropyPower_eq_scale_sq]; field_simp [Real.pi_ne_zero, Real.exp_ne_zero 1]

theorem ksumConstant_le_two_pi_div_e (k : ℕ) :
    ksumConstant k ≤ 2 * Real.pi / Real.exp 1 := by
  cases k with
  | zero => unfold ksumConstant; positivity
  | succ k =>
    unfold ksumConstant
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨fs, hfs, rfl⟩
    have hden : 0 < ∑ i : Fin (k + 1), entropyPower (fs i) :=
      Finset.sum_pos (fun i _ => entropyPower_pos (fs i)) Finset.univ_nonempty
    exact (div_le_iff₀ hden).mpr (entropyPower_convTuple_le k fs hfs)

/-! ### Monotonicity of `ksumConstant` -/

lemma logConcave_gaussianDensity1D {v : ℝ} (hv : 0 < v) :
    LogConcaveLineDensity (Bridge.gaussianDensity1D v hv) := by
  have hsupp : {x : ℝ | 0 < (Bridge.gaussianDensity1D v hv).pdf (fun _ => x)} = univ := by
    ext x; simp only [mem_setOf_eq, mem_univ, iff_true]
    exact Bridge.gaussianPdf1D_pos hv x
  unfold LogConcaveLineDensity; rw [hsupp]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hlog : ∀ t : ℝ, Real.log ((Bridge.gaussianDensity1D v hv).pdf (fun _ => t)) =
      -((1 / 2 : ℝ) * Real.log (2 * Real.pi * v)) - t ^ 2 / (2 * v) := fun t =>
    Bridge.log_gaussianPdf1D hv t
  rw [hlog, hlog, hlog]
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * v)
  have hconst : a * (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v))) +
      b * (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v))) = -((1 / 2 : ℝ) * Real.log (2 * Real.pi * v)) := by
    rw [← add_mul, hab, one_mul]
  have hlin : a * (x ^ 2 / (2 * v)) + b * (y ^ 2 / (2 * v)) = (a * x ^ 2 + b * y ^ 2) / (2 * v) := by ring
  linarith

private lemma logConcave_hasFiniteSecondMoment {f : Density 1} (hf : LogConcaveLineDensity f) :
    HasFiniteSecondMoment f := by
  have h2 := logConcave_sq_integrable hf
  unfold HasFiniteSecondMoment; simp only [Fin.sum_univ_one]
  have heq : (fun x : Fin 1 → ℝ => (x 0) ^ 2 * f.pdf x) = fun x => (x 0) ^ 2 * pdf1 f (x 0) := by
    funext x; unfold pdf1; congr 1; exact congrArg f.pdf (funext fun i => by fin_cases i; rfl)
  rw [heq]
  exact (Bridge.integrable_fin1_iff (g := fun z => z ^ 2 * pdf1 f z)).mpr h2

/-- `ksumConstant` is nondecreasing for `k ≥ 1`: `C_{1,k}^* ≤ C_{1,k+1}^*`. -/
theorem ksumConstant_mono {k : ℕ} (hk : 1 ≤ k) :
    ksumConstant k ≤ ksumConstant (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hbdd : BddAbove {r : ℝ | ∃ (fs : Fin (m + 2) → Density 1),
      (∀ i, LogConcaveLineDensity (fs i)) ∧
      r = entropyPower (convTuple (m + 1) fs) / ∑ i : Fin (m + 2), entropyPower (fs i)} :=
    ⟨2 * Real.pi / Real.exp 1, by
      rintro _ ⟨fs, hfs, rfl⟩
      have hden : 0 < ∑ i : Fin (m + 2), entropyPower (fs i) :=
        Finset.sum_pos (fun i _ => entropyPower_pos (fs i)) Finset.univ_nonempty
      exact (div_le_iff₀ hden).mpr (entropyPower_convTuple_le (m + 1) fs hfs)⟩
  have hnonneg : 0 ≤ ksumConstant (m + 2) := by
    unfold ksumConstant
    have hmem : entropyPower (convTuple (m + 1) (fun _ => standardExponential)) /
        ∑ i : Fin (m + 2), entropyPower standardExponential ∈
        {r : ℝ | ∃ (fs : Fin (m + 2) → Density 1),
          (∀ i, LogConcaveLineDensity (fs i)) ∧
          r = entropyPower (convTuple (m + 1) fs) / ∑ i : Fin (m + 2), entropyPower (fs i)} :=
      ⟨fun _ => standardExponential, fun _ => logConcaveLineDensity_standardExponential, rfl⟩
    exact le_trans (div_nonneg (entropyPower_pos _).le
      (Finset.sum_nonneg fun _ _ => (entropyPower_pos _).le)) (le_csSup hbdd hmem)
  unfold ksumConstant
  refine Real.sSup_le ?_ hnonneg
  rintro _ ⟨fs, hfs, rfl⟩
  set S := convTuple m fs
  have hS_lc := logConcave_convTuple m fs hfs
  have hS_ent : HasFiniteDiffEntropy S := (logConcave_basic_integrability hS_lc).2.2.2.2
  have hS_m2 : HasFiniteSecondMoment S := logConcave_hasFiniteSecondMoment hS_lc
  set D := ∑ i : Fin (m + 1), entropyPower (fs i)
  have hD_pos : 0 < D := Finset.sum_pos (fun i _ => entropyPower_pos (fs i)) Finset.univ_nonempty
  have hstep : ∀ t : ℝ, 0 < t → entropyPower S / (D + t) ≤ ksumConstant (m + 2) := fun t ht => by
    let gs : Fin (m + 2) → Density 1 := Fin.snoc fs (Bridge.gaussianDensity1D t ht)
    have hgs : ∀ i, LogConcaveLineDensity (gs i) := fun i => by
      refine Fin.lastCases ?_ ?_ i
      · simp only [gs, Fin.snoc_last]; exact logConcave_gaussianDensity1D ht
      · intro j; simp only [gs, Fin.snoc_castSucc]; exact hfs j
    have hconv_eq : convTuple (m + 1) gs = Bridge.awgnOutputDensity S t ht := by
      simp only [convTuple]
      have h1 : (fun i : Fin (m + 1) => gs i.castSucc) = fs := by funext i; simp [gs]
      rw [h1, show gs (Fin.last (m + 1)) = Bridge.gaussianDensity1D t ht by simp [gs],
        Bridge.convDensity_gaussian_eq_awgn S ht]
    have hsum_eq : ∑ i : Fin (m + 2), entropyPower (gs i) = D + t := by
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin (m + 1), entropyPower (gs i.castSucc) = D := by
        dsimp only [D]; refine Finset.sum_congr rfl fun i _ => by simp [gs]
      rw [h1, show gs (Fin.last (m + 1)) = Bridge.gaussianDensity1D t ht by simp [gs],
        Bridge.entropyPower_gaussianDensity1D ht]
    have hge : entropyPower S ≤ entropyPower (convTuple (m + 1) gs) := by
      rw [hconv_eq]; linarith [Bridge.entropyPower_awgnOutput_ge S hS_ent hS_m2 ht]
    calc entropyPower S / (D + t)
        ≤ entropyPower (convTuple (m + 1) gs) / ∑ i : Fin (m + 2), entropyPower (gs i) := by
          rw [hsum_eq]; exact div_le_div_of_nonneg_right hge (by positivity)
      _ ≤ ksumConstant (m + 2) := le_csSup hbdd ⟨gs, hgs, rfl⟩
  have hlim : Tendsto (fun t : ℝ => entropyPower S / (D + t)) (𝓝[>] 0) (𝓝 (entropyPower S / D)) := by
    have hc : ContinuousAt (fun t : ℝ => entropyPower S / (D + t)) 0 :=
      ContinuousAt.div (f := fun _ => entropyPower S) (g := fun t => D + t)
        continuousAt_const (continuousAt_const.add continuousAt_id) (show D + 0 ≠ 0 by linarith)
    simpa [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hstep t ht)

/-! ### Convergence `ksumConstant k → 2π / e` via `Gamma(k, 1)` -/

/-- Exact density of the `(m + 1)`-fold convolution of `standardExponential` is
`x^m * exp(-x) / m!` on `(0, ∞)`. -/
lemma pdf1_convTuple_standardExponential (m : ℕ) :
    ∀ z : ℝ, pdf1 (convTuple m (fun _ => standardExponential)) z =
      if 0 < z then z ^ m * Real.exp (-z) / (m ! : ℝ) else 0 := by
  induction m with
  | zero =>
    intro z
    change (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) z = _
    by_cases hz : 0 < z
    · rw [Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz), ite_eq_left hz]; simp
    · rw [Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz), ite_eq_right hz]
  | succ m ih =>
    intro z
    simp only [convTuple]
    rw [pdf1_convDensity]
    simp_rw [ih]
    by_cases hz : 0 < z
    · rw [ite_eq_left hz]
      have heq : (fun y : ℝ => (if 0 < y then y ^ m * Real.exp (-y) / (m ! : ℝ) else 0) *
            pdf1 standardExponential (z - y)) =
          (Ioo 0 z).indicator (fun y => (Real.exp (-z) / (m ! : ℝ)) * y ^ m) := by
        funext y
        change (if 0 < y then y ^ m * Real.exp (-y) / (m ! : ℝ) else 0) *
          (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (z - y) = _
        by_cases hy : y ∈ Ioo 0 z
        · have hzy : z - y ∈ Ioi (0 : ℝ) := sub_pos.mpr hy.2
          rw [Set.indicator_of_mem hy, ite_eq_left hy.1, Set.indicator_of_mem hzy]
          have hexp : Real.exp (-y) * Real.exp (-(z - y)) = Real.exp (-z) := by
            rw [← Real.exp_add]; congr 1; ring
          calc y ^ m * Real.exp (-y) / (m ! : ℝ) * Real.exp (-(z - y))
              = (Real.exp (-y) * Real.exp (-(z - y))) / (m ! : ℝ) * y ^ m := by ring
            _ = Real.exp (-z) / (m ! : ℝ) * y ^ m := by rw [hexp]
        · rw [Set.indicator_of_notMem hy]
          by_cases hy0 : 0 < y
          · have hzy : z - y ∉ Ioi (0 : ℝ) := fun h => hy ⟨hy0, sub_pos.mp h⟩
            rw [Set.indicator_of_notMem hzy, mul_zero]
          · rw [ite_eq_right hy0, zero_mul]
      rw [heq, integral_indicator measurableSet_Ioo, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
        integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac, hm1]
    · rw [ite_eq_right hz]
      have heq : (fun y : ℝ => (if 0 < y then y ^ m * Real.exp (-y) / (m ! : ℝ) else 0) *
            pdf1 standardExponential (z - y)) = fun _ => 0 := by
        funext y
        by_cases hy0 : 0 < y
        · have hzy : z - y ∉ Ioi (0 : ℝ) := by change ¬(0 < z - y); linarith
          change (if 0 < y then y ^ m * Real.exp (-y) / (m ! : ℝ) else 0) *
            (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (z - y) = 0
          rw [Set.indicator_of_notMem hzy, mul_zero]
        · rw [ite_eq_right hy0, zero_mul]
      rw [heq, integral_zero]

set_option maxHeartbeats 800000 in
/-- `Tendsto ksumConstant atTop (𝓝 (2 * Real.pi / Real.exp 1))`. -/
theorem ksumConstant_tendsto :
    Tendsto ksumConstant atTop (𝓝 (2 * Real.pi / Real.exp 1)) := by
  set Elog : ℕ → ℝ := fun m => (m ! : ℝ)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x) * Real.log x
  have hxm_int : ∀ m : ℕ, IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-x)) (Ioi (0 : ℝ)) volume := fun m => by
    have h := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, add_sub_cancel_right]; ring
  have hxm_val : ∀ m : ℕ, ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x) = (m ! : ℝ) := fun m => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1) (by positivity) (by norm_num)
    have hG : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := Real.Gamma_nat_eq_factorial m
    rw [hG, div_self one_ne_zero, Real.one_rpow, one_mul] at h
    refine (setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_).trans h
    simp only [one_mul, add_sub_cancel_right, Real.rpow_natCast]
  have hxmlog_int : ∀ m : ℕ, IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-x) * Real.log x) (Ioi (0 : ℝ)) volume := fun m => by
    have hlog_norm : IntegrableOn (fun t : ℝ => |Real.log t|) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.congr_fun integrableOn_log_Ioo.1.norm (fun t _ => Real.norm_eq_abs _) measurableSet_Ioo
    have hdom : IntegrableOn (fun x : ℝ => (Ioo (0 : ℝ) 1).indicator (fun t => |Real.log t|) x +
        x ^ (m + 1) * Real.exp (-x)) (Ioi (0 : ℝ)) volume :=
      ((hlog_norm.integrable_indicator measurableSet_Ioo).integrableOn).add (hxm_int (m + 1))
    refine hdom.mono'
      ((((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).measurable.mul
        Real.measurable_log).aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le m) (Real.exp_pos _).le)]
      by_cases hx1 : x < 1
      · rw [Set.indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx0, hx1⟩)]
        have hle1 : x ^ m * Real.exp (-x) ≤ 1 := by
          have hp1 : x ^ m ≤ 1 := pow_le_one₀ hx0.le hx1.le
          have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith [pow_nonneg hx0.le m, Real.exp_pos (-x)]
        have h2 : 0 ≤ x ^ (m + 1) * Real.exp (-x) := mul_nonneg (pow_nonneg hx0.le _) (Real.exp_pos _).le
        nlinarith [abs_nonneg (Real.log x)]
      · push Not at hx1
        rw [Set.indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from fun h => not_lt.mpr hx1 h.2), zero_add]
        have hlog_le : |Real.log x| ≤ x := by
          rw [abs_of_nonneg (Real.log_nonneg hx1)]
          linarith [Real.log_le_sub_one_of_pos hx0]
        rw [pow_succ']
        calc x ^ m * Real.exp (-x) * |Real.log x|
            ≤ x ^ m * Real.exp (-x) * x := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (pow_nonneg hx0.le m) (Real.exp_pos _).le)
          _ = x * x ^ m * Real.exp (-x) := by ring)
  -- 1. Recurrence `Elog (m + 1) = Elog m + 1 / (m + 1)` via FTC on `t^(m+1) * exp(-t) * log t`:
  have hrec : ∀ m : ℕ, Elog (m + 1) = Elog m + 1 / ((m : ℝ) + 1) := fun m => by
    have hftc : ∫ x in Ioi (0 : ℝ), ((m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x +
        x ^ m * Real.exp (-x) - x ^ (m + 1) * Real.exp (-x) * Real.log x) = 0 := by
      have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => t ^ (m + 1) * Real.exp (-t) * Real.log t)
          ((m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x +
            x ^ m * Real.exp (-x) - x ^ (m + 1) * Real.exp (-x) * Real.log x) x := fun x hx => by
        have hx0 : 0 < x := hx
        have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) ((m + 1 : ℝ) * x ^ m) x := by
          simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (m + 1) x
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id x).neg.exp
        have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
        have hd := (h1.mul h2).mul h3
        refine hd.congr_deriv ?_
        have hxne : x ≠ 0 := hx0.ne'
        simp only [Pi.mul_apply, pow_succ]; field_simp [hxne]; ring
      have h1_int : IntegrableOn (fun x : ℝ => (m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x) (Ioi (0 : ℝ)) volume :=
        IntegrableOn.congr_fun ((hxmlog_int m).const_mul ((m : ℝ) + 1)) (fun x _ => by ring) measurableSet_Ioi
      have hint_tot : IntegrableOn (fun x : ℝ => (m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x +
          x ^ m * Real.exp (-x) - x ^ (m + 1) * Real.exp (-x) * Real.log x) (Ioi (0 : ℝ)) volume :=
        (h1_int.add (hxm_int m)).sub (hxmlog_int (m + 1))
      -- `t * log t → 0` as `t → 0⁺`:
      have htlog0 : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := h.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
        have hneg := hcomp.neg
        rw [neg_zero] at hneg
        refine hneg.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
        simp only [Function.comp_def, pow_one, neg_neg, Real.exp_log (show 0 < t from ht)]; ring
      have hlim0 : Tendsto (fun t : ℝ => t ^ (m + 1) * Real.exp (-t) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun t : ℝ => t ^ m * Real.exp (-t)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ m * Real.exp (-0))) :=
          (((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have h3 := h2.mul htlog0
        rw [mul_zero] at h3
        refine h3.congr fun t => by rw [pow_succ]; ring
      have hlimInf : Tendsto (fun t : ℝ => t ^ (m + 1) * Real.exp (-t) * Real.log t) atTop (𝓝 0) := by
        have hdom : Tendsto (fun t : ℝ => t ^ (m + 2) * Real.exp (-t)) atTop (𝓝 0) :=
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 2)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg ht0.le _) (Real.exp_pos _).le),
          abs_of_nonneg (Real.log_nonneg ht), pow_succ]
        have hlog : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
        calc t ^ (m + 1) * Real.exp (-t) * Real.log t
            ≤ t ^ (m + 1) * Real.exp (-t) * t := mul_le_mul_of_nonneg_left hlog (mul_nonneg (pow_nonneg ht0.le _) (Real.exp_pos _).le)
          _ = t ^ (m + 1) * t * Real.exp (-t) := by ring
      -- Use `integral_Ioi_of_hasDerivAt_of_tendsto` on `F(t) = if t = 0 then 0 else t^(m+1) * exp(-t) * log t`!
      set F : ℝ → ℝ := fun t => if t = 0 then 0 else t ^ (m + 1) * Real.exp (-t) * Real.log t
      have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
        rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have h1 : Tendsto F (𝓝[>] 0) (𝓝 0) :=
          hlim0.congr' (eventually_nhdsWithin_of_forall fun t ht => by simp [F, (show 0 < t from ht).ne'])
        obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1 ε hε
        refine ⟨δ, hδ, fun t ht hdist => ?_⟩
        by_cases ht0 : t = 0
        · subst ht0; simpa [F] using hε
        · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          simpa [F] using hδ_spec ht_pos hdist
      have hF_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F
          ((m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x +
            x ^ m * Real.exp (-x) - x ^ (m + 1) * Real.exp (-x) * Real.log x) x := fun x hx => by
        refine (hderiv x hx).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < x from hx)] with t ht
        simp [F, (show 0 < t from ht).ne']
      have hF_inf : Tendsto F atTop (𝓝 0) :=
        hlimInf.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [F, ht.ne'])
      have hres := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hint_tot hF_inf
      simpa [F] using hres
    have h1_int : IntegrableOn (fun x : ℝ => (m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x) (Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun ((hxmlog_int m).const_mul ((m : ℝ) + 1)) (fun x _ => by ring) measurableSet_Ioi
    have h12_int : IntegrableOn (fun x : ℝ => (m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x + x ^ m * Real.exp (-x))
        (Ioi (0 : ℝ)) volume := h1_int.add (hxm_int m)
    rw [integral_sub h12_int (hxmlog_int (m + 1)), integral_add h1_int (hxm_int m), hxm_val m] at hftc
    have hconst : ∫ x in Ioi (0 : ℝ), (m + 1 : ℝ) * x ^ m * Real.exp (-x) * Real.log x =
        ((m : ℝ) + 1) * ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x) * Real.log x := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hconst] at hftc
    dsimp only [Elog]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hm1]; linarith
  -- 2. Jensen: `Elog m ≤ log (m + 1)`:
  have hjensen : ∀ m : ℕ, Elog m ≤ Real.log ((m : ℝ) + 1) := fun m => by
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have hfac : 0 < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hpt : ∀ x ∈ Ioi (0 : ℝ), x ^ m * Real.exp (-x) * Real.log x ≤
        x ^ m * Real.exp (-x) * (Real.log ((m : ℝ) + 1) + x / ((m : ℝ) + 1) - 1) := fun x hx => by
      have hx0 : 0 < x := hx
      have hlog : Real.log x ≤ Real.log ((m : ℝ) + 1) + x / ((m : ℝ) + 1) - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hx0 hm1)
        rw [Real.log_div hx0.ne' hm1.ne'] at h; linarith
      exact mul_le_mul_of_nonneg_left hlog (mul_nonneg (pow_nonneg hx0.le m) (Real.exp_pos _).le)
    have hrhs_int : IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-x) * (Real.log ((m : ℝ) + 1) + x / ((m : ℝ) + 1) - 1))
        (Ioi (0 : ℝ)) volume := by
      have heq : (fun x : ℝ => x ^ m * Real.exp (-x) * (Real.log ((m : ℝ) + 1) + x / ((m : ℝ) + 1) - 1)) =
          fun x => (Real.log ((m : ℝ) + 1) - 1) * (x ^ m * Real.exp (-x)) +
            ((m : ℝ) + 1)⁻¹ * (x ^ (m + 1) * Real.exp (-x)) := by
        funext x; rw [pow_succ]; ring
      rw [heq]; exact ((hxm_int m).const_mul _).add ((hxm_int (m + 1)).const_mul _)
    have hint_le := setIntegral_mono_on (hxmlog_int m) hrhs_int measurableSet_Ioi hpt
    have hrhs_val : ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x) * (Real.log ((m : ℝ) + 1) + x / ((m : ℝ) + 1) - 1) =
        (m ! : ℝ) * Real.log ((m : ℝ) + 1) := by
      have heq : (fun x : ℝ => x ^ m * Real.exp (-x) * (Real.log ((m : ℝ) + 1) + x / ((m : ℝ) + 1) - 1)) =
          fun x => (Real.log ((m : ℝ) + 1) - 1) * (x ^ m * Real.exp (-x)) +
            ((m : ℝ) + 1)⁻¹ * (x ^ (m + 1) * Real.exp (-x)) := by
        funext x; rw [pow_succ]; ring
      rw [heq, integral_add ((hxm_int m).const_mul _) ((hxm_int (m + 1)).const_mul _),
        integral_const_mul, integral_const_mul, hxm_val m, hxm_val (m + 1),
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hm1.ne']; ring
    rw [hrhs_val] at hint_le
    dsimp only [Elog]
    rw [inv_mul_le_iff₀ hfac]; exact hint_le
  -- 3. Backward telescoping: for `m ≥ 1`, `log (m + 1) - Elog m ≥ 1 / (2 * (m + 1)) - 1 / (6 * m^2)`:
  have hgap : ∀ m : ℕ, 1 ≤ m →
      1 / (2 * ((m : ℝ) + 1)) - 1 / (6 * (m : ℝ) ^ 2) ≤ Real.log ((m : ℝ) + 1) - Elog m := by
    intro m hm
    set a : ℕ → ℝ := fun j => Real.log ((j : ℝ) + 1) - Elog j
    have hstep : ∀ j : ℕ, 1 / (2 * ((j : ℝ) + 1) ^ 2) - 1 / (3 * ((j : ℝ) + 1) ^ 3) ≤ a j - a (j + 1) := fun j => by
      dsimp only [a]; rw [hrec j]
      set u := 1 / ((j : ℝ) + 1)
      have hu0 : 0 < u := by dsimp only [u]; positivity
      have hlog_u : Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1) = Real.log (1 + u) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; dsimp only [u]; field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]
      have hlog_ub : Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
        set G : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
        have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G (t ^ 3 / (1 + t)) t := fun t ht => by
          have ht1 : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
          have h1 := (((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const 2))).add
            ((hasDerivAt_pow 3 t).div_const 3)).sub (((hasDerivAt_id t).const_add 1).log ht1.ne')
          refine h1.congr_deriv ?_; dsimp only [id_eq]; field_simp [ht1.ne']; ring
        have hmono : MonotoneOn G (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht0 : 0 ≤ t := interior_subset ht
            rw [(hd t (interior_subset ht)).deriv]; positivity)
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0.le) hu0.le
        simp only [G, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
          zero_div, sub_zero, add_zero, Real.log_one] at h0
        linarith
      rw [Nat.cast_add, Nat.cast_one]
      have h2 : u ^ 2 / 2 = 1 / (2 * ((j : ℝ) + 1) ^ 2) := by
        dsimp only [u]; field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]
      have h3 : u ^ 3 / 3 = 1 / (3 * ((j : ℝ) + 1) ^ 3) := by
        dsimp only [u]; field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]
      linarith
    have htel_a : ∀ N : ℕ, a m - a (m + N) = ∑ i ∈ Finset.range N, (a (m + i) - a (m + i + 1)) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ← ih]; ring_nf
    have htel_2 : ∀ N : ℕ, 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + N + 1) =
        ∑ i ∈ Finset.range N, (1 / ((m + i : ℕ) + 1 : ℝ) - 1 / ((m + i : ℕ) + 2 : ℝ)) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring
    have htel_3 : ∀ N : ℕ, ∑ i ∈ Finset.range N,
        (1 / (2 * ((m + i : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + i : ℕ) + 1 : ℝ) ^ 2)) =
        1 / (2 * (m : ℝ) ^ 2) - 1 / (2 * ((m + N : ℕ) : ℝ) ^ 2) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hsum_N : ∀ N : ℕ, 1 / (2 * ((m : ℝ) + 1)) - 1 / (2 * ((m : ℝ) + N + 1)) - 1 / (6 * (m : ℝ) ^ 2) ≤ a m := fun N => by
      have ha_nn : 0 ≤ a (m + N) := sub_nonneg.mpr (hjensen (m + N))
      have hsum_ge : ∑ i ∈ Finset.range N, (1 / (2 * ((m + i : ℕ) + 1 : ℝ) ^ 2) - 1 / (3 * ((m + i : ℕ) + 1 : ℝ) ^ 3)) ≤
          a m - a (m + N) := by
        rw [htel_a N]; exact Finset.sum_le_sum fun i _ => hstep (m + i)
      have hsq_ge : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + N + 1) ≤
          ∑ i ∈ Finset.range N, 1 / ((m + i : ℕ) + 1 : ℝ) ^ 2 := by
        rw [htel_2 N]; refine Finset.sum_le_sum fun i _ => ?_
        have h1 : 0 < ((m + i : ℕ) + 1 : ℝ) := by positivity
        have h2 : 0 < ((m + i : ℕ) + 2 : ℝ) := by positivity
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (mul_pos h1 h2) (sq_pos_of_pos h1)]
        nlinarith
      have hcu_le : ∑ i ∈ Finset.range N, 1 / ((m + i : ℕ) + 1 : ℝ) ^ 3 ≤ 1 / (2 * (m : ℝ) ^ 2) := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        calc ∑ i ∈ Finset.range N, 1 / ((m + i : ℕ) + 1 : ℝ) ^ 3
            ≤ ∑ i ∈ Finset.range N, (1 / (2 * ((m + i : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + i : ℕ) + 1 : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : 0 < ((m + i : ℕ) : ℝ) := by positivity
              have h2 : 0 < ((m + i : ℕ) + 1 : ℝ) := by positivity
              rw [div_sub_div _ _ (by positivity) (by positivity),
                div_le_div_iff₀ (pow_pos h2 3) (by positivity)]
              nlinarith [sq_nonneg ((m + i : ℕ) : ℝ)]
          _ = 1 / (2 * (m : ℝ) ^ 2) - 1 / (2 * ((m + N : ℕ) : ℝ) ^ 2) := htel_3 N
          _ ≤ 1 / (2 * (m : ℝ) ^ 2) := by linarith [show (0 : ℝ) ≤ 1 / (2 * ((m + N : ℕ) : ℝ) ^ 2) by positivity]
      rw [Finset.sum_sub_distrib] at hsum_ge
      have hsum1 : ∑ i ∈ Finset.range N, 1 / (2 * ((m + i : ℕ) + 1 : ℝ) ^ 2) =
          (1 / 2) * ∑ i ∈ Finset.range N, 1 / ((m + i : ℕ) + 1 : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [(by positivity : ((m + i : ℕ) + 1 : ℝ) ≠ 0)]
      have hsum2 : ∑ i ∈ Finset.range N, 1 / (3 * ((m + i : ℕ) + 1 : ℝ) ^ 3) =
          (1 / 3) * ∑ i ∈ Finset.range N, 1 / ((m + i : ℕ) + 1 : ℝ) ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [(by positivity : ((m + i : ℕ) + 1 : ℝ) ≠ 0)]
      rw [hsum1, hsum2] at hsum_ge
      have hhalf : (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + N + 1)) =
          1 / (2 * ((m : ℝ) + 1)) - 1 / (2 * ((m : ℝ) + N + 1)) := by
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + N + 1 ≠ 0)]
      have hthird : (1 / 3 : ℝ) * (1 / (2 * (m : ℝ) ^ 2)) = 1 / (6 * (m : ℝ) ^ 2) := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        field_simp [hm_pos.ne']; ring
      linarith
    have hlim : Tendsto (fun N : ℕ => 1 / (2 * ((m : ℝ) + 1)) - 1 / (2 * ((m : ℝ) + N + 1)) - 1 / (6 * (m : ℝ) ^ 2))
        atTop (𝓝 (1 / (2 * ((m : ℝ) + 1)) - 0 - 1 / (6 * (m : ℝ) ^ 2))) := by
      refine (tendsto_const_nhds.sub ?_).sub tendsto_const_nhds
      have hden : Tendsto (fun N : ℕ => 2 * ((m : ℝ) + N + 1)) atTop atTop := by
        have h1 : Tendsto (fun N : ℕ => (m : ℝ) + (N : ℝ) + 1) atTop atTop :=
          (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        exact Tendsto.const_mul_atTop (by norm_num) h1
      exact tendsto_const_nhds.div_atTop hden
    simpa [sub_zero] using le_of_tendsto hlim (Eventually.of_forall hsum_N)
  -- 4. Compute `diffEntropy (Gamma(m+1, 1)) = (m + 1) + log (m!) - m * Elog m` and apply Stirling + `hgap`:
  have hgamma_ent : ∀ m : ℕ, 1 ≤ m →
      (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * ((m : ℝ) + 1)) -
        ((1 / 2) * Real.log (1 + 1 / (m : ℝ)) + 1 / (2 * ((m : ℝ) + 1)) + 1 / (6 * (m : ℝ))) ≤
        diffEntropy (convTuple m (fun _ => standardExponential)) := by
    intro m hm
    set Gm := convTuple m (fun _ => standardExponential)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfac : 0 < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hent_eq : diffEntropy Gm = ((m : ℝ) + 1) + Real.log (m ! : ℝ) - (m : ℝ) * Elog m := by
      rw [diffEntropy_eq_integral_pdf1]
      have hpt : ∀ x : ℝ, (if pdf1 Gm x ≤ 0 then 0 else -pdf1 Gm x * Real.log (pdf1 Gm x)) =
          (Ioi (0 : ℝ)).indicator (fun x =>
            (m ! : ℝ)⁻¹ * (x ^ (m + 1) * Real.exp (-x)) +
            (Real.log (m ! : ℝ) * (m ! : ℝ)⁻¹) * (x ^ m * Real.exp (-x)) -
            ((m : ℝ) * (m ! : ℝ)⁻¹) * (x ^ m * Real.exp (-x) * Real.log x)) x := fun x => by
        rw [pdf1_convTuple_standardExponential m x]
        by_cases hx : 0 < x
        · have hpos : 0 < x ^ m * Real.exp (-x) / (m ! : ℝ) := by positivity
          rw [ite_eq_left hx, ite_eq_right (not_le.mpr hpos), Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
            Real.log_div (by positivity) hfac.ne', Real.log_mul (by positivity) (Real.exp_ne_zero _),
            Real.log_pow, Real.log_exp, pow_succ]
          field_simp [hfac.ne']; ring
        · rw [ite_eq_right hx, ite_eq_left le_rfl, Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
      simp_rw [hpt]
      have ha_int : IntegrableOn (fun x : ℝ => (m ! : ℝ)⁻¹ * (x ^ (m + 1) * Real.exp (-x)) +
          (Real.log (m ! : ℝ) * (m ! : ℝ)⁻¹) * (x ^ m * Real.exp (-x))) (Ioi (0 : ℝ)) volume :=
        ((hxm_int (m + 1)).const_mul _).add ((hxm_int m).const_mul _)
      rw [integral_indicator measurableSet_Ioi,
        integral_sub ha_int ((hxmlog_int m).const_mul _),
        integral_add ((hxm_int (m + 1)).const_mul _) ((hxm_int m).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hxm_val (m + 1), hxm_val m, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      dsimp only [Elog]; field_simp [hfac.ne']
    rw [hent_eq]
    have hst := Stirling.le_log_factorial_stirling (show m ≠ 0 by omega)
    have hgm := hgap m hm
    have hmlog : (m : ℝ) * Real.log (1 + 1 / (m : ℝ)) ≤ 1 := by
      have h1 : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (m : ℝ) by positivity)]
      calc (m : ℝ) * Real.log (1 + 1 / (m : ℝ)) ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = 1 := by field_simp [hm_pos.ne']
    have hlog_split : Real.log ((m : ℝ) + 1) = Real.log (m : ℝ) + Real.log (1 + 1 / (m : ℝ)) := by
      rw [← Real.log_mul hm_pos.ne' (by positivity)]; congr 1; field_simp [hm_pos.ne']
    have hlog_tgt : Real.log (2 * Real.pi * Real.exp 1 * ((m : ℝ) + 1)) =
        Real.log (2 * Real.pi) + 1 + Real.log (m : ℝ) + Real.log (1 + 1 / (m : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_ne_zero 1),
        Real.log_exp, hlog_split]; ring
    rw [hlog_tgt]
    have hmg : (m : ℝ) * (1 / (2 * ((m : ℝ) + 1)) - 1 / (6 * (m : ℝ) ^ 2)) =
        1 / 2 - 1 / (2 * ((m : ℝ) + 1)) - 1 / (6 * (m : ℝ)) := by
      field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    have hm_gap : (m : ℝ) * (1 / (2 * ((m : ℝ) + 1)) - 1 / (6 * (m : ℝ) ^ 2)) ≤ (m : ℝ) * (Real.log ((m : ℝ) + 1) - Elog m) :=
      mul_le_mul_of_nonneg_left hgm hm_pos.le
    rw [hmg, hlog_split] at hm_gap
    linarith
  have hlower : ∀ m : ℕ, 1 ≤ m →
      (2 * Real.pi / Real.exp 1) * Real.exp (-2 * ((1 / 2) * Real.log (1 + 1 / (m : ℝ)) +
        1 / (2 * ((m : ℝ) + 1)) + 1 / (6 * (m : ℝ)))) ≤ ksumConstant (m + 1) := fun m hm => by
    have hbdd : BddAbove {r : ℝ | ∃ (fs : Fin (m + 1) → Density 1),
        (∀ i, LogConcaveLineDensity (fs i)) ∧
        r = entropyPower (convTuple m fs) / ∑ i : Fin (m + 1), entropyPower (fs i)} :=
      ⟨2 * Real.pi / Real.exp 1, by
        rintro _ ⟨fs, hfs, rfl⟩
        have hden : 0 < ∑ i : Fin (m + 1), entropyPower (fs i) :=
          Finset.sum_pos (fun i _ => entropyPower_pos (fs i)) Finset.univ_nonempty
        exact (div_le_iff₀ hden).mpr (entropyPower_convTuple_le m fs hfs)⟩
    have hmem : entropyPower (convTuple m (fun _ => standardExponential)) /
        ∑ i : Fin (m + 1), entropyPower standardExponential ≤ ksumConstant (m + 1) :=
      le_csSup hbdd ⟨fun _ => standardExponential, fun _ => logConcaveLineDensity_standardExponential, rfl⟩
    have hden_eq : ∑ _i : Fin (m + 1), entropyPower standardExponential =
        ((m : ℝ) + 1) * (Real.exp 1 / (2 * Real.pi)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      congr 1; unfold entropyPower; simp only [Nat.cast_one, div_one, diffEntropy_standardExponential]
      rw [show (2 : ℝ) * 1 = 1 + 1 by ring, Real.exp_add]; field_simp [Real.pi_ne_zero, Real.exp_ne_zero 1]
    set err := (1 / 2) * Real.log (1 + 1 / (m : ℝ)) + 1 / (2 * ((m : ℝ) + 1)) + 1 / (6 * (m : ℝ))
    have hN_ge : ((m : ℝ) + 1) * Real.exp (-2 * err) ≤ entropyPower (convTuple m (fun _ => standardExponential)) := by
      unfold entropyPower; simp only [Nat.cast_one, div_one]
      have hh := hgamma_ent m hm
      have hexp : Real.exp (Real.log (2 * Real.pi * Real.exp 1 * ((m : ℝ) + 1)) - 2 * err) ≤
          Real.exp (2 * diffEntropy (convTuple m (fun _ => standardExponential))) :=
        Real.exp_le_exp.mpr (by dsimp only [err]; linarith)
      rw [Real.exp_sub, Real.exp_log (by positivity)] at hexp
      have h2pie : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      calc ((m : ℝ) + 1) * Real.exp (-2 * err)
          = 1 / (2 * Real.pi * Real.exp 1) * (2 * Real.pi * Real.exp 1 * ((m : ℝ) + 1) / Real.exp (2 * err)) := by
            rw [show (-2 : ℝ) * err = -(2 * err) by ring, Real.exp_neg]; field_simp [h2pie.ne']
        _ ≤ 1 / (2 * Real.pi * Real.exp 1) * Real.exp (2 * diffEntropy (convTuple m (fun _ => standardExponential))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    calc (2 * Real.pi / Real.exp 1) * Real.exp (-2 * err)
        = (((m : ℝ) + 1) * Real.exp (-2 * err)) / (((m : ℝ) + 1) * (Real.exp 1 / (2 * Real.pi))) := by
          field_simp [Real.pi_ne_zero, Real.exp_ne_zero 1, (by positivity : (m : ℝ) + 1 ≠ 0)]
      _ ≤ entropyPower (convTuple m (fun _ => standardExponential)) /
            ∑ i : Fin (m + 1), entropyPower standardExponential := by
          rw [hden_eq]; exact div_le_div_of_nonneg_right hN_ge (by positivity)
      _ ≤ ksumConstant (m + 1) := hmem
  have herr_lim : Tendsto (fun k : ℕ => (1 / 2) * Real.log (1 + 1 / ((k - 1 : ℕ) : ℝ)) +
      1 / (2 * (((k - 1 : ℕ) : ℝ) + 1)) + 1 / (6 * ((k - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
    have hinv : Tendsto (fun k : ℕ => 1 / ((k - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hshift
    have hlog : Tendsto (fun k : ℕ => (1 / 2) * Real.log (1 + 1 / ((k - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 1 + 1 / ((k - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hinv
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h2
      simpa [Function.comp_def] using h2.const_mul (1 / 2 : ℝ)
    have ht2 : Tendsto (fun k : ℕ => 1 / (2 * (((k - 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) (hshift.atTop_add tendsto_const_nhds))
    have ht3 : Tendsto (fun k : ℕ => 1 / (6 * ((k - 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) hshift)
    simpa using (hlog.add ht2).add ht3
  have hlow_lim : Tendsto (fun k : ℕ => (2 * Real.pi / Real.exp 1) *
      Real.exp (-2 * ((1 / 2) * Real.log (1 + 1 / ((k - 1 : ℕ) : ℝ)) +
        1 / (2 * (((k - 1 : ℕ) : ℝ) + 1)) + 1 / (6 * ((k - 1 : ℕ) : ℝ))))) atTop (𝓝 (2 * Real.pi / Real.exp 1)) := by
    have h1 := ((Real.continuous_exp.tendsto 0).comp (by simpa using herr_lim.const_mul (-2 : ℝ))).const_mul (2 * Real.pi / Real.exp 1)
    simpa [Function.comp_def] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_
    (Eventually.of_forall ksumConstant_le_two_pi_div_e)
  filter_upwards [eventually_ge_atTop 2] with k hk
  have h1 := hlower (k - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h1

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
