import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.SmoothDensity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Relative entropy through densities, mutual information of additive channels, data processing
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge InformationTheory
open scoped ENNReal NNReal

section General
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `P` has the positive density `p` with respect to `ρ`. -/
structure HasDens (ρ P : Measure Ω) (p : Ω → ℝ) : Prop where
  meas : Measurable p
  pos : ∀ ω, 0 < p ω
  eq : P = ρ.withDensity fun ω => ENNReal.ofReal (p ω)

variable {ρ P Q : Measure Ω} {p q : Ω → ℝ} [SigmaFinite ρ]
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma HasDens.llr_eq (hp : HasDens ρ P p) (hq : HasDens ρ Q q) :
    P ≪ Q ∧ llr P Q =ᵐ[P] fun ω => log (p ω) - log (q ω) := by
  have hm := hp.meas
  have hn := hq.meas
  have h : P = Q.withDensity fun ω => ENNReal.ofReal (p ω / q ω) := by
    rw [hq.eq, ← withDensity_mul _ (by fun_prop) (by fun_prop), hp.eq]
    congr 1
    funext ω
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq.pos ω).le, mul_div_cancel₀ _ (hq.pos ω).ne']
  have hac : P ≪ Q := by rw [h]; exact withDensity_absolutelyContinuous _ _
  refine ⟨hac, hac.ae_le ?_⟩
  have hr := Measure.rnDeriv_withDensity Q
    (f := fun ω => ENNReal.ofReal (p ω / q ω)) (by fun_prop)
  rw [← h] at hr
  filter_upwards [hr] with ω hω
  rw [llr_def]
  simp only
  rw [hω, ENNReal.toReal_ofReal (div_pos (hp.pos ω) (hq.pos ω)).le,
    log_div (hp.pos ω).ne' (hq.pos ω).ne']

/-- Relative entropy as a difference of integrated log-densities. -/
lemma kl_dens (hp : HasDens ρ P p) (hq : HasDens ρ Q q)
    (ip : Integrable (fun ω => log (p ω)) P) (iq : Integrable (fun ω => log (q ω)) P) :
    klDiv P Q ≠ ⊤ ∧ (klDiv P Q).toReal = ∫ ω, log (p ω) ∂P - ∫ ω, log (q ω) ∂P := by
  obtain ⟨hac, he⟩ := hp.llr_eq hq
  refine ⟨klDiv_ne_top hac ((ip.sub iq).congr he.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae he, integral_sub ip iq]

/-- Gibbs' inequality in density form. -/
lemma gibbs (hp : HasDens ρ P p) (hq : HasDens ρ Q q)
    (ip : Integrable (fun ω => log (p ω)) P) (iq : Integrable (fun ω => log (q ω)) P) :
    ∫ ω, log (q ω) ∂P ≤ ∫ ω, log (p ω) ∂P := by
  have h := (kl_dens hp hq ip iq).2
  have := ENNReal.toReal_nonneg (a := klDiv P Q)
  linarith

/-- Data processing in density form. -/
lemma dpi_dens {ρ' P' Q' : Measure Ω'} {p' q' : Ω' → ℝ} [SigmaFinite ρ']
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] {g : Ω → Ω'} (hg : Measurable g)
    (hP : P.map g = P') (hQ : Q.map g = Q')
    (hp : HasDens ρ P p) (hq : HasDens ρ Q q)
    (ip : Integrable (fun ω => log (p ω)) P) (iq : Integrable (fun ω => log (q ω)) P)
    (hp' : HasDens ρ' P' p') (hq' : HasDens ρ' Q' q')
    (ip' : Integrable (fun ω => log (p' ω)) P') (iq' : Integrable (fun ω => log (q' ω)) P') :
    ∫ ω, log (p' ω) ∂P' - ∫ ω, log (q' ω) ∂P' ≤ ∫ ω, log (p ω) ∂P - ∫ ω, log (q ω) ∂P := by
  rw [← (kl_dens hp hq ip iq).2, ← (kl_dens hp' hq' ip' iq').2, ← hP, ← hQ]
  exact ENNReal.toReal_mono (kl_dens hp hq ip iq).1 (klDiv_map_le P Q hg)

end General

variable {n : ℕ}

/-- Joint law of `(X, X + N)` for independent `X ∼ μ`, `N ∼ ν`. -/
def jl (μ ν : Measure (Vec n)) : Measure (Vec n × Vec n) :=
  (μ.prod ν).map fun p => (p.1, p.1 + p.2)

variable {μ ν μ₁ μ₂ : Measure (Vec n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

instance : IsProbabilityMeasure (jl μ ν) := by
  unfold jl; infer_instance

lemma jl_snd : (jl μ ν).map Prod.snd = μ ∗ ν := by
  rw [jl, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

lemma jl_fst : (jl μ ν).map Prod.fst = μ := by
  rw [jl, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_fst (μ := μ) (ν := ν)).map_eq

lemma jl_sub : (jl μ ν).map (fun p => p.2 - p.1) = ν := by
  rw [jl, Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun p : Vec n × Vec n => p.2 - p.1) ∘ fun p : Vec n × Vec n => (p.1, p.1 + p.2)) =
      Prod.snd := by funext p; simp
  rw [this]
  exact (measurePreserving_snd (μ := μ) (ν := ν)).map_eq

lemma out_dens {t : ℝ} (ht : 0 < t) (h : Integrable sqn μ) :
    HasDens volume (out μ t) (dens μ t) := ⟨by fun_prop, dens_pos ht h, out_eq ht⟩

lemma noise_dens {t : ℝ} (ht : 0 < t) : HasDens volume (awgnNoise n t) (gd t) :=
  ⟨by fun_prop, gd_pos ht, noise_eq ht⟩

lemma gd_nice {t : ℝ} (ht : 0 < t) : Nice (gd (n := n) t) := by
  refine ⟨by fun_prop, gd_pos ht, |pk n t| + 1 / (2 * t), fun y => ?_⟩
  have hy := sqn_nonneg y
  rw [gd_eq ht, log_exp]
  have h3 : sqn y / (2 * t) = 1 / (2 * t) * sqn y := by ring
  have h4 : 0 < 1 / (2 * t) := by positivity
  have h5 := abs_nonneg (pk n t)
  rw [abs_le, h3]
  constructor
  · nlinarith [neg_abs_le (pk n t), mul_nonneg h5 hy, mul_nonneg h4.le hy]
  · nlinarith [le_abs_self (pk n t), mul_nonneg h5 hy, mul_nonneg h4.le hy]

lemma jl_dens {r : Vec n → ℝ} (h : HasDens volume ν r) :
    HasDens (μ.prod volume) (jl μ ν) fun p => r (p.2 - p.1) := by
  have hm := h.meas
  refine ⟨by fun_prop, fun p => h.pos _, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [jl, lintegral_map hf (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [h.eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_add_left_eq_self _ (-x)]
  refine lintegral_congr fun y => ?_
  simp [sub_eq_add_neg, add_comm]

lemma prod_dens {q : Vec n → ℝ} (h : HasDens volume ν q) :
    HasDens (μ.prod volume) (μ.prod ν) fun p => q p.2 := by
  have hm := h.meas
  refine ⟨by fun_prop, fun p => h.pos _, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [h.eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rfl

section Push
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → Vec n} {φ : Vec n → ℝ}

lemma push_integral (hf : Measurable f) (h : P.map f = ν) (hφ : Measurable φ) :
    ∫ ω, φ (f ω) ∂P = ∫ y, φ y ∂ν := by
  rw [← h, integral_map hf.aemeasurable hφ.aestronglyMeasurable]

lemma push_integrable (hf : Measurable f) (h : P.map f = ν) (hφ : Measurable φ)
    (hi : Integrable φ ν) : Integrable (fun ω => φ (f ω)) P := by
  rw [← h, integrable_map_measure hφ.aestronglyMeasurable hf.aemeasurable] at hi
  exact hi

end Push

/-- Differential entropy, in nats, of `N(0, t I)`. -/
def h0 (n : ℕ) (t : ℝ) : ℝ := (n : ℝ) / 2 * (log (2 * π * t) + 1)

lemma noise_second {t : ℝ} (ht : 0 ≤ t) : ∫ z, sqn z ∂(awgnNoise n t) = n * t := by
  unfold sqn
  rw [integral_finsetSum _ fun i _ => integrable_sq_coord_awgnNoise t i]
  simp [integral_sq_coord_awgnNoise ht]

lemma noise_entropy {t : ℝ} (ht : 0 < t) : ∫ z, log (gd t z) ∂(awgnNoise n t) = -h0 n t := by
  simp_rw [gd_eq ht, log_exp]
  rw [integral_sub (integrable_const _) ((noise_sqn t).div_const _), integral_div, noise_second ht.le]
  simp only [integral_const, probReal_univ, one_smul, pk, h0]
  field_simp
  ring

/-- `I(X; X + N)` as an entropy difference, for any `N` with a nice density. -/
lemma mi_general {r q : Vec n → ℝ} (hr : HasDens volume ν r) (hn : Nice r) (hν : Integrable sqn ν)
    (hμ : Integrable sqn μ) {R : Measure (Vec n)} [IsProbabilityMeasure R]
    (hq : HasDens volume R q) (hqn : Nice q) :
    klDiv (jl μ ν) (μ.prod R) ≠ ⊤ ∧ (klDiv (jl μ ν) (μ.prod R)).toReal =
      ∫ z, log (r z) ∂ν - ∫ y, log (q y) ∂(μ ∗ ν) := by
  have h := kl_dens (jl_dens (μ := μ) hr) (prod_dens (μ := μ) hq)
    (push_integrable (by fun_prop) jl_sub hn.meas.log (hn.integrable hν))
    (push_integrable (by fun_prop) jl_snd hqn.meas.log (hqn.integrable (conv_sqn hμ hν)))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [push_integral (by fun_prop) jl_sub hn.meas.log,
    push_integral (by fun_prop) jl_snd hqn.meas.log]

/-- Mutual information `I(X₁; X₁ + X₂ + √t Z) = h(X₁ + X₂ + √t Z) - h(X₂ + √t Z)`. -/
lemma mi_out {t : ℝ} (ht : 0 < t) (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂) :
    klDiv (jl μ₁ (out μ₂ t)) (μ₁.prod (μ₁ ∗ out μ₂ t)) ≠ ⊤ ∧
    (klDiv (jl μ₁ (out μ₂ t)) (μ₁.prod (μ₁ ∗ out μ₂ t))).toReal = H (μ₁ ∗ μ₂) t - H μ₂ t := by
  have h := mi_general (out_dens ht h₂) (dens_nice ht h₂) (out_sqn h₂ t) h₁
    (R := μ₁ ∗ out μ₂ t) (q := dens (μ₁ ∗ μ₂) t)
    (by rw [conv_out]; exact out_dens ht (conv_sqn h₁ h₂)) (dens_nice ht (conv_sqn h₁ h₂))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [conv_out, H, H]; ring

/-- Mutual information `I(X; X + √t Z) = h(X + √t Z) - h(√t Z)`. -/
lemma mi_noise {t : ℝ} (ht : 0 < t) (h : Integrable sqn μ) :
    klDiv (jl μ (awgnNoise n t)) (μ.prod (out μ t)) ≠ ⊤ ∧
    (klDiv (jl μ (awgnNoise n t)) (μ.prod (out μ t))).toReal = H μ t - h0 n t := by
  have k := mi_general (noise_dens ht) (gd_nice ht) (noise_sqn t) h (R := out μ t)
    (out_dens ht h) (dens_nice ht h)
  refine ⟨k.1, k.2.trans ?_⟩
  rw [noise_entropy ht, H]; unfold out; ring

lemma H_conv_ge {t : ℝ} (ht : 0 < t) (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂) :
    H μ₂ t ≤ H (μ₁ ∗ μ₂) t := by
  have h := (mi_out ht h₁ h₂).2
  have := ENNReal.toReal_nonneg (a := klDiv (jl μ₁ (out μ₂ t)) (μ₁.prod (μ₁ ∗ out μ₂ t)))
  linarith

lemma H_ge_noise {t : ℝ} (ht : 0 < t) (h : Integrable sqn μ) : h0 n t ≤ H μ t := by
  have k := (mi_noise ht h).2
  have := ENNReal.toReal_nonneg (a := klDiv (jl μ (awgnNoise n t)) (μ.prod (out μ t)))
  linarith

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
