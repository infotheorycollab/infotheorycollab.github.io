import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Model
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Published External Theorems (Cited Inputs)

Packages the published external theorems cited in the paper as explicit `Prop` hypotheses
(zero `axiom` declarations), together with non-vacuity proofs for every input:

1. `GaussianT2` — Talagrand's Gaussian transportation-cost inequality (Talagrand 1996):
   `W₂²(ν, γₙ) ≤ 2 D(ν ‖ γₙ)`.
2. `ConditionalGaussianT2` — Conditional Talagrand inequality with measurable selection of
   optimal plans and Polish disintegration (Talagrand 1996 + Villani 2009 Cor. 5.22),
   used in Lemmas 1, 4, and 7.
3. `VectorIMMSE` — Vector I-MMSE relation (Guo–Shamai–Verdú 2005, Thm. 1):
   `I(W; √t W + G) = ½ ∫₀ᵗ mmse(W | √s W + G) ds` and monotonicity of `s ↦ mmse(W | √s W + G)`.
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- **Talagrand's transportation inequality** (M. Talagrand, *Geom. Funct. Anal.*, 1996):
for every probability measure `ν` on `ℝⁿ` with finite relative entropy `D(ν ‖ γₙ)`, there is a
coupling `q` of `ν` and `γₙ` with `E_q[|V - G|²] ≤ 2 D(ν ‖ γₙ)`. -/
def GaussianT2 : Prop :=
  ∀ (n : ℕ) (ν : Measure (V n)), IsProbabilityMeasure ν → klDiv ν (gam n 1) ≠ ⊤ →
    ∃ q : Measure (V n × V n), q.map Prod.fst = ν ∧ q.map Prod.snd = gam n 1 ∧
      ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q ≤ 2 * klDiv ν (gam n 1)

/-- **Conditional Talagrand inequality with measurable selection** (Talagrand 1996 +
Villani, *Optimal Transport*, 2009, Cor. 5.22 + Borel disintegration):
given a probability space `(F, P_F)` and a Markov kernel `κ : F → P(ℝⁿ)` with finite integrated
relative entropy `∫ D(κ(f) ‖ γₙ) dP_F(f) < ∞`, there exists a Markov kernel
`π : F × ℝⁿ → P(ℝⁿ)` (drawing `G` given `(F, V)` with fresh randomness) such that:
1. for `P_F`-a.e. `f`, the `G`-marginal of `κ(f) ⊗ π(f, ·)` is `γₙ` (so `G ~ γₙ` is independent
   of `F` and conditionally independent of all other variables given `(F, V)`);
2. `∫_F ∫_V ∫_G |v - g|² dπ(f, v)(g) dκ(f)(v) dP_F(f) ≤ 2 ∫_F D(κ(f) ‖ γₙ) dP_F(f)`. -/
def ConditionalGaussianT2 : Prop :=
  ∀ (n : ℕ) (F : Type) [MeasurableSpace F] (PF : Measure F) [IsProbabilityMeasure PF]
    (κ : Kernel F (V n)) [IsMarkovKernel κ],
    (∫⁻ f, klDiv (κ f) (gam n 1) ∂PF) ≠ ⊤ →
    ∃ (η : Kernel (F × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂PF, (κ f).bind (fun v => η (f, v)) = gam n 1) ∧
      ∫⁻ f, ∫⁻ v, ∫⁻ g, ENNReal.ofReal (nsq (v - g)) ∂(η (f, v)) ∂(κ f) ∂PF ≤
        2 * ∫⁻ f, klDiv (κ f) (gam n 1) ∂PF

/-- Gaussian-corrupted observation law `P_{W, √γ W + G}` on `ℝⁿ × ℝⁿ` for a law `μ` of `W`
and `G ~ N(0, I_n)` independent of `W`. -/
noncomputable def awgnJoint {n : ℕ} (μ : Measure (V n)) (γ : ℝ) : Measure (V n × V n) :=
  (μ.prod (gam n 1)).map fun p => (p.1, Real.sqrt γ • p.1 + p.2)

/-- Marginal output law `P_{√γ W + G}` on `ℝⁿ`. -/
noncomputable def awgnMarg {n : ℕ} (μ : Measure (V n)) (γ : ℝ) : Measure (V n) :=
  (awgnJoint μ γ).map Prod.snd

/-- Mutual information `I(W; √γ W + G)` in nats as `D(P_{W, Y_γ} ‖ P_W ⊗ P_{Y_γ})`. -/
noncomputable def awgnMI {n : ℕ} (μ : Measure (V n)) (γ : ℝ) : ℝ :=
  (klDiv (awgnJoint μ γ) (μ.prod (awgnMarg μ γ))).toReal

/-- Minimum mean-square error `mmse(W | √γ W + G)` over measurable estimators with finite
mean squared error. -/
noncomputable def awgnMMSE {n : ℕ} (μ : Measure (V n)) (γ : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ est : V n → V n, Measurable est ∧
    Integrable (fun p => nsq (p.1 - est p.2)) (awgnJoint μ γ) ∧
    e = ∫ p, nsq (p.1 - est p.2) ∂(awgnJoint μ γ)}

/-- **Vector I-MMSE relation** (D. Guo, S. Shamai, S. Verdú, *IEEE Trans. Inf. Theory*, 2005,
Thm. 2): for any probability law `μ` on `ℝⁿ` with finite second moment,
1. `I(W; √t W + G) = ½ ∫₀ᵗ mmse(W | √s W + G) ds` for all `t ≥ 0`;
2. `s ↦ mmse(W | √s W + G)` is nonincreasing on `[0, ∞)` (hence integrable on `[0, t]`). -/
def VectorIMMSE : Prop :=
  ∀ (n : ℕ) (μ : Measure (V n)), IsProbabilityMeasure μ →
    Integrable (nsq : V n → ℝ) μ →
    (∀ t : ℝ, 0 ≤ t → awgnMI μ t = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, awgnMMSE μ s) ∧
    AntitoneOn (awgnMMSE μ) (Set.Ici 0)

/-! ### Relationship and non-vacuity checks -/

/-- `ConditionalGaussianT2` implies `GaussianT2` (specializing to `F = Unit`). -/
theorem gaussianT2_of_conditional (hC : ConditionalGaussianT2) : GaussianT2 := by
  intro n ν hν hfin
  let PF : Measure Unit := Measure.dirac ()
  let κ : Kernel Unit (V n) := Kernel.const Unit ν
  have hfin' : (∫⁻ f, klDiv (κ f) (gam n 1) ∂PF) ≠ ⊤ := by
    simpa [PF, κ] using hfin
  obtain ⟨η, hη, hmarg, hcost⟩ := hC n Unit PF κ hfin'
  have hmarg0 : ν.bind (fun v => η ((), v)) = gam n 1 := by
    simpa [PF, κ] using hmarg
  -- Define coupling q = ν.compProd (η ((), ·)) via map
  let K : Kernel (V n) (V n) := η.comap (fun v => ((), v)) (measurable_const.prodMk measurable_id)
  have : IsMarkovKernel K := inferInstance
  let q : Measure (V n × V n) := ν ⊗ₘ K
  refine ⟨q, ?_, ?_, ?_⟩
  · exact Measure.fst_compProd ν K
  · ext s hs
    have hηm : Measurable (fun v : V n => η ((), v)) :=
      η.measurable.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
      ← hmarg0, Measure.bind_apply hs hηm.aemeasurable]
    rfl
  · have hm : Measurable (fun p : V n × V n => ENNReal.ofReal (nsq (p.1 - p.2))) := by fun_prop
    rw [Measure.lintegral_compProd hm]
    simpa [PF, κ, K] using hcost

/-- Non-vacuity of `GaussianT2`: holds at `ν = γₙ` via the diagonal coupling. -/
theorem gaussianT2_self (n : ℕ) : ∃ q : Measure (V n × V n),
    q.map Prod.fst = gam n 1 ∧ q.map Prod.snd = gam n 1 ∧
      ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q ≤ 2 * klDiv (gam n 1) (gam n 1) := by
  have hd : Measurable fun x : V n => (x, x) := by fun_prop
  refine ⟨(gam n 1).map fun x => (x, x), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
  · have hm : Measurable fun p : V n × V n => ENNReal.ofReal (nsq (p.1 - p.2)) := by fun_prop
    rw [lintegral_map hm hd]
    simp [nsq]

/-- Non-vacuity of `ConditionalGaussianT2`: holds for the constant Gaussian kernel `κ(f) = γₙ`. -/
theorem conditionalGaussianT2_self (n : ℕ) (F : Type*) [MeasurableSpace F]
    (PF : Measure F) [IsProbabilityMeasure PF] :
    ∃ (η : Kernel (F × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂PF, (gam n 1).bind (fun v => η (f, v)) = gam n 1) ∧
      ∫⁻ f, ∫⁻ v, ∫⁻ g, ENNReal.ofReal (nsq (v - g)) ∂(η (f, v)) ∂(gam n 1) ∂PF ≤
        2 * ∫⁻ _f, klDiv (gam n 1) (gam n 1) ∂PF := by
  let η : Kernel (F × V n) (V n) := Kernel.deterministic Prod.snd measurable_snd
  refine ⟨η, inferInstance, ?_, ?_⟩
  · refine ae_of_all _ fun f => ?_
    have hbind : (gam n 1).bind (fun v => Measure.dirac v) = gam n 1 := Measure.bind_dirac
    simp [η, Kernel.deterministic_apply]
  · simp [η, Kernel.deterministic_apply, nsq]

/-- Non-vacuity of `VectorIMMSE`: holds at the point mass `δ₀` (zero signal). -/
theorem vectorIMMSE_zero (n : ℕ) :
    (∀ t : ℝ, 0 ≤ t → awgnMI (Measure.dirac (0 : V n)) t =
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, awgnMMSE (Measure.dirac (0 : V n)) s) ∧
      AntitoneOn (awgnMMSE (Measure.dirac (0 : V n))) (Set.Ici 0) := by
  have hjoint : ∀ γ : ℝ, awgnJoint (Measure.dirac (0 : V n)) γ =
      (Measure.dirac (0 : V n)).prod (gam n 1) := by
    intro γ
    unfold awgnJoint
    have hm : Measurable (fun p : V n × V n => (p.1, Real.sqrt γ • p.1 + p.2)) := by fun_prop
    ext s hs
    rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs,
      lintegral_dirac, lintegral_dirac]
    congr 1; ext y; simp
  have hmarg : ∀ γ : ℝ, awgnMarg (Measure.dirac (0 : V n)) γ = gam n 1 := by
    intro γ
    unfold awgnMarg
    rw [hjoint γ, Measure.map_snd_prod]
    simp
  have hMI : ∀ γ : ℝ, awgnMI (Measure.dirac (0 : V n)) γ = 0 := by
    intro γ
    unfold awgnMI
    rw [hjoint γ, hmarg γ, klDiv_self, ENNReal.toReal_zero]
  have hMMSE : ∀ γ : ℝ, awgnMMSE (Measure.dirac (0 : V n)) γ = 0 := by
    intro γ
    let μ := awgnJoint (Measure.dirac (0 : V n)) γ
    have hsq : Integrable (fun p : V n × V n => nsq p.1) ((Measure.dirac (0 : V n)).prod (gam n 1)) :=
      (integrable_dirac (by simp) : Integrable (nsq : V n → ℝ) (Measure.dirac (0 : V n))).comp_fst (gam n 1)
    have hRisk : Integrable (fun p : V n × V n => nsq (p.1 - 0)) μ := by
      dsimp [μ]
      rw [hjoint γ]
      simpa only [sub_zero] using hsq
    have hZero : ∫ p : V n × V n, nsq (p.1 - 0) ∂μ = 0 := by
      dsimp [μ]
      simp only [sub_zero, hjoint γ]
      rw [integral_prod _ hsq]
      simp [nsq]
    have hMember : (0 : ℝ) ∈ {e : ℝ | ∃ est : V n → V n, Measurable est ∧
        Integrable (fun p => nsq (p.1 - est p.2)) μ ∧
        e = ∫ p, nsq (p.1 - est p.2) ∂μ} :=
      ⟨fun _ => 0, measurable_const, hRisk, hZero.symm⟩
    unfold awgnMMSE
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ hMember
      rintro e ⟨est, _, _, rfl⟩
      exact integral_nonneg fun p => nsq_nonneg _
    · refine le_csInf ⟨0, hMember⟩ ?_
      rintro e ⟨est, _, _, rfl⟩
      exact integral_nonneg fun p => nsq_nonneg _
  refine ⟨fun t _ => by simp [hMI, hMMSE], fun s _ t _ _ => by simp [hMMSE]⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
