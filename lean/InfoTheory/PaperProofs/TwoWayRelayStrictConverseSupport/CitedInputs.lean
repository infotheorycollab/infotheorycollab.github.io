import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.ModelDefs
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The published theorems that are assumed rather than proved. Each is a named proposition about
general objects and is passed to the final theorems as an explicit hypothesis. The converse uses the
first two; the achievability bound uses the last two. -/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- **Talagrand's transport inequality** (M. Talagrand, "Transportation cost for Gaussian and other
product measures", Geom. Funct. Anal. 6 (1996), 587-600): for every probability measure `ν` on
`ℝⁿ` of finite relative entropy with respect to the standard Gaussian law there is a coupling of
the two laws whose mean squared displacement is at most `2 D(ν ‖ γₙ)`. -/
def GaussianT2 : Prop :=
  ∀ (n : ℕ) (ν : Measure (V n)), IsProbabilityMeasure ν → klDiv ν (gam n 1) ≠ ⊤ →
    ∃ q : Measure (V n × V n), q.map Prod.fst = ν ∧ q.map Prod.snd = gam n 1 ∧
      ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q ≤ 2 * klDiv ν (gam n 1)

/-- **Gaussian logarithmic Sobolev inequality** (L. Gross, "Logarithmic Sobolev inequalities",
Amer. J. Math. 97 (1975), 1061-1083), for a positive smooth probability
density `f` with respect to the standard Gaussian law and finite Fisher information:
`∫ f log f dγₙ ≤ ½ ∫ |∇f|²/f dγₙ`. -/
def GaussianLogSobolev : Prop :=
  ∀ (n : ℕ) (f : V n → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ x, 0 < f x) → Integrable f (gam n 1) →
    ∫ x, f x ∂(gam n 1) = 1 →
    Integrable (fun x => (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2) / f x) (gam n 1) →
    ∫ x, f x * Real.log (f x) ∂(gam n 1) ≤
      1 / 2 * ∫ x, (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2) / f x ∂(gam n 1)

/-- **Decode-and-forward region** of the two-way relay channel with all powers equal to `P` and
unit noises (D. Gündüz, E. Tuncel, J. Nayak, "Rate regions for the separated two-way relay
channel", Proc. 46th Allerton Conf., 2008, Remark 1, equations (1)-(3), with Gaussian inputs): all
rate pairs with `R_A, R_B < ½ log₂(1+P)` and `R_A + R_B < ½ log₂(1+2P)` are achievable. -/
def DecodeForward : Prop :=
  ∀ P RA RB : ℝ, 0 < P → 0 ≤ RA → 0 ≤ RB → RA < 1 / 2 * Real.logb 2 (1 + P) →
    RB < 1 / 2 * Real.logb 2 (1 + P) → RA + RB < 1 / 2 * Real.logb 2 (1 + 2 * P) →
    Achievable P RA RB

/-- **Nested lattice codes** for the two-way relay channel with all powers equal to `P` and unit
noises (W. Nam, S.-Y. Chung, Y. H. Lee, "Capacity of the Gaussian two-way relay channel to within
½ bit", IEEE Trans. Inf. Theory 56 (2010), 5488-5494, Theorem 1): all rate pairs with
`R_A, R_B < min([½ log₂(½+P)]⁺, ½ log₂(1+P))` are achievable. -/
def NestedLattice : Prop :=
  ∀ P RA RB : ℝ, 0 < P → 0 ≤ RA → 0 ≤ RB →
    RA < min (max (1 / 2 * Real.logb 2 (1 / 2 + P)) 0) (1 / 2 * Real.logb 2 (1 + P)) →
    RB < min (max (1 / 2 * Real.logb 2 (1 / 2 + P)) 0) (1 / 2 * Real.logb 2 (1 + P)) →
    Achievable P RA RB

/-! ### Instances: the propositions are not vacuous -/

/-- The transport inequality at the Gaussian law itself. -/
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

/-- The logarithmic Sobolev inequality at the constant density. -/
theorem gaussianLogSobolev_one (n : ℕ) :
    ∫ x : V n, (fun _ : V n => (1 : ℝ)) x * Real.log ((fun _ : V n => (1 : ℝ)) x) ∂(gam n 1) ≤
      1 / 2 * ∫ x, (∑ i, (fderiv ℝ (fun _ : V n => (1 : ℝ)) x (Pi.single i 1)) ^ 2) /
        (fun _ : V n => (1 : ℝ)) x ∂(gam n 1) := by
  simp

/-- The zero rate pair is achievable at every power, in agreement with both achievability inputs. -/
theorem achievable_zero (P : ℝ) : Achievable P 0 0 := achievable_nonpos P le_rfl le_rfl

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
