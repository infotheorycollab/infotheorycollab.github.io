module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Double
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

open MeasureTheory
variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {t : ℝ}

def powerMean (p q : X → ℝ) (s : ℝ) := ∑ x, p x * q x ^ s

theorem integrand_mean {p : X → ℝ} (hp : law p) (q : X → ℝ) (s t : ℝ) :
    ∑ x, p x * rpowIntegrand₀₁ s t (q x) = t^s * (t⁻¹ - inverseMean p q t) := by
  simp only [rpowIntegrand₀₁,mul_left_comm (p _) (t^s),← Finset.mul_sum,
    mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul,inverseMean,div_eq_mul_inv,add_comm t]

theorem integrated_power {ν : Measure ℝ} {s : ℝ}
    (hν : ∀ x ∈ Set.Ici (0:ℝ), IntegrableOn (fun t => rpowIntegrand₀₁ s t x) (Set.Ioi 0) ν ∧
      x^s = ∫ t in Set.Ioi 0, rpowIntegrand₀₁ s t x ∂ν)
    {p q : X → ℝ} (hp : law p) (hq : ∀ x, 0 < q x) :
    IntegrableOn (fun t => t^s * (t⁻¹ - inverseMean p q t)) (Set.Ioi 0) ν ∧
    powerMean p q s = ∫ t in Set.Ioi 0, t^s * (t⁻¹ - inverseMean p q t) ∂ν := by
  have hh (x : X) (_ : x ∈ univ) : Integrable (fun t => p x * rpowIntegrand₀₁ s t (q x))
      (ν.restrict (Set.Ioi 0)) := (hν _ (hq x).le).1.const_mul _
  simp_rw [← integrand_mean hp q s]
  refine ⟨integrable_finsetSum _ hh,?_⟩
  rw [integral_finsetSum _ hh]
  exact sum_congr rfl fun x _ => by rw [(hν _ (hq x).le).2,integral_const_mul]

omit [DecidableEq J] in
theorem power_comparison {p q : X → ℝ} {u v : J → ℝ} (hp : law p) (hu : law u)
    (hq : ∀ i, 0 < q i) (hv : ∀ i, 0 < v i)
    (h : ∀ t : ℝ, 0 ≤ t → inverseMean p q t ≤ inverseMean u v t)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : powerMean u v s ≤ powerMean p q s := by
  have he : Set.Ioo (0:ℝ) 1 ⊆ {r | powerMean u v r ≤ powerMean p q r} := by
    intro r hr
    obtain ⟨ν,hν⟩ := exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hr
    obtain ⟨h₁,h₂⟩ := integrated_power hν hp hq
    obtain ⟨h₃,h₄⟩ := integrated_power hν hu hv
    change powerMean u v r ≤ powerMean p q r
    rw [h₄,h₂]
    refine setIntegral_mono_on h₃ h₁ measurableSet_Ioi (fun t ht => ?_)
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (h t (le_of_lt ht))) (rpow_nonneg (le_of_lt ht) _)
  have hc : IsClosed {r | powerMean u v r ≤ powerMean p q r} := by
    apply isClosed_le
    · unfold powerMean; fun_prop (disch := exact (hv _).ne')
    · unfold powerMean; fun_prop (disch := exact (hq _).ne')
  have hh := closure_minimal he hc
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hh
  exact hh hs

theorem petz_pure (D : Spectral A) (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef)
    (he : ∀ j, 0 < D.s j) (hM : M ∈ fullPOVM X J) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    powerMean (weights (D.Uᴴ *ᵥ a)) D.s t ≤
      powerMean (fun x => Q (M x) a) (fun x => ratio (Q (M x) a) (obs A (M x))) t := by
  have hq x := likelihood_positive ha hA (hM.1 x)
  refine power_comparison (measured_pure_law hM ha) (D.weights_law ha) (fun x => ratio_pos (hq x))
    he (fun r hr => ?_) ht
  rw [← D.inverse_mean he a hr]
  have hh := quadratic_observed hM ha hA (μ := 0) le_rfl
    (by simpa using hA.posSemidef.nonneg) hr
    (fun x => argRatio (Q (M x) a) (obs A (M x)) r)
  simp only [adjusted,Complex.ofReal_zero,zero_smul,add_zero] at hh
  exact (sum_le_sum (fun x _ => optimized_ratio (Q_nonneg (hM.1 x) a) (hq x) hr)).trans hh

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
