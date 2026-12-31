module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.SpinReadout

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {p ε δ μ s : ℝ}

namespace SpinReadout

theorem product_bound (D : SpinReadout n p ε) (hp : p ∈ Set.Ioo (0:ℝ) (1/2))
    (hd : perturb p δ ≤ (μ:ℂ) • perturb p 0) (y : spinOutcome n) :
    obs (tensor n (signal p)) (D.effects y) * obs (tensor n (perturb p δ)) (D.effects y)
      ≤ (multiplicity n y.1:ℝ)^2 * (μ*p*(1-p))^n := by
  have hδ : (perturb p δ).PosDef := polar_pd (bloch_radius hp) _
  have hh := tr_mono (D.valid.1 y) (tensor_mono (n := n) hδ.posSemidef hd)
  rw [tensor_scaled,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    trace_mul_comm,trace_mul_comm (tensor n (perturb p 0)),← obs,← obs] at hh
  apply (mul_le_mul_of_nonneg_left hh
    (obs_nonneg (tensor_psd (show (signal p).PosSemidef from (polar_pd (bloch_radius hp) _).posSemidef)) (D.valid.1 y))).trans_eq
  rw [D.readout y (D.diagX y),D.readout y (D.reverseX y),mul_assoc μ p,mul_pow μ,
    ← spin_mass_flip p y]
  ring

theorem coefficient (D : SpinReadout n p ε) (hp : p ∈ Set.Ioo (0:ℝ) (1/2))
    (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hμ : 0 < μ)
    (hd : perturb p δ ≤ (μ:ℂ) • perturb p 0) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    blockCoeff (triple p ε δ) n (symmetricTilt s) D.effects ≤
      (n+1:ℝ) * exp (-n*pivotRate (μ*p*(1-p)) (1+(ε*(1-ε))^s) s) := by
  have hx := hp.1
  have hy := hε.1
  have hz := sub_pos.mpr hε.2
  have hu : 0 < 1-p := by linarith [hp.2]
  rw [← pivot_decay (by positivity : 0 < μ*p*(1-p))
    (by positivity : 0 < 1+(ε*(1-ε))^s),← mul_assoc]
  exact spin_block _ _ hs (by positivity) (by positivity) (D.first_bound hε) (D.product_bound hp hd)

theorem achievable (D : ∀ n, SpinReadout n p ε)
    (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hd : perturb p δ ≤ (μ:ℂ) • perturb p 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) {R : ℝ}
    (hR : R < pivotRate (μ*p*(1-p)) (1+(ε*(1-ε))^s) s) :
    R ∈ regularizedRates (triple p ε δ) := by
  obtain ⟨n,hn,hn'⟩ := ((poly_small (sub_pos.mpr hR) 1 1).and (eventually_gt_atTop 0)).exists
  rw [one_mul,pow_one] at hn
  refine ⟨n,hn',_,inferInstance,(D n).effects,(D n).valid,symmetricTilt s,
    symmetricTilt_law hs,((D n).coefficient hp hε hμ hd hs).trans ?_⟩
  apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq
  rw [← exp_add]; congr 1; ring

end SpinReadout
end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
