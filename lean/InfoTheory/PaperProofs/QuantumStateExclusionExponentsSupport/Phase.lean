module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Threshold

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {η θ : ℝ}

def polarFamily (η θ : ℝ) := pair (polar η θ) (polar η (-θ))

theorem polar_inverse (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    (polar η θ)⁻¹ = meridian (2/(1-η^2)) ((-2*η/(1-η^2))*sin θ) ((-2*η/(1-η^2))*cos θ) := by
  let D := polarData hη θ
  have hp : 0 < 1+η := by linarith [hη.1]
  have hq : 0 < 1-η := by linarith [hη.2]
  have hm : 0 < 1-η^2 := by nlinarith [mul_pos hp hq]
  have he : (fun i => (D.s i)⁻¹) =
      pairValues (2/(1-η^2)+ -2*η/(1-η^2)) (2/(1-η^2)- -2*η/(1-η^2)) := by
    funext i
    fin_cases i <;> simp [D,polarData,pairValues,-one_div]
    · rw [show 1/2 + η/2 = (1+η)/2 by ring]
      field_simp; ring
    · rw [show 1/2 - η/2 = (1-η)/2 by ring]
      field_simp; ring
  conv_lhs => rw [D.eq]
  change (rotate D.U (diagR D.s))⁻¹ = _
  rw [rotate_inverse D.left D.right,diag_inv (polar_eigen hη θ),he]
  exact frame_formula _ _ _

theorem polar_harmonic (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    exponentInf (harmonic north (polarFamily η θ)) = baseline η + artanh (-η*cos θ) := by
  have hp : 0 < 1+η*cos θ := by nlinarith [hη.1,hη.2,neg_one_le_cos θ]
  have hq : 0 < 1-η*cos θ := by nlinarith [hη.1,hη.2,cos_le_one θ]
  have hm : 0 < 1-η^2 := by nlinarith [hη.1,hη.2]
  have hA := polar_pd hη θ
  rw [polarFamily,← polar_reflection,
    (reflection_formula north_unit hA (state_contraction hA.posSemidef (polar_trace _ _))).2,
    polar_inverse hη,Q,Q,meridian_quad,polar,meridian_quad,Complex.ofReal_re,Complex.ofReal_re,
    baseline,artanh_eq_half_log ⟨by linarith,by linarith⟩,neg_mul η (cos θ),sub_neg_eq_add,← sub_eq_add_neg]
  rw [show (2/(1-η^2) + -2*η/(1-η^2)*cos θ)/(1/2 + η/2*cos θ) =
      2^2/(1-η^2)*((1-η*cos θ)/(1+η*cos θ)) by
      rw [show 1/2 + η/2*cos θ = (1+η*cos θ)/2 by ring]
      field_simp; ring,
    log_mul (by positivity) (by positivity),log_div (by norm_num) hm.ne',log_pow]
  push_cast
  ring

theorem polar_north (hη : η ∈ Set.Ioo (0:ℝ) 1) (hc : 0 ≤ cos θ)
    {w : ℝ} {p : Bool → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1) (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (optimal north (polarFamily η θ) w p)) atTop
      (𝓝 (baseline η - cos θ * artanh η)) := by
  let D := polarData hη θ
  have hh : quad D.hamiltonian north • perp north ≤ sandwich (perp north) D.hamiltonian := by
    unfold D
    rw [polar_log,meridian_perp]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (artanh_pos hη).le) hc
  have ht := modular_reflection D north_unit (polar_pd hη θ) (polar_trace _ _)
    (polar_eigen hη θ) hh hw hp
  unfold D at ht
  rw [polar_reflection,Q,polar_log,meridian_quad,Complex.ofReal_re,
    neg_mul,mul_comm (artanh η),← sub_eq_add_neg] at ht
  exact ht

theorem polar_south (hη : η ∈ Set.Ioo (0:ℝ) 1) (hc : cos θ ≤ 0)
    {w : ℝ} {p : Bool → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1) (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (optimal north (polarFamily η θ) w p)) atTop
      (𝓝 (baseline η + artanh (-η*cos θ))) := by
  have hA := polar_pd hη θ
  have hh : quad (polar η θ) north • perp north ≤ sandwich (perp north) (polar η θ) :=
    (meridian_perp _ _ _).mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith [hη.1]) hc)
  rw [← polar_harmonic hη,polarFamily,← polar_reflection]
  exact reflection_convergence north_unit hA (state_contraction hA.posSemidef
    (polar_trace _ _)) hh hw hp

def phase (η u : ℝ) :=
  if 0 ≤ u then baseline η - u * artanh η else baseline η + artanh (-η*u)

theorem polar_phase (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ)
    {w : ℝ} {p : Bool → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1) (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (optimal north (polarFamily η θ) w p)) atTop (𝓝 (phase η (cos θ))) := by
  unfold phase
  split
  · exact polar_north hη (by assumption) hw hp
  · exact polar_south hη (le_of_not_ge (by assumption)) hw hp

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
