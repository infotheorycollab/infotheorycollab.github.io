module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Equalizer
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Threshold

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def tiltRadius (x z : ℝ) := √(x^2 + z^2)
def tiltAngle (x z : ℝ) := arccos (z / tiltRadius x z)
def tiltMass (x z : ℝ) :=
  pairValues ((1+z/tiltRadius x z)/2) ((1-z/tiltRadius x z)/2)

variable {x z : ℝ}

theorem tilt_cos (hx : 0 < x) (z : ℝ) : cos (tiltAngle x z) = z / tiltRadius x z := by
  have hp : 0 < tiltRadius x z := by unfold tiltRadius; positivity
  have hh : |z| ≤ tiltRadius x z := by
    rw [tiltRadius,← sqrt_sq_eq_abs z]
    exact sqrt_le_sqrt (by linarith [sq_nonneg x])
  apply cos_arccos
  · rw [le_div_iff₀ hp]; linarith [(abs_le.mp hh).1]
  · rw [div_le_iff₀ hp]; linarith [(abs_le.mp hh).2]

theorem tilt_sin (hx : 0 < x) (z : ℝ) : sin (tiltAngle x z) = x / tiltRadius x z := by
  have hp : 0 < tiltRadius x z := by unfold tiltRadius; positivity
  rw [tiltAngle,sin_arccos,Real.sqrt_eq_iff_eq_sq (by
    rw [sub_nonneg,div_pow,div_le_iff₀ (by positivity : 0 < tiltRadius x z ^ 2)]
    rw [tiltRadius,Real.sq_sqrt (by positivity)]; nlinarith) (by positivity)]
  rw [div_pow,div_pow,tiltRadius,sq_sqrt (by positivity)]
  field_simp
  ring

theorem tilt_weights (hx : 0 < x) (z : ℝ) :
    weights ((frame (tiltAngle x z))ᴴ *ᵥ north) = tiltMass x z := by
  have h := tilt_cos hx z
  have hh := cos_two_mul (tiltAngle x z/2)
  rw [mul_div_cancel₀ _ two_ne_zero,h] at hh
  have hs := sin_sq_add_cos_sq (tiltAngle x z/2)
  rw [frame_adj]
  ext j
  fin_cases j <;>
    simp [frame,north,weights,Matrix.mulVec,dotProduct,Fin.sum_univ_two,tiltMass,pairValues,
      -Complex.ofReal_sin,-Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs] <;> linarith

theorem tilt_diagonal (hx : 0 < x) (z c t : ℝ) :
    (frame (tiltAngle x z))ᴴ * meridian c (t*x) (t*z) * frame (tiltAngle x z) =
    diagR (pairValues (c+t*tiltRadius x z) (c-t*tiltRadius x z)) := by
  have hp : 0 < tiltRadius x z := by unfold tiltRadius; positivity
  have he := frame_formula (tiltAngle x z) c (t*tiltRadius x z)
  rw [tilt_sin hx,tilt_cos hx,mul_assoc,mul_div_cancel₀ _ hp.ne',
    mul_assoc,mul_div_cancel₀ _ hp.ne'] at he
  rw [← he,rotate,frame_adj,← Matrix.mul_assoc,← Matrix.mul_assoc,frame_invol,
    Matrix.one_mul,Matrix.mul_assoc,frame_invol,Matrix.mul_one]

def symPair (p q r : ℝ) := meridian ((p+r)/2) q ((p-r)/2)
def equilibrium (p q r a b c : ℝ) := (q*a+b*p)/(q*c+b*r)
def tiltCenter (g p r : ℝ) := (p+g*r)/2
def tiltZ (g p r : ℝ) := (p-g*r)/2
def tiltX (g q : ℝ) := √g*q

theorem sym_scaled (p q r : ℝ) {g : ℝ} (hg : 0 < g) :
    sandwich (axial (√g)) (symPair p q r) =
    meridian (tiltCenter g p r) (tiltX g q) (tiltZ g p r) := by
  have he := congrArg Complex.ofReal (sq_sqrt hg.le)
  push_cast at he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich,axial,symPair,tiltCenter,tiltZ,tiltX,meridian]
    <;> first | ring1 | linear_combination (r:ℂ) * he

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
