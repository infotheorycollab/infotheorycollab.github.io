module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.CollectiveGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ε η θ t u v : ℝ}

/-- Minus log trace exp of a real symmetric logarithm with diagonal h,k
and off-diagonal x, evaluated at its two characteristic roots. -/
def traceProfile (h k x : ℝ) :=
  -log (exp ((h+k)/2 + √(((h-k)/2)^2+x^2)) + exp ((h+k)/2 - √(((h-k)/2)^2+x^2)))

def southFamily (ε η θ : ℝ) := ternary (noisy ε) (polar η θ) (polar η (-θ))
def logUp (η θ : ℝ) := -baseline η + artanh η * cos θ
def logDown (η θ : ℝ) := -baseline η - artanh η * cos θ
def firstLog (ε η θ t : ℝ) := t * log (1-ε) + (1-t)*logUp η θ
def secondLog (ε η θ t : ℝ) := t * log ε + (1-t)*logDown η θ
def horizontalLog (η θ : ℝ) (p : Option Bool → ℝ) :=
  (p (some true) - p (some false)) * (artanh η * sin θ)
def southProfile (ε η θ : ℝ) (p : Option Bool → ℝ) :=
  traceProfile (firstLog ε η θ (p none)) (secondLog ε η θ (p none)) (horizontalLog η θ p)

def southLE (ε η θ : ℝ) := sSup (southProfile ε η θ '' probabilityLaws (Option Bool))

theorem characteristic_roots (c x z : ℝ) :
    ∀ r : ℝ, (meridian c x z - (r:ℂ) • (1:Op (Fin 2))).det = 0 ↔
      r = c + √(z^2+x^2) ∨ r = c - √(z^2+x^2) := by
  intro r
  have h : (meridian c x z - (r:ℂ) • (1:Op (Fin 2))).det =
      (((r-(c+√(z^2+x^2)))*(r-(c-√(z^2+x^2))):ℝ):ℂ) := by
    have hh := congrArg Complex.ofReal (sq_sqrt (by positivity : 0 ≤ z^2+x^2))
    push_cast at hh
    simp [Matrix.det_fin_two,meridian]
    linear_combination hh
  rw [h,Complex.ofReal_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem south_log (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ)
    {p : Option Bool → ℝ} (hp : law p) :
    let L := ternary (noisyData hε).hamiltonian
      (polarData hη θ).hamiltonian (polarData hη (-θ)).hamiltonian
    let h := firstLog ε η θ (p none)
    let k := secondLog ε η θ (p none);
    -(mixOp p L) = meridian ((h+k)/2) (horizontalLog η θ p) ((h-k)/2) := by
  have hz : p (some false) = 1-p none-p (some true) := by
    have hh := hp.2
    rw [Fintype.sum_option,Fintype.sum_bool] at hh
    linarith
  dsimp only
  rw [polar_log hη θ,polar_log hη (-θ),mixOp,Fintype.sum_option,Fintype.sum_bool]
  simp only [ternary,sin_neg,cos_neg,hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Spectral.hamiltonian,Spectral.energyLevel,Spectral.functional,noisyData,rotate,
      diagR,pairValues,meridian,horizontalLog,firstLog,secondLog,logUp,logDown,hz] <;> ring

theorem profile_diagonal (h k : ℝ) : traceProfile h k 0 = -log (exp h + exp k) := by
  rw [traceProfile,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
  rcases le_total k h with he|he
  · rw [abs_of_nonneg (by linarith),show (h+k)/2+(h-k)/2 = h by ring,show (h+k)/2-(h-k)/2 = k by ring]
  rw [abs_of_nonpos (by linarith),show (h+k)/2+ -((h-k)/2) = k by ring,
    show (h+k)/2- -((h-k)/2) = h by ring,add_comm (exp k)]

theorem profile_strict (h k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    traceProfile h k x < traceProfile h k 0 := by
  have he (s : ℝ) : exp ((h+k)/2+s)+exp ((h+k)/2-s) = 2*exp ((h+k)/2)*cosh s := by
    rw [sub_eq_add_neg,exp_add,exp_add,cosh_eq]
    ring
  rw [traceProfile,traceProfile,neg_lt_neg_iff]
  apply log_lt_log (by positivity)
  rw [he,he]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [Real.cosh_lt_cosh,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_ne_zero hx])

theorem balanced_profile (ε η θ t : ℝ) :
    southProfile ε η θ (symmetricTilt t) =
      -log (exp (firstLog ε η θ t)+exp (secondLog ε η θ t)) := by
  simp [southProfile,symmetricTilt,horizontalLog,profile_diagonal]

theorem southLE_lower (ε η θ : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    -log (exp (firstLog ε η θ t)+exp (secondLog ε η θ t)) ≤ southLE ε η θ := by
  have hc : Continuous (southProfile ε η θ) := by
    unfold southProfile traceProfile firstLog secondLog horizontalLog
    fun_prop (disch := intro x; positivity)
  rw [← balanced_profile]
  exact le_csSup (IsCompact.bddAbove ((laws_compact _).image hc)) (Set.mem_image_of_mem _ (symmetricTilt_law ht))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
