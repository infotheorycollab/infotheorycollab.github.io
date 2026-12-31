module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Direction

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def axisLevels (g p q r a b c : ℝ) (i : Bool) :=
  let u := if i then tiltCenter g p r else tiltCenter g a c
  let t := if i then (1:ℝ) else -b/q
  let R := tiltRadius (tiltX g q) (tiltZ g p r)
  pairValues (u + t*R) (u - t*R)

theorem axis_levels {g p q r a b c : ℝ} (hq : 0 < q) (hg : 0 < g)
    (h : g*(q*c+b*r) = q*a+b*p) (i : Bool) :
    let U := frame (tiltAngle (tiltX g q) (tiltZ g p r))
    Uᴴ * sandwich (axial (√g)) (pair (symPair p q r) (symPair a (-b) c) i) * U =
      diagR (axisLevels g p q r a b c i) := by
  have hx : 0 < tiltX g q := by unfold tiltX; positivity
  cases i
  · have hz : tiltZ g a c = (-b/q)*tiltZ g p r := by
      unfold tiltZ
      field_simp
      linarith
    have hy : tiltX g (-b) = (-b/q)*tiltX g q := by
      unfold tiltX; field_simp
    simp only [pair,Bool.false_eq_true,↓reduceIte,sym_scaled _ _ _ hg,axisLevels,hz,hy]
    exact tilt_diagonal hx _ _ _
  · simpa [pair,sym_scaled _ _ _ hg,axisLevels] using
      tilt_diagonal hx (tiltZ g p r) (tiltCenter g p r) 1

theorem spectrum_interval {A U D : Op (Fin 2)} {L : Fin 2 → ℝ}
    (hA : A.PosDef) (ht : A.trace = 1) (hD : D.PosDef) (hle : D ≤ 1)
    (hu : Uᴴ * U = 1) (h : Uᴴ * sandwich D A * U = diagR L) (i : Fin 2) :
    L i ∈ Set.Ioc (0:ℝ) 1 := by
  have hh : IsUnit U := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hu)
  have h₀ := (sandwich_pd hD hA).conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hh)
  have h₁ := (Matrix.le_iff.mp (sandwich_le_one hD.posSemidef hle
    (state_contraction hA.posSemidef ht))).conjTranspose_mul_mul_same U
  rw [h] at h₀
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,h,hu] at h₁
  constructor
  · simpa [diagR] using (Complex.pos_iff.mp (h₀.diag_pos (i := i))).1
  · simpa [diagR,sub_nonneg] using (Complex.nonneg_iff.mp (h₁.diag_nonneg (i := i))).1

def rayP (η θ : ℝ) := 1/2 + η/2*cos θ
def rayQ (η θ : ℝ) := η/2*sin θ
def rayR (η θ : ℝ) := 1/2 - η/2*cos θ

theorem ray_pair (η θ : ℝ) : symPair (rayP η θ) (rayQ η θ) (rayR η θ) = polar η θ := by
  unfold symPair rayP rayQ rayR polar
  congr 1 <;> ring

theorem ray_neg (η θ : ℝ) : symPair (rayP η θ) (-rayQ η θ) (rayR η θ) = polar η (-θ) := by
  simpa [rayP,rayR,rayQ] using ray_pair η (-θ)

def upperTheta := (75/180:ℝ)*π
def lowerTheta := (115/180:ℝ)*π
def upperEta : ℝ := 99/100
def upperQ := rayQ upperEta upperTheta
def upperP := rayP upperEta upperTheta
def upperR := rayR upperEta upperTheta
def lowerQ (t : ℝ) := rayQ t lowerTheta
def lowerP (t : ℝ) := rayP t lowerTheta
def lowerR (t : ℝ) := rayR t lowerTheta
def slopeDen (t : ℝ) := upperQ * lowerR t + lowerQ t * upperR
def bracketG (t : ℝ) := (upperQ * lowerP t + lowerQ t * upperP)/slopeDen t
def bracketMass (t : ℝ) := tiltMass (tiltX (bracketG t) upperQ) (tiltZ (bracketG t) upperP upperR)
def bracketSpectra (t : ℝ) := axisLevels (bracketG t) upperP upperQ upperR (lowerP t) (lowerQ t) (lowerR t)
def bracketFamily (t : ℝ) := pair (polar upperEta upperTheta) (polar t (-lowerTheta))

theorem upperQ_pos : 0 < upperQ := by
  have hh := Real.sin_pos_of_pos_of_lt_pi (show 0 < upperTheta by unfold upperTheta; positivity)
    (by unfold upperTheta; linarith [Real.pi_pos])
  unfold upperQ rayQ upperEta
  positivity

theorem bracket_states {t : ℝ} (ht : t ∈ purityWindow) (i : Bool) :
    (bracketFamily t i).PosDef ∧ (bracketFamily t i).trace = 1 := by
  have hh : t ∈ Set.Ioo (0:ℝ) 1 := by
    simp only [purityWindow,lowerPurity,upperPurity,Set.mem_Icc] at ht
    constructor <;> linarith [ht.1,ht.2]
  cases i
  · exact ⟨polar_pd hh _,polar_trace _ _⟩
  · exact ⟨polar_pd (by norm_num [upperEta,Set.mem_Ioo]) _,polar_trace _ _⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
