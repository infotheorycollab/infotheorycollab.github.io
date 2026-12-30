import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowDual
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityPrice

/-! Supporting affine inequalities for the two sign-orbits at the benchmark matrix. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf)

noncomputable section

def matrix : Fin 2 → Fin 2 → ℝ := ![![1,0], ![2,4]]

def power (s x y : ℝ) := x^2 + (y-2*s*x)^2/16

def bias (x : ℝ) := 1 - 2 * gaussianPlus (-x)

def corr (s x y : ℝ) := s * bias x * bias y

def entropy (x : ℝ) :=
  gaussianPlus (-x) * (-log (gaussianPlus (-x))) +
    (1-gaussianPlus (-x)) * (-log (1-gaussianPlus (-x)))

def loss (x y : ℝ) := entropy x + entropy y

def odds (r : ℝ) := (-log ((1-r)/(1+r))) / 2

def penalty (r : ℝ) := (-log (1-r*r))/2

def fee (b p s x y : ℝ) := loss x y + b * corr s x y + p * power s x y

def slope (x : ℝ) := -log (gaussianPlus (-x)) - (-log (1-gaussianPlus (-x)))

def gx (b p s x y : ℝ) :=
  normalPdf x * (2*s*b*bias y - slope x) + p*(10*x-s*y)/4

def gy (b p s x y : ℝ) :=
  normalPdf y * (2*s*b*bias x - slope y) + p*(y-2*s*x)/8

def floorFee (b p s x y : ℝ) :=
  fee b p s x y - 21*(gx b p s x y*gx b p s x y + gy b p s x y*gy b p s x y)/(2*p)

def avg (w x y : ℝ) := w*x + (1-w)*y

theorem bias_eq (x : ℝ) : bias x = gaussianSignMean x := by
  rw [bias, gaussianSignMean, gaussianPlus_neg]; ring

theorem entropy_eq (x : ℝ) : entropy x = binEntropy (gaussianPlus (-x)) := by
  simp only [entropy, binEntropy, log_inv]

theorem odds_eq {r : ℝ} (h₁ : -1 < r) (h₂ : r < 1) : odds r = logOdds r := by
  unfold odds logOdds
  rw [log_div (by linarith : 1-r ≠ 0) (by linarith : 1+r ≠ 0)]
  ring

theorem penalty_eq {r : ℝ} (h₁ : -1 < r) (h₂ : r < 1) :
    penalty r = log (cosh (odds r)) := by
  rw [odds_eq h₁ h₂]
  have h := log_twoReferenceMass (logOdds r) (true,true)
  rw [twoReferenceMass_logOdds h₁ h₂] at h
  norm_num [twoSignProduct, outputSign] at h
  unfold penalty
  rw [show 1 - r*r = (1+r)*(1-r) by ring, log_mul (by linarith : 1+r ≠ 0)
    (by linarith : 1-r ≠ 0)]
  rw [show (4:ℝ) * ((1+r)/4) = 1+r by ring] at h
  unfold logOdds at h ⊢
  linarith

private theorem reference_mean {r : ℝ} (h₁ : -1 < r) (h₂ : r < 1) (b : ℝ) :
    ∑ y, twoReferenceMass (logOdds r) y * log (4 * twoReferenceMass b y) =
      b*r - log (cosh b) := by
  simp only [log_twoReferenceMass, twoReferenceMass_logOdds h₁ h₂,
    Fintype.sum_prod_type, Fintype.sum_bool, twoSignProduct, outputSign,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- A supporting line of log cosh, obtained by changing the reference law. -/
theorem reference_support {r : ℝ} (h₁ : -1 < r) (h₂ : r < 1) (b : ℝ) :
    b*r - log (cosh b) ≤ odds r*r - penalty r := by
  rw [penalty_eq h₁ h₂, odds_eq h₁ h₂, ← reference_mean h₁ h₂, ← reference_mean h₁ h₂]
  have h (y : Bool × Bool) :
      twoReferenceMass (logOdds r) y * log (4 * twoReferenceMass b y) ≤
      twoReferenceMass (logOdds r) y * log (4 * twoReferenceMass (logOdds r) y) +
        (twoReferenceMass b y - twoReferenceMass (logOdds r) y) := by
    have hu := twoReferenceMass_pos (logOdds r) y
    have hv := twoReferenceMass_pos b y
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv hu)) hu.le
    rw [log_div hv.ne' hu.ne', show twoReferenceMass (logOdds r) y *
      (twoReferenceMass b y / twoReferenceMass (logOdds r) y - 1) =
      twoReferenceMass b y - twoReferenceMass (logOdds r) y by field_simp] at hh
    rw [log_mul (by norm_num) hv.ne', log_mul (by norm_num) hu.ne']
    linarith
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, twoReferenceMass_sum, sub_self,
    add_zero] using Finset.sum_le_sum (s := Finset.univ) fun y _ => h y

end
end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``bias_eq, ``entropy_eq, ``odds_eq, ``penalty_eq, ``reference_support] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
