import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Projection
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Wallis
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real

def shrink (n : ℕ) := √(1-1/(n:ℝ))
def width (n : ℕ) (s : ℝ) := s / √n
def latitude (n : ℕ) := √(2*π) / (4*√n)
def bands (n : ℕ) := 1 / (4*(1 + 4*shrink n*n/√(2*π)))
def middle (n : ℕ) (s : ℝ) := 2*width n s * slice (n-2) (width n s) / Z n
def retention (n : ℕ) (s : ℝ) := max (bands n) (middle n s)

variable {n : ℕ} {s : ℝ}

theorem shrink_pos (hn : 2 ≤ n) : 0 < shrink n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact sqrt_pos_of_pos (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (n:ℝ))).2
    (by linarith)))

theorem shrink_lt (hn : 2 ≤ n) : shrink n < 1 := by
  have hp : 0 < n := by omega
  rw [shrink, sqrt_lt' one_pos]
  linarith [show (0:ℝ) < 1/n by positivity]

theorem width_range (hn : 2 ≤ n) (hs : 0 < s) (hu : s < 1) :
    0 < width n s ∧ width n s < 1 := by
  have hp : 0 < n := by omega
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold width
  rw [div_lt_iff₀ (by positivity),one_mul,lt_sqrt hs.le]
  exact ⟨by positivity,by nlinarith⟩

theorem width_identity (hn : 2 ≤ n) (s : ℝ) :
    (2*(shrink n*s))^2 + (2*width n s)^2 = (2*s)^2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  have he : 0 ≤ 1-1/(n:ℝ) := by rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
  unfold width shrink
  rw [mul_pow,mul_pow,mul_pow 2 (s / √n),div_pow,sq_sqrt he,sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem latitude_range (hn : 2 ≤ n) :
    0 < latitude n ∧ latitude n < 1 ∧ 4*latitude n < Z n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  unfold latitude
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 ?_, ?_⟩
  · rw [one_mul, sqrt_lt' (by positivity), mul_pow,sq_sqrt (by positivity)]
    linarith [pi_lt_four]
  · apply lt_of_eq_of_lt _ (normalization hn).1
    rw [sqrt_div (by positivity)]
    ring

theorem band_fraction (hn : 2 ≤ n) (hs : 0 < s) :
    (2*width n s) / (2*width n s + 2*(shrink n*s)/latitude n) * (1/4) = bands n := by
  have hp : 0 < n := by omega
  have hq := shrink_pos hn
  unfold width latitude bands
  field_simp
  <;> ring_nf
  <;> simp only [sq_sqrt (by positivity : 0 ≤ (n:ℝ))]
  <;> ring

open Lean in
run_cmd do
  for result in [``shrink_pos, ``shrink_lt, ``width_range, ``width_identity, ``latitude_range, ``band_fraction] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
