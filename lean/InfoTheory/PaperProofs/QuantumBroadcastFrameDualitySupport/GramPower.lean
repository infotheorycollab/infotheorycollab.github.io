import Mathlib.Analysis.SpecialFunctions.Pow.Real
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.DisjointSpectrum
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.RenyiSchur

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Matrix Polynomial Set Real
open scoped Classical Matrix
variable {U D : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

/-- Rectangular cyclicity for any spectral functional insensitive to zero padding. -/
lemma cycle (f : ℂ → ℝ) (h : f 0 = 0)
    (A : Matrix U D ℂ) (B : Matrix D U ℂ) :
    ((A*B).charpoly.roots.map f).sum = ((B*A).charpoly.roots.map f).sum := by
  have he := congrArg Polynomial.roots (charpoly_mul_comm' A B)
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
      roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero)] at he
  have hv := congrArg (fun s => (Multiset.map f s).sum) he
  simp only [roots_X_pow,Multiset.map_add,Multiset.sum_add,zero_map f h,zero_add] at hv
  exact hv

def trPower (a : ℝ) (M : Op U) :=
  (M.charpoly.roots.map fun z => z.re ^ a).sum

def powers (p : U → ℝ) (a : ℝ) : Op U :=
  Matrix.diagonal fun i => ((p i ^ a : ℝ) : ℂ)

def gram (V : Matrix D U ℂ) (p : U → ℝ) : Op U :=
  powers p (1/2) * (Vᴴ * V) * powers p (1/2)

def weighted (V : Matrix D U ℂ) (r : U → ℝ) : Op D :=
  V * Matrix.diagonal (fun i => (r i : ℂ)) * Vᴴ

def sandwiched (V : Matrix D U ℂ) (p : U → ℝ) (a : ℝ) :=
  powers p ((1-a)/(2*a)) * gram V p * powers p ((1-a)/(2*a))

lemma pow_pair {p : U → ℝ} (hp : ∀ i, 0 ≤ p i) {b c : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : b+c ≠ 0) :
    powers p b * powers p c = powers p (b+c) := by
  unfold powers
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rcases (hp i).eq_or_lt with e|he
  · simp [← e,zero_rpow hb,zero_rpow hc,zero_rpow hd]
  simp [rpow_add he]

lemma positive_half {p : U → ℝ} (hp : ∀ i, 0 ≤ p i) :
    powers p (1/2) * powers p (1/2) = Matrix.diagonal (fun i => (p i : ℂ)) := by
  rw [pow_pair hp (by norm_num) (by norm_num) (by norm_num)]
  norm_num [powers]

lemma sandwich_eq (V : Matrix D U ℂ) {p : U → ℝ} (hp : ∀ i, 0 ≤ p i)
    {a : ℝ} (ha : 1 < a) :
    sandwiched V p a = gram V (Renyi.root a p) := by
  let b := (1-a)/(2*a)
  have ha' : 0 < a := by linarith
  have hb : b ≠ 0 := div_ne_zero (by linarith) (by positivity)
  have hn : b+1/2 = a⁻¹ * (1/2) := by unfold b; field_simp; ring
  have he : b+1/2 ≠ 0 := by rw [hn]; positivity
  have h₁ : powers p b * powers p (1/2) = powers (Renyi.root a p) (1/2) := by
    rw [pow_pair hp hb (by norm_num) he,hn]
    simp [powers,Renyi.root,Real.rpow_mul (hp _)]
  have h₂ : powers p (1/2) * powers p b = powers (Renyi.root a p) (1/2) := by
    rw [pow_pair hp (by norm_num) hb (by rw [add_comm];exact he),add_comm,
      ← pow_pair hp hb (by norm_num) he,h₁]
  unfold sandwiched gram
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁,Matrix.mul_assoc _ (powers p (1/2)),h₂]

lemma gram_cycle (V : Matrix D U ℂ) {p : U → ℝ} (hp : ∀ i, 0 ≤ p i)
    (f : ℂ → ℝ) (hf : f 0 = 0) :
    ((gram V p).charpoly.roots.map f).sum = ((weighted V p).charpoly.roots.map f).sum := by
  have h := cycle f hf (powers p (1/2) * Vᴴ) (V * powers p (1/2))
  rw [Matrix.mul_assoc V,← Matrix.mul_assoc (powers p (1/2)) (powers p (1/2)),
    positive_half hp] at h
  simpa only [gram,weighted,Matrix.mul_assoc] using h

theorem trace_lift (V : Matrix D U ℂ) {a : ℝ} (ha : 1 < a) :
    (fun p => trPower a (sandwiched V p a)) '' stdSimplex ℝ U =
      (fun r => trPower a (weighted V r)) '' Renyi.unit a := by
  rw [← Renyi.lift ha,image_image]
  apply Set.image_congr
  intro p hp
  rw [sandwich_eq V hp.1 ha]
  exact gram_cycle V (fun i => Real.rpow_nonneg (hp.1 i) _)
    (fun z => z.re ^ a) (by simp [Real.zero_rpow (show a ≠ 0 by linarith)])

open Lean in
run_cmd do
  for n in #[``cycle, ``pow_pair, ``positive_half, ``sandwich_eq, ``gram_cycle, ``trace_lift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
