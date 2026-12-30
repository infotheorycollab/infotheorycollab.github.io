import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Cylinders
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Evaluate the independent geometric gaps directly on cylinder laws.
At each stage, marginalize all possible strings of skipped bits. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def skip : ℕ → (List Bool → ℝ) → List Bool → ℝ
  | 0, f, u => f u
  | n+1, f, u => skip n f (u ++ [false]) + skip n f (u ++ [true])

def future (μ : List Bool → ℝ) (d : ℝ) : List Bool → List Bool → ℝ
  | [], u => μ u
  | a :: w, u => ∑' k : ℕ, ((1-d) * d^k) *
      skip k (fun z => future μ d w (z ++ [a])) u

def thin (μ : List Bool → ℝ) (d : ℝ) : List Bool → ℝ
  | [] => μ []
  | a :: w => future μ d w [a]

namespace Reset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
theorem skip_formula (π : ι → ℝ) (B : Bool → Matrix ι ι ℝ)
    (T : Matrix ι ι ℝ) (k : ℕ) (u : List Bool) :
    skip k (fun z => evalRow π (kernel B z * T)) u =
      evalRow π (kernel B u * (B false + B true)^k * T) := by
  induction k generalizing u with
  | zero => simp [skip]
  | succ k ih =>
    rw [skip, ih, ih, ← map_add, ← add_mul, ← add_mul, pow_succ', ← mul_assoc,
      mul_add]
    simp [kernel]

def afterGap (B : Bool → Matrix ι ι ℝ) (d : ℝ) (a : Bool) :=
  (1-d) • (resolvent d (B false + B true) * B a)

omit [Nonempty ι] in
theorem future_formula (π : ι → ℝ) (B : Bool → Matrix ι ι ℝ) (d : ℝ)
    (hs : Summable (fun k : ℕ => ‖(d • (B false + B true)) ^ k‖))
    (w u : List Bool) :
    future (cyl π B) d w u = evalRow π (kernel B u * kernel (afterGap B d) w) := by
  induction w generalizing u with
  | nil => simp [future, cyl, kernel]
  | cons a w ih =>
    let T := B a * kernel (afterGap B d) w
    have he : (fun z => future (cyl π B) d w (z ++ [a])) =
        (fun z => evalRow π (kernel B z * T)) := by
      funext z
      rw [ih]
      simp [T, kernel, mul_assoc]
    rw [future, he]
    simp_rw [skip_formula]
    have hsum := (((hs.of_norm.hasSum.mul_left (kernel B u)).mul_right T).const_smul
      (1-d)).map (evalRow π) (evalRow π).continuous_of_finiteDimensional
    simpa only [Function.comp_def, smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul,
      map_smul, smul_eq_mul, kernel, List.map_cons, List.prod_cons, T, mul_assoc,
      resolvent, afterGap] using hsum.tsum_eq

/-- An output law satisfying the finite reset and near-uniformity bounds
has a strictly positive stationary cylinder preimage under independent
geometric gaps. This assertion is about finite-dimensional laws. -/
theorem thinning_realization {F : Bool → Matrix ι ι ℝ} {M : ℕ} {d t : ℝ}
    (h : OutputBounds F M) (rows : ∀ i, mass ((F false + F true) i) = 1)
    (hd : 0 ≤ d) (hd' : d < 1/4) (ht : t = -d/(1-d)) (hs : 576 * M * |t| ≤ 1)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hm : mass π = 1)
    (hstat : π ᵥ* (F false + F true) = π) :
    let μ := cyl π (inverseLetters F t)
    Consistent μ ∧ (∀ w, 0 < μ w) ∧ thin μ d = cyl π F ∧
    ∀ w : List Bool, w.length ≤ M → μ w ≤ 9/8 * weight w := by
  obtain ⟨hc, hp, habs, he⟩ := inverse_cylinders h rows hd hd' ht hs π hπ hm hstat
  refine ⟨hc, hp, ?_, ?_⟩
  · funext w
    cases w with
    | nil => simp [thin, cyl, kernel]
    | cons a w =>
      rw [thin, future_formula π _ d habs]
      simp only [kernel, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact he a w
  · intro w hw
    by_cases hz : w.length = 0
    · rw [List.length_eq_zero_iff.mp hz, hc.1]
      norm_num [weight]
    have hgood : Good π := by
      have hv : variation π = mass π := by simp [variation, mass, abs_of_nonneg (hπ _)]
      exact ⟨by linarith, by linarith⟩
    have hu := (short_bound (inverse_blocks h (parameter_bound hd hd' ht) hs)
      hgood w (by omega) hw).2.1
    rw [hm, one_mul] at hu
    exact hu

open Lean in
run_cmd do
  for nm in #[``skip_formula, ``future_formula, ``thinning_realization] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Reset
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
