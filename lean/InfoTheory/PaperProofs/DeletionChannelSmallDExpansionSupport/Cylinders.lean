import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Context
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Consistency

/-! Stationary cylinder construction and its geometric-gap output formula.
No entropy or spectral approximation hypotheses enter this implication. -/
noncomputable section
open Finset Matrix
open scoped Matrix.Norms.Operator
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Reset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def evalRow (π : ι → ℝ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun A := mass (π ᵥ* A)
  map_add' A B := by simp [vecMul_add, mass, sum_add_distrib]
  map_smul' r A := by simp [vecMul_smul, mass, mul_sum]

omit [DecidableEq ι] [Nonempty ι] in
theorem evalRow_right {Q : Matrix ι ι ℝ} (h : ∀ i, mass (Q i) = 1)
    (π : ι → ℝ) (A : Matrix ι ι ℝ) :
    evalRow π (A * Q) = evalRow π A := by
  change mass (π ᵥ* (A * Q)) = mass (π ᵥ* A)
  rw [← vecMul_vecMul]
  unfold mass at *
  simp_rw [vecMul_apply_eq_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, h, mul_one]

def cyl (π : ι → ℝ) (F : Bool → Matrix ι ι ℝ) (w : List Bool) :=
  evalRow π (kernel F w)

/-- The first letter is already retained. Every later letter follows
an independent geometric number of deleted sites. -/
def gapOutput (π : ι → ℝ) (B : Bool → Matrix ι ι ℝ) (d : ℝ) (a : Bool) (w : List Bool) :=
  evalRow π (B a * (w.map fun b =>
    (1-d) • (resolvent d (B false + B true) * B b)).prod)

theorem inverse_cylinders {F : Bool → Matrix ι ι ℝ} {M : ℕ} {d t : ℝ}
    (h : OutputBounds F M) (rows : ∀ i, mass ((F false + F true) i) = 1)
    (hd : 0 ≤ d) (hd' : d < 1/4) (ht : t = -d/(1-d)) (hs : 576 * M * |t| ≤ 1)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hm : mass π = 1)
    (hstat : π ᵥ* (F false + F true) = π) :
    let B := inverseLetters F t
    Consistent (cyl π B) ∧ (∀ w, 0 < cyl π B w) ∧
    Summable (fun k : ℕ => ‖(d • (B false + B true)) ^ k‖) ∧
    ∀ a w, gapOutput π B d a w = cyl π F (a :: w) := by
  let Q := F false + F true
  have hq : ‖Q‖ ≤ 1 := norm_bound _ _ h.stochastic
  have hu := parameter_bound hd hd' ht
  obtain ⟨_, hr, hl, _⟩ := small_resolvent hu hq
  have left (A : Matrix ι ι ℝ) : evalRow π (Q * A) = evalRow π A := by
    change mass (π ᵥ* (Q * A)) = mass (π ᵥ* A)
    rw [← vecMul_vecMul, show π ᵥ* Q = π from hstat]
  have hp : evalRow π 1 = 1 := by change mass (π ᵥ* 1) = 1; rwa [vecMul_one]
  have hb : inverseLetters F t false + inverseLetters F t true =
      signedStep t (resolvent t Q) Q := signedStep_add _ _ _ _
  obtain ⟨habs,hres⟩ := gap_series hd hd' ht hq
  refine ⟨signed_consistent F rfl hl hr (evalRow π) hp left (evalRow_right rows π),
    inverse_positive h hu hs π hπ hm, ?_, ?_⟩
  · rw [hb]
    exact habs
  · intro a w
    unfold gapOutput
    rw [hb, hres]
    have he := thinning_word (by linarith : d ≠ 1) ht hr hl (evalRow π) left (F a) (w.map F)
    rw [List.map_map] at he
    exact he

open Lean in
run_cmd do
  for nm in #[``evalRow_right, ``inverse_cylinders] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Reset
end
