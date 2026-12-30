import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexErrorUnion

/-! Fixed-support success bound for the actual two-stage decoder. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T : ℕ}

def decode (pool : Fin T → Finset (Fin n)) (w : Fin n → Fin T → Bool → ℚ)
    (g : Fin n → ℕ) (L D : ℕ) (τ c : ℚ) :=
  finish pool univ D c (fun b => prefixDecode pool b w g τ L)

theorem finite_success {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    {pool : Fin T → Finset (Fin n)} {w : Fin n → Fin T → Bool → ℚ}
    {g : Fin n → ℕ} {D L budget : ℕ} {C η : ℝ}
    (hx : Expands pool univ D budget η) (hg : ∀ i, g i < L)
    (hc : 0 < C) (hw : ∀ i j y, |(w i j y:ℝ)| ≤ C)
    (S : Finset (Fin n)) (τ c : ℚ) :
    1 - 3/(budget+1:ℝ) *
      (∑ i, observationProb p pool S (fun b => i ∈ exceptional pool b w g S τ (η*D*C))) -
      (∑ i, observationProb p pool S (badMargin pool S D c η i)) ≤
      originalSuccessAt p pool (fun U b => if U = decode pool w g L D τ c b then 1 else 0) S := by
  let initial := fun b => prefixDecode pool b w g τ L
  have hh (b) (h : ¬ GoodStart S univ budget initial b) :
      2*budget < 3*(exceptional pool b w g S τ (η*D*C)).card := by
    by_contra! hn
    exact h ⟨subset_univ _,prefix_guarantee hx hg hc hw hn⟩
  have he := (observation_mono hp pool S hh).trans
    (large_error_le hp pool S (fun b => exceptional pool b w g S τ (η*D*C)) budget)
  exact le_trans (sub_le_sub (sub_le_sub_left he _) (any_margin_le hp pool S D c η))
    (finish_success hp hx initial)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``finite_success
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
