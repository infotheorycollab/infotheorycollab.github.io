import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Score
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Markov

/-! Pressure upper bound with the bad-event penalty and attainment
on the Perron output. Finite-past proof, without regular conditionals. -/
noncomputable section
open Real Matrix Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset

variable {M L : ℕ} {r : Word M → ℝ} {lam : ℝ}

theorem attained_pressure (V : Word M → ℝ) (ht : 0 < lam) (hr : ∀ i, 0 < r i)
    (X : StationaryLaw) (pi : Word M → ℝ)
    (hx : X.prob = cyl pi (letter shift (doob shift (base V) lam r))) :
    X.rate + X.mean V = log 2 + log lam := by
  have he : X.rate = log 2 + log lam - X.mean V := by
    apply rate_step_eq X.rate_limit (M := M) (n := 1) (by decide)
    intro m hm
    let p := doob shift (base V) lam r
    have hf (x : Word m) (y : Word 1) :
        X.joint x y = X.probN x * forecast p x y := by
      rw [StationaryLaw.joint, StationaryLaw.probN, hx]
      exact markov_factor p pi _ _ (by simpa using hm)
    rw [X.markov_entropy (forecast (m := m) (n := 1) (doob shift (base V) lam r)) (fun x y => path_pos (doob_pos V ht hr) _ _) hf,
      X.score_mean V ht hr m 1 hm]
    ring
  linarith

theorem pressure_penalty (V : Word M → ℝ) (ht : 0 < lam) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, ∑ j, transition shift (doob shift (base V) lam r) i j = 1)
    (hL : 4 ≤ L) (X : StationaryLaw)
    (hu : ∀ i (y : Word L),
      pathWeight shift (doob shift (base V) lam r) (List.ofFn y) i ≤ 2 / 2^L) :
    X.rate + X.mean V ≤ log 2 + log lam - X.badMass L / 8 + exp (-(L:ℝ)/8) / L := by
  let p := doob shift (base V) lam r
  have hrow (i : Word M) : p i false + p i true = 1 := by
    rw [← transition_rows shift]
    exact hs _
  rw [← le_sub_iff_add_le]
  apply rate_step X.rate_limit (M := M) (n := L) (by omega)
  intro m hm
  have hh := X.entropy_penalty (forecast (m := m) (n := L) p) hL
    (fun x y => path_pos (doob_pos V ht hr) _ _) (fun x y => hu _ y)
    (fun x => path_total hrow _ _)
  unfold p at hh
  rw [X.score_mean V ht hr m L hm] at hh
  refine hh.trans_eq ?_
  have hl : (L:ℝ) ≠ 0 := by positivity
  rw [mul_sub (L:ℝ) _ (X.mean V), mul_add (L:ℝ), mul_div_cancel₀ _ hl]
  ring

open Lean in
run_cmd do
  for nm in #[``attained_pressure, ``pressure_penalty] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
