import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Cost
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RateStep

/-! Mean Perron log likelihood per symbol equals the mean potential less
the pressure, for every stationary law, including non-Markov inputs. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context

variable {M m n : ℕ} {V : Word M → ℝ} {r : Word M → ℝ} {lam : ℝ}

def forecast (p : Word M → Bool → ℝ) (x : Word m) (y : Word n) : ℝ :=
  pathWeight shift p (List.ofFn y) (lastState M (List.ofFn x))

theorem path_total {p : Word M → Bool → ℝ}
    (hs : ∀ i, p i false + p i true = 1) (i : Word M) (n : ℕ) :
    (∑ y : Word n, pathWeight shift p (List.ofFn y) i) = 1 := by
  induction n generalizing i with
  | zero => simp [Word, pathWeight]
  | succ n ih =>
    rw [sum_cons n (fun z => pathWeight shift p z i)]
    simp_rw [pathWeight, sum_add_distrib, ← mul_sum, ih, mul_one]
    exact hs i

namespace StationaryLaw
variable (X : StationaryLaw)

theorem score_mean (V : Word M → ℝ) (ht : 0 < lam) (hr : ∀ i, 0 < r i)
    (m n : ℕ) (hm : M ≤ m) :
    X.score (forecast (m := m) (n := n) (doob shift (base V) lam r)) =
      n * (X.mean V - log 2 - log lam) := by
  let G := fun i => log (r i)
  have hfirst : (∑ x : Word m, ∑ y : Word n, X.joint x y *
      G (lastState M (List.ofFn x))) = X.mean G := by
    simp_rw [← sum_mul, joint_row]
    exact X.last_mean G m hm
  have hlast : (∑ x : Word m, ∑ y : Word n, X.joint x y *
      G ((List.ofFn y).foldl shift (lastState M (List.ofFn x)))) = X.mean G := by
    simpa only [lastState,List.foldl_append,joint] using X.next_mean G m n hm
  have hconst : (∑ x : Word m, ∑ y : Word n, X.joint x y *
      ((n:ℝ) * (log 2 + log lam))) = n * (log 2 + log lam) := by
    simp_rw [← sum_mul, joint_row, probN, X.total, one_mul]
  unfold score forecast
  simp only [path_log V ht hr, List.length_ofFn, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [X.mean_pathSum V m n hm, hfirst, hlast]
  simp only [mul_add, sum_add_distrib] at hconst
  linarith

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``path_total, ``StationaryLaw.score_mean] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
