import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Windows
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Output
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Conditional

/-! Log probabilities of Perron paths, with endpoint corrections. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context

variable {M : ℕ} {V : Word M → ℝ} {r : Word M → ℝ} {lam : ℝ}

def pathSum (G : Word M → ℝ) : List Bool → Word M → ℝ
  | [], _ => 0
  | a :: w, i => G (shift i a) + pathSum G w (shift i a)

theorem pathSum_snoc (G : Word M → ℝ) (w : List Bool) (a : Bool) (i : Word M) :
    pathSum G (w ++ [a]) i = pathSum G w i + G ((w ++ [a]).foldl shift i) := by
  induction w generalizing i with
  | nil => simp [pathSum]
  | cons b w ih => simp [pathSum, ih, add_assoc]

theorem path_pos {p : Word M → Bool → ℝ} (hp : ∀ i a, 0 < p i a)
    (w : List Bool) (i : Word M) : 0 < pathWeight shift p w i := by
  induction w generalizing i with
  | nil => simp [pathWeight]
  | cons a w ih => exact mul_pos (hp _ _) (ih _)

theorem doob_pos (V : Word M → ℝ) (ht : 0 < lam) (hr : ∀ i, 0 < r i) (i a) :
    0 < doob shift (base V) lam r i a :=
  div_pos (mul_pos (div_pos (by unfold base; positivity) ht) (hr _)) (hr _)

theorem path_log (V : Word M → ℝ) (ht : 0 < lam) (hr : ∀ i, 0 < r i)
    (w : List Bool) (i : Word M) :
    log (pathWeight shift (doob shift (base V) lam r) w i) =
      pathSum V w i - w.length * (log 2 + log lam) +
        log (r (w.foldl shift i)) - log (r i) := by
  induction w generalizing i with
  | nil => simp [pathWeight, pathSum]
  | cons a w ih =>
    rw [pathWeight, log_mul (doob_pos V ht hr _ _).ne'
      (path_pos (doob_pos V ht hr) _ _).ne', ih, doob, base, pathSum, List.length_cons,
      List.foldl_cons, log_div (by exact (mul_pos (div_pos (by positivity) ht) (hr _)).ne')
      (hr _).ne', log_mul (div_pos (by positivity) ht).ne' (hr _).ne',
      log_div (by positivity) ht.ne', log_div (exp_pos _).ne' (by norm_num), log_exp]
    push_cast
    ring

namespace StationaryLaw
variable (X : StationaryLaw)

theorem mean_pathSum (V : Word M → ℝ) (m n : ℕ) (hm : M ≤ m) :
    (∑ x : Word m, ∑ y : Word n, X.joint x y *
      pathSum V (List.ofFn y) (lastState M (List.ofFn x))) = n * X.mean V := by
  induction n with
  | zero => simp [Word,pathSum]
  | succ n ih =>
    let P := fun x : Word m => fun z => pathSum V z (lastState M (List.ofFn x))
    have he (x : Word m) (y : Word (n+1)) :
        P x (List.ofFn y) = P x ((List.ofFn y).take n) +
          V (lastState M (List.ofFn x ++ List.ofFn y)) := by
      have h := List.ofFn_succ' y
      rw [List.concat_eq_append] at h
      simp only [P, h, pathSum_snoc, lastState, List.foldl_append]
      rw [show (List.ofFn (fun i : Fin n => y (Fin.castSucc i)) ++ [y (Fin.last n)]).take n =
        List.ofFn (fun i : Fin n => y (Fin.castSucc i)) by
          simpa using List.take_left (l₁ := List.ofFn (fun i : Fin n => y (Fin.castSucc i)))
            (l₂ := [y (Fin.last n)])]
    change (∑ x : Word m, ∑ y : Word (n+1), X.joint x y * P x (List.ofFn y)) = _
    simp_rw [he, mul_add, sum_add_distrib]
    have hu (x : Word m) := X.add_site n (List.ofFn x) (P x)
    unfold joint at *
    simp_rw [hu, X.next_mean V m (n+1) hm]
    unfold P
    rw [ih, Nat.cast_add_one]
    ring

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``pathSum_snoc, ``path_pos, ``doob_pos, ``path_log, ``StationaryLaw.mean_pathSum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
