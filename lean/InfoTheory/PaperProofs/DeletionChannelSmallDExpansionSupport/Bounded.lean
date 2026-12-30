import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ZeroSkip

/-! Signed averaging on bounded functions of a prefix. The elementary
condition 2 |t| < 1 suffices throughout the real approximation regime. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

abbrev Law := List Bool → ℝ
def Bdd (f : Law) := ∃ C : ℝ, ∀ v, |f v| ≤ C

def avg (t : ℝ) (f : Law) (u : List Bool) :=
  ∑' k : ℕ, ((1-t) * t^k) * skip k f u

variable {f : Law} {t C : ℝ}

theorem skip_abs (hf : ∀ u, |f u| ≤ C) (k : ℕ) (u : List Bool) :
    |skip k f u| ≤ 2^k * C := by
  induction k generalizing u with
  | zero => simpa [skip] using hf u
  | succ k ih =>
    rw [skip, pow_succ]
    exact (abs_add_le _ _).trans ((add_le_add (ih _) (ih _)).trans_eq (by ring))

theorem avg_abs (ht : 2 * |t| < 1) (hf : ∀ u, |f u| ≤ C) (u : List Bool) :
    Summable (fun k : ℕ => ((1-t) * t^k) * skip k f u) ∧
    |avg t f u| ≤ |1-t| * (1-2*|t|)⁻¹ * C := by
  have hs := ((hasSum_geometric_of_lt_one (by positivity) ht).mul_left |1-t|).mul_right C
  have hh (k : ℕ) : ‖((1-t) * t^k) * skip k f u‖ ≤ |1-t| * (2*|t|)^k * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, mul_pow]
    refine (mul_le_mul_of_nonneg_left (skip_abs hf k u) (by positivity :
      0 ≤ |1-t| * |t| ^ k)).trans_eq ?_
    ring
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hs.summable
  exact ⟨ha.of_norm,(norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum hh hs.summable).trans_eq hs.tsum_eq)⟩

theorem avg_step (ht : 2 * |t| < 1) (hf : Bdd f) (u : List Bool) :
    avg t f u = (1-t)*f u + t*(avg t f (u ++ [false]) + avg t f (u ++ [true])) := by
  obtain ⟨C,hc⟩ := hf
  unfold avg
  rw [((avg_abs ht hc u).1).tsum_eq_zero_add,
    ← ((avg_abs ht hc (u ++ [false])).1).tsum_add ((avg_abs ht hc (u ++ [true])).1),
    ← tsum_mul_left]
  simp only [pow_zero, mul_one, skip]
  apply congrArg ((1-t)*f u + ·)
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

theorem future_bdd (ht : 2 * |t| < 1) (hf : Bdd f) (w : List Bool) :
    Bdd (future f t w) := by
  induction w with
  | nil => exact hf
  | cons a w ih =>
    obtain ⟨C,hc⟩ := ih
    exact ⟨_,fun u => (avg_abs ht
      (show ∀ z, |future f t w (z ++ [a])| ≤ C from fun z => hc _) u).2⟩

theorem future_step (ht : 2 * |t| < 1) (hf : Bdd f) (w : List Bool)
    (u : List Bool) (a : Bool) :
    future f t (a::w) u = (1-t) * future f t w (u ++ [a]) +
      t * (future f t (a::w) (u ++ [false]) + future f t (a::w) (u ++ [true])) := by
  obtain ⟨C,hc⟩ := future_bdd ht hf w
  exact avg_step ht (f := fun z => future f t w (z ++ [a])) ⟨C,fun z => hc _⟩ u

open Lean in
run_cmd do
  for nm in #[``skip_abs, ``avg_abs, ``avg_step, ``future_bdd, ``future_step] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
