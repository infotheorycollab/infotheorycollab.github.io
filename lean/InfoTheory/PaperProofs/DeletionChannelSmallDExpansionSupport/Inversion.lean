import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LeftDifference

/-! Exact inversion for arbitrary consistent nonnegative input cylinder
laws on the small real disk. No independence assumption on the input. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {f g μ : Law} {d t : ℝ}

theorem skip_prepend (a : Bool) (he : ∀ u, f (a::u) = g u) (k : ℕ) (v : List Bool) :
    skip k f (a::v) = skip k g v := by
  induction k generalizing v with
  | zero => exact he v
  | succ k ih => simp [skip, ih]

theorem future_prepend (a : Bool) (he : ∀ u, f (a::u) = g u)
    (t : ℝ) (w v : List Bool) : future f t w (a::v) = future g t w v := by
  induction w generalizing v with
  | nil => exact he v
  | cons b w ih =>
    rw [future, future]
    apply tsum_congr
    intro k
    exact congrArg (fun r : ℝ => (1-t)*t^k*r) (skip_prepend a
      (f := fun u => future f t w (u ++ [b])) (g := fun u => future g t w (u ++ [b]))
      (fun u => ih _) k v)

def moved (μ : Law) (d : ℝ) (u : List Bool) : Law :=
  fun w => future μ d w u

def retained (μ : Law) (d : ℝ) (u : List Bool) : Law
  | [] => μ u
  | a::w => future μ d w (u ++ [a])

theorem input_bdd (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w) : Bdd μ := by
  refine ⟨1,fun v => ?_⟩
  rw [abs_of_nonneg (hp v)]
  induction v with
  | nil => exact h.1.le
  | cons a v ih =>
    cases a <;> linarith [(h.2 v).1,hp (false::v),hp (true::v)]

theorem retained_bdd (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w)
    (hd : 0 ≤ d) (hd' : d < 1) (u : List Bool) : Bdd (retained μ d u) := by
  refine ⟨μ u,fun v => ?_⟩
  cases v with
  | nil => exact (abs_of_nonneg (hp u)).le
  | cons a w =>
    obtain ⟨hl,hu⟩ := future_bounds h hp hd hd' w (u ++ [a])
    have hn := mul_nonneg (pow_nonneg (sub_nonneg.mpr hd'.le) w.length) (hp ((u ++ [a]) ++ w))
    rw [retained, abs_of_nonneg (hn.trans hl)]
    cases a <;> linarith [(h.2 u).2,hp (u ++ [false]),hp (u ++ [true])]

theorem moved_difference (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w)
    (hd : 0 ≤ d) (hd' : d < 1/4) (ht : t = -d/(1-d)) (u : List Bool) :
    Difference t (moved μ d u) (retained μ d u) := by
  intro v
  cases v with
  | nil =>
    simp only [moved, retained, future]
    rw [(h.2 u).2]
    ring
  | cons a w =>
    have hs := future_step (show 2*|d| < 1 by rw [abs_of_nonneg hd]; linarith)
      (input_bdd h hp) w u a
    simp only [moved, retained]
    rw [ht, hs]
    have hne : 1-d ≠ 0 := by linarith
    field_simp
    ring

theorem signed_inverse (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w)
    (hd : 0 ≤ d) (hd' : d < 1/4) :
    thin (thin μ d) (-d/(1-d)) = μ := by
  let t := -d/(1-d)
  have ht : 2*|t| < 1 := by
    have := parameter_bound (t := t) hd hd' rfl
    linarith
  have hi (w u : List Bool) : future (moved μ d u) t w [] = μ (u ++ w) := by
    induction w generalizing u with
    | nil => simp [future,moved]
    | cons a w ih =>
      rw [future_first ht (retained_bdd h hp hd (by linarith) u)
        (moved_difference h hp hd hd' rfl u)]
      rw [future_prepend a (g := moved μ d (u ++ [a])) (fun _ => rfl), ih]
      simp
  funext w
  cases w with
  | nil => rfl
  | cons a w =>
    change future (thin μ d) t w [a] = _
    rw [future_prepend a (g := moved μ d [a]) (fun _ => rfl), hi]
    rfl

open Lean in
run_cmd do
  for nm in #[``skip_prepend, ``future_prepend, ``input_bdd, ``retained_bdd,
      ``moved_difference, ``signed_inverse] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
