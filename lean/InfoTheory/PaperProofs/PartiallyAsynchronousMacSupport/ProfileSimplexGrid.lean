import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.SeparateConcavity

/-! Finite rational simplex meshes for the phase-profile optimization. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open scoped BigOperators

/-- The integer numerators of a probability law on the `1/t` grid. -/
def SimplexCounts (X : Type*) [Fintype X] (t : ℕ) :=
  { counts : X → Fin (t + 1) // ∑ x, (counts x).val = t }

instance {X : Type*} [Fintype X] [DecidableEq X] (t : ℕ) :
    Fintype (SimplexCounts X t) := by
  unfold SimplexCounts
  infer_instance

/-- The real law represented by the given integer numerators. -/
noncomputable def SimplexCounts.toProbDist {X : Type*} [Fintype X] {t : ℕ}
    (c : SimplexCounts X t) (ht : 0 < t) : ProbDist X where
  pmf x := ((c.val x).val : ℝ) / t
  nonneg _ := by positivity
  sum_one := by
    rw [← Finset.sum_div, ← Nat.cast_sum, c.property, div_self (by positivity)]

/-- Round down away from `x₀` and assign the leftover counts to `x₀`. -/
noncomputable def simplexRound {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (p : ProbDist X) (t : ℕ) : SimplexCounts X t := by
  let u := Finset.univ.erase x₀
  let f := fun x => ⌊p.pmf x * (t : ℝ)⌋₊
  have hsum : ∑ x ∈ u, f x ≤ t := by
    have hreal : (∑ x ∈ u, (f x : ℝ)) ≤ (t : ℝ) := by
      calc
        _ ≤ ∑ x ∈ u, p.pmf x * (t : ℝ) :=
          Finset.sum_le_sum fun x _ => Nat.floor_le (by positivity [p.nonneg x])
        _ ≤ ∑ x, p.pmf x * (t : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => by positivity [p.nonneg x]
        _ = _ := by rw [← Finset.sum_mul, p.sum_one, one_mul]
    exact_mod_cast hreal
  let g := fun x => if x = x₀ then t - ∑ y ∈ u, f y else f x
  have hg : ∑ x, g x = t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have heq : ∑ x ∈ u, g x = ∑ x ∈ u, f x :=
      Finset.sum_congr rfl fun x hx => by simp [g, Finset.ne_of_mem_erase hx]
    change g x₀ + ∑ x ∈ u, g x = t
    rw [heq]
    simpa [g] using Nat.sub_add_cancel hsum
  refine ⟨fun x => ⟨g x, ?_⟩, hg⟩
  have hx : g x ≤ ∑ y, g y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  omega

instance {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (t : ℕ) :
    Nonempty (SimplexCounts X t) :=
  ⟨simplexRound (Classical.arbitrary X) ProbDist.uniform t⟩

theorem simplexRound_toProbDist_of_ne {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (p : ProbDist X) {t : ℕ} (ht : 0 < t) {x : X} (hx : x ≠ x₀) :
    ((simplexRound x₀ p t).toProbDist ht).pmf x = (⌊p.pmf x * (t : ℝ)⌋₊ : ℝ) / t := by
  simp [SimplexCounts.toProbDist, simplexRound, hx]

/-- The total variation error of the rounding is at most the alphabet size divided by the mesh denominator. -/
theorem simplexRound_tvDistance {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (p : ProbDist X) {t : ℕ} (ht : 0 < t) :
    tvDistance p ((simplexRound x₀ p t).toProbDist ht) ≤ (Fintype.card X : ℝ) / t := by
  let q := (simplexRound x₀ p t).toProbDist ht
  let u := Finset.univ.erase x₀
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hd : ∀ x ∈ u, 0 ≤ p.pmf x - q.pmf x ∧ p.pmf x - q.pmf x ≤ 1 / (t : ℝ) := by
    intro x hx
    rw [show q.pmf x = (⌊p.pmf x * (t : ℝ)⌋₊ : ℝ) / t from
      simplexRound_toProbDist_of_ne x₀ p ht (Finset.ne_of_mem_erase hx)]
    constructor
    · rw [sub_nonneg, div_le_iff₀ ht']
      exact Nat.floor_le (mul_nonneg (p.nonneg x) ht'.le)
    · rw [sub_div' ht'.ne', div_le_div_iff_of_pos_right ht']
      linarith [Nat.lt_floor_add_one (p.pmf x * (t : ℝ))]
  have hs : ∑ x ∈ u, (p.pmf x - q.pmf x) = q.pmf x₀ - p.pmf x₀ := by
    have hsum : ∑ x, (p.pmf x - q.pmf x) = 0 := by
      rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at hsum
    change p.pmf x₀ - q.pmf x₀ + ∑ x ∈ u, (p.pmf x - q.pmf x) = 0 at hsum
    linarith
  have ha : |p.pmf x₀ - q.pmf x₀| = ∑ x ∈ u, (p.pmf x - q.pmf x) := by
    have hnonneg := Finset.sum_nonneg fun x hx => (hd x hx).1
    rw [abs_of_nonpos (by linarith), hs]
    ring
  calc
    tvDistance p q = ∑ x ∈ u, (p.pmf x - q.pmf x) := by
      unfold tvDistance
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), ha,
        Finset.sum_congr rfl (fun x hx => abs_of_nonneg ((hd x hx).1))]
      ring
    _ ≤ ∑ _x : X, 1 / (t : ℝ) := by
      calc
        _ ≤ ∑ _x ∈ u, 1 / (t : ℝ) := Finset.sum_le_sum fun x hx => (hd x hx).2
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = _ := by simp [div_eq_mul_inv]

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.simplexRound_tvDistance] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Non-standard axiom {ax} in {name}"
