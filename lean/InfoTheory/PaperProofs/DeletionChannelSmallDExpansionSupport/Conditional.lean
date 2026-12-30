import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Entropy

/-! Finite-past entropy comparison, retaining the exponential bad-event
penalty uniformly in the length of the past. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {m n : ℕ}

def probN (X : StationaryLaw) {n : ℕ} (x : Word n) := X.prob (List.ofFn x)
def joint (X : StationaryLaw) (x : Word m) (y : Word n) :=
  X.prob (List.ofFn x ++ List.ofFn y)
def score (q : Word m → Word n → ℝ) :=
  ∑ x, ∑ y, X.joint x y * log (q x y)
def badMass (n : ℕ) := ∑ x ∈ badWords n, X.probN x

theorem joint_row (x : Word m) : ∑ y : Word n, X.joint x y = X.probN x :=
  X.marginal_right n _

theorem joint_col (y : Word n) : ∑ x : Word m, X.joint x y = X.probN y :=
  X.marginal_left m _

theorem entropy_split (m n : ℕ) :
    X.H (m+n) = ∑ x : Word m, ∑ y : Word n, -(X.joint x y * log (X.joint x y)) :=
  sum_join (fun w => -(X.prob w * log (X.prob w))) m n

theorem markov_entropy (q : Word m → Word n → ℝ)
    (hq : ∀ x y, 0 < q x y) (he : ∀ x y, X.joint x y = X.probN x * q x y) :
    X.H (m+n) = X.H m - X.score q := by
  have ha (x y) : -(X.joint x y * log (X.joint x y)) =
      -(X.joint x y * log (X.probN x)) - X.joint x y * log (q x y) := by
    rw [he]
    by_cases h : X.probN x = 0
    · simp [h]
    rw [log_mul h (hq x y).ne']
    ring
  rw [entropy_split, score]
  simp_rw [ha, sum_sub_distrib, sum_neg_distrib, ← sum_mul, joint_row]
  simp [H,probN,sum_neg_distrib]

theorem entropy_penalty (q : Word m → Word n → ℝ) (hn : 4 ≤ n)
    (hq : ∀ x y, 0 < q x y) (hu : ∀ x y, q x y ≤ 2 / 2^n)
    (hs : ∀ x, ∑ y, q x y = 1) :
    X.H (m+n) ≤ X.H m - X.score q - (n:ℝ)/8 * X.badMass n + exp (-(n:ℝ)/8) := by
  let z := fun y => if y ∈ badWords n then (n:ℝ)/8 else 0
  have hz (x) : ∑ y, exp (z y) * q x y ≤ 1 + exp (-(n:ℝ)/8) := by
    calc
      _ ≤ ∑ y, (q x y + if y ∈ badWords n then exp ((n:ℝ)/8) * q x y else 0) := by
        apply sum_le_sum
        intro y _
        unfold z
        split
        · exact le_add_of_nonneg_left (hq _ _).le
        · simp
      _ = 1 + exp ((n:ℝ)/8) * (∑ y ∈ badWords n, q x y) := by
        rw [sum_add_distrib, hs, ← sum_filter, mul_sum]
        simp
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (bad_reference (q x) hn (hu x))
          (exp_pos ((n:ℝ)/8)).le
        rw [← exp_add, show (n:ℝ)/8 + -n/4 = -(n:ℝ)/8 by ring] at hh
        exact add_le_add le_rfl hh
  have hrow (x) :
      (∑ y : Word n, -(X.joint x y * log (X.joint x y))) ≤
        -(X.probN x * log (X.probN x)) - (∑ y, X.joint x y * log (q x y)) -
          (∑ y, z y * X.joint x y) + X.probN x * exp (-(n:ℝ)/8) := by
    have hp : 0 ≤ X.probN x := X.nonneg _
    have ha (y) := atom_bound (show 0 ≤ X.joint x y from X.nonneg _) hp (hq x y).le
      (fun h => ⟨h.trans_le ((single_le_sum (f := X.joint x) (fun _ _ => X.nonneg _)
        (mem_univ y)).trans_eq (X.joint_row x)), hq x y⟩) (z y)
    refine (sum_le_sum fun y _ => ha y).trans ?_
    simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← sum_mul,
      joint_row, mul_left_comm _ (X.probN x), ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hz x) hp]
  have hz' : (∑ x : Word m, ∑ y, z y * X.joint x y) = (n:ℝ)/8 * X.badMass n := by
    rw [sum_comm]
    simp_rw [← mul_sum, joint_col]
    simp [z, badMass, ite_mul, ← sum_filter, mul_sum]
  rw [entropy_split]
  refine (sum_le_sum fun x _ => hrow x).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hz', ← sum_mul,
    show (∑ x : Word m, X.probN x) = 1 from X.total m, one_mul]
  exact le_rfl

open Lean in
run_cmd do
  for nm in #[``joint_row, ``joint_col, ``entropy_split, ``markov_entropy, ``entropy_penalty] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
