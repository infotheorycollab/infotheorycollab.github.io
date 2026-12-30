import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Protocol

/-! The hidden layers search game of Ganor, Kol and Raz. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

/-- An edge label of the `2^{4k}`-ary tree. -/
abbrev Label (k : ℕ) := Fin (4 * k) → Bool

/-- Alice's input: an even hidden layer `a` and one outgoing edge for every vertex at depth `a`.
A vertex at depth `a` is the sequence of the `a` labels leading to it. -/
abbrev AliceInput (k h : ℕ) :=
  Σ a : {a : Fin h // Even (a : ℕ)}, ((Fin (a.1 : ℕ) → Label k) → Label k)

/-- Bob's input: an odd hidden layer `b` and one outgoing edge for every vertex at depth `b`. -/
abbrev BobInput (k h : ℕ) :=
  Σ b : {b : Fin h // Odd (b : ℕ)}, ((Fin (b.1 : ℕ) → Label k) → Label k)

/-- The leaves are identified with `[n]`, `n = 2^{4kh}`. -/
abbrev Leaf (k h : ℕ) := Fin (2 ^ (4 * k * h))

/-- The root-to-leaf path of a leaf. -/
def leafPath (k h : ℕ) : Leaf k h ≃ (Fin h → Label k) :=
  (Fintype.equivFinOfCardEq (by simp [Label, pow_mul])).symm

/-- The path `p` follows the edge prescribed by Alice's input. -/
def FollowsA {k h : ℕ} (x : AliceInput k h) (p : Fin h → Label k) : Prop :=
  p x.1.1 = x.2 (takeBits p x.1.1 x.1.1.2.le)

/-- The path `p` follows the edge prescribed by Bob's input. -/
def FollowsB {k h : ℕ} (y : BobInput k h) (p : Fin h → Label k) : Prop :=
  p y.1.1 = y.2 (takeBits p y.1.1 y.1.1.2.le)

open Classical in
/-- The leaves consistent with both inputs. -/
def validLeaves (k h : ℕ) (x : AliceInput k h) (y : BobInput k h) : Finset (Leaf k h) :=
  Finset.univ.filter (fun i => FollowsA x (leafPath k h i) ∧ FollowsB y (leafPath k h i))

theorem mem_validLeaves {k h : ℕ} {x : AliceInput k h} {y : BobInput k h} {i : Leaf k h} :
    i ∈ validLeaves k h x y ↔ FollowsA x (leafPath k h i) ∧ FollowsB y (leafPath k h i) := by
  simp [validLeaves]

/-- The walk following the prescribed edges at the hidden layers and `c` elsewhere. -/
def pathNext {k h : ℕ} (x : AliceInput k h) (y : BobInput k h) (c : ℕ → Label k) (t : ℕ)
    (p : Fin t → Label k) : Label k :=
  if ha : t = x.1.1 then x.2 (fun i => p (Fin.cast ha.symm i))
  else if hb : t = y.1.1 then y.2 (fun i => p (Fin.cast hb.symm i))
  else c t

theorem layers_ne {k h : ℕ} (x : AliceInput k h) (y : BobInput k h) :
    (x.1.1 : ℕ) ≠ (y.1.1 : ℕ) := fun e =>
  Nat.not_even_iff_odd.mpr y.1.2 (e ▸ x.1.2)

theorem walk_follows {k h : ℕ} (x : AliceInput k h) (y : BobInput k h) (c : ℕ → Label k) :
    FollowsA x (histRun (pathNext x y c) h) ∧ FollowsB y (histRun (pathNext x y c) h) := by
  constructor
  · unfold FollowsA
    rw [histRun_take]
    have h1 := histRun_apply (pathNext x y c) x.1.1.2
    refine Eq.trans h1 ?_
    unfold pathNext
    rw [dite_eq_left rfl]
    rfl
  · unfold FollowsB
    rw [histRun_take]
    have h1 := histRun_apply (pathNext x y c) y.1.1.2
    refine Eq.trans h1 ?_
    unfold pathNext
    rw [dite_eq_right (layers_ne x y).symm, dite_eq_left rfl]
    rfl

/-- Every input pair has a valid leaf. -/
theorem validLeaves_nonempty (k h : ℕ) (x : AliceInput k h) (y : BobInput k h) :
    (validLeaves k h x y).Nonempty := by
  refine ⟨(leafPath k h).symm (histRun (pathNext x y fun _ _ => false) h), ?_⟩
  rw [mem_validLeaves, Equiv.apply_symm_apply]
  exact walk_follows x y _

/-- The height `h(k) = 2^{cℓ}` with `c = 2^{2^{8k}}` and `ℓ = 2^{4k}` of the hidden layers tree. -/
def hiddenHeight (k : ℕ) : ℕ := 2 ^ (2 ^ 2 ^ (8 * k) * 2 ^ (4 * k))

theorem hiddenHeight_even (k : ℕ) : Even (hiddenHeight k) :=
  (even_two).pow_of_ne_zero (by positivity)

theorem hiddenHeight_ge_two (k : ℕ) : 2 ≤ hiddenHeight k :=
  Nat.le_self_pow (by positivity) 2

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
