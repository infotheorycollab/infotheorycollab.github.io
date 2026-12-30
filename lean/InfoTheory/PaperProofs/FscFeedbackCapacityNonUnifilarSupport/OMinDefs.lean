import Mathlib

/-!
# O-minimal expansions of the ordered additive group of the reals
-/

open FirstOrder Set

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- A finite union of points and open intervals, possibly unbounded. -/
def IsFinUnion (s : Set ℝ) : Prop :=
  ∃ (P : Finset ℝ) (I : Finset (EReal × EReal)),
    s = (P : Set ℝ) ∪ ⋃ p ∈ I, {x : ℝ | p.1 < (x : EReal) ∧ (x : EReal) < p.2}

/-- A structure on `ℝ` is o-minimal when every subset of `ℝ` definable with real parameters is a
finite union of points and open intervals. -/
def OMinimal (L : Language) [L.Structure ℝ] : Prop :=
  ∀ s : Set ℝ, (univ : Set ℝ).Definable₁ L s → IsFinUnion s

/-- Addition and order are definable. Every expansion of the ordered real field has this property. -/
structure ExpandsGroup (L : Language) [L.Structure ℝ] : Prop where
  add : (univ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2}
  lt : (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 < v 1}

theorem IsFinUnion.finite_of_countable {s : Set ℝ} (h : IsFinUnion s) (hc : s.Countable) :
    s.Finite := by
  obtain ⟨P, I, rfl⟩ := h
  have hempty : ∀ p ∈ I, {x : ℝ | p.1 < (x : EReal) ∧ (x : EReal) < p.2} = ∅ := by
    intro p hp
    by_contra hne
    have hopen : IsOpen {x : ℝ | p.1 < (x : EReal) ∧ (x : EReal) < p.2} :=
      (isOpen_lt continuous_const continuous_coe_real_ereal).inter
        (isOpen_lt continuous_coe_real_ereal continuous_const)
    obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℝ).inter_open_nonempty _ hopen
      (Set.nonempty_iff_ne_empty.2 hne)
    exact hx2 (Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, hx1⟩))
  refine P.finite_toSet.subset ?_
  rintro x (hx | hx)
  · exact hx
  · obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 hx
    rw [hempty p hp] at hx; exact hx.elim

/-! ### The ordered exponential field -/

/-- Function symbols of the exponential field. -/
inductive ExpFunc : ℕ → Type
  | zero : ExpFunc 0
  | one : ExpFunc 0
  | neg : ExpFunc 1
  | exp : ExpFunc 1
  | add : ExpFunc 2
  | mul : ExpFunc 2

/-- The order symbol. -/
inductive ExpRel : ℕ → Type
  | lt : ExpRel 2

/-- The language of the ordered exponential field. -/
def Lexp : Language := ⟨ExpFunc, ExpRel⟩

/-- The real exponential field. -/
noncomputable instance realExp : Lexp.Structure ℝ where
  funMap {_} f v := match f with
    | .zero => 0
    | .one => 1
    | .neg => -(v 0)
    | .exp => Real.exp (v 0)
    | .add => v 0 + v 1
    | .mul => v 0 * v 1
  RelMap {_} r v := match r with
    | .lt => v 0 < v 1

theorem realExp_expands : ExpandsGroup Lexp where
  add := by
    refine Set.Definable.mono ?_ (Set.empty_subset _)
    rw [Set.empty_definable_iff]
    refine ⟨Language.Term.equal (Language.Functions.apply₂ (L := Lexp) ExpFunc.add
      (Language.Term.var 0) (Language.Term.var 1)) (Language.Term.var 2), ?_⟩
    ext v
    change v 0 + v 1 = v 2 ↔ Language.Formula.Realize _ v
    refine Iff.trans ?_ Language.Formula.realize_equal.symm
    exact Iff.rfl
  lt := by
    refine Set.Definable.mono ?_ (Set.empty_subset _)
    rw [Set.empty_definable_iff]
    refine ⟨Language.Relations.formula₂ (L := Lexp) ExpRel.lt
      (Language.Term.var 0) (Language.Term.var 1), ?_⟩
    ext v
    change v 0 < v 1 ↔ Language.Formula.Realize _ v
    refine Iff.trans ?_ Language.Formula.realize_rel₂.symm
    exact Iff.rfl

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
