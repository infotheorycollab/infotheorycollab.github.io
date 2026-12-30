import Mathlib

/-!
# Semialgebraic sets and the one cited theorem

Mathlib has no semialgebraic sets, so they are defined here in the standard way: the smallest
Boolean algebra of subsets of `ℝ^ι` containing every set `{x | 0 < p x}`, `p` a real polynomial.
(Sets `{p = 0}` are included, since `p = 0` means that neither `p` nor `-p` is positive.)

The only result that is assumed, and not proved, in this development is the Tarski--Seidenberg
projection theorem, stated below for arbitrary semialgebraic sets.
-/

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

/-- Semialgebraic subsets of `ℝ^ι`. -/
inductive IsSemialgebraic {ι : Type} : Set (ι → ℝ) → Prop
  | pos (p : MvPolynomial ι ℝ) : IsSemialgebraic {x | 0 < MvPolynomial.eval x p}
  | compl {S : Set (ι → ℝ)} : IsSemialgebraic S → IsSemialgebraic Sᶜ
  | inter {S S' : Set (ι → ℝ)} : IsSemialgebraic S → IsSemialgebraic S' → IsSemialgebraic (S ∩ S')

/-- **Tarski--Seidenberg theorem** (cited, not proved). The projection `ℝ^{k+1} → ℝ^k` onto the
first `k` coordinates maps semialgebraic sets to semialgebraic sets.

Source: J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
Theorem 2.2.1. -/
def TarskiSeidenberg : Prop :=
  ∀ (k : ℕ) (S : Set (Fin (k + 1) → ℝ)), IsSemialgebraic S →
    IsSemialgebraic {x : Fin k → ℝ | ∃ t : ℝ, (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ S}

theorem IsSemialgebraic.union {ι : Type} {S S' : Set (ι → ℝ)} (h : IsSemialgebraic S)
    (h' : IsSemialgebraic S') : IsSemialgebraic (S ∪ S') := by
  have := (h.compl.inter h'.compl).compl
  rwa [Set.compl_inter, compl_compl, compl_compl] at this

theorem isSemialgebraic_zero {ι : Type} (p : MvPolynomial ι ℝ) :
    IsSemialgebraic {x : ι → ℝ | MvPolynomial.eval x p = 0} := by
  have := (IsSemialgebraic.pos p).compl.inter (IsSemialgebraic.pos (-p)).compl
  convert this using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, map_neg, not_lt]
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩; linarith

theorem isSemialgebraic_univ {ι : Type} : IsSemialgebraic (Set.univ : Set (ι → ℝ)) := by
  simpa using isSemialgebraic_zero (0 : MvPolynomial ι ℝ)

theorem isSemialgebraic_empty {ι : Type} : IsSemialgebraic (∅ : Set (ι → ℝ)) := by
  simpa using (isSemialgebraic_univ (ι := ι)).compl

/-- The case `k = 0` of the cited theorem, proved: a small check that the statement is right. -/
theorem tarskiSeidenberg_zero (S : Set (Fin 1 → ℝ)) :
    IsSemialgebraic {x : Fin 0 → ℝ | ∃ t : ℝ, (Fin.snoc x t : Fin 1 → ℝ) ∈ S} := by
  by_cases h : ∃ t : ℝ, (Fin.snoc (default : Fin 0 → ℝ) t : Fin 1 → ℝ) ∈ S
  · convert isSemialgebraic_univ (ι := Fin 0) using 1
    ext x; rw [Subsingleton.elim x default]; simpa using h
  · convert isSemialgebraic_empty (ι := Fin 0) using 1
    ext x; rw [Subsingleton.elim x default]; simpa using h

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
