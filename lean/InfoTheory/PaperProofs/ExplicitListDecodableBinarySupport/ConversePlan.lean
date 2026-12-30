import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConversePenalty
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseMask
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseAttack
import InfoTheory.Known.Coding

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {m N q s : ℕ} {Ω : Type}

abbrev Row (N q : ℕ) := Fin N → Fin q
abbrev ArrayRows (s N q : ℕ) := Fin s → Row N q
abbrev Hist (s N q : ℕ) := Fin s → Option (Row N q)
abbrev Block (m : ℕ) := Fin m → Fin 2
abbrev Word (N m : ℕ) := Fin N → Block m

def prior (k : ℕ) (x : ArrayRows s N q) : Hist s N q :=
  fun j => if j.val < k then some (x j) else none

lemma prior_eq (k : ℕ) (x y : ArrayRows s N q) :
    prior k x = prior k y ↔ ∀ j : Fin s, j.val < k → x j = y j := by
  constructor
  · intro h j hj
    simpa [prior,hj] using congrFun h j
  · intro h; funext j; by_cases hj : j.val < k <;> simp [prior,hj,h]

lemma prior_step (j : Fin s) (x y : ArrayRows s N q) :
    prior (j.val+1) x = prior (j.val+1) y ↔
      prior j.val x = prior j.val y ∧ x j = y j := by
  rw [prior_eq,prior_eq]
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h j (by omega)⟩
  · rintro ⟨h,he⟩ i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
    · rwa [Fin.ext e]
    exact h i e

def row (X : Ω → ArrayRows s N q) (j : Fin s) (w : Ω) := X w j
def past (X : Ω → ArrayRows s N q) (k : ℕ) (w : Ω) := prior k (X w)
def side {γ : Type} (X : Ω → ArrayRows s N q) (W : Ω → γ) (k : ℕ) :=
  pair (past X k) W

def dist (x y : Word N m) := ∑ i, (hammingDistVec (x i) (y i):ℝ)

/-- Receiver tables have no locality constraint except at the symbol list.
The row-candidate table sees the mask and the true symbols on that mask. -/
structure Plan (s m N q : ℕ) where
  A : ℕ
  L : ℕ
  ell : Fin s → ℕ
  hA : 0 < A
  hL : 0 < L
  hell : ∀ j, 0 < ell j
  menu : Fin s → Fin N → Hist s N q → Fin A → Block m → Finset (Fin q)
  candidates : Fin s → Hist s N q → Fin A → Finset (Fin N) →
    (Fin N → Option (Fin q)) → Finset (Row N q)
  local_cap : ∀ j i u a y, (menu j i u a y).card ≤ ell j
  row_cap : ∀ j u a D x, (candidates j u a D x).card ≤ L

def valid (P : Plan s m N q) (j : Fin s) (x : ArrayRows s N q) (y : Word N m)
    (a : Fin P.A) (D : Finset (Fin N)) :=
  (∀ i ∈ D, x j i ∈ P.menu j i (prior j.val x) a (y i)) ∧
  x j ∈ P.candidates j (prior j.val x) a D (fun i => if i ∈ D then some (x j i) else none)

def covered (P : Plan s m N q) (p : ℝ) (x : ArrayRows s N q) (z : Word N m) :=
  ∀ (j : Fin s) (y : Word N m), dist z y ≤ p*N*m → ∃ a D, valid P j x y a D


open Lean in
run_cmd do
  for n in #[``prior_eq, ``prior_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
