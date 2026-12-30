import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Kernel

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Finset

variable {q n : ℕ}

def eig (q : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ S then -1 else (q:ℤ) - 1

def localSum (S T : Finset (Fin n)) (z y : Word q n) (i : Fin n) (x : Fin q) : ℤ :=
  if (i ∈ T ↔ y i ≠ x) then atom S z i x else 0

theorem localSum_factor (S T : Finset (Fin n)) (z y : Word q n) (i : Fin n) :
    ∑ x, localSum S T z y i x =
      (if i ∈ T then eig q S i else 1) * atom S z i (y i) := by
  by_cases h : i ∈ T
  · have e (x : Fin q) : localSum S T z y i x =
        atom S z i x - (if y i = x then atom S z i x else 0) := by
      by_cases he : y i = x <;> simp [localSum, h, he]
    simp_rw [e]
    rw [sum_sub_distrib, sum_ite_eq, atom_sum]
    by_cases h' : i ∈ S <;> simp [h', h, eig, atom]
  · simp [localSum, h]

def changes (y w : Word q n) := univ.filter (fun i => y i ≠ w i)

theorem localSum_prod (S T : Finset (Fin n)) (z y w : Word q n) :
    ∏ i, localSum S T z y i (w i) =
      if changes y w = T then K S z w else 0 := by
  by_cases h : changes y w = T
  · subst T
    rw [ite_eq_left rfl]
    exact prod_congr rfl fun _ _ => by simp [localSum, changes]
  · rw [ite_eq_right h]
    have aux : ¬ ∀ i, i ∈ T ↔ y i ≠ w i :=
      fun h' => h (Finset.ext fun i => by simp [changes, h' i])
    obtain ⟨i, hi⟩ := not_forall.mp aux
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem flip_sum (S T : Finset (Fin n)) (z y : Word q n) :
    ∑ w, (if changes y w = T then K S z w else 0) =
      (∏ i ∈ T, eig q S i) * K S z y := by
  simp_rw [← localSum_prod, ← Fintype.prod_sum (localSum S T z y), localSum_factor]
  rw [prod_mul_distrib]
  simp [K]

open Lean in
run_cmd do
  for n in #[``eig, ``localSum, ``localSum_factor, ``changes, ``localSum_prod, ``flip_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
