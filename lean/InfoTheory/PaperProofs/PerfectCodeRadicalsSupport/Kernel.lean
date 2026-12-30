import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.ShellCoefficients

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Set Filter Topology
open scoped Classical BigOperators



open Finset

abbrev Word (q n : ℕ) := Fin n → Fin q
variable {q n : ℕ}

def entry (z w : Fin q) : ℤ := (if z = w then (q:ℤ) else (0:ℤ)) - 1

def atom (S : Finset (Fin n)) (z : Word q n) (i : Fin n) (x : Fin q) : ℤ :=
  if i ∈ S then entry (z i) x else 1

def K (S : Finset (Fin n)) (z w : Word q n) : ℤ :=
  ∏ i, atom S z i (w i)

theorem atom_sum (S : Finset (Fin n)) (z : Word q n) (i : Fin n) :
    ∑ x, atom S z i x = if i ∈ S then 0 else (q:ℤ) := by
  by_cases h : i ∈ S <;> simp [atom, entry, h, sum_sub_distrib]

theorem K_sum {S : Finset (Fin n)} (hS : S.Nonempty) (z : Word q n) :
    ∑ w, K S z w = 0 := by
  unfold K
  rw [← Fintype.prod_sum (atom S z)]
  obtain ⟨i, hi⟩ := hS
  exact prod_eq_zero (mem_univ i) (by rw [atom_sum, ite_eq_left hi])

theorem K_symm (S : Finset (Fin n)) (z w : Word q n) :
    K S z w = K S w z := by
  unfold K
  exact prod_congr rfl fun _ _ => by simp [atom, entry, eq_comm]

theorem K_expand (z w : Word q n) :
    ∑ S, K S z w = if z = w then (q:ℤ)^n else 0 := by
  have h (S : Finset (Fin n)) : K S z w = ∏ i ∈ S, entry (z i) (w i) := by
    simp [K, atom]
  simp_rw [h]
  rw [← Finset.powerset_univ, ← prod_one_add]
  by_cases he : z = w
  · subst w
    simp [entry]
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (by simp [entry, hi])

open Lean in
run_cmd do
  for n in #[``entry, ``atom, ``K, ``atom_sum, ``K_sum, ``K_symm, ``K_expand] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
