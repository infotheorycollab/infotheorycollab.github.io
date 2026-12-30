import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Flip

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Finset

variable {q n : ℕ}

def A (q n r : ℕ) : ℤ := (n:ℤ)*(q-1:ℤ) - (q:ℤ)*r

def L (q n r : ℕ) : ℤ :=
  A q n r ^ 2 + (4-(q:ℤ))*A q n r + 2 - (n:ℤ)*(q-1:ℤ)

theorem eig_sum (q : ℕ) (S : Finset (Fin n)) :
    ∑ i, eig q S i = A q n S.card := by
  have e (i : Fin n) : eig q S i = (q:ℤ)-1 - (if i ∈ S then (q:ℤ) else 0) := by
    by_cases h : i ∈ S <;> simp [eig, h]
  simp [e, sum_sub_distrib, A, mul_comm, mul_sub]

theorem eig_squares (q : ℕ) (S : Finset (Fin n)) :
    ∑ i, eig q S i ^ 2 = ((q:ℤ)-2)*A q n S.card + (n:ℤ)*(q-1:ℤ) := by
  have e (i : Fin n) : eig q S i ^ 2 = ((q:ℤ)-2)*eig q S i + (q-1:ℤ) := by
    by_cases h : i ∈ S <;> simp [eig, h] <;> ring
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, eig_sum]
  simp [mul_sub]

theorem shell_sum (S : Finset (Fin n)) (z y : Word q n) (r : ℕ) :
    ∑ w, (if hammingDistVec y w = r then K S z w else 0) =
      coeff (eig q S) univ r * K S z y := by
  unfold coeff
  rw [sum_mul]
  simp_rw [← flip_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_ite_eq]
  simp [changes, hammingDistVec]

theorem adjacency (S : Finset (Fin n)) (z y : Word q n) :
    ∑ w, (if hammingDistVec y w = 1 then K S z w else 0) =
      A q n S.card * K S z y := by
  rw [shell_sum, coeff_one, eig_sum]

theorem ball_sum (S : Finset (Fin n)) (z y : Word q n) :
    2 * ∑ w, (if hammingDistVec y w ≤ 2 then K S z w else 0) =
      L q n S.card * K S z y := by
  have e (m : ℕ) (v : ℤ) : (if m ≤ 2 then v else 0) =
      (if m = 0 then v else 0) + (if m = 1 then v else 0) +
        (if m = 2 then v else 0) := by
    split_ifs <;> omega
  simp_rw [e, sum_add_distrib, shell_sum]
  have h : coeff (eig q S) univ 0 = 1 := by simp [coeff]
  rw [h, coeff_one, eig_sum]
  have h' := coeff_two (eig q S) univ
  rw [eig_sum, eig_squares] at h'
  unfold L
  linear_combination K S z y * h'

open Lean in
run_cmd do
  for n in #[``A, ``L, ``eig_sum, ``eig_squares, ``shell_sum, ``adjacency, ``ball_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
