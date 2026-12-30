import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Partition

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Finset Known

variable {q n : ℕ} {C : Finset (Word q n)}

def F (C : Finset (Word q n)) (z : Word q n) (S : Finset (Fin n)) : ℤ :=
  ∑ y ∈ C, K S z y

theorem Perfect.annihilate (h : Perfect C) (z : Word q n) {S : Finset (Fin n)}
    (hs : S.Nonempty) : L q n S.card * F C z S = 0 := by
  unfold F
  rw [mul_sum]
  simp_rw [← ball_sum]
  rw [← mul_sum, h.sum, K_sum hs, mul_zero]

theorem F_expand (z : Word q n) :
    ∑ S, F C z S = ∑ y ∈ C, (if hammingDistVec y z = 0 then (q:ℤ)^n else 0) := by
  unfold F
  rw [sum_comm]
  simp_rw [K_expand, Bridge.hammingDistVec_eq_zero, @eq_comm _ z]

theorem F_adjacency (z : Word q n) :
    ∑ S, A q n S.card * F C z S =
      ∑ y ∈ C, (if hammingDistVec y z = 1 then (q:ℤ)^n else 0) := by
  unfold F
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [← adjacency]
  rw [sum_comm]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · by_cases hd : hammingDistVec y z = 1 <;> simp [hd, K_expand]
  · intro w _ hw
    by_cases hd : hammingDistVec y w = 1 <;> simp [hd, K_expand, Ne.symm hw]

theorem Perfect.at_shell (h : Perfect C) {x z : Word q n} (hx : x ∈ C)
    (hz : hammingDistVec x z ≤ 2) {r : ℕ} (hr : r ≤ 2) :
    ∑ y ∈ C, (if hammingDistVec y z = r then (q:ℤ)^n else 0) =
      if hammingDistVec x z = r then (q:ℤ)^n else 0 := by
  rw [sum_eq_single_of_mem x hx]
  intro y hy hne
  exact ite_eq_right fun he => hne ((h z).unique ⟨hy, he.le.trans hr⟩ ⟨hx,hz⟩)

open Lean in
run_cmd do
  for n in #[``F, ``Perfect.annihilate, ``F_expand, ``F_adjacency, ``Perfect.at_shell] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
