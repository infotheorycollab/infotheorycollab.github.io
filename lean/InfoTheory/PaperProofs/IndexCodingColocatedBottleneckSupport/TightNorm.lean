import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Tightening
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {n : ℕ}

def additiveRank (c : Fin n → ℝ) : EntVec n := fun A => ∑ i ∈ A, c i

theorem kill_modular (c : Fin n → ℝ) : tighten n (additiveRank c) = 0 := by
  have he (i : Fin n) :
      additiveRank c univ - additiveRank c (univ.erase i) = c i := by
    unfold additiveRank
    linarith only [sum_erase_add univ c (mem_univ i)]
  funext A
  rw [tighten_apply]
  simp_rw [he]
  exact sub_self _

/-- Sharp norm on vectors with empty coordinate fixed at zero. -/
theorem sharp_unit (hn : 2 ≤ n) : IsGreatest
    {z : ℝ | ∃ v : EntVec n, v ∅ = 0 ∧ ‖v‖ ≤ 1 ∧ ‖tighten n v‖ = z}
    ((2:ℝ)*n-1) := by
  have hu (v : EntVec n) (hv : ‖v‖ ≤ 1) : ‖tighten n v‖ ≤ (2:ℝ)*n-1 := by
    simpa only [tighteningOp_norm_eq hn,mul_one] using (tighten n).le_opNorm_of_le hv
  refine ⟨?_,?_⟩
  · let v : EntVec n := fun A => if A = ∅ then 0 else if A = univ then -1 else 1
    have hv : ‖v‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro A
      unfold v
      split_ifs <;> norm_num
    have hne : (univ : Finset (Fin n)) ≠ ∅ := by
      intro e
      have h := congrArg card e
      simp at h
      omega
    have he (i : Fin n) : v (univ.erase i) = 1 := by
      have hm := card_erase_add_one (mem_univ i)
      rw [card_univ,Fintype.card_fin] at hm
      have h₀ : univ.erase i ≠ ∅ := by intro e; rw [e,card_empty] at hm; omega
      have h₁ : univ.erase i ≠ univ := by
        intro e
        rw [e,card_univ,Fintype.card_fin] at hm
        omega
      simp [v,h₀,h₁]
    have ht : tighten n v univ = (2:ℝ)*n-1 := by
      rw [tighten_row]
      simp_rw [he]
      simp [v,hne]
      <;> ring
    refine ⟨v,by simp [v],hv,le_antisymm (hu v hv) ?_⟩
    have h := row_bound (tighten n v) univ
    rw [ht] at h
    exact (le_abs_self _).trans h
  rintro _ ⟨v,_,hv,rfl⟩
  exact hu v hv

open Lean in
run_cmd do
  for n in #[``additiveRank, ``kill_modular, ``sharp_unit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
