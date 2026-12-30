import InfoTheory.Core
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Hull
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
abbrev EntVec (n : ℕ) := Finset (Fin n) → ℝ
variable {n : ℕ}

def tightenLinear (n : ℕ) : EntVec n →ₗ[ℝ] EntVec n where
  toFun v A := v A - ∑ i ∈ A, (v univ - v (univ.erase i))
  map_add' v w := by
    funext A
    simp only [Pi.add_apply,add_sub_add_comm (v univ) (w univ),sum_add_distrib]
    ring
  map_smul' a v := by
    funext A
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_sum]

def tighten (n : ℕ) : EntVec n →L[ℝ] EntVec n := (tightenLinear n).toContinuousLinearMap

lemma tighten_apply (v : EntVec n) (A : Finset (Fin n)) :
    tighten n v A = v A - ∑ i ∈ A, (v univ - v (univ.erase i)) := rfl

lemma tighten_row (v : EntVec n) (A : Finset (Fin n)) :
    tighten n v A = (v A - A.card*v univ) + ∑ i ∈ A, v (univ.erase i) := by
  rw [tighten_apply,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma row_bound (v : EntVec n) (A : Finset (Fin n)) :
    |v A| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mp le_rfl A

theorem tighten_bound (hn : 2 ≤ n) (v : EntVec n) : ‖tighten n v‖ ≤ ((2:ℝ)*n-1)*‖v‖ := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ (2:ℝ)*n-1 := by linarith
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hn0 (norm_nonneg v))).mpr
  intro A
  rw [Real.norm_eq_abs,tighten_row]
  have hs : |∑ i ∈ A, v (univ.erase i)| ≤ A.card*‖v‖ := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa using (sum_le_sum (s:=A) fun i _ => row_bound v (univ.erase i))
  refine (abs_add_le ..).trans ((add_le_add le_rfl hs).trans ?_)
  by_cases he : A = univ
  · subst A
    rw [card_univ,Fintype.card_fin,show v univ - n*v univ = -((n:ℝ)-1)*v univ by ring,
      abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-1)]
    linarith only [mul_le_mul_of_nonneg_left (row_bound v univ)
      (show 0 ≤ (n:ℝ)-1 by linarith)]
  · have hc : (A.card:ℝ)+1 ≤ n := by
      have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A,he⟩)
      rw [card_univ,Fintype.card_fin] at h
      exact_mod_cast Nat.succ_le_of_lt h
    have h := abs_sub (v A) (A.card*v univ)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) A.card)] at h
    linarith only [h,row_bound v A,mul_le_mul_of_nonneg_left (row_bound v univ)
      (Nat.cast_nonneg A.card),mul_le_mul_of_nonneg_right hc (norm_nonneg v)]

theorem tighteningOp_norm_eq (hn : 2 ≤ n) : ‖tighten n‖ = (2:ℝ)*n-1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  apply le_antisymm ((tighten n).opNorm_le_bound (by linarith) (tighten_bound hn))
  let v : EntVec n := fun A => if A = univ then -1 else 1
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro A
    unfold v
    split <;> norm_num
  have he (i : Fin n) : v (univ.erase i) = 1 := by
    have h : univ.erase i ≠ (univ : Finset (Fin n)) := by
      intro e
      exact notMem_erase i univ (e.symm ▸ mem_univ i)
    simp [v,h]
  have ht : tighten n v univ = (2:ℝ)*n-1 := by
    rw [tighten_row]
    simp_rw [he]
    simp [v]
    <;> ring
  have h := (row_bound (tighten n v) univ).trans ((tighten n).le_opNorm_of_le hv)
  rw [ht,mul_one] at h
  exact (le_abs_self _).trans h

open Lean in
run_cmd do
  for n in #[``tightenLinear, ``tighten, ``tighten_apply, ``tighten_row, ``row_bound, ``tighten_bound, ``tighteningOp_norm_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
