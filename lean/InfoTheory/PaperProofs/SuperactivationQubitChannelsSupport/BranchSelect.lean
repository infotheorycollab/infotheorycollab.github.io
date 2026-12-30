import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchJoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {X B E D Y C F R J : Type} [Fintype X] [Fintype B] [Fintype E] [Fintype D]
  [Fintype Y] [Fintype C] [Fintype F] [Fintype R] [Fintype J]
  [DecidableEq X] [DecidableEq B] [DecidableEq E] [DecidableEq D] [DecidableEq Y]
  [DecidableEq C] [DecidableEq F] [DecidableEq R]
variable (P : Chan X B D) (N : Chan X B E) (K : J → Op X) (W : J → Op B)

lemma Chan.ic_smul {ρ : Op X} (h : IsState ρ) {p : ℝ} (hp : 0 ≤ p) :
    N.ic ((p:ℂ) • ρ) = p * N.ic ρ := by
  have ho : N.out ((p:ℂ) • ρ) = (p:ℂ) • N.out ρ := by
    ext i j; simp [Chan.out,trR,Matrix.smul_mul,Matrix.mul_smul,Finset.mul_sum]
  have he : N.env ((p:ℂ) • ρ) = (p:ℂ) • N.env ρ := by
    ext i j; simp [Chan.env,trL,Matrix.smul_mul,Matrix.mul_smul,Finset.mul_sum]
  rw [Chan.ic,ho,he,S_smul (N.out_state h).1 hp,S_smul (N.env_state h).1 hp,
    (N.out_state h).2,(N.env_state h).2,Chan.ic]
  ring

lemma scale_state {σ : Op X} (h : σ.PosSemidef) (hσ : σ ≠ 0) :
    ∃ ρ : Op X, IsState ρ ∧ ρ.rank = σ.rank ∧ σ.trace.re > 0 ∧ σ = (σ.trace.re:ℂ) • ρ := by
  have ht : σ.trace = (σ.trace.re:ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
  have hp : σ.trace.re > 0 := by
    refine lt_of_le_of_ne (Complex.nonneg_iff.mp h.trace_nonneg).1 ?_
    intro e
    exact hσ (h.trace_eq_zero_iff.mp (by rw [ht,← e]; simp))
  have hn : (σ.trace.re:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨(σ.trace.re:ℂ)⁻¹ • σ,⟨h.smul (by rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hp.le)),?_⟩,?_,hp,?_⟩
  · rw [Matrix.trace_smul,smul_eq_mul,← ht]; exact inv_mul_cancel₀ (mt h.trace_eq_zero_iff.mp hσ)
  · exact rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero hn))
  rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

lemma select_some (σ : J → Op X) (r : ℕ → Prop) (α : ℝ) (hp : ∀ i, (σ i).PosSemidef)
    (ht : ∑ i, (σ i).trace.re = 1) (hr : ∀ i, r (σ i).rank)
    (he : α ≤ ∑ i, N.ic (σ i)) :
    ∃ τ : Op X, IsState τ ∧ r τ.rank ∧ α ≤ N.ic τ := by
  by_contra! h
  have hs (i : J) (hi : σ i ≠ 0) : N.ic (σ i) < (σ i).trace.re * α := by
    obtain ⟨ρ,hρ,hk,hp',hσ⟩ := scale_state (hp i) hi
    have hx : N.ic (σ i) = (σ i).trace.re * N.ic ρ := by
      conv_lhs => rw [hσ,N.ic_smul hρ hp'.le]
    rw [hx]
    exact mul_lt_mul_of_pos_left (h ρ hρ (hk.symm ▸ hr i)) hp'
  have ht' : ∃ i, σ i ≠ 0 := by
    by_contra! hh
    simp [hh] at ht
  obtain ⟨i,hi⟩ := ht'
  have hlt : ∑ j, N.ic (σ j) < ∑ j, (σ j).trace.re * α := by
    apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ i,hs i hi⟩
    intro j _
    by_cases hj : σ j = 0
    · have ho : N.out 0 = 0 := by ext; simp [Chan.out,trR]
      have he' : N.env 0 = 0 := by ext; simp [Chan.env,trL]
      simp [hj,Chan.ic,ho,he',S_zero]
    exact (hs j hj).le
  rw [← Finset.sum_mul,ht,one_mul] at hlt
  exact he.not_gt hlt


open Lean in
run_cmd do
  for n in #[``Chan.ic_smul, ``scale_state, ``select_some] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
