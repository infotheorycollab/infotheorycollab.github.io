import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterTwirl

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical


def bellColumn (i : Fin 4) : Matrix (Qb × Qb) Unit ℂ :=
  Matrix.of fun x _ => σ i x.2 x.1

def bell (i : Fin 4) : Joint :=
  (2:ℂ)⁻¹ • (bellColumn i * (bellColumn i)ᴴ)

lemma bell_apply (i : Fin 4) (x y : Qb × Qb) :
    bell i x y = (2:ℂ)⁻¹ * (σ i x.2 x.1 * conj (σ i y.2 y.1)) := by
  simp [bell,bellColumn,Matrix.mul_apply,Complex.star_def]

lemma bell_trace (i : Fin 4) : (bell i).trace = 1 := by
  fin_cases i <;>
    simp [Matrix.trace,bell_apply,Fintype.sum_prod_type,Fin.sum_univ_two,σ,
      pauliI,pauliX,pauliY,pauliZ,Matrix.one_apply] <;> ring

lemma bell_weight {X : Joint} (hx : X.PosSemidef) (i : Fin 4) :
    0 ≤ (bell i * X).trace := by
  rw [bell,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_cycle,trace_mul_cycle]
  exact mul_nonneg (inv_nonneg.mpr (by norm_num))
    (hx.conjTranspose_mul_mul_same (bellColumn i)).trace_nonneg

set_option maxHeartbeats 3200000 in
/-- Direct expansion in the four normalized Bell projectors. -/
lemma dephase_bell (X : Joint) :
    dephase X = ∑ i, (bell i * X).trace • bell i := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [dephase,loc,sandwich,Fin.sum_univ_four,Matrix.trace,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,bell_apply,conjTranspose_kronecker,
      sigma_star,σ,pauliI,pauliX,pauliY,pauliZ,Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma pauli_choi (p : Fin 4 → ℝ) (hp : Weights p) :
    (Pauli p hp).choi = ∑ i, (p i:ℂ) • bell i := by
  ext x y
  simp only [Chan.choi,Pauli,Matrix.of_apply,map_mul,Complex.conj_ofReal,
    Fintype.card_fin,Nat.cast_ofNat,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    bell_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (hp.1 i)]
  ring

theorem is_pauli {X : Joint} (hx : X.PosSemidef) (ht : (dephase X).trace = 1) :
    ∃ p : Fin 4 → ℝ, ∃ hp : Weights p, (Pauli p hp).choi = dephase X := by
  let p (i : Fin 4) : ℝ := (bell i * X).trace.re
  have eq (i : Fin 4) : (p i:ℂ) = (bell i * X).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (bell_weight hx i)).2
  have hp : Weights p := by
    refine ⟨fun i => (Complex.nonneg_iff.mp (bell_weight hx i)).1,?_⟩
    rw [dephase_bell,trace_sum] at ht
    simp only [trace_smul,bell_trace,smul_eq_mul,mul_one] at ht
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simp_rw [eq]
    exact ht
  refine ⟨p,hp,?_⟩
  rw [pauli_choi,dephase_bell]
  simp_rw [eq]

open Lean in
run_cmd do
  for n in #[``bell_apply, ``bell_trace, ``bell_weight, ``dephase_bell, ``pauli_choi, ``is_pauli] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
