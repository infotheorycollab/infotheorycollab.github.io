import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterBalanced
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterTwirl

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical


def Diagonal (X : Joint) :=
  ∃ z : Fin 4 → ℝ, X = ∑ i, (z i:ℂ) • (σ i ⊗ₖ σ i)

/-- Signed Pauli axes normal form, Horodecki and Horodecki, quant-ph/9607007,
§IV. This is a cited linear-algebra input, used for Hermitian observables. -/
def Axes :=
  ∀ X : Joint, Xᴴ = X → ∀ c : ℂ, trR X = c • (1:Single) → trL X = c • (1:Single) →
    ∃ U V : Single, Uᴴ*U=1 ∧ Vᴴ*V=1 ∧ Diagonal (loc U V X)

set_option maxHeartbeats 900000 in
lemma sigma_sign (i j : Fin 4) :
    σ j * σ i = (if i=0 ∨ j=0 ∨ i=j then (1:ℂ) else -1) • (σ i * σ j) := by
  ext x y
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp [σ,pauliI,pauliX,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

lemma sigma_fix (i j : Fin 4) : loc (σ j) (σ j) (σ i ⊗ₖ σ i) = σ i ⊗ₖ σ i := by
  rw [loc,sandwich,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    sigma_star,sigma_sign,Matrix.smul_mul,Matrix.mul_assoc,sigma_sq,Matrix.mul_one]
  rw [smul_kronecker,kronecker_smul,smul_smul]
  split <;> simp

lemma Diagonal.fix {X : Joint} (h : Diagonal X) (j : Fin 4) : loc (σ j) (σ j) X = X := by
  obtain ⟨z,rfl⟩ := h
  simp only [Fin.sum_univ_four,loc_add,loc_scale,sigma_fix]

lemma ev_transfer (A V : Single) (X Y : Joint) :
    ev X (loc A V Y) = ev (loc Aᴴ Vᴴ X) Y := by
  simp only [ev_def,loc,sandwich,conjTranspose_kronecker,conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]

lemma ev_reverse (A V : Single) (X Y : Joint) :
    ev (loc A V X) Y = ev X (loc Aᴴ Vᴴ Y) := by
  rw [ev_transfer,conjTranspose_conjTranspose,conjTranspose_conjTranspose]

lemma Diagonal.ev_dephase {X : Joint} (h : Diagonal X) (Y : Joint) :
    ev X (dephase Y) = ev X Y := by
  have e (j : Fin 4) : (X * loc (σ j) (σ j) Y).trace = (X * Y).trace := by
    have q : ∀ A V : Single, (X * loc A V Y).trace = (loc Aᴴ Vᴴ X * Y).trace := by
      intro A V
      simp only [loc,sandwich,conjTranspose_kronecker,conjTranspose_conjTranspose]
      rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
    rw [q,sigma_star,h.fix]
  rw [ev_def,ev_def,dephase,Matrix.mul_smul,trace_smul,smul_eq_mul,Matrix.mul_sum,trace_sum]
  apply congrArg Complex.re
  simp only [e,Fin.sum_univ_four]
  ring

variable {X : Joint} {U V : Single}

lemma filter_norm (hp : X.PosDef) (hu : Uᴴ * U = 1) :
    ((U * F X)ᴴ * (U * F X)).trace = 2 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,
    (F_spec hp).1.isHermitian.eq,F_trace hp]

lemma witness_ev (hp : X.PosDef) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hd : Diagonal (loc U V (witness X))) (Y : Joint) :
    ev (loc U V (witness X)) (twist (U * F X) V Y) = ev (H X) Y := by
  rw [twist,hd.ev_dephase,ev_reverse,loc_mul,hv,← Matrix.mul_assoc,hu,Matrix.one_mul,
    witness,ev_reverse,conjTranspose_one,(F_spec hp).1.inv.isHermitian.eq,loc_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (F_spec hp).1.isUnit),Matrix.one_mul,loc_unit]

lemma witness_nonneg (U : Single) (hv : Vᴴ * V = 1)
    (hs : ∀ Y, K Y → 0 ≤ ev (H X) Y) {Y : Joint} (hy : Ext Y) :
    0 ≤ ev (loc U V (witness X)) Y := by
  rw [ev_reverse,witness,ev_reverse,conjTranspose_one]
  exact ev_cone hs ((hy.localize Uᴴ (show (Vᴴ)ᴴ * Vᴴ = 1 by
    rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hv])).localize _
      (show (1:Single)ᴴ * 1 = 1 by simp))

lemma twist_excludes (hp : X.PosDef) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hd : Diagonal (loc U V (witness X))) (hs : ∀ Y, K Y → 0 ≤ ev (H X) Y)
    {Y : Joint} (hn : ev (H X) Y < 0) : ¬ Ext (twist (U * F X) V Y) := by
  intro h
  have he := witness_nonneg U hv hs h
  rw [witness_ev hp hu hv hd] at he
  exact hn.not_ge he

open Lean in
run_cmd do
  for n in #[``sigma_sign, ``sigma_fix, ``Diagonal.fix, ``ev_transfer, ``ev_reverse, ``Diagonal.ev_dephase, ``filter_norm, ``witness_ev, ``witness_nonneg, ``twist_excludes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
