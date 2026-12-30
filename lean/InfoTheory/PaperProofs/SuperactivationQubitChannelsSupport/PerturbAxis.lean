import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PerturbCone
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker Topology
open Filter Tie
namespace Perturb

def plus (S : Single) : Single := (2:ℂ)⁻¹ • (1+S)

lemma plus_state {S : Single} (h : Sᴴ = S) (hs : S*S=1) (ht : S.trace = 0) :
    IsState (plus S) := by
  constructor
  · have he : plus S = (plus S) * (plus S)ᴴ := by
      simp only [plus,conjTranspose_smul,conjTranspose_add,conjTranspose_one,h,
        Complex.star_def,map_inv₀,map_ofNat,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
        Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hs]
      module
    rw [he]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  simp [plus,trace_smul,trace_add,ht,trace_one]

lemma axis {S : Single} (h : Sᴴ = S) (hs : S*S=1) (ht : S.trace = 0)
    {c d : ℝ} (hl : 0 ≤ c+d) (hr : 0 ≤ c-d) :
    Mixture ((c:ℂ) • (1:Joint) + (d:ℂ) • (S ⊗ₖ S)) := by
  have h₁ := plus_state h hs ht
  have h₂ : IsState (plus (-S)) := plus_state (by simp [h]) (by simp [hs]) (by simp [ht])
  refine ⟨Four,inferInstance,even (c+d) (c-d),
    ![plus S,plus S,plus (-S),plus (-S)],![plus S,plus (-S),plus S,plus (-S)],?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [even,hl,hr]
  · intro i; fin_cases i <;> simp [h₁,h₂]
  · intro i; fin_cases i <;> simp [h₁,h₂]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [even,Fin.sum_univ_four,plus,Matrix.one_apply,Prod.mk.injEq,ite_and]
  split_ifs <;> ring


open Lean in
run_cmd do
  for n in #[``plus, ``plus_state, ``axis] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Perturb
end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
