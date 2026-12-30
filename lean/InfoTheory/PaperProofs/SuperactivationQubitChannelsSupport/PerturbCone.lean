import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieBoundary
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker Topology
open Filter Tie
namespace Perturb


def Mixture (X : Joint) :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (A B : ι → Single),
    (∀ i, 0 ≤ w i) ∧ (∀ i, IsState (A i)) ∧
      (∀ i, IsState (B i)) ∧ X = ∑ i, (w i : ℂ) • (A i ⊗ₖ B i)

lemma Mixture.separable {X : Joint} (hx : Mixture X) (ht : X.trace = 1) : Separable X := by
  obtain ⟨ι,h,w,A,B,hw,ha,hb,rfl⟩ := hx
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,w ∘ e,A ∘ e,B ∘ e,fun i => hw _,?_,fun i => ha _,fun i => hb _,?_⟩
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp e w]
    simp only [trace_sum,trace_smul,trace_kronecker,fun i => (ha i).2,fun i => (hb i).2,
      smul_eq_mul,mul_one,← Complex.ofReal_sum] at ht
    exact_mod_cast ht
  exact (Equiv.sum_comp e fun i => (w i : ℂ) • (A i ⊗ₖ B i)).symm

lemma Mixture.add {X Y : Joint} (hx : Mixture X) (hy : Mixture Y) : Mixture (X+Y) := by
  obtain ⟨ι,hi,w,A,B,hw,ha,hb,rfl⟩ := hx
  obtain ⟨κ,hk,v,C,D,hv,hc,hd,rfl⟩ := hy
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim w v,Sum.elim A C,Sum.elim B D,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact hw i
    exact hv j
  · rintro (i|j)
    · exact ha i
    exact hc j
  · rintro (i|j)
    · exact hb i
    exact hd j
  rw [Fintype.sum_sum_type]
  rfl

lemma Mixture.of_sep {X : Joint} (hx : Separable X) : Mixture X := by
  obtain ⟨n,w,A,B,hw,_,ha,hb,rfl⟩ := hx
  exact ⟨Fin n,inferInstance,w,A,B,hw,ha,hb,rfl⟩

lemma Mixture.scale {X : Joint} (hx : Mixture X) {t : ℝ} (ht : 0 ≤ t) : Mixture ((t:ℂ) • X) := by
  obtain ⟨ι,h,w,A,B,hw,ha,hb,rfl⟩ := hx
  exact ⟨ι,h,fun i => t*w i,A,B,fun i => mul_nonneg ht (hw i),ha,hb,
    by simp only [Complex.ofReal_mul,Finset.smul_sum,smul_smul]⟩

lemma even_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Mixture (rho (even a b)) := by
  let t := 2*(a+b)
  have ht : 0 < t := by unfold t; positivity
  have hh := Mixture.scale (Mixture.of_sep (even_sep (div_pos ha ht).le (div_pos hb ht).le
    (by unfold t; field_simp))) ht.le
  rw [← rho_scale,even_scale,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne'] at hh
  exact hh


open Lean in
run_cmd do
  for n in #[``Mixture, ``Mixture.separable, ``Mixture.add, ``Mixture.of_sep, ``Mixture.scale, ``even_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Perturb
end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
