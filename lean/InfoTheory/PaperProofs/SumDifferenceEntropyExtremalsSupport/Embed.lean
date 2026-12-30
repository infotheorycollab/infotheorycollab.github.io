import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {H : Type} [AddCommGroup H] {f : G →+ H} (hf : Function.Injective f)
include hf

theorem embed_at (P : GroupPMF G) (x : G) : (P.map f).pmf (f x) = P.pmf x := by
  simp [GroupPMF.map,hf.eq_iff]

omit hf in
theorem embed_off (P : GroupPMF G) {y : H} (hy : y ∉ Set.range f) :
    (P.map f).pmf y = 0 := by
  have h : ∀ x, f x ≠ y := fun x e => hy ⟨x,e⟩
  simp [GroupPMF.map,h]

theorem embed_finite {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    (P.map f).HasFiniteEntropy := by
  unfold HasFiniteEntropy
  apply (hf.summable_iff _).mp
  · simp only [Function.comp_def, embed_at hf]
    exact hp
  · intro y hy
    rw [embed_off _ hy,entTerm_zero]

theorem embed_conv (P Q : GroupPMF G) : (P.map f).conv (Q.map f) = (P.conv Q).map f := by
  apply GroupPMF.ext
  intro y
  rw [conv_pmf_eq]
  have hs : Function.support (fun x => (P.map f).pmf x * (Q.map f).pmf (y-x)) ⊆
      Set.range f := by
    intro x hx
    by_contra hn
    apply hx
    simp [embed_off P hn]
  rw [← hf.tsum_eq hs]
  by_cases hy : y ∈ Set.range f
  · obtain ⟨z,rfl⟩ := hy
    rw [embed_at hf,conv_pmf_eq]
    apply tsum_congr
    intro x
    rw [embed_at hf,← map_sub,embed_at hf]
  rw [embed_off _ hy]
  trans ∑' _ : G, (0:ℝ)
  swap
  · simp
  apply tsum_congr
  intro x
  have hn : y-f x ∉ Set.range f := by
    rintro ⟨z,hz⟩
    exact hy ⟨z+x, by rw [map_add,hz,sub_add_cancel]⟩
  rw [embed_off _ hn,mul_zero]

theorem embed_reflect (P : GroupPMF G) : reflect (P.map f) = (reflect P).map f := by
  apply GroupPMF.ext
  intro y
  change (P.map f).pmf (-y) = _
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hy
    rw [← map_neg,embed_at hf,embed_at hf]
    rfl
  have hn : -y ∉ Set.range f := by
    rintro ⟨x,hx⟩
    exact hy ⟨-x,by rw [map_neg,hx,neg_neg]⟩
  rw [embed_off _ hn,embed_off _ hy]

open Lean in
run_cmd do
  for n in #[``embed_at, ``embed_off, ``embed_finite, ``embed_conv, ``embed_reflect] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
