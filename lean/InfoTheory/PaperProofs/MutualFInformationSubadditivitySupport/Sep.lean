import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Pair

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def Separates (g : ℝ → ℝ) (m : ℝ) : Prop :=
  (∀ᶠ u in 𝓝[>] 0, g u/u ≤ m) ∧ (∀ᶠ u in 𝓝[<] 0, m ≤ g u/u)

theorem Valid.sep {G : (X → ℝ) → ℝ} (hg : Valid p G) (hv : p.E v = 0) :
    ∃ m, Separates (fun u => G (path v u)) m := by
  let S := {x | ∃ t : ℝ, 0 < t ∧ (∀ i, 0 < path v t i) ∧ x = G (path v t)/t}
  have upper (w : ℝ) (hw : w < 0) (hp : ∀ i, 0 < path v w i) :
      G (path v w)/w ∈ upperBounds S := by
    rintro x ⟨t,ht,hp',rfl⟩
    have he := hg.pair (neg_pos.mpr hw) ht ⟨hp',path_mean hv t⟩ ⟨hp,path_mean hv w⟩
      (by intro i; unfold path; ring)
    rw [div_le_iff₀ ht,div_mul_eq_mul_div,le_div_iff_of_neg hw]
    linarith
  have pos : ∀ᶠ u in 𝓝[>] 0, 0 < u ∧ ∀ i,0 < path v u i :=
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and ((path_pos v).filter_mono nhdsWithin_le_nhds)
  have neg : ∀ᶠ u in 𝓝[<] 0, u < 0 ∧ ∀ i,0 < path v u i :=
    (show ∀ᶠ u in 𝓝[<] (0:ℝ), u < 0 from self_mem_nhdsWithin).and ((path_pos v).filter_mono nhdsWithin_le_nhds)
  obtain ⟨w,hw,hp⟩ := neg.exists
  obtain ⟨t,ht,hp'⟩ := pos.exists
  have hne : S.Nonempty := ⟨_,t,ht,hp',rfl⟩
  exact ⟨sSup S, pos.mono (fun u hu => le_csSup (s := S) ⟨_,upper w hw hp⟩ ⟨u,hu.1,hu.2,rfl⟩),
    neg.mono (fun u hu => csSup_le hne (upper u hu.1 hu.2))⟩

open Lean in
run_cmd do
  for n in #[``Separates, ``Valid.sep] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
