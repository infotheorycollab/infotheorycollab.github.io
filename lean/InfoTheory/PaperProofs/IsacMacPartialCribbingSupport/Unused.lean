import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneSided
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {d : A → B → D → ℝ} {e : B → A → E → ℝ}
    {a : ProbDist A} {b : ProbDist B} {z : Point} {t : ℕ}

open Filter Dialogue
def available (d : A → B → D → ℝ) (e : B → A → E → ℝ)
    (a : ProbDist A) (b : ProbDist B) (z : Point) (L R : Prop) :=
  ∃ (t n : ℕ) (w : ProbDist (Fin n)) (g : Fin n → Point),
    (∀ i, ∃ u : List Bool, u.length = t ∧ (false ∈ u → L) ∧ (true ∈ u → R) ∧
      Turns d e u a b (g i)) ∧ z = mix w g

theorem choose_speakers [Nonempty D] [Nonempty E] (h : protocol d e t a b z) :
    available d e a b z (z.1 < shannonEntropy a) (z.2.1 < shannonEntropy b) := by
  obtain ⟨h1,h2,h3⟩ := saturated h
  obtain ⟨ha,hb⟩ := protocol_budget h
  have hm : z = mix (ProbDist.uniform (α:=Fin 1)) (fun _ => z) := by simp [mix,ProbDist.uniform]
  rcases ha.eq_or_lt with hx|hx <;> rcases hb.eq_or_lt with hy|hy
  · obtain ⟨n,w,g,hg,he⟩ := h3 hx hy
    refine ⟨0,n,w,g,?_,he⟩
    intro i
    obtain ⟨u,hu,ht⟩ := hg i
    have he' := List.length_eq_zero_iff.mp hu
    subst u
    exact ⟨[],rfl,by simp,by simp,ht⟩
  · exact ⟨1,1,ProbDist.uniform,fun _ => z,fun _ =>
      ⟨[true],rfl,by simp,fun _ => hy,h1 hx⟩,hm⟩
  · exact ⟨1,1,ProbDist.uniform,fun _ => z,fun _ =>
      ⟨[false],rfl,fun _ => hx,by simp,h2 hy⟩,hm⟩
  · obtain ⟨n,w,g,hg,he⟩ := h
    refine ⟨t,n,w,g,?_,he⟩
    intro i
    obtain ⟨u,hu,ht⟩ := hg i
    exact ⟨u,hu,fun _ => hx,fun _ => hy,ht⟩
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.available, ``Protocol.choose_speakers] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
