import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Gain

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Structure Global InfoTheory.Problems.MultiterminalSourceCoding

/-- Zhang–Berger coding inclusion with strict rate inequalities (El Gamal–Kim,
Lecture 14, Theorem 4). Both individual caps are raised by the same amount,
so the sum cap is raised strictly as well. -/
def StrictZBCoding : Prop :=
  ∀ u v d a b, caps u v d a b ∈ raw dHam Global.fair false →
    0 ≤ d ∧ 0 ≤ a ∧ 0 ≤ b ∧ ∀ η > 0,
    IsMDAchievable Global.fair binHamming binHamming binHamming (u+η) (v+η) d a b

/-- Absorb both slacks into the operational epsilon. Equality of the real
exponents gives equality even after flooring and clipping codebook sizes. -/
theorem coding_closure (hc : StrictZBCoding) : ZBCoding := by
  intro u v d a b h
  obtain ⟨hd,ha,hb,hc'⟩ := hc u v d a b h
  refine ⟨hd,ha,hb,?_,?_,?_⟩
  · by_contra! hu
    linarith [(hc' (-u/2) (by linarith)).1]
  · by_contra! hv
    linarith [(hc' (-v/2) (by linarith)).2.1]
  intro ε hε
  have he := half_pos hε
  obtain ⟨N,hN⟩ := (hc' (ε/2) he).2.2 (ε/2) he
  rw [show u+ε/2+ε/2 = u+ε by ring,show v+ε/2+ε/2 = v+ε by ring] at hN
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨f,g,x,y,z,hx,hy,hz⟩ := hN n hn
  refine ⟨f,g,x,y,z, hx.trans ?_,hy.trans ?_,hz.trans ?_⟩ <;> linarith

run_cmd do
  for result in [``StrictZBCoding,``coding_closure] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
