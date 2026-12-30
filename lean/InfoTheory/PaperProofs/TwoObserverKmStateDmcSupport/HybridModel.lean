import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HybridSource

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
namespace Hybrid
variable {Ω A W V : Type} [Fintype Ω] [Fintype A] [Fintype W] [Fintype V]

/-- Binary model with T = S ⊕ Z, B = X ⊕ Z. The Markov clauses use
conditional mutual information, allowing V₁ access to W. -/
structure Model (P : ProbDist Ω) (p : ℝ) (w : Ω → W) (x s z : Ω → Bool)
    (a : Ω → A) (v : Ω → V) : Prop where
  noise : (P.map z).pmf true = p
  noise_ind : (given P z (pair x w) = H P z)
  fair : (given P s (pair z (pair x w)) = 1)
  first : cinfo P a (pair x (pair (pair (flip s z) (flip x z)) v)) (pair s w) = 0
  second : cinfo P v (pair x (pair s a)) (pair (pair (flip s z) (flip x z)) w) = 0

theorem Model.toHybrid {P : ProbDist Ω} {p : ℝ} {w : Ω → W} {x s z : Ω → Bool}
    {a : Ω → A} {v : Ω → V} (h : Model P p w x s z a v) :
    Hybrid P p w x s (flip s z) (flip x z) a v := by
  let t := flip s z
  let b := flip x z
  let y := pair t b
  have hf : cinfo P y a (pair s w) = 0 := by
    rw [cinfo_flip]
    exact le_antisymm ((cinfo_le _ _ _ _ (pair x (pair y v))
      fun _ _ e => congrArg (Prod.fst ∘ Prod.snd) e).trans_eq h.first)
      (cinfo_nonnegative _ _ _ _)
  refine ⟨uniform_of P _ _ _ h.fair (fun _ _ e => congrArg Prod.snd e),
    ?_,?_,?_,hf,?_,?_⟩
  · rw [given_chain]
    have ht : given P t (pair z (pair x w)) = 1 := by
      rw [← h.fair]
      apply given_factors
      intro i j e
      have he : z i = z j := congrArg Prod.fst e
      simp only [t,flip,he]
      cases z j <;> simp
    rw [uniform_of P _ (pair b w) _ ht (by
      intro i j e
      simp only [pair,Prod.mk.injEq] at e
      simp [pair,b,flip,e.1,e.2.1,e.2.2])]
  · have he : given P (pair s y) w = given P (pair s (pair z x)) w :=
      given_factors _ _ _ fun i j _ => decode_bit _ _ _ _ _ _
    rw [he,given_chain,given_chain P z,h.noise_ind,bern_entropy,h.noise]
    have hh : given P s (pair (pair z x) w) = 1 :=
      uniform_of P _ _ _ h.fair (by intro i j; simp [pair,and_assoc])
    rw [hh]
    ring
  · intro i j e
    exact recover_bit _ _ _ _ _ _ e
  · rw [cinfo_flip]
    refine le_antisymm ?_ (cinfo_nonnegative _ _ _ _)
    have hi : given P v (pair y (pair a w)) ≤ given P v (pair y w) :=
      given_le _ _ (by intro i j; simp [pair]; tauto)
    have hj : given P v (pair (pair x (pair s a)) (pair y w)) ≤
        given P v (pair x (pair y (pair a w))) := by
      apply given_le
      intro i j
      simp only [pair,Prod.mk.injEq]
      tauto
    exact (sub_le_sub hi hj).trans_eq h.second
  intro c hc
  rw [← h.noise]
  exact xor_entropy P z s _ (noise_after_view P s z x w a h.noise_ind h.fair hf) c hc
end Hybrid

open Lean in
run_cmd do
  for n in #[``Hybrid.Model.toHybrid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
