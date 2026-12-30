import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HybridModel

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
namespace Hybrid

def rates (p R₁ R₂ : ℝ) : Set ℝ := {r |
  ∃ (Ω W Q A B : Type) (_ : Fintype Ω) (_ : Fintype W) (_ : Fintype Q)
    (_ : Fintype A) (_ : Fintype B) (P : ProbDist Ω) (u : Ω → W) (q : Ω → Q)
    (x s z : Ω → Bool) (a : Ω → A) (v : Ω → B) (d c : ℝ),
    let w := pair u q
    let y := pair (flip s z) (flip x z)
    Model P p w x s z a v ∧ 0 ≤ d ∧ 0 ≤ c ∧
    d ≤ cinfo P u y q ∧ c ≤ cinfo P x (pair a v) w ∧
    d+c ≤ R₁+R₂ - cinfo P (pair s y) (pair a v) (pair x w) ∧
    r = d+c}

theorem inclusion (p R₁ R₂ : ℝ) : rates p R₁ R₂ ⊆ hybridOuter p R₁ R₂ := by
  rintro _ ⟨Ω,W,Q,A,B,i,j,k,l,m,P,u,q,x,s,z,a,v,d,c,h,_,_,hd,hc,hr,rfl⟩
  rw [cinfo_flip] at hd
  exact ⟨Ω,W × Q,Q,A,B,i,inferInstance,k,l,m,P,pair u q,q,x,s,flip s z,flip x z,a,v,
    d,c,h.toHybrid,hd,hc,hr,rfl⟩

theorem capacity_upper {p R₁ R₂ : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂) :
    sSup (rates p R₁ R₂) ≤ (1 + binaryEntropy p * (R₁ + R₂ - 1))/(1+binaryEntropy p) := by
  rcases (rates p R₁ R₂).eq_empty_or_nonempty with he|he
  · rw [he, Real.sSup_empty]
    have hh := entropy_interval hp hp'
    exact div_nonneg (by nlinarith [hh.1,hh.2]) (by linarith [hh.1])
  apply csSup_le he
  intro r hr
  obtain ⟨Ω,W,Q,A,B,i,j,k,l,m,P,w,q,x,s,t,b,a,v,d,c,h,hd,hc,hr',rfl⟩ := inclusion _ _ _ hr
  exact hybrid_bound hp hp' h q hd hc hr'

theorem capacity_gap {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) (h : binaryEntropy p < 1/2) :
    let a := binaryEntropy p
    0 < gap a ∧ gap a ≤ 1 - sSup (rates p a (1+a)) := by
  have he := (entropy_interval hp hp').1
  have hh : 0 < 1 + binaryEntropy p := by linarith
  have hbound := capacity_upper hp hp' he.le hh.le
  dsimp only [gap]
  refine ⟨div_pos (mul_pos he (by linarith)) hh, ?_⟩
  apply le_trans _ (sub_le_sub le_rfl hbound)
  field_simp
  linarith

end Hybrid

open Lean in
run_cmd do
  for n in #[``Hybrid.inclusion, ``Hybrid.capacity_upper, ``Hybrid.capacity_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
