import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Hybrid

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer

private lemma bool_entropy {Ω : Type} [Fintype Ω] (P : ProbDist Ω) (x : Ω → Bool) :
    H P x = binaryEntropy ((P.map x).pmf true) := by
  let D := P.map x
  have he : D.pmf false = 1-D.pmf true := by
    have h := D.sum_one
    rw [Fintype.sum_bool] at h
    linarith
  change shannonEntropy D = binaryEntropy _
  rw [shannonEntropy, Fintype.sum_bool, he]
  rfl

theorem conditional_bsc {Ω A : Type} [Fintype Ω] [Fintype A]
    (P : ProbDist Ω) (s t : Ω → Bool) (a : Ω → A) (p : ℝ)
    (h : ∀ c, 0 < (P.map a).pmf c →
      ((slice P a c).map t).pmf true = binaryConv (((slice P a c).map s).pmf true) p)
    (c : A) (hc : 0 < (P.map a).pmf c) :
    H (slice P a c) t = mglFun p (H (slice P a c) s) := by
  rw [bool_entropy, bool_entropy _ s, h c hc]
  have he := ((slice P a c).map s).sum_one
  rw [Fintype.sum_bool] at he
  exact (mglFun_binaryEntropy p (((slice P a c).map s).nonneg _)
    (by linarith [((slice P a c).map s).nonneg false])).symm

/-- Rates after retaining only the entropy identities needed by the
converse. The set may enlarge the hybrid region. -/
def hybridOuter (p R₁ R₂ : ℝ) : Set ℝ := {r |
  ∃ (Ω W Q A B : Type) (_ : Fintype Ω) (_ : Fintype W) (_ : Fintype Q)
    (_ : Fintype A) (_ : Fintype B) (P : ProbDist Ω) (w : Ω → W) (q : Ω → Q)
    (x s t b : Ω → Bool) (a : Ω → A) (v : Ω → B) (d c : ℝ),
    Hybrid P p w x s t b a v ∧
    d ≤ given P (pair t b) q - given P (pair t b) w ∧
    c ≤ cinfo P x (pair a v) w ∧
    d+c ≤ R₁+R₂ - cinfo P (pair s (pair t b)) (pair a v) (pair x w) ∧
    r = d+c}

theorem hybrid_upper {p R₁ R₂ : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂) :
    sSup (hybridOuter p R₁ R₂) ≤
      (1 + binaryEntropy p * (R₁ + R₂ - 1))/(1+binaryEntropy p) := by
  rcases (hybridOuter p R₁ R₂).eq_empty_or_nonempty with he|he
  · rw [he, Real.sSup_empty]
    have hh := entropy_interval hp hp'
    exact div_nonneg (by nlinarith [hh.1,hh.2]) (by linarith [hh.1])
  apply csSup_le he
  rintro _ ⟨Ω,W,Q,A,B,i,j,k,l,m,P,w,q,x,s,t,b,a,v,d,c,h,hd,hc,hr,rfl⟩
  exact hybrid_bound hp hp' h q hd hc hr

theorem hybrid_gap {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) (h : binaryEntropy p < 1/2) :
    let a := binaryEntropy p
    0 < gap a ∧ gap a ≤ 1 - sSup (hybridOuter p a (1+a)) := by
  have he := (entropy_interval hp hp').1
  have hh : 0 < 1 + binaryEntropy p := by linarith
  have hbound := hybrid_upper hp hp' he.le hh.le
  dsimp only [gap]
  refine ⟨div_pos (mul_pos he (by linarith)) hh, ?_⟩
  apply le_trans _ (sub_le_sub le_rfl hbound)
  field_simp
  linarith

open Lean in
run_cmd do
  for n in #[``conditional_bsc, ``hybrid_upper, ``hybrid_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
