import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Conditional
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Mixture

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer

variable {Ω W Q A B : Type} [Fintype Ω] [Fintype W] [Fintype Q] [Fintype A] [Fintype B]

/-- Entropy identities used by the hybrid converse. Here W contains the
time-sharing variable and the layer decoded by the second observer.
The assumptions are stated on finite conditional laws. -/
structure Hybrid (P : ProbDist Ω) (p : ℝ) (w : Ω → W) (x s t b : Ω → Bool)
    (a : Ω → A) (v : Ω → B) : Prop where
  state_uniform : (given P s (pair x w) = 1)
  pad : (given P (pair t b) w = 1 + given P b w)
  joint : (given P (pair s (pair t b)) w = 1 + binaryEntropy p + given P x w)
  recover : ∀ i j, pair t b i = pair t b j → (x i = x j ↔ s i = s j)
  first : cinfo P (pair t b) a (pair s w) = 0
  second : cinfo P x v (pair (pair t b) (pair a w)) = 0
  posterior : ∀ c, 0 < (P.map (pair a w)).pmf c →
    H (slice P (pair a w) c) t = mglFun p (H (slice P (pair a w) c) s)

theorem hybrid_bound {P : ProbDist Ω} {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {w : Ω → W} {x s t b : Ω → Bool} {a : Ω → A} {v : Ω → B}
    (h : Hybrid P p w x s t b a v) (q : Ω → Q)
    {d c R₁ R₂ : ℝ}
    (hd : d ≤ given P (pair t b) q - given P (pair t b) w)
    (hc : c ≤ cinfo P x (pair a v) w)
    (hr : d+c ≤ R₁+R₂ - cinfo P (pair s (pair t b)) (pair a v) (pair x w)) :
    d+c ≤ (1 + binaryEntropy p * (R₁ + R₂ - 1))/(1+binaryEntropy p) := by
  let y := pair t b
  let z := pair a w
  have h₁ : d ≤ 1 - given P b w := by
    linarith [given_two P q t b,h.pad]
  have h₂ : c ≤ given P x w - given P s (pair y z) := by
    have hrec : given P x (pair y z) = given P s (pair y z) :=
      given_factors P x (pair y z) (fun i j e => h.recover i j (congrArg Prod.fst e))
    have hi : given P x (pair y z) = given P x (pair v (pair y z)) :=
      sub_eq_zero.mp h.second
    have hm : given P x (pair v (pair y z)) ≤ given P x (pair (pair a v) w) := by
      apply given_le
      simp only [z,pair,Prod.mk.injEq]
      tauto
    unfold cinfo at hc
    linarith
  have h₃ : given P y (pair s z) = binaryEntropy p + given P x w := by
    have hi : given P y (pair s w) = given P y (pair a (pair s w)) :=
      sub_eq_zero.mp h.first
    have he : given P y (pair s z) = given P y (pair a (pair s w)) := by
      apply le_antisymm <;> apply given_le <;> simp only [z,pair,Prod.mk.injEq] <;> grind
    have hu : given P s w ≤ 1 := by
      apply (given_le_H _ _ _).trans
      have ha := shannonEntropy_le_log2_card (P.map s)
      simpa [H,log2,(Real.log_pos one_lt_two).ne'] using ha
    have hl : given P s (pair x w) ≤ given P s w := given_le _ _ fun _ _ e => congrArg Prod.snd e
    have hj : given P (pair s y) w = 1 + binaryEntropy p + given P x w := h.joint
    rw [given_flip,given_chain] at hj
    linarith [h.state_uniform]
  have h₄ : given P y z ≤ given P t z + given P b w := by
    unfold y
    rw [given_chain]
    exact add_le_add (given_le _ _ fun _ _ e => congrArg Prod.snd e)
      (given_le _ _ fun _ _ e => congrArg Prod.snd e)
  have h₅ : given P t z ≤ binaryEntropy p + (1 - binaryEntropy p)*given P s z :=
    conditional_chord P z hp hp' s t h.posterior
  have h₆ : d+c ≤ 1 - binaryEntropy p * given P s z := by
    have he := given_flip P s y z
    rw [given_chain,given_chain P y] at he
    linarith only [h₁,h₂,h₃,h₄,h₅,he]
  have h₇ : d+c ≤ R₁+R₂-1 + given P s z := by
    have hm : cinfo P s (pair a v) (pair x w) ≤
        cinfo P (pair s (pair t b)) (pair a v) (pair x w) := by
      rw [cinfo_flip,cinfo_flip P (pair s _)]
      exact cinfo_le _ _ _ _ _ fun _ _ e => congrArg Prod.fst e
    have hg : given P s (pair (pair a v) (pair x w)) ≤ given P s z := by
      apply given_le
      simp only [z,pair,Prod.mk.injEq]
      grind
    unfold cinfo at hm hr
    linarith only [h.state_uniform,hr,hm,hg]
  have he := (entropy_interval hp hp').1
  apply (le_div_iff₀ (by linarith : 0 < 1 + binaryEntropy p)).mpr
  linarith only [h₆, mul_le_mul_of_nonneg_left h₇ he.le]

open Lean in
run_cmd do
  for n in #[``hybrid_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
