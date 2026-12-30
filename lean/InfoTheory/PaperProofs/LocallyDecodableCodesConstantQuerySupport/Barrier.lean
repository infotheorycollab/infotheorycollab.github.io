import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Minimal
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Bernoulli

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype V] [Fintype W]
  {v : V} {S T : Finset V}

def flipVal (b : Bool) : ℝ := if b then 1 else 0

def hashNoise (hv : v ≠ 0) (w : W) (f : W → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Law (V → Bool) :=
  (conditioned hv w).bind (fun H => Law.bern (fun u => f (H u)) (fun _ => hf _))

def allFlip (S : Finset V) (B : V → Bool) := ∏ x ∈ S, flipVal (B x)

def paritySign (S : Finset V) (B : V → Bool) := ∏ x ∈ S, bitSign (B x)

lemma allFlip_eq (S : Finset V) (B : V → Bool) :
    allFlip S B = if ∀ x ∈ S, B x = true then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one (fun x hx => by simp [h x hx,flipVal])
  · rename_i h
    push Not at h
    obtain ⟨x,hx,hb⟩ := h
    exact prod_eq_zero hx (by simp [flipVal,hb])

lemma hashNoise_all (hv : v ≠ 0) (w : W) (f : W → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (S : Finset V) :
    (hashNoise hv w f hf).avg (allFlip S) =
    (conditioned hv w).avg (fun H => ∏ u ∈ S, f (H u)) := by
  apply (conditioned hv w).congr
  intro H
  refine (sum_prodBernWeight_mul_prod (fun u => f (H u)) S (fun _ b => flipVal b)).trans ?_
  simp [flipVal]

lemma parityExpand (P : Law (V → Bool)) (S : Finset V) :
    P.avg (paritySign S) = ∑ T ∈ S.powerset, (-2)^T.card * P.avg (allFlip T) := by
  have he (B : V → Bool) : paritySign S B =
      ∑ T ∈ S.powerset, (-2)^T.card * allFlip T B := by
    have hb (b : Bool) : bitSign b = 1 + -2 * flipVal b := by cases b <;> norm_num [flipVal]
    unfold paritySign
    simp_rw [hb]
    rw [prod_one_add]
    simp only [prod_mul_distrib,prod_const,allFlip]
  simp_rw [show paritySign S = _ from funext he]
  rw [P.sum]
  exact sum_congr rfl (fun T _ => P.scale _ _)

lemma parityRecovery (P : Law (V → Bool)) (S : Finset V) {r : ℝ}
    (h : ∀ T ⊂ S, P.avg (allFlip T) = r^T.card) :
    P.avg (paritySign S) =
      (1-2*r)^S.card + (-2)^S.card * (P.avg (allFlip S) - r^S.card) := by
  have he : (1-2*r)^S.card = ∑ T ∈ S.powerset, (-2)^T.card * r^T.card := by
    rw [show 1-2*r = 1 + -2*r by ring]
    simpa only [prod_const,mul_pow] using
      prod_one_add (f := fun _ : V => (-2:ℝ)*r) S
  rw [parityExpand,he]
  have hh : ∀ T ∈ S.powerset, T ≠ S → (-2)^T.card * P.avg (allFlip T) -
      (-2)^T.card * r^T.card = 0 := by
    intro T ht hn
    rw [h T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,hn⟩),sub_self]
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single_of_mem S (mem_powerset_self S) hh,
      mul_sub]

def D4 (r : ℝ) := (1-2*r)^4 - (2*r)^4

lemma hashParity (hv : v ≠ 0) (w : W) (f : W → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {r : ℝ} (hr : (uniformLaw W).avg f = r) (h : Minimal v S) :
    let P := hashNoise hv w f hf
    P.avg (paritySign S) =
      (1-2*r)^S.card + (-2)^S.card * (P.avg (allFlip S) - r^S.card) := by
  apply parityRecovery
  intro T ht
  rw [hashNoise_all, freeProd hv w f (h.2 T ht),hr]

/-- Conditioned-hash barrier on a minimal recovery quadruple. -/
theorem hashBarrier (hv : v ≠ 0) (w : W) (f : W → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {r : ℝ} (hr : (uniformLaw W).avg f = r) (h : Minimal v S) (hs : S.card = 4) :
    let P := hashNoise hv w f hf
    P.avg (paritySign S) = D4 r + 16*P.avg (allFlip S) ∧
    D4 r ≤ P.avg (paritySign S) := by
  intro P
  have hb : P.avg (paritySign S) = D4 r + 16 * P.avg (allFlip S) := by
    rw [show P.avg (paritySign S) = _ from hashParity hv w f hf hr h,hs]
    unfold D4 P
    ring
  refine ⟨hb, ?_⟩
  have hp : 0 ≤ P.avg (allFlip S) := P.ge (by
    intro B
    rw [allFlip_eq]
    split <;> norm_num)
  linarith

open Lean in
run_cmd do
  for nm in #[``allFlip_eq, ``hashNoise_all, ``parityExpand, ``parityRecovery, ``hashParity, ``hashBarrier] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
