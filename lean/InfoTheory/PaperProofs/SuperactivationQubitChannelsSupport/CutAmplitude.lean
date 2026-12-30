import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Occupy
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwoBranch
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {Y X B E : Type} [Fintype Y] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq Y] [DecidableEq B] [DecidableEq E]
variable {n m : ℕ} (A : Y → Fin m → Fin n)

def Separate : Prop := ∀ y z i j, A y i = A z j → i = j

def cutKet (s : Cut m) : Matrix (Word n × Word n) Y ℂ :=
  basisMap fun y => (occupied (A y) s,occupied (A y) (revCut s))

lemma cutApart (h : Separate A) {s t : Cut m} (hne : s ≠ t) :
    Apart (cutKet A s) (cutKet A t) := by
  intro i j y z hi hj
  simp only [cutKet,basisMap,Matrix.of_apply,ne_eq] at hi hj
  split_ifs at hi hj <;> try contradiction
  subst i; subst j
  refine ⟨fun he => hne ((occupied_eq _ (h y z)).mp he).1,fun he => ?_⟩
  have he' : revCut s = revCut t := ((occupied_eq _ (h y z)).mp he).1
  exact hne (by simpa only [rev_rev] using congrArg revCut he')

lemma cutAmplitude (h : Separate A) :
    (damping.power n).V * basisMap (fun y => onSites (A y)) =
      halfAmp ^ m • ∑ s, cutKet A s := by
  ext ⟨b,e⟩ y
  rw [basisMap_right,Matrix.smul_apply,Matrix.sum_apply]
  have hi : Function.Injective (A y) := h y y
  by_cases hx : ∃ s, occupied (A y) s = b ∧ occupied (A y) (revCut s) = e
  · obtain ⟨s,rfl,rfl⟩ := hx
    rw [occupied_amplitude _ hi,Finset.sum_eq_single s]
    · simp [cutKet,basisMap]
    · intro t _ ht
      simp [cutKet,basisMap,(occupied_inj _ hi).eq_iff,ht]
    simp
  rw [show (damping.power n).V (b,e) (onSites (A y)) = 0 from
    Classical.byContradiction fun hn => hx (occupied_support _ hi b e hn)]
  push Not at hx
  simp [cutKet,basisMap]
  exact Or.inr fun {i} => hx i

lemma post_finite (N : Chan X B E) (M : Matrix (X × Y) Bit ℂ) :
    post N (∑ s, cutKet A s) M = ∑ s, post N (cutKet A s) M := by
  have he : sideV N (∑ s, cutKet A s) = ∑ s, sideV N (cutKet A s) := by
    ext i j; simp only [sideV,Matrix.of_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [post,he,Matrix.sum_mul]; rfl

def encoded (M : Matrix (X × Y) Bit ℂ) :=
   ((1 : Op X) ⊗ₖ basisMap (fun y => onSites (A y))) * M

lemma cut_ic (N : Chan X B E) (M : Matrix (X × Y) Bit ℂ) (h : Separate A) :
    (N.tensor (damping.power n)).ic (encoded A M * (encoded A M)ᴴ) =
      (1/2 : ℝ) ^ m * ∑ s, coh (post N (cutKet A s) M) := by
  rw [Chan.coherent]
  change coh (post N (damping.power n).V (encoded A M)) = _
  rw [encoded,post_pre,cutAmplitude A h,post_scale,coh_scale,map_pow,half_norm,post_finite,
    coh_sum _ (fun _ _ hne => post_apart _ _ _ _ (cutApart A h hne))]


open Lean in
run_cmd do
  for n in #[``Separate, ``cutKet, ``cutApart, ``cutAmplitude, ``post_finite, ``encoded, ``cut_ic] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
