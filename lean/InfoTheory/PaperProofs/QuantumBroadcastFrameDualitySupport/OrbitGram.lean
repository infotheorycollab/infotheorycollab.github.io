import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Orbit

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Orbit
variable {I : Type}

def sgn (x : Bool) : ℝ := if x then -1 else 1

lemma sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

def phase (h : Bool) (p : Bool → Bool) (u v : Bool) :=
  (v && p (!(u ^^ h))) ^^ (u && p false && p true)

def overlap (u v a b : Bool) : ℝ :=
  if u=a then (if v=b then 1 else 0) else sgn (v && b) / sqrt 2

lemma bit_phase (h : Bool) (p : Bool → Bool) (u v a b : Bool) (hne : u ≠ a) :
    ((v ^^ p (u ^^ h)) && (b ^^ p (a ^^ h))) =
      (phase h p u v ^^ (v && b) ^^ phase h p a b) := by
  have f : ∀ h u v a b p₀ p₁ : Bool, u ≠ a →
      let y := fun t : Bool => if t then p₁ else p₀
      ((v ^^ y (u ^^ h)) && (b ^^ y (a ^^ h))) =
        (phase h y u v ^^ (v && b) ^^ phase h y a b) := by decide
  have e : (fun t : Bool => if t then p true else p false) = p := by
    funext t; cases t <;> rfl
  have pe (x : Bool) : (if x then p true else p false) = p x := by cases x <;> rfl
  simpa only [e,pe] using f h u v a b (p false) (p true) hne

lemma letter (h : Bool) (p : Bool → Bool) (u v a b : Bool) :
    overlap (u ^^ h) (v ^^ p (u ^^ h)) (a ^^ h) (b ^^ p (a ^^ h)) =
      sgn (phase h p u v)*overlap u v a b*sgn (phase h p a b) := by
  have hc (x y z : Bool) : (x ^^ z) = (y ^^ z) ↔ x=y := by decide +revert
  by_cases he : u=a
  · subst a
    by_cases hv : v=b
    · subst b
      cases hp : phase h p u v <;> simp [overlap,sgn]
    simp [overlap,hc,hv]
  simp only [overlap,hc,if_neg he,bit_phase h p u v a b he,sgn_xor]
  ring

variable [Fintype I]

def gram (g : Assignment I) (u v : Word I) :=
  ∏ i, overlap (u i) (g u i) (v i) (g v i)

def sign (a : Lift I) (g : Assignment I) (u : Word I) :=
  ∏ i, sgn (phase (a.base.h i) (a.p i) (u (a.base.src i)) (g u (a.base.src i)))

lemma sign_sq (a : Lift I) (g : Assignment I) (u : Word I) : sign a g u ^ 2 = 1 := by
  unfold sign
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  unfold sgn
  split <;> norm_num

/-- Assignment relabeling changes the Gram matrix only by diagonal signs
and a simultaneous permutation of rows and columns. -/
theorem gram_act (a : Lift I) (g : Assignment I) (u v : Word I) :
    gram (act a g) (a.base.apply u) (a.base.apply v) =
      sign a g u * gram g u v * sign a g v := by
  have he (x : Word I) (i : I) : act a g (a.base.apply x) i =
      (g x (a.base.src i) ^^ a.p i (x (a.base.src i) ^^ a.base.h i)) := by
    simp only [act,flip,relabel,← Signed.product,inv_mul_cancel,Signed.unit]
    rfl
  have e : gram g u v = ∏ i, overlap (u (a.base.src i)) (g u (a.base.src i))
      (v (a.base.src i)) (g v (a.base.src i)) :=
    (Fintype.prod_equiv a.base.src _ _ (fun i => rfl)).symm
  rw [e,gram,sign,sign,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [he,he]
  exact letter _ _ _ _ _ _

end Orbit

open Lean in
run_cmd do
  for n in #[``Orbit.gram_act, ``Orbit.sign_sq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
