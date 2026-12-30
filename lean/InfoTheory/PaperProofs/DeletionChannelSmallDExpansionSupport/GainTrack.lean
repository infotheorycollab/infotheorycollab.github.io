import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainCoefficients

/-! Track common constant and linear coefficients, the quadratic coefficient and differences through degree three for two perturbations. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey
open Singular (coeff_add coeff_mul)

structure Tracks (f g : ℂ → ℂ) (p q r s t : ℂ) : Prop where
  left : AnalyticAt ℂ f 0
  right : AnalyticAt ℂ g 0
  f0 : coefficient f 0 = p
  g0 : coefficient g 0 = p
  f1 : coefficient f 1 = q
  g1 : coefficient g 1 = q
  f2 : coefficient f 2 = r
  g2 : coefficient g 2 = r-s
  diff : coefficient f 3 - coefficient g 3 = t

namespace Tracks
variable {f g F G : ℂ → ℂ} {p q r s t a b c d e : ℂ}

theorem change_values (h : Tracks f g p q r s t) (hp : p=a) (hq : q=b) (hr : r=c)
    (hs : s=d) (ht : t=e) : Tracks f g a b c d e := by subst_vars; exact h

theorem add (h : Tracks f g p q r s t) (k : Tracks F G a b c d e) :
    Tracks (f+F) (g+G) (p+a) (q+b) (r+c) (s+d) (t+e) := by
  refine ⟨h.left.add k.left,h.right.add k.right,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [coeff_add h.left k.left,coeff_add h.right k.right,h.f0,h.g0,h.f1,h.g1,
      h.f2,h.g2,k.f0,k.g0,k.f1,k.g1,k.f2,k.g2] <;>
    first | ring1 | linear_combination h.diff + k.diff

theorem mul (h : Tracks f g p q r s t) (k : Tracks F G a b c d e) :
    Tracks (f*F) (g*G) (p*a) (p*b+q*a) (p*c+q*b+r*a) (p*d+s*a)
      (p*e+q*d+s*b+t*a) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [coeff_mul h.left k.left,coeff_mul h.right k.right,sum_range_succ,sum_range_zero,
      Nat.reduceSub,h.f0,h.g0,h.f1,h.g1,h.f2,h.g2,k.f0,k.g0,k.f1,k.g1,k.f2,k.g2] <;>
    first | ring1 | linear_combination a*h.diff + p*k.diff

theorem zero : Tracks (fun _ => 0) (fun _ => 0) 0 0 0 0 0 := by
  refine ⟨analyticAt_const,analyticAt_const,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [coefficient]

theorem sum {ι : Type} {f g : ι → ℂ → ℂ} {p q r s t : ι → ℂ} (u : Finset ι)
    (h : ∀ i, Tracks (f i) (g i) (p i) (q i) (r i) (s i) (t i)) :
    Tracks (fun z => ∑ i ∈ u, f i z) (fun z => ∑ i ∈ u, g i z)
      (∑ i ∈ u, p i) (∑ i ∈ u, q i) (∑ i ∈ u, r i) (∑ i ∈ u, s i) (∑ i ∈ u, t i) := by
  induction u using Finset.induction_on with
  | empty => simpa using zero
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Tracks

open Lean in
run_cmd do
  for nm in #[``Tracks.change_values,``Tracks.add,``Tracks.mul,``Tracks.zero,``Tracks.sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
