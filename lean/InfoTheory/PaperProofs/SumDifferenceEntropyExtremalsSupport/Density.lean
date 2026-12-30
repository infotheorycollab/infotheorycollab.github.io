import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Truncation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

namespace Exhaustion
variable {P Q : GroupPMF G} (E : Exhaustion P)

theorem neg_mass (n : ℕ) :
    ∑ x ∈ (E.sets n).image Neg.neg, (reflect P).pmf x = ∑ x ∈ E.sets n, P.pmf x := by
  rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
  simp [reflect]

def neg : Exhaustion (reflect P) where
  sets n := (E.sets n).image Neg.neg
  mono a b h := Finset.image_subset_image (E.mono h)
  cover x hx := by
    obtain ⟨n,hn⟩ := E.cover (-x) hx
    exact ⟨n,Finset.mem_image.mpr ⟨-x,hn,neg_neg _⟩⟩
  pos n := by rw [E.neg_mass]; exact E.pos n

theorem neg_law (n : ℕ) : E.neg.law n = reflect (E.law n) := by
  apply GroupPMF.ext
  intro x
  have he : x ∈ (E.sets n).image Neg.neg ↔ -x ∈ E.sets n := by
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa using hy
    exact fun h => Finset.mem_image.mpr ⟨-x,h,neg_neg _⟩
  simp only [law,neg,condPMF,E.neg_mass,he]
  rfl

theorem minus_limit (hp : P.HasFiniteEntropy) :
    Tendsto (fun n => minus (E.law n)) atTop (𝓝 (minus P)) := by
  have h := (E.conv_limit E.neg hp (reflect_finite hp)).sub (E.entropy_limit hp)
  simp only [Pi.sub_apply,neg_law] at h
  exact h

theorem rho_limit (hp : P.HasFiniteEntropy) (hd : 0 < minus P) :
    Tendsto (fun n => rho (E.law n)) atTop (𝓝 (rho P)) :=
  (E.plus_limit hp).div (E.minus_limit hp) hd.ne'

end Exhaustion

open Lean in
run_cmd do
  for n in #[``Exhaustion.neg_mass, ``Exhaustion.neg, ``Exhaustion.neg_law, ``Exhaustion.minus_limit, ``Exhaustion.rho_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
