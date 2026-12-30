import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Overlap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem overlap_atom {P Q : GroupPMF α} (t : Weight) (hp : P.HasFiniteEntropy)
    (hq : Q.HasFiniteEntropy) (z : α) :
    overlap ((1-t.val)*P.pmf z) (t.val*Q.pmf z) ≤ binEnt t.val - info t P Q := by
  have h := overlap_sum t hp hq
  rw [← h.tsum_eq]
  exact h.summable.le_tsum z (fun x _ => overlap_nonneg
    (mul_nonneg (sub_nonneg.mpr t.property.2) (P.nonneg x))
    (mul_nonneg t.property.1 (Q.nonneg x)))

theorem overlap_except (t : Weight) {P Q : GroupPMF α} (hp : P.HasFiniteEntropy)
    (hq : Q.HasFiniteEntropy) (z : α) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u+v = 1) :
    binEnt t.val - info t P Q ≤ overlap ((1-t.val)*P.pmf z) (t.val*Q.pmf z) +
      (1-t.val)*(1-P.pmf z)*(-log u) + t.val*(1-Q.pmf z)*(-log v) := by
  let f := fun i => overlap ((1-t.val)*P.pmf i) (t.val*Q.pmf i)
  let g := fun i => (1-t.val)*P.pmf i*(-log u) + t.val*Q.pmf i*(-log v)
  have hh : HasSum g ((1-t.val)*1*(-log u)+t.val*1*(-log v)) := by
    have h := ((P.summable.hasSum.mul_left (1-t.val)).mul_right (-log u)).add
      ((Q.summable.hasSum.mul_left t.val).mul_right (-log v))
    rw [P.tsum_one,Q.tsum_one] at h
    exact h
  have h₁ := (hasSum_ite_eq z (f z - g z)).add hh
  have h₂ := hasSum_le (f := f) (fun i => by
    by_cases hi : i = z
    · simp [hi]
    simp only [ite_eq_right hi,zero_add]
    exact overlap_upper (mul_nonneg (sub_nonneg.mpr t.property.2) (P.nonneg i))
      (mul_nonneg t.property.1 (Q.nonneg i)) hu hv he) (overlap_sum t hp hq) h₁
  apply h₂.trans
  unfold f g
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  for n in #[``overlap_atom, ``overlap_except] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
