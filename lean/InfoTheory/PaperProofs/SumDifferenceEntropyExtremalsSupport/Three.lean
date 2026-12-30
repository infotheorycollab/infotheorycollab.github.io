import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Hash
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Minor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

theorem solve_rows (a b c d u v : ZMod q) (h : a*d-b*c ≠ 0) :
    ∃ r s, r*a + s*b = u ∧ r*c + s*d = v := by
  refine ⟨(d*u-b*v)/(a*d-b*c),(a*v-c*u)/(a*d-b*c),?_,?_⟩ <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff h] <;> ring

theorem triple_surj {x y z : ι → ℤ} {i j : ι}
    (h : (minor x y z i j : ZMod q) ≠ 0) :
    Function.Surjective ((test (q := q) x).prod ((test y).prod (test z))) := by
  rintro ⟨u,v,w⟩
  unfold minor at h
  push_cast at h
  obtain ⟨r,s,hu,hv⟩ := solve_rows _ _ _ _ (v-u) (w-u) h
  let a := spikeAt i r + spikeAt j s
  refine ⟨(a,linearHash x a-u),?_⟩
  change (linearHash x a - (linearHash x a - u),linearHash y a - (linearHash x a - u),
    linearHash z a - (linearHash x a - u)) = _
  simp only [a,map_add,apply_spike,sub_sub_cancel,Prod.mk.injEq,true_and]
  constructor
  · linear_combination hu
  · linear_combination hv

theorem sphere_surj {D : ℤ} (hq : 2*D^2 < (q:ℤ)) {x y z : ι → ℤ}
    (hx : Box D x) (hy : Box D y) (hz : Box D z)
    (h₁ : energy x = energy y) (h₂ : energy x = energy z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Surjective ((test (q := q) x).prod ((test y).prod (test z))) := by
  obtain ⟨i,j,h⟩ := sphere_minor h₁ h₂ hxy hxz hyz
  exact triple_surj (cast_ne h ((minor_bound hx hy hz i j).trans_lt hq))

open Lean in
run_cmd do
  for n in #[``solve_rows, ``triple_surj, ``sphere_surj] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
