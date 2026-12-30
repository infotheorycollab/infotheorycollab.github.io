import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureHull
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure (sparse)

lemma recover {P Q : ProbDist X} (x₀ : X) (h : ∀ x, x ≠ x₀ → P.pmf x = Q.pmf x) : P = Q := by
  have he : ∑ x ∈ Finset.univ.erase x₀, P.pmf x = ∑ x ∈ Finset.univ.erase x₀, Q.pmf x :=
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_erase.mp hx).1
  have hh : P.pmf = Q.pmf := by
    funext x
    by_cases hx : x = x₀
    · subst x
      have ha := Finset.sum_erase_add Finset.univ P.pmf (Finset.mem_univ x₀)
      have hb := Finset.sum_erase_add Finset.univ Q.pmf (Finset.mem_univ x₀)
      rw [P.sum_one,he] at ha
      rw [Q.sum_one] at hb
      exact add_left_cancel (ha.trans hb.symm)
    exact h x hx
  cases P; cases Q; congr <;> exact hh

/-- Keep a mixture and k scalar averages. One mass coordinate is redundant. -/
theorem compress {I : Type} [Fintype I] {k : ℕ} (w : ProbDist I)
    (p : I → ProbDist X) (f : I → Fin k → ℝ) :
    ∃ n ≤ Fintype.card X + k, ∃ (v : ProbDist (Fin n)) (z : Fin n → I),
      (Layer.mk (Fin n) v (p ∘ z)).mix = (Layer.mk I w p).mix ∧
      ∀ j, ∑ i, v.pmf i * f (z i) j = ∑ i, w.pmf i * f i j := by
  let P := (Layer.mk I w p).mix
  have hx : Nonempty X := by
    by_contra! h
    have := P.sum_one
    simp at this
  let x₀ := Classical.choice hx
  let J := {x // x ≠ x₀} ⊕ Fin k
  let g (i : I) : J → ℝ := Sum.elim (fun x => (p i).pmf x.1) (f i)
  have hg : ∑ i, w.pmf i • g i ∈ convexHull ℝ (range g) :=
    (convex_convexHull ℝ (range g)).sum_mem (fun i _ => w.nonneg i) w.sum_one
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  obtain ⟨n,hn,v,z,hv,e⟩ := sparse hg
  have hcard : Fintype.card {x // x ≠ x₀} = Fintype.card X - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x => x = x₀)
  simp only [J,Fintype.card_sum,hcard,Fintype.card_fin] at hn
  have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr hx
  refine ⟨n,by omega,⟨v,hv.1,hv.2⟩,z,recover x₀ ?_,?_⟩
  · intro x h
    simpa [Layer.mix,Finset.sum_apply,g] using congrFun e (Sum.inl ⟨x,h⟩)
  intro j
  simpa [Finset.sum_apply,g] using congrFun e (Sum.inr j)

open Lean in
run_cmd do
  for n in #[``recover, ``compress] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
