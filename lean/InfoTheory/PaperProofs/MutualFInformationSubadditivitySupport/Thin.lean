import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Direction

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X : Type} [Fintype X]

theorem omit_zero (u : X → ℝ) (i : X) (h : u i = 0) :
    (∑ x : {x : X // x ≠ i}, u x) = ∑ x, u x := by
  have he : (∑ x : {x : X // ¬x ≠ i}, u x) = 0 := by
    exact Finset.sum_eq_zero fun x _ => by rw [not_not.mp x.property,h]
  have e := Fintype.sum_subtype_add_sum_subtype (fun x => x ≠ i) u
  rw [he,add_zero] at e
  exact e

theorem thin_step (p : Law X) (A B j : X → ℝ) (hx : 4 < Fintype.card X) :
    ∃ (i : X) (q : Law {x : X // x ≠ i}), q.E (fun x => A x) = p.E A ∧
      q.E (fun x => B x) = p.E B ∧ q.E (fun x => A x * B x) = cross p A B ∧
      p.E j ≤ q.E (fun x => j x) := by
  obtain ⟨z,hz,ha,hb,hab,hj,hin⟩ := direction hx A B j
  obtain ⟨t,ht,hn,i,hi⟩ := move p z hin
  let q : Law {x : X // x ≠ i} := {
    w := fun x => p.w x+t*z x
    nn := fun x => hn x
    total := by
      rw [omit_zero (fun x => p.w x+t*z x) i hi,
        Finset.sum_add_distrib, ← Finset.mul_sum,hz,p.total]
      ring }
  have e (v : X → ℝ) : q.E (fun x => v x) = p.E v + t * (∑ x, z x*v x) := by
    change (∑ x : {x : X // x ≠ i}, (p.w x+t*z x)*v x) = _
    rw [omit_zero (fun x => (p.w x+t*z x)*v x) i (by rw [hi,zero_mul])]
    simp only [Law.E,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  refine ⟨i,q,?_,?_,?_,?_⟩
  · simp [e A,ha]
  · simp [e B,hb]
  · rw [e (fun x => A x*B x),hab,mul_zero,add_zero]; rfl
  · rw [e j]
    exact le_add_of_nonneg_right (mul_nonneg ht hj)

theorem thin (p : Law X) (A B j : X → ℝ) :
    ∃ (U : Type) (inst : Fintype U) (q : Law U) (a : U → X), Fintype.card U ≤ 4 ∧
      q.E (fun x => A (a x)) = p.E A ∧ q.E (fun x => B (a x)) = p.E B ∧
      q.E (fun x => A (a x)*B (a x)) = cross p A B ∧ p.E j ≤ q.E (fun x => j (a x)) := by
  generalize he : Fintype.card X = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases h : Fintype.card X ≤ 4
    · exact ⟨X,_,p,id,h,rfl,rfl,rfl,le_rfl⟩
    obtain ⟨i,q,ha,hb,hab,hj⟩ := thin_step p A B j (by omega)
    have hlt : Fintype.card {x : X // x ≠ i} < n :=
      he ▸ Fintype.card_subtype_lt (p := fun x => x ≠ i) (x := i) (by simp)
    obtain ⟨U,inst,r,b,hu,hu₁,hu₂,hu₃,hu₄⟩ := ih _ hlt q (fun x => A x)
      (fun x => B x) (fun x => j x) rfl
    exact ⟨U,inst,r,fun x => (b x).val,hu,hu₁.trans ha,hu₂.trans hb,hu₃.trans hab,
      hj.trans hu₄⟩

open Lean in
run_cmd do
  for n in #[``omit_zero, ``thin_step, ``thin] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
