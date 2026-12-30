import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerModel

/-! Single-letter score identities reusable for finite mixtures of deterministic views. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable {S U X Y Z : Type} [Fintype S] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]

open scoped Classical

theorem given_congr (P : ProbDist Ω) (m : Ω → A) {x : Ω → B} {y : Ω → C}
    (e : ∀ i j, x i = x j ↔ y i = y j) : given P m x = given P m y :=
  le_antisymm (given_le P m fun i j => (e i j).mp) (given_le P m fun i j => (e i j).mpr)

theorem cmi_rv (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (z : Ω → Z) :
    condMutualInfo (P.map fun w => (a w,b w,z w)) =
      given P a z + given P b z - given P (pair a b) z := by
  have e : H P (pair a (pair b z)) = H P (pair (pair a b) z) := by
    apply H_eq
    simp [pair,and_assoc]
  unfold condMutualInfo
  simp only [map_comp_eq, Function.comp_def]
  change H P (pair a z) + H P (pair b z) - H P (pair a (pair b z)) - H P z = _
  rw [e]
  unfold given
  ring

theorem cmi_const (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    condMutualInfo (P.map fun w => (a w,b w,())) = H P a - given P a b := by
  rw [cmi_rv, given_unit, given_unit, given_unit, given]
  ring

theorem view_joint (p : ProbDist S) (v : S → X → Z) (P : ProbDist Ω) (u : Ω → U)
    (a : Ω → A) (b : Ω → B) (x : Ω → X) :
    (simpleAux P u a b x).joint (viewChannel p v) =
      (P.prod p).map fun w => (pack u a b x w.1, w.2, v w.2 (x w.1)) :=
  joint_model p (fun s t => (s,v s t)) _ (fun _ => rfl) P u a b x

theorem given_view (p : ProbDist S) (v : S → X → Z) (P : ProbDist Ω)
    (a : Ω → A) (x : Ω → X) :
    given (P.prod p) (liftRV S a) (fun w => (w.2,v w.2 (x w.1))) =
      ∑ s, p.pmf s * given P a (v s ∘ x) := by
  rw [← given_tag P p a (fun s => v s ∘ x)]
  apply given_congr
  simp [tag,and_comm]

theorem det_info₁ (f : X → Y) (P : ProbDist Ω) (u : Ω → U) (a : Ω → A)
    (b : Ω → B) (x : Ω → X) :
    info₁ (detChannel f) (simpleAux P u a b x) =
      H P (pair u a) - given P (pair u a) (f ∘ x) := by
  erw [info₁, joint_det, map_comp_eq]
  exact cmi_const P (pair u a) (f ∘ x)

theorem view_info₁ (p : ProbDist S) (v : S → X → Z) (P : ProbDist Ω) (u : Ω → U)
    (a : Ω → A) (b : Ω → B) (x : Ω → X) :
    info₁ (viewChannel p v) (simpleAux P u a b x) =
      H P (pair u a) - ∑ s, p.pmf s * given P (pair u a) (v s ∘ x) := by
  erw [info₁, view_joint, map_comp_eq, ← H_lift P p, ← given_view]
  exact cmi_const (P.prod p) (liftRV S (pair u a)) (fun w => (w.2,v w.2 (x w.1)))

theorem det_info₂ (f : X → Y) (P : ProbDist Ω) (u : Ω → U) (a : Ω → A)
    (b : Ω → B) (x : Ω → X) :
    info₂ (detChannel f) (simpleAux P u a b x) =
      H P (pair u b) - given P (pair u b) (f ∘ x) := by
  erw [info₂, joint_det, map_comp_eq]
  exact cmi_const P (pair u b) (f ∘ x)

theorem view_info₂ (p : ProbDist S) (v : S → X → Z) (P : ProbDist Ω) (u : Ω → U)
    (a : Ω → A) (b : Ω → B) (x : Ω → X) :
    info₂ (viewChannel p v) (simpleAux P u a b x) =
      H P (pair u b) - ∑ s, p.pmf s * given P (pair u b) (v s ∘ x) := by
  erw [info₂, view_joint, map_comp_eq, ← H_lift P p, ← given_view]
  exact cmi_const (P.prod p) (liftRV S (pair u b)) (fun w => (w.2,v w.2 (x w.1)))

theorem view_penalty (p : ProbDist S) (v : S → X → Z) (P : ProbDist Ω) (u : Ω → U)
    (a : Ω → A) (b : Ω → B) (x : Ω → X) :
    penalty (viewChannel p v) (simpleAux P u a b x) =
      ∑ s, p.pmf s * (given P a (pair u (v s ∘ x)) + given P b (pair u (v s ∘ x))
        - given P (pair a b) (pair u (v s ∘ x))) := by
  erw [penalty, privateLaw, view_joint, map_comp_eq]
  let f := fun w : Ω × S => ((),u w.1,w.2,v w.2 (x w.1))
  have g : ∀ {T : Type} [Fintype T] (d : Ω → T),
      given (P.prod p) (liftRV S d) f =
      ∑ s, p.pmf s * given P d (pair u (v s ∘ x)) := by
    intro T _ d
    rw [← given_tag P p d (fun s => pair u (v s ∘ x))]
    apply given_congr
    simp [tag,pair,f,and_assoc,and_left_comm,and_comm]
  change condMutualInfo ((P.prod p).map fun w => (liftRV S a w, liftRV S b w, f w)) = _
  rw [cmi_rv, g, g]
  have d : pair (liftRV S a) (liftRV S b) = liftRV S (pair a b) := rfl
  rw [d, g]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

run_cmd do
  for result in #[``given_congr, ``cmi_rv, ``cmi_const, ``view_joint, ``given_view, ``det_info₁, ``view_info₁, ``det_info₂, ``view_info₂, ``view_penalty] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
