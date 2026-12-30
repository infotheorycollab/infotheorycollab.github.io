import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Lean.Util.CollectAxioms

/-! Geometry of the triangle recovery. Directions are stored parallel classes,
and the intercept is the label of the unique line in that class through a point.
Only the orthogonal-array property of two different classes is needed. -/
namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle

variable {X D B : Type*} (f : D → X → B)

def Plane : Prop := ∀ i j, i ≠ j → ∀ u v, ∃! x, f i x = u ∧ f j x = v

theorem unique (h : Plane f) {i j : D} (ij : i ≠ j) {x y : X}
    (a : f i x = f i y) (b : f j x = f j y) : x = y :=
  (h i j ij (f i y) (f j y)).unique ⟨a,b⟩ ⟨rfl,rfl⟩

open scoped Classical
noncomputable def bit (p : Prop) : ZMod 2 := if p then 1 else 0

/-- The actual three-line cancellation rule, including the target toggle. -/
noncomputable def tri (a b c : D) (Q Vb Vc : X) (x : X) : ZMod 2 :=
  bit (f a x = f a Q) + bit (f b x = f b Vc) + bit (f c x = f c Vb) + bit (x = Q)

def forced (a b c : D) (Q Va Vb Vc : X) : Set X :=
  {x | (f a x = f a Q ∨ f b x = f b Vc ∨ f c x = f c Vb) ∧
    x ≠ Va ∧ x ≠ Vb ∧ x ≠ Vc ∧ x ≠ Q}

def reads (d : D) (P : X) : Set X := {x | f d x = f d P ∧ x ≠ P}

private theorem cancel : (1 : ZMod 2) + 1 = 0 := by decide

theorem triangle (h : Plane f) {a b c : D} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {P Q : X} (ha : f a P ≠ f a Q) (hb : f b P ≠ f b Q) (hc : f c P ≠ f c Q) :
    ∃ Vb Vc Va : X,
      (f a Vb = f a Q ∧ f b Vb = f b P) ∧
      (f a Vc = f a Q ∧ f c Vc = f c P) ∧
      (f b Va = f b Vc ∧ f c Va = f c Vb) ∧
      ([(b,f b P),(c,f c P),(a,f a Q),(b,f b Vc),(c,f c Vb)] : List (D × B)).Nodup ∧
      (∀ x, tri f a b c Q Vb Vc x = 1 ↔ x ∈ forced f a b c Q Va Vb Vc) ∧
      ([{P},{Q}, reads f b P, reads f c P, forced f a b c Q Va Vb Vc] :
        List (Set X)).Pairwise Disjoint := by
  obtain ⟨Vb, ⟨ab₁,bb⟩, _⟩ := h a b ab (f a Q) (f b P)
  obtain ⟨Vc, ⟨ac₁,cc⟩, _⟩ := h a c ac (f a Q) (f c P)
  obtain ⟨Va, ⟨ba,ca⟩, _⟩ := h b c bc (f b Vc) (f c Vb)
  have ubc := @unique X D B f h b c bc
  have uab := @unique X D B f h a b ab
  have uac := @unique X D B f h a c ac
  have noB : f b Vc ≠ f b P := fun e => ha ((congrArg (f a) (ubc e cc)).symm.trans ac₁)
  have noC : f c Vb ≠ f c P := fun e => ha ((congrArg (f a) (ubc bb e)).symm.trans ab₁)
  have qa : f a Va ≠ f a Q := by
    intro e
    have := uab (e.trans ac₁.symm) ba
    grind
  have qb : f b Q ≠ f b Vc := by
    intro e
    have := uab ac₁.symm e
    grind
  have qc : f c Q ≠ f c Vb := by
    intro e
    have := uac ab₁.symm e
    grind
  refine ⟨Vb,Vc,Va,⟨ab₁,bb⟩,⟨ac₁,cc⟩,⟨ba,ca⟩,?_,?_,?_⟩
  · simp [List.nodup_cons, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc,
      Ne.symm noB, Ne.symm noC]
  · intro x
    have abx : f a x = f a Q → f b x = f b Vc → x = Vc :=
      fun e => uab (e.trans ac₁.symm)
    have acx : f a x = f a Q → f c x = f c Vb → x = Vb :=
      fun e => uac (e.trans ab₁.symm)
    have bcx : f b x = f b Vc → f c x = f c Vb → x = Va :=
      fun e g => ubc (e.trans ba.symm) (g.trans ca.symm)
    simp only [tri, bit, forced, Set.mem_ofPred_eq]
    split_ifs <;> simp only [zero_add, add_zero, cancel] <;> grind
  · have intersect (x : X) : f b x = f b P → f c x = f c P → x = P := ubc
    have i₁ (x : X) : f b x = f b P → f a x = f a Q → x = Vb :=
      fun e g => uab (g.trans ab₁.symm) (e.trans bb.symm)
    have i₂ (x : X) : f c x = f c P → f a x = f a Q → x = Vc :=
      fun e g => uac (g.trans ac₁.symm) (e.trans cc.symm)
    have i₃ (x : X) : f b x = f b P → f c x = f c Vb → x = Vb :=
      fun e => ubc (e.trans bb.symm)
    have i₄ (x : X) : f c x = f c P → f b x = f b Vc → x = Vc :=
      fun e g => ubc g (e.trans cc.symm)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.disjoint_left,
      reads, forced, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    grind

end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle

open Lean InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle in
run_cmd do
  for decl in [``triangle, ``unique] do
    let axs ← collectAxioms decl
    unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Untrusted axioms for {decl}: {axs}"
