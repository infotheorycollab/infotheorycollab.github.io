import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.PathCoordinates

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

abbrev TreeNode (T owner : ℕ) :=
  Σ t : {t : Fin T // t.val % 2 = owner}, Fin t.val.val → Bool

def TreeInput.labels {T owner : ℕ} (x : TreeInput T owner) (v : TreeNode T owner) : Bool :=
  x v.1 v.2

def pathNode {T owner : ℕ} (p : Fin T → Bool) (t : {t : Fin T // t.val % 2 = owner}) :
    TreeNode T owner :=
  ⟨t, earlierBits p t.val⟩

/-- All labels in one child subtree of the node reached just before position
`m`. The root of the child subtree itself is included. -/
def ChildSubtree {T owner : ℕ} (p : Fin T → Bool) (m : Fin T) (bit : Bool) :
    Set (TreeNode T owner) :=
  {v | ∃ hd : m.val < v.1.val.val,
    v.2 ⟨m.val,hd⟩ = bit ∧
    ∀ j : Fin m.val, v.2 (Fin.castLE hd.le j) = p (Fin.castLE m.isLt.le j)}

def SiblingSubtree {T owner : ℕ} (p : Fin T → Bool) (m : Fin T) : Set (TreeNode T owner) :=
  ChildSubtree p m (!(p m))

private theorem bool_ne_its_not (a : Bool) : a ≠ !a := by
  intro h
  cases a <;> contradiction

theorem pathNode_outside_sibling {T owner : ℕ} (p : Fin T → Bool) (m : Fin T)
    (t : {t : Fin T // t.val % 2 = owner}) : pathNode p t ∉ SiblingSubtree p m := by
  rintro ⟨h, hbit, _⟩
  change p (Fin.castLE t.val.isLt.le ⟨m.val,h⟩) = !(p m) at hbit
  have he : Fin.castLE t.val.isLt.le ⟨m.val,h⟩ = m := Fin.ext rfl
  rw [he] at hbit
  exact bool_ne_its_not (p m) hbit

theorem siblingSubtrees_disjoint {T owner : ℕ} (p : Fin T → Bool) {m k : Fin T}
    (hmk : m ≠ k) : Disjoint (SiblingSubtree (owner := owner) p m) (SiblingSubtree p k) := by
  have step {m k : Fin T} (hmk : m < k) :
      Disjoint (SiblingSubtree (owner := owner) p m) (SiblingSubtree p k) := by
    apply Set.disjoint_left.mpr
    intro v ⟨hm, hmbit, _⟩ ⟨hk, _, hprefix⟩
    have hh := hprefix (⟨m.val,hmk⟩ : Fin k.val)
    change v.2 ⟨m.val,hm⟩ = p m at hh
    change v.2 ⟨m.val,hm⟩ = !(p m) at hmbit
    rw [hh] at hmbit
    exact bool_ne_its_not (p m) hmbit
  rcases lt_or_gt_of_ne hmk with h | h
  · exact step h
  · exact (step h).symm

def treeLabelsEquiv (T owner : ℕ) : TreeInput T owner ≃ (TreeNode T owner → Bool) where
  toFun := TreeInput.labels
  invFun f t v := f ⟨t,v⟩
  left_inv _ := rfl
  right_inv x := by funext v; cases v; rfl

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
