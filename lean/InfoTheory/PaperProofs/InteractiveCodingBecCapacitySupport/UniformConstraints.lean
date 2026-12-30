import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SubtreeLabels

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

noncomputable def fixedLabelsEquiv {I J : Type*} (f : I → J) (hf : Function.Injective f)
    (b : I → Bool) :
    {x : J → Bool // ∀ i, x (f i) = b i} ≃ ({j : J // j ∉ Set.range f} → Bool) where
  toFun x j := x.val j
  invFun g := ⟨fun j => if h : j ∈ Set.range f then
      b (Classical.choose (show ∃ i : I, f i = j from h)) else g ⟨j,h⟩,
    fun i => by
      have h : f i ∈ Set.range f := ⟨i,rfl⟩
      change (if hj : f i ∈ Set.range f then
        b (Classical.choose (show ∃ k : I, f k = f i from hj)) else g ⟨f i,hj⟩) = b i
      rw [dite_eq_left h, hf (Classical.choose_spec h)]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    change (if h : j ∈ Set.range f then b (Classical.choose h) else x.val j) = x.val j
    split
    · rename_i h
      rw [← x.property (Classical.choose h), Classical.choose_spec h]
    · rfl
  right_inv g := by
    funext j
    dsimp only
    rw [dite_eq_right j.property]

theorem fixedLabels_card {I J : Type*} [Fintype I] [Fintype J] (f : I → J)
    (hf : Function.Injective f) (b : I → Bool) :
    Fintype.card {x : J → Bool // ∀ i, x (f i) = b i} * 2^Fintype.card I =
      Fintype.card (J → Bool) := by
  rw [Fintype.card_congr (fixedLabelsEquiv f hf b)]
  simp only [Fintype.card_fun, Fintype.card_bool, ← pow_add]
  congr 1
  let e : ({j : J // j ∉ Set.range f} ⊕ {j : J // j ∈ Set.range f}) ≃ J :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun j => if h : j ∈ Set.range f then Sum.inr ⟨j,h⟩ else Sum.inl ⟨j,h⟩
      left_inv := by
        rintro (⟨j,hj⟩ | ⟨j,hj⟩) <;> simp [hj]
      right_inv := by
        intro j
        change Sum.elim Subtype.val Subtype.val
          (if h : j ∈ Set.range f then Sum.inr ⟨j,h⟩ else Sum.inl ⟨j,h⟩) = j
        split <;> rfl }
  have hRange : Fintype.card {j : J // j ∈ Set.range f} = Fintype.card I :=
    Fintype.card_congr (Equiv.ofInjective f hf).symm
  simpa only [Fintype.card_sum, hRange] using Fintype.card_congr e

theorem fixedLabels_natCard {I J : Type*} [Finite I] [Finite J] (f : I → J)
    (hf : Function.Injective f) (b : I → Bool) :
    Nat.card {x : J → Bool // ∀ i, x (f i) = b i} * 2^Nat.card I = Nat.card (J → Bool) := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  simp only [Nat.card_eq_fintype_card]
  exact fixedLabels_card f hf b

theorem uniform_constraint_probability {X : Type*} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] :
    (∑ x : X, if P x then (ProbDist.uniform : ProbDist X).pmf x else 0) =
      (Fintype.card {x // P x} : ℝ) / Fintype.card X := by
  rw [← Finset.sum_filter]
  simp [ProbDist.uniform, Fintype.card_subtype, div_eq_mul_inv]

def labelMatches {T : ℕ} {o : ℕ} (z : Fin T → Bool) (x : TreeInput T o) : Prop :=
  ∀ t : {t : Fin T // t.val % 2 = o}, x t (earlierBits z t.val) = z t.val

theorem tree_fixed_label_probability {T : ℕ} (o : ℕ) (z : Fin T → Bool) :
    (∑ x : TreeInput T o,
      if labelMatches z x then (ProbDist.uniform : ProbDist (TreeInput T o)).pmf x else 0) =
      (1/2 : ℝ)^Fintype.card {t : Fin T // t.val % 2 = o} := by
  let I := {t : Fin T // t.val % 2 = o}
  let e := treeLabelsEquiv T o
  let P (x : TreeInput T o) := labelMatches z x
  have hinj : Function.Injective (pathNode z : I → TreeNode T o) := fun _ _ h =>
    congrArg Sigma.fst h
  have he : {x : TreeInput T o // P x} ≃
      {x : TreeNode T o → Bool // ∀ t : I, x (pathNode z t) = z t.val} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  change (∑ x : TreeInput T o, if P x then (ProbDist.uniform : ProbDist (TreeInput T o)).pmf x
    else 0) = _
  rw [uniform_constraint_probability P]
  have hm : Fintype.card {x : TreeInput T o // P x} * 2^Fintype.card I =
      Fintype.card (TreeInput T o) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr he, Nat.card_congr e]
    exact fixedLabels_natCard (pathNode z) hinj (fun t => z t.val)
  have hm' : (Fintype.card {x : TreeInput T o // P x} : ℝ) * (2:ℝ)^Fintype.card I =
      Fintype.card (TreeInput T o) := by exact_mod_cast hm
  have hp : 0 < (Fintype.card (TreeInput T o) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_pow, one_pow, div_eq_div_iff hp.ne' (by positivity : (2:ℝ)^Fintype.card I ≠ 0), one_mul]
  exact hm'

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
