import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Supports

/-! The imprimitive wreath product `N ≀ S_m` acting on `m` blocks of width `B`.

Coordinates are `Fin m × Fin B`; the element `(h_0, …, h_{m-1}; π)` of the paper is
`shear π h : (i, a) ↦ (π i, h i a)`. We prove that the base group `N^m` has orbit code
equal to the Cartesian product of the block orbit codes `w_i N`, so that
`P_c(w N^m) = ∏ P_c(w_i N)` and `|w N^m| = ∏ |w_i N|`, and that `P_c(w (N ≀ S_m))` is at
most this product (Lemma 1(1), used in Theorem 5). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open scoped BigOperators

variable {m B : ℕ}

/-- The wreath element `(h_0, …, h_{m-1}; π)`: `(i, a) ↦ (π i, h i a)`. -/
def shear (π : Equiv.Perm (Fin m)) (h : Fin m → Equiv.Perm (Fin B)) :
    Equiv.Perm (Fin m × Fin B) :=
  Equiv.prodShear π h

@[simp] theorem shear_apply (π : Equiv.Perm (Fin m)) (h : Fin m → Equiv.Perm (Fin B))
    (x : Fin m × Fin B) : shear π h x = (π x.1, h x.1 x.2) := rfl

theorem shear_mul (π π' : Equiv.Perm (Fin m)) (h h' : Fin m → Equiv.Perm (Fin B)) :
    shear π h * shear π' h' = shear (π * π') (fun i => h (π' i) * h' i) := by
  ext x <;> rfl

theorem shear_one : shear (1 : Equiv.Perm (Fin m)) (fun _ => (1 : Equiv.Perm (Fin B))) = 1 := by
  ext x <;> rfl

theorem shear_inv (π : Equiv.Perm (Fin m)) (h : Fin m → Equiv.Perm (Fin B)) :
    (shear π h)⁻¹ = shear π⁻¹ (fun i => (h (π⁻¹ i))⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, shear_mul]
  convert shear_one (m := m) (B := B) using 2
  · simp
  · funext i
    simp

/-- The wreath product `N ≀ S_m` as a group of permutations of `Fin m × Fin B`. -/
def wreath (N : Subgroup (Equiv.Perm (Fin B))) : Subgroup (Equiv.Perm (Fin m × Fin B)) where
  carrier := {g | ∃ π h, (∀ i, h i ∈ N) ∧ g = shear π h}
  mul_mem' := by
    rintro _ _ ⟨π, h, hN, rfl⟩ ⟨π', h', hN', rfl⟩
    exact ⟨π * π', _, fun i => N.mul_mem (hN _) (hN' i), shear_mul π π' h h'⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => N.one_mem, shear_one.symm⟩
  inv_mem' := by
    rintro _ ⟨π, h, hN, rfl⟩
    exact ⟨π⁻¹, _, fun i => N.inv_mem (hN _), shear_inv π h⟩

/-- The part of the base group `N^m` supported on the blocks in `s`. -/
def base (N : Subgroup (Equiv.Perm (Fin B))) (s : Finset (Fin m)) :
    Subgroup (Equiv.Perm (Fin m × Fin B)) where
  carrier := {g | ∃ h, (∀ i, h i ∈ N) ∧ (∀ i ∉ s, h i = 1) ∧ g = shear 1 h}
  mul_mem' := by
    rintro _ _ ⟨h, hN, hs, rfl⟩ ⟨h', hN', hs', rfl⟩
    refine ⟨fun i => h i * h' i, fun i => N.mul_mem (hN i) (hN' i), fun i hi => ?_, ?_⟩
    · simp [hs i hi, hs' i hi]
    · rw [shear_mul]; rfl
  one_mem' := ⟨fun _ => 1, fun _ => N.one_mem, fun _ _ => rfl, shear_one.symm⟩
  inv_mem' := by
    rintro _ ⟨h, hN, hs, rfl⟩
    refine ⟨fun i => (h i)⁻¹, fun i => N.inv_mem (hN i), fun i hi => by simp [hs i hi], ?_⟩
    rw [shear_inv]; rfl

theorem mem_base {N : Subgroup (Equiv.Perm (Fin B))} {s : Finset (Fin m)}
    {g : Equiv.Perm (Fin m × Fin B)} :
    g ∈ base N s ↔ ∃ h, (∀ i, h i ∈ N) ∧ (∀ i ∉ s, h i = 1) ∧ g = shear 1 h := Iff.rfl

theorem mem_wreath {N : Subgroup (Equiv.Perm (Fin B))} {g : Equiv.Perm (Fin m × Fin B)} :
    g ∈ wreath N ↔ ∃ π h, (∀ i, h i ∈ N) ∧ g = shear π h := Iff.rfl

theorem base_le_wreath (N : Subgroup (Equiv.Perm (Fin B))) (s : Finset (Fin m)) :
    base N s ≤ wreath N := by
  rintro _ ⟨h, hN, -, rfl⟩
  exact ⟨1, h, hN, rfl⟩

/-- Coordinates of the blocks in `s`. -/
def blocks (s : Finset (Fin m)) : Finset (Fin m × Fin B) :=
  Finset.univ.filter fun x => x.1 ∈ s

theorem mem_blocks {s : Finset (Fin m)} {x : Fin m × Fin B} : x ∈ blocks s ↔ x.1 ∈ s := by
  simp [blocks]

theorem base_le_outsideFix (N : Subgroup (Equiv.Perm (Fin B))) (s : Finset (Fin m)) :
    base N s ≤ outsideFix (blocks s) := by
  rintro _ ⟨h, -, hs, rfl⟩ x hx
  rw [mem_blocks] at hx
  ext <;> simp [hs x.1 hx]

theorem base_insert (N : Subgroup (Equiv.Perm (Fin B))) {i : Fin m} {s : Finset (Fin m)}
    (hi : i ∉ s) : base N (insert i s) = base N {i} ⊔ base N s := by
  apply le_antisymm
  · rintro _ ⟨h, hN, hs, rfl⟩
    have hsplit : shear 1 h =
        shear 1 (fun j => if j = i then h j else 1) * shear 1 (fun j => if j = i then 1 else h j) := by
      rw [shear_mul]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hsplit]
    refine Subgroup.mul_mem _ (Subgroup.mem_sup_left (mem_base.mpr ⟨_, fun j => ?_, fun j hj => ?_, rfl⟩))
      (Subgroup.mem_sup_right (mem_base.mpr ⟨_, fun j => ?_, fun j hj => ?_, rfl⟩))
    · split_ifs
      · exact hN _
      · exact N.one_mem
    · simp only [Finset.mem_singleton] at hj; simp [hj]
    · split_ifs
      · exact N.one_mem
      · exact hN _
    · by_cases hji : j = i
      · simp [hji]
      · simp only [hji, if_false]
        exact hs j (by simp [hji, hj])
  · refine sup_le ?_ ?_
    · rintro _ ⟨h, hN, hs, rfl⟩
      exact ⟨h, hN, fun j hj => hs j (fun h' => hj (by simp at h' ⊢; simp [h'])), rfl⟩
    · rintro _ ⟨h, hN, hs, rfl⟩
      exact ⟨h, hN, fun j hj => hs j (fun h' => hj (Finset.mem_insert_of_mem h')), rfl⟩

/-- The `i`-th block of a word. -/
def blockWord (w : Fin m × Fin B → Bool) (i : Fin m) : Fin B → Bool := fun a => w (i, a)

/-- The coordinates of block `i`, identified with `Fin B`. -/
def blockEquiv (i : Fin m) : {x : Fin m × Fin B // x ∈ blocks {i}} ≃ Fin B where
  toFun x := x.1.2
  invFun a := ⟨(i, a), by simp [mem_blocks]⟩
  left_inv x := by
    obtain ⟨⟨j, a⟩, hx⟩ := x
    have : j = i := by simpa [mem_blocks] using hx
    subst this
    rfl
  right_inv a := rfl

section Success

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

private theorem image_single_eq (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool)
    (i : Fin m) :
    ((orb w (base N {i})).image (rIn (blocks {i}))).map (relabelW (blockEquiv i)).toEmbedding =
      orb (blockWord w i) N := by
  ext u
  simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding, relabelW_apply, mem_orb]
  constructor
  · rintro ⟨c, ⟨x, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h, hN, -, rfl⟩ := mem_base.mp hg
    refine ⟨h i, hN i, ?_⟩
    funext a
    rfl
  · rintro ⟨σ, hσ, rfl⟩
    let h : Fin m → Equiv.Perm (Fin B) := fun j => if j = i then σ else 1
    have hmem : shear 1 h ∈ base N {i} := by
      refine mem_base.mpr ⟨h, fun j => ?_, fun j hj => ?_, rfl⟩
      · simp only [h]; split_ifs
        · exact hσ
        · exact N.one_mem
      · simp only [Finset.mem_singleton] at hj; simp [h, hj]
    refine ⟨rIn (blocks {i}) (w ∘ shear 1 h), ⟨w ∘ shear 1 h, ⟨shear 1 h, hmem, rfl⟩, rfl⟩, ?_⟩
    funext a
    simp [rIn, blockEquiv, blockWord, h]

/-- A single block of the base group: success equals that of the block orbit code. -/
theorem succ_orb_base_single (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool)
    (i : Fin m) :
    succ p hp0 hp1 (Fin m × Fin B) (orb w (base N {i})) =
      succ p hp0 hp1 (Fin B) (orb (blockWord w i) N) := by
  have hne : ((orb w (base N {i})).image (rIn (blocks {i}))).Nonempty :=
    (orb_nonempty _ _).image _
  rw [orb_eq_glue_of_le w (base_le_outsideFix N {i}), succ_glue p hp0 hp1 _ _ _ hne
    (Finset.singleton_nonempty _), succ_singleton, mul_one, ← image_single_eq N w i,
    succ_relabel p hp0 hp1 _ _ hne]

theorem card_orb_base_single (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool)
    (i : Fin m) : (orb w (base N {i})).card = (orb (blockWord w i) N).card := by
  calc (orb w (base N {i})).card
      = (glue (blocks {i}) ((orb w (base N {i})).image (rIn (blocks {i})))
          {rOut (blocks {i}) w}).card :=
        congrArg Finset.card (orb_eq_glue_of_le w (base_le_outsideFix N {i}))
    _ = ((orb w (base N {i})).image (rIn (blocks {i}))).card := by
        rw [card_glue, Finset.card_singleton, mul_one]
    _ = (orb (blockWord w i) N).card := by
        rw [← image_single_eq N w i, Finset.card_map]

private theorem disjoint_blocks {i : Fin m} {s : Finset (Fin m)} (hi : i ∉ s) :
    Disjoint (blocks (B := B) {i}) (blocks s) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_blocks, Finset.mem_singleton] at hx
  rw [mem_blocks, hx] at hx'
  exact hi hx'

/-- **Base-group factorization.** `P_c(w N^s) = ∏_{i ∈ s} P_c(w_i N)` and
`|w N^s| = ∏_{i ∈ s} |w_i N|`. -/
theorem succ_card_orb_base (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool)
    (s : Finset (Fin m)) :
    succ p hp0 hp1 (Fin m × Fin B) (orb w (base N s)) =
        ∏ i ∈ s, succ p hp0 hp1 (Fin B) (orb (blockWord w i) N) ∧
      (orb w (base N s)).card = ∏ i ∈ s, (orb (blockWord w i) N).card := by
  induction s using Finset.induction_on with
  | empty =>
    have hb : base N (∅ : Finset (Fin m)) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨h, -, hs, rfl⟩
      have : h = fun _ => 1 := funext fun j => hs j (Finset.notMem_empty j)
      rw [this, shear_one]
      exact Subgroup.one_mem _
    have horb : orb w (⊥ : Subgroup (Equiv.Perm (Fin m × Fin B))) = {w} := by
      ext x
      rw [mem_orb, Finset.mem_singleton]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        rw [Subgroup.mem_bot.mp hσ]
        rfl
      · rintro rfl
        exact ⟨1, Subgroup.one_mem _, rfl⟩
    rw [hb, horb, succ_singleton, Finset.prod_empty, Finset.prod_empty, Finset.card_singleton]
    exact ⟨rfl, rfl⟩
  | @insert i s hi ih =>
    rw [base_insert N hi, succ_orb_sup w p hp0 hp1 (disjoint_blocks hi)
      (base_le_outsideFix N {i}) (base_le_outsideFix N s),
      card_orb_sup w (disjoint_blocks hi) (base_le_outsideFix N {i}) (base_le_outsideFix N s),
      Finset.prod_insert hi, Finset.prod_insert hi, succ_orb_base_single, card_orb_base_single,
      ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- The wreath orbit code succeeds at most as often as the product of its block codes. -/
theorem succ_orb_wreath_le_prod (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool) :
    succ p hp0 hp1 (Fin m × Fin B) (orb w (wreath N)) ≤
      ∏ i, succ p hp0 hp1 (Fin B) (orb (blockWord w i) N) :=
  (succ_orb_mono p hp0 hp1 w (base_le_wreath N Finset.univ)).trans_eq
    (succ_card_orb_base p hp0 hp1 N w Finset.univ).1

end Success

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
