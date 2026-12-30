import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PrefixBlocks

/-! Disjoint, equal-weight Reed–Muller atoms obtained by fixing a prefix. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset
open scoped BigOperators

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

/-- The first coordinates of a Reed–Muller evaluation point. -/
def reservePrefix {t m : ℕ} (h : t ≤ m) (x : BitVector m) : BitVector t :=
  fun i => x (Fin.castLE h i)

theorem reservePrefix_append {t m : ℕ} (a : BitVector t) (y : BitVector m) :
    reservePrefix (show t ≤ t+m by omega) (Fin.append a y) = a := by
  funext i
  exact Fin.append_left a y i

theorem prefixWord_apply_append {t m : ℕ} (a b : BitVector t) (y : BitVector m) (f : Word m) :
    prefixWord b f (Fin.append a y) = if a = b then f y else 0 := by
  change (if (fun i => Fin.append a y (Fin.castAdd m i)) = b then
    f (fun i => Fin.append a y (Fin.natAdd t i)) else 0) = _
  simp only [Fin.append_left, Fin.append_right]

theorem prefixWord_weight {t m : ℕ} (b : BitVector t) (f : Word m) :
    rmWordWeight (prefixWord b f) = rmWordWeight f := by
  classical
  unfold rmWordWeight
  simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← (Fin.appendEquiv t m).sum_comp]
  rw [Fintype.sum_prod_type]
  change (∑ a : BitVector t, ∑ y : BitVector m,
    if prefixWord b f (Fin.append a y) = 1 then (1:ℕ) else 0) = _
  trans ∑ a : BitVector t, if a = b then
    (∑ y : BitVector m, if f y = 1 then (1:ℕ) else 0) else 0
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : a = b <;> simp [prefixWord_apply_append,h]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hne
      simp [hne]
    · simp

theorem prefixWords_disjoint {t m : ℕ} {a b : BitVector t} (hab : a ≠ b)
    (f g : Word m) (x : BitVector (t+m)) : prefixWord a f x = 0 ∨ prefixWord b g x = 0 := by
  classical
  let p : BitVector t := fun i => x (Fin.castAdd m i)
  let y : BitVector m := fun i => x (Fin.natAdd t i)
  have hxy : Fin.append p y = x := Fin.append_castAdd_natAdd
  rw [← hxy, prefixWord_apply_append, prefixWord_apply_append]
  by_cases ha : p = a
  · have hb : p ≠ b := fun h => hab (ha.symm.trans h)
    exact Or.inr (ite_eq_right hb)
  · exact Or.inl (ite_eq_right ha)

/-- The indicator of a prescribed prefix is a degree-at-most-prefix-length
word with weight the full size of the free suffix cube. -/
theorem prefixAtom_mem_and_weight {t m : ℕ} (b : BitVector t) :
    prefixWord b (1 : Word m) ∈ reedMullerCode (t+m) t ∧
      rmWordWeight (prefixWord b (1 : Word m)) = 2^m := by
  have hm : (1 : Word m) ∈ reedMullerCode m 0 := by
    have he : (1 : Word m) = rmMonomial m ∅ := by
      funext x
      simp [rmMonomial]
    rw [he]
    exact Submodule.subset_span ⟨∅,by simp,rfl⟩
  refine ⟨by simpa only [Nat.zero_add] using prefixWord_mem b hm,?_⟩
  rw [prefixWord_weight]
  classical
  simp [rmWordWeight,BitVector,ZMod.card]

/-- One fill atom fixes an outer reserve prefix and a second prefix
inside that block, leaving the final d coordinates free. -/
noncomputable def fillPrefixAtom {t r d : ℕ}
    (p : BitVector t × BitVector r) : Word (t+(r+d)) :=
  prefixWord p.1 (prefixWord p.2 (1 : Word d))

theorem fillPrefixAtom_mem_and_weight {t r d : ℕ} (p : BitVector t × BitVector r) :
    fillPrefixAtom (d := d) p ∈ reedMullerCode (t+(r+d)) (r+t) ∧
      rmWordWeight (fillPrefixAtom (d := d) p) = 2^d := by
  obtain ⟨hm,hw⟩ := prefixAtom_mem_and_weight (m := d) p.2
  exact ⟨prefixWord_mem p.1 hm, by rw [fillPrefixAtom,prefixWord_weight,hw]⟩

theorem fillPrefixAtom_zero_of_ne_outer {t r d : ℕ} (p : BitVector t × BitVector r)
    {a : BitVector t} (h : a ≠ p.1) (y : BitVector (r+d)) :
    fillPrefixAtom p (Fin.append a y) = 0 := by
  simp only [fillPrefixAtom,prefixWord_apply_append,ite_eq_right h]

theorem fillPrefixAtom_zero_of_reservePrefix_ne {t r d : ℕ}
    (p : BitVector t × BitVector r) (x : BitVector (t+(r+d)))
    (h : reservePrefix (show t ≤ t+(r+d) by omega) x ≠ p.1) :
    fillPrefixAtom p x = 0 := by
  change prefixWord p.1 (prefixWord p.2 (1 : Word d)) x = 0
  unfold prefixWord
  exact ite_eq_right h

theorem fillPrefixAtoms_disjoint {t r d : ℕ} {p q : BitVector t × BitVector r}
    (h : p ≠ q) (x : BitVector (t+(r+d))) :
    fillPrefixAtom p x = 0 ∨ fillPrefixAtom q x = 0 := by
  classical
  by_cases houter : p.1 = q.1
  · have hinner : p.2 ≠ q.2 := fun he => h (Prod.ext houter he)
    let a : BitVector t := fun i => x (Fin.castAdd (r+d) i)
    let y : BitVector (r+d) := fun i => x (Fin.natAdd t i)
    have hxy : Fin.append a y = x := Fin.append_castAdd_natAdd
    rw [← hxy]
    by_cases ha : a = p.1
    · have hq := ha.trans houter
      simp only [fillPrefixAtom,prefixWord_apply_append,ite_eq_left ha,ite_eq_left hq]
      exact prefixWords_disjoint hinner (1 : Word d) (1 : Word d) y
    · exact Or.inl (fillPrefixAtom_zero_of_ne_outer p ha y)
  · exact prefixWords_disjoint houter _ _ x

/-- Each fill-reserve block has one atom for each inner prefix. -/
def fillPrefixPool {t r : ℕ} (W : Finset (BitVector t)) : Finset (BitVector t × BitVector r) :=
  W ×ˢ Finset.univ

theorem fillPrefixPool_card {t r : ℕ} (W : Finset (BitVector t)) :
    (fillPrefixPool (r := r) W).card = W.card * 2^r := by
  have h : Fintype.card (BitVector r) = 2^r := by simp [BitVector,ZMod.card]
  rw [fillPrefixPool,Finset.card_product,Finset.card_univ,h]

open Lean in
run_cmd do
  for name in #[``reservePrefix_append, ``prefixWord_apply_append, ``prefixWord_weight, ``prefixWords_disjoint,
      ``prefixAtom_mem_and_weight, ``fillPrefixAtom_mem_and_weight,
      ``fillPrefixAtom_zero_of_ne_outer, ``fillPrefixAtom_zero_of_reservePrefix_ne,
      ``fillPrefixAtoms_disjoint, ``fillPrefixPool_card] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
