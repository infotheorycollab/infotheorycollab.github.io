import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveZeroFace
import Mathlib.Data.List.OfFn

/-! # Computed numerical parameters of a rational source-coding instance -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Least strictly positive entry, with an arbitrary positive fallback for an empty support.
The fallback never constrains the nonempty-support case. -/
def leastPositiveOrOne (entries : List ℚ) : ℚ :=
  ((entries.filter fun a => decide (0 < a)).min?).getD 1

theorem leastPositiveOrOne_pos (entries : List ℚ) : 0 < leastPositiveOrOne entries := by
  unfold leastPositiveOrOne
  cases h : (entries.filter fun a => decide (0 < a)).min? with
  | none => norm_num
  | some a => simpa using (List.mem_filter.mp (List.min?_mem h)).2

theorem leastPositiveOrOne_le {entries : List ℚ} {a : ℚ} (ha : a ∈ entries) (hpos : 0 < a) :
    leastPositiveOrOne entries ≤ a := by
  unfold leastPositiveOrOne
  let keep := entries.filter fun q => decide (0 < q)
  have ha' : a ∈ keep := List.mem_filter.mpr ⟨ha, by simpa⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem ha')
  change keep.min?.getD 1 ≤ a
  rw [hb]
  exact (List.min?_eq_some_iff.mp hb).2 a ha'

/-- Flatten a finite table in a fixed row order. -/
def rationalTableEntries {k l : ℕ} (f : Fin k → Fin l → ℚ) : List ℚ :=
  (List.ofFn fun i => List.ofFn (f i)).flatten

theorem mem_rationalTableEntries {k l : ℕ} (f : Fin k → Fin l → ℚ) (i : Fin k) (j : Fin l) :
    f i j ∈ rationalTableEntries f := by
  unfold rationalTableEntries
  exact List.mem_flatten.mpr ⟨List.ofFn (f i), List.mem_ofFn.mpr ⟨i, rfl⟩,
    List.mem_ofFn.mpr ⟨j, rfl⟩⟩

/-- The two-letter law and distortion data, in exact rational form. -/
structure RationalTwoWayInput where
  k : ℕ
  l : ℕ
  p : Fin k × Fin l → ℚ
  d₁ : Fin k → Fin k → ℚ
  d₂ : Fin l → Fin l → ℚ
  D : ℚ × ℚ
  tolerance : ℚ

namespace RationalTwoWayInput

def pmin (I : RationalTwoWayInput) : ℚ :=
  leastPositiveOrOne (rationalTableEntries (fun x y => I.p (x, y)))

def activeDistortions (I : RationalTwoWayInput) : List ℚ :=
  (if I.D.1 = 0 then rationalTableEntries I.d₁ else []) ++
    (if I.D.2 = 0 then rationalTableEntries I.d₂ else [])

def dmin (I : RationalTwoWayInput) : ℚ :=
  leastPositiveOrOne I.activeDistortions

def Dmax (I : RationalTwoWayInput) : ℚ :=
  ((0 :: rationalTableEntries I.d₁ ++ rationalTableEntries I.d₂).max?).getD 0

/-- The positive original threshold, if present, or a positive distortion scale otherwise. -/
def relaxationCap (I : RationalTwoWayInput) : ℚ :=
  if I.D.1 = 0 then
    if I.D.2 = 0 then I.dmin else I.D.2
  else I.D.1

theorem pmin_pos (I : RationalTwoWayInput) : 0 < I.pmin := leastPositiveOrOne_pos _
theorem dmin_pos (I : RationalTwoWayInput) : 0 < I.dmin := leastPositiveOrOne_pos _

theorem pmin_le (I : RationalTwoWayInput) (x : Fin I.k) (y : Fin I.l) (hp : 0 < I.p (x, y)) :
    I.pmin ≤ I.p (x, y) :=
  leastPositiveOrOne_le (mem_rationalTableEntries (fun i j => I.p (i, j)) x y) hp

theorem dmin_le₁ (I : RationalTwoWayInput) (x x' : Fin I.k)
    (hD : I.D.1 = 0) (hp : 0 < I.d₁ x x') : I.dmin ≤ I.d₁ x x' := by
  apply leastPositiveOrOne_le _ hp
  unfold activeDistortions
  rw [if_pos hD]
  exact List.mem_append.mpr (Or.inl (mem_rationalTableEntries I.d₁ x x'))

theorem dmin_le₂ (I : RationalTwoWayInput) (y y' : Fin I.l)
    (hD : I.D.2 = 0) (hp : 0 < I.d₂ y y') : I.dmin ≤ I.d₂ y y' := by
  apply leastPositiveOrOne_le _ hp
  unfold activeDistortions
  rw [if_pos hD]
  exact List.mem_append.mpr (Or.inr (mem_rationalTableEntries I.d₂ y y'))

private theorem le_Dmax (I : RationalTwoWayInput) {a : ℚ}
    (ha : a ∈ 0 :: rationalTableEntries I.d₁ ++ rationalTableEntries I.d₂) : a ≤ I.Dmax := by
  unfold Dmax
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem ha)
  rw [hb]
  exact (List.max?_eq_some_iff.mp hb).2 a ha

theorem Dmax_nonneg (I : RationalTwoWayInput) : 0 ≤ I.Dmax :=
  I.le_Dmax (by simp)

theorem distortion₁_le (I : RationalTwoWayInput) (x x' : Fin I.k) : I.d₁ x x' ≤ I.Dmax :=
  I.le_Dmax (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (mem_rationalTableEntries I.d₁ x x'))))

theorem distortion₂_le (I : RationalTwoWayInput) (y y' : Fin I.l) : I.d₂ y y' ≤ I.Dmax :=
  I.le_Dmax (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (mem_rationalTableEntries I.d₂ y y'))))

theorem relaxationCap_pos (I : RationalTwoWayInput) (hD : 0 ≤ I.D) : 0 < I.relaxationCap := by
  unfold relaxationCap
  split_ifs with h1 h2
  · exact I.dmin_pos
  · exact lt_of_le_of_ne hD.2 (Ne.symm h2)
  · exact lt_of_le_of_ne hD.1 (Ne.symm h1)

end RationalTwoWayInput

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
