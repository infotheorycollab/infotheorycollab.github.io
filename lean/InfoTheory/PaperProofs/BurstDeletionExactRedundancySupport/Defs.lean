import Mathlib

/-!
# Core Definitions for Burst-Deletion Exact Redundancy

Defines $q$-ary words, exact-$s$ burst-deletion balls $D_s(x)$, run counts $R(y)$,
distance-$s$ inequality counts, exact-$b$, two-length $\{b-1, b\}$, and variable-length
$\le b$ burst-deletion (and insertion) codes, optimal code sizes $B_{q,b}(n)$,
$B_{q,\{b-1,b\}}(n)$, $B_{q,\le b}(n)$, and optimal base-2 bit redundancies.
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

/-- A $q$-ary word of length $n$, zero-indexed. -/
abbrev Word (q n : ℕ) := Fin n → Fin q

/-- Delete the contiguous burst `[p, p + s)` from `x : Word q n`. -/
def burstDelete {q n : ℕ} (s : ℕ) (x : Word q n) (p : ℕ) (hp : p + s ≤ n) : Word q (n - s) :=
  fun i => if h : i.val < p then x ⟨i.val, by omega⟩ else x ⟨i.val + s, by omega⟩

/-- The exact-$s$ burst-deletion ball `D_s(x)` of `x : Word q n`. -/
def burstDelBall {q n : ℕ} (s : ℕ) (x : Word q n) : Finset (Word q (n - s)) :=
  if hs : s ≤ n then
    (Finset.univ : Finset (Fin (n - s + 1))).image
      (fun p => burstDelete s x p.val (by omega))
  else ∅

/-- Size `d_s(x) = |D_s(x)|` of the exact-$s$ burst-deletion ball. -/
def dBallSize {q n : ℕ} (s : ℕ) (x : Word q n) : ℕ :=
  (burstDelBall s x).card

/-- Number of indices `0 ≤ i < n - s` with `x_i ≠ x_{i+s}`. -/
def distNeqCount {q n : ℕ} (s : ℕ) (x : Word q n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - s) =>
    x ⟨i.val, by omega⟩ ≠ x ⟨i.val + s, by omega⟩)).card

/-- Number of ordinary runs `R(y) = 1 + #{0 ≤ i < ℓ - 1 | y_i ≠ y_{i+1}}`. -/
def runCount {q ℓ : ℕ} (y : Word q ℓ) : ℕ :=
  1 + (Finset.univ.filter (fun i : Fin (ℓ - 1) =>
    y ⟨i.val, by omega⟩ ≠ y ⟨i.val + 1, by omega⟩)).card

lemma mem_burstDelBall {q n : ℕ} {s : ℕ} (hs : s ≤ n) (x : Word q n) (y : Word q (n - s)) :
    y ∈ burstDelBall s x ↔ ∃ (p : ℕ) (hp : p + s ≤ n), burstDelete s x p hp = y := by
  simp only [burstDelBall, dite_eq_left hs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val, by omega, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, by omega⟩, rfl⟩

lemma burstDelete_mem_burstDelBall {q n : ℕ} {s : ℕ} (x : Word q n) (p : ℕ) (hp : p + s ≤ n) :
    burstDelete s x p hp ∈ burstDelBall s x := by
  rw [mem_burstDelBall (by omega)]
  exact ⟨p, hp, rfl⟩

/-- A code `C ⊆ Σ_q^n` corrects a burst of exactly `b` deletions. -/
def IsExactBurstCode {q n : ℕ} (b : ℕ) (C : Finset (Word q n)) : Prop :=
  ∀ x ∈ C, ∀ z ∈ C, x ≠ z → Disjoint (burstDelBall b x) (burstDelBall b z)

/-- A code `C ⊆ Σ_q^n` corrects both exact-`b` and exact-`(b-1)` burst deletions. -/
def IsTwoLengthBurstCode {q n : ℕ} (b : ℕ) (C : Finset (Word q n)) : Prop :=
  IsExactBurstCode b C ∧ IsExactBurstCode (b - 1) C

/-- A code `C ⊆ Σ_q^n` corrects any variable-length burst of `1 ≤ s ≤ b` deletions. -/
def IsVarBurstCode {q n : ℕ} (b : ℕ) (C : Finset (Word q n)) : Prop :=
  ∀ s, 1 ≤ s → s ≤ b → IsExactBurstCode s C

/-- `w : Word q (n + s)` is obtained from `x : Word q n` by inserting a contiguous burst
    of `s` symbols at position `p ≤ n`. -/
def IsBurstInsertAt {q n s : ℕ} (x : Word q n) (w : Word q (n + s)) (p : ℕ) : Prop :=
  p ≤ n ∧ ∀ i : Fin n,
    x i = if i.val < p then w ⟨i.val, by omega⟩ else w ⟨i.val + s, by omega⟩

/-- A code `C ⊆ Σ_q^n` corrects any variable-length burst of `1 ≤ s ≤ b` insertions. -/
def IsVarBurstInsertCode {q n : ℕ} (b : ℕ) (C : Finset (Word q n)) : Prop :=
  ∀ s, 1 ≤ s → s ≤ b → ∀ x ∈ C, ∀ z ∈ C, x ≠ z →
    ∀ w : Word q (n + s), ¬ ((∃ p, IsBurstInsertAt x w p) ∧ (∃ r, IsBurstInsertAt z w r))

lemma IsVarBurstCode.toTwoLength {q n b : ℕ} (hb : 2 ≤ b) {C : Finset (Word q n)}
    (hC : IsVarBurstCode b C) : IsTwoLengthBurstCode b C :=
  ⟨hC b (by omega) le_rfl, hC (b - 1) (by omega) (by omega)⟩

lemma IsTwoLengthBurstCode.toExact {q n b : ℕ} {C : Finset (Word q n)}
    (hC : IsTwoLengthBurstCode b C) : IsExactBurstCode b C :=
  hC.1

/-- Maximum size `B_{q,b}(n)` of an exact-`b` burst-deletion code in `Σ_q^n`. -/
noncomputable def maxExactBurstCodeSize (q b n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ C : Finset (Word q n), IsExactBurstCode b C ∧ C.card = k }

/-- Maximum size `B_{q,{b-1,b}}(n)` of a `{b-1,b}` burst-deletion code in `Σ_q^n`. -/
noncomputable def maxTwoLengthBurstCodeSize (q b n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ C : Finset (Word q n), IsTwoLengthBurstCode b C ∧ C.card = k }

/-- Maximum size `B_{q,≤b}(n)` of a variable-length `≤ b` burst-deletion code in `Σ_q^n`. -/
noncomputable def maxVarBurstCodeSize (q b n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ C : Finset (Word q n), IsVarBurstCode b C ∧ C.card = k }

lemma card_word_finset_le {q n : ℕ} (C : Finset (Word q n)) : C.card ≤ q ^ n := by
  calc C.card ≤ Fintype.card (Word q n) := Finset.card_le_univ C
    _ = q ^ n := by simp [Word]

lemma bddAbove_exactBurstSizes (q b n : ℕ) :
    BddAbove { k : ℕ | ∃ C : Finset (Word q n), IsExactBurstCode b C ∧ C.card = k } :=
  ⟨q ^ n, by rintro k ⟨C, _, rfl⟩; exact card_word_finset_le C⟩

lemma bddAbove_twoLengthBurstSizes (q b n : ℕ) :
    BddAbove { k : ℕ | ∃ C : Finset (Word q n), IsTwoLengthBurstCode b C ∧ C.card = k } :=
  ⟨q ^ n, by rintro k ⟨C, _, rfl⟩; exact card_word_finset_le C⟩

lemma bddAbove_varBurstSizes (q b n : ℕ) :
    BddAbove { k : ℕ | ∃ C : Finset (Word q n), IsVarBurstCode b C ∧ C.card = k } :=
  ⟨q ^ n, by rintro k ⟨C, _, rfl⟩; exact card_word_finset_le C⟩

lemma card_le_maxExactBurstCodeSize {q b n : ℕ} {C : Finset (Word q n)}
    (hC : IsExactBurstCode b C) : C.card ≤ maxExactBurstCodeSize q b n :=
  le_csSup (bddAbove_exactBurstSizes q b n) ⟨C, hC, rfl⟩

lemma card_le_maxTwoLengthBurstCodeSize {q b n : ℕ} {C : Finset (Word q n)}
    (hC : IsTwoLengthBurstCode b C) : C.card ≤ maxTwoLengthBurstCodeSize q b n :=
  le_csSup (bddAbove_twoLengthBurstSizes q b n) ⟨C, hC, rfl⟩

lemma card_le_maxVarBurstCodeSize {q b n : ℕ} {C : Finset (Word q n)}
    (hC : IsVarBurstCode b C) : C.card ≤ maxVarBurstCodeSize q b n :=
  le_csSup (bddAbove_varBurstSizes q b n) ⟨C, hC, rfl⟩

lemma exists_maxExactBurstCode (q b n : ℕ) :
    ∃ C : Finset (Word q n), IsExactBurstCode b C ∧ C.card = maxExactBurstCodeSize q b n := by
  have hne : { k : ℕ | ∃ C : Finset (Word q n), IsExactBurstCode b C ∧ C.card = k }.Nonempty :=
    ⟨0, ∅, by simp [IsExactBurstCode], rfl⟩
  exact Nat.sSup_mem hne (bddAbove_exactBurstSizes q b n)

lemma exists_maxTwoLengthBurstCode (q b n : ℕ) :
    ∃ C : Finset (Word q n), IsTwoLengthBurstCode b C ∧ C.card = maxTwoLengthBurstCodeSize q b n := by
  have hne : { k : ℕ | ∃ C : Finset (Word q n), IsTwoLengthBurstCode b C ∧ C.card = k }.Nonempty :=
    ⟨0, ∅, ⟨by simp [IsExactBurstCode], by simp [IsExactBurstCode]⟩, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_twoLengthBurstSizes q b n)

lemma exists_maxVarBurstCode (q b n : ℕ) :
    ∃ C : Finset (Word q n), IsVarBurstCode b C ∧ C.card = maxVarBurstCodeSize q b n := by
  have hne : { k : ℕ | ∃ C : Finset (Word q n), IsVarBurstCode b C ∧ C.card = k }.Nonempty :=
    ⟨0, ∅, by intro _ _ _; simp [IsExactBurstCode], rfl⟩
  exact Nat.sSup_mem hne (bddAbove_varBurstSizes q b n)

lemma maxExactBurstCodeSize_pos {q b n : ℕ} (hq : 1 ≤ q) :
    1 ≤ maxExactBurstCodeSize q b n := by
  let x0 : Word q n := fun _ => ⟨0, by omega⟩
  have hC : IsExactBurstCode b ({x0} : Finset (Word q n)) := by
    intro x hx z hz hxz
    simp only [Finset.mem_singleton] at hx hz
    exact absurd (hx.trans hz.symm) hxz
  simpa using card_le_maxExactBurstCodeSize hC

lemma maxTwoLengthBurstCodeSize_pos {q b n : ℕ} (hq : 1 ≤ q) :
    1 ≤ maxTwoLengthBurstCodeSize q b n := by
  let x0 : Word q n := fun _ => ⟨0, by omega⟩
  have hC : IsTwoLengthBurstCode b ({x0} : Finset (Word q n)) := by
    refine ⟨?_, ?_⟩
    · intro x hx z hz hxz
      simp only [Finset.mem_singleton] at hx hz
      exact absurd (hx.trans hz.symm) hxz
    · intro x hx z hz hxz
      simp only [Finset.mem_singleton] at hx hz
      exact absurd (hx.trans hz.symm) hxz
  simpa using card_le_maxTwoLengthBurstCodeSize hC

lemma maxVarBurstCodeSize_pos {q b n : ℕ} (hq : 1 ≤ q) :
    1 ≤ maxVarBurstCodeSize q b n := by
  let x0 : Word q n := fun _ => ⟨0, by omega⟩
  have hC : IsVarBurstCode b ({x0} : Finset (Word q n)) := by
    intro _ _ _ x hx z hz hxz
    simp only [Finset.mem_singleton] at hx hz
    exact absurd (hx.trans hz.symm) hxz
  simpa using card_le_maxVarBurstCodeSize hC

lemma maxVarBurstCodeSize_le_twoLength {q b n : ℕ} (hb : 2 ≤ b) :
    maxVarBurstCodeSize q b n ≤ maxTwoLengthBurstCodeSize q b n := by
  obtain ⟨C, hC, hcard⟩ := exists_maxVarBurstCode q b n
  rw [← hcard]
  exact card_le_maxTwoLengthBurstCodeSize (hC.toTwoLength hb)

lemma maxTwoLengthBurstCodeSize_le_exact {q b n : ℕ} :
    maxTwoLengthBurstCodeSize q b n ≤ maxExactBurstCodeSize q b n := by
  obtain ⟨C, hC, hcard⟩ := exists_maxTwoLengthBurstCode q b n
  rw [← hcard]
  exact card_le_maxExactBurstCodeSize hC.toExact

/-- Optimal exact-`b` burst-deletion redundancy in bits: `n log₂ q - log₂ B_{q,b}(n)`. -/
noncomputable def exactBurstRedundancy (q b n : ℕ) : ℝ :=
  (n : ℝ) * Real.logb 2 q - Real.logb 2 (maxExactBurstCodeSize q b n)

/-- Optimal `{b-1, b}` burst-deletion redundancy in bits. -/
noncomputable def twoLengthBurstRedundancy (q b n : ℕ) : ℝ :=
  (n : ℝ) * Real.logb 2 q - Real.logb 2 (maxTwoLengthBurstCodeSize q b n)

/-- Optimal variable-length `≤ b` burst-deletion redundancy in bits. -/
noncomputable def varBurstRedundancy (q b n : ℕ) : ℝ :=
  (n : ℝ) * Real.logb 2 q - Real.logb 2 (maxVarBurstCodeSize q b n)

lemma exactBurstRedundancy_le_twoLength {q b n : ℕ} (hq : 1 ≤ q) :
    exactBurstRedundancy q b n ≤ twoLengthBurstRedundancy q b n := by
  unfold exactBurstRedundancy twoLengthBurstRedundancy
  have hpos : (0 : ℝ) < (maxTwoLengthBurstCodeSize q b n : ℝ) := by
    exact_mod_cast maxTwoLengthBurstCodeSize_pos hq
  have hle : (maxTwoLengthBurstCodeSize q b n : ℝ) ≤ (maxExactBurstCodeSize q b n : ℝ) := by
    exact_mod_cast maxTwoLengthBurstCodeSize_le_exact
  linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle]

lemma twoLengthBurstRedundancy_le_var {q b n : ℕ} (hq : 1 ≤ q) (hb : 2 ≤ b) :
    twoLengthBurstRedundancy q b n ≤ varBurstRedundancy q b n := by
  unfold twoLengthBurstRedundancy varBurstRedundancy
  have hpos : (0 : ℝ) < (maxVarBurstCodeSize q b n : ℝ) := by
    exact_mod_cast maxVarBurstCodeSize_pos hq
  have hle : (maxVarBurstCodeSize q b n : ℝ) ≤ (maxTwoLengthBurstCodeSize q b n : ℝ) := by
    exact_mod_cast maxVarBurstCodeSize_le_twoLength hb
  linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle]

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
