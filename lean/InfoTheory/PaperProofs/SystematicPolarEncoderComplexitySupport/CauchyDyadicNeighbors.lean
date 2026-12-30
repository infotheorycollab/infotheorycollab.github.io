import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Mathlib.Tactic.Ring

/-! Cyclic neighbors and interaction lists for the dyadic Cauchy circuit. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Two cyclic labels are near if their offsets differ by at most two modulo
    the number of boxes. The signed offset avoids special cases at the wrap. -/
def cyclicBoxesNear {n : ℕ} (i j : Fin n) : Prop :=
  ∃ d : ℤ, -2 ≤ d ∧ d ≤ 2 ∧ ((i.val : ℤ) + d) ≡ j.val [ZMOD (n : ℤ)]

/-- This is the pair of alternatives in the manuscript's minimum defining
    cyclic distance at most two. -/
theorem cyclicBoxesNear_iff {n : ℕ} (i j : Fin n) :
    cyclicBoxesNear i j ↔ (i.val - j.val) + (j.val - i.val) ≤ 2 ∨
      n - ((i.val - j.val) + (j.val - i.val)) ≤ 2 := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · rintro ⟨d, hd₁, hd₂, hm⟩
    obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp hm
    by_cases hnSize : n ≤ 2
    · exact Or.inl (by omega)
    have hn : 0 < (n : ℤ) := by omega
    have h : -1 ≤ a ∧ a ≤ 1 := by
      constructor
      · by_contra! hx
        have hm := mul_le_mul_of_nonneg_left (show a ≤ -2 by omega) hn.le
        rw [mul_neg] at hm
        omega
      · by_contra! hx
        have hm := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ a by omega) hn.le
        omega
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl <;> simp at ha <;> omega
  · rintro (h | h)
    · refine ⟨(j.val : ℤ) - i.val, by omega, by omega, Int.modEq_iff_add_fac.mpr ⟨0, ?_⟩⟩
      ring
    · by_cases hij : i.val ≤ j.val
      · refine ⟨(j.val : ℤ) - i.val - n, by omega, by omega,
          Int.modEq_iff_add_fac.mpr ⟨1, ?_⟩⟩
        ring
      · refine ⟨(j.val : ℤ) - i.val + n, by omega, by omega,
          Int.modEq_iff_add_fac.mpr ⟨-1, ?_⟩⟩
        ring

private theorem cyclicBoxesNear_symm {n : ℕ} (i j : Fin n) :
    cyclicBoxesNear i j ↔ cyclicBoxesNear j i := by
  rw [cyclicBoxesNear_iff, cyclicBoxesNear_iff]
  rw [add_comm]

/-- A parent has the quotient label obtained by pairing adjacent children. -/
def dyadicBoxParent {n : ℕ} (i : Fin (2 * n)) : Fin n := ⟨i.val / 2, by have := i.isLt; omega⟩

/-- Closeness persists at the next coarser level, including at the cyclic wrap. -/
theorem cyclicBoxesNear_parent {n : ℕ} {i j : Fin (2 * n)} (h : cyclicBoxesNear i j) :
    cyclicBoxesNear (dyadicBoxParent i) (dyadicBoxParent j) := by
  obtain ⟨d, hd₁, hd₂, hc⟩ := h
  obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp hc
  push_cast at ha
  have hMul : (2 : ℤ) * n * a = 2 * ((n : ℤ) * a) := by ring
  rw [hMul] at ha
  let r : ℤ := d + (i.val % 2 : ℕ) - (j.val % 2 : ℕ)
  refine ⟨r / 2, by dsimp [r]; omega, by dsimp [r]; omega, ?_⟩
  refine Int.modEq_iff_add_fac.mpr ⟨a, ?_⟩
  dsimp [dyadicBoxParent, r]
  omega

private def cyclicDestination {n : ℕ} (i : Fin n) (d : ℤ) : Fin n where
  val := (((i.val : ℤ) + d) % (n : ℤ)).toNat
  isLt := by
    have hn : 0 < (n : ℤ) := by have := i.isLt; omega
    have hm := Int.emod_lt_of_pos ((i.val : ℤ) + d) hn
    omega

private theorem cyclicDestination_eq {n : ℕ} (i j : Fin n) (d : ℤ)
    (h : ((i.val : ℤ) + d) ≡ j.val [ZMOD (n : ℤ)]) : cyclicDestination i d = j := by
  have hj : (j.val : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
  change ((i.val : ℤ) + d) % (n : ℤ) = (j.val : ℤ) % (n : ℤ) at h
  rw [Int.emod_eq_of_lt (by positivity) hj] at h
  apply Fin.ext
  simp [cyclicDestination, h]

/-- The near field at one level is supported on no more than five boxes. -/
theorem cyclicBoxesNear_card_le {n : ℕ} (i : Fin n) :
    (by classical exact (Finset.univ.filter (cyclicBoxesNear i)).card ≤ 5) := by
  classical
  let D : Finset ℤ := {-2, -1, 0, 1, 2}
  have hsub : (Finset.univ.filter (cyclicBoxesNear i)) ⊆ D.image (cyclicDestination i) := by
    intro j hj
    obtain ⟨d, hd₁, hd₂, hm⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.mem_image.mpr ⟨d, ?_, cyclicDestination_eq i j d hm⟩
    simp only [D, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide))

/-- The non-top interaction list has at most five boxes. Before excluding
    near offsets its signed offsets run from -4 to 5 or -5 to 4, depending
    on which child contains the target. -/
theorem cyclicBoxesInteraction_card_le {n : ℕ} (i : Fin (2 * n)) :
    (by classical exact (Finset.univ.filter fun j => ¬cyclicBoxesNear i j ∧
      cyclicBoxesNear (dyadicBoxParent i) (dyadicBoxParent j)).card ≤ 5) := by
  classical
  let D₀ : Finset ℤ := {-4, -3, 3, 4, 5}
  let D₁ : Finset ℤ := {-5, -4, -3, 3, 4}
  let D := if i.val % 2 = 0 then D₀ else D₁
  have hsub : (Finset.univ.filter fun j => ¬cyclicBoxesNear i j ∧
      cyclicBoxesNear (dyadicBoxParent i) (dyadicBoxParent j)) ⊆ D.image (cyclicDestination i) := by
    intro j hj
    obtain ⟨hFar, d, hd₁, hd₂, hm⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp hm
    let e : ℤ := 2 * d + (j.val % 2 : ℕ) - (i.val % 2 : ℕ)
    have he : ((i.val : ℤ) + e) ≡ j.val [ZMOD ((2 * n : ℕ) : ℤ)] := by
      refine Int.modEq_iff_add_fac.mpr ⟨a, ?_⟩
      have hMul : (2 : ℤ) * n * a = 2 * ((n : ℤ) * a) := by ring
      push_cast
      rw [hMul]
      dsimp [e, dyadicBoxParent] at ha ⊢
      omega
    have hOut : e < -2 ∨ 2 < e := by
      by_contra! hb
      exact hFar ⟨e, hb.1, hb.2, he⟩
    refine Finset.mem_image.mpr ⟨e, ?_, cyclicDestination_eq i j e he⟩
    by_cases hi : i.val % 2 = 0
    · simp only [D, hi, ite_true, D₀, Finset.mem_insert, Finset.mem_singleton]
      dsimp [e] at *
      omega
    · simp only [D, hi, ite_false, D₁, Finset.mem_insert, Finset.mem_singleton]
      dsimp [e] at *
      omega
  apply (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  dsimp [D]
  split <;> decide

/-- At the top level, the three other boxes have circular offsets 3, 4, 5. -/
theorem cyclicBoxesInteraction_top_card_le (i : Fin 8) :
    (by classical exact (Finset.univ.filter fun j => ¬cyclicBoxesNear i j).card ≤ 3) := by
  classical
  let D : Finset ℤ := {3, 4, 5}
  have hsub : (Finset.univ.filter fun j => ¬cyclicBoxesNear i j) ⊆
      D.image (cyclicDestination i) := by
    intro j hj
    have hi := i.isLt
    have hjn := j.isLt
    have hFar := (Finset.mem_filter.mp hj).2
    rw [cyclicBoxesNear_iff] at hFar
    let e : ℤ := ((j.val : ℤ) - i.val) % 8
    have he : ((i.val : ℤ) + e) ≡ j.val [ZMOD 8] := by
      have h := (Int.mod_modEq ((j.val : ℤ) - i.val) 8).add_left (i.val : ℤ)
      convert h using 1
      ring
    refine Finset.mem_image.mpr ⟨e, ?_, cyclicDestination_eq i j e he⟩
    simp only [D, Finset.mem_insert, Finset.mem_singleton]
    dsimp [e]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
