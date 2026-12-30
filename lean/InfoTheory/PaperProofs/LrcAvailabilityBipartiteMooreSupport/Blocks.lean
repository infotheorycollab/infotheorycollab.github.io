import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Moore
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Mds

/-! The `K₄` cycle-space code, direct sums, and generic subcodes. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

universe u

/-! ### The `K₄` code -/

/-- The cycle-space code of `K₄`: vectors `x` on the edges orthogonal to all `(y_a - y_b)_{ab}`. -/
def k4Code (F : Type*) [Field F] : Submodule F (Fin 6 → F) where
  carrier := {x | ∀ y : Fin 4 → F, ∑ c, (y (k4l c) - y (k4r c)) * x c = 0}
  zero_mem' := by intro y; simp
  add_mem' := by
    intro a b ha hb y
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha y, hb y, add_zero]
  smul_mem' := by
    intro s a ha y
    simp only [Set.mem_setOf_eq] at ha
    have : ∑ c, (y (k4l c) - y (k4r c)) * (s • a) c = s * ∑ c, (y (k4l c) - y (k4r c)) * a c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, ha y, mul_zero]

variable {F : Type*} [Field F]

theorem mem_k4Code {x : Fin 6 → F} : x ∈ k4Code F ↔
    x 0 + x 1 + x 2 = 0 ∧ x 0 = x 3 + x 4 ∧ x 1 + x 3 = x 5 ∧ x 2 + x 4 + x 5 = 0 := by
  have hs : ∀ y : Fin 4 → F, ∑ c, (y (k4l c) - y (k4r c)) * x c =
      (y 0 - y 1) * x 0 + (y 0 - y 2) * x 1 + (y 0 - y 3) * x 2 + (y 1 - y 2) * x 3 +
        (y 1 - y 3) * x 4 + (y 2 - y 3) * x 5 := fun y => by
    simp [Fin.sum_univ_succ, k4l, k4r, Fin.succ]; ring
  constructor
  · intro h
    have h0 := (hs _).symm.trans (h ![1, 0, 0, 0])
    have h1 := (hs _).symm.trans (h ![0, 1, 0, 0])
    have h2 := (hs _).symm.trans (h ![0, 0, 1, 0])
    have h3 := (hs _).symm.trans (h ![0, 0, 0, 1])
    simp at h0 h1 h2 h3
    exact ⟨h0, by linear_combination -h1, by linear_combination -h2, by linear_combination -h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ y
    rw [hs]
    linear_combination y 0 * h0 - y 1 * h1 - y 2 * h2 - y 3 * h3

/-- Edges forced to zero once two other edges at a common vertex vanish. -/
theorem k4_force {x : Fin 6 → F} (hx : x ∈ k4Code F) :
    (x 0 = 0 → x 1 = 0 → x 2 = 0) ∧ (x 0 = 0 → x 2 = 0 → x 1 = 0) ∧ (x 1 = 0 → x 2 = 0 → x 0 = 0) ∧
    (x 0 = 0 → x 3 = 0 → x 4 = 0) ∧ (x 0 = 0 → x 4 = 0 → x 3 = 0) ∧ (x 3 = 0 → x 4 = 0 → x 0 = 0) ∧
    (x 1 = 0 → x 3 = 0 → x 5 = 0) ∧ (x 1 = 0 → x 5 = 0 → x 3 = 0) ∧ (x 3 = 0 → x 5 = 0 → x 1 = 0) ∧
    (x 2 = 0 → x 4 = 0 → x 5 = 0) ∧ (x 2 = 0 → x 5 = 0 → x 4 = 0) ∧ (x 4 = 0 → x 5 = 0 → x 2 = 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := mem_k4Code.mp hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b <;> simp_all

theorem k4_zero_of {x : Fin 6 → F} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0)
    (h4 : x 4 = 0) (h5 : x 5 = 0) : x = 0 := by
  funext c
  fin_cases c
  exacts [h0, h1, h2, h3, h4, h5]

/-- A `K₄` codeword that vanishes outside two edges is zero. -/
theorem k4_two {x : Fin 6 → F} (hx : x ∈ k4Code F) (e e' : Fin 6)
    (h : ∀ c, c ≠ e → c ≠ e' → x c = 0) : x = 0 := by
  have f := k4_force hx
  have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3; have g4 := h 4; have g5 := h 5
  clear h
  funext c
  fin_cases e <;> fin_cases e' <;> simp at g0 g1 g2 g3 g4 g5 <;> fin_cases c <;> simp_all

/-- Two vanishing edges and one more suitable edge determine a `K₄` codeword. -/
theorem k4_pair (e e' : Fin 6) (he : e ≠ e') : ∃ g : Fin 6, ∀ (F : Type u) [Field F] (x : Fin 6 → F),
    x ∈ k4Code F → x e = 0 → x e' = 0 → x g = 0 → x = 0 := by
  fin_cases e <;> fin_cases e'
  · exact absurd rfl he
  · refine ⟨3, fun F _ x hx h0 h1 h3 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨3, fun F _ x hx h0 h2 h3 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨1, fun F _ x hx h0 h3 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨1, fun F _ x hx h0 h4 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f5 h0 h4
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨1, fun F _ x hx h0 h5 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f8 h1 h5
    have h4 := f11 h2 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨3, fun F _ x hx h1 h0 h3 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · exact absurd rfl he
  · refine ⟨3, fun F _ x hx h1 h2 h3 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h0 := f3 h1 h2
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h1 h3 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h1 h4 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f5 h0 h4
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h1 h5 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f8 h1 h5
    have h4 := f11 h2 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨3, fun F _ x hx h2 h0 h3 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨3, fun F _ x hx h2 h1 h3 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h0 := f3 h1 h2
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · exact absurd rfl he
  · refine ⟨0, fun F _ x hx h2 h3 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h2 h4 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h3 := f5 h0 h4
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h2 h5 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h3 := f8 h1 h5
    have h4 := f11 h2 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨1, fun F _ x hx h3 h0 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h3 h1 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h3 h2 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h4 := f4 h0 h3
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · exact absurd rfl he
  · refine ⟨1, fun F _ x hx h3 h4 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h0 := f6 h3 h4
    have h5 := f7 h1 h3
    have h2 := f12 h4 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h3 h5 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h4 := f4 h0 h3
    have h1 := f9 h3 h5
    have h2 := f12 h4 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨1, fun F _ x hx h4 h0 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f5 h0 h4
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h4 h1 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f5 h0 h4
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h4 h2 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h3 := f5 h0 h4
    have h5 := f7 h1 h3
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨1, fun F _ x hx h4 h3 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h0 := f6 h3 h4
    have h5 := f7 h1 h3
    have h2 := f12 h4 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · exact absurd rfl he
  · refine ⟨0, fun F _ x hx h4 h5 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h3 := f5 h0 h4
    have h1 := f9 h3 h5
    have h2 := f12 h4 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨1, fun F _ x hx h5 h0 h1 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f8 h1 h5
    have h4 := f11 h2 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h5 h1 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h2 := f1 h0 h1
    have h3 := f8 h1 h5
    have h4 := f11 h2 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h5 h2 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h1 := f2 h0 h2
    have h3 := f8 h1 h5
    have h4 := f11 h2 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h5 h3 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h4 := f4 h0 h3
    have h1 := f9 h3 h5
    have h2 := f12 h4 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · refine ⟨0, fun F _ x hx h5 h4 h0 => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
    have h3 := f5 h0 h4
    have h1 := f9 h3 h5
    have h2 := f12 h4 h5
    exact k4_zero_of h0 h1 h2 h3 h4 h5
  · exact absurd rfl he

/-- Rank of `z` coordinates of the `K₄` block, bounded below. -/
def k4rk (z : ℕ) : ℕ := if z = 0 then 0 else if z = 1 then 1 else if z ≤ 3 then 2 else 3

theorem k4_determine (Z : Finset (Fin 6)) : ∃ U : Finset (Fin 6), U.card + k4rk Z.card ≤ 3 ∧
    ∀ (F : Type u) [Field F] (x : Fin 6 → F), x ∈ k4Code F → (∀ c ∈ Z, x c = 0) →
      (∀ c ∈ U, x c = 0) → x = 0 := by
  by_cases h4 : 4 ≤ Z.card
  · refine ⟨∅, by unfold k4rk; split_ifs <;> simp, fun F _ x hx hZ _ => ?_⟩
    have h2 : (univ \ Z).card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega
    obtain ⟨e, e', he⟩ : ∃ e e', univ \ Z ⊆ {e, e'} := by
      obtain ⟨Y, hY, hYc⟩ := Finset.exists_superset_card_eq (s := univ \ Z) (n := 2) h2 (by simp)
      obtain ⟨e, e', -, rfl⟩ := Finset.card_eq_two.mp hYc
      exact ⟨e, e', hY⟩
    refine k4_two hx e e' fun c h1 h2 => hZ c ?_
    by_contra hc
    have := he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    simp [h1, h2] at this
  by_cases h2 : 2 ≤ Z.card
  · obtain ⟨e, he, e', he', hne⟩ := Finset.one_lt_card.mp (show 1 < Z.card by omega)
    obtain ⟨g, hg⟩ := k4_pair e e' hne
    refine ⟨{g}, ?_, fun F _ x hx hZ hU => hg F x hx (hZ e he) (hZ e' he') (hU g (by simp))⟩
    have : k4rk Z.card = 2 := by unfold k4rk; split_ifs <;> omega
    rw [this]; simp
  by_cases h1 : 1 ≤ Z.card
  · obtain ⟨e, he⟩ := Finset.card_pos.mp h1
    obtain ⟨e', hne⟩ := exists_ne e
    obtain ⟨g, hg⟩ := k4_pair e e' hne.symm
    refine ⟨{e', g}, ?_, fun F _ x hx hZ hU => hg F x hx (hZ e he) (hU e' (by simp)) (hU g (by simp))⟩
    have : k4rk Z.card = 1 := by unfold k4rk; split_ifs <;> omega
    rw [this]
    have := Finset.card_le_two (a := e') (b := g); omega
  · obtain ⟨g, hg⟩ := k4_pair 0 1 (by decide)
    refine ⟨{0, 1, g}, ?_, fun F _ x hx _ hU => hg F x hx (hU 0 (by simp)) (hU 1 (by simp))
      (hU g (by simp))⟩
    have : k4rk Z.card = 0 := by unfold k4rk; split_ifs <;> omega
    rw [this]
    exact Finset.card_le_three

theorem finrank_k4Code (F : Type*) [Field F] : finrank F (k4Code F) = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, h⟩ := k4_determine ∅
    have := finrank_le_card_of_determined (k4Code F) U fun c hc hz => h F c hc (by simp) hz
    omega
  · let Φ : (Fin 3 → F) →ₗ[F] (Fin 6 → F) :=
      { toFun := fun a => ![a 0, a 1, -a 0 - a 1, a 2, a 0 - a 2, a 1 + a 2]
        map_add' := fun a b => by ext c; fin_cases c <;> simp <;> ring
        map_smul' := fun s a => by ext c; fin_cases c <;> simp <;> ring }
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      have h2 := congrFun ha 3
      simp [Φ] at h0 h1 h2
      ext c; fin_cases c <;> simp [h0, h1, h2]
    have hle : LinearMap.range Φ ≤ k4Code F := by
      rintro _ ⟨a, rfl⟩
      rw [mem_k4Code]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Φ] <;> ring
    have := Submodule.finrank_mono hle
    rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin] at this

theorem k4_availability (F : Type*) [Field F] : HasAvailability (k4Code F) 2 2 := by
  have key : ∀ (i : Fin 6) (A B : Finset (Fin 6)), i ∉ A → i ∉ B → A.card ≤ 2 → B.card ≤ 2 →
      Disjoint A B → (∀ x ∈ k4Code F, (∀ c ∈ A, x c = 0) → x i = 0) →
      (∀ x ∈ k4Code F, (∀ c ∈ B, x c = 0) → x i = 0) →
      ∃ R : Fin 2 → Finset (Fin 6), (∀ s, (R s).card ≤ 2 ∧ Recoverable (k4Code F) i (R s)) ∧
        ∀ s s', s ≠ s' → Disjoint (R s) (R s') := by
    intro i A B h1 h2 h3 h4 h5 h6 h7
    refine ⟨![A, B], fun s => ?_, fun s s' h => ?_⟩
    · fin_cases s
      · exact ⟨h3, recoverable_of_determined h1 h6⟩
      · exact ⟨h4, recoverable_of_determined h2 h7⟩
    · fin_cases s <;> fin_cases s'
      · exact absurd rfl h
      · exact h5
      · exact h5.symm
      · exact absurd rfl h
  intro i
  fin_cases i
  · refine key 0 {1, 2} {3, 4} (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f3 (h 1 (by simp)) (h 2 (by simp))
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f6 (h 3 (by simp)) (h 4 (by simp))
  · refine key 1 {0, 2} {3, 5} (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f2 (h 0 (by simp)) (h 2 (by simp))
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f9 (h 3 (by simp)) (h 5 (by simp))
  · refine key 2 {0, 1} {4, 5} (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f1 (h 0 (by simp)) (h 1 (by simp))
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f12 (h 4 (by simp)) (h 5 (by simp))
  · refine key 3 {0, 4} {1, 5} (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f5 (h 0 (by simp)) (h 4 (by simp))
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f8 (h 1 (by simp)) (h 5 (by simp))
  · refine key 4 {0, 3} {2, 5} (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f4 (h 0 (by simp)) (h 3 (by simp))
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f11 (h 2 (by simp)) (h 5 (by simp))
  · refine key 5 {1, 3} {2, 4} (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ ?_
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f7 (h 1 (by simp)) (h 3 (by simp))
    · intro x hx h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := k4_force hx
      exact f10 (h 2 (by simp)) (h 4 (by simp))

/-! ### Direct sums -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The direct sum of `c` copies of a code. -/
def blockCode (β : Type*) (C : Submodule F (ι → F)) : Submodule F (β × ι → F) where
  carrier := {x | ∀ b, (fun i => x (b, i)) ∈ C}
  zero_mem' := fun _ => C.zero_mem
  add_mem' := fun ha hb b => C.add_mem (ha b) (hb b)
  smul_mem' := fun s _ ha b => C.smul_mem s (ha b)

theorem finrank_blockCode {β : Type*} [Fintype β] (C : Submodule F (ι → F)) :
    finrank F (blockCode β C) = Fintype.card β * finrank F C := by
  let e : blockCode β C ≃ₗ[F] (β → C) :=
    { toFun := fun x b => ⟨fun i => (x : β × ι → F) (b, i), x.2 b⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun p => (y p.1 : ι → F) p.2, fun b => (y b).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]; simp

theorem Recoverable.transfer {C : Submodule F (ι → F)} {D : Submodule F (κ → F)} (f : ι ↪ κ)
    (h : ∀ x ∈ D, (fun i => x (f i)) ∈ C) {i : ι} {R : Finset ι} (hR : Recoverable C i R) :
    Recoverable D (f i) (R.map f) := by
  obtain ⟨hi, a, ha⟩ := hR
  refine recoverable_of_determined (fun h' => hi (by simpa using h')) fun x hx hz => ?_
  have h1 : x (f i) = ∑ j ∈ R, a j * x (f j) := ha _ (h x hx)
  rw [h1]
  exact Finset.sum_eq_zero fun j hj => by rw [hz (f j) (Finset.mem_map_of_mem f hj), mul_zero]

theorem availability_blockCode {β : Type*} [Fintype β] {C : Submodule F (ι → F)} {r t : ℕ}
    (hC : HasAvailability C r t) : HasAvailability (blockCode β C) r t := by
  rintro ⟨b, i⟩
  obtain ⟨R, h1, h2⟩ := hC i
  let f : ι ↪ β × ι := ⟨fun i => (b, i), fun i j h => (Prod.ext_iff.mp h).2⟩
  have hf : ∀ x ∈ blockCode β C, (fun i => x (f i)) ∈ C := fun x hx => hx b
  exact ⟨fun s => (R s).map f, fun s => ⟨by simpa using (h1 s).1,
    (h1 s).2.transfer f hf⟩, fun s s' h => (Finset.disjoint_map f).mpr (h2 s s' h)⟩

/-- The direct sum of two codes. -/
def sumCode (C : Submodule F (ι → F)) (D : Submodule F (κ → F)) : Submodule F (ι ⊕ κ → F) where
  carrier := {x | (fun i => x (Sum.inl i)) ∈ C ∧ (fun i => x (Sum.inr i)) ∈ D}
  zero_mem' := ⟨C.zero_mem, D.zero_mem⟩
  add_mem' := fun ha hb => ⟨C.add_mem ha.1 hb.1, D.add_mem ha.2 hb.2⟩
  smul_mem' := fun s _ ha => ⟨C.smul_mem s ha.1, D.smul_mem s ha.2⟩

theorem finrank_sumCode (C : Submodule F (ι → F)) (D : Submodule F (κ → F)) :
    finrank F (sumCode C D) = finrank F C + finrank F D := by
  let e : sumCode C D ≃ₗ[F] (C × D) :=
    { toFun := fun x => (⟨fun i => (x : ι ⊕ κ → F) (Sum.inl i), x.2.1⟩,
        ⟨fun i => (x : ι ⊕ κ → F) (Sum.inr i), x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨Sum.elim (y.1 : ι → F) (y.2 : κ → F), y.1.2, y.2.2⟩
      left_inv := fun x => Subtype.ext (by funext i; cases i <;> rfl)
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

theorem availability_sumCode {C : Submodule F (ι → F)} {D : Submodule F (κ → F)} {r t : ℕ}
    (hC : HasAvailability C r t) (hD : HasAvailability D r t) :
    HasAvailability (sumCode C D) r t := by
  rintro (i | i)
  · obtain ⟨R, h1, h2⟩ := hC i
    have hf : ∀ x ∈ sumCode C D, (fun i => x ((Function.Embedding.inl : ι ↪ ι ⊕ κ) i)) ∈ C :=
      fun x hx => hx.1
    exact ⟨fun s => (R s).map .inl, fun s => ⟨by simpa using (h1 s).1,
      (h1 s).2.transfer .inl hf⟩, fun s s' h => (Finset.disjoint_map _).mpr (h2 s s' h)⟩
  · obtain ⟨R, h1, h2⟩ := hD i
    have hf : ∀ x ∈ sumCode C D, (fun i => x ((Function.Embedding.inr : κ ↪ ι ⊕ κ) i)) ∈ D :=
      fun x hx => hx.2
    exact ⟨fun s => (R s).map .inr, fun s => ⟨by simpa using (h1 s).1,
      (h1 s).2.transfer .inr hf⟩, fun s s' h => (Finset.disjoint_map _).mpr (h2 s s' h)⟩

/-! ### Generic subspaces -/

/-- Over a field larger than the number of subspaces, some `k`-dimensional subspace of `V` meets
each of finitely many subspaces of dimension at most `dim V - k` trivially. -/
theorem exists_generic_subspace {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [Finite F] (V : Submodule F E) {I : Type*} [Fintype I] (W : I → Submodule F E)
    (hI : Fintype.card I + 1 < Nat.card F) (k : ℕ) (hk : k ≤ finrank F V)
    (hWV : ∀ i, W i ≤ V) (hW : ∀ i, finrank F (W i) + k ≤ finrank F V) :
    ∃ C ≤ V, finrank F C = k ∧ ∀ i, C ⊓ W i = ⊥ := by
  induction k with
  | zero => exact ⟨⊥, bot_le, finrank_bot F E, fun i => bot_inf_eq _⟩
  | succ k ih =>
    obtain ⟨C, hCV, hCk, hCW⟩ := ih (by omega) (fun i => by have := hW i; omega)
    let Y : Option I → Submodule F E := fun o => o.elim C (fun i => C ⊔ W i)
    have hY : ∀ o, Y o ≤ V ∧ finrank F (Y o) < finrank F V := by
      rintro (_ | i)
      · exact ⟨hCV, by change finrank F C < _; omega⟩
      · refine ⟨sup_le hCV (hWV i), ?_⟩
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (W i)
        rw [hCW i, finrank_bot] at h1
        have h2 := hW i
        change finrank F ↥(C ⊔ W i) < _; omega
    -- a vector of `V` outside every `Y o`, by counting
    obtain ⟨v, hv, hvY⟩ : ∃ v ∈ V, ∀ o, v ∉ Y o := by
      by_contra hn
      push Not at hn
      have : Finite E := Module.finite_of_finite F
      have hV : (V : Set E) ⊆ ⋃ o, (Y o : Set E) := fun v hv => by
        obtain ⟨o, ho⟩ := hn v hv; exact Set.mem_iUnion.mpr ⟨o, ho⟩
      have h1 : Nat.card V ≤ ∑ o, Nat.card (Y o) := by
        have h2 := Set.ncard_le_ncard hV (Set.toFinite _)
        refine h2.trans ((Set.ncard_iUnion_le_of_fintype _).trans (le_of_eq ?_))
        rfl
      have hcard : ∀ X : Submodule F E, Nat.card X = Nat.card F ^ finrank F X := fun X =>
        Module.natCard_eq_pow_finrank
      set q := Nat.card F with hq
      obtain ⟨N, hN⟩ : ∃ N, finrank F V = N + 1 := ⟨finrank F V - 1, by omega⟩
      have h3 : ∑ o, Nat.card (Y o) ≤ (Fintype.card I + 1) * q ^ N := by
        refine (Finset.sum_le_sum (g := fun _ => q ^ N) fun o _ => ?_).trans (le_of_eq ?_)
        · rw [hcard]; exact Nat.pow_le_pow_right (by omega) (by have := (hY o).2; omega)
        · simp
      rw [hcard V, hN, pow_succ] at h1
      have h4 : 0 < q ^ N := Nat.pow_pos (by omega)
      have h5 := Nat.mul_lt_mul_of_pos_right hI h4
      rw [mul_comm q] at h5
      omega
    have hvC : v ∉ C := hvY none
    refine ⟨C ⊔ Submodule.span F {v}, sup_le hCV (by simpa using hv), ?_, fun i => ?_⟩
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span F {v})
      have h2 : C ⊓ Submodule.span F {v} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hx, hx'⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx'
        by_cases ha : a = 0
        · simp [ha]
        · exact absurd ((C.smul_mem_iff ha).mp hx) hvC
      rw [h2, finrank_bot, finrank_span_singleton (by rintro rfl; exact hvC C.zero_mem)] at h1
      omega
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨hx, hx'⟩
      obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      by_cases ha : a = 0
      · subst ha
        rw [zero_smul, add_zero] at hx' ⊢
        have : c ∈ C ⊓ W i := ⟨hc, hx'⟩
        rwa [hCW i, Submodule.mem_bot] at this
      · refine absurd ?_ (hvY (some i))
        have h1 : a • v ∈ C ⊔ W i := by
          have := (C ⊔ W i).sub_mem (Submodule.mem_sup_right (S := C) hx')
            (Submodule.mem_sup_left (T := W i) hc)
          simpa using this
        exact ((C ⊔ W i).smul_mem_iff ha).mp h1

/-! ### Subcodes of the `K₄` direct sum, Theorem 2(a), sufficiency -/

/-- For `r = t = 2`, `n = 6c`, `2 ≤ k ≤ 3c` and `j = k - 1` there is a code with distance at least
`D`, or `D - 1` when `3 ∣ j`. -/
theorem k4_subcode {c j : ℕ} (hj : 1 ≤ j) (hjc : j + 1 ≤ 3 * c) :
    ∃ d ∈ distSet (6 * c) (1 + j) 2 2, 6 * c + 1 ≤ d + 2 * j + if 3 ∣ j then 1 else 0 := by
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (Fintype.card (Finset (Fin c × Fin 6)) + 2)
  have := Fact.mk hp
  set V := blockCode (Fin c) (k4Code (ZMod p)) with hV
  have hVk : finrank (ZMod p) V = 3 * c := by
    rw [hV, finrank_blockCode, finrank_k4Code, Fintype.card_fin, mul_comm]
  set δ := if 3 ∣ j then 1 else 0 with hδ
  let I := {Z : Finset (Fin c × Fin 6) // 2 * j + δ ≤ Z.card}
  let W : I → Submodule (ZMod p) (Fin c × Fin 6 → ZMod p) := fun Z =>
    V ⊓ { carrier := {x | ∀ i ∈ Z.1, x i = 0}
          zero_mem' := fun _ _ => rfl
          add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
          smul_mem' := fun s _ ha i hi => by simp [ha i hi] }
  have hW : ∀ Z, finrank (ZMod p) (W Z) + (1 + j) ≤ finrank (ZMod p) V := by
    rintro ⟨Z, hZ⟩
    let z : Fin c → Finset (Fin 6) := fun b => univ.filter (fun i => (b, i) ∈ Z)
    choose U hU1 hU2 using fun b => k4_determine (z b)
    let U' : Finset (Fin c × Fin 6) := univ.filter (fun p => p.2 ∈ U p.1)
    have h1 : finrank (ZMod p) (W ⟨Z, hZ⟩) ≤ U'.card := by
      refine finrank_le_card_of_determined _ _ fun x hx hx0 => ?_
      funext ⟨b, i⟩
      have := hU2 b (ZMod p) (fun i => x (b, i)) (hx.1 b)
        (fun i hi => hx.2 (b, i) (by simpa [z] using hi)) (fun i hi => hx0 (b, i) (by simpa [U'] using hi))
      exact congrFun this i
    have h2 : U'.card = ∑ b, (U b).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp
    have h3 : Z.card = ∑ b, (z b).card := by
      have : Z = univ.filter (fun p => p ∈ Z) := by ext; simp
      conv_lhs => rw [this]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    have h4 : ∑ b, (U b).card + ∑ b, k4rk (z b).card ≤ 3 * c := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun b _ => hU1 b).trans ?_
      simp [mul_comm]
    have hz6 : ∀ b, (z b).card ≤ 6 := fun b => by simpa using Finset.card_le_univ (z b)
    have h5 : ∀ b, (z b).card ≤ 2 * k4rk (z b).card := fun b => by
      have := hz6 b; unfold k4rk; split_ifs <;> omega
    have h6 : Z.card ≤ 2 * ∑ b, k4rk (z b).card := by
      rw [h3, Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => h5 b
    have h7 : j + 1 ≤ ∑ b, k4rk (z b).card := by
      by_contra hlt
      have h8 : ∑ b, k4rk (z b).card = j := by omega
      have h9 : δ = 0 := by omega
      have h10 : ∀ b ∈ univ, (z b).card = 2 * k4rk (z b).card := by
        refine (Finset.sum_eq_sum_iff_of_le fun b _ => h5 b).mp ?_
        rw [← h3, ← Finset.mul_sum, h8]
        refine le_antisymm (h8 ▸ h6) (by omega)
      have h11 : 3 ∣ j := by
        rw [← h8]
        refine Finset.dvd_sum fun b hb => ?_
        have a := h10 b hb
        have a' := hz6 b
        revert a
        unfold k4rk
        split_ifs <;> intro a <;> omega
      rw [hδ, ite_eq_left h11] at h9
      exact one_ne_zero h9
    rw [hVk]; omega
  obtain ⟨C, hCV, hCk, hCW⟩ := exists_generic_subspace V W (by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    have : Fintype.card I ≤ Fintype.card (Finset (Fin c × Fin 6)) := Fintype.card_subtype_le _
    omega) (1 + j) (by rw [hVk]; omega) (fun _ => inf_le_left) hW
  refine ⟨minDist C, mem_distSet (by simp [mul_comm]) C hCk
    ((availability_blockCode (k4_availability _)).mono hCV) rfl, ?_⟩
  obtain ⟨x, hx, hx0, hxd⟩ := exists_minDist (C := C) (by omega)
  by_contra hlt
  let Z : Finset (Fin c × Fin 6) := univ \ supp x
  have hZ : 2 * j + δ ≤ Z.card := by
    have h1 : (supp x).card ≤ Fintype.card (Fin c × Fin 6) := Finset.card_le_univ _
    have h2 := Finset.card_sdiff_of_subset (Finset.subset_univ (supp x))
    rw [Finset.card_univ] at h2
    simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2
    show 2 * j + δ ≤ (univ \ supp x).card
    rw [h2]; omega
  have : x ∈ C ⊓ W ⟨Z, hZ⟩ := ⟨hx, hCV hx, fun i hi => by simpa [Z] using hi⟩
  rw [hCW, Submodule.mem_bot] at this
  exact hx0 this

/-- Theorem 2(a): below `B*(r, t, j)`, at `k = 1 + j(r-1)`, a code attaining `D` exists if and
only if `r = t = 2`, `6 ∣ n`, `k ≤ n/2` and `3 ∤ j`; and for `r = t = 2`, `6 ∣ n`, `k ≤ n/2` the
optimal distance is `D - 1_{3 ∣ j}`. -/
theorem moore_converse {n r t j : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (hj : 1 ≤ j)
    (hB : n < Bstar r t j) :
    ((∃ d ∈ distSet n (1 + j * (r - 1)) r t, (d : ℤ) = boundD n (1 + j * (r - 1)) r) ↔
      r = 2 ∧ t = 2 ∧ 6 ∣ n ∧ 2 * (1 + j * (r - 1)) ≤ n ∧ ¬ 3 ∣ j) ∧
    (r = 2 → t = 2 → 6 ∣ n → 2 * (1 + j * (r - 1)) ≤ n →
      IsGreatest (distSet n (1 + j * (r - 1)) r t) (dMax n (1 + j * (r - 1)) r t) ∧
      (dMax n (1 + j * (r - 1)) r t : ℤ) =
        boundD n (1 + j * (r - 1)) r - if 3 ∣ j then 1 else 0) := by
  have hnec : ∀ d ∈ distSet n (1 + j * (r - 1)) r t, (d : ℤ) = boundD n (1 + j * (r - 1)) r →
      r = 2 ∧ t = 2 ∧ 6 ∣ n ∧ 2 * (1 + j * (r - 1)) ≤ n ∧ ¬ 3 ∣ j := by
    rintro d ⟨F, _, _, C, h1, h2, rfl⟩ hd
    exact moore_necessity hr ht hj (Fintype.card_fin n) h1 h2 hd hB
  have hsuf : r = 2 → t = 2 → 6 ∣ n → 2 * (1 + j * (r - 1)) ≤ n →
      IsGreatest (distSet n (1 + j * (r - 1)) r t) (dMax n (1 + j * (r - 1)) r t) ∧
      (dMax n (1 + j * (r - 1)) r t : ℤ) =
        boundD n (1 + j * (r - 1)) r - if 3 ∣ j then 1 else 0 := by
    rintro rfl rfl ⟨c, rfl⟩ hk
    simp only [Nat.add_one_sub_one, mul_one] at hnec hk ⊢
    obtain ⟨d, hd, hdD⟩ := k4_subcode (c := c) hj (by omega)
    have hjp : jPar (1 + j) 2 = j := by simpa using jPar_crit (r := 2) (j := j) le_rfl
    have hup : ∀ d' ∈ distSet (6 * c) (1 + j) 2 2,
        d' + 2 * j + (if 3 ∣ j then 1 else 0) ≤ 6 * c + 1 := by
      intro d' hd'
      have h1 := distSet_le le_rfl le_rfl (by omega) hd'
      rw [hjp] at h1
      split_ifs with h3
      · by_contra hlt
        exact (hnec d' hd' (by unfold boundD; rw [hjp]; omega)).2.2.2.2 h3
      · omega
    have hg : IsGreatest (distSet (6 * c) (1 + j) 2 2) d := ⟨hd, fun d' hd' => by
      have := hup d' hd'; omega⟩
    have he : dMax (6 * c) (1 + j) 2 2 = d := hg.csSup_eq
    rw [he]
    refine ⟨hg, ?_⟩
    have := hup d hd
    unfold boundD; rw [hjp]
    split_ifs with h3 <;> simp only [h3, ite_true, ite_false] at this hdD <;> push_cast <;> omega
  refine ⟨⟨fun ⟨d, hd, he⟩ => hnec d hd he, fun ⟨h1, h2, h3, h4, h5⟩ => ?_⟩, hsuf⟩
  obtain ⟨h6, h7⟩ := hsuf h1 h2 h3 h4
  exact ⟨_, h6.1, by rw [h7, ite_eq_right h5, sub_zero]⟩

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
