import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Basic
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.LowerTools

/-!
# Rademacher sums: moments and the Paley–Zygmund truncation bound
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

/-- Fair sign law on `Bool`. -/
noncomputable def half : Bool → ℝ := fun _ => 1 / 2

theorem half_sum : ∑ b, half b = 1 := by simp [half]

theorem half_nonneg (b : Bool) : 0 ≤ half b := by simp [half]

/-- Sign `±1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-- Rademacher sum `∑ εᵢ gᵢ`. -/
def radSum {M : ℕ} (ε : Fin M → Bool) (g : Fin M → ℝ) : ℝ := ∑ i, sgn (ε i) * g i

theorem radSum_cons {M : ℕ} (b : Bool) (ε : Fin M → Bool) (g : Fin (M + 1) → ℝ) :
    radSum (Fin.cons b ε : Fin (M + 1) → Bool) g = sgn b * g 0 + radSum ε (fun i => g i.succ) := by
  unfold radSum
  rw [Fin.sum_univ_succ]
  simp

theorem iidExp_bool_succ (M : ℕ) (F : (Fin (M + 1) → Bool) → ℝ) :
    iidExp half (M + 1) F =
      1 / 2 * iidExp half M (fun ε => F (Fin.cons true ε)) +
        1 / 2 * iidExp half M (fun ε => F (Fin.cons false ε)) := by
  rw [iidExp_succ]
  simp [half, Fintype.sum_bool]

theorem rad_sq : ∀ (M : ℕ) (g : Fin M → ℝ),
    iidExp half M (fun ε => radSum ε g ^ 2) = ∑ i, g i ^ 2 := by
  intro M
  induction M with
  | zero => intro g; rw [iidExp_zero]; simp [radSum]
  | succ M ih =>
    intro g
    rw [iidExp_bool_succ]
    simp only [radSum_cons, sgn, if_true]
    have e : ∀ s : ℝ, iidExp half M (fun ε => (s * g 0 + radSum ε fun i => g i.succ) ^ 2) =
        s ^ 2 * g 0 ^ 2 + 2 * s * g 0 * iidExp half M (fun ε => radSum ε fun i => g i.succ) +
          iidExp half M (fun ε => (radSum ε fun i => g i.succ) ^ 2) := by
      intro s
      have : (fun ε : Fin M → Bool => (s * g 0 + radSum ε fun i => g i.succ) ^ 2) =
          fun ε => (s ^ 2 * g 0 ^ 2 + (2 * s * g 0) * (radSum ε fun i => g i.succ)) +
            (radSum ε fun i => g i.succ) ^ 2 := by
        funext ε; ring
      rw [this, iidExp_add, iidExp_add, iidExp_const half half_sum, iidExp_const_mul]
    simp only [Bool.false_eq_true, if_false] at e ⊢
    rw [e 1, e (-1), ih, Fin.sum_univ_succ]
    ring

theorem rad_four : ∀ (M : ℕ) (g : Fin M → ℝ),
    iidExp half M (fun ε => radSum ε g ^ 4) ≤ 3 * (∑ i, g i ^ 2) ^ 2 := by
  intro M
  induction M with
  | zero => intro g; rw [iidExp_zero]; simp [radSum]
  | succ M ih =>
    intro g
    rw [iidExp_bool_succ]
    simp only [radSum_cons, sgn, if_true, Bool.false_eq_true, if_false]
    set R := fun ε : Fin M → Bool => radSum ε fun i => g i.succ
    set a := g 0
    have e : ∀ s : ℝ, iidExp half M (fun ε => (s * a + R ε) ^ 4) =
        s ^ 4 * a ^ 4 + 4 * s ^ 3 * a ^ 3 * iidExp half M R +
          6 * s ^ 2 * a ^ 2 * iidExp half M (fun ε => R ε ^ 2) +
          4 * s * a * iidExp half M (fun ε => R ε ^ 3) + iidExp half M (fun ε => R ε ^ 4) := by
      intro s
      have : (fun ε : Fin M → Bool => (s * a + R ε) ^ 4) =
          fun ε => (((s ^ 4 * a ^ 4 + (4 * s ^ 3 * a ^ 3) * R ε) +
            (6 * s ^ 2 * a ^ 2) * R ε ^ 2) + (4 * s * a) * R ε ^ 3) + R ε ^ 4 := by
        funext ε; ring
      rw [this, iidExp_add, iidExp_add, iidExp_add, iidExp_add, iidExp_const half half_sum,
        iidExp_const_mul, iidExp_const_mul, iidExp_const_mul]
    rw [e 1, e (-1)]
    have h2 := rad_sq M (fun i => g i.succ)
    have h4 := ih (fun i => g i.succ)
    simp only [R] at h2 h4 ⊢
    rw [h2, Fin.sum_univ_succ]
    set w := ∑ i : Fin M, g i.succ ^ 2
    have hw : 0 ≤ w := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) hw]

section Trunc

variable {Y : Type*} [Fintype Y]

/-- Paley–Zygmund truncation for Rademacher sums of functions:
`E_ε[1 ∧ ∫|∑ εᵢ gᵢ|^r dν] ≥ (2^{-r/2}/12) (1 ∧ ∫ (∑ gᵢ²)^{r/2} dν)`. -/
theorem rad_trunc {M : ℕ} (ν : Y → ℝ) (hν : ∀ y, 0 ≤ ν y) (g : Fin M → Y → ℝ) {r : ℝ}
    (hr : 2 ≤ r) :
    (2:ℝ) ^ (-(r / 2)) / 12 * min 1 (∑ y, ν y * (∑ i, g i y ^ 2) ^ (r / 2)) ≤
      iidExp half M (fun ε => min 1 (∑ y, ν y * |radSum ε (fun i => g i y)| ^ r)) := by
  classical
  set w : Y → ℝ := fun y => ∑ i, g i y ^ 2
  have hw : ∀ y, 0 ≤ w y := fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  set K := ∑ y, ν y * w y ^ (r / 2)
  have hK : 0 ≤ K := Finset.sum_nonneg fun y _ => mul_nonneg (hν y) (rpow_nonneg (hw y) _)
  set X : (Fin M → Bool) → Y → ℝ := fun ε y => radSum ε (fun i => g i y)
  set ind : (Fin M → Bool) → Y → ℝ := fun ε y => if w y / 2 ≤ X ε y ^ 2 then 1 else 0
  set H : (Fin M → Bool) → ℝ := fun ε => ∑ y, ν y * (ind ε y * w y ^ (r / 2))
  have hc : (0:ℝ) < (2:ℝ) ^ (-(r / 2)) := rpow_pos_of_pos (by norm_num) _
  have hc1 : (2:ℝ) ^ (-(r / 2)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hH0 : ∀ ε, 0 ≤ H ε := fun ε => Finset.sum_nonneg fun y _ => mul_nonneg (hν y)
    (mul_nonneg (by simp only [ind]; split_ifs <;> norm_num) (rpow_nonneg (hw y) _))
  have hHK : ∀ ε, H ε ≤ K := fun ε => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (by
      have : ind ε y ≤ 1 := by simp only [ind]; split_ifs <;> norm_num
      nlinarith [rpow_nonneg (hw y) (r / 2)]) (hν y)
  -- pointwise lower bound
  have hpt : ∀ ε, (2:ℝ) ^ (-(r / 2)) * H ε / max 1 K ≤
      min 1 (∑ y, ν y * |X ε y| ^ r) := by
    intro ε
    have hlow : (2:ℝ) ^ (-(r / 2)) * H ε ≤ ∑ y, ν y * |X ε y| ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [ind]
      split_ifs with h
      · have e : |X ε y| ^ r = (X ε y ^ 2) ^ (r / 2) := by
          rw [← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]
          congr 1; push_cast; ring
        have hw2 : (w y / 2) ^ (r / 2) ≤ (X ε y ^ 2) ^ (r / 2) :=
          rpow_le_rpow (by linarith [hw y]) h (by linarith)
        rw [div_rpow (hw y) (by norm_num)] at hw2
        have : (2:ℝ) ^ (-(r / 2)) * (1 * w y ^ (r / 2)) = w y ^ (r / 2) / (2:ℝ) ^ (r / 2) := by
          rw [rpow_neg (by norm_num)]; field_simp
        rw [e]
        nlinarith [hν y]
      · simp only [zero_mul, mul_zero]
        exact mul_nonneg (hν y) (rpow_nonneg (abs_nonneg _) _)
    have hmax : 0 < max 1 K := lt_max_of_lt_left one_pos
    rw [div_le_iff₀ hmax]
    rcases le_total (∑ y, ν y * |X ε y| ^ r) 1 with h | h
    · rw [min_eq_right h]
      calc (2:ℝ) ^ (-(r / 2)) * H ε ≤ ∑ y, ν y * |X ε y| ^ r := hlow
        _ ≤ (∑ y, ν y * |X ε y| ^ r) * max 1 K := le_mul_of_one_le_right
            (Finset.sum_nonneg fun y _ => mul_nonneg (hν y) (rpow_nonneg (abs_nonneg _) _))
            (le_max_left _ _)
    · rw [min_eq_left h, one_mul]
      calc (2:ℝ) ^ (-(r / 2)) * H ε ≤ 1 * K := mul_le_mul hc1 (hHK ε) (hH0 ε) zero_le_one
        _ ≤ max 1 K := by rw [one_mul]; exact le_max_right _ _
  -- expectation of H
  have hEH : K / 12 ≤ iidExp half M H := by
    have hswap : iidExp half M H = ∑ y, ν y * (w y ^ (r / 2) * iidExp half M (fun ε => ind ε y)) := by
      unfold iidExp
      simp only [H, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun ε _ => ?_
      ring
    rw [hswap]
    have : K / 12 = ∑ y, ν y * (w y ^ (r / 2) * (1 / 12)) := by
      simp only [K, Finset.sum_div]; congr 1; ext y; ring
    rw [this]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hν y)
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (hw y) _)
    -- Paley–Zygmund at output y
    rcases (hw y).lt_or_eq with hwy | hwy
    · have h2 := rad_sq M (fun i => g i y)
      have h4 := rad_four M (fun i => g i y)
      have hpz := paley_zygmund Finset.univ (fun ε : Fin M → Bool => ∏ i, half (ε i))
        (fun ε => X ε y ^ 2) (fun ε => iidWeight_nonneg half half_nonneg ε)
        (fun ε => sq_nonneg _) (by
          have e2 : ∑ ε : Fin M → Bool, (∏ i, half (ε i)) * (X ε y ^ 2) ^ 2 =
              iidExp half M (fun ε => radSum ε (fun i => g i y) ^ 4) := by
            unfold iidExp; congr 1; ext ε; simp only [X]; ring
          have e1 : ∑ ε : Fin M → Bool, (∏ i, half (ε i)) * X ε y ^ 2 =
              iidExp half M (fun ε => radSum ε (fun i => g i y) ^ 2) := rfl
          rw [e2, e1, h2]; exact h4)
        (iidExp_one half half_sum M)
      have e1 : ∑ ε : Fin M → Bool, (∏ i, half (ε i)) * X ε y ^ 2 = w y := h2
      rw [e1] at hpz
      have : 1 / 12 ≤ ∑ ε : Fin M → Bool, (∏ i, half (ε i)) * ind ε y := by
        have := hpz
        simp only [ind]
        nlinarith
      exact this
    · -- w y = 0: the indicator is identically one
      have hone : ∀ ε, ind ε y = 1 := by
        intro ε; simp only [ind, ← hwy]; simp [sq_nonneg]
      simp only [iidExp, hone, mul_one, iidExp_one half half_sum M]
      norm_num
  -- combine
  have hmax : 0 < max 1 K := lt_max_of_lt_left one_pos
  have hmin : K / max 1 K = min 1 K := by
    rcases le_total K 1 with h | h
    · rw [max_eq_left h, min_eq_right h, div_one]
    · rw [max_eq_right h, min_eq_left h, div_self (by linarith)]
  calc (2:ℝ) ^ (-(r / 2)) / 12 * min 1 K = (2:ℝ) ^ (-(r / 2)) * (K / 12) / max 1 K := by
        rw [← hmin]; ring
    _ ≤ (2:ℝ) ^ (-(r / 2)) * iidExp half M H / max 1 K := by
        apply div_le_div_of_nonneg_right _ hmax.le
        exact mul_le_mul_of_nonneg_left hEH hc.le
    _ = iidExp half M (fun ε => (2:ℝ) ^ (-(r / 2)) * H ε / max 1 K) := by
        have : (fun ε => (2:ℝ) ^ (-(r / 2)) * H ε / max 1 K) =
            fun ε => (1 / max 1 K) * ((2:ℝ) ^ (-(r / 2)) * H ε) := by funext ε; ring
        rw [this, iidExp_const_mul, iidExp_const_mul]; ring
    _ ≤ _ := iidExp_mono half half_nonneg M hpt

end Trunc

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
