import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Basic
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Bregman

/-!
# Channel-level objects of the one-shot problem

A single channel use `W : X → Y → ℝ` with input law `P`, output law `ν = PW`
(assumed to have full support), likelihood ratios `L(x,y) = W(y|x)/ν(y)`,
codebook outputs and the order-`α` Rényi divergence (base 2).
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Output law `ν(y) = ∑ₓ P(x) W(y|x)`. -/
noncomputable def outLaw (P : X → ℝ) (W : X → Y → ℝ) (y : Y) : ℝ := ∑ x, P x * W x y

/-- Likelihood ratio `L(x,y) = W(y|x)/ν(y)`. -/
noncomputable def lr (P : X → ℝ) (W : X → Y → ℝ) (x : X) (y : Y) : ℝ := W x y / outLaw P W y

/-- Output law induced by a codebook, `Q_C(y) = M⁻¹ ∑ᵢ W(y|cᵢ)`. -/
noncomputable def codeOut (W : X → Y → ℝ) {M : ℕ} (c : Fin M → X) (y : Y) : ℝ :=
  (1 / (M : ℝ)) * ∑ i, W (c i) y

/-- Rényi divergence of order `α`, base 2: `log₂(∑ ν (Q/ν)^α)/(α-1)`. -/
noncomputable def renyiDiv (α : ℝ) (Q ν : Y → ℝ) : ℝ :=
  Real.logb 2 (∑ y, ν y * (Q y / ν y) ^ α) / (α - 1)

/-- Quenched (expected) Rényi divergence of the i.i.d. codebook ensemble. -/
noncomputable def quenched (P : X → ℝ) (W : X → Y → ℝ) (α : ℝ) (M : ℕ) : ℝ :=
  iidExp P M (fun c => renyiDiv α (codeOut W c) (outLaw P W))

/-- Single-codeword likelihood moment `A_r(x) = ∫ L(x,·)^r dν`. -/
noncomputable def lrMoment (P : X → ℝ) (W : X → Y → ℝ) (r : ℝ) (x : X) : ℝ :=
  ∑ y, outLaw P W y * (lr P W x y) ^ r

/-- `B_r = M E[1 ∧ A_r/M^r]`. -/
noncomputable def Bfun (P : X → ℝ) (W : X → Y → ℝ) (r : ℝ) (M : ℕ) : ℝ :=
  M * ∑ x, P x * min 1 (lrMoment P W r x / (M : ℝ) ^ r)

/-- `B'_r = M E[(1 ∧ A_r/M^r) 1{A_r ≥ 4^r}]`. -/
noncomputable def Bprime (P : X → ℝ) (W : X → Y → ℝ) (r : ℝ) (M : ℕ) : ℝ :=
  M * ∑ x, P x * (if (4:ℝ) ^ r ≤ lrMoment P W r x then min 1 (lrMoment P W r x / (M : ℝ) ^ r)
    else 0)

section Facts

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 in
theorem outLaw_sum : ∑ y, outLaw P W y = 1 := by
  unfold outLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hW1, mul_one, hP1]

include hW hν in
theorem lr_nonneg (x : X) (y : Y) : 0 ≤ lr P W x y := div_nonneg (hW x y) (hν y).le

include hP1 hν in
/-- `E[L(X,y)] = 1`. -/
theorem lr_mean (y : Y) : ∑ x, P x * lr P W x y = 1 := by
  unfold lr
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div]
  exact div_self (hν y).ne'

include hW1 hν in
/-- `∫ L(x,·) dν = 1`. -/
theorem lr_integral (x : X) : ∑ y, outLaw P W y * lr P W x y = 1 := by
  unfold lr
  have : ∀ y, outLaw P W y * (W x y / outLaw P W y) = W x y := fun y => by
    field_simp [(hν y).ne']
  simp_rw [this]; exact hW1 x

include hν in
theorem codeOut_div {M : ℕ} (c : Fin M → X) (y : Y) :
    codeOut W c y / outLaw P W y = (1 / (M : ℝ)) * ∑ i, lr P W (c i) y := by
  unfold codeOut lr
  rw [mul_div_assoc, Finset.sum_div]

include hP hP1 hW hW1 hν in
/-- `∫ S dν = 1` for every codebook. -/
theorem avg_integral {M : ℕ} (hM : 0 < M) (c : Fin M → X) :
    ∑ y, outLaw P W y * (codeOut W c y / outLaw P W y) = 1 := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ∀ y, outLaw P W y * (codeOut W c y / outLaw P W y) = codeOut W c y := fun y => by
    field_simp [(hν y).ne']
  simp_rw [this]
  unfold codeOut
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hW1]
  simp [hMr]

include hW hν in
theorem codeOut_div_nonneg {M : ℕ} (c : Fin M → X) (y : Y) : 0 ≤ codeOut W c y / outLaw P W y := by
  unfold codeOut
  apply div_nonneg _ (hν y).le
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hW _ _)

include hP hP1 hW hW1 hν in
/-- Jensen: the Rényi moment is at least one, so `D_α ≥ 0`. -/
theorem renyi_moment_ge_one {α : ℝ} (hα : 1 ≤ α) {M : ℕ} (hM : 0 < M) (c : Fin M → X) :
    1 ≤ ∑ y, outLaw P W y * (codeOut W c y / outLaw P W y) ^ α := by
  have h := rpow_arith_mean_le_arith_mean_rpow Finset.univ (outLaw P W)
    (fun y => codeOut W c y / outLaw P W y) (fun y _ => (hν y).le)
    (outLaw_sum P hP hP1 W hW hW1) (fun y _ => codeOut_div_nonneg P W hW hν c y) hα
  rw [avg_integral P hP hP1 W hW hW1 hν hM c, one_rpow] at h
  exact h

include hP hP1 hW hW1 hν in
theorem renyiDiv_nonneg {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 0 < M) (c : Fin M → X) :
    0 ≤ renyiDiv α (codeOut W c) (outLaw P W) := by
  unfold renyiDiv
  apply div_nonneg _ (by linarith)
  exact Real.logb_nonneg (by norm_num) (renyi_moment_ge_one P hP hP1 W hW hW1 hν hα.le hM c)

include hP hP1 hW hW1 hν in
theorem outLaw_le_one (y : Y) : outLaw P W y ≤ 1 := by
  have h := outLaw_sum P hP hP1 W hW hW1
  rw [← h]
  exact Finset.single_le_sum (fun y _ => (hν y).le) (Finset.mem_univ y)

include hP hP1 hW hW1 hν in
/-- Maximum-density cap: `D_α(Q_C‖ν) ≤ log₂(1/m)` whenever `0 < m ≤ ν`. -/
theorem renyiDiv_le_cap {α : ℝ} (hα : 1 < α) {m : ℝ} (hm : 0 < m) (hmν : ∀ y, m ≤ outLaw P W y)
    {M : ℕ} (hM : 0 < M) (c : Fin M → X) :
    renyiDiv α (codeOut W c) (outLaw P W) ≤ Real.logb 2 (1 / m) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set S := fun y => codeOut W c y / outLaw P W y
  have hS0 : ∀ y, 0 ≤ S y := fun y => codeOut_div_nonneg P W hW hν c y
  have hSle : ∀ y, S y ≤ 1 / m := by
    intro y
    have hq : codeOut W c y ≤ 1 := by
      unfold codeOut
      have : ∑ i, W (c i) y ≤ ∑ i : Fin M, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        have := Finset.single_le_sum (fun y _ => hW (c i) y) (Finset.mem_univ y)
        rw [hW1] at this; exact this
      simp at this
      calc 1 / (M : ℝ) * ∑ i, W (c i) y ≤ 1 / (M : ℝ) * M :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 := by field_simp
    calc S y = codeOut W c y / outLaw P W y := rfl
      _ ≤ 1 / outLaw P W y := div_le_div_of_nonneg_right hq (hν y).le
      _ ≤ 1 / m := one_div_le_one_div_of_le hm (hmν y)
  have hsum : ∑ y, outLaw P W y * S y ^ α ≤ (1 / m) ^ (α - 1) := by
    calc ∑ y, outLaw P W y * S y ^ α = ∑ y, outLaw P W y * S y * S y ^ (α - 1) := by
          congr 1; ext y
          rcases (hS0 y).lt_or_eq with h | h
          · rw [rpow_sub h, rpow_one]; field_simp
          · rw [← h, zero_rpow (by linarith), zero_rpow (by linarith)]; simp
      _ ≤ ∑ y, outLaw P W y * S y * (1 / m) ^ (α - 1) := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (rpow_le_rpow (hS0 y) (hSle y) (by linarith))
            (mul_nonneg (hν y).le (hS0 y))
      _ = (1 / m) ^ (α - 1) := by
          rw [← Finset.sum_mul, avg_integral P hP hP1 W hW hW1 hν hM c, one_mul]
  have h1 := renyi_moment_ge_one P hP hP1 W hW hW1 hν hα.le hM c
  unfold renyiDiv
  rw [div_le_iff₀ (by linarith)]
  calc Real.logb 2 (∑ y, outLaw P W y * (codeOut W c y / outLaw P W y) ^ α)
      ≤ Real.logb 2 ((1 / m) ^ (α - 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hsum
    _ = Real.logb 2 (1 / m) * (α - 1) := by
        rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]; ring

end Facts

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
