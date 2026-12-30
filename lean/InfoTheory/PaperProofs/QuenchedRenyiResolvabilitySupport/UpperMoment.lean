import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.UpperCore
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Bootstrap

/-!
# Per-output Rosenthal-type bound for `E[f(T)]`
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X : Type*} [Fintype X]

/-- `C₂(α) = 2^α C₁(α)`. -/
noncomputable def C2 (α : ℝ) : ℝ := (2:ℝ) ^ α * C1 α

/-- `C₃(α) = max((4C₂(α))^{α/2}, α-1)`. -/
noncomputable def C3 (α : ℝ) : ℝ := max ((4 * C2 α) ^ (α / 2)) (α - 1)

theorem C1_ge_two {α : ℝ} (hα : 2 ≤ α) : 2 ≤ C1 α := by
  unfold C1
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (α - 2) := one_le_rpow (by norm_num) (by linarith)
  have h2 : 2 ≤ α * (α - 1) := by nlinarith
  nlinarith

theorem C2_ge {α : ℝ} (hα : 2 ≤ α) : 2 * C1 α ≤ C2 α ∧ 1 ≤ C2 α := by
  unfold C2
  have h4 : (4:ℝ) ≤ (2:ℝ) ^ α := by
    calc (4:ℝ) = (2:ℝ) ^ (2:ℝ) := by norm_num
      _ ≤ (2:ℝ) ^ α := rpow_le_rpow_of_exponent_le (by norm_num) hα
  have := C1_ge_two hα
  constructor <;> nlinarith

/-- Hölder interpolation: `(E u²)^{α-1} ≤ μ^{α-2} E u^α`. -/
theorem holder_interp (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    {α : ℝ} (hα : 2 ≤ α) :
    (∑ x, P x * u x ^ 2) ^ (α - 1) ≤ (∑ x, P x * u x) ^ (α - 2) * ∑ x, P x * u x ^ α := by
  set μ := ∑ x, P x * u x
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hu x)
  have hA : 0 ≤ ∑ x, P x * u x ^ α := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (rpow_nonneg (hu x) _)
  rcases hμ0.lt_or_eq with hμ | hμ
  · set w : X → ℝ := fun x => P x * u x / μ
    have hw : ∀ x ∈ Finset.univ, 0 ≤ w x := fun x _ => div_nonneg (mul_nonneg (hP x) (hu x)) hμ.le
    have hw1 : ∑ x ∈ Finset.univ, w x = 1 := by
      simp only [w]; rw [← Finset.sum_div]; exact div_self hμ.ne'
    have hm := arith_mean_le_rpow_mean Finset.univ w u hw hw1 (fun x _ => hu x)
      (p := α - 1) (by linarith)
    have e1 : ∑ x, w x * u x = (∑ x, P x * u x ^ 2) / μ := by
      simp only [w]; rw [Finset.sum_div]; congr 1; ext x; ring
    have e2 : ∑ x, w x * u x ^ (α - 1) = (∑ x, P x * u x ^ α) / μ := by
      simp only [w]; rw [Finset.sum_div]; congr 1; ext x
      rcases (hu x).lt_or_eq with hux | hux
      · rw [rpow_sub hux, rpow_one]; field_simp
      · rw [← hux, zero_rpow (by linarith), zero_rpow (by linarith)]; simp
    rw [e1, e2] at hm
    have hL : 0 ≤ (∑ x, P x * u x ^ 2) / μ :=
      div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _)) hμ.le
    have h3 := rpow_le_rpow hL hm (by linarith : 0 ≤ α - 1)
    rw [← rpow_mul (div_nonneg hA hμ.le), show 1 / (α - 1) * (α - 1) = 1 from
      one_div_mul_cancel (by linarith), rpow_one, div_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _))
      hμ.le] at h3
    rw [div_le_div_iff₀ (rpow_pos_of_pos hμ _) hμ] at h3
    have : μ ^ (α - 1) = μ ^ (α - 2) * μ := by
      rw [show α - 1 = (α - 2) + 1 by ring, rpow_add hμ, rpow_one]
    rw [this] at h3
    nlinarith [rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg (u x)) :
      0 ≤ ∑ x, P x * u x ^ 2) (α - 1)]
  · have hzero : ∀ x, P x * u x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hP x) (hu x))).mp hμ.symm x
        (Finset.mem_univ x)
      exact this
    have : ∑ x, P x * u x ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have := hzero x
      calc P x * u x ^ 2 = (P x * u x) * u x := by ring
        _ = 0 := by rw [this, zero_mul]
    rw [this, zero_rpow (by linarith)]
    exact mul_nonneg (rpow_nonneg hμ0 _) hA

section Core

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)

include hP hP1 hu

theorem mean_dev_zero (M : ℕ) :
    ∑ x, P x * ((u x - ∑ y, P y * u y) / M) = 0 := by
  have e : ∀ x, P x * ((u x - ∑ y, P y * u y) / M) =
      (1 / (M : ℝ)) * (P x * u x) - ((∑ y, P y * u y) / M) * P x := fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hP1]
  ring

/-- Pointwise increment bound (α > 2). -/
theorem pointwise_increment {α : ℝ} (hα : 2 < α) {s : ℝ} (hs : 0 ≤ s) (d : X → ℝ)
    (hsd : ∀ x, 0 ≤ s + d x) (hd0 : ∑ x, P x * d x = 0) :
    ∑ x, P x * (s + d x) ^ α - s ^ α ≤
      C1 α * (s ^ (α - 2) * ∑ x, P x * d x ^ 2 + ∑ x, P x * |d x| ^ α) := by
  have e1 : ∑ x, P x * ((s + d x) ^ α - s ^ α - α * s ^ (α - 1) * d x) =
      ∑ x, P x * (s + d x) ^ α - (∑ x, P x) * s ^ α - α * s ^ (α - 1) * ∑ x, P x * d x := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1; ext x; ring
  rw [hP1, hd0, one_mul, mul_zero, sub_zero] at e1
  rw [← e1]
  calc ∑ x, P x * ((s + d x) ^ α - s ^ α - α * s ^ (α - 1) * d x)
      ≤ ∑ x, P x * (C1 α * (s ^ (α - 2) * d x ^ 2 + |d x| ^ α)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (taylor_bound hα hs (hsd x)) (hP x)
    _ = _ := by
        have e : ∀ x, P x * (C1 α * (s ^ (α - 2) * d x ^ 2 + |d x| ^ α)) =
            C1 α * s ^ (α - 2) * (P x * d x ^ 2) + C1 α * (P x * |d x| ^ α) := fun x => by ring
        rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        ring

/-- The `α`-moment chain. -/
noncomputable def chain (α : ℝ) (M k : ℕ) : ℝ :=
  iidExp P k (fun c => (partialMean u (∑ x, P x * u x) M k c) ^ α)

omit hP hP1 hu in
theorem chain_zero (α : ℝ) (M : ℕ) (hM : 0 < M) :
    chain P u α M 0 = (∑ x, P x * u x) ^ α := by
  unfold chain; rw [iidExp_zero, partialMean_zero u _ M hM]

theorem chain_nonneg {α : ℝ} {M k : ℕ} (hk : k ≤ M) : 0 ≤ chain P u α M k := by
  have hμ0 : 0 ≤ ∑ x, P x * u x := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hu x)
  exact iidExp_nonneg P hP k fun c => rpow_nonneg (partialMean_nonneg u hu hμ0 hk c) _

/-- Lyapunov: `E[s^{α-2}] ≤ (E[s^α])^{(α-2)/α}`. -/
theorem lyapunov {α : ℝ} (hα : 2 < α) {M k : ℕ} (hk : k ≤ M) :
    iidExp P k (fun c => (partialMean u (∑ x, P x * u x) M k c) ^ (α - 2)) ≤
      (chain P u α M k) ^ ((α - 2) / α) := by
  have hμ0 : 0 ≤ ∑ x, P x * u x := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hu x)
  have hs := partialMean_nonneg u hu hμ0 hk (M := M)
  have hm := arith_mean_le_rpow_mean Finset.univ (fun c : Fin k → X => ∏ i, P (c i))
    (fun c => (partialMean u (∑ x, P x * u x) M k c) ^ (α - 2))
    (fun c _ => iidWeight_nonneg P hP c) (iidExp_one P hP1 k)
    (fun c _ => rpow_nonneg (hs c) _) (p := α / (α - 2))
    (by rw [le_div_iff₀ (by linarith)]; linarith)
  unfold chain iidExp
  have e : ∀ c : Fin k → X, ((partialMean u (∑ x, P x * u x) M k c) ^ (α - 2)) ^ (α / (α - 2)) =
      (partialMean u (∑ x, P x * u x) M k c) ^ α := by
    intro c
    rw [← rpow_mul (hs c)]; congr 1; field_simp
  simp only [e] at hm
  rw [show 1 / (α / (α - 2)) = (α - 2) / α by field_simp] at hm
  exact hm

/-- Telescoped self-bounding inequality, `α > 2`. -/
theorem chain_bound {α : ℝ} (hα : 2 < α) {M : ℕ} (hM : 0 < M) :
    chain P u α M M - (∑ x, P x * u x) ^ α ≤
      M * (C1 α * ((chain P u α M M) ^ ((α - 2) / α) *
        ∑ x, P x * ((u x - ∑ y, P y * u y) / M) ^ 2 +
        ∑ x, P x * |(u x - ∑ y, P y * u y) / M| ^ α)) := by
  set μ := ∑ x, P x * u x with hμdef
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hu x)
  set V2 := ∑ x, P x * ((u x - μ) / M) ^ 2
  set Va := ∑ x, P x * |(u x - μ) / M| ^ α
  have hV2 : 0 ≤ V2 := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _)
  have hC1 : 0 ≤ C1 α := by linarith [C1_ge_two hα.le]
  have hstep : ∀ k, k < M → chain P u α M (k + 1) - chain P u α M k ≤
      C1 α * ((chain P u α M M) ^ ((α - 2) / α) * V2 + Va) := by
    intro k hk
    unfold chain
    rw [partialMean_step P u μ M k hM (fun t => t ^ α), ← iidExp_sub]
    have hpt : ∀ c : Fin k → X,
        ∑ x, P x * (partialMean u μ M k c + (u x - μ) / M) ^ α -
          (partialMean u μ M k c) ^ α ≤
        C1 α * V2 * (partialMean u μ M k c) ^ (α - 2) + C1 α * Va := by
      intro c
      have hs := partialMean_nonneg u hu hμ0 (by omega : k ≤ M) c
      have hsd : ∀ x, 0 ≤ partialMean u μ M k c + (u x - μ) / M := by
        intro x
        have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
        have := partialMean_nonneg u hu hμ0 (by omega : k + 1 ≤ M) (Fin.cons x c)
        have e : partialMean u μ M k c + (u x - μ) / M = partialMean u μ M (k + 1) (Fin.cons x c) := by
          simp only [partialMean, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          push_cast; field_simp; ring
        rw [e]; exact this
      have := pointwise_increment P hP hP1 u hu hα hs (fun x => (u x - μ) / M) hsd
        (mean_dev_zero P hP hP1 u hu M)
      calc _ ≤ _ := this
        _ = _ := by ring
    calc iidExp P k (fun c => ∑ x, P x * (partialMean u μ M k c + (u x - μ) / M) ^ α -
          (partialMean u μ M k c) ^ α)
        ≤ iidExp P k (fun c => C1 α * V2 * (partialMean u μ M k c) ^ (α - 2) + C1 α * Va) :=
          iidExp_mono P hP k hpt
      _ = C1 α * V2 * iidExp P k (fun c => (partialMean u μ M k c) ^ (α - 2)) + C1 α * Va := by
          rw [iidExp_add, iidExp_const_mul, iidExp_const P hP1]
      _ ≤ C1 α * V2 * (chain P u α M M) ^ ((α - 2) / α) + C1 α * Va := by
          have h1 := lyapunov P hP hP1 u hu hα (by omega : k ≤ M) (M := M)
          have h2 : (chain P u α M k) ^ ((α - 2) / α) ≤ (chain P u α M M) ^ ((α - 2) / α) :=
            rpow_le_rpow (chain_nonneg P hP hP1 u hu (by omega)) (moment_mono_le P hP hP1 u hu
              (by linarith) hM k (by omega)) (div_nonneg (by linarith) (by linarith))
          have := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hC1 hV2)
          linarith
      _ = C1 α * ((chain P u α M M) ^ ((α - 2) / α) * V2 + Va) := by ring
  have htel := Finset.sum_range_sub (fun k => chain P u α M k) M
  rw [chain_zero P u α M hM] at htel
  rw [← htel]
  calc ∑ k ∈ Finset.range M, (chain P u α M (k + 1) - chain P u α M k)
      ≤ ∑ k ∈ Finset.range M, C1 α * ((chain P u α M M) ^ ((α - 2) / α) * V2 + Va) :=
        Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The per-output bound `E f(T) ≤ C₃ (v + b + (1-μ))`, `α > 2`. -/
theorem core_upper {α : ℝ} (hα : 2 < α) {M : ℕ} (hM : 0 < M) (hμ1 : ∑ x, P x * u x ≤ 1) :
    iidExp P M (fun c => breg α ((∑ i, u (c i)) / M)) ≤
      C3 α * ((∑ x, P x * u x ^ 2) / M + (∑ x, P x * u x ^ α) / (M : ℝ) ^ (α - 1) +
        (1 - ∑ x, P x * u x)) := by
  set μ := ∑ x, P x * u x with hμdef
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hu x)
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set z := chain P u α M M with hz
  have hz0 : 0 ≤ z := chain_nonneg P hP hP1 u hu le_rfl
  set v := (∑ x, P x * u x ^ 2) / M
  set b := (∑ x, P x * u x ^ α) / (M : ℝ) ^ (α - 1)
  have hv0 : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _)) hMr.le
  have hb0 : 0 ≤ b := div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
    (rpow_nonneg (hu x) _)) (rpow_nonneg hMr.le _)
  -- variance and α-moment of deviations
  have hV2 : (M : ℝ) * ∑ x, P x * ((u x - μ) / M) ^ 2 ≤ v := by
    have e : (M : ℝ) * ∑ x, P x * ((u x - μ) / M) ^ 2 = ((∑ x, P x * u x ^ 2) - μ ^ 2) / M := by
      have : ∑ x, P x * (u x - μ) ^ 2 = ∑ x, P x * u x ^ 2 - μ ^ 2 := by
        have h2 : ∑ x, P x * (u x - μ) ^ 2 =
            ∑ x, P x * u x ^ 2 - 2 * μ * ∑ x, P x * u x + μ ^ 2 * ∑ x, P x := by
          have e : ∀ x, P x * (u x - μ) ^ 2 =
              P x * u x ^ 2 - 2 * μ * (P x * u x) + μ ^ 2 * P x := fun x => by ring
          rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
        rw [h2, hP1, ← hμdef]; ring
      rw [← this, Finset.mul_sum, Finset.sum_div]
      congr 1; ext x; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg μ]) hMr.le
  have hJ : μ ^ α ≤ ∑ x, P x * u x ^ α :=
    rpow_arith_mean_le_arith_mean_rpow Finset.univ P u (fun x _ => hP x) hP1
      (fun x _ => hu x) (by linarith)
  have hVa : (M : ℝ) * ∑ x, P x * |(u x - μ) / M| ^ α ≤ 2 * b := by
    have hpt : ∀ x, |(u x - μ) / M| ^ α ≤ (u x ^ α + μ ^ α) / (M : ℝ) ^ α := by
      intro x
      rw [abs_div, abs_of_pos hMr, div_rpow (abs_nonneg _) hMr.le]
      apply div_le_div_of_nonneg_right _ (rpow_nonneg hMr.le _)
      have hle : |u x - μ| ≤ max (u x) μ := by
        rw [abs_le]; constructor
        · have := le_max_right (u x) μ; linarith [hu x]
        · have := le_max_left (u x) μ; linarith
      calc |u x - μ| ^ α ≤ (max (u x) μ) ^ α := rpow_le_rpow (abs_nonneg _) hle (by linarith)
        _ ≤ u x ^ α + μ ^ α := by
          rcases le_total (u x) μ with h | h
          · rw [max_eq_right h]; linarith [rpow_nonneg (hu x) α]
          · rw [max_eq_left h]; linarith [rpow_nonneg hμ0 α]
    have hsum : ∑ x, P x * |(u x - μ) / M| ^ α ≤ 2 * (∑ x, P x * u x ^ α) / (M : ℝ) ^ α := by
      calc ∑ x, P x * |(u x - μ) / M| ^ α ≤ ∑ x, P x * ((u x ^ α + μ ^ α) / (M : ℝ) ^ α) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hP x)
        _ = ((∑ x, P x * u x ^ α) + μ ^ α * ∑ x, P x) / (M : ℝ) ^ α := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
            congr 1; ext x; ring
        _ ≤ _ := by
            rw [hP1, mul_one]
            exact div_le_div_of_nonneg_right (by linarith) (rpow_nonneg hMr.le _)
    have eM : (M : ℝ) / (M : ℝ) ^ α = 1 / (M : ℝ) ^ (α - 1) := by
      rw [rpow_sub hMr, rpow_one]; field_simp
    calc (M : ℝ) * ∑ x, P x * |(u x - μ) / M| ^ α ≤ M * (2 * (∑ x, P x * u x ^ α) / (M : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hsum hMr.le
      _ = 2 * ((∑ x, P x * u x ^ α) * ((M : ℝ) / (M : ℝ) ^ α)) := by ring
      _ = 2 * b := by rw [eM]; simp only [b]; ring
  have hchain := chain_bound P hP hP1 u hu hα hM
  have hθ : (α - 2) / α = 1 - 2 / α := by field_simp
  rw [hθ] at hchain
  have hC2 := C2_ge hα.le
  have hzθ : 0 ≤ z ^ (1 - 2 / α) := rpow_nonneg hz0 _
  have hC1 : 0 ≤ C1 α := by linarith [C1_ge_two hα.le]
  have hself : z - μ ^ α ≤ C2 α * (v * z ^ (1 - 2 / α) + b) := by
    have h1 : (M : ℝ) * (C1 α * (z ^ (1 - 2 / α) * ∑ x, P x * ((u x - μ) / M) ^ 2 +
        ∑ x, P x * |(u x - μ) / M| ^ α)) =
        C1 α * (z ^ (1 - 2 / α) * ((M : ℝ) * ∑ x, P x * ((u x - μ) / M) ^ 2) +
          (M : ℝ) * ∑ x, P x * |(u x - μ) / M| ^ α) := by ring
    have h2 : C1 α * (z ^ (1 - 2 / α) * ((M : ℝ) * ∑ x, P x * ((u x - μ) / M) ^ 2) +
          (M : ℝ) * ∑ x, P x * |(u x - μ) / M| ^ α) ≤ C1 α * (z ^ (1 - 2 / α) * v + 2 * b) := by
      apply mul_le_mul_of_nonneg_left _ hC1
      have := mul_le_mul_of_nonneg_left hV2 hzθ
      linarith
    have h3 : C1 α * (z ^ (1 - 2 / α) * v + 2 * b) ≤ C2 α * (v * z ^ (1 - 2 / α) + b) := by
      have : 0 ≤ z ^ (1 - 2 / α) * v := mul_nonneg hzθ hv0
      nlinarith
    linarith
  -- Hölder: v^(α-1) ≤ b
  have hvb : v ^ (α - 1) ≤ b := by
    have hH := holder_interp P hP u hu hα.le
    have hμα2 : μ ^ (α - 2) ≤ 1 := rpow_le_one hμ0 hμ1 (by linarith)
    have hA : 0 ≤ ∑ x, P x * u x ^ α := Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
      (rpow_nonneg (hu x) _)
    simp only [v, b]
    rw [div_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _)) hMr.le]
    apply div_le_div_of_nonneg_right _ (rpow_nonneg hMr.le _)
    calc _ ≤ μ ^ (α - 2) * ∑ x, P x * u x ^ α := hH
      _ ≤ 1 * ∑ x, P x * u x ^ α := mul_le_mul_of_nonneg_right hμα2 hA
      _ = _ := one_mul _
  have hboot := bootstrap hα hC2.2 hz0 hμ0 hμ1 hv0 hvb hself
  -- E f(T) = (z - μ^α) + f(μ)
  have hET : iidExp P M (fun c => (∑ i, u (c i)) / M) = μ := by
    have := iidExp_sum P hP1 M u
    have e : iidExp P M (fun c => (∑ i, u (c i)) / M) =
        (1 / (M : ℝ)) * iidExp P M (fun c => ∑ i, u (c i)) := by
      rw [← iidExp_const_mul]; congr 1; ext c; ring
    rw [e, this, hμdef]; field_simp
  have hEf : iidExp P M (fun c => breg α ((∑ i, u (c i)) / M)) = (z - μ ^ α) + breg α μ := by
    unfold breg
    have e : iidExp P M (fun c => ((∑ i, u (c i)) / M) ^ α - 1 - α * ((∑ i, u (c i)) / M - 1)) =
        iidExp P M (fun c => ((∑ i, u (c i)) / M) ^ α) - 1 -
          α * (iidExp P M (fun c => (∑ i, u (c i)) / M) - 1) := by
      rw [iidExp_sub, iidExp_sub, iidExp_const P hP1, iidExp_const_mul, iidExp_sub,
        iidExp_const P hP1]
    rw [e, hET]
    have : iidExp P M (fun c => ((∑ i, u (c i)) / M) ^ α) = z := by
      simp only [z, chain, partialMean_full]
    rw [this]; ring
  rw [hEf]
  have hf := breg_le_of_le_one (α := α) (by linarith) hμ0 hμ1
  have hK : (4 * C2 α) ^ (α / 2) ≤ C3 α := le_max_left _ _
  have hK2 : α - 1 ≤ C3 α := le_max_right _ _
  have h1μ : 0 ≤ 1 - μ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hK (add_nonneg hv0 hb0), mul_le_mul_of_nonneg_right hK2 h1μ]

/-- The per-output bound at `α = 2`: `E (T-1)^2 ≤ v + (1-μ)`. -/
theorem core_upper_two {M : ℕ} (hM : 0 < M) (hμ1 : ∑ x, P x * u x ≤ 1) :
    iidExp P M (fun c => breg 2 ((∑ i, u (c i)) / M)) ≤
      (∑ x, P x * u x ^ 2) / M + (1 - ∑ x, P x * u x) := by
  set μ := ∑ x, P x * u x with hμdef
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hu x)
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set f : ℕ → ℝ := fun k => iidExp P k (fun c => (partialMean u μ M k c) ^ 2)
  set V2 := ∑ x, P x * ((u x - μ) / M) ^ 2
  have hstep : ∀ k, f (k + 1) - f k = V2 := by
    intro k
    simp only [f]
    rw [partialMean_step P u μ M k hM (fun t => t ^ 2), ← iidExp_sub]
    have hpt : ∀ c : Fin k → X, ∑ x, P x * (partialMean u μ M k c + (u x - μ) / M) ^ 2 -
        (partialMean u μ M k c) ^ 2 = V2 := by
      intro c
      have h0 := mean_dev_zero P hP hP1 u hu M
      have e : ∑ x, P x * (partialMean u μ M k c + (u x - μ) / M) ^ 2 =
          (partialMean u μ M k c) ^ 2 * ∑ x, P x +
            2 * partialMean u μ M k c * ∑ x, P x * ((u x - μ) / M) + V2 := by
        simp only [V2]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        congr 1; ext x; ring
      rw [e, hP1, h0]; ring
    simp only [hpt]
    exact iidExp_const P hP1 k V2
  have htel := Finset.sum_range_sub f M
  simp only [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htel
  have hf0 : f 0 = μ ^ 2 := by
    simp only [f]; rw [iidExp_zero, partialMean_zero u _ M hM]
  have hfM : f M = iidExp P M (fun c => ((∑ i, u (c i)) / M) ^ 2) := by
    simp only [f, partialMean_full]
  have hV2 : (M : ℝ) * V2 ≤ (∑ x, P x * u x ^ 2) / M := by
    have e : (M : ℝ) * V2 = ((∑ x, P x * u x ^ 2) - μ ^ 2) / M := by
      have : ∑ x, P x * (u x - μ) ^ 2 = ∑ x, P x * u x ^ 2 - μ ^ 2 := by
        have h2 : ∑ x, P x * (u x - μ) ^ 2 =
            ∑ x, P x * u x ^ 2 - 2 * μ * ∑ x, P x * u x + μ ^ 2 * ∑ x, P x := by
          have e : ∀ x, P x * (u x - μ) ^ 2 =
              P x * u x ^ 2 - 2 * μ * (P x * u x) + μ ^ 2 * P x := fun x => by ring
          rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
        rw [h2, hP1, ← hμdef]; ring
      simp only [V2]
      rw [← this, Finset.mul_sum, Finset.sum_div]
      congr 1; ext x; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg μ]) hMr.le
  have hET : iidExp P M (fun c => (∑ i, u (c i)) / M) = μ := by
    have := iidExp_sum P hP1 M u
    have e : iidExp P M (fun c => (∑ i, u (c i)) / M) =
        (1 / (M : ℝ)) * iidExp P M (fun c => ∑ i, u (c i)) := by
      rw [← iidExp_const_mul]; congr 1; ext c; ring
    rw [e, this, hμdef]; field_simp
  have hEf : iidExp P M (fun c => breg 2 ((∑ i, u (c i)) / M)) =
      iidExp P M (fun c => ((∑ i, u (c i)) / M) ^ 2) - 1 - 2 * (μ - 1) := by
    unfold breg
    simp only [rpow_two]
    rw [iidExp_sub, iidExp_sub, iidExp_const P hP1, iidExp_const_mul, iidExp_sub,
      iidExp_const P hP1, hET]
  rw [hEf, ← hfM]
  have : f M = μ ^ 2 + M * V2 := by linarith
  rw [this]
  nlinarith

end Core

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
