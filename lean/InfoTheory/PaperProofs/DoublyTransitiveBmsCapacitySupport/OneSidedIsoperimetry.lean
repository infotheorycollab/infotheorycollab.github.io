import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorem 2: One-Sided `p`-Biased Isoperimetry and Stretched-Exponential BEC Decay

Self-contained Lean 4 proof of Theorem 2 (`thm:isoperimetry`):
1. Six-line inductive Minkowski proof of `𝔼_p[√h(x)] ≥ √((1+p)/(1-p)) θ(p)(1 - θ(p))`
   and exactness of the 1D tensorization constant `√((1+p)/(1-p))`.
2. Tillich–Zémor boundary sensitivity `h(E) ≥ d(C)` for binary linear codes, Russo's
   inner-sensitivity identity, and log-odds ODE integration yielding stretched-exponential
   decay of `P_B^{MAP}(C, BEC(ε))`, `θ_blk(ε)`, and `b_C(ε)`.
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset

/-! ## Elementary 2D Minkowski Inequality for Finite Nonnegative Sums -/

private lemma minkowski_2d_finset {ι : Type*} (s : Finset ι) (w U V : ι → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hU : ∀ x ∈ s, 0 ≤ U x) (hV : ∀ x ∈ s, 0 ≤ V x) :
    Real.sqrt ((∑ x ∈ s, w x * U x) ^ 2 + (∑ x ∈ s, w x * V x) ^ 2) ≤
      ∑ x ∈ s, w x * Real.sqrt (U x ^ 2 + V x ^ 2) := by
  have hR_nonneg : 0 ≤ ∑ x ∈ s, w x * Real.sqrt (U x ^ 2 + V x ^ 2) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left hR_nonneg]
  have hsqL : (∑ x ∈ s, w x * U x) ^ 2 + (∑ x ∈ s, w x * V x) ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, w x * w y * (U x * U y + V x * V y) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; ring
  have hsqR : (∑ x ∈ s, w x * Real.sqrt (U x ^ 2 + V x ^ 2)) ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, w x * w y *
        (Real.sqrt (U x ^ 2 + V x ^ 2) * Real.sqrt (U y ^ 2 + V y ^ 2)) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; ring
  rw [hsqL, hsqR]
  apply Finset.sum_le_sum; intro x hx
  apply Finset.sum_le_sum; intro y hy
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw x hx) (hw y hy))
  have h1 : 0 ≤ U x * U y + V x * V y :=
    add_nonneg (mul_nonneg (hU x hx) (hU y hy)) (mul_nonneg (hV x hx) (hV y hy))
  have h2 : 0 ≤ Real.sqrt (U x ^ 2 + V x ^ 2) * Real.sqrt (U y ^ 2 + V y ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg (U x)) (sq_nonneg (V x))),
             Real.sq_sqrt (add_nonneg (sq_nonneg (U y)) (sq_nonneg (V y))),
             sq_nonneg (U x * V y - V x * U y)]

/-! ## Part 1: One-Sided `p`-Biased Isoperimetric Inequality -/

/-- Exact 1D tensorization inequality at the heart of Theorem 2(1). -/
lemma onesided_tensor_step {p t₀ t₁ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ 1) :
    let c := Real.sqrt ((1 + p) / (1 - p))
    let t := (1 - p) * t₀ + p * t₁
    c * (t * (1 - t) - (1 - p) * (t₀ * (1 - t₀))) ≤
      p * Real.sqrt ((c * (t₁ * (1 - t₁))) ^ 2 + (t₁ - t₀) ^ 2) := by
  intro c t
  set δ := t₁ - t₀
  have hδ : 0 ≤ δ := sub_nonneg.mpr ht01
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hc_sq : c ^ 2 = (1 + p) / (1 - p) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hΨ_id : t * (1 - t) - (1 - p) * (t₀ * (1 - t₀)) =
      p * (t₁ * (1 - t₁)) + p * (1 - p) * δ ^ 2 := by
    dsimp [t, δ]; ring
  rw [hΨ_id]
  have hL_nonneg : 0 ≤ c * (p * (t₁ * (1 - t₁)) + p * (1 - p) * δ ^ 2) := by
    apply mul_nonneg hc_pos.le
    have : 0 ≤ t₁ * (1 - t₁) := mul_nonneg (le_trans ht0 ht01) (sub_nonneg.mpr ht1)
    positivity
  have hR_nonneg : 0 ≤ p * Real.sqrt ((c * (t₁ * (1 - t₁))) ^ 2 + δ ^ 2) :=
    mul_nonneg hp0.le (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ hL_nonneg hR_nonneg, mul_pow, Real.sq_sqrt (by positivity)]
  have hkey : 2 * (t₁ * (1 - t₁)) + (1 - p) * δ ^ 2 ≤ 1 / (1 + p) := by
    have hδle : δ ≤ t₁ := by dsimp [δ]; linarith
    have hδsq : δ ^ 2 ≤ t₁ ^ 2 := by nlinarith
    have h1 : 2 * (t₁ * (1 - t₁)) + (1 - p) * δ ^ 2 ≤ 2 * t₁ - (1 + p) * t₁ ^ 2 := by
      nlinarith
    have h2 : 2 * t₁ - (1 + p) * t₁ ^ 2 =
        1 / (1 + p) - (1 + p) * (t₁ - 1 / (1 + p)) ^ 2 := by
      field_simp [show (1 + p : ℝ) ≠ 0 by linarith]; ring
    have h3 : 0 ≤ (1 + p) * (t₁ - 1 / (1 + p)) ^ 2 := by positivity
    linarith
  have hmul : c ^ 2 * (1 - p) * (2 * (t₁ * (1 - t₁)) + (1 - p) * δ ^ 2) ≤ 1 := by
    rw [hc_sq]
    have h1p : (1 - p : ℝ) ≠ 0 := by linarith
    have h1pp : (1 + p : ℝ) ≠ 0 := by linarith
    have hsimp : (1 + p) / (1 - p) * (1 - p) = 1 + p := by field_simp [h1p]
    rw [hsimp]
    have := mul_le_mul_of_nonneg_left hkey (by linarith : (0 : ℝ) ≤ 1 + p)
    simpa [h1pp] using this
  have hexpand : p ^ 2 * ((c * (t₁ * (1 - t₁))) ^ 2 + δ ^ 2) -
      (c * (p * (t₁ * (1 - t₁)) + p * (1 - p) * δ ^ 2)) ^ 2 =
      p ^ 2 * δ ^ 2 * (1 - c ^ 2 * (1 - p) * (2 * (t₁ * (1 - t₁)) + (1 - p) * δ ^ 2)) := by
    ring
  have hnn : 0 ≤ p ^ 2 * δ ^ 2 *
      (1 - c ^ 2 * (1 - p) * (2 * (t₁ * (1 - t₁)) + (1 - p) * δ ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  have hsqR : (p * Real.sqrt ((c * (t₁ * (1 - t₁))) ^ 2 + δ ^ 2)) ^ 2 =
      p ^ 2 * ((c * (t₁ * (1 - t₁))) ^ 2 + δ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsqR, ← hc_sq, ← mul_pow]
  linarith

/-- Exactness of the 1D tensorization constant `√((1+p)/(1-p))`: for any larger `c'`,
`(t₀, t₁) = (0, 1/(1+p))` strictly violates the 1D tensorization inequality. -/
theorem onesided_isoperimetry_constant_exact {p c' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc' : Real.sqrt ((1 + p) / (1 - p)) < c') :
    let t₀ : ℝ := 0
    let t₁ : ℝ := 1 / (1 + p)
    let t : ℝ := (1 - p) * t₀ + p * t₁
    p * Real.sqrt ((c' * (t₁ * (1 - t₁))) ^ 2 + (t₁ - t₀) ^ 2) <
      c' * (t * (1 - t) - (1 - p) * (t₀ * (1 - t₀))) := by
  intro t₀ t₁ t
  have hc_pos : 0 < Real.sqrt ((1 + p) / (1 - p)) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hc'_pos : 0 < c' := lt_trans hc_pos hc'
  have hc'_sq : (1 + p) / (1 - p) < c' ^ 2 := by
    have := sq_lt_sq' (by linarith) hc'
    rwa [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at this
  have h1p : (0 : ℝ) < 1 + p := by linarith
  have h1mp : (0 : ℝ) < 1 - p := by linarith
  have ht1_pos : 0 < t₁ := div_pos one_pos h1p
  have ht1_lt1 : t₁ < 1 := (div_lt_one h1p).mpr (by linarith)
  have hΨ : t * (1 - t) - (1 - p) * (t₀ * (1 - t₀)) =
      p * (t₁ * (1 - t₁)) + p * (1 - p) * t₁ ^ 2 := by
    dsimp [t, t₀]; ring
  rw [hΨ]
  have hR_nonneg : 0 ≤ c' * (p * (t₁ * (1 - t₁)) + p * (1 - p) * t₁ ^ 2) := by positivity
  have hL_nonneg : 0 ≤ p * Real.sqrt ((c' * (t₁ * (1 - t₁))) ^ 2 + (t₁ - t₀) ^ 2) := by positivity
  rw [← sq_lt_sq₀ hL_nonneg hR_nonneg, mul_pow, Real.sq_sqrt (by positivity)]
  have hval : 2 * (t₁ * (1 - t₁)) + (1 - p) * t₁ ^ 2 = 1 / (1 + p) := by
    dsimp [t₁]; field_simp [h1p.ne']; ring
  have hgt : 1 < c' ^ 2 * (1 - p) * (2 * (t₁ * (1 - t₁)) + (1 - p) * t₁ ^ 2) := by
    rw [hval]
    have h1 : 1 + p < c' ^ 2 * (1 - p) := (div_lt_iff₀ h1mp).mp hc'_sq
    have := mul_lt_mul_of_pos_right h1 (div_pos one_pos h1p)
    simpa [h1p.ne'] using this
  have hdiff : (c' * (p * (t₁ * (1 - t₁)) + p * (1 - p) * t₁ ^ 2)) ^ 2 -
      p ^ 2 * ((c' * (t₁ * (1 - t₁))) ^ 2 + (t₁ - t₀) ^ 2) =
      p ^ 2 * t₁ ^ 2 * (c' ^ 2 * (1 - p) * (2 * (t₁ * (1 - t₁)) + (1 - p) * t₁ ^ 2) - 1) := by
    dsimp [t₀]; ring
  have hpos_prod : 0 < p ^ 2 * t₁ ^ 2 *
      (c' ^ 2 * (1 - p) * (2 * (t₁ * (1 - t₁)) + (1 - p) * t₁ ^ 2) - 1) := by
    have : 0 < p ^ 2 * t₁ ^ 2 := by positivity
    nlinarith
  linarith

/-- Theorem 2(1) (`thm:isoperimetry`): Exact one-sided `p`-biased isoperimetric inequality
`𝔼_p[√h(x)] ≥ √((1+p)/(1-p)) θ(p)(1 - θ(p))` for every `n ≥ 1`, `p ∈ (0, 1)`, and monotone `f`. -/
theorem onesided_isoperimetry :
    ∀ {n : ℕ} (p : ℝ) (_hp0 : 0 < p) (_hp1 : p < 1)
      (f : (Fin n → Bool) → Bool) (_hf : MonotoneBool f),
      Real.sqrt ((1 + p) / (1 - p)) * (boolMean f p * (1 - boolMean f p)) ≤
        muExpect p (fun x => Real.sqrt (innerSens f x : ℝ))
  | 0, p, hp0, hp1, f, _ => by
      -- For `n = 0`, `f` is constant so `θ(p) ∈ {0, 1}` and `θ(p)(1 - θ(p)) = 0`.
      have hconst : boolMean f p = 0 ∨ boolMean f p = 1 := by
        unfold boolMean muExpect bernoulliProb
        have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim x Fin.elim0
        rw [huniv, Finset.sum_singleton]
        cases f Fin.elim0 <;> simp [boolToReal]
      have hzero : boolMean f p * (1 - boolMean f p) = 0 := by
        rcases hconst with h | h <;> rw [h] <;> ring
      rw [hzero, mul_zero]
      exact muExpect_nonneg hp0.le hp1.le fun _ => Real.sqrt_nonneg _
  | n + 1, p, hp0, hp1, f, hf => by
      set c := Real.sqrt ((1 + p) / (1 - p))
      let f₀ : (Fin n → Bool) → Bool := fun x' => f (Fin.cons false x')
      let f₁ : (Fin n → Bool) → Bool := fun x' => f (Fin.cons true x')
      have hf₀ : MonotoneBool f₀ := by
        intro x y hxy hx
        apply hf (Fin.cons false x) (Fin.cons false y) _ hx
        intro i; refine Fin.cases ?_ ?_ i
        · simp
        · intro j hj; simpa using hxy j hj
      have hf₁ : MonotoneBool f₁ := by
        intro x y hxy hx
        apply hf (Fin.cons true x) (Fin.cons true y) _ hx
        intro i; refine Fin.cases ?_ ?_ i
        · simp
        · intro j hj; simpa using hxy j hj
      have h01 : ∀ x', f₀ x' = true → f₁ x' = true := by
        intro x' hx'
        apply hf (Fin.cons false x') (Fin.cons true x') _ hx'
        intro i; refine Fin.cases (by simp) (fun j hj => by simpa using hj) i
      set t₀ := boolMean f₀ p
      set t₁ := boolMean f₁ p
      have ht₀_bounds := boolMean_mem_Icc f₀ hp0.le hp1.le
      have ht₁_bounds := boolMean_mem_Icc f₁ hp0.le hp1.le
      have ht01 : t₀ ≤ t₁ := by
        apply muExpect_mono hp0.le hp1.le
        intro x'
        cases h0 : f₀ x'
        · cases h1 : f₁ x' <;> simp [boolToReal]
        · rw [h01 x' h0]
      -- Split expectation over `Fin (n+1) → Bool` by coordinate `0`
      have hsplit_expect : ∀ g : (Fin (n + 1) → Bool) → ℝ,
          muExpect p g =
            (1 - p) * muExpect p (fun x' => g (Fin.cons false x')) +
            p * muExpect p (fun x' => g (Fin.cons true x')) := by
        intro g
        unfold muExpect
        let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
          { toFun := fun ⟨b, x'⟩ => Fin.cons b x'
            invFun := fun x => (x 0, Fin.tail x)
            left_inv := fun ⟨b, x'⟩ => by ext <;> simp
            right_inv := fun x => Fin.cons_self_tail x }
        rw [← Equiv.sum_comp e]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hbp : ∀ (b : Bool) (x' : Fin n → Bool),
            bernoulliProb p (Fin.cons b x') = (if b then p else 1 - p) * bernoulliProb p x' := by
          intro b x'
          unfold bernoulliProb
          rw [Fin.prod_univ_succ]
          simp
        simp only [e, Equiv.coe_fn_mk, hbp, ↓reduceIte, Bool.false_eq_true, mul_assoc,
          ← Finset.mul_sum]
        ring
      have hmean : boolMean f p = (1 - p) * t₀ + p * t₁ := by
        unfold boolMean
        rw [hsplit_expect]
        rfl
      -- Inner sensitivity decomposition on `Fin.cons false x'` and `Fin.cons true x'`
      have hsens0 : ∀ x', innerSens f (Fin.cons false x') = innerSens f₀ x' := by
        intro x'
        unfold innerSens
        refine Finset.card_bij (fun i _ => i.pred (by
          intro h0; subst h0; simp at *)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hi
          have hcons : (Fin.cons false x' : Fin (n + 1) → Bool) i = x' (i.pred hi0) := by
            cases i using Fin.cases with
            | zero => exact absurd rfl hi0
            | succ j => rfl
          have hflip : bitFlip (Fin.cons false x') i = Fin.cons false (bitFlip x' (i.pred hi0)) := by
            cases i using Fin.cases with
            | zero => exact absurd rfl hi0
            | succ j =>
              funext k; cases k using Fin.cases with
              | zero => simp [bitFlip, Function.update_of_ne (Fin.succ_ne_zero j).symm]
              | succ l =>
                by_cases hlj : l = j
                · subst hlj; simp [bitFlip]
                · simp [bitFlip, hlj]
          exact ⟨hcons ▸ hi.1, hi.2.1, by simpa [f₀, hflip] using hi.2.2⟩
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have h1 : i₁ ≠ 0 := by intro h0; subst h0; simp at hi₁
          have h2 : i₂ ≠ 0 := by intro h0; subst h0; simp at hi₂
          cases i₁ using Fin.cases with
          | zero => exact absurd rfl h1
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero => exact absurd rfl h2
            | succ j₂ =>
              simp only [Fin.pred_succ] at h; rw [h]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.succ, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hflip : bitFlip (Fin.cons false x') j.succ = Fin.cons false (bitFlip x' j) := by
            funext k; cases k using Fin.cases with
            | zero => simp [bitFlip, Function.update_of_ne (Fin.succ_ne_zero j).symm]
            | succ l =>
              by_cases hlj : l = j
              · subst hlj; simp [bitFlip]
              · simp [bitFlip, hlj]
          exact ⟨by simpa using hj.1, hj.2.1, hflip ▸ hj.2.2⟩
      have hsens1 : ∀ x', (innerSens f (Fin.cons true x') : ℝ) =
          (innerSens f₁ x' : ℝ) + (if f₁ x' = true ∧ f₀ x' = false then (1 : ℝ) else 0) := by
        intro x'
        -- Split `innerSens f (Fin.cons true x')` into `i = 0` and `i = j.succ`
        have hnat : innerSens f (Fin.cons true x') =
            innerSens f₁ x' + (if f₁ x' = true ∧ f₀ x' = false then 1 else 0) := by
          unfold innerSens
          let S := Finset.univ.filter fun i : Fin (n + 1) =>
            (Fin.cons true x' : Fin (n + 1) → Bool) i = true ∧ f (Fin.cons true x') = true ∧
              f (bitFlip (Fin.cons true x') i) = false
          have h0flip : bitFlip (Fin.cons true x') 0 = Fin.cons false x' := by
            funext k; cases k using Fin.cases with
            | zero => simp [bitFlip]
            | succ l => simp [bitFlip]
          have hmem0 : (0 : Fin (n + 1)) ∈ S ↔ (f₁ x' = true ∧ f₀ x' = false) := by
            simp [S, h0flip, f₁, f₀]
          have herase : (S.erase 0).card =
              (Finset.univ.filter fun j : Fin n =>
                x' j = true ∧ f₁ x' = true ∧ f₁ (bitFlip x' j) = false).card := by
            refine Finset.card_bij (fun i hi => i.pred (Finset.ne_of_mem_erase hi)) ?_ ?_ ?_
            · intro i hi
              have hi0 := Finset.ne_of_mem_erase hi
              have hiS := Finset.mem_of_mem_erase hi
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS ⊢
              cases i using Fin.cases with
              | zero => exact absurd rfl hi0
              | succ j =>
                have hflip : bitFlip (Fin.cons true x') j.succ = Fin.cons true (bitFlip x' j) := by
                  funext k; cases k using Fin.cases with
                  | zero => simp [bitFlip, Function.update_of_ne (Fin.succ_ne_zero j).symm]
                  | succ l =>
                    by_cases hlj : l = j
                    · subst hlj; simp [bitFlip]
                    · simp [bitFlip, hlj]
                exact ⟨by simpa using hiS.1, hiS.2.1, by simpa [f₁, hflip] using hiS.2.2⟩
            · intro i₁ hi₁ i₂ hi₂ h
              have h1 := Finset.ne_of_mem_erase hi₁
              have h2 := Finset.ne_of_mem_erase hi₂
              cases i₁ using Fin.cases with
              | zero => exact absurd rfl h1
              | succ j₁ =>
                cases i₂ using Fin.cases with
                | zero => exact absurd rfl h2
                | succ j₂ => simp only [Fin.pred_succ] at h; rw [h]
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, ?_⟩, by simp⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              have hflip : bitFlip (Fin.cons true x') j.succ = Fin.cons true (bitFlip x' j) := by
                funext k; cases k using Fin.cases with
                | zero => simp [bitFlip, Function.update_of_ne (Fin.succ_ne_zero j).symm]
                | succ l =>
                  by_cases hlj : l = j
                  · subst hlj; simp [bitFlip]
                  · simp [bitFlip, hlj]
              exact ⟨by simpa using hj.1, hj.2.1, hflip ▸ hj.2.2⟩
          by_cases h0 : (0 : Fin (n + 1)) ∈ S
          · have hcond : f₁ x' = true ∧ f₀ x' = false := hmem0.mp h0
            rw [if_pos hcond, ← herase, Finset.card_erase_add_one h0]
          · have hcond : ¬(f₁ x' = true ∧ f₀ x' = false) := fun hc => h0 (hmem0.mpr hc)
            rw [if_neg hcond, add_zero, ← herase, Finset.erase_eq_of_notMem h0]
        rw [hnat]; push_cast; split_ifs <;> simp
      -- Apply induction hypothesis to `f₀` and `f₁`
      have ih₀ := onesided_isoperimetry p hp0 hp1 f₀ hf₀
      have ih₁ := onesided_isoperimetry p hp0 hp1 f₁ hf₁
      -- Minkowski on the `x_0 = true` branch
      let U : (Fin n → Bool) → ℝ := fun x' => Real.sqrt (innerSens f₁ x' : ℝ)
      let V : (Fin n → Bool) → ℝ := fun x' => if f₁ x' = true ∧ f₀ x' = false then 1 else 0
      have hEV : muExpect p V = t₁ - t₀ := by
        have hVeq : ∀ x', V x' = boolToReal (f₁ x') - boolToReal (f₀ x') := by
          intro x'
          dsimp only [V, boolToReal]
          cases h0 : f₀ x' <;> cases h1 : f₁ x'
          · norm_num
          · norm_num
          · exfalso; exact Bool.false_ne_true (h1 ▸ h01 x' h0)
          · norm_num
        have hVfn : V = fun x' => boolToReal (f₁ x') - boolToReal (f₀ x') := funext hVeq
        rw [hVfn, muExpect_sub]
        rfl
      have hmink : Real.sqrt ((muExpect p U) ^ 2 + (muExpect p V) ^ 2) ≤
          muExpect p (fun x' => Real.sqrt (innerSens f (Fin.cons true x') : ℝ)) := by
        have hUV : ∀ x', Real.sqrt (U x' ^ 2 + V x' ^ 2) =
            Real.sqrt (innerSens f (Fin.cons true x') : ℝ) := by
          intro x'
          rw [hsens1 x']
          congr 1
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          dsimp [V]; split_ifs <;> norm_num
        simp_rw [← hUV]
        exact minkowski_2d_finset Finset.univ (bernoulliProb p) U V
          (fun x' _ => bernoulliProb_nonneg hp0.le hp1.le x')
          (fun x' _ => Real.sqrt_nonneg _)
          (fun x' _ => by dsimp [V]; split_ifs <;> norm_num)
      have hmono_sqrt : Real.sqrt ((c * (t₁ * (1 - t₁))) ^ 2 + (t₁ - t₀) ^ 2) ≤
          Real.sqrt ((muExpect p U) ^ 2 + (muExpect p V) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hEV]
        have hcΨ_nonneg : 0 ≤ c * (t₁ * (1 - t₁)) :=
          mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg ht₁_bounds.1 (sub_nonneg.mpr ht₁_bounds.2))
        have hsq : (c * (t₁ * (1 - t₁))) ^ 2 ≤ (muExpect p U) ^ 2 :=
          sq_le_sq' (by linarith) ih₁
        linarith
      have hstep := onesided_tensor_step hp0 hp1 ht₀_bounds.1 ht01 ht₁_bounds.2
      rw [hsplit_expect]
      have hsens0_eq : muExpect p (fun x' => Real.sqrt (innerSens f (Fin.cons false x') : ℝ)) =
          muExpect p (fun x' => Real.sqrt (innerSens f₀ x' : ℝ)) := by
        congr 1; funext x'; rw [hsens0 x']
      rw [hsens0_eq, hmean]
      have h1 : c * ((1 - p) * t₀ + p * t₁) * (1 - ((1 - p) * t₀ + p * t₁)) =
          (1 - p) * (c * (t₀ * (1 - t₀))) +
          c * (((1 - p) * t₀ + p * t₁) * (1 - ((1 - p) * t₀ + p * t₁)) -
            (1 - p) * (t₀ * (1 - t₀))) := by ring
      have h2 : (1 - p) * (c * (t₀ * (1 - t₀))) ≤
          (1 - p) * muExpect p (fun x' => Real.sqrt (innerSens f₀ x' : ℝ)) :=
        mul_le_mul_of_nonneg_left ih₀ (by linarith)
      have h3 : p * Real.sqrt ((c * (t₁ * (1 - t₁))) ^ 2 + (t₁ - t₀) ^ 2) ≤
          p * muExpect p (fun x' => Real.sqrt (innerSens f (Fin.cons true x') : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hmono_sqrt hmink) hp0.le
      linarith

/-! ## Part 2: Tillich–Zémor Boundary Sensitivity and Stretched-Exponential BEC Decay -/

/-- Tillich–Zémor boundary sensitivity: for any binary linear code `C` and any erasure pattern `E`
with `innerSens (blkEvent C) E ≥ 1`, we have `innerSens (blkEvent C) E ≥ minDist C`. -/
theorem innerSens_blkEvent_ge_minDist {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool)
    (hpos : 1 ≤ innerSens (blkEvent C) E) :
    minDist C ≤ innerSens (blkEvent C) E := by
  -- Extract a pivotal coordinate `i₀ ∈ E`
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
  obtain ⟨hEi₀, hblkE, hblkFlip⟩ := hi₀
  simp only [blkEvent, decide_eq_true_eq, decide_eq_false_iff_not, not_le, Nat.lt_one_iff] at hblkE hblkFlip
  -- `erasedSubcode C E` has dimension ≥ 1, so it contains a nonzero codeword `c`.
  have hne_bot : erasedSubcode C E ≠ ⊥ := by
    intro hbot
    rw [erasedDim, codeDim, hbot, finrank_bot] at hblkE
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  -- Every nonzero `c' ∈ erasedSubcode C E` must satisfy `c' = c` (else `c + c'` avoids `i₀`).
  have hsub_bot : erasedSubcode C (bitFlip E i₀) = ⊥ := by
    rw [erasedDim, codeDim, Submodule.finrank_eq_zero] at hblkFlip
    exact hblkFlip
  have hci₀ : c i₀ = 1 := by
    by_contra hne1
    have h0 : c i₀ = 0 := by
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (c i₀) with h | h
      · exact h
      · exact absurd h hne1
    have hmem_flip : c ∈ erasedSubcode C (bitFlip E i₀) := by
      refine ⟨hc_mem.1, fun j hj => ?_⟩
      by_cases hji : j = i₀
      · subst hji; exact h0
      · exact hc_mem.2 j (by simpa [bitFlip, hji] using hj)
    rw [hsub_bot, Submodule.mem_bot] at hmem_flip
    exact hc_ne hmem_flip
  have huniq : ∀ c' ∈ erasedSubcode C E, c' ≠ 0 → c' = c := by
    intro c' hc' hc'_ne
    have hc'i₀ : c' i₀ = 1 := by
      by_contra hne1
      have h0 : c' i₀ = 0 := by
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases h01 (c' i₀) with h | h
        · exact h
        · exact absurd h hne1
      have hmem_flip : c' ∈ erasedSubcode C (bitFlip E i₀) := by
        refine ⟨hc'.1, fun j hj => ?_⟩
        by_cases hji : j = i₀
        · subst hji; exact h0
        · exact hc'.2 j (by simpa [bitFlip, hji] using hj)
      rw [hsub_bot, Submodule.mem_bot] at hmem_flip
      exact hc'_ne hmem_flip
    have hsum_mem : c' + c ∈ erasedSubcode C (bitFlip E i₀) := by
      refine ⟨C.add_mem hc'.1 hc_mem.1, fun j hj => ?_⟩
      by_cases hji : j = i₀
      · subst hji; simp only [Pi.add_apply, hc'i₀, hci₀]; decide
      · simp [hc'.2 j (by simpa [bitFlip, hji] using hj),
              hc_mem.2 j (by simpa [bitFlip, hji] using hj)]
    rw [hsub_bot, Submodule.mem_bot] at hsum_mem
    funext j
    have h0 := congr_fun hsum_mem j
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    have hchar : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hchar (c' j) (c j) h0
  -- Every `j ∈ supp c` is pivotal for `blkEvent C` at `E`
  have hsupp_sub : supp c ⊆ Finset.univ.filter (fun j : Fin n =>
      E j = true ∧ blkEvent C E = true ∧ blkEvent C (bitFlip E j) = false) := by
    intro j hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hEj : E j = true := by
      cases h : E j
      · exact absurd (hc_mem.2 j h) hj
      · rfl
    refine ⟨hEj, by simp [blkEvent, hblkE], ?_⟩
    simp only [blkEvent, decide_eq_false_iff_not, not_le, Nat.lt_one_iff]
    have hbotj : erasedSubcode C (bitFlip E j) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c' hc'
      by_contra hc'_ne
      have hc'E : c' ∈ erasedSubcode C E := by
        refine ⟨hc'.1, fun k hk => hc'.2 k ?_⟩
        by_cases hkj : k = j
        · subst hkj; simp [bitFlip, hEj]
        · simpa [bitFlip, hkj] using hk
      have heq := huniq c' hc'E hc'_ne
      subst heq
      exact hj (hc'.2 j (by simp [bitFlip, hEj]))
    simp [erasedDim, codeDim, hbotj]
  have hcard_le : wt c ≤ innerSens (blkEvent C) E := Finset.card_le_card hsupp_sub
  have hd_le : minDist C ≤ wt c := Nat.sInf_le ⟨c, hc_mem.1, hc_ne, rfl⟩
  exact le_trans hd_le hcard_le

/-- Pointwise bound `√d(C) * √h(E) ≤ h(E)` for `blkEvent C`. -/
lemma sqrt_minDist_mul_sqrt_innerSens_le {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool) :
    Real.sqrt (minDist C : ℝ) * Real.sqrt (innerSens (blkEvent C) E : ℝ) ≤
      (innerSens (blkEvent C) E : ℝ) := by
  by_cases h0 : innerSens (blkEvent C) E = 0
  · simp [h0]
  · have hpos : 1 ≤ innerSens (blkEvent C) E := Nat.one_le_iff_ne_zero.mpr h0
    have hd : (minDist C : ℝ) ≤ (innerSens (blkEvent C) E : ℝ) := by
      exact_mod_cast innerSens_blkEvent_ge_minDist C E hpos
    calc Real.sqrt (minDist C : ℝ) * Real.sqrt (innerSens (blkEvent C) E : ℝ)
        ≤ Real.sqrt (innerSens (blkEvent C) E : ℝ) * Real.sqrt (innerSens (blkEvent C) E : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _)
      _ = (innerSens (blkEvent C) E : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- On `BEC(ε)`, `blockMapError C (becChannel ε) ≤ thetaBlk C ε`. -/
theorem blockMapError_bec_le_thetaBlk {n : ℕ} (C : BinaryLinearCode n)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    blockMapError C (becChannel ε h0 h1) ≤ thetaBlk C ε := by
  unfold blockMapError thetaBlk boolMean muExpect
  -- Group outputs `y : Fin n → Bool × ZMod 2` by their erasure pattern `E i = (y i).1`
  let W := becChannel ε h0 h1
  have hterm : ∀ E : Fin n → Bool,
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool × ZMod 2 => (fun i => (y i).1) = E),
        bmsProdTrans W 0 y *
          (1 - if (0 : C) ∈ mlSet W C y then (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0) ≤
      bernoulliProb ε E * boolToReal (blkEvent C E) := by
    intro E
    by_cases hE : blkEvent C E = true
    · simp only [hE, boolToReal, ↓reduceIte, mul_one]
      -- Bound each error factor by `1`, then sum `bmsProdTrans W 0 y` over `y` with erasure pattern `E`.
      calc ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool × ZMod 2 => (fun i => (y i).1) = E),
            bmsProdTrans W 0 y *
              (1 - if (0 : C) ∈ mlSet W C y then (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0)
          ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool × ZMod 2 => (fun i => (y i).1) = E),
              bmsProdTrans W 0 y := by
            apply Finset.sum_le_sum; intro y _
            exact mul_le_of_le_one_right (bmsProdTrans_nonneg W 0 y) (by
              split_ifs
              · have : (0 : ℝ) ≤ 1 / ((mlSet W C y).card : ℝ) := by positivity
                linarith
              · linarith)
        _ = bernoulliProb ε E := by
            -- Bijection with `b : Fin n → ZMod 2`, summing `∏_i W(E i, b i | 0)`
            let e : (Fin n → ZMod 2) → (Fin n → Bool × ZMod 2) := fun b i => (E i, b i)
            have hsum_eq : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool × ZMod 2 => (fun i => (y i).1) = E),
                bmsProdTrans W 0 y = ∑ b : Fin n → ZMod 2, bmsProdTrans W 0 (e b) := by
              refine (Finset.sum_nbij e ?_ ?_ ?_ ?_).symm
              · intro b _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
              · intro b₁ _ b₂ _ h; funext i; exact congr_arg Prod.snd (congr_fun h i)
              · intro y hy
                rw [Finset.mem_coe, Finset.mem_filter] at hy
                refine ⟨fun i => (y i).2, Finset.mem_univ _, ?_⟩
                funext i; ext
                · exact (congr_fun hy.2 i).symm
                · rfl
              · intro _ _; rfl
            rw [hsum_eq]
            unfold bmsProdTrans bmsTrans bernoulliProb W becChannel
            simp only [e, Pi.zero_apply]
            have hfp := (Fintype.prod_sum (fun (i : Fin n) (bi : ZMod 2) =>
              (if E i then ε else 1 - ε) * (if bi = 0 then 1 - (if E i then (1 / 2 : ℝ) else 0)
                else if E i then 1 / 2 else 0))).symm
            rw [hfp]
            apply Finset.prod_congr rfl
            intro i _
            have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
            rw [hZ2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
            cases E i <;> simp <;> ring
    · -- When `D_C(E) = 0`, for any `y` with `bmsProdTrans W 0 y > 0`, `mlSet W C y = {0}`, so error is `0`.
      have hEf : blkEvent C E = false := Bool.eq_false_iff.mpr hE
      simp only [hEf, boolToReal, Bool.false_eq_true, ↓reduceIte, mul_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases hpos : bmsProdTrans W 0 y = 0
      · simp [hpos]
      · -- Every non-erased coordinate `E i = false` must have `(y i).2 = 0`
        have hobs : ∀ i, E i = false → (y i).2 = 0 := by
          intro i hEi
          by_contra hne0
          apply hpos
          unfold bmsProdTrans
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          have hy1 : (y i).1 = false := (congr_fun hy i).trans hEi
          simp [bmsTrans, W, becChannel, hy1, hne0]
        -- Any nonzero `c ∈ C` differs from `0` at some `i` with `E i = false`, so `bmsProdTrans W c y = 0`
        have hml : mlSet W C y = {0} := by
          ext ⟨c, hc⟩
          simp only [mlSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hmax
            by_contra hc_ne
            have hnot_erased : ∃ i, E i = false ∧ c i ≠ 0 := by
              by_contra hall
              push Not at hall
              have hmem : c ∈ erasedSubcode C E := ⟨hc, hall⟩
              have hdim0 : erasedDim C E = 0 := by
                simp only [blkEvent, decide_eq_false_iff_not, not_le, Nat.lt_one_iff] at hEf
                exact hEf
              rw [erasedDim, codeDim, Submodule.finrank_eq_zero] at hdim0
              rw [hdim0, Submodule.mem_bot] at hmem
              exact hc_ne (Subtype.ext hmem)
            obtain ⟨i, hEi, hci⟩ := hnot_erased
            have hzero_c : bmsProdTrans W c y = 0 := by
              unfold bmsProdTrans
              apply Finset.prod_eq_zero (Finset.mem_univ i)
              have hy1 : (y i).1 = false := (congr_fun hy i).trans hEi
              have hy2 : (y i).2 = 0 := hobs i hEi
              have hneq : (y i).2 ≠ c i := by rw [hy2]; exact Ne.symm hci
              simp [bmsTrans, W, becChannel, hy1, hneq]
            have hle0 := hmax 0
            rw [hzero_c] at hle0
            have hge0 := bmsProdTrans_nonneg W 0 y
            exact hpos (le_antisymm hle0 hge0)
          · intro hc0
            have hc' : c = 0 := congr_arg Subtype.val hc0
            subst hc'
            intro ⟨c', hc'⟩
            by_cases hc'0 : c' = 0
            · subst hc'0; exact le_rfl
            · have hnot_erased : ∃ i, E i = false ∧ c' i ≠ 0 := by
                by_contra hall
                push Not at hall
                have hmem : c' ∈ erasedSubcode C E := ⟨hc', hall⟩
                have hdim0 : erasedDim C E = 0 := by
                  simp only [blkEvent, decide_eq_false_iff_not, not_le, Nat.lt_one_iff] at hEf
                  exact hEf
                rw [erasedDim, codeDim, Submodule.finrank_eq_zero] at hdim0
                rw [hdim0, Submodule.mem_bot] at hmem
                exact hc'0 hmem
              obtain ⟨i, hEi, hci⟩ := hnot_erased
              have hzero_c' : bmsProdTrans W c' y = 0 := by
                unfold bmsProdTrans
                apply Finset.prod_eq_zero (Finset.mem_univ i)
                have hy1 : (y i).1 = false := (congr_fun hy i).trans hEi
                have hy2 : (y i).2 = 0 := hobs i hEi
                have hneq : (y i).2 ≠ c' i := by rw [hy2]; exact Ne.symm hci
                simp [bmsTrans, W, becChannel, hy1, hneq]
              rw [hzero_c']
              exact bmsProdTrans_nonneg W 0 y
        simp [hml]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin n → Bool)))
    (g := fun y : Fin n → Bool × ZMod 2 => fun i => (y i).1)
    (f := fun y => bmsProdTrans W 0 y *
      (1 - if (0 : C) ∈ mlSet W C y then (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0))
    (fun _ _ => Finset.mem_univ _)
  calc ∑ y : Fin n → W.Ω × ZMod 2, bmsProdTrans W 0 y *
        (1 - if (0 : C) ∈ mlSet W C y then (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0)
      = ∑ E : Fin n → Bool,
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool × ZMod 2 => (fun i => (y i).1) = E),
            bmsProdTrans W 0 y *
              (1 - if (0 : C) ∈ mlSet W C y then (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0) :=
        hfiber.symm
    _ ≤ ∑ E : Fin n → Bool, bernoulliProb ε E * boolToReal (blkEvent C E) :=
        Finset.sum_le_sum fun E _ => hterm E

/-- `b_C(ε) ≤ n * θ_blk(ε)` since `D_C(E) ≤ n * 1_{D_C(E) ≥ 1}`. -/
lemma bC_le_n_mul_thetaBlk {n : ℕ} (C : BinaryLinearCode n) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    bC C ε ≤ (n : ℝ) * thetaBlk C ε := by
  unfold bC thetaBlk boolMean
  rw [← muExpect_smul]
  apply muExpect_mono h0 h1
  intro E
  by_cases hE : blkEvent C E = true
  · simp only [hE, boolToReal, ↓reduceIte, mul_one]
    exact_mod_cast codeDim_le (erasedSubcode C E)
  · have hEf : blkEvent C E = false := Bool.eq_false_iff.mpr hE
    simp only [hEf, boolToReal, Bool.false_eq_true, ↓reduceIte, mul_zero]
    simp only [blkEvent, decide_eq_false_iff_not, not_le, Nat.lt_one_iff] at hEf
    simp [hEf]

/-- Theorem 2(2) (`thm:isoperimetry`): Stretched-exponential BEC block-MAP and `b_C` decay
from any anchor `ε₁` with `θ_blk(ε₁) ≤ 1/2`. -/
theorem stretched_exp_bec_decay {n : ℕ} (C : BinaryLinearCode n)
    {ε ε₁ : ℝ} (hε0 : 0 < ε) (hεε₁ : ε < ε₁) (hε₁1 : ε₁ < 1)
    (hanchor : thetaBlk C ε₁ ≤ 1 / 2) :
    blockMapError C (becChannel ε hε0.le (le_trans hεε₁.le hε₁1.le)) ≤ thetaBlk C ε ∧
    thetaBlk C ε ≤ Real.exp (-Real.sqrt (minDist C : ℝ) * Phi ε ε₁) ∧
    bC C ε ≤ (n : ℝ) * Real.exp (-Real.sqrt (minDist C : ℝ) * Phi ε ε₁) := by
  have hε1 : ε ≤ 1 := le_trans hεε₁.le hε₁1.le
  have hmap := blockMapError_bec_le_thetaBlk C hε0.le hε1
  -- Main bound: `thetaBlk C ε ≤ exp(-√d(C) * Phi ε ε₁)`
  have hmain : thetaBlk C ε ≤ Real.exp (-Real.sqrt (minDist C : ℝ) * Phi ε ε₁) := by
    by_cases hθ0 : thetaBlk C ε = 0
    · rw [hθ0]; exact (Real.exp_pos _).le
    · have hθ_pos : 0 < thetaBlk C ε :=
        lt_of_le_of_ne (boolMean_mem_Icc (blkEvent C) hε0.le hε1).1 (Ne.symm hθ0)
      -- `thetaBlk C` is monotone nondecreasing on `[ε, ε₁]` (since its derivative is `≥ 0`)
      have hderiv_ge : ∀ s ∈ Set.Icc ε ε₁,
          HasDerivAt (thetaBlk C) (∑ j : Fin n, influence (blkEvent C) j s) s :=
        fun s _ => hasDerivAt_boolMean_russo (blkEvent_monotone C) s
      have hderiv_nonneg : ∀ s ∈ Set.Icc ε ε₁,
          0 ≤ ∑ j : Fin n, influence (blkEvent C) j s := by
        intro s hs
        apply Finset.sum_nonneg; intro j _
        apply muExpect_nonneg (le_trans hε0.le hs.1) (le_trans hs.2 hε₁1.le)
        intro E; split_ifs <;> norm_num
      have hmono_theta : MonotoneOn (thetaBlk C) (Set.Icc ε ε₁) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc ε ε₁)
        · exact fun s hs => (hderiv_ge s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hderiv_ge s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hderiv_ge s (interior_subset hs)).deriv]
          exact hderiv_nonneg s (interior_subset hs)
      -- Hence `0 < thetaBlk C s ≤ 1/2 < 1` on `[ε, ε₁]`
      have hθ_in : ∀ s ∈ Set.Icc ε ε₁, 0 < thetaBlk C s ∧ thetaBlk C s < 1 := by
        intro s hs
        have hlo := hmono_theta ⟨le_rfl, hεε₁.le⟩ hs hs.1
        have hhi := hmono_theta hs ⟨hεε₁.le, le_rfl⟩ hs.2
        exact ⟨lt_of_lt_of_le hθ_pos hlo, by linarith⟩
      -- Log-odds function `L(s) = -ln((1 - θ(s)) / θ(s)) = ln(θ(s)) - ln(1 - θ(s))`
      let L : ℝ → ℝ := fun s => Real.log (thetaBlk C s) - Real.log (1 - thetaBlk C s)
      have hL_deriv : ∀ s ∈ Set.Icc ε ε₁,
          HasDerivAt L
            ((∑ j : Fin n, influence (blkEvent C) j s) / (thetaBlk C s * (1 - thetaBlk C s))) s := by
        intro s hs
        have ⟨hpos, hlt1⟩ := hθ_in s hs
        have h1m : 1 - thetaBlk C s ≠ 0 := by linarith
        have hlog1 : HasDerivAt (fun t => Real.log (thetaBlk C t))
            ((∑ j : Fin n, influence (blkEvent C) j s) / thetaBlk C s) s :=
          (hderiv_ge s hs).log hpos.ne'
        have hlog2 : HasDerivAt (fun t => Real.log (1 - thetaBlk C t))
            (-(∑ j : Fin n, influence (blkEvent C) j s) / (1 - thetaBlk C s)) s := by
          have hsub : HasDerivAt (fun t => 1 - thetaBlk C t)
              (-(∑ j : Fin n, influence (blkEvent C) j s)) s := by
            have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hderiv_ge s hs)
            simpa only [zero_sub] using h
          exact hsub.log h1m
        convert hlog1.sub hlog2 using 1
        field_simp [hpos.ne', h1m]
        ring
      -- Differential inequality: `L'(s) ≥ √d(C) * (1/s) * √((1+s)/(1-s))` on `[ε, ε₁]`
      have hL_ge : ∀ s ∈ Set.Icc ε ε₁,
          Real.sqrt (minDist C : ℝ) * ((1 / s) * Real.sqrt ((1 + s) / (1 - s))) ≤
            (∑ j : Fin n, influence (blkEvent C) j s) / (thetaBlk C s * (1 - thetaBlk C s)) := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
        have hs1 : s < 1 := lt_of_le_of_lt hs.2 hε₁1
        have ⟨hθp, hθ1⟩ := hθ_in s hs
        have hvar_pos : 0 < thetaBlk C s * (1 - thetaBlk C s) := mul_pos hθp (sub_pos.mpr hθ1)
        rw [le_div_iff₀ hvar_pos]
        have hiso := onesided_isoperimetry s hs0 hs1 (blkEvent C) (blkEvent_monotone C)
        have hrusso := mul_deriv_boolMean_eq_innerSens (blkEvent_monotone C) s
        have hpt : Real.sqrt (minDist C : ℝ) *
            muExpect s (fun E => Real.sqrt (innerSens (blkEvent C) E : ℝ)) ≤
            muExpect s (fun E => (innerSens (blkEvent C) E : ℝ)) := by
          rw [← muExpect_smul]
          exact muExpect_mono hs0.le hs1.le (sqrt_minDist_mul_sqrt_innerSens_le C)
        have hcomb : Real.sqrt (minDist C : ℝ) *
            (Real.sqrt ((1 + s) / (1 - s)) * (thetaBlk C s * (1 - thetaBlk C s))) ≤
            s * ∑ j : Fin n, influence (blkEvent C) j s := by
          rw [hrusso]
          exact le_trans (mul_le_mul_of_nonneg_left hiso (Real.sqrt_nonneg _)) hpt
        have := (div_le_iff₀' hs0).mpr hcomb
        calc Real.sqrt (minDist C : ℝ) * (1 / s * Real.sqrt ((1 + s) / (1 - s))) *
              (thetaBlk C s * (1 - thetaBlk C s))
            = (Real.sqrt (minDist C : ℝ) *
                (Real.sqrt ((1 + s) / (1 - s)) * (thetaBlk C s * (1 - thetaBlk C s)))) / s := by
              ring
          _ ≤ ∑ j : Fin n, influence (blkEvent C) j s := this
      -- Integrate from `ε` to `ε₁`
      have hcont_rhs : ContinuousOn (fun s =>
          (∑ j : Fin n, influence (blkEvent C) j s) / (thetaBlk C s * (1 - thetaBlk C s)))
          (Set.Icc ε ε₁) := by
        apply ContinuousOn.div
        · have hc1 : Continuous (fun s => ∑ j : Fin n, influence (blkEvent C) j s) := by
            refine continuous_finset_sum' (Finset.univ : Finset (Fin n)) _ fun j _ => ?_
            unfold influence muExpect bernoulliProb
            refine continuous_finset_sum' (Finset.univ : Finset (Fin n → Bool)) _ fun E _ => ?_
            refine Continuous.mul ?_ continuous_const
            refine continuous_finset_prod' (Finset.univ : Finset (Fin n)) _ fun i _ => ?_
            cases E i
            · exact continuous_const.sub continuous_id
            · exact continuous_id
          exact hc1.continuousOn
        · have hct : Continuous (thetaBlk C) := by
            unfold thetaBlk boolMean muExpect bernoulliProb
            refine continuous_finset_sum' (Finset.univ : Finset (Fin n → Bool)) _ fun E _ => ?_
            refine Continuous.mul ?_ continuous_const
            refine continuous_finset_prod' (Finset.univ : Finset (Fin n)) _ fun i _ => ?_
            cases E i
            · exact continuous_const.sub continuous_id
            · exact continuous_id
          exact (hct.mul (continuous_const.sub hct)).continuousOn
        · intro s hs
          have ⟨hθp, hθ1⟩ := hθ_in s hs
          exact (mul_pos hθp (sub_pos.mpr hθ1)).ne'
      have hcont_lhs : ContinuousOn (fun s =>
          Real.sqrt (minDist C : ℝ) * ((1 / s) * Real.sqrt ((1 + s) / (1 - s))))
          (Set.Icc ε ε₁) := by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.mul
        · exact continuousOn_const.div continuousOn_id (fun s hs => (lt_of_lt_of_le hε0 hs.1).ne')
        · apply ContinuousOn.sqrt
          exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id)
            (fun s hs => (sub_pos.mpr (lt_of_le_of_lt hs.2 hε₁1)).ne')
      have hint_le : ∫ s in ε..ε₁,
          Real.sqrt (minDist C : ℝ) * ((1 / s) * Real.sqrt ((1 + s) / (1 - s))) ≤
          ∫ s in ε..ε₁,
            (∑ j : Fin n, influence (blkEvent C) j s) / (thetaBlk C s * (1 - thetaBlk C s)) := by
        apply intervalIntegral.integral_mono_on hεε₁.le
        · exact hcont_lhs.intervalIntegrable_of_Icc hεε₁.le
        · exact hcont_rhs.intervalIntegrable_of_Icc hεε₁.le
        · exact hL_ge
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hL_deriv s (by
            rwa [Set.uIcc_of_le hεε₁.le] at hs))
            (hcont_rhs.intervalIntegrable_of_Icc hεε₁.le)] at hint_le
      -- `L ε₁ ≤ 0` since `thetaBlk C ε₁ ≤ 1/2`
      have hLε₁ : L ε₁ ≤ 0 := by
        have ⟨hpos₁, _⟩ := hθ_in ε₁ ⟨hεε₁.le, le_rfl⟩
        have hle : thetaBlk C ε₁ ≤ 1 - thetaBlk C ε₁ := by linarith
        dsimp [L]
        linarith [Real.log_le_log hpos₁ hle]
      -- Hence `Real.log (thetaBlk C ε) ≤ - √d(C) * Phi ε ε₁`
      have hlog_le : Real.log (thetaBlk C ε) ≤ -Real.sqrt (minDist C : ℝ) * Phi ε ε₁ := by
        have hθ1 := (hθ_in ε ⟨le_rfl, hεε₁.le⟩).2
        have h1m_le : 1 - thetaBlk C ε ≤ 1 := by linarith
        have hlog1m : Real.log (1 - thetaBlk C ε) ≤ 0 := Real.log_nonpos (by linarith) h1m_le
        dsimp [L, Phi] at hint_le hLε₁ ⊢
        linarith
      calc thetaBlk C ε = Real.exp (Real.log (thetaBlk C ε)) := (Real.exp_log hθ_pos).symm
        _ ≤ Real.exp (-Real.sqrt (minDist C : ℝ) * Phi ε ε₁) := Real.exp_le_exp.mpr hlog_le
  refine ⟨hmap, hmain, ?_⟩
  exact le_trans (bC_le_n_mul_thetaBlk C hε0.le hε1)
    (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg n))

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
