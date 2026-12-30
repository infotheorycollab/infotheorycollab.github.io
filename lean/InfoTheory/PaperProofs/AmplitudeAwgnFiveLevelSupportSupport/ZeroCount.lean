import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Lemma 1: Gaussian Convolution Zero Bound (`lem:zero-count`)

Formalizes all three parts of Lemma 1 in `main.tex`:
1. `outPdf_deriv_zeros_le` and `outPdf_sub_const_zeros_le`:
   For any canonical `K`-atom discrete input `P`, `p_P'` has at most `2K - 1` real zeros counted
   with multiplicity, and `p_P - c` has at most `2K` real zeros counted with multiplicity.
2. `gaussConv_zeros_le`:
   For any nonzero continuous function `f : ℝ → ℝ` of polynomial growth with at most `m` Karlin
   sign changes on `ℝ`, its Gaussian convolution `(φ * f)(x)` is `C^∞` and has at most `m` real
   zeros counted with multiplicity.
3. `shiftedKKT_zeros_le`:
   For any canonical `K`-atom discrete input `P`, `G_P(x) = i_P(x) - i_P(A)` has at most `2K`
   real zeros counted with multiplicity.
-/

open scoped BigOperators Real
open MeasureTheory Filter

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-! ### Zeros with multiplicity and Rolle's theorem -/

/-- `h` vanishes to order at least `m` at `z`: all derivatives of order `< m` vanish at `z`. -/
def VanishesToOrder (h : ℝ → ℝ) (z : ℝ) (m : ℕ) : Prop :=
  ∀ k < m, iteratedDeriv k h z = 0

/-- `h` has at most `N` real zeros counted with multiplicity. -/
def HasAtMostZerosWithMult (h : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ (s : ℕ) (z : Fin s → ℝ) (m : Fin s → ℕ),
    StrictMono z → (∀ i, 1 ≤ m i) → (∀ i, VanishesToOrder h (z i) (m i)) →
    ∑ i, m i ≤ N

lemma vanishesToOrder_mono {h : ℝ → ℝ} {z : ℝ} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (hvan : VanishesToOrder h z m₂) : VanishesToOrder h z m₁ :=
  fun k hk => hvan k (lt_of_lt_of_le hk hle)

lemma hasAtMostZerosWithMult_mono {h : ℝ → ℝ} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂)
    (hz : HasAtMostZerosWithMult h N₁) : HasAtMostZerosWithMult h N₂ :=
  fun s z m hsm hm hv => (hz s z m hsm hm hv).trans hle

lemma vanishesToOrder_deriv {h : ℝ → ℝ} {z : ℝ} {m : ℕ}
    (hvan : VanishesToOrder h z m) : VanishesToOrder (deriv h) z (m - 1) := by
  intro k hk
  rw [← iteratedDeriv_succ']
  exact hvan (k + 1) (by omega)

/-- Multiplying by a smooth nonvanishing function preserves vanishing to order `m`. -/
lemma vanishesToOrder_mul_of_ne_zero {g h : ℝ → ℝ} {z : ℝ} {m : ℕ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hvan : VanishesToOrder h z m) : VanishesToOrder (fun x => g x * h x) z m := by
  intro k hk
  have hmul : iteratedDeriv k (fun x => g x * h x) z =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i g z * iteratedDeriv (k - i) h z := by
    have := iteratedDeriv_mul (x := z) (n := k) (f := g) (g := h)
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))
      (hh.contDiffAt.of_le (by exact_mod_cast le_top))
    simpa [Pi.mul_def, mul_assoc] using this
  rw [hmul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : k - i < m := by
    have := Finset.mem_range.mp hi
    omega
  rw [hvan (k - i) hik, mul_zero]

/-- Multiplying by a smooth nonvanishing function preserves `HasAtMostZerosWithMult`. -/
lemma hasAtMostZerosWithMult_of_mul_ne_zero {g h : ℝ → ℝ} {N : ℕ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hgh : HasAtMostZerosWithMult (fun x => g x * h x) N) :
    HasAtMostZerosWithMult h N := by
  intro s z m hsm hm hv
  exact hgh s z m hsm hm (fun i => vanishesToOrder_mul_of_ne_zero hg hh (hv i))

lemma hasAtMostZerosWithMult_mul_of_ne_zero {g h : ℝ → ℝ} {N : ℕ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hg0 : ∀ x, g x ≠ 0)
    (hhN : HasAtMostZerosWithMult h N) :
    HasAtMostZerosWithMult (fun x => g x * h x) N := by
  have hginv : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹) := hg.inv hg0
  have hgh : ContDiff ℝ (⊤ : ℕ∞) (fun x => g x * h x) := hg.mul hh
  have heq : (fun x => (g x)⁻¹ * (g x * h x)) = h := by
    ext x; field_simp [hg0 x]
  refine hasAtMostZerosWithMult_of_mul_ne_zero hginv hgh ?_
  rwa [heq]

/-- Helper: filtering a strictly increasing family with nonnegative weights drops zero weights
    while preserving the sum and strict monotonicity. -/
lemma exists_strictMono_pos_of_nonneg {k : ℕ} (u : Fin k → ℝ) (c : Fin k → ℕ)
    (hsm : StrictMono u) :
    ∃ (s' : ℕ) (u' : Fin s' → ℝ) (c' : Fin s' → ℕ),
      StrictMono u' ∧ (∀ j, 1 ≤ c' j) ∧
      (∀ j, ∃ i, u' j = u i ∧ c' j = c i) ∧
      ∑ j, c' j = ∑ i, c i := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun i => 0 < c i)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  refine ⟨S.card, fun j => u (e j).1, fun j => c (e j).1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact hsm (e.strictMono hab)
  · intro j
    have hmem : (e j).1 ∈ S := (e j).2
    exact Nat.succ_le_of_lt (Finset.mem_filter.mp hmem).2
  · intro j
    exact ⟨(e j).1, rfl, rfl⟩
  · calc ∑ j : Fin S.card, c (e j).1
        = ∑ x : S, c x.1 := Equiv.sum_comp e.toEquiv (fun x : S => c x.1)
      _ = ∑ i ∈ S, c i := Finset.sum_coe_sort S c
      _ = ∑ i : Fin k, c i := by
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          have hnot : ¬ (0 < c i) := by
            intro hpos; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
          omega

/-- Rolle's theorem with multiplicities: if `h` is smooth and `deriv h` has at most `N` real zeros
    counted with multiplicity, then `h` has at most `N + 1` real zeros counted with multiplicity. -/
theorem rolle_zeros_with_mult {h : ℝ → ℝ} {N : ℕ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hderiv : HasAtMostZerosWithMult (deriv h) N) :
    HasAtMostZerosWithMult h (N + 1) := by
  intro s z m hsm hm hv
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hw_ex : ∀ i : Fin (s - 1), ∃ w : ℝ,
        z ⟨i.1, by omega⟩ < w ∧ w < z ⟨i.1 + 1, by omega⟩ ∧ deriv h w = 0 := by
      intro i
      have hlt : z ⟨i.1, by omega⟩ < z ⟨i.1 + 1, by omega⟩ :=
        hsm (show (⟨i.1, by omega⟩ : Fin s) < ⟨i.1 + 1, by omega⟩ by simp [Fin.lt_def])
      have h0 : h (z ⟨i.1, by omega⟩) = h (z ⟨i.1 + 1, by omega⟩) := by
        have h1 := hv ⟨i.1, by omega⟩ 0 (hm _)
        have h2 := hv ⟨i.1 + 1, by omega⟩ 0 (hm _)
        simp only [iteratedDeriv_zero] at h1 h2
        rw [h1, h2]
      obtain ⟨w, ⟨hw1, hw2⟩, hdw⟩ := exists_deriv_eq_zero hlt
        (hh.continuous.continuousOn) h0
      exact ⟨w, hw1, hw2, hdw⟩
    choose w hw_gt hw_lt hdw using hw_ex
    let u : Fin (2 * s - 1) → ℝ := fun idx =>
      if hpar : idx.1 % 2 = 0 then z ⟨idx.1 / 2, by omega⟩
      else w ⟨idx.1 / 2, by omega⟩
    let c : Fin (2 * s - 1) → ℕ := fun idx =>
      if hpar : idx.1 % 2 = 0 then m ⟨idx.1 / 2, by omega⟩ - 1
      else 1
    have hu_mono : StrictMono u := by
      have hadj : ∀ k (hk : k + 1 < 2 * s - 1), u ⟨k, by omega⟩ < u ⟨k + 1, hk⟩ := by
        intro k hk
        dsimp only [u]
        by_cases hpar : k % 2 = 0
        · have hpar' : ¬ (k + 1) % 2 = 0 := by omega
          simp only [hpar, hpar', ↓reduceDIte]
          have hdiv : (k + 1) / 2 = k / 2 := by omega
          simpa [hdiv] using hw_gt ⟨k / 2, by omega⟩
        · have hpar' : (k + 1) % 2 = 0 := by omega
          simp only [hpar, hpar', ↓reduceDIte]
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
          simpa [hdiv] using hw_lt ⟨k / 2, by omega⟩
      have hnat : ∀ j (hj : j < 2 * s - 1) i (hi : i < j), u ⟨i, by omega⟩ < u ⟨j, hj⟩ := by
        intro j
        induction j with
        | zero => intro _ i hi; omega
        | succ j ih =>
          intro hj i hi
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · exact lt_trans (ih (by omega) i hlt) (hadj j hj)
          · exact hadj i hj
      intro a b hab
      exact hnat b.1 b.isLt a.1 hab
    have hvan_u : ∀ idx : Fin (2 * s - 1), VanishesToOrder (deriv h) (u idx) (c idx) := by
      intro idx
      dsimp only [u, c]
      by_cases hpar : idx.1 % 2 = 0
      · simp only [hpar, ↓reduceDIte]
        exact vanishesToOrder_deriv (hv ⟨idx.1 / 2, by omega⟩)
      · simp only [hpar, ↓reduceDIte]
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using hdw ⟨idx.1 / 2, by omega⟩
    obtain ⟨s', u', c', hu'_sm, hc'_pos, hrel, hsum_eq⟩ := exists_strictMono_pos_of_nonneg u c hu_mono
    have hvan_u' : ∀ j, VanishesToOrder (deriv h) (u' j) (c' j) := by
      intro j
      obtain ⟨idx, h1, h2⟩ := hrel j
      rw [h1, h2]
      exact hvan_u idx
    have hleN : ∑ j, c' j ≤ N := hderiv s' u' c' hu'_sm hc'_pos hvan_u'
    rw [hsum_eq] at hleN
    have hsum_c : ∑ idx : Fin (2 * s - 1), c idx = (∑ i : Fin s, (m i - 1)) + (s - 1) := by
      have hsplit : ∑ idx : Fin (2 * s - 1), c idx =
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * s - 1) => idx.1 % 2 = 0), c idx) +
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * s - 1) => ¬ idx.1 % 2 = 0), c idx) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit]
      have h1 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * s - 1) => idx.1 % 2 = 0), c idx =
          ∑ i : Fin s, (m i - 1) := by
        refine Finset.sum_bij (fun idx _ => (⟨idx.1 / 2, by omega⟩ : Fin s)) (by simp) ?_ ?_ ?_
        · intro a ha b hb hab
          have ha0 := (Finset.mem_filter.mp ha).2
          have hb0 := (Finset.mem_filter.mp hb).2
          have hval : a.1 / 2 = b.1 / 2 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨2 * i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          apply Fin.ext; dsimp; omega
        · intro idx hidx
          have hpar := (Finset.mem_filter.mp hidx).2
          simp [c, hpar]
      have h2 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * s - 1) => ¬ idx.1 % 2 = 0), c idx =
          s - 1 := by
        have hbij : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * s - 1) => ¬ idx.1 % 2 = 0), c idx =
            ∑ _i : Fin (s - 1), 1 := by
          refine Finset.sum_bij (fun idx hidx =>
              (⟨idx.1 / 2, by
                have hlt := idx.isLt
                have hpar := (Finset.mem_filter.mp hidx).2
                omega⟩ : Fin (s - 1))) (by simp) ?_ ?_ ?_
          · intro a ha b hb hab
            have ha0 := (Finset.mem_filter.mp ha).2
            have hb0 := (Finset.mem_filter.mp hb).2
            have hval : a.1 / 2 = b.1 / 2 := congrArg Fin.val hab
            exact Fin.ext (by omega)
          · intro i _
            refine ⟨⟨2 * i.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            apply Fin.ext; dsimp; omega
          · intro idx hidx
            have hpar := (Finset.mem_filter.mp hidx).2
            simp [c, hpar]
        rw [hbij]; simp
      rw [h1, h2]
    have hsum_m : (∑ i : Fin s, (m i - 1)) + s = ∑ i : Fin s, m i := by
      have : ∑ i : Fin s, ((m i - 1) + 1) = ∑ i : Fin s, m i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hm i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at this
      exact this
    omega

/-! ### Part 1: Exponential-polynomial zero bound and `p_P'`, `p_P - c` -/

/-- An exponential polynomial with affine coefficients `∑ (a_j y + b_j) exp(x_j y)` where
    `x_0 < ... < x_{K-1}` and `(a_j, b_j) ≠ (0, 0)` has at most `2K - 1` real zeros counted
    with multiplicity. -/
theorem expPoly_zeros_le : ∀ (K : ℕ), 1 ≤ K →
    ∀ (x a b : Fin K → ℝ), StrictMono x → (∀ j, a j ≠ 0 ∨ b j ≠ 0) →
    HasAtMostZerosWithMult (fun y => ∑ j, (a j * y + b j) * Real.exp (x j * y)) (2 * K - 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro x a b _ hne
    have heq : (fun y => ∑ j : Fin 1, (a j * y + b j) * Real.exp (x j * y)) =
        fun y => Real.exp (x 0 * y) * (a 0 * y + b 0) := by
      ext y; simp [mul_comm]
    rw [heq]
    refine hasAtMostZerosWithMult_mul_of_ne_zero (by fun_prop) (by fun_prop)
      (fun y => (Real.exp_pos _).ne') ?_
    rcases hne 0 with ha | hb
    · -- `a 0 ≠ 0`: derivative is the nonzero constant `a 0`, which has 0 zeros.
      have hderiv : deriv (fun y => a 0 * y + b 0) = fun _ => a 0 := by
        ext y
        have h1 : HasDerivAt (fun y => a 0 * y + b 0) (a 0) y := by
          simpa using ((hasDerivAt_id y).const_mul (a 0)).add_const (b 0)
        exact h1.deriv
      refine rolle_zeros_with_mult (by fun_prop) ?_
      rw [hderiv]
      intro s z m _ hm hv
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp
      · exfalso
        have h0 := hv ⟨0, hs⟩ 0 (hm _)
        simp only [iteratedDeriv_zero] at h0
        exact ha h0
    · by_cases ha : a 0 = 0
      · intro s z m _ hm hv
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp
        · exfalso
          have h0 := hv ⟨0, hs⟩ 0 (hm _)
          simp only [iteratedDeriv_zero, ha, zero_mul, zero_add] at h0
          exact hb h0
      · have hderiv : deriv (fun y => a 0 * y + b 0) = fun _ => a 0 := by
          ext y
          have h1 : HasDerivAt (fun y => a 0 * y + b 0) (a 0) y := by
            simpa using ((hasDerivAt_id y).const_mul (a 0)).add_const (b 0)
          exact h1.deriv
        refine rolle_zeros_with_mult (by fun_prop) ?_
        rw [hderiv]
        intro s z m _ hm hv
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp
        · exfalso
          have h0 := hv ⟨0, hs⟩ 0 (hm _)
          simp only [iteratedDeriv_zero] at h0
          exact ha h0
  | succ K hK ih =>
    intro x a b hsm hne
    let g : ℝ → ℝ := fun y => Real.exp (-x 0 * y)
    let f : ℝ → ℝ := fun y => ∑ j : Fin (K + 1), (a j * y + b j) * Real.exp (x j * y)
    have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
      dsimp only [f]
      exact ContDiff.sum fun j _ => by fun_prop
    refine hasAtMostZerosWithMult_of_mul_ne_zero (g := g) (by fun_prop) hf_smooth ?_
    have hgf : (fun y => g y * f y) = fun y =>
        (a 0 * y + b 0) + ∑ j : Fin K, (a j.succ * y + b j.succ) * Real.exp ((x j.succ - x 0) * y) := by
      ext y
      dsimp only [g, f]
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_comm, mul_assoc, ← Real.exp_add]
        have : x 0 * y + -x 0 * y = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm (Real.exp (-x 0 * y)), mul_assoc, ← Real.exp_add]
        congr 2; ring
    rw [hgf]
    have hsmooth1 : ContDiff ℝ (⊤ : ℕ∞) (fun y =>
        (a 0 * y + b 0) + ∑ j : Fin K, (a j.succ * y + b j.succ) * Real.exp ((x j.succ - x 0) * y)) := by
      exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun y => a 0 * y + b 0)).add
        (ContDiff.sum fun j _ => by fun_prop)
    have hnum : 2 * (K + 1) - 1 = (2 * K - 1) + 1 + 1 := by omega
    rw [hnum]
    refine rolle_zeros_with_mult hsmooth1 ?_
    -- Compute first derivative
    have hd1 : deriv (fun y => (a 0 * y + b 0) +
        ∑ j : Fin K, (a j.succ * y + b j.succ) * Real.exp ((x j.succ - x 0) * y)) =
        fun y => a 0 + ∑ j : Fin K,
          (a j.succ * (x j.succ - x 0) * y + (a j.succ + b j.succ * (x j.succ - x 0))) *
            Real.exp ((x j.succ - x 0) * y) := by
      ext y
      have hlin : HasDerivAt (fun t => a 0 * t + b 0) (a 0) y := by
        simpa using ((hasDerivAt_id y).const_mul (a 0)).add_const (b 0)
      have hsum : HasDerivAt (fun t => ∑ j : Fin K, (a j.succ * t + b j.succ) *
          Real.exp ((x j.succ - x 0) * t))
          (∑ j : Fin K, (a j.succ * (x j.succ - x 0) * y +
            (a j.succ + b j.succ * (x j.succ - x 0))) * Real.exp ((x j.succ - x 0) * y)) y := by
        convert HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ?_) using 1
        have h1 : HasDerivAt (fun t => a j.succ * t + b j.succ) (a j.succ) y := by
          simpa using ((hasDerivAt_id y).const_mul (a j.succ)).add_const (b j.succ)
        have h2 : HasDerivAt (fun t => Real.exp ((x j.succ - x 0) * t))
            (Real.exp ((x j.succ - x 0) * y) * (x j.succ - x 0)) y := by
          have := ((hasDerivAt_id y).const_mul (x j.succ - x 0)).exp
          simpa [mul_comm] using this
        convert h1.mul h2 using 1
        ring
      exact (hlin.add hsum).deriv
    rw [hd1]
    have hsmooth2 : ContDiff ℝ (⊤ : ℕ∞) (fun y => a 0 + ∑ j : Fin K,
        (a j.succ * (x j.succ - x 0) * y + (a j.succ + b j.succ * (x j.succ - x 0))) *
          Real.exp ((x j.succ - x 0) * y)) := by
      exact contDiff_const.add (ContDiff.sum fun j _ => by fun_prop)
    refine rolle_zeros_with_mult hsmooth2 ?_
    -- Compute second derivative
    let x' : Fin K → ℝ := fun j => x j.succ - x 0
    let a' : Fin K → ℝ := fun j => a j.succ * (x j.succ - x 0) ^ 2
    let b' : Fin K → ℝ := fun j => 2 * a j.succ * (x j.succ - x 0) + b j.succ * (x j.succ - x 0) ^ 2
    have hd2 : deriv (fun y => a 0 + ∑ j : Fin K,
        (a j.succ * (x j.succ - x 0) * y + (a j.succ + b j.succ * (x j.succ - x 0))) *
          Real.exp ((x j.succ - x 0) * y)) =
        fun y => ∑ j : Fin K, (a' j * y + b' j) * Real.exp (x' j * y) := by
      ext y
      have hsum : HasDerivAt (fun t => ∑ j : Fin K,
          (a j.succ * (x j.succ - x 0) * t + (a j.succ + b j.succ * (x j.succ - x 0))) *
            Real.exp ((x j.succ - x 0) * t))
          (∑ j : Fin K, (a' j * y + b' j) * Real.exp (x' j * y)) y := by
        convert HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ?_) using 1
        have h1 : HasDerivAt (fun t => a j.succ * (x j.succ - x 0) * t +
            (a j.succ + b j.succ * (x j.succ - x 0))) (a j.succ * (x j.succ - x 0)) y := by
          simpa using ((hasDerivAt_id y).const_mul (a j.succ * (x j.succ - x 0))).add_const
            (a j.succ + b j.succ * (x j.succ - x 0))
        have h2 : HasDerivAt (fun t => Real.exp ((x j.succ - x 0) * t))
            (Real.exp ((x j.succ - x 0) * y) * (x j.succ - x 0)) y := by
          have := ((hasDerivAt_id y).const_mul (x j.succ - x 0)).exp
          simpa [mul_comm] using this
        convert h1.mul h2 using 1
        dsimp only [a', b', x']
        ring
      exact (hsum.const_add (a 0)).deriv
    rw [hd2]
    refine ih x' a' b' ?_ ?_
    · intro i j hij
      dsimp only [x']
      linarith [hsm (Fin.succ_lt_succ_iff.mpr hij)]
    · intro j
      have hpos : 0 < x j.succ - x 0 := sub_pos.mpr (hsm (Fin.succ_pos j))
      dsimp only [a', b']
      rcases hne j.succ with ha | hb
      · left; exact mul_ne_zero ha (pow_ne_zero 2 hpos.ne')
      · by_cases ha : a j.succ = 0
        · right; simp [ha, mul_ne_zero hb (pow_ne_zero 2 hpos.ne')]
        · left; exact mul_ne_zero ha (pow_ne_zero 2 hpos.ne')

/-- Lemma 1(1a): For any canonical `K`-atom discrete input `P`, `p_P'` has at most `2K - 1` real
    zeros counted with multiplicity. -/
theorem outPdf_deriv_zeros_le {P : DiscreteLaw} (hcan : P.Canonical) :
    HasAtMostZerosWithMult (deriv P.outPdf) (2 * P.n - 1) := by
  have hd : deriv P.outPdf = fun y =>
      (-stdGauss y) * ∑ j : Fin P.n,
        ((P.w j * Real.exp (-(P.x j) ^ 2 / 2)) * y +
          (-(P.w j * P.x j * Real.exp (-(P.x j) ^ 2 / 2)))) * Real.exp (P.x j * y) := by
    ext y
    have h1 : HasDerivAt P.outPdf (-y * stdGauss y * P.MFun y + stdGauss y * P.MFunDeriv y) y :=
      (hasDerivAt_stdGauss y).mul (P.hasDerivAt_MFun y)
    rw [h1.deriv]
    unfold DiscreteLaw.MFun DiscreteLaw.MFunDeriv
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : Real.exp (P.x j * y - (P.x j) ^ 2 / 2) =
        Real.exp (-(P.x j) ^ 2 / 2) * Real.exp (P.x j * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hd]
  refine hasAtMostZerosWithMult_mul_of_ne_zero
    (by unfold stdGauss; fun_prop)
    (ContDiff.sum fun j _ => by fun_prop)
    (fun y => neg_ne_zero.mpr (stdGauss_pos y).ne') ?_
  refine expPoly_zeros_le P.n P.n_pos P.x
    (fun j => P.w j * Real.exp (-(P.x j) ^ 2 / 2))
    (fun j => -(P.w j * P.x j * Real.exp (-(P.x j) ^ 2 / 2)))
    hcan.1 (fun j => Or.inl (mul_pos (hcan.2 j) (Real.exp_pos _)).ne')

/-- Lemma 1(1b): For any canonical `K`-atom discrete input `P` and any constant `c : ℝ`,
    `p_P - c` has at most `2K` real zeros counted with multiplicity. -/
theorem outPdf_sub_const_zeros_le {P : DiscreteLaw} (hcan : P.Canonical) (c : ℝ) :
    HasAtMostZerosWithMult (fun y => P.outPdf y - c) (2 * P.n) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => P.outPdf y - c) := by
    have hp : ContDiff ℝ (⊤ : ℕ∞) P.outPdf := by
      unfold DiscreteLaw.outPdf stdGauss DiscreteLaw.MFun
      exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) _).mul (ContDiff.sum fun j _ => by fun_prop)
    exact hp.sub contDiff_const
  have hd : deriv (fun y => P.outPdf y - c) = deriv P.outPdf := by
    ext y; exact deriv_sub_const c
  have hn : 2 * P.n = (2 * P.n - 1) + 1 := by have := P.n_pos; omega
  rw [hn]
  refine rolle_zeros_with_mult hsmooth ?_
  rw [hd]
  exact outPdf_deriv_zeros_le hcan

/-! ### Part 2: Karlin sign-change zero bound for Gaussian convolutions -/

/-- `f` changes sign at most `m` times on `ℝ` (Karlin sign-change bound). -/
def HasAtMostSignChanges (f : ℝ → ℝ) (m : ℕ) : Prop :=
  ¬ ∃ y : Fin (m + 2) → ℝ, StrictMono y ∧
    ∀ i : Fin (m + 1), f (y i.castSucc) * f (y i.succ) < 0

/-- Polynomial growth condition `|f(y)| ≤ C (1 + |y|^d)`. -/
def HasPolyGrowth (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ y : ℝ, |f y| ≤ C * (1 + |y| ^ d)

/-- Bilateral Gaussian-tilted Laplace transform `L_f(x) = ∫ f(y) exp(xy - y²/2) dy`. -/
noncomputable def bilateralLaplace (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f y * Real.exp (x * y - y ^ 2 / 2)

/-- Gaussian convolution `(φ * f)(x) = ∫ φ(y - x) f(y) dy`. -/
noncomputable def gaussConv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, stdGauss (y - x) * f y

lemma gaussConv_eq_mul_bilateralLaplace (f : ℝ → ℝ) (x : ℝ) :
    gaussConv f x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * bilateralLaplace f x := by
  unfold gaussConv bilateralLaplace
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  unfold stdGauss
  have hexp : Real.exp (-((y - x) ^ 2) / 2) = Real.exp (-(x ^ 2) / 2) * Real.exp (x * y - y ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

lemma hasPolyGrowth_mul_sub {f : ℝ → ℝ} (hf : HasPolyGrowth f) (b : ℝ) :
    HasPolyGrowth (fun y => (y - b) * f y) := by
  obtain ⟨C, d, hC, hbd⟩ := hf
  refine ⟨C * (1 + |b|) * 4, d + 1, by positivity, fun y => ?_⟩
  have h1 : |y - b| ≤ |y| + |b| := by
    simpa [sub_eq_add_neg] using abs_add_le y (-b)
  have h2 : |y - b| ≤ (1 + |b|) * (1 + |y|) := by
    nlinarith [abs_nonneg y, abs_nonneg b]
  have h3 : (1 + |y|) * (1 + |y| ^ d) ≤ 4 * (1 + |y| ^ (d + 1)) := by
    by_cases hy : |y| ≤ 1
    · have hpow : |y| ^ d ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
      nlinarith [pow_nonneg (abs_nonneg y) (d + 1), abs_nonneg y]
    · push Not at hy
      have hpow : 1 ≤ |y| ^ d := one_le_pow₀ hy.le
      have hpow1 : |y| ^ d ≤ |y| ^ (d + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (abs_nonneg y) d]
      have hpow2 : |y| ≤ |y| ^ (d + 1) := by
        calc |y| = |y| ^ 1 := (pow_one _).symm
          _ ≤ |y| ^ (d + 1) := pow_le_pow_right₀ hy.le (by omega)
      nlinarith [pow_succ |y| d]
  calc |(y - b) * f y| = |y - b| * |f y| := abs_mul _ _
    _ ≤ ((1 + |b|) * (1 + |y|)) * (C * (1 + |y| ^ d)) :=
        mul_le_mul h2 (hbd y) (abs_nonneg _) (by positivity)
    _ = C * (1 + |b|) * ((1 + |y|) * (1 + |y| ^ d)) := by ring
    _ ≤ C * (1 + |b|) * (4 * (1 + |y| ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * (1 + |b|) * 4 * (1 + |y| ^ (d + 1)) := by ring

lemma exp_tilt_eq_mul_stdGauss (x y : ℝ) :
    Real.exp (x * y - y ^ 2 / 2) = Real.sqrt (2 * Real.pi) * Real.exp (x * y) * stdGauss y := by
  unfold stdGauss
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  calc Real.exp (x * y - y ^ 2 / 2)
      = Real.exp (x * y) * Real.exp (-(y ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (x * y) * Real.exp (-(y ^ 2) / 2)) := by rw [mul_inv_cancel₀ hsqrt, one_mul]
    _ = Real.sqrt (2 * Real.pi) * Real.exp (x * y) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2)) := by ring

lemma integrable_bilateralLaplace_integrand {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_grow : HasPolyGrowth f) (x : ℝ) :
    Integrable (fun y : ℝ => f y * Real.exp (x * y - y ^ 2 / 2)) volume := by
  obtain ⟨C, d, hC, hbd⟩ := hf_grow
  let scale : ℝ := C * Real.sqrt (2 * Real.pi)
  have hdom : Integrable (fun y : ℝ =>
      scale * (Real.exp (|x| * |y|) * stdGauss y +
        |y| ^ d * Real.exp (|x| * |y|) * stdGauss y)) volume :=
    ((integrable_exp_abs_mul_stdGauss |x|).add
      (integrable_poly_exp_abs_mul_stdGauss d |x|)).const_mul scale
  refine hdom.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (hf_cont.mul (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), exp_tilt_eq_mul_stdGauss]
    have hxy : Real.exp (x * y) ≤ Real.exp (|x| * |y|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]))
    have hnn1 : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (x * y) * stdGauss y :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (stdGauss_nonneg y)
    have hnn2 : 0 ≤ C * (1 + |y| ^ d) := by positivity
    calc |f y| * (Real.sqrt (2 * Real.pi) * Real.exp (x * y) * stdGauss y)
        ≤ (C * (1 + |y| ^ d)) * (Real.sqrt (2 * Real.pi) * Real.exp (|x| * |y|) * stdGauss y) :=
          mul_le_mul (hbd y)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _))
              (stdGauss_nonneg y)) hnn1 hnn2
      _ = scale * (Real.exp (|x| * |y|) * stdGauss y +
            |y| ^ d * Real.exp (|x| * |y|) * stdGauss y) := by
          dsimp only [scale]; ring

lemma hasDerivAt_bilateralLaplace {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_grow : HasPolyGrowth f) (x : ℝ) :
    HasDerivAt (bilateralLaplace f) (bilateralLaplace (fun y => y * f y) x) x := by
  obtain ⟨C, d, hC, hbd⟩ := hf_grow
  let M : ℝ := |x| + 1
  let scale : ℝ := C * Real.sqrt (2 * Real.pi)
  have hdom : Integrable (fun y : ℝ =>
      scale * (|y| ^ 1 * Real.exp (M * |y|) * stdGauss y +
        |y| ^ (d + 1) * Real.exp (M * |y|) * stdGauss y)) volume :=
    ((integrable_poly_exp_abs_mul_stdGauss 1 M).add
      (integrable_poly_exp_abs_mul_stdGauss (d + 1) M)).const_mul scale
  have hfy_grow : HasPolyGrowth (fun y => y * f y) := by
    simpa using hasPolyGrowth_mul_sub ⟨C, d, hC, hbd⟩ 0
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => f y * Real.exp (t * y - y ^ 2 / 2))
    (F' := fun t y => (y * f y) * Real.exp (t * y - y ^ 2 / 2))
    (x₀ := x) (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (bound := fun y => scale * (|y| ^ 1 * Real.exp (M * |y|) * stdGauss y +
      |y| ^ (d + 1) * Real.exp (M * |y|) * stdGauss y))
    (Eventually.of_forall fun t =>
      (integrable_bilateralLaplace_integrand hf_cont ⟨C, d, hC, hbd⟩ t).aestronglyMeasurable)
    (integrable_bilateralLaplace_integrand hf_cont ⟨C, d, hC, hbd⟩ x)
    (integrable_bilateralLaplace_integrand (continuous_id.mul hf_cont) hfy_grow x).aestronglyMeasurable
    (ae_of_all _ fun y t ht => by
      have htM : |t| ≤ M := by
        have hdist : |t - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
        have := abs_add_le (t - x) x
        simp only [sub_add_cancel] at this
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), exp_tilt_eq_mul_stdGauss]
      have hty : Real.exp (t * y) ≤ Real.exp (M * |y|) :=
        Real.exp_le_exp.mpr (((le_abs_self _).trans (by rw [abs_mul])).trans
          (mul_le_mul_of_nonneg_right htM (abs_nonneg y)))
      have hnn1 : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (t * y) * stdGauss y :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (stdGauss_nonneg y)
      have hnn2 : 0 ≤ |y| * (C * (1 + |y| ^ d)) := by positivity
      calc |y| * |f y| * (Real.sqrt (2 * Real.pi) * Real.exp (t * y) * stdGauss y)
          ≤ |y| * (C * (1 + |y| ^ d)) *
              (Real.sqrt (2 * Real.pi) * Real.exp (M * |y|) * stdGauss y) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (hbd y) (abs_nonneg y))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hty (Real.sqrt_nonneg _))
                (stdGauss_nonneg y)) hnn1 hnn2
        _ = scale * (|y| ^ 1 * Real.exp (M * |y|) * stdGauss y +
              |y| ^ (d + 1) * Real.exp (M * |y|) * stdGauss y) := by
            dsimp only [scale]; rw [pow_one, pow_succ]; ring)
    hdom
    (ae_of_all _ fun y t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u * y - y ^ 2 / 2) y t := by
        simpa using ((hasDerivAt_id t).mul_const y).sub_const (y ^ 2 / 2)
      have h2 := (h1.exp).const_mul (f y)
      convert h2 using 1
      ring)
  exact hdiff.2

lemma contDiff_bilateralLaplace : ∀ (n : ℕ) {f : ℝ → ℝ},
    Continuous f → HasPolyGrowth f → ContDiff ℝ (n : WithTop ℕ∞) (bilateralLaplace f) := by
  intro n
  induction n with
  | zero =>
    intro f hf_cont hf_grow
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun x => (hasDerivAt_bilateralLaplace hf_cont hf_grow x).differentiableAt
  | succ n ih =>
    intro f hf_cont hf_grow
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_bilateralLaplace hf_cont hf_grow x).differentiableAt,
      fun h => absurd h (by simp), ?_⟩
    have hd : deriv (bilateralLaplace f) = bilateralLaplace (fun y => y * f y) :=
      funext fun x => (hasDerivAt_bilateralLaplace hf_cont hf_grow x).deriv
    rw [hd]
    exact ih (f := fun y => y * f y) (continuous_id.mul hf_cont)
      (by simpa using hasPolyGrowth_mul_sub hf_grow 0)

lemma contDiff_top_bilateralLaplace {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_grow : HasPolyGrowth f) :
    ContDiff ℝ (⊤ : ℕ∞) (bilateralLaplace f) :=
  contDiff_infty.mpr fun n => contDiff_bilateralLaplace n hf_cont hf_grow

/-- If `f` is continuous, polynomially bounded, nonzero, and has `0` sign changes, then
    `bilateralLaplace f x ≠ 0` for all `x`. -/
lemma bilateralLaplace_ne_zero_of_no_sign_change {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_grow : HasPolyGrowth f)
    (hf_nz : ∃ y₀, f y₀ ≠ 0) (hsc : HasAtMostSignChanges f 0) (x : ℝ) :
    bilateralLaplace f x ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := hf_nz
  -- Either `f ≥ 0` everywhere (with `f y₀ > 0`) or `f ≤ 0` everywhere (with `f y₀ < 0`).
  have hconst_sign : (∀ y, 0 ≤ f y) ∧ 0 < f y₀ ∨ (∀ y, f y ≤ 0) ∧ f y₀ < 0 := by
    rcases lt_or_gt_of_ne hy₀ with hneg | hpos
    · right
      refine ⟨fun y => ?_, hneg⟩
      by_contra hlt
      push Not at hlt
      apply hsc
      rcases lt_or_gt_of_ne (show y ≠ y₀ by rintro rfl; linarith) with h1 | h1
      · refine ⟨![y, y₀], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all, fun i => ?_⟩
        fin_cases i; dsimp; nlinarith
      · refine ⟨![y₀, y], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all, fun i => ?_⟩
        fin_cases i; dsimp; nlinarith
    · left
      refine ⟨fun y => ?_, hpos⟩
      by_contra hlt
      push Not at hlt
      apply hsc
      rcases lt_or_gt_of_ne (show y ≠ y₀ by rintro rfl; linarith) with h1 | h1
      · refine ⟨![y, y₀], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all, fun i => ?_⟩
        fin_cases i; dsimp; nlinarith
      · refine ⟨![y₀, y], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all, fun i => ?_⟩
        fin_cases i; dsimp; nlinarith
  have hint := integrable_bilateralLaplace_integrand hf_cont hf_grow x
  have hcont_int : Continuous (fun y => f y * Real.exp (x * y - y ^ 2 / 2)) :=
    hf_cont.mul (by fun_prop)
  rcases hconst_sign with ⟨hnn, hpos⟩ | ⟨hnp, hneg⟩
  · have hpos_int : 0 < bilateralLaplace f x := by
      unfold bilateralLaplace
      exact integral_pos_of_integrable_nonneg_ne_zero hcont_int hint
        (fun y => mul_nonneg (hnn y) (Real.exp_pos _).le)
        (mul_pos hpos (Real.exp_pos (x * y₀ - y₀ ^ 2 / 2))).ne'
    exact hpos_int.ne'
  · have hneg_int : bilateralLaplace f x < 0 := by
      have hpos_neg : 0 < ∫ y : ℝ, (-f y) * Real.exp (x * y - y ^ 2 / 2) :=
        integral_pos_of_integrable_nonneg_ne_zero
          (hf_cont.neg.mul (by fun_prop))
          (by simpa [neg_mul] using hint.neg)
          (fun y => mul_nonneg (neg_nonneg.mpr (hnp y)) (Real.exp_pos _).le)
          (mul_pos (neg_pos.mpr hneg) (Real.exp_pos (x * y₀ - y₀ ^ 2 / 2))).ne'
      unfold bilateralLaplace
      have heq : (∫ y : ℝ, (-f y) * Real.exp (x * y - y ^ 2 / 2)) =
          -(∫ y : ℝ, f y * Real.exp (x * y - y ^ 2 / 2)) := by
        simp_rw [neg_mul]; rw [integral_neg]
      linarith
    exact hneg_int.ne

/-- Karlin sign-change reduction: if `f` is continuous with `HasAtMostSignChanges f (m + 1)`
    but not `HasAtMostSignChanges f m`, then there exists `b₁ ∈ ℝ` such that
    `f̃(y) = (y - b₁) * f(y)` is nonzero and has `HasAtMostSignChanges f̃ m`. -/
lemma exists_sign_change_reduction {f : ℝ → ℝ} {m : ℕ}
    (hf_cont : Continuous f) (hsc : HasAtMostSignChanges f (m + 1))
    (hnot : ¬ HasAtMostSignChanges f m) :
    ∃ b₁ : ℝ, (∃ y, (y - b₁) * f y ≠ 0) ∧ HasAtMostSignChanges (fun y => (y - b₁) * f y) m := by
  unfold HasAtMostSignChanges at hnot
  push Not at hnot
  obtain ⟨y, hy_sm, hy_alt⟩ := hnot
  -- WLOG `s₀ = 1` if `f (y 0) > 0` else `-1`
  have hy0_ne : f (y 0) ≠ 0 := by
    have h0 := hy_alt 0
    intro hzero
    simp [hzero] at h0
  let s₀ : ℝ := if 0 < f (y 0) then 1 else -1
  have hs₀_pos : 0 < s₀ * f (y 0) := by
    dsimp only [s₀]
    split_ifs with h
    · linarith
    · have : f (y 0) < 0 := lt_of_le_of_ne (not_lt.mp h) hy0_ne
      linarith
  have hs₀_sq : s₀ * s₀ = 1 := by
    dsimp only [s₀]; split_ifs <;> norm_num
  have hs₀_y1 : s₀ * f (y 1) < 0 := by
    have h0 := hy_alt 0
    have hprod : (s₀ * f (y 0)) * (s₀ * f (y 1)) < 0 := by
      have : (s₀ * f (y 0)) * (s₀ * f (y 1)) = (s₀ * s₀) * (f (y 0) * f (y 1)) := by ring
      rw [this, hs₀_sq, one_mul]
      exact h0
    nlinarith
  -- Define `S = {t | y 0 < t ∧ s₀ * f t < 0}` and `b₁ = sInf S`.
  let S : Set ℝ := {t : ℝ | y 0 < t ∧ s₀ * f t < 0}
  have hS_ne : S.Nonempty := ⟨y 1, hy_sm (by simp [Fin.lt_def]), hs₀_y1⟩
  have hS_bdd : BddBelow S := ⟨y 0, fun t ht => ht.1.le⟩
  let b₁ : ℝ := sInf S
  have hb₁_ge : y 0 ≤ b₁ := le_csInf hS_ne fun t ht => ht.1.le
  have hb₁_le : b₁ ≤ y 1 := csInf_le hS_bdd ⟨hy_sm (by simp [Fin.lt_def]), hs₀_y1⟩
  -- Since `s₀ * f (y 0) > 0` and `f` is continuous, `y 0 < b₁`.
  have hb₁_gt : y 0 < b₁ := by
    have hcont' : Continuous (fun t => s₀ * f t) := continuous_const.mul hf_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont'.continuousAt (s₀ * f (y 0) / 2)
      (by linarith)
    have hle : y 0 + δ / 2 ≤ b₁ := by
      refine le_csInf hS_ne fun t ht => ?_
      by_contra hlt
      push Not at hlt
      have hdist : dist t (y 0) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith
      have hval := hδ hdist
      rw [Real.dist_eq] at hval
      have := (abs_lt.mp hval).1
      linarith [ht.2]
    linarith
  -- For all `t < b₁`, `s₀ * f t ≥ 0` (by maximality of `y` for `t ≤ y 0`, and by `sInf` for `y 0 < t < b₁`).
  have hnonneg_left : ∀ t < b₁, 0 ≤ s₀ * f t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    by_cases hty0 : y 0 < t
    · have : b₁ ≤ t := csInf_le hS_bdd ⟨hty0, hneg⟩
      linarith
    · push Not at hty0
      have ht_lt : t < y 0 := lt_of_le_of_ne hty0 (by rintro rfl; linarith)
      -- Prepending `t` to `y` gives an alternating sequence of length `m + 3`, contradicting `hsc`!
      apply hsc
      let y' : Fin (m + 3) → ℝ := Fin.cons t y
      refine ⟨y', ?_, ?_⟩
      · intro a b
        refine Fin.cases ?_ (fun a' => ?_) a
        · refine Fin.cases (fun hab => absurd hab (lt_irrefl _)) (fun b' _ => ?_) b
          simp only [y', Fin.cons_zero, Fin.cons_succ]
          exact lt_of_lt_of_le ht_lt (hy_sm.monotone (Fin.zero_le b'))
        · refine Fin.cases (fun hab => absurd hab (Fin.not_lt_zero _)) (fun b' hab => ?_) b
          simp only [y', Fin.cons_succ]
          exact hy_sm (Fin.succ_lt_succ_iff.mp hab)
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · have h1 : y' (0 : Fin (m + 2)).castSucc = t := rfl
          have h2 : y' (0 : Fin (m + 2)).succ = y 0 := rfl
          rw [h1, h2]
          have : f t * f (y 0) = (s₀ * f t) * (s₀ * f (y 0)) := by
            calc f t * f (y 0) = (s₀ * s₀) * (f t * f (y 0)) := by rw [hs₀_sq, one_mul]
              _ = (s₀ * f t) * (s₀ * f (y 0)) := by ring
          rw [this]; nlinarith
        · simpa [y'] using hy_alt i'
  -- Now `f̃(t) = (t - b₁) * f(t)` is nonzero at `y 0` and has at most `m` sign changes.
  refine ⟨b₁, ⟨y 0, mul_ne_zero (sub_ne_zero.mpr hb₁_gt.ne) hy0_ne⟩, ?_⟩
  rintro ⟨z, hz_sm, hz_alt⟩
  -- For any `t ≤ b₁`, `s₀ * ((t - b₁) * f t) ≤ 0`.
  have hle_left : ∀ t ≤ b₁, s₀ * ((t - b₁) * f t) ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · have h1 : 0 ≤ s₀ * f t := hnonneg_left t hlt
      have h2 : t - b₁ < 0 := sub_neg.mpr hlt
      have : s₀ * ((t - b₁) * f t) = (t - b₁) * (s₀ * f t) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg h2.le h1
  -- Look at the sign of `s₀ * f̃(z 0)`.
  have hz0_ne : s₀ * ((z 0 - b₁) * f (z 0)) ≠ 0 := by
    have h0 := hz_alt 0
    intro hzero
    have : (z 0 - b₁) * f (z 0) = 0 := by
      have h1 : s₀ * (s₀ * ((z 0 - b₁) * f (z 0))) = 0 := by rw [hzero, mul_zero]
      have h2 : s₀ * (s₀ * ((z 0 - b₁) * f (z 0))) = (z 0 - b₁) * f (z 0) := by
        rw [← mul_assoc, hs₀_sq, one_mul]
      linarith
    simp [this] at h0
  rcases lt_or_gt_of_ne hz0_ne with hneg0 | hpos0
  · -- `s₀ * f̃(z 0) < 0` forces `s₀ * f̃(z 1) > 0`, hence `z 1 > b₁`.
    have hz1_pos : 0 < s₀ * ((z 1 - b₁) * f (z 1)) := by
      have h0 := hz_alt 0
      have hprod : (s₀ * ((z 0 - b₁) * f (z 0))) * (s₀ * ((z 1 - b₁) * f (z 1))) < 0 := by
        have : (s₀ * ((z 0 - b₁) * f (z 0))) * (s₀ * ((z 1 - b₁) * f (z 1))) =
            (s₀ * s₀) * (((z 0 - b₁) * f (z 0)) * ((z 1 - b₁) * f (z 1))) := by ring
        rw [this, hs₀_sq, one_mul]; exact h0
      nlinarith
    have hz1_gt : b₁ < z 1 := by
      by_contra hle; push Not at hle; linarith [hle_left (z 1) hle]
    -- Pick `w ∈ S` with `b₁ ≤ w < z 1` (by definition of `b₁ = sInf S`).
    obtain ⟨w, hwS, hw_lt⟩ := exists_lt_of_csInf_lt hS_ne hz1_gt
    -- Then `y 0 < w < z 1 < z 2 < ... < z (m + 1)` is an alternating sequence of length `m + 3` for `f`!
    apply hsc
    let u : Fin (m + 3) → ℝ := Fin.cons (y 0) (Fin.cons w (fun j : Fin (m + 1) => z j.succ))
    refine ⟨u, ?_, ?_⟩
    · intro a b
      refine Fin.cases ?_ (fun a1 => ?_) a
      · refine Fin.cases (fun hab => absurd hab (lt_irrefl _)) (fun b1 _ => ?_) b
        refine Fin.cases ?_ (fun b2 => ?_) b1
        · simpa [u] using hwS.1
        · simp only [u, Fin.cons_zero, Fin.cons_succ]
          exact lt_trans hwS.1 (lt_of_lt_of_le hw_lt (hz_sm.monotone (by simp [Fin.le_def])))
      · refine Fin.cases (fun hab => absurd hab (Fin.not_lt_zero _)) (fun b1 hab => ?_) b
        have hab1 : a1 < b1 := Fin.succ_lt_succ_iff.mp hab
        revert hab1
        refine Fin.cases ?_ (fun a2 => ?_) a1
        · refine Fin.cases (fun hab => absurd hab (lt_irrefl _)) (fun b2 _ => ?_) b1
          simp only [u, Fin.cons_zero, Fin.cons_succ]
          exact lt_of_lt_of_le hw_lt (hz_sm.monotone (by simp [Fin.le_def]))
        · refine Fin.cases (fun hab => absurd hab (Fin.not_lt_zero _)) (fun b2 hab2 => ?_) b1
          simp only [u, Fin.cons_succ]
          exact hz_sm (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mp hab2))
    · intro i
      refine Fin.cases ?_ (fun i1 => ?_) i
      · have h1 : u (0 : Fin (m + 2)).castSucc = y 0 := rfl
        have h2 : u (0 : Fin (m + 2)).succ = w := rfl
        rw [h1, h2]
        have : f (y 0) * f w = (s₀ * f (y 0)) * (s₀ * f w) := by
          calc f (y 0) * f w = (s₀ * s₀) * (f (y 0) * f w) := by rw [hs₀_sq, one_mul]
            _ = (s₀ * f (y 0)) * (s₀ * f w) := by ring
        rw [this]; nlinarith [hwS.2]
      · refine Fin.cases ?_ (fun i2 => ?_) i1
        · have h1 : u (0 : Fin (m + 1)).succ.castSucc = w := rfl
          have h2 : u (0 : Fin (m + 1)).succ.succ = z 1 := rfl
          rw [h1, h2]
          have hz1_fpos : 0 < s₀ * f (z 1) := by
            have : s₀ * ((z 1 - b₁) * f (z 1)) = (z 1 - b₁) * (s₀ * f (z 1)) := by ring
            rw [this] at hz1_pos
            have hsub : 0 < z 1 - b₁ := sub_pos.mpr hz1_gt
            nlinarith
          have : f w * f (z 1) = (s₀ * f w) * (s₀ * f (z 1)) := by
            calc f w * f (z 1) = (s₀ * s₀) * (f w * f (z 1)) := by rw [hs₀_sq, one_mul]
              _ = (s₀ * f w) * (s₀ * f (z 1)) := by ring
          rw [this]; nlinarith [hwS.2]
        · have h1 : u i2.succ.succ.castSucc = z i2.succ.castSucc := rfl
          have h2 : u i2.succ.succ.succ = z i2.succ.succ := rfl
          rw [h1, h2]
          have halt := hz_alt i2.succ
          have hgt1 : 0 < z i2.succ.castSucc - b₁ :=
            sub_pos.mpr (lt_of_lt_of_le hz1_gt (hz_sm.monotone (by simp [Fin.le_def])))
          have hgt2 : 0 < z i2.succ.succ - b₁ :=
            sub_pos.mpr (lt_of_lt_of_le hz1_gt (hz_sm.monotone (by simp [Fin.le_def])))
          have hfac : ((z i2.succ.castSucc - b₁) * f (z i2.succ.castSucc)) *
              ((z i2.succ.succ - b₁) * f (z i2.succ.succ)) =
              ((z i2.succ.castSucc - b₁) * (z i2.succ.succ - b₁)) *
                (f (z i2.succ.castSucc) * f (z i2.succ.succ)) := by ring
          rw [hfac] at halt
          have hmul_pos : 0 < (z i2.succ.castSucc - b₁) * (z i2.succ.succ - b₁) := mul_pos hgt1 hgt2
          nlinarith
  · have hz0_gt : b₁ < z 0 := by
      by_contra hle; push Not at hle; linarith [hle_left (z 0) hle]
    obtain ⟨w, hwS, hw_lt⟩ := exists_lt_of_csInf_lt hS_ne hz0_gt
    apply hsc
    let u : Fin (m + 3) → ℝ := Fin.cons (y 0) (Fin.cons w (fun j : Fin (m + 1) => z j.castSucc))
    refine ⟨u, ?_, ?_⟩
    · intro a b
      refine Fin.cases ?_ (fun a1 => ?_) a
      · refine Fin.cases (fun hab => absurd hab (lt_irrefl _)) (fun b1 _ => ?_) b
        refine Fin.cases ?_ (fun b2 => ?_) b1
        · simpa [u] using hwS.1
        · simp only [u, Fin.cons_zero, Fin.cons_succ]
          exact lt_trans hwS.1 (lt_of_lt_of_le hw_lt (hz_sm.monotone (Fin.zero_le _)))
      · refine Fin.cases (fun hab => absurd hab (Fin.not_lt_zero _)) (fun b1 hab => ?_) b
        have hab1 : a1 < b1 := Fin.succ_lt_succ_iff.mp hab
        revert hab1
        refine Fin.cases ?_ (fun a2 => ?_) a1
        · refine Fin.cases (fun hab => absurd hab (lt_irrefl _)) (fun b2 _ => ?_) b1
          simp only [u, Fin.cons_zero, Fin.cons_succ]
          exact lt_of_lt_of_le hw_lt (hz_sm.monotone (Fin.zero_le _))
        · refine Fin.cases (fun hab => absurd hab (Fin.not_lt_zero _)) (fun b2 hab2 => ?_) b1
          simp only [u, Fin.cons_succ]
          exact hz_sm (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp hab2))
    · intro i
      refine Fin.cases ?_ (fun i1 => ?_) i
      · have h1 : u (0 : Fin (m + 2)).castSucc = y 0 := rfl
        have h2 : u (0 : Fin (m + 2)).succ = w := rfl
        rw [h1, h2]
        have : f (y 0) * f w = (s₀ * f (y 0)) * (s₀ * f w) := by
          calc f (y 0) * f w = (s₀ * s₀) * (f (y 0) * f w) := by rw [hs₀_sq, one_mul]
            _ = (s₀ * f (y 0)) * (s₀ * f w) := by ring
        rw [this]; nlinarith [hwS.2]
      · refine Fin.cases ?_ (fun i2 => ?_) i1
        · have h1 : u (0 : Fin (m + 1)).succ.castSucc = w := rfl
          have h2 : u (0 : Fin (m + 1)).succ.succ = z 0 := rfl
          rw [h1, h2]
          have hz0_fpos : 0 < s₀ * f (z 0) := by
            have : s₀ * ((z 0 - b₁) * f (z 0)) = (z 0 - b₁) * (s₀ * f (z 0)) := by ring
            rw [this] at hpos0
            have hsub : 0 < z 0 - b₁ := sub_pos.mpr hz0_gt
            nlinarith
          have : f w * f (z 0) = (s₀ * f w) * (s₀ * f (z 0)) := by
            calc f w * f (z 0) = (s₀ * s₀) * (f w * f (z 0)) := by rw [hs₀_sq, one_mul]
              _ = (s₀ * f w) * (s₀ * f (z 0)) := by ring
          rw [this]; nlinarith [hwS.2]
        · have h1 : u i2.succ.succ.castSucc = z i2.castSucc.castSucc := rfl
          have h2 : u i2.succ.succ.succ = z i2.castSucc.succ := rfl
          rw [h1, h2]
          have halt := hz_alt i2.castSucc
          have hgt1 : 0 < z i2.castSucc.castSucc - b₁ :=
            sub_pos.mpr (lt_of_lt_of_le hz0_gt (hz_sm.monotone (Fin.zero_le _)))
          have hgt2 : 0 < z i2.castSucc.succ - b₁ :=
            sub_pos.mpr (lt_of_lt_of_le hz0_gt (hz_sm.monotone (Fin.zero_le _)))
          have hfac : ((z i2.castSucc.castSucc - b₁) * f (z i2.castSucc.castSucc)) *
              ((z i2.castSucc.succ - b₁) * f (z i2.castSucc.succ)) =
              ((z i2.castSucc.castSucc - b₁) * (z i2.castSucc.succ - b₁)) *
                (f (z i2.castSucc.castSucc) * f (z i2.castSucc.succ)) := by ring
          rw [hfac] at halt
          have hmul_pos : 0 < (z i2.castSucc.castSucc - b₁) * (z i2.castSucc.succ - b₁) :=
            mul_pos hgt1 hgt2
          nlinarith

/-- Bilateral Laplace transform zero bound by induction on the number of sign changes `m`. -/
theorem bilateralLaplace_zeros_le : ∀ (m : ℕ) {f : ℝ → ℝ},
    Continuous f → HasPolyGrowth f → (∃ y₀, f y₀ ≠ 0) → HasAtMostSignChanges f m →
    HasAtMostZerosWithMult (bilateralLaplace f) m := by
  intro m
  induction m with
  | zero =>
    intro f hf_cont hf_grow hf_nz hsc s z mult _ hm hv
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exfalso
      have h0 := hv ⟨0, hs⟩ 0 (hm _)
      simp only [iteratedDeriv_zero] at h0
      exact bilateralLaplace_ne_zero_of_no_sign_change hf_cont hf_grow hf_nz hsc (z ⟨0, hs⟩) h0
  | succ m ih =>
    intro f hf_cont hf_grow hf_nz hsc
    by_cases hle : HasAtMostSignChanges f m
    · exact hasAtMostZerosWithMult_mono (Nat.le_succ m) (ih hf_cont hf_grow hf_nz hle)
    · obtain ⟨b₁, hft_nz, hft_sc⟩ := exists_sign_change_reduction hf_cont hsc hle
      let ft : ℝ → ℝ := fun y => (y - b₁) * f y
      have hft_cont : Continuous ft := (continuous_id.sub continuous_const).mul hf_cont
      have hft_grow : HasPolyGrowth ft := hasPolyGrowth_mul_sub hf_grow b₁
      have hih : HasAtMostZerosWithMult (bilateralLaplace ft) m :=
        ih hft_cont hft_grow hft_nz hft_sc
      refine hasAtMostZerosWithMult_of_mul_ne_zero (g := fun x => Real.exp (-b₁ * x))
        (by fun_prop) (contDiff_top_bilateralLaplace hf_cont hf_grow) ?_
      refine rolle_zeros_with_mult
        ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun x => Real.exp (-b₁ * x))).mul
          (contDiff_top_bilateralLaplace hf_cont hf_grow)) ?_
      have hd : deriv (fun x => Real.exp (-b₁ * x) * bilateralLaplace f x) =
          fun x => Real.exp (-b₁ * x) * bilateralLaplace ft x := by
        ext x
        have h1 : HasDerivAt (fun t => Real.exp (-b₁ * t)) (-b₁ * Real.exp (-b₁ * x)) x := by
          have := ((hasDerivAt_id x).const_mul (-b₁)).exp
          simpa [mul_comm] using this
        have h2 := hasDerivAt_bilateralLaplace hf_cont hf_grow x
        have hmul : HasDerivAt (fun t => Real.exp (-b₁ * t) * bilateralLaplace f t)
            (-b₁ * Real.exp (-b₁ * x) * bilateralLaplace f x +
              Real.exp (-b₁ * x) * bilateralLaplace (fun y => y * f y) x) x := h1.mul h2
        rw [hmul.deriv]
        have hsub : bilateralLaplace ft x =
            bilateralLaplace (fun y => y * f y) x - b₁ * bilateralLaplace f x := by
          unfold bilateralLaplace ft
          have hint1 := integrable_bilateralLaplace_integrand (f := fun y => y * f y)
            (continuous_id.mul hf_cont) (by simpa using hasPolyGrowth_mul_sub hf_grow 0) x
          have hint2 := (integrable_bilateralLaplace_integrand hf_cont hf_grow x).const_mul b₁
          rw [← integral_const_mul, ← integral_sub hint1 hint2]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only; ring
        rw [hsub]; ring
      rw [hd]
      exact hasAtMostZerosWithMult_mul_of_ne_zero (by fun_prop)
        (contDiff_top_bilateralLaplace hft_cont hft_grow) (fun x => (Real.exp_pos _).ne') hih

/-- Lemma 1(2): For any nonzero continuous function `f : ℝ → ℝ` of polynomial growth with at most
    `m` Karlin sign changes on `ℝ`, its Gaussian convolution `φ * f` is smooth (`C^∞`) and has at
    most `m` real zeros counted with multiplicity. -/
theorem gaussConv_zeros_le {f : ℝ → ℝ} {m : ℕ}
    (hf_cont : Continuous f) (hf_grow : HasPolyGrowth f)
    (hf_nz : ∃ y₀, f y₀ ≠ 0) (hsc : HasAtMostSignChanges f m) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussConv f) ∧ HasAtMostZerosWithMult (gaussConv f) m := by
  have heq : gaussConv f = fun x =>
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) * bilateralLaplace f x :=
    funext (gaussConv_eq_mul_bilateralLaplace f)
  rw [heq]
  have hfac_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) := by
    fun_prop
  have hL_smooth := contDiff_top_bilateralLaplace hf_cont hf_grow
  refine ⟨hfac_smooth.mul hL_smooth, ?_⟩
  exact hasAtMostZerosWithMult_mul_of_ne_zero hfac_smooth hL_smooth
    (fun x => by positivity) (bilateralLaplace_zeros_le m hf_cont hf_grow hf_nz hsc)

/-! ### Part 3: `G_P` has at most `2K` real zeros counted with multiplicity -/

/-- If a continuous function `g` has at most `N` real zeros counted with multiplicity, then it has
    at most `N` Karlin sign changes. -/
lemma hasAtMostSignChanges_of_zeros_le {g : ℝ → ℝ} {N : ℕ}
    (hg_cont : Continuous g) (hzeros : HasAtMostZerosWithMult g N) :
    HasAtMostSignChanges g N := by
  rintro ⟨y, hy_sm, hy_alt⟩
  -- Between each `y i.castSucc` and `y i.succ`, IVT yields a root `z i` in the open interval.
  have hz_ex : ∀ i : Fin (N + 1), ∃ z : ℝ,
      y i.castSucc < z ∧ z < y i.succ ∧ g z = 0 := by
    intro i
    have hlt : y i.castSucc < y i.succ := hy_sm Fin.castSucc_lt_succ
    have hprod := hy_alt i
    rcases lt_or_gt_of_ne (show g (y i.castSucc) ≠ 0 by intro h0; simp [h0] at hprod) with hneg | hpos
    · have hpos' : 0 < g (y i.succ) := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (g (y i.castSucc)) (g (y i.succ)) := ⟨hneg.le, hpos'.le⟩
      obtain ⟨z, ⟨hz1, hz2⟩, hgz⟩ :=
        intermediate_value_Icc hlt.le hg_cont.continuousOn h0mem
      refine ⟨z, lt_of_le_of_ne hz1 (by rintro rfl; linarith),
        lt_of_le_of_ne hz2 (by rintro rfl; linarith), hgz⟩
    · have hneg' : g (y i.succ) < 0 := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (g (y i.succ)) (g (y i.castSucc)) := ⟨hneg'.le, hpos.le⟩
      obtain ⟨z, ⟨hz1, hz2⟩, hgz⟩ :=
        intermediate_value_Icc' hlt.le hg_cont.continuousOn h0mem
      refine ⟨z, lt_of_le_of_ne hz1 (by rintro rfl; linarith),
        lt_of_le_of_ne hz2 (by rintro rfl; linarith), hgz⟩
  choose z hz_gt hz_lt hgz using hz_ex
  have hz_sm : StrictMono z := by
    intro a b hab
    calc z a < y a.succ := hz_lt a
      _ ≤ y b.castSucc := hy_sm.monotone (by simp [Fin.le_def]; exact hab)
      _ < z b := hz_gt b
  have hle := hzeros (N + 1) z (fun _ => 1) hz_sm (fun _ => le_rfl) fun i k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simpa using hgz i
  simp at hle

/-- Lemma 1(3): For any canonical `K`-atom discrete input `P` and any `A : ℝ`,
    `G_P(x) = i_P(x) - i_P(A)` is smooth (`C^∞`) and has at most `2K` real zeros counted with
    multiplicity. -/
theorem shiftedKKT_zeros_le {P : DiscreteLaw} (hcan : P.Canonical) (A : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (P.shiftedKKT A) ∧ HasAtMostZerosWithMult (P.shiftedKKT A) (2 * P.n) := by
  let c : ℝ := Real.exp (-P.infoDensity A - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1))
  have hc_pos : 0 < c := Real.exp_pos _
  let f : ℝ → ℝ := fun y => Real.log (c / P.outPdf y)
  -- Express `G_P = gaussConv f`.
  have hG_eq : P.shiftedKKT A = gaussConv f := by
    ext x
    unfold DiscreteLaw.shiftedKKT gaussConv f
    rw [P.infoDensity_eq_kl x]
    have hlog_gauss : ∀ y : ℝ, Real.log (stdGauss (y - x)) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (y - x) ^ 2 / 2 := by
      intro y
      unfold stdGauss
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
      rw [Real.log_mul hsqrt (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt h2pi.le, Real.log_exp]
      ring
    have hlog_split : ∀ y : ℝ, Real.log (c / P.outPdf y) =
        Real.log (stdGauss (y - x) / P.outPdf y) +
          ((y - x) ^ 2 / 2 - 1 / 2 - P.infoDensity A) := by
      intro y
      rw [Real.log_div hc_pos.ne' (P.outPdf_pos y).ne',
        Real.log_div (stdGauss_pos _).ne' (P.outPdf_pos y).ne', hlog_gauss y]
      have hlogc : Real.log c = -P.infoDensity A - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) :=
        Real.log_exp _
      have hlog2pie : Real.log (2 * Real.pi * Real.exp 1) = Real.log (2 * Real.pi) + 1 := by
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
      rw [hlogc, hlog2pie]
      ring
    simp_rw [hlog_split, mul_add]
    have hint_kl : Integrable (fun y : ℝ =>
        stdGauss (y - x) * Real.log (stdGauss (y - x) / P.outPdf y)) volume := by
      have h1 : Integrable (fun z : ℝ => stdGauss z * (x * z + x ^ 2 / 2 -
          Real.log (P.MFun (x + z)))) volume := by
        have hrew : (fun z : ℝ => stdGauss z * (x * z + x ^ 2 / 2 -
            Real.log (P.MFun (x + z)))) = fun z =>
            (x * (z * stdGauss z) + (x ^ 2 / 2) * stdGauss z) -
            stdGauss z * Real.log (P.MFun (x + z)) := by ext z; ring
        rw [hrew]
        exact ((integrable_mul_stdGauss.const_mul _).add (integrable_stdGauss.const_mul _)).sub
          (P.integrable_stdGauss_mul_log_MFun _)
      refine (h1.comp_sub_right x).congr (ae_of_all _ fun y => ?_)
      dsimp only [Function.comp_apply]
      rw [add_sub_cancel]
      congr 1
      unfold DiscreteLaw.outPdf stdGauss
      have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
      rw [Real.log_div (mul_pos (by positivity) (Real.exp_pos _)).ne'
          (mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (P.MFun_pos y)).ne',
        Real.log_mul (mul_pos (by positivity) (Real.exp_pos _)).ne' (P.MFun_pos y).ne',
        Real.log_mul hsqrt (Real.exp_ne_zero _), Real.log_mul hsqrt (Real.exp_ne_zero _),
        Real.log_exp, Real.log_exp]
      ring
    have hint_poly : Integrable (fun y : ℝ =>
        stdGauss (y - x) * ((y - x) ^ 2 / 2 - 1 / 2 - P.infoDensity A)) volume := by
      have h0 : Integrable (fun z : ℝ =>
          (1 / 2 : ℝ) * (z ^ 2 * stdGauss z) - (1 / 2 + P.infoDensity A) * stdGauss z) volume :=
        (integrable_sq_mul_stdGauss.const_mul _).sub (integrable_stdGauss.const_mul _)
      refine (h0.comp_sub_right x).congr (ae_of_all _ fun y => ?_)
      dsimp only [Function.comp_apply]; ring
    rw [integral_add hint_kl hint_poly]
    have hpoly_val : ∫ y : ℝ, stdGauss (y - x) * ((y - x) ^ 2 / 2 - 1 / 2 - P.infoDensity A) =
        -P.infoDensity A := by
      rw [integral_sub_right_eq_self (μ := volume)
        (fun z : ℝ => stdGauss z * (z ^ 2 / 2 - 1 / 2 - P.infoDensity A)) x]
      have hrew : (fun z : ℝ => stdGauss z * (z ^ 2 / 2 - 1 / 2 - P.infoDensity A)) =
          fun z => (1 / 2 : ℝ) * (z ^ 2 * stdGauss z) - (1 / 2 + P.infoDensity A) * stdGauss z := by
        ext z; ring
      rw [hrew, integral_sub (integrable_sq_mul_stdGauss.const_mul _)
        (integrable_stdGauss.const_mul _), integral_const_mul, integral_const_mul,
        integral_sq_mul_stdGauss, integral_stdGauss]
      ring
    rw [hpoly_val]; ring
  rw [hG_eq]
  -- Verify continuity, polynomial growth, nonvanishing, and sign changes of `f`.
  have hf_cont : Continuous f := by
    have hp_cont : Continuous P.outPdf := continuous_stdGauss.mul P.continuous_MFun
    exact (continuous_const.div hp_cont (fun y => (P.outPdf_pos y).ne')).log
      (fun y => (div_pos hc_pos (P.outPdf_pos y)).ne')
  have hf_rew : ∀ y : ℝ, f y = Real.log c + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + y ^ 2 / 2 -
      Real.log (P.MFun y) := by
    intro y
    dsimp only [f]
    rw [Real.log_div hc_pos.ne' (P.outPdf_pos y).ne']
    unfold DiscreteLaw.outPdf stdGauss
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
    rw [Real.log_mul (mul_pos (by positivity) (Real.exp_pos _)).ne' (P.MFun_pos y).ne',
      Real.log_mul hsqrt (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt h2pi.le,
      Real.log_exp, Real.log_exp]
    ring
  have hf_grow : HasPolyGrowth f := by
    let C₀ : ℝ := |Real.log c| + (1 / 2) * |Real.log (2 * Real.pi)| + P.maxAbs ^ 2 / 2 + P.maxAbs + 1
    have hC₀_nn : 0 ≤ C₀ := by
      dsimp only [C₀]
      have hM := P.maxAbs_nonneg
      positivity
    refine ⟨C₀, 2, hC₀_nn, fun y => ?_⟩
    rw [hf_rew y]
    have h1 := P.abs_log_MFun_le y
    have h2 : |y| ≤ 1 + |y| ^ 2 := by nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
    have htri : |Real.log c + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + y ^ 2 / 2 -
        Real.log (P.MFun y)| ≤
        |Real.log c| + (1 / 2) * |Real.log (2 * Real.pi)| + y ^ 2 / 2 + |Real.log (P.MFun y)| := by
      have t1 := abs_sub (Real.log c + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + y ^ 2 / 2)
        (Real.log (P.MFun y))
      have t2 := abs_add_le (Real.log c + (1 / 2 : ℝ) * Real.log (2 * Real.pi)) (y ^ 2 / 2)
      have t3 := abs_add_le (Real.log c) ((1 / 2 : ℝ) * Real.log (2 * Real.pi))
      rw [abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2)] at t2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at t3
      linarith
    have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hMnn := P.maxAbs_nonneg
    dsimp only [C₀]
    nlinarith [sq_nonneg |y|, abs_nonneg (Real.log c), abs_nonneg (Real.log (2 * Real.pi))]
  have hf_nz : ∃ y₀, f y₀ ≠ 0 := by
    let Y : ℝ := max (4 * P.maxAbs + 4) (Real.sqrt (4 * (|Real.log c| + |Real.log (2 * Real.pi)| + 2)) + 2)
    refine ⟨Y, ?_⟩
    have hY0 : 0 ≤ Y := le_trans (by linarith [P.maxAbs_nonneg]) (le_max_left _ _)
    have hY1 : 4 * P.maxAbs + 4 ≤ Y := le_max_left _ _
    have hY2 : Real.sqrt (4 * (|Real.log c| + |Real.log (2 * Real.pi)| + 2)) + 2 ≤ Y := le_max_right _ _
    have hYsq : 4 * (|Real.log c| + |Real.log (2 * Real.pi)| + 2) ≤ Y ^ 2 := by
      have hs : 0 ≤ 4 * (|Real.log c| + |Real.log (2 * Real.pi)| + 2) := by positivity
      have := Real.sq_sqrt hs
      nlinarith [Real.sqrt_nonneg (4 * (|Real.log c| + |Real.log (2 * Real.pi)| + 2))]
    have hM : Real.log (P.MFun Y) ≤ P.maxAbs * Y := by
      have := Real.log_le_log (P.MFun_pos Y) (P.MFun_le_exp Y)
      rw [Real.log_exp, abs_of_nonneg hY0] at this
      exact this
    have hpos : 0 < f Y := by
      rw [hf_rew Y]
      have hc1 : -|Real.log c| ≤ Real.log c := neg_abs_le _
      have hpi1 : -|Real.log (2 * Real.pi)| ≤ Real.log (2 * Real.pi) := neg_abs_le _
      have hMY : P.maxAbs * Y ≤ Y ^ 2 / 4 := by nlinarith
      linarith [abs_nonneg (Real.log (2 * Real.pi))]
    exact hpos.ne'
  have hf_sc : HasAtMostSignChanges f (2 * P.n) := by
    have hsc_p : HasAtMostSignChanges (fun y => P.outPdf y - c) (2 * P.n) :=
      hasAtMostSignChanges_of_zeros_le
        ((continuous_stdGauss.mul P.continuous_MFun).sub continuous_const)
        (outPdf_sub_const_zeros_le hcan c)
    intro ⟨y, hy_sm, hy_alt⟩
    apply hsc_p
    refine ⟨y, hy_sm, fun i => ?_⟩
    have hfi := hy_alt i
    have hsgn : ∀ u, (0 < f u ↔ P.outPdf u < c) ∧ (f u < 0 ↔ c < P.outPdf u) := fun u => by
      dsimp only [f]
      constructor
      · rw [Real.log_pos_iff (div_pos hc_pos (P.outPdf_pos u)).le, one_lt_div (P.outPdf_pos u)]
      · rw [Real.log_neg_iff (div_pos hc_pos (P.outPdf_pos u)), div_lt_one (P.outPdf_pos u)]
    rcases mul_neg_iff.mp hfi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := (hsgn _).1.mp h1
      have h2' := (hsgn _).2.mp h2
      nlinarith
    · have h1' := (hsgn _).2.mp h1
      have h2' := (hsgn _).1.mp h2
      nlinarith
  exact gaussConv_zeros_le hf_cont hf_grow hf_nz hf_sc

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
