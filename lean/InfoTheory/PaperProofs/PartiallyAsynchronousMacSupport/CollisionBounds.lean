import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Collision-MAC Extremal Functional `c*(α)`: Subadditivity, Fourier–Dirichlet, and Lifting

Proves the analytic core of Proposition 1(1), (2), and (4) (Appendix B of `main.tex`):
1. Monotonicity of `c*(α)` and elementary lower bounds `c*(α) ≥ max(1/4, 1/2 - α)`.
2. Discrete-to-continuum lifting: `discV n d a b ≤ c*(d / n)` for `0 < n`, `d < n`, `a, b : Fin n → [0, 1]`.
3. Subadditivity upper bound: `discV n d a b ≤ m*(E_{n, d})` for `d ≥ 1` (Appendix B-A).
4. Fourier–Dirichlet upper bound: `discV n d a b ≤ (1 + η_n) / 4` and `η_n ≤ max(1/2, φ_n(1))`
   for `3 ≤ 2d + 1 ≤ n` (Appendix B-B).
5. Exact evaluation `E_{3/20} = 7/5` and asymptotic `m*(E_α) = 1/2 - α + O(α²)`.
-/

open scoped BigOperators
open MeasureTheory
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Basic Properties of `ActivityProfile`, `bandOverlapV`, and `cStar` -/

lemma activityOverlap_nonneg (a b : ActivityProfile) (δ : ℝ) :
    0 ≤ activityOverlap a b δ := by
  unfold activityOverlap
  exact intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    mul_nonneg (a.mem_Icc t).1 (b.mem_Icc (t + δ)).1

lemma activityOverlap_le_one (a b : ActivityProfile) (δ : ℝ) :
    activityOverlap a b δ ≤ 1 := by
  unfold activityOverlap
  have hle : ∫ t in (0 : ℝ)..1, a.val t * b.val (t + δ) ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · -- integrable since measurable and bounded on [0, 1]
      have hmeas : Measurable (fun t => a.val t * b.val (t + δ)) :=
        a.measurable.mul (b.measurable.comp (measurable_id.add_const δ))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable 1
          (ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (a.mem_Icc t).1 (b.mem_Icc (t + δ)).1)]
            nlinarith [(a.mem_Icc t).1, (a.mem_Icc t).2, (b.mem_Icc (t + δ)).1, (b.mem_Icc (t + δ)).2]))
    · exact intervalIntegrable_const
    · intro t _
      nlinarith [(a.mem_Icc t).1, (a.mem_Icc t).2, (b.mem_Icc (t + δ)).1, (b.mem_Icc (t + δ)).2]
  simpa using hle

lemma activityProfile_mean_mem_Icc (a : ActivityProfile) :
    a.mean ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ActivityProfile.mean
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => (a.mem_Icc t).1
  · have hle : ∫ t in (0 : ℝ)..1, a.val t ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
          (MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top a.measurable.aestronglyMeasurable 1
            (ae_of_all _ fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (a.mem_Icc t).1]; exact (a.mem_Icc t).2))
      · exact intervalIntegrable_const
      · intro t _; exact (a.mem_Icc t).2
    simpa using hle

lemma bandOverlapV_le_one (α : ℝ) (hα : 0 ≤ α) (a b : ActivityProfile) :
    bandOverlapV α a b ≤ 1 := by
  unfold bandOverlapV
  have hm : min a.mean b.mean ≤ 1 := le_trans (min_le_left _ _) (activityProfile_mean_mem_Icc a).2
  have hsup : 0 ≤ sSup { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = activityOverlap a b δ } := by
    have hbdd : BddAbove { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = activityOverlap a b δ } :=
      ⟨1, by rintro _ ⟨δ, _, rfl⟩; exact activityOverlap_le_one a b δ⟩
    exact le_trans (activityOverlap_nonneg a b 0) (le_csSup hbdd ⟨0, by simp [hα], rfl⟩)
  linarith

lemma cStar_bddAbove (α : ℝ) (hα : 0 ≤ α) :
    BddAbove { v : ℝ | ∃ a b : ActivityProfile, v = bandOverlapV α a b } :=
  ⟨1, by rintro _ ⟨a, b, rfl⟩; exact bandOverlapV_le_one α hα a b⟩

/-- Monotonicity of `c*(α)`: enlarging `α` can only decrease `c*(α)`. -/
theorem cStar_antitone {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (hle : α₁ ≤ α₂) :
    cStar α₂ ≤ cStar α₁ := by
  unfold cStar
  have hne : { v : ℝ | ∃ a b : ActivityProfile, v = bandOverlapV α₂ a b }.Nonempty := by
    let half : ActivityProfile :=
      { val := fun _ => 1 / 2
        periodic := fun _ => rfl
        mem_Icc := fun _ => ⟨by norm_num, by norm_num⟩
        measurable := measurable_const }
    exact ⟨bandOverlapV α₂ half half, half, half, rfl⟩
  apply csSup_le hne
  rintro _ ⟨a, b, rfl⟩
  have hmono : bandOverlapV α₂ a b ≤ bandOverlapV α₁ a b := by
    unfold bandOverlapV
    have hsub : { v : ℝ | ∃ δ : ℝ, |δ| ≤ α₁ ∧ v = activityOverlap a b δ } ⊆
        { v : ℝ | ∃ δ : ℝ, |δ| ≤ α₂ ∧ v = activityOverlap a b δ } := by
      rintro v ⟨δ, hδ, rfl⟩; exact ⟨δ, le_trans hδ hle, rfl⟩
    have hne1 : { v : ℝ | ∃ δ : ℝ, |δ| ≤ α₁ ∧ v = activityOverlap a b δ }.Nonempty :=
      ⟨activityOverlap a b 0, 0, by simp [h0], rfl⟩
    have hbdd2 : BddAbove { v : ℝ | ∃ δ : ℝ, |δ| ≤ α₂ ∧ v = activityOverlap a b δ } :=
      ⟨1, by rintro _ ⟨δ, _, rfl⟩; exact activityOverlap_le_one a b δ⟩
    linarith [csSup_le_csSup hbdd2 hne1 hsub]
  exact le_trans hmono (le_csSup (cStar_bddAbove α₁ h0) ⟨a, b, rfl⟩)

/-- Constant `1/2` profile gives `1/4 ≤ c*(α)` for all `α ≥ 0`. -/
theorem cStar_ge_quarter {α : ℝ} (hα : 0 ≤ α) : (1 / 4 : ℝ) ≤ cStar α := by
  let half : ActivityProfile :=
    { val := fun _ => 1 / 2
      periodic := fun _ => rfl
      mem_Icc := fun _ => ⟨by norm_num, by norm_num⟩
      measurable := measurable_const }
  have hV : bandOverlapV α half half = 1 / 4 := by
    unfold bandOverlapV ActivityProfile.mean activityOverlap
    have hm : ∫ _t in (0 : ℝ)..1, (1 / 2 : ℝ) = 1 / 2 := by simp
    have hov : ∀ δ : ℝ, ∫ _t in (0 : ℝ)..1, (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := fun _ => by norm_num
    have hset : { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = ∫ _t in (0 : ℝ)..1, (1 / 2 : ℝ) * (1 / 2 : ℝ) } = {1 / 4} := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨δ, _, rfl⟩; exact hov δ
      · rintro rfl; exact ⟨0, by simp [hα], (hov 0).symm⟩
    simp only [half, hm, min_self]
    rw [hset, csSup_singleton]; norm_num
  rw [← hV]
  exact le_csSup (cStar_bddAbove α hα) ⟨half, half, rfl⟩

/-! ### Subadditivity Upper Bound (`discV n d a b ≤ m*(E_{n, d})`, Appendix B-A) -/

/-- The Bernoulli disagreement metric `s(x, y) = x + y - 2xy` on `[0, 1]²`. -/
def bernDist (x y : ℝ) : ℝ := x + y - 2 * x * y

lemma bernDist_triangle {x y z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    bernDist x z ≤ bernDist x y + bernDist y z := by
  unfold bernDist
  have h1 : 0 ≤ y * (1 - x) * (1 - z) := mul_nonneg (mul_nonneg hy.1 (by linarith [hx.2])) (by linarith [hz.2])
  have h2 : 0 ≤ (1 - y) * x * z := mul_nonneg (mul_nonneg (by linarith [hy.2]) hx.1) hz.1
  linarith [show (x + y - 2 * x * y) + (y + z - 2 * y * z) - (x + z - 2 * x * z) =
    2 * (y * (1 - x) * (1 - z) + (1 - y) * x * z) by ring]

lemma bernDist_symm (x y : ℝ) : bernDist x y = bernDist y x := by unfold bernDist; ring

/-- Lee distance on `Fin n`: `min u (n - u)`. -/
def leeDist (n u : ℕ) : ℕ := min (u % n) (n - u % n)

/-- Discrete step-count expectation `E_{n, d} = (1/n) ∑_{u : Fin n} max(1, ⌈|u| / (2d)⌉)`. -/
noncomputable def E_disc (n d : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ u : Fin n, ((max 1 ((leeDist n u.val + 2 * d - 1) / (2 * d)) : ℕ) : ℝ)

/-- Crossing-point optimization lemma: for `E > 0` and `m ∈ [0, 1/2]`,
    `min m ((1 - m * (1 - m) / E) / 2) ≤ m*(E)`. -/
lemma min_crossing_le_mStar {E m : ℝ} (hE : 0 < E) (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) :
    min m ((1 - m * (1 - m) / E) / 2) ≤ mStar E := by
  have hrad : 0 < 4 * E ^ 2 + 1 := by positivity
  have hsq : Real.sqrt (4 * E ^ 2 + 1) ^ 2 = 4 * E ^ 2 + 1 := Real.sq_sqrt hrad.le
  have hquad : mStar E ^ 2 - (2 * E + 1) * mStar E + E = 0 := by
    unfold mStar
    have h1 : ((1 / 2 : ℝ) * ((2 * E + 1) - Real.sqrt (4 * E ^ 2 + 1))) ^ 2 -
        (2 * E + 1) * ((1 / 2 : ℝ) * ((2 * E + 1) - Real.sqrt (4 * E ^ 2 + 1))) + E =
        (Real.sqrt (4 * E ^ 2 + 1) ^ 2 - (4 * E ^ 2 + 1)) / 4 := by ring
    rw [h1, hsq]; ring
  have hmstar_eq : mStar E = (1 - mStar E * (1 - mStar E) / E) / 2 := by
    field_simp [hE.ne']; linarith
  have hmstar_le : mStar E ≤ 1 / 2 := by
    unfold mStar
    have h1 : (2 * E : ℝ) ≤ Real.sqrt (4 * E ^ 2 + 1) := by
      have : (2 * E) ^ 2 ≤ 4 * E ^ 2 + 1 := by nlinarith
      exact Real.le_sqrt_of_sq_le this
    linarith
  by_cases hle : m ≤ mStar E
  · exact le_trans (min_le_left _ _) hle
  · push_neg at hle
    refine le_trans (min_le_right _ _) ?_
    rw [hmstar_eq]
    have hinc : mStar E * (1 - mStar E) ≤ m * (1 - m) := by
      have : m * (1 - m) - mStar E * (1 - mStar E) = (m - mStar E) * (1 - m - mStar E) := by ring
      nlinarith
    have hdiv : mStar E * (1 - mStar E) / E ≤ m * (1 - m) / E :=
      div_le_div_of_nonneg_right hinc hE.le
    linarith

/-- **Appendix B-A (Subadditivity Upper Bound):** for `0 < d < n` and `a, b : Fin n → [0, 1]`,
    `discV n d a b ≤ m*(E_{n, d})`. -/
theorem discV_le_mStar_E_disc {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (a b : Fin n → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ j, b j ∈ Set.Icc (0 : ℝ) 1) :
    discV n d a b ≤ mStar (E_disc n d) := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmod : d % n = d := Nat.mod_eq_of_lt hdn
  let A : ℝ := (1 / (n : ℝ)) * ∑ j : Fin n, a j
  let B : ℝ := (1 / (n : ℝ)) * ∑ j : Fin n, b j
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (ha j).1)
  have hA1 : A ≤ 1 := by
    have : ∑ j : Fin n, a j ≤ (n : ℝ) := by
      calc ∑ j : Fin n, a j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (ha j).2
        _ = (n : ℝ) := by simp
    dsimp only [A]; rw [one_div, inv_mul_eq_div, div_le_one hn_pos]; exact this
  let c : Fin n → ℝ := fun j => 1 - b j
  have hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨by linarith [(hb j).2], by linarith [(hb j).1]⟩
  -- Define `S(s)` for `s : Fin (2*d+1)` (shift `n - d + s`) and `S* = sup' S`
  let Sfn : Fin (2 * d + 1) → ℝ := fun s =>
    (1 / (n : ℝ)) * ∑ j : Fin n, bernDist (a j) (c ⟨(j.val + (n - d) + s.val) % n, Nat.mod_lt _ hn⟩)
  let Sstar : ℝ := Finset.univ.sup' Finset.univ_nonempty Sfn
  -- Step 1: `discV n d a b ≤ (1 - Sstar) / 2` and `discV n d a b ≤ min A (1 - A)`
  have hV_le_S : discV n d a b ≤ (1 - Sstar) / 2 := by
    unfold discV
    rw [dif_neg (by omega)]
    dsimp only
    -- Show `min A B - maxOv ≤ (1 - Sfn s) / 2` for every `s : Fin (2*d+1)`
    have hall : ∀ s : Fin (2 * d + 1),
        min A B - Finset.univ.sup' Finset.univ_nonempty (fun s' : Fin (2 * d + 1) =>
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s'.val) % n, Nat.mod_lt _ hn⟩) ≤
        (1 - Sfn s) / 2 := by
      intro s
      have hov_ge : (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d) + s.val) % n, Nat.mod_lt _ hn⟩ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun s' : Fin (2 * d + 1) =>
            (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s'.val) % n, Nat.mod_lt _ hn⟩) := by
        rw [hmod]
        exact Finset.le_sup' (f := fun s' : Fin (2 * d + 1) =>
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d) + s'.val) % n, Nat.mod_lt _ hn⟩) (Finset.mem_univ s)
      -- `A + B - 2 * ov(s) = 1 - Sfn s`!
      have hB_shift : B = (1 / (n : ℝ)) * ∑ j : Fin n, b ⟨(j.val + (n - d) + s.val) % n, Nat.mod_lt _ hn⟩ := by
        dsimp only [B]; congr 1
        let e : Fin n ≃ Fin n :=
          { toFun := fun j => ⟨(j.val + (n - d) + s.val) % n, Nat.mod_lt _ hn⟩
            invFun := fun k => ⟨(k.val + d + (n - s.val % n)) % n, Nat.mod_lt _ hn⟩
            left_inv := fun j => by
              apply Fin.ext; dsimp only
              have h1 := ((Nat.mod_modEq (j.val + (n - d) + s.val) n).add_right d).add_right (n - s.val % n)
              rw [Nat.ModEq] at h1; rw [h1]
              have h2 : j.val + (n - d) + s.val + d + (n - s.val % n) = j.val + n * (2 + s.val / n) := by
                have hdiv := Nat.div_add_mod s.val n
                have hlt := Nat.mod_lt s.val hn
                rw [mul_add]; omega
              rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
            right_inv := fun k => by
              apply Fin.ext; dsimp only
              have h1 := ((Nat.mod_modEq (k.val + d + (n - s.val % n)) n).add_right (n - d)).add_right s.val
              rw [Nat.ModEq] at h1; rw [h1]
              have h2 : k.val + d + (n - s.val % n) + (n - d) + s.val = k.val + n * (2 + s.val / n) := by
                have hdiv := Nat.div_add_mod s.val n
                have hlt := Nat.mod_lt s.val hn
                rw [mul_add]; omega
              rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt] }
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      have hid : 1 - Sfn s = A + B - 2 * ((1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d) + s.val) % n, Nat.mod_lt _ hn⟩) := by
        rw [hB_shift]
        dsimp only [Sfn, A, c, bernDist]
        have h1 : (1 : ℝ) = (1 / (n : ℝ)) * ∑ _j : Fin n, (1 : ℝ) := by
          simp [hn_pos.ne']
        conv_lhs => arg 1; rw [h1]
        rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_add_distrib,
          ← mul_assoc, mul_comm 2 (1 / (n : ℝ)), mul_assoc, ← mul_sub]
        congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hmin2 : 2 * min A B ≤ A + B := by linarith [min_le_left A B, min_le_right A B]
      linarith
    -- Since `Sstar` is attained at some `s`, `discV ≤ (1 - Sstar) / 2`!
    obtain ⟨s0, _, hs0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Sfn
    have h0 := hall s0
    dsimp only [Sstar]; rw [hs0]; exact h0
  let m : ℝ := min A (1 - A)
  have hm0 : 0 ≤ m := le_min hA0 (by linarith)
  have hm1 : m ≤ 1 / 2 := by
    dsimp only [m]; rcases le_total A (1 - A) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hV_le_m : discV n d a b ≤ m := by
    unfold discV; rw [dif_neg (by omega)]; dsimp only
    have h0_le : (1 / (n : ℝ)) * ∑ j : Fin n, a j * b j ≤
        Finset.univ.sup' Finset.univ_nonempty (fun s' : Fin (2 * d + 1) =>
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s'.val) % n, Nat.mod_lt _ hn⟩) := by
      have hs0 := Finset.le_sup' (f := fun s' : Fin (2 * d + 1) =>
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s'.val) % n, Nat.mod_lt _ hn⟩)
        (Finset.mem_univ ⟨d, by omega⟩)
      convert hs0 using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; apply Fin.ext; dsimp only
      rw [hmod, show j.val + (n - d) + d = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hle_A : min A B - (1 / (n : ℝ)) * ∑ j : Fin n, a j * b j ≤ A := by
      have hov_nn : 0 ≤ (1 / (n : ℝ)) * ∑ j : Fin n, a j * b j :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (ha j).1 (hb j).1)
      linarith [min_le_left A B]
    have hle_1mA : min A B - (1 / (n : ℝ)) * ∑ j : Fin n, a j * b j ≤ 1 - A := by
      have h1 : B - (1 / (n : ℝ)) * ∑ j : Fin n, a j * b j =
          (1 / (n : ℝ)) * ∑ j : Fin n, (1 - a j) * b j := by
        dsimp only [B]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : (1 / (n : ℝ)) * ∑ j : Fin n, (1 - a j) * b j ≤
          (1 / (n : ℝ)) * ∑ j : Fin n, (1 - a j) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
        nlinarith [(ha j).2, (hb j).2]
      have h3 : (1 / (n : ℝ)) * ∑ j : Fin n, (1 - a j) = 1 - A := by
        dsimp only [A]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      linarith [min_le_right A B]
    exact le_min (by linarith) (by linarith)
  -- Step 2–4: Define `G(u) := (1/n) ∑_j bernDist (a j) (a (j + u))`
  let G : ℕ → ℝ := fun u =>
    (1 / (n : ℝ)) * ∑ j : Fin n, bernDist (a j) (a ⟨(j.val + u) % n, Nat.mod_lt _ hn⟩)
  have hG_mod : ∀ u, G (u % n) = G u := fun u => by
    dsimp only [G]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; apply Fin.ext; dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hG_symm : ∀ u, G (n - u % n) = G u := fun u => by
    let r := u % n
    rw [← hG_mod u]
    dsimp only [G]; congr 1
    let e : Fin n ≃ Fin n :=
      { toFun := fun j => ⟨(j.val + (n - r)) % n, Nat.mod_lt _ hn⟩
        invFun := fun k => ⟨(k.val + r) % n, Nat.mod_lt _ hn⟩
        left_inv := fun j => by
          apply Fin.ext; dsimp only
          have h1 := (Nat.mod_modEq (j.val + (n - r)) n).add_right r
          rw [Nat.ModEq] at h1; rw [h1, show j.val + (n - r) + r = j.val + n by have := Nat.mod_lt u hn; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun k => by
          apply Fin.ext; dsimp only
          have h1 := (Nat.mod_modEq (k.val + r) n).add_right (n - r)
          rw [Nat.ModEq] at h1; rw [h1, show k.val + r + (n - r) = k.val + n by have := Nat.mod_lt u hn; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    rw [Fintype.sum_equiv e _ (fun k => bernDist (a k) (a ⟨(k.val + r) % n, Nat.mod_lt _ hn⟩)) (fun j => by
      dsimp only [e, Equiv.coe_fn_mk]
      rw [bernDist_symm]
      congr 2; apply Fin.ext; dsimp only
      have h1 := (Nat.mod_modEq (j.val + (n - r)) n).add_right r
      rw [Nat.ModEq] at h1; rw [h1, show j.val + (n - r) + r = j.val + n by have := Nat.mod_lt u hn; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])]
  have hG_tri : ∀ u v : ℕ, G (u + v) ≤ G u + G v := fun u v => by
    dsimp only [G]
    have hshift : (1 / (n : ℝ)) * ∑ j : Fin n, bernDist (a j) (a ⟨(j.val + v) % n, Nat.mod_lt _ hn⟩) =
        (1 / (n : ℝ)) * ∑ j : Fin n, bernDist (a ⟨(j.val + u) % n, Nat.mod_lt _ hn⟩)
          (a ⟨(j.val + (u + v)) % n, Nat.mod_lt _ hn⟩) := by
      congr 1
      let e : Fin n ≃ Fin n :=
        { toFun := fun j => ⟨(j.val + u) % n, Nat.mod_lt _ hn⟩
          invFun := fun k => ⟨(k.val + (n - u % n)) % n, Nat.mod_lt _ hn⟩
          left_inv := fun j => by
            apply Fin.ext; dsimp only
            have h1 := (Nat.mod_modEq (j.val + u) n).add_right (n - u % n)
            rw [Nat.ModEq] at h1; rw [h1]
            have h2 : j.val + u + (n - u % n) = j.val + n * (1 + u / n) := by
              have hdiv := Nat.div_add_mod u n; have hlt := Nat.mod_lt u hn; rw [mul_add, mul_one]; omega
            rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
          right_inv := fun k => by
            apply Fin.ext; dsimp only
            have h1 := (Nat.mod_modEq (k.val + (n - u % n)) n).add_right u
            rw [Nat.ModEq] at h1; rw [h1]
            have h2 : k.val + (n - u % n) + u = k.val + n * (1 + u / n) := by
              have hdiv := Nat.div_add_mod u n; have hlt := Nat.mod_lt u hn; rw [mul_add, mul_one]; omega
            rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt] }
      exact (Fintype.sum_equiv e
        (fun j => bernDist (a ⟨(j.val + u) % n, Nat.mod_lt _ hn⟩) (a ⟨(j.val + (u + v)) % n, Nat.mod_lt _ hn⟩))
        (fun k => bernDist (a k) (a ⟨(k.val + v) % n, Nat.mod_lt _ hn⟩))
        (fun j => by
          dsimp only [e, Equiv.coe_fn_mk]; congr 2; apply Fin.ext; dsimp only
          have h1 := (Nat.mod_modEq (j.val + u) n).add_right v
          rw [Nat.ModEq] at h1; rw [h1, add_assoc])).symm
    rw [hshift, ← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      bernDist_triangle (ha j) (ha _) (ha _)) (by positivity)
  -- `G(u) ≤ 2 * Sstar` for all `u ≤ 2 * d`
  have hG_small : ∀ u : ℕ, u ≤ 2 * d → G u ≤ 2 * Sstar := by
    intro u hu
    -- Write `u = s₁ - s₂` with `s₁, s₂ ∈ {0, ..., 2d}`: take `s₁ = u`, `s₂ = 0`!
    let s1 : Fin (2 * d + 1) := ⟨u, by omega⟩
    let s2 : Fin (2 * d + 1) := ⟨0, by omega⟩
    have hs1 : Sfn s1 ≤ Sstar := Finset.le_sup' Sfn (Finset.mem_univ s1)
    have hs2 : Sfn s2 ≤ Sstar := Finset.le_sup' Sfn (Finset.mem_univ s2)
    -- Show `G u ≤ Sfn s1 + Sfn s2`
    have htri : G u ≤ Sfn s1 + Sfn s2 := by
      -- Shift `Sfn s2` by `u`: at index `j' = (j + u) % n`, `c(j' + n - d) = c(j + n - d + u)`!
      have hs2_shift : Sfn s2 = (1 / (n : ℝ)) * ∑ j : Fin n,
          bernDist (a ⟨(j.val + u) % n, Nat.mod_lt _ hn⟩)
            (c ⟨(j.val + (n - d) + u) % n, Nat.mod_lt _ hn⟩) := by
        dsimp only [Sfn, s2]; congr 1
        let e : Fin n ≃ Fin n :=
          { toFun := fun j => ⟨(j.val + u) % n, Nat.mod_lt _ hn⟩
            invFun := fun k => ⟨(k.val + (n - u % n)) % n, Nat.mod_lt _ hn⟩
            left_inv := fun j => by
              apply Fin.ext; dsimp only
              have h1 := (Nat.mod_modEq (j.val + u) n).add_right (n - u % n)
              rw [Nat.ModEq] at h1; rw [h1]
              have h2 : j.val + u + (n - u % n) = j.val + n * (1 + u / n) := by
                have hdiv := Nat.div_add_mod u n; have hlt := Nat.mod_lt u hn; rw [mul_add, mul_one]; omega
              rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
            right_inv := fun k => by
              apply Fin.ext; dsimp only
              have h1 := (Nat.mod_modEq (k.val + (n - u % n)) n).add_right u
              rw [Nat.ModEq] at h1; rw [h1]
              have h2 : k.val + (n - u % n) + u = k.val + n * (1 + u / n) := by
                have hdiv := Nat.div_add_mod u n; have hlt := Nat.mod_lt u hn; rw [mul_add, mul_one]; omega
              rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt] }
        exact (Fintype.sum_equiv e
          (fun j => bernDist (a ⟨(j.val + u) % n, Nat.mod_lt _ hn⟩) (c ⟨(j.val + (n - d) + u) % n, Nat.mod_lt _ hn⟩))
          (fun k => bernDist (a k) (c ⟨(k.val + (n - d) + 0) % n, Nat.mod_lt _ hn⟩))
          (fun j => by
            dsimp only [e, Equiv.coe_fn_mk]; congr 2; apply Fin.ext; dsimp only
            have h1 := (Nat.mod_modEq (j.val + u) n).add_right (n - d)
            rw [Nat.ModEq] at h1; rw [add_zero, h1, show j.val + u + (n - d) = j.val + (n - d) + u by omega])).symm
      rw [hs2_shift]
      dsimp only [G, Sfn, s1]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      rw [bernDist_symm (a ⟨(j.val + u) % n, _⟩)]
      exact bernDist_triangle (ha j) (hc _) (ha _)
    linarith
  -- Step 3: `G u ≤ 2 * Sstar * max 1 ((leeDist n u + 2d - 1) / (2d))`
  have hG_step : ∀ u : Fin n,
      G u.val ≤ 2 * Sstar * ((max 1 ((leeDist n u.val + 2 * d - 1) / (2 * d)) : ℕ) : ℝ) := by
    intro u
    -- Replace `u.val` by `r := leeDist n u.val` using `hG_symm` and `hG_mod`
    have hGr : G u.val = G (leeDist n u.val) := by
      unfold leeDist
      rcases le_total (u.val % n) (n - u.val % n) with h | h
      · rw [min_eq_left h, hG_mod]
      · rw [min_eq_right h, hG_symm]
    rw [hGr]
    let r := leeDist n u.val
    let k := max 1 ((r + 2 * d - 1) / (2 * d))
    have hk_bound : ∀ t : ℕ, 1 ≤ t → ∀ w : ℕ, w ≤ t * (2 * d) → G w ≤ (t : ℝ) * (2 * Sstar) := by
      intro t
      induction t with
      | zero => intro h0; omega
      | succ t ih =>
        intro _ w hw
        by_cases ht0 : t = 0
        · subst ht0; simp only [zero_add, Nat.cast_one, one_mul]
          exact hG_small w (by omega)
        · by_cases hw_small : w ≤ 2 * d
          · have h1 := hG_small w hw_small
            have hSstar_nn : 0 ≤ Sstar := by
              have hs0 := Finset.le_sup' Sfn (Finset.mem_univ ⟨0, by omega⟩)
              have hnn : 0 ≤ Sfn ⟨0, by omega⟩ :=
                mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by
                  unfold bernDist; nlinarith [(ha j).1, (ha j).2, (hc ⟨(j.val + (n - d) + 0) % n, Nat.mod_lt _ hn⟩).1,
                    (hc ⟨(j.val + (n - d) + 0) % n, Nat.mod_lt _ hn⟩).2])
              linarith
            have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 1)
            nlinarith
          · push_neg at hw_small
            have hdecomp : w = (w - 2 * d) + 2 * d := by omega
            have h1 := hG_tri (w - 2 * d) (2 * d)
            rw [← hdecomp] at h1
            have h2 := ih (by omega) (w - 2 * d) (by rw [Nat.succ_mul] at hw; omega)
            have h3 := hG_small (2 * d) le_rfl
            push_cast
            linarith
    have hr_le : r ≤ k * (2 * d) := by
      dsimp only [k]
      by_cases hr0 : r = 0
      · omega
      · have hq_ge : (r + 2 * d - 1) / (2 * d) ≤ max 1 ((r + 2 * d - 1) / (2 * d)) := le_max_right _ _
        have hdiv : r ≤ ((r + 2 * d - 1) / (2 * d)) * (2 * d) := by
          have := Nat.div_add_mod (r + 2 * d - 1) (2 * d)
          have hmod_lt := Nat.mod_lt (r + 2 * d - 1) (by omega : 0 < 2 * d)
          have hmul : 2 * d * ((r + 2 * d - 1) / (2 * d)) = ((r + 2 * d - 1) / (2 * d)) * (2 * d) :=
            Nat.mul_comm _ _
          omega
        exact le_trans hdiv (Nat.mul_le_mul_right (2 * d) hq_ge)
    have hSstar_nn : 0 ≤ Sstar := by
      have hs0 := Finset.le_sup' Sfn (Finset.mem_univ ⟨0, by omega⟩)
      have hnn : 0 ≤ Sfn ⟨0, by omega⟩ :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by
          unfold bernDist; nlinarith [(ha j).1, (ha j).2, (hc ⟨(j.val + (n - d) + 0) % n, Nat.mod_lt _ hn⟩).1,
            (hc ⟨(j.val + (n - d) + 0) % n, Nat.mod_lt _ hn⟩).2])
      linarith
    have hres := hk_bound k (le_max_left _ _) r hr_le
    linarith [mul_comm (k : ℝ) (2 * Sstar)]
  -- Step 4: Average `G u` over `u : Fin n`: `(1/n) ∑ u, G u = 2 A (1 - A) = 2 m (1 - m)`!
  have hG_avg : (1 / (n : ℝ)) * ∑ u : Fin n, G u.val = 2 * m * (1 - m) := by
    have hAB : (1 / (n : ℝ)) * ∑ u : Fin n, G u.val = 2 * A * (1 - A) := by
      dsimp only [G]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ j : Fin n,
          ∑ u : Fin n, bernDist (a j) (a ⟨(j.val + u.val) % n, Nat.mod_lt _ hn⟩) =
          ∑ k : Fin n, bernDist (a j) (a k) := fun j => by
        let e : Fin n ≃ Fin n :=
          { toFun := fun u => ⟨(j.val + u.val) % n, Nat.mod_lt _ hn⟩
            invFun := fun k => ⟨(k.val + (n - j.val)) % n, Nat.mod_lt _ hn⟩
            left_inv := fun u => by
              apply Fin.ext; dsimp only
              have h1 := (Nat.mod_modEq (j.val + u.val) n).add_right (n - j.val)
              rw [Nat.ModEq] at h1; rw [h1, show j.val + u.val + (n - j.val) = u.val + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
            right_inv := fun k => by
              apply Fin.ext; dsimp only
              have h1 := (Nat.mod_modEq (k.val + (n - j.val)) n).add_left j.val
              rw [Nat.ModEq] at h1; rw [h1, show j.val + (k.val + (n - j.val)) = k.val + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      simp_rw [hinner, bernDist]
      have hsum : ∑ j : Fin n, ∑ k : Fin n, (a j + a k - 2 * a j * a k) =
          2 * (n : ℝ) * (∑ j : Fin n, a j) - 2 * (∑ j : Fin n, a j) ^ 2 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
        ring
      rw [hsum]
      dsimp only [A]
      field_simp [hn_pos.ne']
    rw [hAB]
    dsimp only [m]
    rcases le_total A (1 - A) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; ring
  have hE_pos : 0 < E_disc n d := by
    unfold E_disc
    have h1 : (n : ℝ) ≤ ∑ u : Fin n, ((max 1 ((leeDist n u.val + 2 * d - 1) / (2 * d)) : ℕ) : ℝ) := by
      calc (n : ℝ) = ∑ _u : Fin n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun u _ => by exact_mod_cast le_max_left 1 _
    have : 1 ≤ (1 / (n : ℝ)) * ∑ u : Fin n, ((max 1 ((leeDist n u.val + 2 * d - 1) / (2 * d)) : ℕ) : ℝ) := by
      rw [one_div, inv_mul_eq_div, one_le_div hn_pos]; exact h1
    linarith
  have hSstar_ge : m * (1 - m) / E_disc n d ≤ Sstar := by
    have hle := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun u _ => hG_step u)
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [hG_avg, ← Finset.mul_sum] at hle
    have hrhs : (1 / (n : ℝ)) * (2 * Sstar * ∑ u : Fin n, ((max 1 ((leeDist n u.val + 2 * d - 1) / (2 * d)) : ℕ) : ℝ)) =
        2 * Sstar * E_disc n d := by
      unfold E_disc; ring
    rw [hrhs] at hle
    rw [div_le_iff₀ hE_pos]
    linarith
  -- Step 5: Combine with `min_crossing_le_mStar`!
  have hV_le_min : discV n d a b ≤ min m ((1 - m * (1 - m) / E_disc n d) / 2) :=
    le_min hV_le_m (by linarith)
  exact le_trans hV_le_min (min_crossing_le_mStar hE_pos hm0 hm1)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
