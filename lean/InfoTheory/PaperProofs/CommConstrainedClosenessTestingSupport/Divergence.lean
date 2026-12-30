import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-- The scalar KL integrand `p * log (p / q)` with `0 * log 0 = 0`. -/
noncomputable def klTerm (p q : ℝ) : ℝ :=
  if p = 0 then 0 else p * Real.log (p / q)

/-- The nonnegative shifted KL integrand `p * log (p / q) - (p - q) ≥ 0`. -/
noncomputable def klTermNonneg (p q : ℝ) : ℝ :=
  klTerm p q - (p - q)

lemma klTermNonneg_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : p = 0 ∨ 0 < q) :
    0 ≤ klTermNonneg p q := by
  unfold klTermNonneg klTerm
  by_cases hp0 : p = 0
  · simp [hp0, hq]
  · have hqpos : 0 < q := habs.resolve_left hp0
    have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    simp only [hp0, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
    have hlog' : Real.log (q / p) = -Real.log (p / q) := by
      rw [Real.log_div hqpos.ne' hppos.ne', Real.log_div hppos.ne' hqpos.ne']
      ring
    rw [hlog'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
    have hsimp : p * (q / p - 1) = q - p := by field_simp
    rw [hsimp] at hmul
    linarith

lemma klTermNonneg_le_chi2 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    klTermNonneg p q ≤ (p - q) ^ 2 / q := by
  unfold klTermNonneg klTerm
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte]
    have hEq : (0 - q) ^ 2 / q = q := by field_simp [hq.ne']; ring
    linarith
  · have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    simp only [hp0, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hppos hq)
    have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
    have hEq : p * (p / q - 1) - (p - q) = (p - q) ^ 2 / q := by field_simp [hq.ne']
    linarith

lemma klTermNonneg_tangent {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : p = 0 ∨ 0 < q)
    (ha : 0 < a) (hb : 0 < b) :
    p * Real.log (a / b) + (1 - a / b) * q ≤ klTermNonneg p q := by
  unfold klTermNonneg klTerm
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte, zero_mul, zero_add, zero_sub]
    have : 0 ≤ (a / b) * q := by positivity
    linarith
  · have hqpos : 0 < q := habs.resolve_left hp0
    have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    simp only [hp0, ↓reduceIte]
    have hr : 0 < (a / b) * q / p := by positivity
    have hlog := Real.log_le_sub_one_of_pos hr
    have hlogeq : Real.log ((a / b) * q / p) = Real.log (a / b) - Real.log (p / q) := by
      have h1 : (a / b) * q / p = (a / b) / (p / q) := by field_simp
      rw [h1, Real.log_div (div_pos ha hb).ne' (div_pos hppos hqpos).ne']
    rw [hlogeq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
    have hsimp : p * ((a / b) * q / p - 1) = (a / b) * q - p := by field_simp
    rw [hsimp] at hmul
    linarith

private lemma neg_log_one_sub_ge_two_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    2 * s ^ 2 ≤ -Real.log (1 - s) := by
  let f : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) s, HasDerivAt f ((1 - 2 * t) ^ 2 / (1 - t)) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2, hs1]
    have h1_d : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hlog_d : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using h1_d.log h1mt.ne'
    have hsq_d : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
      convert this using 1; ring
    have := hlog_d.neg.sub hsq_d
    convert this using 1
    field_simp [h1mt.ne']
    ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) s)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hderiv t (interior_subset ht)).deriv]
      have h1mt : 0 < 1 - t := by linarith [(interior_subset ht).2, hs1]
      positivity)
  have hle := hmono (Set.left_mem_Icc.mpr hs0) (Set.right_mem_Icc.mpr hs0) hs0
  have hf0 : f 0 = 0 := by simp [f]
  simp only [f] at hle
  linarith [hf0, hle]

/-- Binary Pinsker inequality: for `a, b ∈ [0, 1]` with `a = 0 ∨ 0 < b` and `a = 1 ∨ b < 1`,
    `2 * (a - b)^2 ≤ klTerm a b + klTerm (1 - a) (1 - b)`. -/
theorem binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : a = 0 ∨ 0 < b) (h1 : a = 1 ∨ b < 1) :
    2 * (a - b) ^ 2 ≤ klTerm a b + klTerm (1 - a) (1 - b) := by
  by_cases ha0' : a = 0
  · subst ha0'
    simp only [klTerm, ↓reduceIte, sub_zero, zero_add, zero_sub, neg_sq,
      one_ne_zero, one_mul, one_div, Real.log_inv]
    exact neg_log_one_sub_ge_two_sq hb0 (h1.resolve_left (by norm_num))
  · by_cases ha1' : a = 1
    · subst ha1'
      simp only [klTerm, one_ne_zero, ↓reduceIte, sub_self, add_zero, one_mul, one_div, Real.log_inv]
      have hbpos : 0 < b := h0.resolve_left one_ne_zero
      have h := neg_log_one_sub_ge_two_sq (s := 1 - b) (sub_nonneg.mpr hb1) (by linarith)
      have h1mb : 1 - (1 - b) = b := by ring
      rw [h1mb] at h
      exact h
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha0')
      have ha1pos : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha1 ha1')
      have hbpos : 0 < b := h0.resolve_left ha0'
      have hb1pos : 0 < 1 - b := sub_pos.mpr (h1.resolve_left ha1')
      simp only [klTerm, ha0', sub_eq_zero.not.mpr (ne_comm.mp ha1'), ↓reduceIte]
      let g : ℝ → ℝ := fun t =>
        t * Real.log (t / b) + (1 - t) * Real.log ((1 - t) / (1 - b)) - 2 * (t - b) ^ 2
      let g' : ℝ → ℝ := fun t =>
        Real.log (t / b) - Real.log ((1 - t) / (1 - b)) - 4 * (t - b)
      have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
        intro t ht
        have ht0 : t ≠ 0 := ht.1.ne'
        have h1t0 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
        have h_tlog : HasDerivAt (fun x : ℝ => x * Real.log (x / b)) (Real.log (t / b) + 1) t := by
          have hd1 : HasDerivAt (fun x : ℝ => x / b) (1 / b) t := (hasDerivAt_id' t).div_const b
          have hd2 : HasDerivAt (fun x : ℝ => Real.log (x / b)) ((1 / b) / (t / b)) t :=
            hd1.log (div_pos ht.1 hbpos).ne'
          have hd3 := (hasDerivAt_id' t).mul hd2
          convert hd3 using 1
          field_simp [ht0, hbpos.ne']
        have h_1tlog : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 - b)))
            (-Real.log ((1 - t) / (1 - b)) - 1) t := by
          have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
            (hasDerivAt_id' t).const_sub (1 : ℝ)
          have hd1 : HasDerivAt (fun x : ℝ => (1 - x) / (1 - b)) (-1 / (1 - b)) t :=
            h1x.div_const (1 - b)
          have hd2 : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - b)))
              ((-1 / (1 - b)) / ((1 - t) / (1 - b))) t :=
            hd1.log (div_pos (sub_pos.mpr ht.2) hb1pos).ne'
          have hd3 := h1x.mul hd2
          convert hd3 using 1
          field_simp [h1t0, hb1pos.ne']
          ring
        have h_sq : HasDerivAt (fun x : ℝ => 2 * (x - b) ^ 2) (4 * (t - b)) t := by
          have hx : HasDerivAt (fun x : ℝ => x - b) 1 t := (hasDerivAt_id' t).sub_const b
          have := (hx.pow 2).const_mul (2 : ℝ)
          convert this using 1; ring
        have := (h_tlog.add h_1tlog).sub h_sq
        convert this using 1
        simp only [g']; ring
      have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' ((1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
        intro t ht
        have ht0 : t ≠ 0 := ht.1.ne'
        have h1t0 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
        have hd1 : HasDerivAt (fun x : ℝ => Real.log (x / b)) ((1 / b) / (t / b)) t :=
          ((hasDerivAt_id' t).div_const b).log (div_pos ht.1 hbpos).ne'
        have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
          (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hd2 : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - b)))
            ((-1 / (1 - b)) / ((1 - t) / (1 - b))) t :=
          (h1x.div_const (1 - b)).log (div_pos (sub_pos.mpr ht.2) hb1pos).ne'
        have hd3 : HasDerivAt (fun x : ℝ => 4 * (x - b)) 4 t := by
          have := ((hasDerivAt_id' t).sub_const b).const_mul (4 : ℝ)
          convert this using 1; ring
        have := (hd1.sub hd2).sub hd3
        convert this using 1
        field_simp [ht0, h1t0, hbpos.ne', hb1pos.ne']
        ring
      have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        · exact fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hg'_deriv t ht').deriv]
          have hden : 0 < t * (1 - t) := mul_pos ht'.1 (sub_pos.mpr ht'.2)
          positivity
      have hg'b : g' b = 0 := by
        simp [g', div_self hbpos.ne', div_self hb1pos.ne']
      have hgb : g b = 0 := by
        simp [g, div_self hbpos.ne', div_self hb1pos.ne']
      have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hapos, by linarith⟩
      have hb_mem : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hbpos, by linarith⟩
      have hga_nonneg : 0 ≤ g a := by
        rcases le_total b a with hba | hab
        · have hsub : Set.Icc b a ⊆ Set.Ioo 0 1 := fun t ht =>
            ⟨lt_of_lt_of_le hbpos ht.1, lt_of_le_of_lt ht.2 ha_mem.2⟩
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc b a)
            (fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hg_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have ht' := interior_subset ht
              rw [(hg_deriv t (hsub ht')).deriv, ← hg'b]
              exact hg'_mono hb_mem (hsub ht') ht'.1)
          have := hmono (Set.left_mem_Icc.mpr hba) (Set.right_mem_Icc.mpr hba) hba
          linarith [hgb]
        · have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun t ht =>
            ⟨lt_of_lt_of_le hapos ht.1, lt_of_le_of_lt ht.2 hb_mem.2⟩
          have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
            (fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hg_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have ht' := interior_subset ht
              rw [(hg_deriv t (hsub ht')).deriv, ← hg'b]
              exact hg'_mono (hsub ht') hb_mem ht'.2)
          have := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
          linarith [hgb]
      simp only [g] at hga_nonneg
      linarith

/-- Finite KL divergence `∑ x, klTerm (p x) (q x)`. -/
noncomputable def klFin {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, klTerm (p x) (q x)

/-- Finite chi-square divergence `∑ x, (p x - q x)^2 / q x`. -/
noncomputable def chi2Fin {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, (p x - q x) ^ 2 / q x

lemma klFin_eq_sum_klTermNonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    klFin p q = ∑ x : α, klTermNonneg (p x) (q x) := by
  unfold klFin klTermNonneg
  simp [Finset.sum_sub_distrib, hp1, hq1]

lemma klFin_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (habs : ∀ x, p x = 0 ∨ 0 < q x) :
    0 ≤ klFin p q := by
  rw [klFin_eq_sum_klTermNonneg hp1 hq1]
  exact Finset.sum_nonneg fun x _ => klTermNonneg_nonneg (hp x) (hq x) (habs x)

lemma klFin_le_chi2Fin {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    klFin p q ≤ chi2Fin p q := by
  rw [klFin_eq_sum_klTermNonneg hp1 hq1]
  unfold chi2Fin
  exact Finset.sum_le_sum fun x _ => klTermNonneg_le_chi2 (hp x) (hq x)

/-- Log-sum inequality on a finite set `S`. -/
lemma log_sum_finset {α : Type*} (S : Finset α) {p q : α → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x) (habs : ∀ x ∈ S, p x = 0 ∨ 0 < q x) :
    klTermNonneg (∑ x ∈ S, p x) (∑ x ∈ S, q x) ≤ ∑ x ∈ S, klTermNonneg (p x) (q x) := by
  set a := ∑ x ∈ S, p x
  set b := ∑ x ∈ S, q x
  have ha : 0 ≤ a := Finset.sum_nonneg hp
  have hb : 0 ≤ b := Finset.sum_nonneg hq
  by_cases ha0 : a = 0
  · have hpx : ∀ x ∈ S, p x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp ha0
    have hlhs : klTermNonneg a b = b := by simp [klTermNonneg, klTerm, ha0]
    have hrhs : ∑ x ∈ S, klTermNonneg (p x) (q x) = b := by
      simp only [klTermNonneg, klTerm]
      have : ∑ x ∈ S, ((if p x = 0 then (0 : ℝ) else p x * Real.log (p x / q x)) - (p x - q x)) =
          ∑ x ∈ S, q x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [hpx x hx]
      simpa [b] using this
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbpos : 0 < b := by
      by_contra hbn
      have hb0 : b = 0 := le_antisymm (not_lt.mp hbn) hb
      have hqx : ∀ x ∈ S, q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hb0
      have hpx : ∀ x ∈ S, p x = 0 := fun x hx =>
        (habs x hx).resolve_right (by linarith [hqx x hx])
      exact ha0 (Finset.sum_eq_zero hpx)
    have hsum : ∑ x ∈ S, (p x * Real.log (a / b) + (1 - a / b) * q x) ≤
        ∑ x ∈ S, klTermNonneg (p x) (q x) :=
      Finset.sum_le_sum fun x hx => klTermNonneg_tangent (hp x hx) (hq x hx) (habs x hx) hapos hbpos
    have hlhs : ∑ x ∈ S, (p x * Real.log (a / b) + (1 - a / b) * q x) = klTermNonneg a b := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change a * Real.log (a / b) + (1 - a / b) * b = klTermNonneg a b
      simp only [klTermNonneg, klTerm, ha0, ↓reduceIte]
      have hmul : (a / b) * b = a := div_mul_cancel₀ a hbpos.ne'
      linarith
    linarith

/-- Data-processing inequality for finite KL divergence under a deterministic map `f : α → β`. -/
theorem klFin_dpi {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (habs : ∀ x, p x = 0 ∨ 0 < q x) :
    klFin (fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), p x)
          (fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), q x) ≤ klFin p q := by
  have hp1' : ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), p x = 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)] at hp1
    exact hp1
  have hq1' : ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), q x = 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)] at hq1
    exact hq1
  rw [klFin_eq_sum_klTermNonneg hp1' hq1', klFin_eq_sum_klTermNonneg hp1 hq1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_le_sum fun y _ =>
    log_sum_finset _ (fun x _ => hp x) (fun x _ => hq x) (fun x _ => habs x)

/-- Finite Pinsker inequality: `2 * ((1/2) ∑ |p x - q x|)^2 ≤ klFin p q`. -/
theorem pinsker_fin {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (habs : ∀ x, p x = 0 ∨ 0 < q x) :
    2 * ((1 / 2 : ℝ) * ∑ x : α, |p x - q x|) ^ 2 ≤ klFin p q := by
  classical
  let S : Finset α := Finset.univ.filter (fun x => q x ≤ p x)
  set a := ∑ x ∈ S, p x
  set b := ∑ x ∈ S, q x
  have hcompl_p : ∑ x ∈ Sᶜ, p x = 1 - a := by
    have := Finset.sum_add_sum_compl S p
    linarith [hp1]
  have hcompl_q : ∑ x ∈ Sᶜ, q x = 1 - b := by
    have := Finset.sum_add_sum_compl S q
    linarith [hq1]
  have htv : (1 / 2 : ℝ) * ∑ x : α, |p x - q x| = a - b := by
    have hsplit : ∑ x : α, |p x - q x| = ∑ x ∈ S, |p x - q x| + ∑ x ∈ Sᶜ, |p x - q x| :=
      (Finset.sum_add_sum_compl S (fun x => |p x - q x|)).symm
    have hS : ∑ x ∈ S, |p x - q x| = a - b := by
      have : ∀ x ∈ S, |p x - q x| = p x - q x := fun x hx =>
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    have hSc : ∑ x ∈ Sᶜ, |p x - q x| = (1 - b) - (1 - a) := by
      have : ∀ x ∈ Sᶜ, |p x - q x| = q x - p x := by
        intro x hx
        have hlt : p x < q x := by
          have hnot : ¬ (q x ≤ p x) := by simpa [S] using hx
          linarith
        rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hcompl_p, hcompl_q]
    rw [hsplit, hS, hSc]; ring
  rw [htv]
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => hp x
  have ha1 : a ≤ 1 := by linarith [Finset.sum_nonneg (s := Sᶜ) (fun x _ => hp x), hcompl_p]
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hq x
  have hb1 : b ≤ 1 := by linarith [Finset.sum_nonneg (s := Sᶜ) (fun x _ => hq x), hcompl_q]
  have h0 : a = 0 ∨ 0 < b := by
    by_cases hb' : 0 < b
    · exact Or.inr hb'
    · left
      have hb0' : b = 0 := le_antisymm (not_lt.mp hb') hb0
      have hqx : ∀ x ∈ S, q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp hb0'
      exact Finset.sum_eq_zero fun x hx => (habs x).resolve_right (by linarith [hqx x hx])
  have h1 : a = 1 ∨ b < 1 := by
    by_cases hb' : b < 1
    · exact Or.inr hb'
    · left
      have h1mb0 : 1 - b = 0 := by linarith [hb1, not_lt.mp hb']
      have hqx : ∀ x ∈ Sᶜ, q x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp (by linarith [hcompl_q, h1mb0])
      have hpx : ∑ x ∈ Sᶜ, p x = 0 :=
        Finset.sum_eq_zero fun x hx => (habs x).resolve_right (by linarith [hqx x hx])
      linarith [hcompl_p]
  have hbin := binary_pinsker ha0 ha1 hb0 hb1 h0 h1
  have hbin_eq : klTerm a b + klTerm (1 - a) (1 - b) =
      klTermNonneg a b + klTermNonneg (1 - a) (1 - b) := by
    unfold klTermNonneg; ring
  rw [hbin_eq] at hbin
  have hls1 := log_sum_finset S (fun x _ => hp x) (fun x _ => hq x) (fun x _ => habs x)
  have hls2 := log_sum_finset Sᶜ (fun x _ => hp x) (fun x _ => hq x) (fun x _ => habs x)
  rw [hcompl_p, hcompl_q] at hls2
  rw [klFin_eq_sum_klTermNonneg hp1 hq1, ← Finset.sum_add_sum_compl S (fun x => klTermNonneg (p x) (q x))]
  linarith

/-- Countable KL divergence defined via the nonnegative integrand `klTermNonneg`. -/
noncomputable def klCount {α : Type*} (p q : α → ℝ) : ℝ :=
  ∑' x : α, klTermNonneg (p x) (q x)

/-- Countable chi-square divergence. -/
noncomputable def chi2Count {α : Type*} (p q : α → ℝ) : ℝ :=
  ∑' x : α, (p x - q x) ^ 2 / q x

lemma klCount_le_chi2Count {α : Type*} {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hchi : Summable (fun x => (p x - q x) ^ 2 / q x)) :
    klCount p q ≤ chi2Count p q := by
  unfold klCount chi2Count
  have hsum : Summable (fun x => klTermNonneg (p x) (q x)) :=
    Summable.of_nonneg_of_le (fun x => klTermNonneg_nonneg (hp x) (hq x).le (Or.inr (hq x)))
      (fun x => klTermNonneg_le_chi2 (hp x) (hq x)) hchi
  exact hsum.tsum_le_tsum (fun x => klTermNonneg_le_chi2 (hp x) (hq x)) hchi

/-- Log-sum inequality on a countable predicate `P : α → Prop` (via `tsum` of indicator terms). -/
lemma log_sum_tsum {α : Type*} (P : α → Prop) [DecidablePred P] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hkl_sum : Summable (fun x => klTermNonneg (p x) (q x))) :
    klTermNonneg (∑' x, if P x then p x else 0) (∑' x, if P x then q x else 0) ≤
      ∑' x, if P x then klTermNonneg (p x) (q x) else 0 := by
  have hpP : Summable (fun x => if P x then p x else 0) :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hp x; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact hp x]) hp_sum
  have hqP : Summable (fun x => if P x then q x else 0) :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact (hq x).le; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact (hq x).le]) hq_sum
  have hklP : Summable (fun x => if P x then klTermNonneg (p x) (q x) else 0) :=
    Summable.of_nonneg_of_le
      (fun x => by split_ifs <;> [exact klTermNonneg_nonneg (hp x) (hq x).le (Or.inr (hq x)); exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact klTermNonneg_nonneg (hp x) (hq x).le (Or.inr (hq x))])
      hkl_sum
  set a := ∑' x, if P x then p x else 0
  set b := ∑' x, if P x then q x else 0
  have ha : 0 ≤ a := tsum_nonneg fun x => by split_ifs <;> [exact hp x; exact le_rfl]
  have hb : 0 ≤ b := tsum_nonneg fun x => by split_ifs <;> [exact (hq x).le; exact le_rfl]
  by_cases ha0 : a = 0
  · have hpx : ∀ x, P x → p x = 0 := fun x hx => by
      have hle : (if P x then p x else 0) ≤ a :=
        hpP.le_tsum x (fun y _ => by split_ifs <;> [exact hp y; exact le_rfl])
      simp only [hx, ↓reduceIte] at hle
      linarith [hp x, ha0]
    have hlhs : klTermNonneg a b = b := by simp [klTermNonneg, klTerm, ha0]
    have hrhs : (∑' x, if P x then klTermNonneg (p x) (q x) else 0) = b := by
      congr 1; funext x
      by_cases hx : P x
      · simp [hx, klTermNonneg, klTerm, hpx x hx]
      · simp [hx]
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbpos : 0 < b := by
      by_contra hbn
      have hb0 : b = 0 := le_antisymm (not_lt.mp hbn) hb
      have hnoP : ∀ x, ¬ P x := fun x hx => by
        have hle : (if P x then q x else 0) ≤ b :=
          hqP.le_tsum x (fun y _ => by split_ifs <;> [exact (hq y).le; exact le_rfl])
        simp only [hx, ↓reduceIte] at hle
        linarith [hq x, hb0]
      have ha_zero : a = 0 := by
        simp only [a]
        have : (fun x => if P x then p x else 0) = fun _ => 0 := by
          funext x; simp [hnoP x]
        rw [this, tsum_zero]
      exact ha0 ha_zero
    let lhsFn : α → ℝ := fun x =>
      (if P x then p x else 0) * Real.log (a / b) + (1 - a / b) * (if P x then q x else 0)
    have h1 : Summable lhsFn := (hpP.mul_right _).add (hqP.mul_left _)
    have hle : ∑' x, lhsFn x ≤ ∑' x, if P x then klTermNonneg (p x) (q x) else 0 := by
      refine h1.tsum_le_tsum (fun x => ?_) hklP
      simp only [lhsFn]
      by_cases hx : P x
      · simp only [hx, ↓reduceIte]
        exact klTermNonneg_tangent (hp x) (hq x).le (Or.inr (hq x)) hapos hbpos
      · simp [hx]
    have hlhs : ∑' x, lhsFn x = klTermNonneg a b := by
      simp only [lhsFn]
      rw [Summable.tsum_add (hpP.mul_right _) (hqP.mul_left _), tsum_mul_right, tsum_mul_left]
      change a * Real.log (a / b) + (1 - a / b) * b = klTermNonneg a b
      simp only [klTermNonneg, klTerm, ha0, ↓reduceIte]
      have hmul : (a / b) * b = a := div_mul_cancel₀ a hbpos.ne'
      linarith
    linarith

/-- Countable Pinsker inequality: for `p, q : α → ℝ` with `HasSum p 1`, `HasSum q 1`, `p ≥ 0`, `q > 0`,
    and `Summable (klTermNonneg p q)`,
    `2 * ((1/2) ∑' x, |p x - q x|)^2 ≤ klCount p q`. -/
theorem pinsker_count {α : Type*} {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp1 : HasSum p 1) (hq1 : HasSum q 1)
    (hkl_sum : Summable (fun x => klTermNonneg (p x) (q x))) :
    2 * ((1 / 2 : ℝ) * ∑' x : α, |p x - q x|) ^ 2 ≤ klCount p q := by
  classical
  let P : α → Prop := fun x => q x ≤ p x
  have hsplit : ∀ {f : α → ℝ}, (∀ x, 0 ≤ f x) → Summable f →
      (∑' x, if P x then f x else 0) + (∑' x, if ¬ P x then f x else 0) = ∑' x, f x := by
    intro f hf hsum
    have h1 : Summable (fun x => if P x then f x else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hf x; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hf x]) hsum
    have h2 : Summable (fun x => if ¬ P x then f x else 0) :=
      Summable.of_nonneg_of_le (fun x => by by_cases hx : P x <;> simp [hx, hf x])
        (fun x => by by_cases hx : P x <;> simp [hx, hf x]) hsum
    rw [← Summable.tsum_add h1 h2]
    congr 1; funext x; by_cases hx : P x <;> simp [hx]
  set a := ∑' x, if P x then p x else 0
  set b := ∑' x, if P x then q x else 0
  have hpP : Summable (fun x => if P x then p x else 0) :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hp x; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact hp x]) hp1.summable
  have hpPc : Summable (fun x => if ¬ P x then p x else 0) :=
    Summable.of_nonneg_of_le (fun x => by by_cases hx : P x <;> simp [hx, hp x])
      (fun x => by by_cases hx : P x <;> simp [hx, hp x]) hp1.summable
  have hqP : Summable (fun x => if P x then q x else 0) :=
    Summable.of_nonneg_of_le (fun x => by by_cases hx : P x <;> simp [hx, (hq x).le])
      (fun x => by by_cases hx : P x <;> simp [hx, (hq x).le]) hq1.summable
  have hqPc : Summable (fun x => if ¬ P x then q x else 0) :=
    Summable.of_nonneg_of_le (fun x => by by_cases hx : P x <;> simp [hx, (hq x).le])
      (fun x => by by_cases hx : P x <;> simp [hx, (hq x).le]) hq1.summable
  have hcompl_p : (∑' x, if ¬ P x then p x else 0) = 1 - a := by
    have h := hsplit hp hp1.summable
    rw [hp1.tsum_eq] at h; linarith
  have hcompl_q : (∑' x, if ¬ P x then q x else 0) = 1 - b := by
    have h := hsplit (fun x => (hq x).le) hq1.summable
    rw [hq1.tsum_eq] at h; linarith
  have habs_sum : Summable (fun x => |p x - q x|) := by
    refine Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_) (hp1.summable.add hq1.summable)
    calc |p x - q x| ≤ |p x| + |q x| := abs_sub _ _
      _ = p x + q x := by rw [abs_of_nonneg (hp x), abs_of_pos (hq x)]
  have htv : (1 / 2 : ℝ) * ∑' x : α, |p x - q x| = a - b := by
    have hs := hsplit (fun x => abs_nonneg (p x - q x)) habs_sum
    have hP_abs : (∑' x, if P x then |p x - q x| else 0) = a - b := by
      have : (fun x => if P x then |p x - q x| else 0) =
          (fun x => (if P x then p x else 0) - (if P x then q x else 0)) := by
        funext x; by_cases hx : P x
        · simp [hx, abs_of_nonneg (sub_nonneg.mpr hx)]
        · simp [hx]
      rw [this, Summable.tsum_sub hpP hqP]
    have hPc_abs : (∑' x, if ¬ P x then |p x - q x| else 0) = (1 - b) - (1 - a) := by
      have : (fun x => if ¬ P x then |p x - q x| else 0) =
          (fun x => (if ¬ P x then q x else 0) - (if ¬ P x then p x else 0)) := by
        funext x; by_cases hx : P x
        · simp [hx]
        · have hlt : p x < q x := not_le.mp hx
          simp [hx, abs_of_neg (sub_neg.mpr hlt)]
      rw [this, Summable.tsum_sub hqPc hpPc, hcompl_p, hcompl_q]
    linarith
  rw [htv]
  have ha0 : 0 ≤ a := tsum_nonneg fun x => by split_ifs <;> [exact hp x; exact le_rfl]
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑' x, if ¬ P x then p x else 0 :=
      tsum_nonneg fun x => by by_cases hx : P x <;> simp [hx, hp x]
    linarith
  have hb0 : 0 ≤ b := tsum_nonneg fun x => by by_cases hx : P x <;> simp [hx, (hq x).le]
  have hb1 : b ≤ 1 := by
    have : 0 ≤ ∑' x, if ¬ P x then q x else 0 :=
      tsum_nonneg fun x => by by_cases hx : P x <;> simp [hx, (hq x).le]
    linarith
  have h0 : a = 0 ∨ 0 < b := by
    by_cases hb' : 0 < b
    · exact Or.inr hb'
    · left
      have hb0' : b = 0 := le_antisymm (not_lt.mp hb') hb0
      have hnoP : ∀ x, ¬ P x := fun x hx => by
        have hle := hqP.le_tsum x (fun y _ => by split_ifs <;> [exact (hq y).le; exact le_rfl])
        simp only [hx, ↓reduceIte] at hle
        linarith [hq x, hb0']
      have : (fun x => if P x then p x else 0) = fun _ => 0 := by funext x; simp [hnoP x]
      simp [a, this]
  have h1 : a = 1 ∨ b < 1 := by
    by_cases hb' : b < 1
    · exact Or.inr hb'
    · left
      have h1mb0 : 1 - b = 0 := by linarith [hb1, not_lt.mp hb']
      have hallP : ∀ x, P x := fun x => by
        by_contra hx
        have hle := hqPc.le_tsum x (fun y _ => by by_cases hy : P y <;> simp [hy, (hq y).le])
        simp only [hx, not_false_eq_true, ↓reduceIte] at hle
        linarith [hq x, hcompl_q, h1mb0]
      have : (fun x => if ¬ P x then p x else 0) = fun _ => 0 := by funext x; simp [hallP x]
      have h0' : (∑' x, if ¬ P x then p x else 0) = 0 := by rw [this, tsum_zero]
      linarith [hcompl_p]
  have hbin := binary_pinsker ha0 ha1 hb0 hb1 h0 h1
  have hbin_eq : klTerm a b + klTerm (1 - a) (1 - b) =
      klTermNonneg a b + klTermNonneg (1 - a) (1 - b) := by
    unfold klTermNonneg; ring
  rw [hbin_eq] at hbin
  have hls1 := log_sum_tsum P hp hq hp1.summable hq1.summable hkl_sum
  have hls2 := log_sum_tsum (fun x => ¬ P x) hp hq hp1.summable hq1.summable hkl_sum
  rw [hcompl_p, hcompl_q] at hls2
  have hkl_split := hsplit (fun x => klTermNonneg_nonneg (hp x) (hq x).le (Or.inr (hq x))) hkl_sum
  unfold klCount
  linarith

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
