module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Dual
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Lattice
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Arithmetic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.ZeroRateLoss

open Real Finset Filter Topology
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual

/-!
# Components of the two-constraint coding argument

These results include a vertex argument, conditional perturbation bounds,
a finite dual bound, and a boundary lower bound given a remainder estimate.
They do not establish the required uniform asymptotic remainders.
-/

variable {α : Type*} [Fintype α]

/-! ### Part 1: Prefix-Trie Contraction Perturbation Bound -/

/-- Whenever a codeword is shortened (`l' < l`), its dyadic mass at least doubles, so
`mass(some l') + mass(some l) ≤ 3 * (mass(some l') - mass(some l))`. -/
theorem shortened_mass_bound {l' l : ℕ} (h : l' < l) :
    mass (some l') + mass (some l) ≤ 3 * (mass (some l') - mass (some l)) := by
  have h1 : 2 * mass (some l) ≤ mass (some l') := by
    have hm := dyadic_multiple (show l' ≤ l by omega)
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (l - l') := by
      have : 1 ≤ l - l' := by omega
      have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (l - l') := Nat.pow_le_pow_right (by decide) this
      exact_mod_cast h2
    have hpos : 0 ≤ mass (some l) := by unfold mass; positivity
    rw [hm]
    nlinarith
  linarith

/-- General prefix-trie contraction functional perturbation bound:
if `ℓ'` is obtained from `ℓ` by shortening some codewords (`ℓ' x < ℓ x`, keeping unused
words unused or assigning them mass) to close a Kraft deficit `ΔK = ∑ mass(ℓ') - ∑ mass(ℓ)`,
and every word either stays unchanged or at least doubles its mass, then any functional
`f x` bounded by `|f x| ≤ M_f` shifts in expectation by at most `3 * M_f * ΔK`. -/
theorem trie_contraction_perturbation
    (q q' : α → ℝ) (f f' : α → ℝ) {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hq : ∀ x, 0 ≤ q x) (hq' : ∀ x, 0 ≤ q' x)
    (hstep : ∀ x, (q' x = q x ∧ f' x = f x) ∨ (2 * q x ≤ q' x ∧ |f x| ≤ Mf ∧ |f' x| ≤ Mf)) :
    |∑ x, q' x * f' x - ∑ x, q x * f x| ≤ 3 * Mf * (∑ x, q' x - ∑ x, q x) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rcases hstep x with ⟨hqeq, hfeq⟩ | ⟨h2, hf, hf'⟩
  · rw [hqeq, hfeq, sub_self, abs_zero, sub_self, mul_zero]
  · have hq0 := hq x
    have hq'0 := hq' x
    have h1 : |q' x * f' x - q x * f x| ≤ q' x * |f' x| + q x * |f x| := by
      calc |q' x * f' x - q x * f x|
          ≤ |q' x * f' x| + |q x * f x| := abs_sub _ _
        _ = q' x * |f' x| + q x * |f x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hq'0, abs_of_nonneg hq0]
    have h2' : q' x * |f' x| + q x * |f x| ≤ (q' x + q x) * Mf := by
      nlinarith
    have h3 : q' x + q x ≤ 3 * (q' x - q x) := by linarith
    nlinarith

/-! ### Part 2: 2-Constraint LP Extreme-Point Rounding -/

/-- Dimension-counting step for 2-constraint LP extreme points:
if a finite subset `S ⊆ α` has cardinality `|S| ≥ 3`, then there exists a nonzero vector
`v : α → ℝ` supported on `S` (`∀ x ∉ S, v x = 0`) that is orthogonal to any two given
vectors `a, b : α → ℝ` (`∑ x, a x * v x = 0 ∧ ∑ x, b x * v x = 0`). -/
theorem exists_kernel_of_three_free (S : Finset α) (hS : 3 ≤ S.card) (a b : α → ℝ) :
    ∃ v : α → ℝ, (∃ x ∈ S, v x ≠ 0) ∧ (∀ x, x ∉ S → v x = 0) ∧
      (∑ x, a x * v x = 0) ∧ (∑ x, b x * v x = 0) := by
  classical
  -- Pick 3 distinct elements `x1, x2, x3 ∈ S` directly using `Finset.card ≥ 3`.
  have hS1 : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨x1, hx1⟩ := hS1
  have hS2 : (S.erase x1).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx1]; omega)
  obtain ⟨x2, hx2'⟩ := hS2
  have hx21 : x2 ≠ x1 := (mem_erase.mp hx2').1
  have hx2 : x2 ∈ S := (mem_erase.mp hx2').2
  have hS3 : ((S.erase x1).erase x2).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hx2', card_erase_of_mem hx1]; omega)
  obtain ⟨x3, hx3'⟩ := hS3
  have hx32 : x3 ≠ x2 := (mem_erase.mp hx3').1
  have hx31 : x3 ≠ x1 := (mem_erase.mp (mem_erase.mp hx3').2).1
  have hx3 : x3 ∈ S := (mem_erase.mp (mem_erase.mp hx3').2).2
  -- Explicit cross-product kernel vector `(c1, c2, c3)` for the 2×3 matrix `[a; b]` on `{x1, x2, x3}`!
  let c1 : ℝ := a x2 * b x3 - a x3 * b x2
  let c2 : ℝ := a x3 * b x1 - a x1 * b x3
  let c3 : ℝ := a x1 * b x2 - a x2 * b x1
  by_cases hc : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
  · -- All 2×2 minors vanish, so rows `(a x1, a x2, a x3)` and `(b x1, b x2, b x3)` are proportional!
    by_cases ha : a x1 = 0 ∧ a x2 = 0
    · -- Both `a x1 = 0` and `a x2 = 0`: solve just `b x1 * u1 + b x2 * u2 = 0`!
      by_cases hb : b x1 = 0 ∧ b x2 = 0
      · -- Take `v = δ_{x1}`
        refine ⟨fun x => if x = x1 then 1 else 0, ⟨x1, hx1, by simp⟩,
          fun x hx => by simp [show x ≠ x1 by rintro rfl; exact hx hx1], ?_, ?_⟩
        · simp [ha.1]
        · simp [hb.1]
      · -- Take `v(x1) = b x2, v(x2) = -b x1`
        let v : α → ℝ := fun x => if x = x1 then b x2 else if x = x2 then -b x1 else 0
        refine ⟨v, ?_, ?_, ?_, ?_⟩
        · by_cases hb2 : b x2 = 0
          · have hb1 : b x1 ≠ 0 := fun h => hb ⟨h, hb2⟩
            exact ⟨x2, hx2, by simp [v, hx21, hb1]⟩
          · exact ⟨x1, hx1, by simp [v, hb2]⟩
        · intro x hx
          have h1 : x ≠ x1 := fun h => hx (h ▸ hx1)
          have h2 : x ≠ x2 := fun h => hx (h ▸ hx2)
          simp [v, h1, h2]
        · have hsum : ∑ x, a x * v x = a x1 * v x1 + a x2 * v x2 := by
            rw [← add_sum_erase _ _ (mem_univ x1),
                ← add_sum_erase _ _ (mem_erase.mpr ⟨hx21, mem_univ x2⟩)]
            have hz : ∑ x ∈ (univ.erase x1).erase x2, a x * v x = 0 :=
              sum_eq_zero fun x hx => by
                have h1 : x ≠ x2 := (mem_erase.mp hx).1
                have h2 : x ≠ x1 := (mem_erase.mp (mem_erase.mp hx).2).1
                simp [v, h1, h2]
            rw [hz, add_zero]
          rw [hsum, ha.1, ha.2]; ring
        · have hsum : ∑ x, b x * v x = b x1 * v x1 + b x2 * v x2 := by
            rw [← add_sum_erase _ _ (mem_univ x1),
                ← add_sum_erase _ _ (mem_erase.mpr ⟨hx21, mem_univ x2⟩)]
            have hz : ∑ x ∈ (univ.erase x1).erase x2, b x * v x = 0 :=
              sum_eq_zero fun x hx => by
                have h1 : x ≠ x2 := (mem_erase.mp hx).1
                have h2 : x ≠ x1 := (mem_erase.mp (mem_erase.mp hx).2).1
                simp [v, h1, h2]
            rw [hz, add_zero]
          rw [hsum]; simp only [v, ite_true, hx21, ite_false]; ring
    · -- At least one of `a x1, a x2` is nonzero: take `v(x1) = a x2, v(x2) = -a x1`!
      -- Since `c3 = a x1 * b x2 - a x2 * b x1 = 0`, `b x1 * a x2 - b x2 * a x1 = 0` automatically!
      let v : α → ℝ := fun x => if x = x1 then a x2 else if x = x2 then -a x1 else 0
      refine ⟨v, ?_, ?_, ?_, ?_⟩
      · by_cases ha2 : a x2 = 0
        · have ha1 : a x1 ≠ 0 := fun h => ha ⟨h, ha2⟩
          exact ⟨x2, hx2, by simp [v, hx21, ha1]⟩
        · exact ⟨x1, hx1, by simp [v, ha2]⟩
      · intro x hx
        have h1 : x ≠ x1 := fun h => hx (h ▸ hx1)
        have h2 : x ≠ x2 := fun h => hx (h ▸ hx2)
        simp [v, h1, h2]
      · have hsum : ∑ x, a x * v x = a x1 * v x1 + a x2 * v x2 := by
          rw [← add_sum_erase _ _ (mem_univ x1),
              ← add_sum_erase _ _ (mem_erase.mpr ⟨hx21, mem_univ x2⟩)]
          have hz : ∑ x ∈ (univ.erase x1).erase x2, a x * v x = 0 :=
            sum_eq_zero fun x hx => by
              have h1 : x ≠ x2 := (mem_erase.mp hx).1
              have h2 : x ≠ x1 := (mem_erase.mp (mem_erase.mp hx).2).1
              simp [v, h1, h2]
          rw [hz, add_zero]
        rw [hsum]; simp only [v, ite_true, hx21, ite_false]; ring
      · have hsum : ∑ x, b x * v x = b x1 * v x1 + b x2 * v x2 := by
          rw [← add_sum_erase _ _ (mem_univ x1),
              ← add_sum_erase _ _ (mem_erase.mpr ⟨hx21, mem_univ x2⟩)]
          have hz : ∑ x ∈ (univ.erase x1).erase x2, b x * v x = 0 :=
            sum_eq_zero fun x hx => by
              have h1 : x ≠ x2 := (mem_erase.mp hx).1
              have h2 : x ≠ x1 := (mem_erase.mp (mem_erase.mp hx).2).1
              simp [v, h1, h2]
          rw [hz, add_zero]
        rw [hsum]; simp only [v, ite_true, hx21, ite_false]
        linarith [hc.2.2]
  · -- At least one of `c1, c2, c3` is nonzero!
    let v : α → ℝ := fun x =>
      if x = x1 then c1 else if x = x2 then c2 else if x = x3 then c3 else 0
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · by_cases h1 : c1 ≠ 0
      · exact ⟨x1, hx1, by simp [v, h1]⟩
      · by_cases h2 : c2 ≠ 0
        · exact ⟨x2, hx2, by simp [v, hx21, h2]⟩
        · have h3 : c3 ≠ 0 := by push Not at h1 h2; intro h3; exact hc ⟨h1, h2, h3⟩
          exact ⟨x3, hx3, by simp [v, hx31, hx32, h3]⟩
    · intro x hx
      have h1 : x ≠ x1 := fun h => hx (h ▸ hx1)
      have h2 : x ≠ x2 := fun h => hx (h ▸ hx2)
      have h3 : x ≠ x3 := fun h => hx (h ▸ hx3)
      simp [v, h1, h2, h3]
    · have hsum : ∑ x, a x * v x = a x1 * c1 + a x2 * c2 + a x3 * c3 := by
        rw [← add_sum_erase _ _ (mem_univ x1),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨hx21, mem_univ x2⟩),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨hx32, mem_erase.mpr ⟨hx31, mem_univ x3⟩⟩)]
        have hz : ∑ x ∈ ((univ.erase x1).erase x2).erase x3, a x * v x = 0 :=
          sum_eq_zero fun x hx => by
            have h3 : x ≠ x3 := (mem_erase.mp hx).1
            have h2 : x ≠ x2 := (mem_erase.mp (mem_erase.mp hx).2).1
            have h1 : x ≠ x1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1
            simp [v, h1, h2, h3]
        rw [hz, add_zero]
        simp only [v, ite_true, hx21, hx31, hx32, ite_false]
        ring
      rw [hsum]; unfold c1 c2 c3; ring
    · have hsum : ∑ x, b x * v x = b x1 * c1 + b x2 * c2 + b x3 * c3 := by
        rw [← add_sum_erase _ _ (mem_univ x1),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨hx21, mem_univ x2⟩),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨hx32, mem_erase.mpr ⟨hx31, mem_univ x3⟩⟩)]
        have hz : ∑ x ∈ ((univ.erase x1).erase x2).erase x3, b x * v x = 0 :=
          sum_eq_zero fun x hx => by
            have h3 : x ≠ x3 := (mem_erase.mp hx).1
            have h2 : x ≠ x2 := (mem_erase.mp (mem_erase.mp hx).2).1
            have h1 : x ≠ x1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1
            simp [v, h1, h2, h3]
        rw [hz, add_zero]
        simp only [v, ite_true, hx21, hx31, hx32, ite_false]
        ring
      rw [hsum]; unfold c1 c2 c3; ring

/-- Exact 2-constraint LP vertex reduction: given any feasible `w : α → [0, 1]` satisfying
two linear equalities `∑ a x * w x = b1` and `∑ b x * w x = b2`, there exists a feasible
`w* : α → [0, 1]` with objective `∑ c x * w* x ≤ ∑ c x * w x` and **at most 2 fractional
coordinates** (`(univ.filter fun x => 0 < w* x ∧ w* x < 1).card ≤ 2`). -/
theorem lp_two_constraint_vertex (a b c : α → ℝ) (b1 b2 : ℝ)
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (h1 : ∑ x, a x * w x = b1) (h2 : ∑ x, b x * w x = b2) :
    ∃ wStar : α → ℝ, (∀ x, 0 ≤ wStar x ∧ wStar x ≤ 1) ∧
      (∑ x, a x * wStar x = b1) ∧ (∑ x, b x * wStar x = b2) ∧
      (∑ x, c x * wStar x ≤ ∑ x, c x * w x) ∧
      (univ.filter fun x => 0 < wStar x ∧ wStar x < 1).card ≤ 2 := by
  classical
  -- Strong induction on the number of fractional coordinates `k = |{x | 0 < w x < 1}|`.
  suffices ∀ k : ℕ, ∀ w : α → ℝ,
      (univ.filter fun x => 0 < w x ∧ w x < 1).card = k →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (∑ x, a x * w x = b1) → (∑ x, b x * w x = b2) →
      ∃ wStar : α → ℝ, (∀ x, 0 ≤ wStar x ∧ wStar x ≤ 1) ∧
        (∑ x, a x * wStar x = b1) ∧ (∑ x, b x * wStar x = b2) ∧
        (∑ x, c x * wStar x ≤ ∑ x, c x * w x) ∧
        (univ.filter fun x => 0 < wStar x ∧ wStar x < 1).card ≤ 2 by
    exact this _ w rfl hw h1 h2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hk hw h1 h2
    by_cases hle : k ≤ 2
    · exact ⟨w, hw, h1, h2, le_rfl, hk ▸ hle⟩
    let S := univ.filter fun x => 0 < w x ∧ w x < 1
    have hS3 : 3 ≤ S.card := by
      have : S.card = k := hk
      omega
    obtain ⟨v0, ⟨x0, hx0S, hv0ne⟩, hv0supp, ha0, hb0⟩ := exists_kernel_of_three_free S hS3 a b
    -- Orient `v` so that `∑ c x * v x ≤ 0`.
    let v : α → ℝ := if ∑ x, c x * v0 x ≤ 0 then v0 else fun x => -v0 x
    have hv_obj : ∑ x, c x * v x ≤ 0 := by
      unfold v
      split_ifs with hc0
      · exact hc0
      · simp only [mul_neg, sum_neg_distrib]; linarith
    have hv_a : ∑ x, a x * v x = 0 := by
      unfold v; split_ifs
      · exact ha0
      · simp only [mul_neg, sum_neg_distrib, ha0, neg_zero]
    have hv_b : ∑ x, b x * v x = 0 := by
      unfold v; split_ifs
      · exact hb0
      · simp only [mul_neg, sum_neg_distrib, hb0, neg_zero]
    have hv_supp : ∀ x, x ∉ S → v x = 0 := by
      intro x hx; unfold v; split_ifs
      · exact hv0supp x hx
      · simp [hv0supp x hx]
    have hv_ne : ∃ x ∈ S, v x ≠ 0 := by
      refine ⟨x0, hx0S, ?_⟩
      unfold v; split_ifs
      · exact hv0ne
      · exact neg_ne_zero.mpr hv0ne
    -- Compute maximum step `t > 0` keeping `w + t • v ∈ [0, 1]^α`.
    let step (x : α) : ℝ :=
      if v x > 0 then (1 - w x) / v x
      else if v x < 0 then w x / (-v x)
      else 0
    let Mset := S.filter fun x => v x ≠ 0
    have hMne : Mset.Nonempty := by
      obtain ⟨x, hxS, hxv⟩ := hv_ne
      exact ⟨x, mem_filter.mpr ⟨hxS, hxv⟩⟩
    obtain ⟨xMin, hxMinM, hmin⟩ := Mset.exists_min_image step hMne
    let t := step xMin
    have ht_pos : 0 < t := by
      have hxMinS : xMin ∈ S := (mem_filter.mp hxMinM).1
      have hxMin_frac : 0 < w xMin ∧ w xMin < 1 := (mem_filter.mp hxMinS).2
      have hne : v xMin ≠ 0 := (mem_filter.mp hxMinM).2
      unfold t step
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
        exact div_pos hxMin_frac.1 (by linarith)
      · rw [ite_eq_left hgt]
        exact div_pos (by linarith) hgt
    let w' : α → ℝ := fun x => w x + t * v x
    have hw' : ∀ x, 0 ≤ w' x ∧ w' x ≤ 1 := by
      intro x
      by_cases hvx : v x = 0
      · simp [w', hvx, hw x]
      · have hxS : x ∈ S := by
          by_contra hxn; exact hvx (hv_supp x hxn)
        have hxM : x ∈ Mset := mem_filter.mpr ⟨hxS, hvx⟩
        have htle : t ≤ step x := hmin x hxM
        have hxfrac := (mem_filter.mp hxS).2
        unfold w'
        rcases lt_or_gt_of_ne hvx with hlt | hgt
        · have hst : step x = w x / (-v x) := by
            unfold step; rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
          rw [hst] at htle
          have hmul : t * (-v x) ≤ w x := (le_div_iff₀ (by linarith)).mp htle
          constructor
          · linarith
          · have : t * v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hlt.le
            linarith [hxfrac.2]
        · have hst : step x = (1 - w x) / v x := by unfold step; rw [ite_eq_left hgt]
          rw [hst] at htle
          have hmul : t * v x ≤ 1 - w x := (le_div_iff₀ hgt).mp htle
          constructor
          · have : 0 ≤ t * v x := mul_nonneg ht_pos.le hgt.le
            linarith [hxfrac.1]
          · linarith
    have hhit : w' xMin = 0 ∨ w' xMin = 1 := by
      have hne : v xMin ≠ 0 := (mem_filter.mp hxMinM).2
      unfold w' t step
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
        have hneg : -v xMin ≠ 0 := by linarith
        field_simp [hneg]; ring
      · right
        rw [ite_eq_left hgt]
        field_simp [hgt.ne']; ring
    let S' := univ.filter fun x => 0 < w' x ∧ w' x < 1
    have hsub : S' ⊂ S := by
      rw [ssubset_iff_of_subset]
      · refine ⟨xMin, (mem_filter.mp hxMinM).1, ?_⟩
        simp only [S', mem_filter, mem_univ, true_and]
        rintro ⟨hpos, hlt⟩
        rcases hhit with h0 | h1 <;> linarith
      · intro x hx
        simp only [S', S, mem_filter, mem_univ, true_and] at hx ⊢
        by_contra hnot
        have hv0 : v x = 0 := hv_supp x (by simp [S, hnot])
        have : w' x = w x := by simp [w', hv0]
        rw [this] at hx
        exact hnot hx
    have hcard_lt : S'.card < k := by rw [← hk]; exact card_lt_card hsub
    have h1' : ∑ x, a x * w' x = b1 := by
      simp_rw [w', mul_add, sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc, ← mul_sum,
        hv_a, mul_zero, add_zero, h1]
    have h2' : ∑ x, b x * w' x = b2 := by
      simp_rw [w', mul_add, sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc, ← mul_sum,
        hv_b, mul_zero, add_zero, h2]
    have hc' : ∑ x, c x * w' x ≤ ∑ x, c x * w x := by
      simp_rw [w', mul_add, sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc, ← mul_sum]
      have : t * ∑ x, c x * v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hv_obj
      linarith
    obtain ⟨wStar, hwStar, h1Star, h2Star, hcStar, hcardStar⟩ := ih S'.card hcard_lt w' rfl hw' h1' h2'
    exact ⟨wStar, hwStar, h1Star, h2Star, hcStar.trans hc', hcardStar⟩

/-! ### Part 3: Exact Finite-`n` Two-Multiplier Lagrangian Dual (Theorem 7(b)) -/

/-- Exact v2f rate-loss identity: for any one-to-one v2f distribution `Q` (`Q x = 2^(-ℓ x)`
on used words, `∑ Q x = 1`),
`D(Q ‖ P) = E_Q[S] - E_Q[ℓ]`, so `R_loss = H - E_Q[ℓ]/n = (D(Q ‖ P) - (E_Q[S] - n H)) / n`. -/
theorem v2f_kl_length_identity {P : α → ℝ} (hp : ∀ x, 0 < P x)
    (l : α → Option ℕ) :
    divergence (mass ∘ l) P =
      ∑ x, mass (l x) * (-logb 2 (P x)) - ∑ x, mass (l x) * (l x).elim 0 (fun k => (k : ℝ)) := by
  rw [divergence, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  cases h : l x with
  | none => simp [Function.comp_apply, h, mass]
  | some k =>
    simp only [Function.comp_apply, h, Option.elim_some, mass]
    rw [logb_div (by positivity) (hp x).ne', logb_rpow (by norm_num) (by norm_num)]
    ring

/-- Finite-`n` two-multiplier Lagrangian dual (Eq. (20) of the paper):
for any one-to-one v2f length assignment `l` with `∑ mass(l x) = 1` and
`|E_Q[ℓ] - nH| ≤ tol`, and any multipliers `(lam, ν)` and pointwise lower bound `gmin x`
satisfying `P x * gmin x ≤ mass(l x) * ((1 + ν) * logb 2 (mass(l x) / P x) - lam - ν * (S x - nH))`,
we have `D(Q ‖ P) ≥ lam + ∑ x, P x * gmin x - |ν| * tol`. -/
theorem two_multiplier_dual {P : α → ℝ} (hp : ∀ x, 0 < P x)
    (l : α → Option ℕ) (hk : ∑ x, mass (l x) = 1)
    (nH tol : ℝ) (hbal : |∑ x, mass (l x) * (l x).elim 0 (fun k => (k : ℝ)) - nH| ≤ tol)
    (lam ν : ℝ) (gmin : α → ℝ)
    (hpt : ∀ x, P x * gmin x ≤
      mass (l x) * ((1 + ν) * logb 2 (mass (l x) / P x) - lam - ν * (-logb 2 (P x) - nH))) :
    lam + ∑ x, P x * gmin x - |ν| * tol ≤ divergence (mass ∘ l) P := by
  have hsum := sum_le_sum (s := univ) fun x _ => hpt x
  have hident := v2f_kl_length_identity hp l
  -- Expand the RHS of `hsum`:
  have hrhs : ∑ x, mass (l x) * ((1 + ν) * logb 2 (mass (l x) / P x) - lam - ν * (-logb 2 (P x) - nH)) =
      divergence (mass ∘ l) P - lam -
        ν * (∑ x, mass (l x) * (l x).elim 0 (fun k => (k : ℝ)) - nH) := by
    have h1 : ∑ x, mass (l x) * ((1 + ν) * logb 2 (mass (l x) / P x) - lam - ν * (-logb 2 (P x) - nH)) =
        (1 + ν) * divergence (mass ∘ l) P - lam * (∑ x, mass (l x)) -
          ν * (∑ x, mass (l x) * (-logb 2 (P x)) - nH * (∑ x, mass (l x))) := by
      unfold divergence
      simp only [Function.comp_apply, mul_sub, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => by ring
    rw [h1, hk, mul_one, mul_one, hident]
    ring
  rw [hrhs] at hsum
  have hν : -(ν * (∑ x, mass (l x) * (l x).elim 0 (fun k => (k : ℝ)) - nH)) ≤ |ν| * tol := by
    calc -(ν * (∑ x, mass (l x) * (l x).elim 0 (fun k => (k : ℝ)) - nH))
        ≤ |ν * (∑ x, mass (l x) * (l x).elim 0 (fun k => (k : ℝ)) - nH)| := neg_le_abs _
      _ = |ν| * |∑ x, mass (l x) * (l x).elim 0 (fun k => (k : ℝ)) - nH| := abs_mul _ _
      _ ≤ |ν| * tol := mul_le_mul_of_nonneg_left hbal (abs_nonneg ν)
  linarith

/-! ### Part 4: Mirror-Symmetric Shell Balancing for Parallel V2F (Theorem 7(c)) -/

/-- Mirror-symmetric shell lengths `L(m_0 + j) = L(m_0 - j)` induce zero expected shell
offset `∑_{j = -R}^R j * 2^(-L(j)) = 0`, giving `|E[S] - n H| = O(1)` and `R_loss = O(1/n)`. -/
theorem symmetric_shell_zero_drift (R : ℕ) (p : ℤ → ℝ) (hsym : ∀ j : ℤ, p (-j) = p j) :
    ∑ j ∈ Icc (-(R : ℤ)) (R : ℤ), (j : ℝ) * p j = 0 := by
  have hbij : ∑ j ∈ Icc (-(R : ℤ)) (R : ℤ), (j : ℝ) * p j =
      ∑ j ∈ Icc (-(R : ℤ)) (R : ℤ), ((-j : ℤ) : ℝ) * p (-j) := by
    refine Finset.sum_nbij (fun j : ℤ => -j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; constructor <;> omega
    · intro j1 _ j2 _ h; exact neg_inj.mp h
    · intro j hj
      refine ⟨-j, ?_, neg_neg j⟩
      have h' := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by linarith, by linarith⟩
    · intro j _; rw [neg_neg]
  have hneg : ∑ j ∈ Icc (-(R : ℤ)) (R : ℤ), ((-j : ℤ) : ℝ) * p (-j) =
      -(∑ j ∈ Icc (-(R : ℤ)) (R : ℤ), (j : ℝ) * p j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hsym j, Int.cast_neg]; ring
  linarith

/-- Total perturbation budget for 2-constraint LP vertex rounding followed by prefix-trie
contraction (Theorem 7(a,b)): rounding at most 2 fractional coordinates with step size
`≤ 2 * p_max^n` creates Kraft deficit `ΔK ≤ 4 * p_max^n`, shifting any `M_f`-bounded
functional by at most `4 * M_f * p_max^n` in rounding plus `3 * M_f * (4 * p_max^n)` in
contraction, for a total shift `≤ 16 * M_f * p_max^n`. -/
theorem lp_rounding_total_perturbation {Mf pmax_n ΔK : ℝ}
    (hMf : 0 ≤ Mf) (hΔK : ΔK ≤ 4 * pmax_n)
    {val_frac val_round val_contract : ℝ}
    (hround : |val_round - val_frac| ≤ 4 * Mf * pmax_n)
    (hcontract : |val_contract - val_round| ≤ 3 * Mf * ΔK) :
    |val_contract - val_frac| ≤ 16 * Mf * pmax_n := by
  have htri : |val_contract - val_frac| ≤ |val_contract - val_round| + |val_round - val_frac| := by
    have : val_contract - val_frac = (val_contract - val_round) + (val_round - val_frac) := by ring
    rw [this]; exact abs_add_le _ _
  have h1 : 3 * Mf * ΔK ≤ 12 * Mf * pmax_n := by nlinarith
  linarith

/-- Exact Theorem 7(b) boundary-law cancellation assembly:
combining the centered dual baseline `(1 + ν) D - (1 - 2^(-δ)) / (2 q)` (`Dual.centered`)
with `ν = 1 / (2 q √(V n ln n))`, `1 - 2^(-δ) ≤ (ln 2) δ ≤ C_δ / (√n (ln n)^(3/2))`,
and moderate-deviation switching remainder `≤ C_tail / (√n (ln n)^(3/2))` yields the
exact lower bound `D_zrl - D ≥ (D / (2 q √(V n ln n))) * (1 - C / ln n)`. -/
theorem boundary_dual_asymptotic {D V q n δ rem C_δ C_tail : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hq : 2 ≤ q) (hn : 0 < n) (hlogn : 1 < log n)
    (_hδ0 : 0 ≤ δ) (hδ : δ ≤ C_δ / (√n * (log n) ^ (3 / 2 : ℝ)))
    (hrem : rem ≤ C_tail / (√n * (log n) ^ (3 / 2 : ℝ)))
    {D_zrl : ℝ}
    (hdual : (1 + 1 / (2 * q * √(V * n * log n))) * D - (1 - (2 : ℝ) ^ (-δ)) / (2 * q) - rem ≤ D_zrl) :
    D_zrl - D ≥ D / (2 * q * √(V * n * log n)) *
      (1 - (log 2 * C_δ + 2 * q * C_tail) * √V / (D * log n)) := by
  have h1m : 1 - (2 : ℝ) ^ (-δ) ≤ log 2 * δ := by
    have h2 : (2 : ℝ) ^ (-δ) = exp (-(log 2 * δ)) := by
      rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [h2]
    linarith [add_one_le_exp (-(log 2 * δ))]
  have hsq : √(V * n * log n) = √V * √n * √(log n) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hpow : (log n) ^ (3 / 2 : ℝ) = log n * √(log n) := by
    rw [Real.sqrt_eq_rpow, ← rpow_one_add' (by positivity) (by norm_num)]
    norm_num
  have hden1 : 0 < √V := by positivity
  have hden2 : 0 < √n := by positivity
  have hden3 : 0 < √(log n) := by positivity
  have hden4 : 0 < log n := by linarith
  have hq0 : 0 < q := by linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hterm1 : (1 - (2 : ℝ) ^ (-δ)) / (2 * q) ≤
      log 2 * C_δ / (2 * q * √n * log n * √(log n)) := by
    calc (1 - (2 : ℝ) ^ (-δ)) / (2 * q)
        ≤ (log 2 * δ) / (2 * q) := div_le_div_of_nonneg_right h1m (by positivity)
      _ ≤ (log 2 * (C_δ / (√n * (log n) ^ (3 / 2 : ℝ)))) / (2 * q) := by
            gcongr
      _ = log 2 * C_δ / (2 * q * √n * log n * √(log n)) := by
            rw [hpow]; field_simp
  have hterm2 : rem ≤ 2 * q * C_tail / (2 * q * √n * log n * √(log n)) := by
    calc rem ≤ C_tail / (√n * (log n) ^ (3 / 2 : ℝ)) := hrem
      _ = 2 * q * C_tail / (2 * q * √n * log n * √(log n)) := by
            rw [hpow]; field_simp
  have hcomb : D / (2 * q * √(V * n * log n)) *
      (1 - (log 2 * C_δ + 2 * q * C_tail) * √V / (D * log n)) =
      D / (2 * q * √(V * n * log n)) -
      (log 2 * C_δ + 2 * q * C_tail) / (2 * q * √n * log n * √(log n)) := by
    rw [hsq]; field_simp
  rw [hcomb]
  have hsplit : (log 2 * C_δ + 2 * q * C_tail) / (2 * q * √n * log n * √(log n)) =
      log 2 * C_δ / (2 * q * √n * log n * √(log n)) +
      2 * q * C_tail / (2 * q * √n * log n * √(log n)) := by ring
  have hD_expand : (1 + 1 / (2 * q * √(V * n * log n))) * D =
      D + D / (2 * q * √(V * n * log n)) := by ring
  linarith

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.ZeroRateLoss
end
