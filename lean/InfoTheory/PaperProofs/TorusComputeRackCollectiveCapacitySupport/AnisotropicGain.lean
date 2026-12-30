import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.RingAllToAll
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Corollary 1: Exact Anisotropic Concurrency Gain

Formalizes Corollary 1 (`cor:aniso`) of *Rate Regions of Concurrent Collective Communication
on Torus Networks*: for concurrent global All-Reduce and global uniform All-to-All on the
anisotropic `d`-dimensional torus `m^{⊗(d-1)} × (κ m)` (`m ≥ 3`, `d ≥ 2`, `κ ≥ 1`):
1. In the `κ → ∞` limit, the normalized rate region is defined by the constraints
   `(d / (j m^{d-j})) r_AR + (1 / j) r_A2A ≤ 1` (`1 ≤ j ≤ d`).
2. The maximum normalized sum-utilization `r_AR + r_A2A` is
   `((2d - 1) m^{d-1} - d²) / (d (m^{d-1} - 1))`,
   uniquely attained at `(r_AR*, r_A2A*) = ((d-1) m^{d-1} / (d(m^{d-1}-1)), (m^{d-1}-d)/(m^{d-1}-1))`,
   the intersection of `j = 1` (`J = {d}`) and `j = d` (`J = [d]`).
3. Every intermediate constraint `2 ≤ j ≤ d - 1` is strictly slack at `(r_AR*, r_A2A*)`.
4. As `m → ∞`, the maximum normalized sum-utilization converges to `2 - 1/d`.
5. The finite-`κ` maximum normalized sum-utilization converges to `r_AR* + r_A2A*` as `κ → ∞`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-- Limiting (`κ → ∞`) normalized constraint coefficient for cardinality `j ∈ {1, ..., d}`. -/
noncomputable def anisoFacetLHS (m d j : ℕ) (rAR rA2A : ℝ) : ℝ :=
  (d : ℝ) / ((j : ℝ) * (m : ℝ) ^ (d - j)) * rAR + (1 / (j : ℝ)) * rA2A

/-- Limiting (`κ → ∞`) normalized feasible region of `(r_AR, r_A2A)` (eq. (13)). -/
def AnisoLimitRegion (m d : ℕ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ j ∈ Finset.Icc 1 d, anisoFacetLHS m d j p.1 p.2 ≤ 1 }

/-- Optimal normalized All-Reduce rate `r_AR*` (eq. (12)). -/
noncomputable def anisoOptAR (m d : ℕ) : ℝ :=
  ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) / ((d : ℝ) * ((m : ℝ) ^ (d - 1) - 1))

/-- Optimal normalized All-to-All rate `r_A2A*` (eq. (12)). -/
noncomputable def anisoOptA2A (m d : ℕ) : ℝ :=
  ((m : ℝ) ^ (d - 1) - (d : ℝ)) / ((m : ℝ) ^ (d - 1) - 1)

/-- Maximum normalized sum-utilization `r_AR* + r_A2A*` (eq. (11)). -/
noncomputable def anisoMaxGain (m d : ℕ) : ℝ :=
  ((2 * (d : ℝ) - 1) * (m : ℝ) ^ (d - 1) - (d : ℝ) ^ 2) / ((d : ℝ) * ((m : ℝ) ^ (d - 1) - 1))

private lemma m_pow_gt_d {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    (d : ℝ) < (m : ℝ) ^ (d - 1) := by
  have hnat : d < m ^ (d - 1) := by
    induction d, hd using Nat.le_induction with
    | base => simp; omega
    | succ k hk ih =>
      have h1 : k + 1 - 1 = k := by omega
      have h2 : k = (k - 1) + 1 := by omega
      rw [h1, h2, pow_succ]
      have h3 : 3 ≤ m := hm
      nlinarith
  exact_mod_cast hnat

private lemma m_pow_sub_one_pos {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    0 < (m : ℝ) ^ (d - 1) - 1 := by
  have h := m_pow_gt_d hm hd
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

lemma anisoOpt_sum_eq {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    anisoOptAR m d + anisoOptA2A m d = anisoMaxGain m d := by
  unfold anisoOptAR anisoOptA2A anisoMaxGain
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hden : (m : ℝ) ^ (d - 1) - 1 ≠ 0 := ne_of_gt (m_pow_sub_one_pos hm hd)
  field_simp
  ring

lemma anisoOpt_nonneg {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    0 ≤ anisoOptAR m d ∧ 0 ≤ anisoOptA2A m d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hden : 0 < (m : ℝ) ^ (d - 1) - 1 := m_pow_sub_one_pos hm hd
  have hgt : (d : ℝ) < (m : ℝ) ^ (d - 1) := m_pow_gt_d hm hd
  refine ⟨?_, ?_⟩
  · unfold anisoOptAR
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg hd_pos.le hden.le)
  · unfold anisoOptA2A
    exact div_nonneg (by linarith) hden.le

/-- Algebraic strict convexity inequality: for `m ≥ 3` and `2 ≤ j ≤ d - 1`,
    `(d - 1) m^{j-1} < (j - 1) m^{d-1} + (d - j)`. -/
private lemma pow_strict_convex_int {m d j : ℕ} (hm : 3 ≤ m) (hj2 : 2 ≤ j) (hjd : j ≤ d - 1) :
    ((d : ℝ) - 1) * (m : ℝ) ^ (j - 1) < ((j : ℝ) - 1) * (m : ℝ) ^ (d - 1) + ((d : ℝ) - (j : ℝ)) := by
  -- Equivalent to `(d - j) * (m^{j-1} - 1) < (j - 1) * (m^{d-1} - m^{j-1})`.
  -- Since `m - 1 > 0`, use geometric sums:
  -- `(m^{j-1} - 1) = (m - 1) ∑_{i < j - 1} m^i < (m - 1) * (j - 1) * m^{j-1}` (strictly, as `1 < m^{j-1}`),
  -- while `m^{d-1} - m^{j-1} = (m - 1) ∑_{i=j-1}^{d-2} m^i ≥ (m - 1) * (d - j) * m^{j-1}`.
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  have h1 : (m : ℝ) ^ (j - 1) - 1 < ((j : ℝ) - 1) * ((m : ℝ) - 1) * (m : ℝ) ^ (j - 1) := by
    have hgeom : (m : ℝ) ^ (j - 1) - 1 = ((m : ℝ) - 1) * ∑ i ∈ Finset.range (j - 1), (m : ℝ) ^ i := by
      have := geom_sum_mul (m : ℝ) (j - 1)
      linarith
    rw [hgeom]
    have hsum_lt : ∑ i ∈ Finset.range (j - 1), (m : ℝ) ^ i <
        ∑ _i ∈ Finset.range (j - 1), (m : ℝ) ^ (j - 1) := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro i hi
        exact pow_le_pow_right₀ hm_ge1 (le_of_lt (Finset.mem_range.mp hi))
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        exact pow_lt_pow_right₀ (by linarith : (1 : ℝ) < (m : ℝ)) (by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ j)] at hsum_lt
    simp only [Nat.cast_one] at hsum_lt
    nlinarith
  have h2 : ((d : ℝ) - (j : ℝ)) * ((m : ℝ) - 1) * (m : ℝ) ^ (j - 1) ≤
      (m : ℝ) ^ (d - 1) - (m : ℝ) ^ (j - 1) := by
    have hpow : (m : ℝ) ^ (d - 1) - (m : ℝ) ^ (j - 1) =
        (m : ℝ) ^ (j - 1) * ((m : ℝ) ^ (d - j) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, show j - 1 + (d - j) = d - 1 by omega]
    have hgeom : (m : ℝ) ^ (d - j) - 1 = ((m : ℝ) - 1) * ∑ i ∈ Finset.range (d - j), (m : ℝ) ^ i := by
      have := geom_sum_mul (m : ℝ) (d - j)
      linarith
    rw [hpow, hgeom]
    have hsum_ge : ((d : ℝ) - (j : ℝ)) ≤ ∑ i ∈ Finset.range (d - j), (m : ℝ) ^ i := by
      have hconst : ∑ _i ∈ Finset.range (d - j), (1 : ℝ) ≤ ∑ i ∈ Finset.range (d - j), (m : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => one_le_pow₀ hm_ge1
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : j ≤ d)] at hconst
      exact hconst
    have hnonneg : 0 ≤ ((m : ℝ) - 1) * (m : ℝ) ^ (j - 1) := by positivity
    nlinarith
  have hdj_pos : (0 : ℝ) < (d : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : j < d)
    linarith
  have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    linarith
  have hA : ((d : ℝ) - (j : ℝ)) * ((m : ℝ) ^ (j - 1) - 1) <
      ((d : ℝ) - (j : ℝ)) * (((j : ℝ) - 1) * ((m : ℝ) - 1) * (m : ℝ) ^ (j - 1)) :=
    mul_lt_mul_of_pos_left h1 hdj_pos
  have hB : ((j : ℝ) - 1) * (((d : ℝ) - (j : ℝ)) * ((m : ℝ) - 1) * (m : ℝ) ^ (j - 1)) ≤
      ((j : ℝ) - 1) * ((m : ℝ) ^ (d - 1) - (m : ℝ) ^ (j - 1)) :=
    mul_le_mul_of_nonneg_left h2 hj1_pos.le
  linarith

/-- Strict slackness of every intermediate constraint `2 ≤ j ≤ d - 1` at `(r_AR*, r_A2A*)`,
    and exact equality at `j = 1` and `j = d`. -/
theorem aniso_facet_eval {m d j : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    1 - anisoFacetLHS m d j (anisoOptAR m d) (anisoOptA2A m d) =
      (((j : ℝ) - 1) * (m : ℝ) ^ (d - 1) + ((d : ℝ) - (j : ℝ)) - ((d : ℝ) - 1) * (m : ℝ) ^ (j - 1)) /
        ((j : ℝ) * ((m : ℝ) ^ (d - 1) - 1)) := by
  unfold anisoFacetLHS anisoOptAR anisoOptA2A
  have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hden_ne : (m : ℝ) ^ (d - 1) - 1 ≠ 0 := ne_of_gt (m_pow_sub_one_pos hm hd)
  have hpow_ne : (m : ℝ) ^ (d - j) ≠ 0 := pow_ne_zero _ hm_ne
  have hpow_split : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - j) * (m : ℝ) ^ (j - 1) := by
    rw [← pow_add, show d - j + (j - 1) = d - 1 by omega]
  field_simp
  rw [hpow_split]
  ring

theorem aniso_intermediate_strict_slack {m d j : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hj2 : 2 ≤ j) (hjd : j ≤ d - 1) :
    anisoFacetLHS m d j (anisoOptAR m d) (anisoOptA2A m d) < 1 := by
  have hev := aniso_facet_eval hm hd (by omega : 1 ≤ j) (by omega : j ≤ d)
  have hnum : 0 < ((j : ℝ) - 1) * (m : ℝ) ^ (d - 1) + ((d : ℝ) - (j : ℝ)) -
      ((d : ℝ) - 1) * (m : ℝ) ^ (j - 1) := by
    linarith [pow_strict_convex_int hm hj2 hjd]
  have hden : 0 < (j : ℝ) * ((m : ℝ) ^ (d - 1) - 1) :=
    mul_pos (by exact_mod_cast (by omega : 0 < j)) (m_pow_sub_one_pos hm hd)
  have hpos : 0 < 1 - anisoFacetLHS m d j (anisoOptAR m d) (anisoOptA2A m d) := by
    rw [hev]; exact div_pos hnum hden
  linarith

theorem aniso_opt_mem_region {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    (anisoOptAR m d, anisoOptA2A m d) ∈ AnisoLimitRegion m d := by
  refine ⟨(anisoOpt_nonneg hm hd).1, (anisoOpt_nonneg hm hd).2, fun j hj => ?_⟩
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hjd := (Finset.mem_Icc.mp hj).2
  by_cases h1 : j = 1
  · subst h1
    have hev := aniso_facet_eval hm hd le_rfl (by omega)
    simp at hev; linarith
  · by_cases h2 : j = d
    · rw [h2]
      have hev := aniso_facet_eval hm hd (by omega : 1 ≤ d) le_rfl
      have hzero : ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) + ((d : ℝ) - (d : ℝ)) -
          ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) = 0 := by ring
      rw [hzero, zero_div] at hev
      linarith
    · exact le_of_lt (aniso_intermediate_strict_slack hm hd (by omega) (by omega))

/-- **Corollary 1 (Unique Maximizer in the `κ → ∞` Region):**
    For all `(r_AR, r_A2A) ∈ AnisoLimitRegion m d`, `r_AR + r_A2A ≤ anisoMaxGain m d`,
    with equality iff `(r_AR, r_A2A) = (anisoOptAR m d, anisoOptA2A m d)`. -/
theorem aniso_unique_maximizer {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    {p : ℝ × ℝ} (hp : p ∈ AnisoLimitRegion m d) :
    p.1 + p.2 ≤ anisoMaxGain m d ∧
      (p.1 + p.2 = anisoMaxGain m d ↔ p = (anisoOptAR m d, anisoOptA2A m d)) := by
  have hc1 := hp.2.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hcd := hp.2.2 d (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  unfold anisoFacetLHS at hc1 hcd
  simp only [Nat.cast_one, one_mul, div_one, Nat.sub_self, pow_zero, mul_one] at hc1 hcd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden : 0 < (m : ℝ) ^ (d - 1) - 1 := m_pow_sub_one_pos hm hd
  have hgt : (d : ℝ) < (m : ℝ) ^ (d - 1) := m_pow_gt_d hm hd
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d - 1) := by positivity
  -- Positive linear combination of `j = 1` and `j = d` constraints:
  -- `c1 = (d - 1) * m^{d-1} / (d * (m^{d-1} - 1))`? No: solve
  -- `α * (d / m^{d-1}) + β * 1 = 1` and `α * 1 + β * (1 / d) = 1`:
  -- `α = (d - 1) * m^{d-1} / (d * (m^{d-1} - 1))`... wait:
  -- `α = m^{d-1} * (d - 1) / (d * (m^{d-1} - 1))`? Check:
  -- `α * (d / m^{d-1}) + β = (d - 1) / (m^{d-1} - 1) + β = 1` → `β = (m^{d-1} - d) / (m^{d-1} - 1)`.
  -- Check second: `α + β / d = ((d - 1) m^{d-1} + m^{d-1} - d) / (d (m^{d-1} - 1)) = (d m^{d-1} - d) / (d (m^{d-1} - 1)) = 1`!
  -- And `α + β = anisoOptAR m d + anisoOptA2A m d = anisoMaxGain m d`!
  let α := anisoOptAR m d
  let β := anisoOptA2A m d
  have hα_pos : 0 < α := by
    unfold α anisoOptAR
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact div_pos (mul_pos (by linarith) hpow_pos) (mul_pos hd_pos hden)
  have hβ_pos : 0 < β := by
    unfold β anisoOptA2A
    exact div_pos (by linarith) hden
  have hcoeff1 : α * ((d : ℝ) / (m : ℝ) ^ (d - 1)) + β * ((d : ℝ) / (d : ℝ)) = 1 := by
    unfold α β anisoOptAR anisoOptA2A
    have hne1 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hne2 : (m : ℝ) ^ (d - 1) ≠ 0 := ne_of_gt hpow_pos
    have hne3 : (m : ℝ) ^ (d - 1) - 1 ≠ 0 := ne_of_gt hden
    field_simp; ring
  have hcoeff2 : α * 1 + β * (1 / (d : ℝ)) = 1 := by
    unfold α β anisoOptAR anisoOptA2A
    have hne1 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hne3 : (m : ℝ) ^ (d - 1) - 1 ≠ 0 := ne_of_gt hden
    field_simp; ring
  have hsum_id : p.1 + p.2 =
      α * ((d : ℝ) / (m : ℝ) ^ (d - 1) * p.1 + p.2) +
      β * ((d : ℝ) / (d : ℝ) * p.1 + 1 / (d : ℝ) * p.2) := by
    have h1 : (α * ((d : ℝ) / (m : ℝ) ^ (d - 1)) + β * ((d : ℝ) / (d : ℝ))) * p.1 +
        (α * 1 + β * (1 / (d : ℝ))) * p.2 = p.1 + p.2 := by
      rw [hcoeff1, hcoeff2]; ring
    linarith
  have hle : p.1 + p.2 ≤ anisoMaxGain m d := by
    rw [← anisoOpt_sum_eq hm hd]
    calc p.1 + p.2
        = α * ((d : ℝ) / (m : ℝ) ^ (d - 1) * p.1 + p.2) +
          β * ((d : ℝ) / (d : ℝ) * p.1 + 1 / (d : ℝ) * p.2) := hsum_id
      _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hc1 hα_pos.le)
            (mul_le_mul_of_nonneg_left hcd hβ_pos.le)
      _ = α + β := by ring
  refine ⟨hle, ⟨fun heq => ?_, fun heq => by rw [heq]; exact anisoOpt_sum_eq hm hd⟩⟩
  -- Equality forces both `hc1` and `hcd` to hold with equality
  have hcomb_eq : α * (1 - ((d : ℝ) / (m : ℝ) ^ (d - 1) * p.1 + p.2)) +
      β * (1 - ((d : ℝ) / (d : ℝ) * p.1 + 1 / (d : ℝ) * p.2)) = 0 := by
    have hgain := anisoOpt_sum_eq hm hd
    linarith
  have ht1 : 0 ≤ α * (1 - ((d : ℝ) / (m : ℝ) ^ (d - 1) * p.1 + p.2)) :=
    mul_nonneg hα_pos.le (by linarith)
  have ht2 : 0 ≤ β * (1 - ((d : ℝ) / (d : ℝ) * p.1 + 1 / (d : ℝ) * p.2)) :=
    mul_nonneg hβ_pos.le (by linarith)
  have heq1 : (d : ℝ) / (m : ℝ) ^ (d - 1) * p.1 + p.2 = 1 := by
    have h0 : α * (1 - ((d : ℝ) / (m : ℝ) ^ (d - 1) * p.1 + p.2)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · linarith
  have heq2 : p.1 + 1 / (d : ℝ) * p.2 = 1 := by
    have h0 : β * (1 - ((d : ℝ) / (d : ℝ) * p.1 + 1 / (d : ℝ) * p.2)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · rw [div_self (ne_of_gt hd_pos), one_mul] at h; linarith
  ext
  · -- Solve for `p.1`
    have hp1 : p.1 * ((m : ℝ) ^ (d - 1) - 1) * (d : ℝ) = ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) := by
      have hne1 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      have hne2 : (m : ℝ) ^ (d - 1) ≠ 0 := ne_of_gt hpow_pos
      have hsub : (1 - 1 / (m : ℝ) ^ (d - 1)) * p.1 = 1 - 1 / (d : ℝ) := by
        have : p.2 = (d : ℝ) * (1 - p.1) := by field_simp at heq2; linarith
        rw [this] at heq1
        field_simp at heq1 ⊢
        linarith
      field_simp at hsub
      linarith
    unfold anisoOptAR
    rw [eq_div_iff (mul_ne_zero (ne_of_gt hd_pos) (ne_of_gt hden))]
    linarith
  · -- Solve for `p.2`
    have hp2 : p.2 * ((m : ℝ) ^ (d - 1) - 1) = (m : ℝ) ^ (d - 1) - (d : ℝ) := by
      have hne1 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      have hne2 : (m : ℝ) ^ (d - 1) ≠ 0 := ne_of_gt hpow_pos
      have hp1_eq : p.1 = 1 - 1 / (d : ℝ) * p.2 := by linarith
      rw [hp1_eq] at heq1
      field_simp at heq1
      linarith
    unfold anisoOptA2A
    rw [eq_div_iff (ne_of_gt hden)]
    exact hp2

/-- **Corollary 1 (Large-`m` Limit):** for fixed `d ≥ 2`, `anisoMaxGain m d → 2 - 1 / d`
    as `m → ∞`. -/
theorem aniso_gain_tendsto_as_m_infty {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun m : ℕ => anisoMaxGain m d) atTop (𝓝 (2 - 1 / (d : ℝ))) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : 1 ≤ d - 1 := by omega
  have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ (d - 1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ) ^ (d - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  -- Write `anisoMaxGain m d = ((2d - 1) - d² * (m^{d-1})⁻¹) / (d * (1 - (m^{d-1})⁻¹))` for `m ≥ 3`
  have hev : ∀ᶠ m : ℕ in atTop,
      anisoMaxGain m d =
        ((2 * (d : ℝ) - 1) - (d : ℝ) ^ 2 * ((m : ℝ) ^ (d - 1))⁻¹) /
          ((d : ℝ) * (1 - ((m : ℝ) ^ (d - 1))⁻¹)) := by
    filter_upwards [eventually_ge_atTop 3] with m hm
    unfold anisoMaxGain
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d - 1) := by positivity
    have hne : (m : ℝ) ^ (d - 1) ≠ 0 := ne_of_gt hm_pos
    have hden : (m : ℝ) ^ (d - 1) - 1 ≠ 0 := ne_of_gt (m_pow_sub_one_pos hm hd)
    field_simp
  refine Tendsto.congr' (hev.mono fun m hm => hm.symm) ?_
  have hnum : Tendsto (fun m : ℕ => (2 * (d : ℝ) - 1) - (d : ℝ) ^ 2 * ((m : ℝ) ^ (d - 1))⁻¹)
      atTop (𝓝 ((2 * (d : ℝ) - 1) - (d : ℝ) ^ 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hden : Tendsto (fun m : ℕ => (d : ℝ) * (1 - ((m : ℝ) ^ (d - 1))⁻¹))
      atTop (𝓝 ((d : ℝ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
  have hquot := hnum.div hden (by simp [hd_ne])
  convert hquot using 2
  simp only [mul_zero, sub_zero, mul_one]
  field_simp

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
