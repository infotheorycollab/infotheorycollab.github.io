module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Generalized Delsarte Inequalities and Distance-Reduction Lemma (Theorem 1, Parts 1–2)

Formalizes Theorem 1, Parts 1 and 2 of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- `macwilliams_duality`, `comparison`, `version_A`, `version_B`, `nonpositive_tail`
- Exact printed forms `thm_cdc_part1_versionA`, `thm_cdc_part1_versionA_cor`,
  `thm_cdc_part1_versionB`
- `thm_cdc_part2_distance_reduction`: the Distance-Reduction Lemma.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset

variable {n d : ℕ} {K M : ℝ}

abbrev Row (n : ℕ) := Fin (n + 1) → ℝ

/-- Spin-$L$ Shor--Laflamme enumerators $(A_L, B_L)$ of a PI $((n, K, d))$ code. -/
structure Enumerators (n d : ℕ) (K : ℝ) where
  A : Row n
  B : Row n
  nonneg : ∀ i, 0 ≤ A i
  dom : ∀ i, A i ≤ B i
  low : ∀ i : Fin (n + 1), i.val < d → B i = A i
  a0 : A 0 = 1 / ((n : ℝ) + 1)
  b0 : B 0 = 1 / ((n : ℝ) + 1)
  sumA : ∑ i, A i = 1 / K
  sumB : ∑ i, B i = K

variable (z : Enumerators n d K) (h g : Row n)

def Duality : Prop := (∑ i, z.A i * g i) = ∑ i, h i * z.B i

theorem macwilliams_duality (C : Fin (n + 1) → Row n)
    (hB : ∀ i, z.B i = K * ∑ j, C i j * z.A j)
    (hg : ∀ j, g j = K * ∑ i, h i * C i j) :
    Duality z h g := by
  unfold Duality
  simp_rw [hg, hB, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def TailBound (d : ℕ) (h : Row n) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ i : Fin (n + 1), d ≤ i.val → h i ≤ M

/-- Subtract the same comparison mass at every index, then keep only index zero. -/
theorem comparison (hd : Duality z h g) (base : Row n) (hb : base 0 = z.B 0)
    (localBound : ∀ i, i ≠ 0 →
      0 ≤ M * (z.B i - base i) + z.A i * g i - h i * z.B i) :
    1 / ((n : ℝ) + 1) * (g 0 - h 0) ≤ M * (K - ∑ i, base i) := by
  let f : Row n := fun i => M * (z.B i - base i) + z.A i * g i - h i * z.B i
  have hzero : f 0 = 1 / ((n : ℝ) + 1) * (g 0 - h 0) := by
    dsimp [f]
    rw [hb, z.a0, z.b0]
    ring
  have hsum : (∑ i, f i) = M * (K - ∑ i, base i) := by
    unfold Duality at hd
    dsimp [f]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, z.sumB, hd]
    ring
  rw [← hzero, ← hsum, ← add_sum_erase _ f (mem_univ 0)]
  exact le_add_of_nonneg_right (sum_nonneg fun i hi => localBound i (mem_erase.mp hi).1)

theorem version_A (hd : Duality z h g) (ht : TailBound d h M)
    (hl : ∀ i : Fin (n + 1), i ≠ 0 → i.val < d → h i ≤ g i)
    (hh : ∀ i : Fin (n + 1), d ≤ i.val → 0 ≤ g i) :
    1 / ((n : ℝ) + 1) * (g 0 - h 0) ≤ (K - 1 / ((n : ℝ) + 1)) * M := by
  let base : Row n := fun i => if i = 0 then z.B 0 else 0
  have hbase : (∑ i, base i) = 1 / ((n : ℝ) + 1) := by simp [base, z.b0]
  rw [mul_comm (K - 1 / ((n : ℝ) + 1)) M]
  conv_rhs => rw [← hbase]
  refine comparison z h g hd base (by simp [base]) ?_
  intro i hi
  simp only [base, ite_eq_right hi, sub_zero]
  have hb := (z.nonneg i).trans (z.dom i)
  rcases lt_or_ge i.val d with hlow | hhigh
  · have h1 := mul_nonneg ht.1 hb
    have h2 := mul_le_mul_of_nonneg_left (hl i hi hlow) (z.nonneg i)
    rw [z.low i hlow] at h1 ⊢
    linarith
  · have h1 := mul_nonneg (z.nonneg i) (hh i hhigh)
    have h2 := mul_le_mul_of_nonneg_right (ht.2 i hhigh) hb
    linarith

theorem version_B (hd : Duality z h g) (ht : TailBound d h M)
    (hl : ∀ i : Fin (n + 1), i ≠ 0 → h i ≤ g i) :
    1 / ((n : ℝ) + 1) * (g 0 - h 0) ≤ (K - 1 / K) * M := by
  rw [mul_comm (K - 1 / K), ← z.sumA]
  refine comparison z h g hd z.A (z.a0.trans z.b0.symm) ?_
  intro i hi
  have h1 := mul_le_mul_of_nonneg_left (hl i hi) (z.nonneg i)
  rcases lt_or_ge i.val d with hlow | hhigh
  · rw [z.low i hlow, sub_self, mul_zero, zero_add]
    linarith
  · have h2 := mul_le_mul_of_nonneg_right (ht.2 i hhigh) (sub_nonneg.mpr (z.dom i))
    linarith

theorem nonpositive_tail (hd : Duality z h g)
    (hl : ∀ i : Fin (n + 1), i ≠ 0 → i.val < d → h i ≤ g i)
    (hh : ∀ i : Fin (n + 1), d ≤ i.val → 0 ≤ g i)
    (ht : ∀ i : Fin (n + 1), d ≤ i.val → h i ≤ 0) : g 0 ≤ h 0 := by
  have hx := version_A z h g hd (M := 0) ⟨le_rfl, ht⟩ hl hh
  rw [mul_zero] at hx
  have hp : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact sub_nonpos.mp (le_of_mul_le_mul_left (by simpa using hx) hp)

/-- The finite tail maximum `max_{d ≤ L ≤ n} max(0, h_L)` appearing in Theorem 1, Part 1. -/
def tailMax (d : ℕ) (h : Row n) : ℝ :=
  (Finset.univ.filter fun i : Fin (n + 1) => d ≤ i.val).fold max 0 (fun i => max 0 (h i))

lemma tailMax_nonneg (d : ℕ) (h : Row n) : 0 ≤ tailMax d h := by
  unfold tailMax
  induction (Finset.univ.filter fun i : Fin (n + 1) => d ≤ i.val) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

lemma le_tailMax (d : ℕ) (h : Row n) (i : Fin (n + 1)) (hi : d ≤ i.val) :
    h i ≤ tailMax d h := by
  unfold tailMax
  have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => d ≤ j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hstep : ∀ (s : Finset (Fin (n + 1))), i ∈ s →
      max 0 (h i) ≤ s.fold max 0 (fun j => max 0 (h j)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | ht
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih ht)
  exact (le_max_right 0 (h i)).trans (hstep _ hmem)

/-- **Theorem 1, Part 1 (Version A):** exact printed form with `F` and `Fhat`. -/
theorem thm_cdc_part1_versionA (Fhat F : Row n)
    (C : Fin (n + 1) → Row n)
    (hB : ∀ i, z.B i = K * ∑ j, C i j * z.A j)
    (hF : ∀ j, (K / ((n : ℝ) + 1)) * F j = K * ∑ i, Fhat i * C i j)
    (hK : 0 ≤ K)
    (hF_tail : ∀ i : Fin (n + 1), d ≤ i.val → 0 ≤ F i)
    (hF_inner : ∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → Fhat i ≤ (K / ((n : ℝ) + 1)) * F i) :
    (1 / ((n : ℝ) + 1)) * ((K / ((n : ℝ) + 1)) * F 0 - Fhat 0) ≤
      (K - 1 / ((n : ℝ) + 1)) * tailMax d Fhat := by
  let g : Row n := fun j => (K / ((n : ℝ) + 1)) * F j
  have hd : Duality z Fhat g := macwilliams_duality z Fhat g C hB hF
  have ht : TailBound d Fhat (tailMax d Fhat) := ⟨tailMax_nonneg d Fhat, le_tailMax d Fhat⟩
  have hl : ∀ i : Fin (n + 1), i ≠ 0 → i.val < d → Fhat i ≤ g i := by
    intro i hi hlt
    have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun h0 => hi (Fin.ext h0))
    exact hF_inner i hpos hlt
  have hh : ∀ i : Fin (n + 1), d ≤ i.val → 0 ≤ g i := by
    intro i hi
    exact mul_nonneg (div_nonneg hK (by positivity)) (hF_tail i hi)
  exact version_A z Fhat g hd ht hl hh

/-- **Theorem 1, Part 1 (Version A zero-tail corollary):**
if `Fhat 0 > 0` and `Fhat L ≤ 0` for all `d ≤ L ≤ n`, then `n + 1 ≥ K * F 0 / Fhat 0`. -/
theorem thm_cdc_part1_versionA_cor (Fhat F : Row n)
    (C : Fin (n + 1) → Row n)
    (hB : ∀ i, z.B i = K * ∑ j, C i j * z.A j)
    (hF : ∀ j, (K / ((n : ℝ) + 1)) * F j = K * ∑ i, Fhat i * C i j)
    (hK : 0 ≤ K)
    (hF_tail : ∀ i : Fin (n + 1), d ≤ i.val → 0 ≤ F i)
    (hF_inner : ∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → Fhat i ≤ (K / ((n : ℝ) + 1)) * F i)
    (h0 : 0 < Fhat 0)
    (ht : ∀ i : Fin (n + 1), d ≤ i.val → Fhat i ≤ 0) :
    K * F 0 / Fhat 0 ≤ (n : ℝ) + 1 := by
  let g : Row n := fun j => (K / ((n : ℝ) + 1)) * F j
  have hd : Duality z Fhat g := macwilliams_duality z Fhat g C hB hF
  have hl : ∀ i : Fin (n + 1), i ≠ 0 → i.val < d → Fhat i ≤ g i := by
    intro i hi hlt
    exact hF_inner i (Nat.one_le_iff_ne_zero.mpr (fun h0 => hi (Fin.ext h0))) hlt
  have hh : ∀ i : Fin (n + 1), d ≤ i.val → 0 ≤ g i := fun i hi =>
    mul_nonneg (div_nonneg hK (by positivity)) (hF_tail i hi)
  have hle : (K / ((n : ℝ) + 1)) * F 0 ≤ Fhat 0 := nonpositive_tail z Fhat g hd hl hh ht
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ h0]
  have h1 : K * F 0 ≤ Fhat 0 * ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_right hle hn1.le
    field_simp at this
    linarith
  linarith

/-- **Theorem 1, Part 1 (Version B):** exact printed form with factor `(K - 1/K)`. -/
theorem thm_cdc_part1_versionB (Fhat F : Row n)
    (C : Fin (n + 1) → Row n)
    (hB : ∀ i, z.B i = K * ∑ j, C i j * z.A j)
    (hF : ∀ j, (K / ((n : ℝ) + 1)) * F j = K * ∑ i, Fhat i * C i j)
    (hF_all : ∀ i : Fin (n + 1), 1 ≤ i.val → Fhat i ≤ (K / ((n : ℝ) + 1)) * F i) :
    (1 / ((n : ℝ) + 1)) * ((K / ((n : ℝ) + 1)) * F 0 - Fhat 0) ≤
      (K - 1 / K) * tailMax d Fhat := by
  let g : Row n := fun j => (K / ((n : ℝ) + 1)) * F j
  have hd : Duality z Fhat g := macwilliams_duality z Fhat g C hB hF
  have ht : TailBound d Fhat (tailMax d Fhat) := ⟨tailMax_nonneg d Fhat, le_tailMax d Fhat⟩
  have hl : ∀ i : Fin (n + 1), i ≠ 0 → Fhat i ≤ g i := fun i hi =>
    hF_all i (Nat.one_le_iff_ne_zero.mpr (fun h0 => hi (Fin.ext h0)))
  exact version_B z Fhat g hd ht hl

/-- Any `Enumerators n d K` with `K ≥ 2` must have `d ≤ n` (otherwise `B = A` everywhere
gives `K = ∑ B = ∑ A = 1/K`, contradicting `K ≥ 2`). -/
theorem enumerators_d_le_n {n d : ℕ} {K : ℝ} (hK : 2 ≤ K) (z : Enumerators n d K) :
    d ≤ n := by
  by_contra hlt
  push Not at hlt
  have hBA : ∀ i : Fin (n + 1), z.B i = z.A i := fun i => z.low i (lt_of_lt_of_le i.isLt hlt)
  have hsum : (∑ i, z.B i) = ∑ i, z.A i := sum_congr rfl fun i _ => hBA i
  rw [z.sumB, z.sumA] at hsum
  have hKpos : (0 : ℝ) < K := by linarith
  have hKsq : K * K = 1 := by
    have := congrArg (· * K) hsum
    field_simp at this
    linarith
  nlinarith

/-- **Theorem 1, Part 2 (Distance-Reduction Lemma):**
Fix `0 < r_min < r_max` and `K ≥ 2`. If `d₀ ≥ 1` satisfies `r_max * (1 - 1/d₀)^2 ≥ r_min`
and no code exists in the compact window `[r_min * K d'^2 / 4, r_max * K d'^2 / 4]`
for any `d' ≥ d₀`, then every code of distance `d > max(d₀, r_max * K d₀^2 / 4)` satisfies
`n > r_max * K d^2 / 4`. -/
theorem thm_cdc_part2_distance_reduction
    (HasCode : ℕ → ℕ → ℕ → Prop)
    (hn_ge_d : ∀ {n K d}, 2 ≤ K → HasCode n K d → d ≤ n)
    (hmono : ∀ {n K d d'}, d' ≤ d → HasCode n K d → HasCode n K d')
    {K d₀ : ℕ} (hK : 2 ≤ K) (hd₀_pos : 1 ≤ d₀)
    {r_min r_max : ℝ} (hr_min_pos : 0 < r_min) (hr_lt : r_min < r_max)
    (hr_gap : r_min ≤ r_max * (1 - 1 / (d₀ : ℝ)) ^ 2)
    (hwindow : ∀ d' n : ℕ, d₀ ≤ d' →
      r_min * ((K : ℝ) * (d' : ℝ) ^ 2 / 4) ≤ (n : ℝ) →
      (n : ℝ) ≤ r_max * ((K : ℝ) * (d' : ℝ) ^ 2 / 4) →
      ¬ HasCode n K d') :
    ∀ d n : ℕ,
      max (d₀ : ℝ) (r_max * ((K : ℝ) * (d₀ : ℝ) ^ 2 / 4)) < (d : ℝ) →
      HasCode n K d →
      r_max * ((K : ℝ) * (d : ℝ) ^ 2 / 4) < (n : ℝ) := by
  intro d n hd_gt hcode
  by_contra hle
  push Not at hle
  have hr_max_pos : 0 < r_max := hr_min_pos.trans hr_lt
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hn_ge_d hK hcode)
  have hd₀_lt_d : (d₀ : ℝ) < (d : ℝ) := (le_max_left _ _).trans_lt hd_gt
  have h_quad_lt_n : r_max * ((K : ℝ) * (d₀ : ℝ) ^ 2 / 4) < (n : ℝ) :=
    ((le_max_right _ _).trans_lt hd_gt).trans_le hd_le_n
  set s : ℝ := 2 * Real.sqrt ((n : ℝ) / (r_max * (K : ℝ))) with hs_def
  have hs_gt_d₀ : (d₀ : ℝ) < s := by
    have hdenom : 0 < r_max * (K : ℝ) := mul_pos hr_max_pos hK_pos
    have h1 : ((d₀ : ℝ) / 2) ^ 2 < (n : ℝ) / (r_max * (K : ℝ)) := by
      rw [lt_div_iff₀ hdenom]
      linarith
    have h2 : (d₀ : ℝ) / 2 < Real.sqrt ((n : ℝ) / (r_max * (K : ℝ))) := by
      have hnn : 0 ≤ (d₀ : ℝ) / 2 := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    linarith
  have hs_nonneg : 0 ≤ s := by positivity
  set d' : ℕ := min d (Nat.floor s + 1) with hd'_def
  have hd₀_le_d' : d₀ ≤ d' := by
    apply le_min
    · exact Nat.le_of_lt (Nat.cast_lt.mp hd₀_lt_d)
    · have hfl : d₀ ≤ Nat.floor s := Nat.le_floor hs_gt_d₀.le
      omega
  have hd'_le_d : d' ≤ d := min_le_left _ _
  have hcode' : HasCode n K d' := hmono hd'_le_d hcode
  have hfactor : r_min ≤ r_max * (1 - 1 / (d' : ℝ)) ^ 2 := by
    have hd₀_pos_r : (0 : ℝ) < (d₀ : ℝ) := by positivity
    have hd₀_le_d'_r : (d₀ : ℝ) ≤ (d' : ℝ) := Nat.cast_le.mpr hd₀_le_d'
    have h1 : 1 / (d' : ℝ) ≤ 1 / (d₀ : ℝ) := one_div_le_one_div_of_le hd₀_pos_r hd₀_le_d'_r
    have h2 : 0 ≤ 1 - 1 / (d₀ : ℝ) := by
      have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
      have : 1 / (d₀ : ℝ) ≤ 1 := div_le_one_of_le₀ this hd₀_pos_r.le
      linarith
    have h3 : (1 - 1 / (d₀ : ℝ)) ^ 2 ≤ (1 - 1 / (d' : ℝ)) ^ 2 := by nlinarith
    exact hr_gap.trans (mul_le_mul_of_nonneg_left h3 hr_max_pos.le)
  have hd'_le_s1 : (d' : ℝ) ≤ s + 1 := by
    have h1 : d' ≤ Nat.floor s + 1 := min_le_right _ _
    have h2 : ((Nat.floor s : ℕ) : ℝ) ≤ s := Nat.floor_le hs_nonneg
    have h3 : (d' : ℝ) ≤ (Nat.floor s : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hd'_pos_r : (0 : ℝ) < (d' : ℝ) := by
    have : 1 ≤ d' := hd₀_pos.trans hd₀_le_d'
    positivity
  have h_lower : r_min * ((K : ℝ) * (d' : ℝ) ^ 2 / 4) ≤ (n : ℝ) := by
    have hs_ge : (d' : ℝ) - 1 ≤ s := by linarith
    have hd'm1_nonneg : 0 ≤ (d' : ℝ) - 1 := by
      have : 1 ≤ d' := hd₀_pos.trans hd₀_le_d'
      have : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast this
      linarith
    have hsq : ((d' : ℝ) - 1) ^ 2 ≤ s ^ 2 := by nlinarith
    have hs_sq : s ^ 2 = 4 * ((n : ℝ) / (r_max * (K : ℝ))) := by
      rw [hs_def, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hdenom : 0 < r_max * (K : ℝ) := mul_pos hr_max_pos hK_pos
    have h_rmax_le : r_max * ((K : ℝ) * ((d' : ℝ) - 1) ^ 2 / 4) ≤ (n : ℝ) := by
      rw [hs_sq] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hdenom.le (by norm_num : (0 : ℝ) ≤ 4))
      have hsimp : r_max * (K : ℝ) / 4 * (4 * ((n : ℝ) / (r_max * (K : ℝ)))) = (n : ℝ) := by
        field_simp
      linarith
    have h_eq : r_max * ((K : ℝ) * ((d' : ℝ) - 1) ^ 2 / 4) =
        r_max * (1 - 1 / (d' : ℝ)) ^ 2 * ((K : ℝ) * (d' : ℝ) ^ 2 / 4) := by
      field_simp
    have h_rmin_le : r_min * ((K : ℝ) * (d' : ℝ) ^ 2 / 4) ≤
        r_max * (1 - 1 / (d' : ℝ)) ^ 2 * ((K : ℝ) * (d' : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    linarith
  have h_upper : (n : ℝ) ≤ r_max * ((K : ℝ) * (d' : ℝ) ^ 2 / 4) := by
    by_cases hcase : d ≤ Nat.floor s + 1
    · have hd'_eq : d' = d := min_eq_left hcase
      rw [hd'_eq]
      exact hle
    · push Not at hcase
      have hd'_eq : d' = Nat.floor s + 1 := min_eq_right hcase.le
      have hs_lt : s < (d' : ℝ) := by
        rw [hd'_eq]
        exact_mod_cast Nat.lt_floor_add_one s
      have hsq : s ^ 2 ≤ (d' : ℝ) ^ 2 := by nlinarith
      have hs_sq : s ^ 2 = 4 * ((n : ℝ) / (r_max * (K : ℝ))) := by
        rw [hs_def, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hdenom : 0 < r_max * (K : ℝ) := mul_pos hr_max_pos hK_pos
      rw [hs_sq] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hdenom.le (by norm_num : (0 : ℝ) ≤ 4))
      have hsimp : r_max * (K : ℝ) / 4 * (4 * ((n : ℝ) / (r_max * (K : ℝ)))) = (n : ℝ) := by
        field_simp
      linarith
  exact hwindow d' n hd₀_le_d' h_lower h_upper hcode'

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
