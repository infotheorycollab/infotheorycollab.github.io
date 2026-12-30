import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic

/-!
# Core Formal Model for Fully Adaptive Privacy Odometers

Defines parameter schedules, aggregate quantities `E(s)`, `v(s)`, `D(s)`,
finitely supported discrete distributions and `(ε, δ)`-DP mechanisms,
fully adaptive adversaries, stopped transcript trees (`stoppedLeaves`),
the four-tier odometer hierarchy (`D1`, `D3`, `D2`, `TruncatedView`),
non-adaptive optimal composition (`OPT`, `OPT_pDP`), and constructive
density-truncation decomposition (`pureDecomp`).
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical

/-! ## Parameter Schedules and Aggregates -/

/-- A single mechanism parameter pair `(ε, δ)` with `ε ≥ 0` and `δ ∈ [0, 1)`. -/
structure Param where
  eps : ℝ
  delta : ℝ
  eps_nonneg : 0 ≤ eps
  delta_nonneg : 0 ≤ delta
  delta_lt_one : delta < 1

/-- Pure-DP parameter `(ε, 0)`. -/
def Param.pure (ε : ℝ) (hε : 0 ≤ ε) : Param :=
  ⟨ε, 0, hε, le_rfl, zero_lt_one⟩

/-- Zero-privacy-loss approximate parameter `(0, δ)`. -/
def Param.zeroEps (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) : Param :=
  ⟨0, δ, le_rfl, h0, h1⟩

/-- Null parameter `(0, 0)`. -/
def Param.zero : Param := Param.pure 0 le_rfl

/-- Finite parameter schedule in chronological order `[(ε₁, δ₁), ..., (εₜ, δₜ)]`. -/
abbrev Schedule := List Param

/-- Basic-composition sum `E(s) = ∑ εᵢ`. -/
def schedE (s : Schedule) : ℝ :=
  (s.map (·.eps)).sum

/-- Intrinsic variance `v(s) = ∑ εᵢ²`. -/
def schedV (s : Schedule) : ℝ :=
  (s.map (fun p => p.eps ^ 2)).sum

/-- Survival probability `∏ (1 - δᵢ)`. -/
def schedSurv (s : Schedule) : ℝ :=
  (s.map (fun p => 1 - p.delta)).prod

/-- Cumulative survival failure probability `D(s) = 1 - ∏ (1 - δᵢ)`. -/
def schedD (s : Schedule) : ℝ :=
  1 - schedSurv s

/-- A pure-DP schedule has `δᵢ = 0` at every round. -/
def Schedule.IsPure (s : Schedule) : Prop :=
  ∀ p ∈ s, p.delta = 0

lemma schedE_nil : schedE [] = 0 := rfl
lemma schedV_nil : schedV [] = 0 := rfl
lemma schedSurv_nil : schedSurv [] = 1 := rfl
lemma schedD_nil : schedD [] = 0 := by simp [schedD, schedSurv]

lemma schedE_append (s₁ s₂ : Schedule) : schedE (s₁ ++ s₂) = schedE s₁ + schedE s₂ := by
  simp [schedE]

lemma schedV_append (s₁ s₂ : Schedule) : schedV (s₁ ++ s₂) = schedV s₁ + schedV s₂ := by
  simp [schedV]

lemma schedSurv_append (s₁ s₂ : Schedule) :
    schedSurv (s₁ ++ s₂) = schedSurv s₁ * schedSurv s₂ := by
  simp [schedSurv]

lemma schedE_nonneg (s : Schedule) : 0 ≤ schedE s := by
  induction s with
  | nil => simp [schedE]
  | cons p ps ih =>
    simp only [schedE, List.map_cons, List.sum_cons]
    exact add_nonneg p.eps_nonneg ih

lemma schedV_nonneg (s : Schedule) : 0 ≤ schedV s := by
  induction s with
  | nil => simp [schedV]
  | cons p ps ih =>
    simp only [schedV, List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg _) ih

lemma schedSurv_pos (s : Schedule) : 0 < schedSurv s := by
  induction s with
  | nil => simp [schedSurv]
  | cons p ps ih =>
    simp only [schedSurv, List.map_cons, List.prod_cons]
    exact mul_pos (sub_pos.mpr p.delta_lt_one) ih

lemma schedSurv_le_one (s : Schedule) : schedSurv s ≤ 1 := by
  induction s with
  | nil => simp [schedSurv]
  | cons p ps ih =>
    simp only [schedSurv, List.map_cons, List.prod_cons]
    have h1 : 1 - p.delta ≤ 1 := by linarith [p.delta_nonneg]
    have h2 : 0 ≤ 1 - p.delta := by linarith [p.delta_lt_one]
    have hpos := schedSurv_pos ps
    unfold schedSurv at ih hpos
    nlinarith

lemma schedD_nonneg (s : Schedule) : 0 ≤ schedD s := by
  unfold schedD; linarith [schedSurv_le_one s]

lemma schedD_lt_one (s : Schedule) : schedD s < 1 := by
  unfold schedD; linarith [schedSurv_pos s]

lemma schedD_mono_append (s₁ s₂ : Schedule) : schedD s₁ ≤ schedD (s₁ ++ s₂) := by
  unfold schedD
  rw [schedSurv_append]
  have h1 := schedSurv_pos s₁
  have h2 := schedSurv_le_one s₂
  nlinarith

lemma schedSurv_eq_one_of_pure {s : Schedule} (hs : s.IsPure) : schedSurv s = 1 := by
  induction s with
  | nil => rfl
  | cons p ps ih =>
    simp only [schedSurv, List.map_cons, List.prod_cons]
    rw [hs p (by simp), sub_zero, one_mul]
    exact ih (fun q hq => hs q (by simp [hq]))

lemma schedD_eq_zero_of_pure {s : Schedule} (hs : s.IsPure) : schedD s = 0 := by
  simp [schedD, schedSurv_eq_one_of_pure hs]

/-! ## Finitely Supported Distributions and `(ε, δ)`-DP -/

/-- A finitely supported probability distribution on `ℕ`. -/
structure FinDist where
  supp : Finset ℕ
  pmf : ℕ → ℝ
  nonneg : ∀ y, 0 ≤ pmf y
  zero_of_not_mem : ∀ y, y ∉ supp → pmf y = 0
  sum_eq_one : ∑ y ∈ supp, pmf y = 1

namespace FinDist

def prob (p : FinDist) (S : Finset ℕ) : ℝ :=
  ∑ y ∈ S, p.pmf y

lemma pmf_le_one (p : FinDist) (y : ℕ) : p.pmf y ≤ 1 := by
  by_cases hy : y ∈ p.supp
  · calc p.pmf y ≤ ∑ z ∈ p.supp, p.pmf z :=
          Finset.single_le_sum (fun z _ => p.nonneg z) hy
      _ = 1 := p.sum_eq_one
  · rw [p.zero_of_not_mem y hy]; exact zero_le_one

lemma sum_of_subset (p : FinDist) {S : Finset ℕ} (hS : p.supp ⊆ S) :
    ∑ y ∈ S, p.pmf y = 1 := by
  rw [← p.sum_eq_one]
  exact (Finset.sum_subset hS (fun y _ hy => p.zero_of_not_mem y hy)).symm

lemma sum_mul_of_subset (p : FinDist) {S : Finset ℕ} (hS : p.supp ⊆ S) (f : ℕ → ℝ) :
    ∑ y ∈ S, p.pmf y * f y = ∑ y ∈ p.supp, p.pmf y * f y :=
  (Finset.sum_subset hS (fun y _ hy => by simp [p.zero_of_not_mem y hy])).symm

lemma prob_nonneg (p : FinDist) (S : Finset ℕ) : 0 ≤ p.prob S :=
  Finset.sum_nonneg (fun y _ => p.nonneg y)

lemma prob_le_one (p : FinDist) (S : Finset ℕ) : p.prob S ≤ 1 := by
  calc p.prob S = ∑ y ∈ S, p.pmf y := rfl
    _ ≤ ∑ y ∈ S ∪ p.supp, p.pmf y :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun y _ _ => p.nonneg y)
    _ = 1 := p.sum_of_subset Finset.subset_union_right

/-- Point mass at `a : ℕ`. -/
def dirac (a : ℕ) : FinDist where
  supp := {a}
  pmf y := if y = a then 1 else 0
  nonneg y := by split_ifs <;> norm_num
  zero_of_not_mem y hy := by
    simp only [Finset.mem_singleton] at hy
    simp [hy]
  sum_eq_one := by simp

/-- Binary distribution putting mass `w` on `a` and `1 - w` on `b` (`a ≠ b`). -/
def binary (a b : ℕ) (hab : a ≠ b) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : FinDist where
  supp := {a, b}
  pmf y := if y = a then w else if y = b then 1 - w else 0
  nonneg y := by split_ifs <;> linarith
  zero_of_not_mem y hy := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [hy.1, hy.2]
  sum_eq_one := by
    rw [Finset.sum_pair hab]
    simp [hab.symm]

/-- Three-point distribution on `{0, 1, 2}` with weights `w0, w1, w2`. -/
def threePoint (w0 w1 w2 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hsum : w0 + w1 + w2 = 1) : FinDist where
  supp := {0, 1, 2}
  pmf y := if y = 0 then w0 else if y = 1 then w1 else if y = 2 then w2 else 0
  nonneg y := by split_ifs <;> linarith
  zero_of_not_mem y hy := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [hy.1, hy.2.1, hy.2.2]
  sum_eq_one := by
    have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp; linarith

end FinDist

/-- Hockey-stick divergence `H_{e^ε}(p ‖ q) = ∑ max(p(y) - e^ε q(y), 0)`. -/
noncomputable def hockeyStick (ε : ℝ) (p q : FinDist) : ℝ :=
  ∑ y ∈ p.supp ∪ q.supp, max (p.pmf y - Real.exp ε * q.pmf y) 0

lemma hockeyStick_eq_sum_of_subset (ε : ℝ) (p q : FinDist) {S : Finset ℕ}
    (hp : p.supp ⊆ S) (hq : q.supp ⊆ S) :
    hockeyStick ε p q = ∑ y ∈ S, max (p.pmf y - Real.exp ε * q.pmf y) 0 := by
  unfold hockeyStick
  exact Finset.sum_subset (Finset.union_subset hp hq) (fun y _ hy => by
    simp only [Finset.mem_union, not_or] at hy
    simp [p.zero_of_not_mem y hy.1, q.zero_of_not_mem y hy.2])

lemma hockeyStick_nonneg (ε : ℝ) (p q : FinDist) : 0 ≤ hockeyStick ε p q :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

lemma prob_sub_exp_le_hockeyStick (ε : ℝ) (p q : FinDist) (S : Finset ℕ) :
    p.prob S - Real.exp ε * q.prob S ≤ hockeyStick ε p q := by
  have h1 : p.prob S - Real.exp ε * q.prob S =
      ∑ y ∈ S, (p.pmf y - Real.exp ε * q.pmf y) := by
    simp [FinDist.prob, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h1, hockeyStick_eq_sum_of_subset ε p q
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left)]
  calc ∑ y ∈ S, (p.pmf y - Real.exp ε * q.pmf y)
      ≤ ∑ y ∈ S, max (p.pmf y - Real.exp ε * q.pmf y) 0 :=
        Finset.sum_le_sum (fun y _ => le_max_left _ _)
    _ ≤ ∑ y ∈ (p.supp ∪ q.supp) ∪ S, max (p.pmf y - Real.exp ε * q.pmf y) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun _ _ _ => le_max_right _ _)

lemma hockeyStick_eq_prob_pos_set (ε : ℝ) (p q : FinDist) :
    let S := (p.supp ∪ q.supp).filter (fun y => Real.exp ε * q.pmf y < p.pmf y)
    hockeyStick ε p q = p.prob S - Real.exp ε * q.prob S := by
  intro S
  unfold hockeyStick FinDist.prob
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not
    (p.supp ∪ q.supp) (fun y => Real.exp ε * q.pmf y < p.pmf y)]
  have hzero : ∑ y ∈ (p.supp ∪ q.supp).filter (fun y => ¬ Real.exp ε * q.pmf y < p.pmf y),
      max (p.pmf y - Real.exp ε * q.pmf y) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp only [Finset.mem_filter, not_lt] at hy
    exact max_eq_right (sub_nonpos.mpr hy.2)
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Finset.mem_filter] at hy
  exact max_eq_left (sub_nonneg.mpr (le_of_lt hy.2))

/-- Symmetric `(ε, δ)`-differential privacy for a pair of discrete distributions `(p, q)`. -/
def IsDP (ε δ : ℝ) (p q : FinDist) : Prop :=
  hockeyStick ε p q ≤ δ ∧ hockeyStick ε q p ≤ δ

lemma IsDP.symm {ε δ : ℝ} {p q : FinDist} (h : IsDP ε δ p q) : IsDP ε δ q p :=
  ⟨h.2, h.1⟩

lemma isDP_iff_forall_event (ε δ : ℝ) (p q : FinDist) :
    IsDP ε δ p q ↔
      (∀ S : Finset ℕ, p.prob S ≤ Real.exp ε * q.prob S + δ) ∧
      (∀ S : Finset ℕ, q.prob S ≤ Real.exp ε * p.prob S + δ) := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun S => ?_, fun S => ?_⟩
    · linarith [prob_sub_exp_le_hockeyStick ε p q S]
    · linarith [prob_sub_exp_le_hockeyStick ε q p S]
  · intro ⟨h1, h2⟩
    constructor
    · rw [hockeyStick_eq_prob_pos_set]
      linarith [h1 ((p.supp ∪ q.supp).filter (fun y => Real.exp ε * q.pmf y < p.pmf y))]
    · rw [hockeyStick_eq_prob_pos_set]
      linarith [h2 ((q.supp ∪ p.supp).filter (fun y => Real.exp ε * p.pmf y < q.pmf y))]

lemma isDP_zero_iff (ε : ℝ) (p q : FinDist) :
    IsDP ε 0 p q ↔ ∀ y, p.pmf y ≤ Real.exp ε * q.pmf y ∧ q.pmf y ≤ Real.exp ε * p.pmf y := by
  constructor
  · intro ⟨h1, h2⟩ y
    have hle1 : max (p.pmf y - Real.exp ε * q.pmf y) 0 ≤ 0 := by
      by_cases hy : y ∈ p.supp ∪ q.supp
      · exact le_trans (Finset.single_le_sum (f := fun z => max (p.pmf z - Real.exp ε * q.pmf z) 0)
          (fun _ _ => le_max_right _ _) hy) h1
      · simp only [Finset.mem_union, not_or] at hy
        simp [p.zero_of_not_mem y hy.1, q.zero_of_not_mem y hy.2]
    have hle2 : max (q.pmf y - Real.exp ε * p.pmf y) 0 ≤ 0 := by
      by_cases hy : y ∈ q.supp ∪ p.supp
      · exact le_trans (Finset.single_le_sum (f := fun z => max (q.pmf z - Real.exp ε * p.pmf z) 0)
          (fun _ _ => le_max_right _ _) hy) h2
      · simp only [Finset.mem_union, not_or] at hy
        simp [p.zero_of_not_mem y hy.2, q.zero_of_not_mem y hy.1]
    constructor <;> linarith [le_max_left (p.pmf y - Real.exp ε * q.pmf y) 0,
      le_max_left (q.pmf y - Real.exp ε * p.pmf y) 0]
  · intro h
    constructor
    · unfold hockeyStick
      calc ∑ y ∈ p.supp ∪ q.supp, max (p.pmf y - Real.exp ε * q.pmf y) 0
          ≤ ∑ _y ∈ p.supp ∪ q.supp, (0 : ℝ) :=
            Finset.sum_le_sum (fun y _ => max_le (sub_nonpos.mpr (h y).1) le_rfl)
        _ = 0 := by simp
    · unfold hockeyStick
      calc ∑ y ∈ q.supp ∪ p.supp, max (q.pmf y - Real.exp ε * p.pmf y) 0
          ≤ ∑ _y ∈ q.supp ∪ p.supp, (0 : ℝ) :=
            Finset.sum_le_sum (fun y _ => max_le (sub_nonpos.mpr (h y).2) le_rfl)
        _ = 0 := by simp

/-! ## Constructive Density-Truncation Decomposition (`pureDecomp`) -/

/-- A pure-DP mixture decomposition of an `(ε, δ)`-DP pair `(p, q)`. -/
structure PureDecomp (ε δ : ℝ) (p q : FinDist) where
  p' : FinDist
  q' : FinDist
  rp : FinDist
  rq : FinDist
  pureDP : IsDP ε 0 p' q'
  decompP : ∀ y, p.pmf y = (1 - δ) * p'.pmf y + δ * rp.pmf y
  decompQ : ∀ y, q.pmf y = (1 - δ) * q'.pmf y + δ * rq.pmf y

/-- Constructive existence of a pure-DP mixture decomposition for any `(ε, δ)`-DP pair
with `0 ≤ ε` and `0 ≤ δ < 1`. -/
noncomputable def pureDecomp_exists {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {p q : FinDist} (hdp : IsDP ε δ p q) : PureDecomp ε δ p q := by
  by_cases hδz : δ = 0
  · subst hδz
    exact ⟨p, q, p, q, hdp, fun y => by ring, fun y => by ring⟩
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
    have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
    have heε : 1 ≤ Real.exp ε := Real.one_le_exp hε
    let U := p.supp ∪ q.supp
    let a : ℕ → ℝ := fun y => min (p.pmf y) (Real.exp ε * q.pmf y)
    let b : ℕ → ℝ := fun y => min (q.pmf y) (Real.exp ε * p.pmf y)
    have ha_nn : ∀ y, 0 ≤ a y := fun y => le_min (p.nonneg y) (mul_nonneg (Real.exp_nonneg _) (q.nonneg y))
    have hb_nn : ∀ y, 0 ≤ b y := fun y => le_min (q.nonneg y) (mul_nonneg (Real.exp_nonneg _) (p.nonneg y))
    have ha_le_p : ∀ y, a y ≤ p.pmf y := fun y => min_le_left _ _
    have hb_le_q : ∀ y, b y ≤ q.pmf y := fun y => min_le_left _ _
    have ha_zero : ∀ y, y ∉ U → a y = 0 := fun y hy => by
      simp only [U, Finset.mem_union, not_or] at hy
      simp [a, p.zero_of_not_mem y hy.1, q.zero_of_not_mem y hy.2]
    have hb_zero : ∀ y, y ∉ U → b y = 0 := fun y hy => by
      simp only [U, Finset.mem_union, not_or] at hy
      simp [b, p.zero_of_not_mem y hy.1, q.zero_of_not_mem y hy.2]
    have ha_le_eb : ∀ y, a y ≤ Real.exp ε * b y := by
      intro y
      simp only [a, b, mul_min_of_nonneg _ _ (Real.exp_nonneg ε)]
      refine le_min (min_le_right _ _) ?_
      have hpe : p.pmf y ≤ Real.exp ε * (Real.exp ε * p.pmf y) := by
        have : 1 ≤ Real.exp ε * Real.exp ε := by nlinarith
        nlinarith [p.nonneg y]
      exact le_trans (min_le_left _ _) hpe
    have hb_le_ea : ∀ y, b y ≤ Real.exp ε * a y := by
      intro y
      simp only [a, b, mul_min_of_nonneg _ _ (Real.exp_nonneg ε)]
      refine le_min (min_le_right _ _) ?_
      have hqe : q.pmf y ≤ Real.exp ε * (Real.exp ε * q.pmf y) := by
        have : 1 ≤ Real.exp ε * Real.exp ε := by nlinarith
        nlinarith [q.nonneg y]
      exact le_trans (min_le_left _ _) hqe
    have hA_ge : 1 - δ ≤ ∑ y ∈ U, a y := by
      have hsum : ∑ y ∈ U, a y = 1 - hockeyStick ε p q := by
        have h1 : ∑ y ∈ U, p.pmf y = 1 := p.sum_of_subset Finset.subset_union_left
        have hsub : ∀ y, a y = p.pmf y - max (p.pmf y - Real.exp ε * q.pmf y) 0 := by
          intro y; simp only [a]
          rcases le_total (p.pmf y) (Real.exp ε * q.pmf y) with h | h
          · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
          · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
        calc ∑ y ∈ U, a y = ∑ y ∈ U, (p.pmf y - max (p.pmf y - Real.exp ε * q.pmf y) 0) :=
              Finset.sum_congr rfl (fun y _ => hsub y)
          _ = ∑ y ∈ U, p.pmf y - ∑ y ∈ U, max (p.pmf y - Real.exp ε * q.pmf y) 0 := by
              rw [Finset.sum_sub_distrib]
          _ = 1 - hockeyStick ε p q := by rw [h1]; rfl
      linarith [hdp.1]
    have hB_ge : 1 - δ ≤ ∑ y ∈ U, b y := by
      have hsum : ∑ y ∈ U, b y = 1 - hockeyStick ε q p := by
        have h1 : ∑ y ∈ U, q.pmf y = 1 := q.sum_of_subset Finset.subset_union_right
        have hsub : ∀ y, b y = q.pmf y - max (q.pmf y - Real.exp ε * p.pmf y) 0 := by
          intro y; simp only [b]
          rcases le_total (q.pmf y) (Real.exp ε * p.pmf y) with h | h
          · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
          · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
        calc ∑ y ∈ U, b y = ∑ y ∈ U, (q.pmf y - max (q.pmf y - Real.exp ε * p.pmf y) 0) :=
              Finset.sum_congr rfl (fun y _ => hsub y)
          _ = ∑ y ∈ U, q.pmf y - ∑ y ∈ U, max (q.pmf y - Real.exp ε * p.pmf y) 0 := by
              rw [Finset.sum_sub_distrib]
          _ = 1 - hockeyStick ε q p := by
              rw [h1, hockeyStick_eq_sum_of_subset ε q p Finset.subset_union_right
                Finset.subset_union_left]
      linarith [hdp.2]
    let A := ∑ y ∈ U, a y
    let B := ∑ y ∈ U, b y
    let M := ∑ y ∈ U, min (a y) (b y)
    have hM_le_A : M ≤ A := Finset.sum_le_sum (fun y _ => min_le_left _ _)
    have hM_le_B : M ≤ B := Finset.sum_le_sum (fun y _ => min_le_right _ _)
    -- Equalize sums to `C := min A B ≥ 1 - δ` by interpolating the larger side toward `min(a, b)`
    let C := min A B
    have hMC : M ≤ C := le_min hM_le_A hM_le_B
    have hC_ge : 1 - δ ≤ C := le_min hA_ge hB_ge
    have hC_pos : 0 < C := lt_of_lt_of_le h1mδ hC_ge
    let tA : ℝ := if A = C then 0 else (A - C) / (A - M)
    let tB : ℝ := if B = C then 0 else (B - C) / (B - M)
    have htA_bounds : 0 ≤ tA ∧ tA ≤ 1 := by
      simp only [tA]; split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · have hAC : C < A := lt_of_le_of_ne (min_le_left A B) (Ne.symm h)
        have hAM : 0 < A - M := by linarith
        exact ⟨div_nonneg (by linarith) (le_of_lt hAM), (div_le_one hAM).mpr (by linarith)⟩
    have htB_bounds : 0 ≤ tB ∧ tB ≤ 1 := by
      simp only [tB]; split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · have hBC : C < B := lt_of_le_of_ne (min_le_right A B) (Ne.symm h)
        have hBM : 0 < B - M := by linarith
        exact ⟨div_nonneg (by linarith) (le_of_lt hBM), (div_le_one hBM).mpr (by linarith)⟩
    let a' : ℕ → ℝ := fun y => (1 - tA) * a y + tA * min (a y) (b y)
    let b' : ℕ → ℝ := fun y => (1 - tB) * b y + tB * min (a y) (b y)
    have ha'_sum : ∑ y ∈ U, a' y = C := by
      simp only [a', Finset.sum_add_distrib, ← Finset.mul_sum]
      change (1 - tA) * A + tA * M = C
      simp only [tA]; split_ifs with h
      · linarith
      · have hAC : C < A := lt_of_le_of_ne (min_le_left A B) (Ne.symm h)
        have hAM : A - M ≠ 0 := by linarith
        field_simp [hAM]; ring
    have hb'_sum : ∑ y ∈ U, b' y = C := by
      simp only [b', Finset.sum_add_distrib, ← Finset.mul_sum]
      change (1 - tB) * B + tB * M = C
      simp only [tB]; split_ifs with h
      · linarith
      · have hBC : C < B := lt_of_le_of_ne (min_le_right A B) (Ne.symm h)
        have hBM : B - M ≠ 0 := by linarith
        field_simp [hBM]; ring
    have ha'_nn : ∀ y, 0 ≤ a' y := fun y =>
      add_nonneg (mul_nonneg (by linarith [htA_bounds.2]) (ha_nn y))
        (mul_nonneg htA_bounds.1 (le_min (ha_nn y) (hb_nn y)))
    have hb'_nn : ∀ y, 0 ≤ b' y := fun y =>
      add_nonneg (mul_nonneg (by linarith [htB_bounds.2]) (hb_nn y))
        (mul_nonneg htB_bounds.1 (le_min (ha_nn y) (hb_nn y)))
    have ha'_le_a : ∀ y, a' y ≤ a y := fun y => by
      simp only [a']
      have := min_le_left (a y) (b y)
      nlinarith [htA_bounds.1]
    have hb'_le_b : ∀ y, b' y ≤ b y := fun y => by
      simp only [b']
      have := min_le_right (a y) (b y)
      nlinarith [htB_bounds.1]
    have hmin_le_a' : ∀ y, min (a y) (b y) ≤ a' y := fun y => by
      simp only [a']
      have := min_le_left (a y) (b y)
      nlinarith [htA_bounds.2]
    have hmin_le_b' : ∀ y, min (a y) (b y) ≤ b' y := fun y => by
      simp only [b']
      have := min_le_right (a y) (b y)
      nlinarith [htB_bounds.2]
    have ha'_le_eb' : ∀ y, a' y ≤ Real.exp ε * b' y := fun y => by
      calc a' y ≤ a y := ha'_le_a y
        _ ≤ Real.exp ε * min (a y) (b y) := by
            rw [mul_min_of_nonneg _ _ (Real.exp_nonneg ε)]
            exact le_min (by nlinarith [ha_nn y]) (ha_le_eb y)
        _ ≤ Real.exp ε * b' y := mul_le_mul_of_nonneg_left (hmin_le_b' y) (Real.exp_nonneg ε)
    have hb'_le_ea' : ∀ y, b' y ≤ Real.exp ε * a' y := fun y => by
      calc b' y ≤ b y := hb'_le_b y
        _ ≤ Real.exp ε * min (a y) (b y) := by
            rw [mul_min_of_nonneg _ _ (Real.exp_nonneg ε)]
            exact le_min (hb_le_ea y) (by nlinarith [hb_nn y])
        _ ≤ Real.exp ε * a' y := mul_le_mul_of_nonneg_left (hmin_le_a' y) (Real.exp_nonneg ε)
    have ha'_zero : ∀ y, y ∉ U → a' y = 0 := fun y hy => by
      simp [a', ha_zero y hy, hb_zero y hy]
    have hb'_zero : ∀ y, y ∉ U → b' y = 0 := fun y hy => by
      simp [b', ha_zero y hy, hb_zero y hy]
    let p' : FinDist :=
      { supp := U
        pmf := fun y => a' y / C
        nonneg := fun y => div_nonneg (ha'_nn y) (le_of_lt hC_pos)
        zero_of_not_mem := fun y hy => by simp [ha'_zero y hy]
        sum_eq_one := by rw [← Finset.sum_div, ha'_sum, div_self (ne_of_gt hC_pos)] }
    let q' : FinDist :=
      { supp := U
        pmf := fun y => b' y / C
        nonneg := fun y => div_nonneg (hb'_nn y) (le_of_lt hC_pos)
        zero_of_not_mem := fun y hy => by simp [hb'_zero y hy]
        sum_eq_one := by rw [← Finset.sum_div, hb'_sum, div_self (ne_of_gt hC_pos)] }
    have hp'_le : ∀ y, (1 - δ) * p'.pmf y ≤ p.pmf y := fun y => by
      have hle : (1 - δ) * (a' y / C) ≤ a' y := by
        rw [mul_div_assoc', div_le_iff₀ hC_pos]
        nlinarith [ha'_nn y]
      exact le_trans hle (le_trans (ha'_le_a y) (ha_le_p y))
    have hq'_le : ∀ y, (1 - δ) * q'.pmf y ≤ q.pmf y := fun y => by
      have hle : (1 - δ) * (b' y / C) ≤ b' y := by
        rw [mul_div_assoc', div_le_iff₀ hC_pos]
        nlinarith [hb'_nn y]
      exact le_trans hle (le_trans (hb'_le_b y) (hb_le_q y))
    let rp : FinDist :=
      { supp := U
        pmf := fun y => (p.pmf y - (1 - δ) * p'.pmf y) / δ
        nonneg := fun y => div_nonneg (sub_nonneg.mpr (hp'_le y)) (le_of_lt hδpos)
        zero_of_not_mem := fun y hy => by
          have hy' : y ∉ p.supp ∧ y ∉ q.supp := by simpa [U, Finset.mem_union, not_or] using hy
          simp [p.zero_of_not_mem y hy'.1, p'.zero_of_not_mem y hy]
        sum_eq_one := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
            p.sum_of_subset Finset.subset_union_left, p'.sum_eq_one]
          field_simp [ne_of_gt hδpos]; ring }
    let rq : FinDist :=
      { supp := U
        pmf := fun y => (q.pmf y - (1 - δ) * q'.pmf y) / δ
        nonneg := fun y => div_nonneg (sub_nonneg.mpr (hq'_le y)) (le_of_lt hδpos)
        zero_of_not_mem := fun y hy => by
          have hy' : y ∉ p.supp ∧ y ∉ q.supp := by simpa [U, Finset.mem_union, not_or] using hy
          simp [q.zero_of_not_mem y hy'.2, q'.zero_of_not_mem y hy]
        sum_eq_one := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
            q.sum_of_subset Finset.subset_union_right, q'.sum_eq_one]
          field_simp [ne_of_gt hδpos]; ring }
    refine ⟨p', q', rp, rq, ?_, ?_, ?_⟩
    · rw [isDP_zero_iff]
      intro y
      simp only [p', q']
      constructor
      · rw [mul_div_assoc', div_le_div_iff_of_pos_right hC_pos]; exact ha'_le_eb' y
      · rw [mul_div_assoc', div_le_div_iff_of_pos_right hC_pos]; exact hb'_le_ea' y
    · intro y; simp only [rp]; field_simp [ne_of_gt hδpos]; ring
    · intro y; simp only [rq]; field_simp [ne_of_gt hδpos]; ring

/-! ## Fully Adaptive Adversaries, Transcripts, and Stopped Trees -/

/-- A fully adaptive `(εᵢ, δᵢ)`-DP adversary. Histories `h : List ℕ` are stored in
reverse-chronological order (`y_t :: ... :: y_1 :: []`). -/
structure AdaptiveAdversary where
  param : List ℕ → Param
  p : List ℕ → FinDist
  q : List ℕ → FinDist
  isDP : ∀ h, IsDP (param h).eps (param h).delta (p h) (q h)

/-- Swap the two neighboring datasets `D₀` and `D₁`. -/
def AdaptiveAdversary.swap (A : AdaptiveAdversary) : AdaptiveAdversary where
  param := A.param
  p := A.q
  q := A.p
  isDP h := (A.isDP h).symm

/-- A pure-DP adaptive adversary has `δᵢ = 0` at every history. -/
def AdaptiveAdversary.IsPure (A : AdaptiveAdversary) : Prop :=
  ∀ h, (A.param h).delta = 0

/-- Chronological schedule `s₁:ₜ` realized along history `h`. -/
def sched (A : AdaptiveAdversary) : List ℕ → Schedule
  | [] => []
  | _ :: h => sched A h ++ [A.param h]

/-- Transcript probability under `P` (`D₀`). -/
def transP (A : AdaptiveAdversary) : List ℕ → ℝ
  | [] => 1
  | y :: h => transP A h * (A.p h).pmf y

/-- Transcript probability under `Q` (`D₁`). -/
def transQ (A : AdaptiveAdversary) : List ℕ → ℝ
  | [] => 1
  | y :: h => transQ A h * (A.q h).pmf y

lemma transP_nonneg (A : AdaptiveAdversary) (h : List ℕ) : 0 ≤ transP A h := by
  induction h with
  | nil => exact zero_le_one
  | cons y h ih => exact mul_nonneg ih ((A.p h).nonneg y)

lemma transQ_nonneg (A : AdaptiveAdversary) (h : List ℕ) : 0 ≤ transQ A h := by
  induction h with
  | nil => exact zero_le_one
  | cons y h ih => exact mul_nonneg ih ((A.q h).nonneg y)

lemma transP_swap (A : AdaptiveAdversary) (h : List ℕ) : transP A.swap h = transQ A h := by
  induction h with
  | nil => rfl
  | cons y h ih => simp only [transP, transQ, ih]; rfl

lemma transQ_swap (A : AdaptiveAdversary) (h : List ℕ) : transQ A.swap h = transP A h := by
  induction h with
  | nil => rfl
  | cons y h ih => simp only [transP, transQ, ih]; rfl

lemma sched_swap (A : AdaptiveAdversary) (h : List ℕ) : sched A.swap h = sched A h := by
  induction h with
  | nil => rfl
  | cons y h ih => simp only [sched, ih]; rfl

lemma sched_isPure_of_pure {A : AdaptiveAdversary} (hA : A.IsPure) (h : List ℕ) :
    (sched A h).IsPure := by
  induction h with
  | nil => intro p hp; simp [sched] at hp
  | cons y h ih =>
    intro p hp
    simp only [sched, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact ih p hp
    · exact hA h

/-- Joint support of all length-`T` histories of `A`. -/
def histSupp (A : AdaptiveAdversary) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | T + 1 =>
    (histSupp A T).biUnion (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h))

lemma mem_histSupp_length {A : AdaptiveAdversary} {T : ℕ} {h : List ℕ}
    (hh : h ∈ histSupp A T) : h.length = T := by
  induction T generalizing h with
  | zero =>
    simp only [histSupp, Finset.mem_singleton] at hh
    simp [hh]
  | succ T ih =>
    simp only [histSupp, Finset.mem_biUnion, Finset.mem_image] at hh
    rcases hh with ⟨h', hh', y, _, rfl⟩
    simp [ih hh']

lemma transP_zero_of_not_mem_histSupp {A : AdaptiveAdversary} {T : ℕ} {h : List ℕ}
    (hlen : h.length = T) (hh : h ∉ histSupp A T) : transP A h = 0 := by
  induction T generalizing h with
  | zero =>
    cases h with
    | nil => simp [histSupp] at hh
    | cons _ _ => simp at hlen
  | succ T ih =>
    cases h with
    | nil => simp at hlen
    | cons y h' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      by_cases hh' : h' ∈ histSupp A T
      · have hy : y ∉ (A.p h').supp ∪ (A.q h').supp := by
          intro hy
          apply hh
          simp only [histSupp, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨h', hh', y, hy, rfl⟩
        have hyp : y ∉ (A.p h').supp := fun h => hy (Finset.mem_union_left _ h)
        simp [transP, (A.p h').zero_of_not_mem y hyp]
      · simp [transP, ih hlen hh']

lemma histSupp_swap (A : AdaptiveAdversary) (T : ℕ) :
    histSupp A.swap T = histSupp A T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [histSupp]
    rw [ih]
    congr 1; funext h
    simp only [AdaptiveAdversary.swap, Finset.union_comm]

lemma transQ_zero_of_not_mem_histSupp {A : AdaptiveAdversary} {T : ℕ} {h : List ℕ}
    (hlen : h.length = T) (hh : h ∉ histSupp A T) : transQ A h = 0 := by
  have h1 := transP_zero_of_not_mem_histSupp (A := A.swap) hlen
  rw [histSupp_swap] at h1
  rw [← transP_swap]
  exact h1 hh

lemma sum_histSupp_transP (A : AdaptiveAdversary) (T : ℕ) :
    ∑ h ∈ histSupp A T, transP A h = 1 := by
  induction T with
  | zero => simp [histSupp, transP]
  | succ T ih =>
    unfold histSupp
    rw [Finset.sum_biUnion]
    · calc ∑ h ∈ histSupp A T, ∑ x ∈ ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h),
              transP A x
          = ∑ h ∈ histSupp A T, ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, transP A (y :: h) := by
            apply Finset.sum_congr rfl
            intro h _
            rw [Finset.sum_image]
            intro a _ b _ hab; exact (List.cons.inj hab).1
        _ = ∑ h ∈ histSupp A T, transP A h * ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, (A.p h).pmf y := by
            apply Finset.sum_congr rfl
            intro h _
            simp only [transP, Finset.mul_sum]
        _ = ∑ h ∈ histSupp A T, transP A h := by
            apply Finset.sum_congr rfl
            intro h _
            rw [(A.p h).sum_of_subset Finset.subset_union_left, mul_one]
        _ = 1 := ih
    · intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨y₁, _, rfl⟩
      rcases hx2 with ⟨y₂, _, h2⟩
      exact hne (List.cons.inj h2).2.symm

lemma sum_histSupp_transQ (A : AdaptiveAdversary) (T : ℕ) :
    ∑ h ∈ histSupp A T, transQ A h = 1 := by
  have := sum_histSupp_transP A.swap T
  rw [histSupp_swap] at this
  simpa [transP_swap] using this

/-- Cumulative privacy loss `L_t = log(P(h) / Q(h)) ∈ EReal` (with `⊤` on `Q`-null, `⊥` on `P`-null). -/
noncomputable def privLoss (A : AdaptiveAdversary) (h : List ℕ) : EReal :=
  let p := transP A h
  let q := transQ A h
  if p = 0 then
    if q = 0 then 0 else ⊥
  else
    if q = 0 then ⊤ else (Real.log (p / q) : EReal)

lemma privLoss_swap (A : AdaptiveAdversary) (h : List ℕ) :
    privLoss A.swap h = -(privLoss A h) := by
  unfold privLoss
  simp only [transP_swap, transQ_swap]
  by_cases hp : transP A h = 0 <;> by_cases hq : transQ A h = 0
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]
  · simp only [hp, hq, ↓reduceIte]
    rw [← EReal.coe_neg, ← Real.log_inv, inv_div]

lemma privLoss_gt_iff {A : AdaptiveAdversary} {h : List ℕ} (hp : 0 < transP A h) (u : ENNReal) :
    privLoss A h > (u : EReal) ↔ u ≠ ⊤ ∧ transP A h > Real.exp u.toReal * transQ A h := by
  have hp0 : transP A h ≠ 0 := ne_of_gt hp
  unfold privLoss
  simp only [hp0, ↓reduceIte]
  by_cases hu : u = ⊤
  · subst hu
    simp only [EReal.coe_ennreal_top, ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
    split_ifs <;> exact le_top
  · have hcast : (u : EReal) = (u.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hu]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hcast]
    simp only [ne_eq, hu, not_false_eq_true, true_and]
    by_cases hq : transQ A h = 0
    · simp [hq, hp]
    · have hqpos : 0 < transQ A h := lt_of_le_of_ne (transQ_nonneg A h) (Ne.symm hq)
      simp only [hq, ↓reduceIte, gt_iff_lt, EReal.coe_lt_coe_iff]
      rw [Real.lt_log_iff_exp_lt (div_pos hp hqpos), lt_div_iff₀ hqpos]

/-! ## Stopped Transcript Trees (`stoppedLeaves`) -/

/-- A stopping rule decides at each history `h` whether to halt immediately (`true`) or continue. -/
abbrev StoppingRule := List ℕ → Bool

/-- Prefix-free set of stopped leaves at horizon `T`. -/
def stoppedLeaves (A : AdaptiveAdversary) (stop : StoppingRule) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | T + 1 =>
    (stoppedLeaves A stop T).biUnion (fun h =>
      if stop h then {h}
      else ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h))

lemma stoppedLeaves_disjoint_step (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    ∀ h₁ ∈ stoppedLeaves A stop T, ∀ h₂ ∈ stoppedLeaves A stop T, h₁ ≠ h₂ →
      Disjoint
        (if stop h₁ then {h₁} else ((A.p h₁).supp ∪ (A.q h₁).supp).image (fun y => y :: h₁))
        (if stop h₂ then {h₂} else ((A.p h₂).supp ∪ (A.q h₂).supp).image (fun y => y :: h₂)) := by
  -- We prove prefix-freeness of `stoppedLeaves A stop T` first!
  have hpf : ∀ n, ∀ h₁ ∈ stoppedLeaves A stop n, ∀ h₂ ∈ stoppedLeaves A stop n,
      ∀ y, y :: h₁ ≠ h₂ := by
    intro n
    induction n with
    | zero =>
      intro h₁ h1 h₂ h2 y
      simp only [stoppedLeaves, Finset.mem_singleton] at h1 h2
      subst h1; subst h2; simp
    | succ n ih =>
      intro h₁ h1 h₂ h2 y
      simp only [stoppedLeaves, Finset.mem_biUnion] at h1 h2
      rcases h1 with ⟨p₁, hp1, h1⟩
      rcases h2 with ⟨p₂, hp2, h2⟩
      by_cases s₁ : stop p₁ = true <;> by_cases s₂ : stop p₂ = true
      · simp [s₁, s₂] at h1 h2
        rw [h1, h2]; exact ih p₁ hp1 p₂ hp2 y
      · simp [s₁, s₂] at h1 h2
        rcases h2 with ⟨y₂, _, rfl⟩
        rw [h1]
        intro heq
        have hp : p₁ = p₂ := (List.cons.inj heq).2
        subst hp
        exact s₂ s₁
      · simp [s₁, s₂] at h1 h2
        rcases h1 with ⟨y₁, _, rfl⟩
        rw [h2]
        have hlen_le : ∀ m, ∀ x ∈ stoppedLeaves A stop m, x.length ≤ m := by
          intro m
          induction m with
          | zero => intro x hx; simp [stoppedLeaves] at hx; simp [hx]
          | succ m ihm =>
            intro x hx
            simp only [stoppedLeaves, Finset.mem_biUnion] at hx
            rcases hx with ⟨p, hp, hx⟩
            split_ifs at hx
            · simp only [Finset.mem_singleton] at hx; rw [hx]; exact Nat.le_succ_of_le (ihm p hp)
            · simp only [Finset.mem_image] at hx
              rcases hx with ⟨z, _, rfl⟩; exact Nat.succ_le_succ (ihm p hp)
        have hlen_eq : ∀ m, ∀ x ∈ stoppedLeaves A stop m, stop x = false → x.length = m := by
          intro m
          induction m with
          | zero => intro x hx _; simp [stoppedLeaves] at hx; simp [hx]
          | succ m ihm =>
            intro x hx hsx
            simp only [stoppedLeaves, Finset.mem_biUnion] at hx
            rcases hx with ⟨p, hp, hx⟩
            split_ifs at hx with hsp
            · simp only [Finset.mem_singleton] at hx; subst hx; simp [hsp] at hsx
            · simp only [Finset.mem_image] at hx
              rcases hx with ⟨z, _, rfl⟩
              simp [ihm p hp (by cases h : stop p <;> simp_all)]
        have h1eq := hlen_eq n p₁ hp1 (by cases h : stop p₁ <;> simp_all)
        have h2le := hlen_le n p₂ hp2
        intro heq
        have := congrArg List.length heq
        simp [h1eq] at this
        omega
      · simp [s₁, s₂] at h1 h2
        rcases h1 with ⟨y₁, _, rfl⟩
        rcases h2 with ⟨y₂, _, rfl⟩
        intro heq
        exact ih p₁ hp1 p₂ hp2 y₁ (List.cons.inj heq).2
  intro h₁ hh1 h₂ hh2 hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  by_cases s₁ : stop h₁ = true <;> by_cases s₂ : stop h₂ = true
  · simp [s₁, s₂] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  · simp [s₁, s₂] at hx1 hx2
    rcases hx2 with ⟨y₂, _, rfl⟩
    exact hpf T h₂ hh2 h₁ hh1 y₂ hx1
  · simp [s₁, s₂] at hx1 hx2
    rcases hx1 with ⟨y₁, _, rfl⟩
    exact hpf T h₁ hh1 h₂ hh2 y₁ hx2
  · simp [s₁, s₂] at hx1 hx2
    rcases hx1 with ⟨y₁, _, rfl⟩
    rcases hx2 with ⟨y₂, _, h2⟩
    exact hne (List.cons.inj h2).2.symm

lemma sum_stoppedLeaves_transP (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    ∑ h ∈ stoppedLeaves A stop T, transP A h = 1 := by
  induction T with
  | zero => simp [stoppedLeaves, transP]
  | succ T ih =>
    unfold stoppedLeaves
    rw [Finset.sum_biUnion (stoppedLeaves_disjoint_step A stop T)]
    calc ∑ h ∈ stoppedLeaves A stop T,
          ∑ x ∈ (if stop h then {h} else ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)),
            transP A x
        = ∑ h ∈ stoppedLeaves A stop T, transP A h := by
          apply Finset.sum_congr rfl
          intro h _
          split_ifs
          · simp
          · rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
            simp only [transP, ← Finset.mul_sum]
            rw [(A.p h).sum_of_subset Finset.subset_union_left, mul_one]
      _ = 1 := ih

lemma stoppedLeaves_swap (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    stoppedLeaves A.swap stop T = stoppedLeaves A stop T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [stoppedLeaves]
    rw [ih]
    congr 1; funext h
    split_ifs
    · rfl
    · simp only [AdaptiveAdversary.swap, Finset.union_comm]

lemma sum_stoppedLeaves_transQ (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    ∑ h ∈ stoppedLeaves A stop T, transQ A h = 1 := by
  have := sum_stoppedLeaves_transP A.swap stop T
  rw [stoppedLeaves_swap] at this
  simpa [transP_swap] using this

/-! ## Four-Tier Privacy Odometer Hierarchy (Definition 1) -/

/-- A privacy odometer maps finite schedules to `[0, ∞]` (`ENNReal`), with `U([]) = 0`. -/
abbrev Odometer := Schedule → ENNReal

/-- **(D1)** One-sided unaugmented time-uniform privacy-loss odometer.
Quantifying over all `AdaptiveAdversary` automatically includes `(Q, P)` via `A.swap`. -/
def D1ValidOneSided (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary) (T : ℕ),
    ∑ h ∈ (histSupp A T).filter (fun h =>
      ∃ t ∈ Finset.Icc 1 T,
        privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal)),
      transP A h ≤ δ_g

/-- **(D1)** Two-sided unaugmented time-uniform privacy-loss odometer. -/
def D1ValidTwoSided (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary) (T : ℕ),
    ∑ h ∈ (histSupp A T).filter (fun h =>
      ∃ t ∈ Finset.Icc 1 T,
        privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal) ∨
        -(privLoss A (h.drop (T - t))) > (U (sched A (h.drop (T - t))) : EReal)),
      transP A h ≤ δ_g

/-- Pure-DP specialization of **(D1)** (one-sided). -/
def D1ValidPure (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary), A.IsPure → ∀ (T : ℕ),
    ∑ h ∈ (histSupp A T).filter (fun h =>
      ∃ t ∈ Finset.Icc 1 T,
        privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal)),
      transP A h ≤ δ_g

/-- A coupling of an adaptive adversary `A` into pure `(εᵢ, 0)`-DP components with
identical `Ber(1 - δᵢ)` survival indicators `Eᵢ`. -/
structure CoupledAdversary (A : AdaptiveAdversary) where
  decomp : ∀ h, PureDecomp (A.param h).eps (A.param h).delta (A.p h) (A.q h)

/-- Coupled augmented history `g : List (ℕ × Bool)` probability under `P̃`. -/
def coupledP {A : AdaptiveAdversary} (C : CoupledAdversary A) : List (ℕ × Bool) → ℝ
  | [] => 1
  | (y, b) :: g =>
    let h := g.map Prod.fst
    let δ := (A.param h).delta
    coupledP C g * (if b then (1 - δ) * (C.decomp h).p'.pmf y else δ * (C.decomp h).rp.pmf y)

/-- Coupled augmented history `g : List (ℕ × Bool)` probability under `Q̃`. -/
def coupledQ {A : AdaptiveAdversary} (C : CoupledAdversary A) : List (ℕ × Bool) → ℝ
  | [] => 1
  | (y, b) :: g =>
    let h := g.map Prod.fst
    let δ := (A.param h).delta
    coupledQ C g * (if b then (1 - δ) * (C.decomp h).q'.pmf y else δ * (C.decomp h).rq.pmf y)

/-- Pure-component product probability `∏ p'_i(y_i)` along transcript `h`. -/
def pureTransP {A : AdaptiveAdversary} (C : CoupledAdversary A) : List ℕ → ℝ
  | [] => 1
  | y :: h => pureTransP C h * (C.decomp h).p'.pmf y

/-- Pure-component product probability `∏ q'_i(y_i)` along transcript `h`. -/
def pureTransQ {A : AdaptiveAdversary} (C : CoupledAdversary A) : List ℕ → ℝ
  | [] => 1
  | y :: h => pureTransQ C h * (C.decomp h).q'.pmf y

/-- Coupled pure-component privacy loss `L̃_t = log(∏ p'_i / ∏ q'_i)` on `G_t`. -/
noncomputable def coupledPrivLoss {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (h : List ℕ) : EReal :=
  let p := pureTransP C h
  let q := pureTransQ C h
  if p = 0 then
    if q = 0 then 0 else ⊥
  else
    if q = 0 then ⊤ else (Real.log (p / q) : EReal)

/-- Support of length-`T` augmented histories `(Y_{1:T}, E_{1:T})`. -/
def coupledSupp {A : AdaptiveAdversary} (C : CoupledAdversary A) : ℕ → Finset (List (ℕ × Bool))
  | 0 => {[]}
  | T + 1 =>
    (coupledSupp C T).biUnion (fun g =>
      let h := g.map Prod.fst
      let d := C.decomp h
      let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
      (ys.image (fun y => (y, true) :: g)) ∪ (ys.image (fun y => (y, false) :: g)))

/-- Good coupling event `G_t = {E₁ = ... = Eₜ = true}`. -/
def allGood (g : List (ℕ × Bool)) : Bool :=
  g.all Prod.snd

/-- **(D3)** Coupled time-uniform odometer. -/
def D3Valid (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ A : AdaptiveAdversary, ∃ C : CoupledAdversary A, ∀ T : ℕ,
    ∑ g ∈ (coupledSupp C T).filter (fun g =>
      ∃ t ∈ Finset.Icc 1 T,
        let gt := g.drop (T - t)
        let ht := gt.map Prod.fst
        U (sched A ht) ≠ ⊤ ∧
          (allGood gt = false ∨ coupledPrivLoss C ht > (U (sched A ht) : EReal))),
      coupledP C g ≤ δ_g

/-- **(D2)** Stopping-time hockey-stick odometer (event form). -/
def D2Valid (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) (S : Finset (List ℕ)),
    S ⊆ stoppedLeaves A stop T →
    (∀ h ∈ S, U (sched A h) ≠ ⊤) →
    ∑ h ∈ S, transP A h - ∑ h ∈ S, Real.exp (U (sched A h)).toReal * transQ A h ≤ δ_g

/-- Pure-DP specialization of **(D2)**. -/
def D2ValidPure (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary), A.IsPure → ∀ (stop : StoppingRule) (T : ℕ) (S : Finset (List ℕ)),
    S ⊆ stoppedLeaves A stop T →
    (∀ h ∈ S, U (sched A h) ≠ ⊤) →
    ∑ h ∈ S, transP A h - ∑ h ∈ S, Real.exp (U (sched A h)).toReal * transQ A h ≤ δ_g

/-- Equivalence of **(D2)** with the hockey-stick expectation form
`∑_{h ∈ leaves} (1 - e^{U_h - L_h})_+ 1{U_h < ∞} P(h) ≤ δ_g`. -/
lemma d2Valid_iff_hs_expectation (δ_g : ℝ) (U : Odometer) :
    D2Valid δ_g U ↔
      ∀ (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ),
        ∑ h ∈ stoppedLeaves A stop T,
          (if U (sched A h) = ⊤ then 0
           else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) ≤ δ_g := by
  constructor
  · intro hD2 A stop T
    let S := (stoppedLeaves A stop T).filter (fun h =>
      U (sched A h) ≠ ⊤ ∧ Real.exp (U (sched A h)).toReal * transQ A h < transP A h)
    have hsub : S ⊆ stoppedLeaves A stop T := Finset.filter_subset _ _
    have hfin : ∀ h ∈ S, U (sched A h) ≠ ⊤ := fun h hh => (Finset.mem_filter.mp hh).2.1
    have hbound := hD2 A stop T S hsub hfin
    rw [← Finset.sum_sub_distrib] at hbound
    have heq : ∑ h ∈ stoppedLeaves A stop T,
        (if U (sched A h) = ⊤ then 0
         else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) =
        ∑ h ∈ S, (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) := by
      rw [← Finset.sum_filter_add_sum_filter_not (stoppedLeaves A stop T)
        (fun h => U (sched A h) ≠ ⊤ ∧ Real.exp (U (sched A h)).toReal * transQ A h < transP A h)]
      have hzero : ∑ h ∈ (stoppedLeaves A stop T).filter
          (fun h => ¬(U (sched A h) ≠ ⊤ ∧
            Real.exp (U (sched A h)).toReal * transQ A h < transP A h)),
          (if U (sched A h) = ⊤ then 0
           else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) = 0 := by
        apply Finset.sum_eq_zero
        intro h hh
        simp only [Finset.mem_filter, not_and, not_lt] at hh
        by_cases htop : U (sched A h) = ⊤
        · simp [htop]
        · simp only [htop, ↓reduceIte]
          exact max_eq_right (sub_nonpos.mpr (hh.2 htop))
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [Finset.mem_filter] at hh
      simp only [hh.2.1, ↓reduceIte]
      exact max_eq_left (sub_nonneg.mpr (le_of_lt hh.2.2))
    linarith
  · intro hHS A stop T S hsub hfin
    rw [← Finset.sum_sub_distrib]
    calc ∑ h ∈ S, (transP A h - Real.exp (U (sched A h)).toReal * transQ A h)
        ≤ ∑ h ∈ S, (if U (sched A h) = ⊤ then 0
            else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) := by
          apply Finset.sum_le_sum
          intro h hh
          simp only [hfin h hh, ↓reduceIte]
          exact le_max_left _ _
      _ ≤ ∑ h ∈ stoppedLeaves A stop T, (if U (sched A h) = ⊤ then 0
            else max (transP A h - Real.exp (U (sched A h)).toReal * transQ A h) 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro h _ _
          split_ifs
          · exact le_rfl
          · exact le_max_right _ _
      _ ≤ δ_g := hHS A stop T

/-- Truncated-view stopping rule: halt at `h` iff the next-round report `U_{t+1}` exceeds `ε_g`. -/
noncomputable def truncStop (U : Odometer) (A : AdaptiveAdversary) (ε_g : ℝ) : StoppingRule :=
  fun h => decide (U (sched A h ++ [A.param h]) > ENNReal.ofReal ε_g)

/-- **Truncated-View Odometer**: for every fixed `ε_g ≥ 0` and horizon `T`, the transcript
stopped before `U_t` exceeds `ε_g` satisfies `(ε_g, δ_g)`-DP. -/
def TruncatedViewValid (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ (A : AdaptiveAdversary) (ε_g : ℝ), 0 ≤ ε_g → ∀ (T : ℕ) (S : Finset (List ℕ)),
    S ⊆ stoppedLeaves A (truncStop U A ε_g) T →
    ∑ h ∈ S, transP A h ≤ Real.exp ε_g * ∑ h ∈ S, transQ A h + δ_g

/-! ## Non-Adaptive Optimal Composition (`OPT`, `OPT_pDP`) and Standard Mechanisms -/

/-- A non-adaptive product of mechanisms with schedule `s` is an adversary whose
parameters and conditional distributions depend only on the round index `h.length`. -/
def NonAdaptiveWithSchedule (A : AdaptiveAdversary) (s : Schedule) : Prop :=
  ∀ h, (hh : h.length < s.length) →
    A.param h = s[h.length]'hh ∧
    (∀ h', h'.length = h.length → A.p h' = A.p h ∧ A.q h' = A.q h)

/-- Optimal non-adaptive composition `OPT_{δ_g}(s)`. -/
noncomputable def OPT (δ_g : ℝ) (s : Schedule) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∀ A : AdaptiveAdversary, NonAdaptiveWithSchedule A s →
    ∀ S : Finset (List ℕ), S ⊆ histSupp A s.length →
      ∑ h ∈ S, transP A h ≤ Real.exp ε * ∑ h ∈ S, transQ A h + δ_g}

/-- Optimal non-adaptive pDP composition `OPT_{δ_g}^{pDP}(s)`. -/
noncomputable def OPT_pDP (δ_g : ℝ) (s : Schedule) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∀ A : AdaptiveAdversary, NonAdaptiveWithSchedule A s →
    ∑ h ∈ (histSupp A s.length).filter (fun h => privLoss A h > (ε : EReal)),
      transP A h ≤ δ_g}

/-- Binary randomized response `RR(ε)` on `{0, 1}` with `P(0) = Q(1) = e^ε / (1 + e^ε)`. -/
noncomputable def rrP (ε : ℝ) : FinDist :=
  FinDist.binary 0 1 (by decide) (Real.exp ε / (1 + Real.exp ε))
    (div_nonneg (Real.exp_nonneg ε) (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos ε]))

noncomputable def rrQ (ε : ℝ) : FinDist :=
  FinDist.binary 0 1 (by decide) (1 / (1 + Real.exp ε))
    (div_nonneg zero_le_one (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos ε]))

lemma rr_isDP {ε : ℝ} (hε : 0 ≤ ε) : IsDP ε 0 (rrP ε) (rrQ ε) := by
  rw [isDP_zero_iff]
  intro y
  have hpos : 0 < 1 + Real.exp ε := by positivity
  have h1 : 1 - Real.exp ε / (1 + Real.exp ε) = 1 / (1 + Real.exp ε) := by
    field_simp [ne_of_gt hpos]; ring
  have h2 : 1 - 1 / (1 + Real.exp ε) = Real.exp ε / (1 + Real.exp ε) := by
    field_simp [ne_of_gt hpos]; ring
  have hle : 1 ≤ Real.exp ε * Real.exp ε := by
    have := Real.one_le_exp hε; nlinarith
  simp only [rrP, rrQ, FinDist.binary]
  split_ifs with hy0 hy1
  · constructor
    · rw [mul_div_assoc', mul_one]
    · rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]; exact hle
  · rw [h1, h2]
    constructor
    · rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]; exact hle
    · rw [mul_div_assoc', mul_one]
  · simp

/-- Bit-reveal mechanism `(0, δ)` on `{0, 1, 2}`: `P = (δ, 0, 1 - δ)`, `Q = (0, δ, 1 - δ)`. -/
def bitRevealP (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : FinDist :=
  FinDist.threePoint δ 0 (1 - δ) h0 le_rfl (by linarith) (by ring)

def bitRevealQ (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : FinDist :=
  FinDist.threePoint 0 δ (1 - δ) le_rfl h0 (by linarith) (by ring)

lemma bitReveal_isDP {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsDP 0 δ (bitRevealP δ h0 h1) (bitRevealQ δ h0 h1) := by
  have hU : (bitRevealP δ h0 h1).supp ∪ (bitRevealQ δ h0 h1).supp = {0, 1, 2} := by
    simp [bitRevealP, bitRevealQ, FinDist.threePoint]
  constructor
  · unfold hockeyStick
    rw [hU]
    have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [bitRevealP, bitRevealQ, FinDist.threePoint, h0]
  · unfold hockeyStick
    have hU' : (bitRevealQ δ h0 h1).supp ∪ (bitRevealP δ h0 h1).supp = {0, 1, 2} := by
      simp [bitRevealP, bitRevealQ, FinDist.threePoint]
    rw [hU']
    have : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [bitRevealP, bitRevealQ, FinDist.threePoint, h0]

/-- Null mechanism `(0, 0)` (constant output `0`). -/
def nullDist : FinDist := FinDist.dirac 0

lemma null_isDP (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsDP ε δ nullDist nullDist := by
  have h1 : IsDP ε 0 nullDist nullDist := by
    rw [isDP_zero_iff]
    intro y
    have he := Real.one_le_exp hε
    simp only [nullDist, FinDist.dirac]
    split_ifs <;> constructor <;> linarith
  exact ⟨le_trans h1.1 hδ, le_trans h1.2 hδ⟩

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
