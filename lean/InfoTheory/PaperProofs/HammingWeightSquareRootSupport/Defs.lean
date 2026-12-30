import Mathlib.InformationTheory.Hamming
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Core Definitions for Square-Root Redundancy Savings of Hamming Weight FCCs

Defines the systematic function-correcting code (FCC) model for the binned Hamming weight
function `Δ_T(u) = ⌊wt(u) / T⌋`, the pairwise distance demand `D_T(u, v)`, the minimum
redundancy `r_T(k, t)`, the weighted Plotkin bound `B_T(k, t)`, and Hadamard matrices /
Hadamard orders.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.HammingWeightSquareRoot

/-- Hamming weight of a binary message `u : Fin k → Bool`. -/
def hammingWt {k : ℕ} (u : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => u i = true)).card

/-- Binned Hamming weight `Δ_T(u) = ⌊wt(u) / T⌋`. -/
def binnedWt {k : ℕ} (T : ℕ) (u : Fin k → Bool) : ℕ :=
  hammingWt u / T

/-- Pairwise parity distance requirement
    `D_T(u, v) = 1_{Δ_T(u) ≠ Δ_T(v)} · [2t + 1 - d(u, v)]_+`. -/
def demandT {k : ℕ} (t T : ℕ) (u v : Fin k → Bool) : ℕ :=
  if binnedWt T u ≠ binnedWt T v then (2 * t + 1) - hammingDist u v else 0

/-- A systematic parity encoder `p : (Fin k → Bool) → (Fin r → Bool)` is a valid
    `t`-error-correcting FCC for `Δ_T` iff `d(p(u), p(v)) ≥ D_T(u, v)` for all `u, v`. -/
def IsValidFCC (k t T r : ℕ) (p : (Fin k → Bool) → (Fin r → Bool)) : Prop :=
  ∀ u v : Fin k → Bool, demandT t T u v ≤ hammingDist (p u) (p v)

/-- Equivalent total-distance characterization: whenever `Δ_T(u) ≠ Δ_T(v)`,
    `d(u, v) + d(p(u), p(v)) ≥ 2t + 1`. -/
theorem isValidFCC_iff_totalDist (k t T r : ℕ) (p : (Fin k → Bool) → (Fin r → Bool)) :
    IsValidFCC k t T r p ↔
      ∀ u v : Fin k → Bool,
        binnedWt T u ≠ binnedWt T v → 2 * t + 1 ≤ hammingDist u v + hammingDist (p u) (p v) := by
  constructor
  · intro h u v hne
    have h1 := h u v
    unfold demandT at h1
    simp [hne] at h1
    omega
  · intro h u v
    unfold demandT
    split_ifs with hne
    · have h1 := h u v hne
      omega
    · exact Nat.zero_le _

/-- Every `(k, t, T)` admits a valid systematic FCC (e.g. unary encoding of `Δ_T(u)`
    repeated `2t + 1` times). -/
theorem exists_validFCC (k t T : ℕ) :
    ∃ r : ℕ, ∃ p : (Fin k → Bool) → (Fin r → Bool), IsValidFCC k t T r p := by
  let M := k + 1
  let r := (2 * t + 1) * M
  refine ⟨r, fun u idx => decide (idx.val % M < binnedWt T u), ?_⟩
  rw [isValidFCC_iff_totalDist]
  intro u v hne
  suffices hpar : 2 * t + 1 ≤ hammingDist (fun idx : Fin r => decide (idx.val % M < binnedWt T u))
      (fun idx : Fin r => decide (idx.val % M < binnedWt T v)) by omega
  have hwt_le : ∀ w : Fin k → Bool, binnedWt T w ≤ k := by
    intro w
    calc binnedWt T w = hammingWt w / T := rfl
      _ ≤ hammingWt w := Nat.div_le_self _ _
      _ ≤ k := by
        unfold hammingWt
        calc (Finset.univ.filter (fun i : Fin k => w i = true)).card
            ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = k := by simp
  -- Pick `m = min (binnedWt T u) (binnedWt T v) < M`; then `m` separates `u` and `v`.
  let m := min (binnedWt T u) (binnedWt T v)
  have hm_lt : m < M := by
    have : binnedWt T u ≤ k := hwt_le u
    omega
  have hsep : decide (m < binnedWt T u) ≠ decide (m < binnedWt T v) := by
    intro heq
    have hlt_iff : m < binnedWt T u ↔ m < binnedWt T v := by
      simpa using congrArg (· = true) heq
    rcases lt_trichotomy (binnedWt T u) (binnedWt T v) with hlt | heq' | hgt
    · have hm_eq : m = binnedWt T u := min_eq_left (le_of_lt hlt)
      rw [hm_eq] at hlt_iff
      exact (lt_irrefl _) (hlt_iff.mpr hlt)
    · exact hne heq'
    · have hm_eq : m = binnedWt T v := min_eq_right (le_of_lt hgt)
      rw [hm_eq] at hlt_iff
      exact (lt_irrefl _) (hlt_iff.mp hgt)
  -- For each `q ∈ Fin (2 * t + 1)`, position `q * M + m` differs between `p u` and `p v`.
  let f : Fin (2 * t + 1) → Fin r := fun q =>
    ⟨q.val * M + m, by
      have hq : q.val + 1 ≤ 2 * t + 1 := q.isLt
      have : q.val * M + m < (q.val + 1) * M := by nlinarith
      have : (q.val + 1) * M ≤ (2 * t + 1) * M := Nat.mul_le_mul_right M hq
      omega⟩
  have hf_inj : Function.Injective f := by
    intro q1 q2 hq
    have hval : q1.val * M + m = q2.val * M + m := congrArg Fin.val hq
    have hmul : q1.val * M = q2.val * M := Nat.add_right_cancel hval
    have hMpos : 0 < M := Nat.succ_pos k
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hMpos hmul)
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter (fun idx : Fin r =>
        decide (idx.val % M < binnedWt T u) ≠ decide (idx.val % M < binnedWt T v)) := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨q, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (q.val * M + m) % M = m := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
    simpa [f, hmod] using hsep
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [hammingDist] using hcard

/-- Minimum redundancy `r_T(k, t)` in bits for recovering `Δ_T` under at most `t` errors. -/
def minRedundancy (k t T : ℕ) : ℕ :=
  Nat.find (exists_validFCC k t T)

theorem minRedundancy_spec (k t T : ℕ) :
    ∃ p : (Fin k → Bool) → (Fin (minRedundancy k t T) → Bool),
      IsValidFCC k t T (minRedundancy k t T) p :=
  Nat.find_spec (exists_validFCC k t T)

theorem minRedundancy_le {k t T r : ℕ} (p : (Fin k → Bool) → (Fin r → Bool))
    (hp : IsValidFCC k t T r p) : minRedundancy k t T ≤ r :=
  Nat.find_min' (exists_validFCC k t T) ⟨p, hp⟩

/-- A probability distribution on `Fin k → Bool`. -/
def IsProbDist {k : ℕ} (μ : (Fin k → Bool) → ℝ) : Prop :=
  (∀ u, 0 ≤ μ u) ∧ ∑ u : Fin k → Bool, μ u = 1

/-- Twice the expected pairwise distance requirement `2 E[D_T(U, V)]` for i.i.d. `U, V ~ μ`. -/
def weightedPlotkinObj {k : ℕ} (t T : ℕ) (μ : (Fin k → Bool) → ℝ) : ℝ :=
  2 * ∑ u : Fin k → Bool, ∑ v : Fin k → Bool, μ u * μ v * (demandT t T u v : ℝ)

/-- Optimal weighted Plotkin lower bound `B_T(k, t) := sup_μ 2 E[D_T(U, V)]`. -/
def plotkinBound (k t T : ℕ) : ℝ :=
  sSup { x : ℝ | ∃ μ : (Fin k → Bool) → ℝ, IsProbDist μ ∧ x = weightedPlotkinObj t T μ }

theorem weightedPlotkinObj_le_of_validFCC {k t T r : ℕ}
    (p : (Fin k → Bool) → (Fin r → Bool)) (hp : IsValidFCC k t T r p)
    (μ : (Fin k → Bool) → ℝ) (hμ : IsProbDist μ) :
    weightedPlotkinObj t T μ ≤ (r : ℝ) := by
  unfold weightedPlotkinObj
  -- Step 1: Bound `D_T(u, v) ≤ d(p u, p v)`.
  have h1 : ∑ u : Fin k → Bool, ∑ v : Fin k → Bool, μ u * μ v * (demandT t T u v : ℝ) ≤
      ∑ u : Fin k → Bool, ∑ v : Fin k → Bool, μ u * μ v * (hammingDist (p u) (p v) : ℝ) := by
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    apply mul_le_mul_of_nonneg_left
    · exact Nat.cast_le.mpr (hp u v)
    · exact mul_nonneg (hμ.1 u) (hμ.1 v)
  -- Step 2: Expand `hammingDist (p u) (p v)` over coordinates `j : Fin r`.
  have h2 : ∑ u : Fin k → Bool, ∑ v : Fin k → Bool, μ u * μ v * (hammingDist (p u) (p v) : ℝ) =
      ∑ j : Fin r, ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
        μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0) := by
    have hexp : ∀ u v : Fin k → Bool,
        (hammingDist (p u) (p v) : ℝ) = ∑ j : Fin r, (if p u j ≠ p v j then (1 : ℝ) else 0) := by
      intro u v
      rw [hammingDist, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro j _
      by_cases h : p u j ≠ p v j <;> simp [h]
    simp_rw [hexp, Finset.mul_sum]
    calc ∑ u : Fin k → Bool, ∑ v : Fin k → Bool, ∑ j : Fin r,
            μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0)
        = ∑ u : Fin k → Bool, ∑ j : Fin r, ∑ v : Fin k → Bool,
            μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro u _
          exact Finset.sum_comm
      _ = ∑ j : Fin r, ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
            μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0) := Finset.sum_comm
  -- Step 3: For each coordinate `j`, the inner double sum equals `2 * q_j * (1 - q_j) ≤ 1 / 2`.
  have h3 : ∀ j : Fin r,
      ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
        μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) := by
    intro j
    let q : ℝ := ∑ u ∈ Finset.univ.filter (fun u => p u j = true), μ u
    let q' : ℝ := ∑ u ∈ Finset.univ.filter (fun u => p u j = false), μ u
    have hqq' : q + q' = 1 := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => p u j = true) μ
      have hnot : Finset.univ.filter (fun u => ¬ p u j = true) =
          Finset.univ.filter (fun u => p u j = false) := by
        ext u; cases p u j <;> simp
      rw [hnot, hμ.2] at this
      exact this
    have hpair : ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
        μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0) = 2 * q * q' := by
      have hsplit : ∀ u v : Fin k → Bool,
          μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0) =
          (if p u j = true then μ u else 0) * (if p v j = false then μ v else 0) +
          (if p u j = false then μ u else 0) * (if p v j = true then μ v else 0) := by
        intro u v
        cases hpu : p u j <;> cases hpv : p v j <;> simp
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.sum_filter]
      ring
    rw [hpair]
    have hsq : 0 ≤ (q - q') ^ 2 := sq_nonneg _
    nlinarith
  have h4 : ∑ j : Fin r, ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
      μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0) ≤ (r : ℝ) / 2 := by
    calc ∑ j : Fin r, ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
          μ u * μ v * (if p u j ≠ p v j then (1 : ℝ) else 0)
        ≤ ∑ _j : Fin r, (1 / 2 : ℝ) := Finset.sum_le_sum (fun j _ => h3 j)
      _ = (r : ℝ) / 2 := by simp [div_eq_mul_inv]
  linarith

/-- Equation (3) of the paper: `r_T(k, t) ≥ B_T(k, t)`. -/
theorem plotkinBound_le_minRedundancy (k t T : ℕ) :
    plotkinBound k t T ≤ (minRedundancy k t T : ℝ) := by
  obtain ⟨p, hp⟩ := minRedundancy_spec k t T
  unfold plotkinBound
  apply csSup_le
  · refine ⟨weightedPlotkinObj t T (fun u => if u = (fun _ => false) then 1 else 0),
      fun u => if u = (fun _ => false) then 1 else 0, ⟨?_, ?_⟩, rfl⟩
    · intro u; dsimp; split_ifs <;> norm_num
    · simp
  · rintro x ⟨μ, hμ, rfl⟩
    exact weightedPlotkinObj_le_of_validFCC p hp μ hμ

theorem weightedPlotkinObj_le_plotkinBound {k t T : ℕ}
    (μ : (Fin k → Bool) → ℝ) (hμ : IsProbDist μ) :
    weightedPlotkinObj t T μ ≤ plotkinBound k t T := by
  unfold plotkinBound
  apply le_csSup
  · obtain ⟨p, hp⟩ := minRedundancy_spec k t T
    exact ⟨(minRedundancy k t T : ℝ), by
      rintro x ⟨ν, hν, rfl⟩
      exact weightedPlotkinObj_le_of_validFCC p hp ν hν⟩
  · exact ⟨μ, hμ, rfl⟩

/-- Nested representative `1^w 0^{k-w}` of Hamming weight `w` (for `w ≤ k`). -/
def nestedRep (k w : ℕ) : Fin k → Bool :=
  fun i => decide (i.val < w)

theorem hammingWt_nestedRep {k w : ℕ} (hw : w ≤ k) :
    hammingWt (nestedRep k w) = w := by
  unfold hammingWt nestedRep
  have hcard : (Finset.univ.filter (fun i : Fin k => decide (i.val < w) = true)).card =
      (Finset.range w).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      exact Finset.mem_range.mpr hi
    · intro i1 _ i2 _ h
      exact Fin.ext h
    · intro n hn
      have hnw : n < w := Finset.mem_range.mp hn
      refine ⟨⟨n, lt_of_lt_of_le hnw hw⟩, ?_, rfl⟩
      simp [hnw]
  rw [hcard, Finset.card_range]

/-- Symmetric distance between natural numbers: `|a - b|`. -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem natDist_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : natDist a b = b - a := by
  unfold natDist; omega

theorem natDist_eq_sub_of_le_right {a b : ℕ} (h : b ≤ a) : natDist a b = a - b := by
  unfold natDist; omega

theorem hammingDist_nestedRep {k w₁ w₂ : ℕ} (hw₁ : w₁ ≤ k) (hw₂ : w₂ ≤ k) :
    hammingDist (nestedRep k w₁) (nestedRep k w₂) = natDist w₁ w₂ := by
  have hsym : ∀ a b : ℕ, a ≤ b → b ≤ k →
      hammingDist (nestedRep k a) (nestedRep k b) = b - a := by
    intro a b hab hbk
    unfold hammingDist nestedRep
    have hcard : (Finset.univ.filter (fun i : Fin k => decide (i.val < a) ≠ decide (i.val < b))).card =
        (Finset.Ico a b).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_Ico]
        by_contra hnot
        apply hi
        by_cases h1 : i.val < a
        · have h2 : i.val < b := lt_of_lt_of_le h1 hab
          simp [h1, h2]
        · have h2 : ¬ i.val < b := by omega
          simp [h1, h2]
      · intro i1 _ i2 _ h
        exact Fin.ext h
      · intro n hn
        rw [Finset.mem_Ico] at hn
        refine ⟨⟨n, lt_of_lt_of_le hn.2 hbk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ¬ n < a := not_lt.mpr hn.1
        simp [h1, hn.2]
    rw [hcard, Nat.card_Ico]
  rcases le_total w₁ w₂ with h | h
  · rw [hsym w₁ w₂ h hw₂, natDist_eq_sub_of_le h]
  · rw [hammingDist_comm, hsym w₂ w₁ h hw₁, natDist_eq_sub_of_le_right h]

/-- Difference of Hamming weights is bounded by Hamming distance: `|wt(u) - wt(v)| ≤ d(u, v)`. -/
theorem natDist_hammingWt_le_hammingDist {k : ℕ} (u v : Fin k → Bool) :
    natDist (hammingWt u) (hammingWt v) ≤ hammingDist u v := by
  have h1 : ∀ a b : Fin k → Bool, hammingWt a ≤ hammingWt b + hammingDist a b := by
    intro a b
    unfold hammingWt hammingDist
    have hsub : Finset.univ.filter (fun i : Fin k => a i = true) ⊆
        Finset.univ.filter (fun i : Fin k => b i = true) ∪
        Finset.univ.filter (fun i : Fin k => a i ≠ b i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases hb : b i = true
      · exact Or.inl hb
      · exact Or.inr (by rw [hi]; exact fun h => hb h.symm)
    calc (Finset.univ.filter (fun i : Fin k => a i = true)).card
        ≤ (Finset.univ.filter (fun i : Fin k => b i = true) ∪
            Finset.univ.filter (fun i : Fin k => a i ≠ b i)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun i : Fin k => b i = true)).card +
            (Finset.univ.filter (fun i : Fin k => a i ≠ b i)).card := Finset.card_union_le _ _
  have ha := h1 u v
  have hb := h1 v u
  rw [hammingDist_comm] at hb
  unfold natDist
  omega

/-- Systematic distance lower bound for distinct bins: if `Δ_T(u) ≠ Δ_T(v)`, then
    `d(u, v) ≥ T * (|Δ_T(u) - Δ_T(v)| - 1) + 1`. -/
theorem hammingDist_ge_of_binnedWt_ne {k T : ℕ} (hT : 0 < T) (u v : Fin k → Bool)
    (hne : binnedWt T u ≠ binnedWt T v) :
    T * (natDist (binnedWt T u) (binnedWt T v) - 1) + 1 ≤ hammingDist u v := by
  have hwt := natDist_hammingWt_le_hammingDist u v
  have hstep : ∀ a b : ℕ, a / T < b / T → T * (b / T - a / T - 1) + 1 ≤ b - a := by
    intro a b hlt
    have ha : a < T * (a / T + 1) := by
      have := Nat.div_add_mod a T
      have hmod := Nat.mod_lt a hT
      nlinarith
    have hb : T * (b / T) ≤ b := Nat.mul_div_le b T
    have hdiff : a / T + 1 ≤ b / T := hlt
    have : T * (b / T - a / T - 1) + T * (a / T + 1) = T * (b / T) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  unfold binnedWt at hne ⊢
  rcases lt_trichotomy (hammingWt u / T) (hammingWt v / T) with hlt | heq | hgt
  · have h1 := hstep (hammingWt u) (hammingWt v) hlt
    have hdist : natDist (hammingWt u / T) (hammingWt v / T) = hammingWt v / T - hammingWt u / T :=
      natDist_eq_sub_of_le (le_of_lt hlt)
    have hle : hammingWt u ≤ hammingWt v := by
      by_contra h
      exact not_le_of_gt hlt (Nat.div_le_div_right (le_of_lt (lt_of_not_ge h)))
    have hdist2 : natDist (hammingWt u) (hammingWt v) = hammingWt v - hammingWt u :=
      natDist_eq_sub_of_le hle
    rw [hdist]
    rw [hdist2] at hwt
    omega
  · exact absurd heq hne
  · have h1 := hstep (hammingWt v) (hammingWt u) hgt
    have hdist : natDist (hammingWt u / T) (hammingWt v / T) = hammingWt u / T - hammingWt v / T :=
      natDist_eq_sub_of_le_right (le_of_lt hgt)
    have hle : hammingWt v ≤ hammingWt u := by
      by_contra h
      exact not_le_of_gt hgt (Nat.div_le_div_right (le_of_lt (lt_of_not_ge h)))
    have hdist2 : natDist (hammingWt u) (hammingWt v) = hammingWt u - hammingWt v :=
      natDist_eq_sub_of_le_right hle
    rw [hdist]
    rw [hdist2] at hwt
    omega

/-- A Hadamard matrix of order `h` is a `±1` matrix with mutually orthogonal rows. -/
def IsHadamardMatrix {h : ℕ} (H : Fin h → Fin h → ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → ∑ c : Fin h, H i c * H j c = 0)

/-- A positive integer `h` is a Hadamard order if there exists an order-`h` Hadamard matrix. -/
def IsHadamardOrder (h : ℕ) : Prop :=
  0 < h ∧ ∃ H : Fin h → Fin h → ℤ, IsHadamardMatrix H

theorem IsHadamardMatrix.row_dot_self {h : ℕ} {H : Fin h → Fin h → ℤ}
    (hH : IsHadamardMatrix H) (i : Fin h) :
    ∑ c : Fin h, H i c * H i c = (h : ℤ) := by
  have h1 : ∀ c : Fin h, H i c * H i c = 1 := by
    intro c
    rcases hH.1 i c with h | h <;> simp [h]
  simp [h1]

end InfoTheory.PaperProofs.HammingWeightSquareRoot
