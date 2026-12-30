import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs

/-!
# Section III-A, Lemma 1: Bellman Potential, Convexity, and Crossing-Edge Margin

This file proves Lemma 1 (`lem:bellman-margin`):
1. Finiteness `|V_i| = O_q((1 + i) x_i)`, `V_0 = 0`, Bellman recursion `V_i = sup_{j > i} F_j(x_i)`,
   `σ_{ij} ≥ 0`, and the slack telescoping identity for finite-mean schedules and DAG flows.
2. Strict convexity of `g_l(x) = F_l(x) - x ln x`, convexity of the piecewise-linear interpolation
   of `Φ_i = V_i - x_i ln x_i` on `{x_i}`, and the uniform secant jump `L_{hj} - L_{jk} ≥ a`.
3. Quantitative crossing-edge margin: for every `0 ≤ i < h < j < k`,
   `max(σ_{ik}, σ_{hj}) > τ_j = a q^2 x_j / (4 (1 + r))`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Continuation Values and Bellman Potential -/

/-- Strictly increasing infinite continuation starting at node `i`: `s 0 = i`, `StrictMono s`. -/
structure Continuation (i : ℕ) where
  s : ℕ → ℕ
  start_eq : s 0 = i
  strictMono : StrictMono s

namespace Continuation

/-- Finite-mean condition for a continuation starting at `i`. -/
def FiniteMean (q : ℝ) {i : ℕ} (C : Continuation i) : Prop :=
  Summable (fun k : ℕ => (C.s (k + 1) : ℝ) * edgeWeight q (C.s k) (C.s (k + 1)))

/-- Continuation reward `∑_{k ≥ 0} w_{s_k, s_{k+1}} (ln w_{s_k, s_{k+1}} + z_{s_{k+1}})`. -/
def reward (q : ℝ) (z : ℕ → ℝ) {i : ℕ} (C : Continuation i) : ℝ :=
  ∑' k : ℕ, edgeWeight q (C.s k) (C.s (k + 1)) *
    (Real.log (edgeWeight q (C.s k) (C.s (k + 1))) + z (C.s (k + 1)))

/-- Unit-step continuation `s_k = i + k`. -/
def unitStep (i : ℕ) : Continuation i where
  s k := i + k
  start_eq := by simp
  strictMono := fun a b hab => by dsimp; omega

/-- Prepending edge `(i, j)` (`i < j`) to a continuation from `j`. -/
def cons {i j : ℕ} (hij : i < j) (C : Continuation j) : Continuation i where
  s k := match k with
    | 0 => i
    | k + 1 => C.s k
  start_eq := rfl
  strictMono := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        dsimp
        have h1 : C.s 0 ≤ C.s b' := C.strictMono.monotone (Nat.zero_le b')
        rw [C.start_eq] at h1
        omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        dsimp
        exact C.strictMono (by omega)

/-- Tail continuation obtained by dropping the first step `s 0 = i`. -/
def tail {i : ℕ} (C : Continuation i) : Continuation (C.s 1) where
  s k := C.s (k + 1)
  start_eq := rfl
  strictMono := fun a b hab => C.strictMono (by omega)

end Continuation

/-- Optimal continuation value `V_i` (Eq. (12) of the paper). -/
def bellmanV (q : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ C : Continuation i, C.FiniteMean q ∧ v = C.reward q z }

/-! ### 2. Convexity of `g_l(x) = F_l(x) - x ln x` and Secant Jump `L_{hj} - L_{jk} ≥ a` -/

/-- Auxiliary shifted branch function `g_l(x) = F_l(x) - x ln x`. -/
def shiftedBranch (q : ℝ) (V z : ℕ → ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  branchF q V z l x - x * Real.log x

/-- Derivative of `g_l(x)` for `x > x_l`: `g_l'(x) = ln(x - x_l) - ln x + z_l`. -/
lemma hasDerivAt_shiftedBranch {q : ℝ} (hq1 : q < 1) (V z : ℕ → ℝ) (l : ℕ)
    {x : ℝ} (hx : xGrid q l < x) :
    HasDerivAt (shiftedBranch q V z l) (Real.log (x - xGrid q l) - Real.log x + z l) x := by
  have hxpos : 0 < x := lt_trans (xGrid_pos hq1 l) hx
  have hsubpos : 0 < x - xGrid q l := by linarith
  have h1 : HasDerivAt (fun t => t - xGrid q l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun t => Real.log (t - xGrid q l) + z l) ((x - xGrid q l)⁻¹) x := by
    have hlog := (Real.hasDerivAt_log hsubpos.ne').comp x h1
    simpa using hlog.add_const (z l)
  have h3 : HasDerivAt (fun t => (t - xGrid q l) * (Real.log (t - xGrid q l) + z l))
      (1 * (Real.log (x - xGrid q l) + z l) + (x - xGrid q l) * (x - xGrid q l)⁻¹) x :=
    h1.mul h2
  have h4 : HasDerivAt (fun t => branchF q V z l t)
      (1 * (Real.log (x - xGrid q l) + z l) + (x - xGrid q l) * (x - xGrid q l)⁻¹) x := by
    unfold branchF
    simpa using h3.const_add (V l)
  have h5 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hxpos.ne')
  have h6 := h4.sub h5
  have hfun : shiftedBranch q V z l =
      (fun t => branchF q V z l t) - (fun t => t * Real.log t) := rfl
  rw [hfun]
  convert h6 using 1
  field_simp [hxpos.ne', hsubpos.ne']
  ring

/-- `g_l` is strictly convex on `[x_l, ∞)` when `x_l > 0`: for `x_l ≤ a < b < c`,
`(g_l b - g_l a)/(b - a) < (g_l c - g_l b)/(c - b)`. -/
lemma shiftedBranch_secant_lt {q : ℝ} (hq1 : q < 1) (V z : ℕ → ℝ) (l : ℕ)
    {a b c : ℝ} (hla : xGrid q l ≤ a) (hab : a < b) (hbc : b < c) :
    (shiftedBranch q V z l b - shiftedBranch q V z l a) / (b - a) <
      (shiftedBranch q V z l c - shiftedBranch q V z l b) / (c - b) := by
  have hxlpos : 0 < xGrid q l := xGrid_pos hq1 l
  have hcont : ContinuousOn (shiftedBranch q V z l) (Set.Ici (xGrid q l)) := by
    have hc1 : Continuous (fun t => (t - xGrid q l) * Real.log (t - xGrid q l)) :=
      Real.continuous_mul_log.comp (continuous_id.sub continuous_const)
    have hc2 : Continuous (fun t => (t - xGrid q l) * z l) :=
      (continuous_id.sub continuous_const).mul continuous_const
    have hc3 : Continuous (fun t => t * Real.log t) := Real.continuous_mul_log
    have heq : shiftedBranch q V z l = fun t =>
        V l + ((t - xGrid q l) * Real.log (t - xGrid q l) + (t - xGrid q l) * z l) - t * Real.log t := by
      ext t; unfold shiftedBranch branchF; ring
    rw [heq]
    exact ((continuous_const.add (hc1.add hc2)).sub hc3).continuousOn
  -- Apply MVT on [a, b] and [b, c]
  have hcont_ab : ContinuousOn (shiftedBranch q V z l) (Set.Icc a b) :=
    hcont.mono (fun t ht => le_trans hla ht.1)
  have hcont_bc : ContinuousOn (shiftedBranch q V z l) (Set.Icc b c) :=
    hcont.mono (fun t ht => le_trans (le_trans hla hab.le) ht.1)
  obtain ⟨ξ₁, hξ₁, hmv₁⟩ := exists_hasDerivAt_eq_slope (shiftedBranch q V z l)
    (fun t => Real.log (t - xGrid q l) - Real.log t + z l) hab hcont_ab
    (fun t ht => hasDerivAt_shiftedBranch hq1 V z l (lt_of_le_of_lt hla ht.1))
  obtain ⟨ξ₂, hξ₂, hmv₂⟩ := exists_hasDerivAt_eq_slope (shiftedBranch q V z l)
    (fun t => Real.log (t - xGrid q l) - Real.log t + z l) hbc hcont_bc
    (fun t ht => hasDerivAt_shiftedBranch hq1 V z l (lt_of_le_of_lt (le_trans hla hab.le) ht.1))
  rw [← hmv₁, ← hmv₂]
  -- Since ξ₁ < b < ξ₂, 1 - x_l / ξ₁ < 1 - x_l / ξ₂, so log(ξ₁ - x_l) - log ξ₁ < log(ξ₂ - x_l) - log ξ₂
  have hξ₁_gt : xGrid q l < ξ₁ := lt_of_le_of_lt hla hξ₁.1
  have hξ₂_gt : xGrid q l < ξ₂ := lt_of_le_of_lt (le_trans hla hab.le) hξ₂.1
  have hξ₁_pos : 0 < ξ₁ := lt_trans hxlpos hξ₁_gt
  have hξ₂_pos : 0 < ξ₂ := lt_trans hxlpos hξ₂_gt
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
  have h1 : Real.log (ξ₁ - xGrid q l) - Real.log ξ₁ = Real.log (1 - xGrid q l / ξ₁) := by
    rw [← Real.log_div (by linarith) hξ₁_pos.ne']
    congr 1; field_simp [hξ₁_pos.ne']
  have h2 : Real.log (ξ₂ - xGrid q l) - Real.log ξ₂ = Real.log (1 - xGrid q l / ξ₂) := by
    rw [← Real.log_div (by linarith) hξ₂_pos.ne']
    congr 1; field_simp [hξ₂_pos.ne']
  rw [h1, h2]
  have hdiv_lt : xGrid q l / ξ₂ < xGrid q l / ξ₁ :=
    div_lt_div_of_pos_left hxlpos hξ₁_pos hξ₁_lt_ξ₂
  have hpos1 : 0 < 1 - xGrid q l / ξ₁ := by
    rw [sub_pos, div_lt_one hξ₁_pos]; exact hξ₁_gt
  have hlog_lt : Real.log (1 - xGrid q l / ξ₁) < Real.log (1 - xGrid q l / ξ₂) :=
    Real.log_lt_log hpos1 (by linarith)
  linarith

/-- Adjacent secant slopes of `Φ_i = V_i - x_i ln x_i` strictly decrease in `i` (i.e., increase in `x_i`):
`(Φ_{i-1} - Φ_i) / (x_{i-1} - x_i) > (Φ_i - Φ_{i+1}) / (x_i - x_{i+1})`. -/
lemma phi_adj_secant_strict {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V z i j)
    (htight : ∀ i, 1 ≤ i → ∃ l, i < l ∧ edgeSlack q V z i l = 0)
    {i : ℕ} (hi : 1 ≤ i) :
    (phiSeq q V i - phiSeq q V (i + 1)) / (xGrid q i - xGrid q (i + 1)) <
      (phiSeq q V (i - 1) - phiSeq q V i) / (xGrid q (i - 1) - xGrid q i) := by
  obtain ⟨l, hil, h0⟩ := htight i hi
  have hVi : V i = branchF q V z l (xGrid q i) := by
    unfold edgeSlack at h0; linarith
  have hgi : shiftedBranch q V z l (xGrid q i) = phiSeq q V i := by
    unfold shiftedBranch phiSeq; rw [hVi]
  have hgm1 : shiftedBranch q V z l (xGrid q (i - 1)) ≤ phiSeq q V (i - 1) := by
    have hs := hslack (i - 1) l (by omega)
    unfold edgeSlack at hs
    unfold shiftedBranch phiSeq
    linarith
  have hgp1 : shiftedBranch q V z l (xGrid q (i + 1)) ≤ phiSeq q V (i + 1) := by
    by_cases hli : l = i + 1
    · subst hli
      unfold shiftedBranch phiSeq branchF
      simp [sub_self]
    · have hs := hslack (i + 1) l (by omega)
      unfold edgeSlack at hs
      unfold shiftedBranch phiSeq
      linarith
  have hx1 : xGrid q l ≤ xGrid q (i + 1) := by
    rcases (show i + 1 ≤ l by omega).eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (xGrid_strictAnti hq0 hq1 hlt).le
  have hx2 : xGrid q (i + 1) < xGrid q i := xGrid_strictAnti hq0 hq1 (by omega)
  have hx3 : xGrid q i < xGrid q (i - 1) := xGrid_strictAnti hq0 hq1 (by omega)
  have hsec := shiftedBranch_secant_lt hq1 V z l hx1 hx2 hx3
  have hd1 : 0 < xGrid q i - xGrid q (i + 1) := by linarith
  have hd2 : 0 < xGrid q (i - 1) - xGrid q i := by linarith
  have hleft : (phiSeq q V i - phiSeq q V (i + 1)) / (xGrid q i - xGrid q (i + 1)) ≤
      (shiftedBranch q V z l (xGrid q i) - shiftedBranch q V z l (xGrid q (i + 1))) /
        (xGrid q i - xGrid q (i + 1)) := by
    rw [hgi]
    exact div_le_div_of_nonneg_right (by linarith) hd1.le
  have hright : (shiftedBranch q V z l (xGrid q (i - 1)) - shiftedBranch q V z l (xGrid q i)) /
        (xGrid q (i - 1) - xGrid q i) ≤
      (phiSeq q V (i - 1) - phiSeq q V i) / (xGrid q (i - 1) - xGrid q i) := by
    rw [hgi]
    exact div_le_div_of_nonneg_right (by linarith) hd2.le
  linarith

/-- Adjacent secant slopes of `Φ_i` are antitone in `i`: for `1 ≤ a ≤ b`,
`slope_Φ(b, b+1) ≤ slope_Φ(a-1, a)`. -/
lemma phi_adj_secant_anti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V z i j)
    (htight : ∀ i, 1 ≤ i → ∃ l, i < l ∧ edgeSlack q V z i l = 0)
    {a b : ℕ} (hab : a ≤ b) :
    (phiSeq q V b - phiSeq q V (b + 1)) / (xGrid q b - xGrid q (b + 1)) ≤
      (phiSeq q V a - phiSeq q V (a + 1)) / (xGrid q a - xGrid q (a + 1)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ k ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hk : a ≤ k := by omega
      have hstep := phi_adj_secant_strict hq0 hq1 V z hslack htight (show 1 ≤ k + 1 by omega)
      simp only [Nat.add_sub_cancel] at hstep
      exact le_trans hstep.le (ih hk)

/-- General secant monotonicity of `Φ` for any `0 ≤ h < j < k`:
`(Φ_j - Φ_k)/(x_j - x_k) ≤ (Φ_h - Φ_j)/(x_h - x_j)`. -/
lemma phi_secant_mono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V z i j)
    (htight : ∀ i, 1 ≤ i → ∃ l, i < l ∧ edgeSlack q V z i l = 0)
    {h j k : ℕ} (hhj : h < j) (hjk : j < k) :
    (phiSeq q V j - phiSeq q V k) / (xGrid q j - xGrid q k) ≤
      (phiSeq q V h - phiSeq q V j) / (xGrid q h - xGrid q j) := by
  set M := (phiSeq q V (j - 1) - phiSeq q V j) / (xGrid q (j - 1) - xGrid q j)
  have htele : ∀ (f : ℕ → ℝ) (a b : ℕ), a < b →
      f a - f b = ∑ m ∈ Finset.Ico a b, (f m - f (m + 1)) := by
    intro f a b hab
    induction b with
    | zero => omega
    | succ n ih =>
      have hIco : Finset.Ico a (n + 1) = insert n (Finset.Ico a n) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      rcases (show a ≤ n by omega).eq_or_lt with rfl | hlt
      · simp
      · rw [← ih hlt]; ring
  -- Show (Φ_h - Φ_j) ≥ M * (x_h - x_j) and (Φ_j - Φ_k) ≤ M * (x_j - x_k)
  have hleft : M * (xGrid q h - xGrid q j) ≤ phiSeq q V h - phiSeq q V j := by
    rw [htele (phiSeq q V) h j hhj, htele (xGrid q) h j hhj, Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm_le : m ≤ j - 1 := by have := (Finset.mem_Ico.mp hm).2; omega
    have hanti := phi_adj_secant_anti hq0 hq1 V z hslack htight hm_le
    have hj1 : j - 1 + 1 = j := by omega
    rw [hj1] at hanti
    have hdx : 0 < xGrid q m - xGrid q (m + 1) := by linarith [xGrid_strictAnti hq0 hq1 (show m < m + 1 by omega)]
    exact (le_div_iff₀ hdx).mp hanti
  have hright : phiSeq q V j - phiSeq q V k ≤ M * (xGrid q j - xGrid q k) := by
    rw [htele (phiSeq q V) j k hjk, htele (xGrid q) j k hjk, Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm_ge : j - 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
    have hanti := phi_adj_secant_anti hq0 hq1 V z hslack htight hm_ge
    have hj1 : j - 1 + 1 = j := by omega
    rw [hj1] at hanti
    have hdx : 0 < xGrid q m - xGrid q (m + 1) := by linarith [xGrid_strictAnti hq0 hq1 (show m < m + 1 by omega)]
    exact (div_le_iff₀ hdx).mp hanti
  have hdx1 : 0 < xGrid q h - xGrid q j := edgeWeight_pos hq0 hq1 hhj
  have hdx2 : 0 < xGrid q j - xGrid q k := edgeWeight_pos hq0 hq1 hjk
  have h1 : (phiSeq q V j - phiSeq q V k) / (xGrid q j - xGrid q k) ≤ M :=
    (div_le_iff₀ hdx2).mpr hright
  have h2 : M ≤ (phiSeq q V h - phiSeq q V j) / (xGrid q h - xGrid q j) :=
    (le_div_iff₀ hdx1).mpr hleft
  linarith

/-- Auxiliary calculation for `ψ_0(x) = x ln x` on the geometric grid:
`(x_{j-1} ln x_{j-1} - x_j ln x_j) / (x_{j-1} - x_j) = ln x_j + a / q`. -/
lemma psi0_adj_secant {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {j : ℕ} (hj : 1 ≤ j) :
    (xGrid q (j - 1) * Real.log (xGrid q (j - 1)) - xGrid q j * Real.log (xGrid q j)) /
      (xGrid q (j - 1) - xGrid q j) =
      Real.log (xGrid q j) + aParam q / q := by
  have hrpos : 0 < 1 - q := by linarith
  have hxj : xGrid q j = (1 - q) * xGrid q (j - 1) := by
    unfold xGrid
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hxjm1_pos : 0 < xGrid q (j - 1) := xGrid_pos hq1 (j - 1)
  have hxj_pos : 0 < xGrid q j := xGrid_pos hq1 j
  have hlog : Real.log (xGrid q j) = Real.log (1 - q) + Real.log (xGrid q (j - 1)) := by
    rw [hxj, Real.log_mul hrpos.ne' hxjm1_pos.ne']
  have hdiff : xGrid q (j - 1) - xGrid q j = q * xGrid q (j - 1) := by
    rw [hxj]; ring
  rw [hdiff, hlog, hxj]
  unfold aParam
  field_simp [hq0.ne', hxjm1_pos.ne']
  ring

/-- Secant monotonicity of `ψ_0(x) = x ln x` (convex on `(0, ∞)`): for `0 < a < b < c`,
`(b ln b - a ln a)/(b - a) ≤ (c ln c - b ln b)/(c - b)`. -/
lemma psi0_secant_le {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (b * Real.log b - a * Real.log a) / (b - a) ≤
      (c * Real.log c - b * Real.log b) / (c - b) := by
  have hcont_ab : ContinuousOn (fun t => t * Real.log t) (Set.Icc a b) :=
    Real.continuous_mul_log.continuousOn
  have hcont_bc : ContinuousOn (fun t => t * Real.log t) (Set.Icc b c) :=
    Real.continuous_mul_log.continuousOn
  have hderiv : ∀ t, 0 < t → HasDerivAt (fun s => s * Real.log s) (Real.log t + 1) t := by
    intro t ht
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
    have hfun : (fun s => s * Real.log s) = id * Real.log := rfl
    rw [hfun]
    convert h1 using 1
    simp only [id_eq]
    field_simp [ht.ne']
  obtain ⟨ξ₁, hξ₁, hmv₁⟩ := exists_hasDerivAt_eq_slope (fun t => t * Real.log t)
    (fun t => Real.log t + 1) hab hcont_ab (fun t ht => hderiv t (lt_trans ha ht.1))
  obtain ⟨ξ₂, hξ₂, hmv₂⟩ := exists_hasDerivAt_eq_slope (fun t => t * Real.log t)
    (fun t => Real.log t + 1) hbc hcont_bc (fun t ht => hderiv t (lt_trans (lt_trans ha hab) ht.1))
  rw [← hmv₁, ← hmv₂]
  have hlog := Real.log_le_log (lt_trans ha hξ₁.1) (lt_trans hξ₁.2 hξ₂.1).le
  linarith

/-- **Lemma 1(2): Uniform Secant Jump `L_{hj} - L_{jk} ≥ a`** for every `0 ≤ h < j < k`. -/
theorem lemma1_secant_jump {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V z i j)
    (htight : ∀ i, 1 ≤ i → ∃ l, i < l ∧ edgeSlack q V z i l = 0)
    {h j k : ℕ} (hhj : h < j) (hjk : j < k) :
    aParam q ≤ secantSlope q V h j - secantSlope q V j k := by
  have hphi := phi_secant_mono hq0 hq1 V z hslack htight hhj hjk
  -- Unfold Φ_i = V_i - x_i ln x_i
  have hdecomp : secantSlope q V h j - secantSlope q V j k =
      ((phiSeq q V h - phiSeq q V j) / (xGrid q h - xGrid q j) -
        (phiSeq q V j - phiSeq q V k) / (xGrid q j - xGrid q k)) +
      ((xGrid q h * Real.log (xGrid q h) - xGrid q j * Real.log (xGrid q j)) / (xGrid q h - xGrid q j) -
        (xGrid q j * Real.log (xGrid q j) - xGrid q k * Real.log (xGrid q k)) / (xGrid q j - xGrid q k)) := by
    unfold secantSlope phiSeq edgeWeight
    ring
  rw [hdecomp]
  -- Compare ψ_0 secants to Δ_j and Δ_{j+1}
  have hj1 : 1 ≤ j := by omega
  have hΔ_left : (xGrid q (j - 1) * Real.log (xGrid q (j - 1)) - xGrid q j * Real.log (xGrid q j)) /
        (xGrid q (j - 1) - xGrid q j) ≤
      (xGrid q h * Real.log (xGrid q h) - xGrid q j * Real.log (xGrid q j)) /
        (xGrid q h - xGrid q j) := by
    rcases (show h ≤ j - 1 by omega).eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := psi0_secant_le (xGrid_pos hq1 j)
        (xGrid_strictAnti hq0 hq1 (show j - 1 < j by omega))
        (xGrid_strictAnti hq0 hq1 hlt)
      -- Use convex slope inequality: (f(x_h) - f(x_j))/(x_h - x_j) ≥ (f(x_{j-1}) - f(x_j))/(x_{j-1} - x_j)
      have ha : 0 < xGrid q (j - 1) - xGrid q j := edgeWeight_pos hq0 hq1 (by omega)
      have hb : 0 < xGrid q h - xGrid q (j - 1) := edgeWeight_pos hq0 hq1 hlt
      have hc : 0 < xGrid q h - xGrid q j := edgeWeight_pos hq0 hq1 hhj
      rw [div_le_div_iff₀ ha hc]
      have h1' := (div_le_div_iff₀ ha hb).mp h1
      nlinarith
  have hΔ_right : (xGrid q j * Real.log (xGrid q j) - xGrid q k * Real.log (xGrid q k)) /
        (xGrid q j - xGrid q k) ≤
      (xGrid q j * Real.log (xGrid q j) - xGrid q (j + 1) * Real.log (xGrid q (j + 1))) /
        (xGrid q j - xGrid q (j + 1)) := by
    rcases (show j + 1 ≤ k by omega).eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := psi0_secant_le (xGrid_pos hq1 k)
        (xGrid_strictAnti hq0 hq1 hlt)
        (xGrid_strictAnti hq0 hq1 (show j < j + 1 by omega))
      have ha : 0 < xGrid q (j + 1) - xGrid q k := edgeWeight_pos hq0 hq1 hlt
      have hb : 0 < xGrid q j - xGrid q (j + 1) := edgeWeight_pos hq0 hq1 (by omega)
      have hc : 0 < xGrid q j - xGrid q k := edgeWeight_pos hq0 hq1 hjk
      rw [div_le_div_iff₀ hc hb]
      have h1' := (div_le_div_iff₀ ha hb).mp h1
      nlinarith
  have hΔj := psi0_adj_secant hq0 hq1 hj1
  have hΔj1 := psi0_adj_secant hq0 hq1 (show 1 ≤ j + 1 by omega)
  simp only [Nat.add_sub_cancel] at hΔj1
  have hlog_diff : Real.log (xGrid q j) - Real.log (xGrid q (j + 1)) = aParam q := by
    unfold xGrid aParam
    rw [pow_succ, Real.log_mul (pow_pos (by linarith) j).ne' (by linarith)]
    ring
  linarith

/-! ### 3. Quantitative Crossing-Edge Margin `τ_j` (Lemma 1(3)) -/

/-- Derivative of `D_0(x) = F_j(x) - F_k(x)` for `x > x_j > x_k`. -/
lemma hasDerivAt_branchDiff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    {j k : ℕ} (hjk : j < k) {x : ℝ} (hx : xGrid q j < x) :
    HasDerivAt (fun t => branchF q V z j t - branchF q V z k t)
      ((branchF q V z j x - V j) / (x - xGrid q j) -
        (branchF q V z k x - V k) / (x - xGrid q k)) x := by
  have hxk : xGrid q k < x := lt_trans (xGrid_strictAnti hq0 hq1 hjk) hx
  have hderivF : ∀ (m : ℕ), xGrid q m < x →
      HasDerivAt (branchF q V z m) (1 + (branchF q V z m x - V m) / (x - xGrid q m)) x := by
    intro m hxm
    have hsub : 0 < x - xGrid q m := by linarith
    have h1 : HasDerivAt (fun t => t - xGrid q m) 1 x := (hasDerivAt_id x).sub_const _
    have h2 : HasDerivAt (fun t => Real.log (t - xGrid q m) + z m) ((x - xGrid q m)⁻¹) x := by
      simpa using ((Real.hasDerivAt_log hsub.ne').comp x h1).add_const (z m)
    have h3 := (h1.mul h2).const_add (V m)
    have hfun : branchF q V z m = fun x => V m + ((fun t => t - xGrid q m) * fun t => Real.log (t - xGrid q m) + z m) x := rfl
    rw [hfun]
    convert h3 using 1
    simp only [Pi.mul_apply]
    field_simp [hsub.ne']
    ring
  have hd := (hderivF j hx).sub (hderivF k hxk)
  convert hd using 1
  ring

/-- Convexity inequality for `D_0(x) = F_j(x) - F_k(x)`: for `x_k < x_j < X < x_i`,
`D_0(x_i) ≥ D_0(X) + D_0'(X) * (x_i - X)`. -/
lemma branchDiff_tangent_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    {j k : ℕ} (hjk : j < k) {X xi : ℝ} (hX : xGrid q j < X) (hXxi : X < xi) :
    (branchF q V z j X - branchF q V z k X) +
      ((branchF q V z j X - V j) / (X - xGrid q j) -
        (branchF q V z k X - V k) / (X - xGrid q k)) * (xi - X) ≤
      branchF q V z j xi - branchF q V z k xi := by
  set D₀ := fun t => branchF q V z j t - branchF q V z k t
  set D₀' := fun t => (branchF q V z j t - V j) / (t - xGrid q j) -
    (branchF q V z k t - V k) / (t - xGrid q k)
  have hcont : ContinuousOn D₀ (Set.Icc X xi) := by
    have hbm : ∀ m : ℕ, xGrid q m < X → ContinuousOn (branchF q V z m) (Set.Icc X xi) := by
      intro m hxm
      have heq : branchF q V z m = fun t =>
          V m + ((t - xGrid q m) * Real.log (t - xGrid q m) + (t - xGrid q m) * z m) := by
        ext t; unfold branchF; ring
      rw [heq]
      exact (continuous_const.add ((Real.continuous_mul_log.comp (continuous_id.sub continuous_const)).add
        ((continuous_id.sub continuous_const).mul continuous_const))).continuousOn
    exact (hbm j hX).sub (hbm k (lt_trans (xGrid_strictAnti hq0 hq1 hjk) hX))
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope D₀ D₀' hXxi hcont
    (fun t ht => hasDerivAt_branchDiff hq0 hq1 V z hjk (lt_trans hX ht.1))
  -- Show D₀'(X) ≤ D₀'(ξ) since D₀'(t) = ln((t - x_j)/(t - x_k)) + z_j - z_k is increasing
  have hD'_eq : ∀ t, xGrid q j < t →
      D₀' t = Real.log ((t - xGrid q j) / (t - xGrid q k)) + z j - z k := by
    intro t ht
    have htk : xGrid q k < t := lt_trans (xGrid_strictAnti hq0 hq1 hjk) ht
    unfold D₀' branchF
    have h1 : (V j + (t - xGrid q j) * (Real.log (t - xGrid q j) + z j) - V j) / (t - xGrid q j) =
        Real.log (t - xGrid q j) + z j := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (show t - xGrid q j ≠ 0 by linarith)]
    have h2 : (V k + (t - xGrid q k) * (Real.log (t - xGrid q k) + z k) - V k) / (t - xGrid q k) =
        Real.log (t - xGrid q k) + z k := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (show t - xGrid q k ≠ 0 by linarith)]
    rw [h1, h2, Real.log_div (by linarith) (by linarith)]
    ring
  have hD'_le : D₀' X ≤ D₀' ξ := by
    rw [hD'_eq X hX, hD'_eq ξ (lt_trans hX hξ.1)]
    have hxk_lt : xGrid q k < xGrid q j := xGrid_strictAnti hq0 hq1 hjk
    have hX_k : 0 < X - xGrid q k := by linarith
    have hξ_k : 0 < ξ - xGrid q k := by linarith [hξ.1]
    have hfrac_le : (X - xGrid q j) / (X - xGrid q k) ≤ (ξ - xGrid q j) / (ξ - xGrid q k) := by
      rw [div_le_div_iff₀ hX_k hξ_k]
      nlinarith [hξ.1]
    have hlog := Real.log_le_log (div_pos (by linarith) hX_k) hfrac_le
    linarith
  have hslope := (eq_div_iff (show xi - X ≠ 0 by linarith)).mp hmv
  nlinarith

/-- **Lemma 1(3): Quantitative Crossing-Edge Margin `τ_j`.**
Given `σ_{ab} ≥ 0` for all `a < b` and the secant jump `L_{hj} - L_{jk} ≥ a`,
for every quadruple `0 ≤ i < h < j < k`:
`max (σ_{ik}) (σ_{hj}) > τ_j = a q^2 x_j / (4 (1 + r))`. -/
theorem lemma1_crossing_margin {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    (hslack : ∀ a b, a < b → 0 ≤ edgeSlack q V z a b)
    {i h j k : ℕ} (hih : i < h) (hhj : h < j) (hjk : j < k)
    (hjump : aParam q ≤ secantSlope q V h j - secantSlope q V j k) :
    tauMargin q j < max (edgeSlack q V z i k) (edgeSlack q V z h j) := by
  have hrpos : 0 < rParam q := rParam_pos hq1
  have hapos : 0 < aParam q := aParam_pos hq0 hq1
  have hxjpos : 0 < xGrid q j := xGrid_pos hq1 j
  have hτpos : 0 < tauMargin q j := by
    unfold tauMargin; positivity
  by_cases hσ : tauMargin q j < edgeSlack q V z h j
  · exact lt_of_lt_of_le hσ (le_max_right _ _)
  · push_neg at hσ
    suffices hlt : tauMargin q j < edgeSlack q V z i k from lt_of_lt_of_le hlt (le_max_left _ _)
    set X := xGrid q h
    set xj := xGrid q j
    set xk := xGrid q k
    set xi := xGrid q i
    set σ := edgeSlack q V z h j
    have hX_gt_xj : xj < X := xGrid_strictAnti hq0 hq1 hhj
    have hxj_gt_xk : xk < xj := xGrid_strictAnti hq0 hq1 hjk
    have hxi_gt_X : X < xi := xGrid_strictAnti hq0 hq1 hih
    have hX_sub_xj : 0 < X - xj := by linarith
    have hxj_sub_xk : 0 < xj - xk := by linarith
    have hX_sub_xk : 0 < X - xk := by linarith
    -- Chord height g = (L_{hj} - L_{hk})(X - x_j) = (L_{hj} - L_{jk}) * (X - x_j)(x_j - x_k)/(X - x_k)
    set g := (secantSlope q V h j - secantSlope q V h k) * (X - xj)
    have hg_eq : g = (secantSlope q V h j - secantSlope q V j k) *
        ((X - xj) * (xj - xk) / (X - xk)) := by
      unfold g secantSlope edgeWeight
      change ((V h - V j) / (X - xj) - (V h - V k) / (X - xk)) * (X - xj) =
        ((V h - V j) / (X - xj) - (V j - V k) / (xj - xk)) * ((X - xj) * (xj - xk) / (X - xk))
      field_simp [hX_sub_xj.ne', hxj_sub_xk.ne', hX_sub_xk.ne']
      ring
    -- Lower bound on (X - x_j)(x_j - x_k)/(X - x_k) ≥ q x_j / (1 + r)
    have hX_ge : xGrid q (j - 1) ≤ X := by
      rcases (show h ≤ j - 1 by omega).eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (xGrid_strictAnti hq0 hq1 hlt).le
    have hxk_le : xk ≤ xGrid q (j + 1) := by
      rcases (show j + 1 ≤ k by omega).eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (xGrid_strictAnti hq0 hq1 hlt).le
    have hX_sub_xj_ge : (q / rParam q) * xj ≤ X - xj := by
      have h1 : xGrid q (j - 1) - xj = (q / rParam q) * xj := by
        have hxj_eq : xj = rParam q * xGrid q (j - 1) := by
          unfold xj xGrid rParam
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        rw [hxj_eq]; unfold rParam
        field_simp [(show 1 - q ≠ 0 by linarith)]
        ring
      linarith
    have hxj_sub_xk_ge : q * xj ≤ xj - xk := by
      have h1 : xj - xGrid q (j + 1) = q * xj := by
        unfold xj xGrid; rw [pow_succ]; ring
      linarith
    have hharm : q * xj / (1 + rParam q) ≤ (X - xj) * (xj - xk) / (X - xk) := by
      rw [div_le_div_iff₀ (by linarith) hX_sub_xk]
      have hsplit : X - xk = (X - xj) + (xj - xk) := by ring
      rw [hsplit]
      have h1 : q * xj * (X - xj) ≤ (xj - xk) * (X - xj) :=
        mul_le_mul_of_nonneg_right hxj_sub_xk_ge hX_sub_xj.le
      have h2 : q * xj * (xj - xk) ≤ rParam q * (X - xj) * (xj - xk) := by
        have := mul_le_mul_of_nonneg_left hX_sub_xj_ge hrpos.le
        have h3 : rParam q * (q / rParam q * xj) = q * xj := by
          field_simp [hrpos.ne']
        rw [h3] at this
        exact mul_le_mul_of_nonneg_right this hxj_sub_xk.le
      nlinarith
    have hg_ge : (4 / q) * tauMargin q j ≤ g := by
      rw [hg_eq]
      have h1 : aParam q * (q * xj / (1 + rParam q)) ≤
          (secantSlope q V h j - secantSlope q V j k) * ((X - xj) * (xj - xk) / (X - xk)) :=
        mul_le_mul hjump hharm (by positivity) (le_trans hapos.le hjump)
      have h2 : (4 / q) * tauMargin q j = aParam q * (q * xj / (1 + rParam q)) := by
        unfold tauMargin xj; field_simp [hq0.ne']
      linarith
    -- Tangent lower bound on D_0(x_i)
    have htan := branchDiff_tangent_le hq0 hq1 V z hjk hX_gt_xj hxi_gt_X
    have hD0_X : -σ ≤ branchF q V z j X - branchF q V z k X := by
      have hfk : branchF q V z k X ≤ V h := by
        have := hslack h k (by omega); unfold edgeSlack at this; linarith
      unfold σ edgeSlack; linarith
    have hD0'_X : (g - σ) / (X - xj) ≤
        (branchF q V z j X - V j) / (X - xj) - (branchF q V z k X - V k) / (X - xk) := by
      have hfk : branchF q V z k X ≤ V h := by
        have := hslack h k (by omega); unfold edgeSlack at this; linarith
      have hfj : branchF q V z j X = V h - σ := by
        unfold σ edgeSlack; ring
      rw [hfj]
      have h1 : (branchF q V z k X - V k) / (X - xk) ≤ secantSlope q V h k := by
        unfold secantSlope edgeWeight
        exact div_le_div_of_nonneg_right (by linarith) hX_sub_xk.le
      have h2 : (V h - σ - V j) / (X - xj) - secantSlope q V h k = (g - σ) / (X - xj) := by
        unfold g secantSlope edgeWeight
        change (V h - σ - V j) / (X - xj) - (V h - V k) / (X - xk) =
          (((V h - V j) / (X - xj) - (V h - V k) / (X - xk)) * (X - xj) - σ) / (X - xj)
        field_simp [hX_sub_xj.ne', hX_sub_xk.ne']
        ring
      linarith
    -- Ratio (x_i - X) / (X - x_j) > q / r
    have hxi_sub_X_ge : (q / rParam q) * X ≤ xi - X := by
      have hxi_ge : xGrid q (h - 1) ≤ xi := by
        rcases (show i ≤ h - 1 by omega).eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (xGrid_strictAnti hq0 hq1 hlt).le
      have h1 : xGrid q (h - 1) - X = (q / rParam q) * X := by
        have hX_eq : X = rParam q * xGrid q (h - 1) := by
          unfold X xGrid rParam
          conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
        rw [hX_eq]; unfold rParam
        field_simp [(show 1 - q ≠ 0 by linarith)]
        ring
      linarith
    have hratio : q / rParam q < (xi - X) / (X - xj) := by
      rw [lt_div_iff₀ hX_sub_xj]
      have h1 : X - xj < X := by linarith [hxjpos]
      have h2 : (q / rParam q) * (X - xj) < (q / rParam q) * X :=
        mul_lt_mul_of_pos_left h1 (div_pos hq0 hrpos)
      linarith
    have hg_sub_σ_pos : 0 < g - σ := by
      have h4q : (4 / q - 1) * tauMargin q j ≤ g - σ := by linarith
      have h4q_pos : 0 < 4 / q - 1 := by
        have : 1 < 4 / q := by rw [one_lt_div hq0]; linarith
        linarith
      exact lt_of_lt_of_le (mul_pos h4q_pos hτpos) h4q
    have hD0_xi_gt : -σ + (q / rParam q) * (g - σ) <
        branchF q V z j xi - branchF q V z k xi := by
      have hstep1 : ((g - σ) / (X - xj)) * (xi - X) = (g - σ) * ((xi - X) / (X - xj)) := by ring
      have hstep2 : (q / rParam q) * (g - σ) < (g - σ) * ((xi - X) / (X - xj)) := by
        nlinarith [mul_lt_mul_of_pos_left hratio hg_sub_σ_pos]
      have hstep3 : ((g - σ) / (X - xj)) * (xi - X) ≤
          ((branchF q V z j X - V j) / (X - xj) -
            (branchF q V z k X - V k) / (X - xk)) * (xi - X) :=
        mul_le_mul_of_nonneg_right hD0'_X (by linarith)
      linarith
    -- σ_{ik} = V_i - F_k(x_i) ≥ F_j(x_i) - F_k(x_i)
    have hσik_ge : branchF q V z j xi - branchF q V z k xi ≤ edgeSlack q V z i k := by
      have hsij := hslack i j (by omega)
      unfold edgeSlack at hsij ⊢
      linarith
    -- Final arithmetic: -σ + (q/r)(g - σ) ≥ (3/r) τ_j > τ_j
    have hfinal : tauMargin q j ≤ -σ + (q / rParam q) * (g - σ) := by
      have h1 : (q / rParam q) * ((4 / q - 1) * tauMargin q j) ≤ (q / rParam q) * (g - σ) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_pos hq0 hrpos).le
      have h2 : -tauMargin q j + (q / rParam q) * ((4 / q - 1) * tauMargin q j) =
          (3 / rParam q) * tauMargin q j := by
        unfold rParam
        field_simp [hq0.ne', (show 1 - q ≠ 0 by linarith)]
        ring
      have h3 : 1 ≤ 3 / rParam q := by
        rw [one_le_div hrpos]; unfold rParam; linarith
      have h4 : tauMargin q j ≤ (3 / rParam q) * tauMargin q j := by nlinarith
      linarith
    linarith

/-! ### 4. Finiteness of `bellmanV` and Bellman Recursion (Lemma 1(1)) -/

/-- Upper bound on any finite-mean continuation reward when `z_k ≤ C_0`:
`C.reward q z ≤ (C_0 - a i) * x_i`. -/
lemma continuation_reward_le {q C₀ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℕ → ℝ}
    (hz : ∀ k, 1 ≤ k → z k ≤ C₀) {i : ℕ} (C : Continuation i)
    (hs : Summable (fun k => edgeWeight q (C.s k) (C.s (k + 1)) *
      (Real.log (edgeWeight q (C.s k) (C.s (k + 1))) + z (C.s (k + 1))))) :
    C.reward q z ≤ (C₀ - aParam q * (i : ℝ)) * xGrid q i := by
  have hsum_w : HasSum (fun k => edgeWeight q (C.s k) (C.s (k + 1))) (xGrid q i) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (edgeWeight_pos hq0 hq1 (C.strictMono (Nat.lt_succ_self k))).le)]
    have hpart : ∀ n, ∑ k ∈ Finset.range n, edgeWeight q (C.s k) (C.s (k + 1)) =
        xGrid q i - xGrid q (C.s n) := by
      intro n
      induction n with
      | zero => simp [C.start_eq]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; unfold edgeWeight; ring
    simp_rw [hpart]
    have hzero : Tendsto (fun n => xGrid q (C.s n)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ => (1 - q) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      exact hpow.comp C.strictMono.tendsto_atTop
    simpa using tendsto_const_nhds.sub hzero
  have hterm_le : ∀ k : ℕ,
      edgeWeight q (C.s k) (C.s (k + 1)) *
        (Real.log (edgeWeight q (C.s k) (C.s (k + 1))) + z (C.s (k + 1))) ≤
      (C₀ - aParam q * (i : ℝ)) * edgeWeight q (C.s k) (C.s (k + 1)) := by
    intro k
    have hwpos : 0 < edgeWeight q (C.s k) (C.s (k + 1)) :=
      edgeWeight_pos hq0 hq1 (C.strictMono (Nat.lt_succ_self k))
    have hsk_ge : i ≤ C.s k := by
      have h0 := C.strictMono.monotone (Nat.zero_le k)
      rwa [C.start_eq] at h0
    have hsk1_pos : 1 ≤ C.s (k + 1) := by
      have := C.strictMono (show 0 < k + 1 by omega); omega
    have hw_le_xi : edgeWeight q (C.s k) (C.s (k + 1)) ≤ xGrid q i := by
      have h1 : xGrid q (C.s k) ≤ xGrid q i := by
        rcases hsk_ge.eq_or_lt with heq | hlt
        · rw [← heq]
        · exact (xGrid_strictAnti hq0 hq1 hlt).le
      linarith [edgeWeight_le_xGrid hq1 (C.s k) (C.s (k + 1))]
    have hlog_le : Real.log (edgeWeight q (C.s k) (C.s (k + 1))) ≤ -aParam q * (i : ℝ) := by
      calc Real.log (edgeWeight q (C.s k) (C.s (k + 1)))
          ≤ Real.log (xGrid q i) := Real.log_le_log hwpos hw_le_xi
        _ = (i : ℝ) * Real.log (1 - q) := by unfold xGrid; exact Real.log_pow _ _
        _ = -aParam q * (i : ℝ) := by unfold aParam; ring
    have hzk := hz (C.s (k + 1)) hsk1_pos
    nlinarith
  calc C.reward q z
      ≤ ∑' k, (C₀ - aParam q * (i : ℝ)) * edgeWeight q (C.s k) (C.s (k + 1)) :=
        hs.tsum_le_tsum hterm_le (hsum_w.summable.mul_left _)
    _ = (C₀ - aParam q * (i : ℝ)) * ∑' k, edgeWeight q (C.s k) (C.s (k + 1)) := tsum_mul_left
    _ = (C₀ - aParam q * (i : ℝ)) * xGrid q i := by rw [hsum_w.tsum_eq]

/-- Summability of the continuation reward for any finite-mean continuation when
`-c k ≤ z k ≤ C₀` for all `k ≥ 1`. -/
lemma continuation_reward_summable {q c C₀ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    {z : ℕ → ℝ} (hz_lo : ∀ k : ℕ, 1 ≤ k → -c * (k : ℝ) ≤ z k) (hz_hi : ∀ k : ℕ, 1 ≤ k → z k ≤ C₀)
    {i : ℕ} (C : Continuation i) (hfm : C.FiniteMean q) :
    Summable (fun k => edgeWeight q (C.s k) (C.s (k + 1)) *
      (Real.log (edgeWeight q (C.s k) (C.s (k + 1))) + z (C.s (k + 1)))) := by
  -- Bound |w * (log w + z)| ≤ (-w log w) + (|C₀| + c) * s_{k+1} * w
  -- And -w log w ≤ s_{k+1} * w * (something)? Better: use w_{s_k, s_{k+1}} ≥ q r^{s_{k+1} - 1} * ... wait:
  -- w_{s_k, s_{k+1}} = r^{s_k}(1 - r^{s_{k+1} - s_k}) ≥ q r^{s_k} ≥ q r^{s_{k+1}}, so
  -- 0 ≤ -log w ≤ a * s_{k+1} + (-log q)!
  have hterm_abs : ∀ k : ℕ,
      |edgeWeight q (C.s k) (C.s (k + 1)) *
        (Real.log (edgeWeight q (C.s k) (C.s (k + 1))) + z (C.s (k + 1)))| ≤
      (aParam q + |Real.log q| + |C₀| + c) *
        ((C.s (k + 1) : ℝ) * edgeWeight q (C.s k) (C.s (k + 1))) := by
    intro k
    set w := edgeWeight q (C.s k) (C.s (k + 1))
    have hlt : C.s k < C.s (k + 1) := C.strictMono (Nat.lt_succ_self k)
    have hwpos : 0 < w := edgeWeight_pos hq0 hq1 hlt
    have hwlt1 : w < 1 := edgeWeight_lt_one hq0 hq1 hlt
    have hsk1_pos : 1 ≤ C.s (k + 1) := by omega
    have hsk1_ge1 : (1 : ℝ) ≤ (C.s (k + 1) : ℝ) := by exact_mod_cast hsk1_pos
    -- Lower bound w ≥ q * r^(s_{k+1})
    have hw_ge : q * xGrid q (C.s (k + 1)) ≤ w := by
      have h1 : xGrid q (C.s (k + 1)) ≤ xGrid q (C.s k + 1) := by
        rcases (show C.s k + 1 ≤ C.s (k + 1) by omega).eq_or_lt with heq | hlt'
        · rw [heq]
        · exact (xGrid_strictAnti hq0 hq1 hlt').le
      have h2 : xGrid q (C.s k) - xGrid q (C.s k + 1) = q * xGrid q (C.s k) := by
        unfold xGrid; rw [pow_succ]; ring
      have h3 : q * xGrid q (C.s (k + 1)) ≤ q * xGrid q (C.s k) :=
        mul_le_mul_of_nonneg_left (xGrid_strictAnti hq0 hq1 hlt).le hq0.le
      unfold w edgeWeight
      linarith
    have hlog_ge : Real.log q - aParam q * (C.s (k + 1) : ℝ) ≤ Real.log w := by
      calc Real.log q - aParam q * (C.s (k + 1) : ℝ)
          = Real.log (q * xGrid q (C.s (k + 1))) := by
            rw [Real.log_mul hq0.ne' (xGrid_pos hq1 _).ne']
            unfold xGrid aParam; rw [Real.log_pow]; ring
        _ ≤ Real.log w := Real.log_le_log (mul_pos hq0 (xGrid_pos hq1 _)) hw_ge
    have hlog_abs : |Real.log w| ≤ (aParam q + |Real.log q|) * (C.s (k + 1) : ℝ) := by
      rw [abs_of_neg (Real.log_neg hwpos hwlt1)]
      have h1 : -Real.log q ≤ |Real.log q| := neg_le_abs _
      nlinarith [abs_nonneg (Real.log q)]
    have hz_abs : |z (C.s (k + 1))| ≤ (|C₀| + c) * (C.s (k + 1) : ℝ) := by
      rw [abs_le]
      constructor
      · have := hz_lo (C.s (k + 1)) hsk1_pos
        nlinarith [abs_nonneg C₀]
      · have := hz_hi (C.s (k + 1)) hsk1_pos
        have : C₀ ≤ |C₀| := le_abs_self C₀
        nlinarith [abs_nonneg C₀]
    rw [abs_mul, abs_of_pos hwpos]
    have htri := abs_add_le (Real.log w) (z (C.s (k + 1)))
    nlinarith
  exact Summable.of_norm_bounded (hfm.mul_left (aParam q + |Real.log q| + |C₀| + c))
    (fun k => by simpa [Real.norm_eq_abs] using hterm_abs k)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
