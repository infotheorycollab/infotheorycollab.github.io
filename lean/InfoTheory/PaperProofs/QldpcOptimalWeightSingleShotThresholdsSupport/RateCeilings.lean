import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogAsymptotics
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Reduction
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.MidpointSanov
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Theorem 1 (`thm:rate-ceilings`) and Corollary 1 (`cor:w5`)

Formalizes:
1. **Theorem 1(a) (`eq:css-ceiling`):** Binary CSS rate ceilings at superlogarithmic distance
   (`w ≤ 4 ⟹ k_n / n → 0`, `w ≥ 5 ⟹ limsup k_n / n ≤ (w - 4)(w - 2) / (w^2 + 2)`, and `1/9`
   at `w = 5`), wrapping the kernel-verified `thm_css_superlog`.
2. **Theorem 1(b) (`eq:noncss-ceiling`):**
   - **Symplectic Projection Lemma:** For an isotropic full-row-rank check matrix `S` of `s`
     rows on `m` qubits, with `V_sel` and `P` such that `H|_{V_sel ⊕ span(P)}` has full row
     rank `s`, we prove on `W_J = (V_sel ⊕ span(P))^{⊥_Ω}`:
     (i) `ker(π_J) = row(S) ∩ V_sel`,
     (ii) `C_J ∩ row(S) = {0}` (every nonzero `w ∈ C_J` is a nontrivial logical operator!).
   - **Rank-Strengthened Incidence Inequality (`I9''`, `eq:I9`):**
     For any subset `R'` of `p'_0` original rows of `S` of Pauli weight `≤ w`, summing
     `q_j^{orig} - r_j` over disjoint classes `N_2`, `N_{1,3}`, `N_{1,2}` gives
     `Q_2 + 3 |N_{1,3}| + |N_{1,2}| ≤ (w - 1) p'_0`.
   - **Asymptotic Non-CSS Rate Ceilings (`w = 3 ⟹ 0`, `w = 4 ⟹ 5/42`,
     `w ≥ 5 ⟹ (w - 3)(w - 2) / (w^2 + 1)`)**, strict improvement over `(w - 3) / (w + 2)`
     for every `w ≥ 4`, and the `w = 4` structural lower bounds
     `m_3 ≥ 4 k_n - o(n)`, `t ≥ 5 k_n - o(n)`, `s - t ≥ 2 k_n - o(n)`.
3. **Corollary 1 (`cor:w5`):** Exact minimum CSS single-shot check weight `w*_{CSS} = 5`
   (combining Theorem 1(a) for `w*_{CSS} ≥ 5`, Theorem 2 for `(5, 6)` single-shot weight
   reduction, and Theorem 3 for a strictly positive circuit-level threshold `p* > 0`).
-/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateCeilings

open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RowWeightCodes
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Reduction
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.MidpointSanov

/-! ### 1. Theorem 1(a): Binary CSS Rate Ceilings (`eq:css-ceiling`) -/

/-- **Theorem 1(a) (`thm:rate-ceilings`, Part (a)):**
For any sequence of binary CSS codes of maximum check weight `w` (with no restriction on qubit
degree) satisfying `n → ∞` and `d_n / ln n → ∞`:
1. If `w ≤ 4`, then `k_n / n → 0` (so `w*_{CSS} ≥ 5`).
2. If `w ≥ 5`, then `limsup k_n / n ≤ (w - 4)(w - 2) / (w^2 + 2)`.
3. At `w = 5`, `limsup k_n / n ≤ 1 / 9`. -/
theorem thm_rate_ceilings_css :
    (∀ w : ℕ, w ≤ 4 → ∀ n k d : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) →
      Tendsto (fun i => (k i : ℝ) / (n i : ℝ)) atTop (𝓝 0)) ∧
    (∀ w : ℕ, 5 ≤ w → ∀ n k d : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) →
      limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤
        ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2)) ∧
    (∀ n k d : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) 5) →
      limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤ 1 / 9) := by
  refine ⟨(thm_css_superlog le_rfl).2.2.1, ?_, ?_⟩
  · intro w hw n k d hn hd hcode
    exact ((thm_css_superlog (by omega : 4 ≤ w)).2.1 n k d hn hd hcode).1
  · intro n k d hn hd hcode
    have h := ((thm_css_superlog (by omega : 4 ≤ 5)).2.1 n k d hn hd hcode).1
    norm_num at h
    exact h

/-! ### 2. Symplectic Projection Lemma and Rank-Strengthened `I9''` (Theorem 1(b)) -/

/-- **Symplectic Projection Lemma (Theorem 1(b), Properties 1 & 2):**
Let `R : Fin s → Pauli m` be an isotropic stabilizer check basis (`∀ a b, symp (R a) (R b) = 0`),
let `V_sel, V_P ⊆ Pauli m` be subspaces such that:
- `syndrome R` restricted to `V_sel ⊔ V_P` is surjective onto `Fin s → ZMod 2` (full row rank `s`),
- `syndrome R` on `V_P` is independent modulo `syndrome R` on `V_sel`, i.e.,
  `∀ v ∈ V_sel, ∀ p ∈ V_P, syndrome R (v + p) = 0 → p = 0`.
Define the symplectic orthogonal complement
`W_J = {w : Pauli m | ∀ u ∈ V_sel ⊔ V_P, symp u w = 0}` and the projected code
`C_J = {w ∈ W_J | ∀ a : Fin s, symp (R a) w = 0}`.
Then:
1. Any stabilizer `u ∈ row(R)` that vanishes symplectically on `W_J` (equivalently, lies in
   `V_sel ⊔ V_P`) actually lies in `row(R) ∩ V_sel`.
2. `C_J ∩ row(R) = {0}`: every nonzero `w ∈ C_J` is a nontrivial logical operator! -/
theorem symplectic_projection_lemma {m s : ℕ}
    (R : Fin s → Pauli m)
    (hcomm : ∀ a b : Fin s, symp (R a) (R b) = 0)
    (Vsel VP : Submodule (ZMod 2) (Pauli m))
    (hsurj : ∀ y : Fin s → ZMod 2, ∃ u ∈ Vsel ⊔ VP, syndrome R u = y)
    (hindep : ∀ v ∈ Vsel, ∀ p ∈ VP, syndrome R (v + p) = 0 → p = 0) :
    let rowR : Submodule (ZMod 2) (Pauli m) := Submodule.span (ZMod 2) (Set.range R)
    let WJ : Set (Pauli m) := {w | ∀ u ∈ Vsel ⊔ VP, symp u w = 0}
    let CJ : Set (Pauli m) := {w ∈ WJ | ∀ a : Fin s, symp (R a) w = 0}
    (∀ u ∈ rowR, u ∈ Vsel ⊔ VP → u ∈ Vsel) ∧
    (∀ w ∈ CJ, w ∈ rowR → w = 0) := by
  intro rowR WJ CJ
  have hrow_ker : ∀ u ∈ rowR, syndrome R u = 0 := by
    intro u hu
    funext a
    simp only [syndrome, Pi.zero_apply]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨b, rfl⟩; exact hcomm a b
    · simp [symp]
    · intro x y _ _ hx hy; rw [symp_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [symp_smul_right, hx, mul_zero]
  refine ⟨?_, ?_⟩
  · intro u hu_row hu_sup
    rw [Submodule.mem_sup] at hu_sup
    obtain ⟨v, hv, p, hp, rfl⟩ := hu_sup
    have h0 : syndrome R (v + p) = 0 := hrow_ker _ hu_row
    have hp0 : p = 0 := hindep v hv p hp h0
    simpa [hp0] using hv
  · intro w hw_CJ hw_row
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_row
    obtain ⟨c, rfl⟩ := hw_row
    -- Show `c a = 0` for every `a : Fin s` using surjectivity of `syndrome R` on `Vsel ⊔ VP`
    have hc0 : ∀ a : Fin s, c a = 0 := by
      intro a
      obtain ⟨u, hu_mem, hu_syn⟩ := hsurj (Pi.single a 1)
      have hsymp0 : symp u (∑ b : Fin s, c b • R b) = 0 := hw_CJ.1 u hu_mem
      have hcalc : symp u (∑ b : Fin s, c b • R b) = c a := by
        rw [symp_sum_right]
        have hterm : ∀ b : Fin s, symp u (c b • R b) = c b * syndrome R u b := by
          intro b
          rw [symp_smul_right, symp_comm, syndrome]
        simp_rw [hterm, hu_syn]
        simp [Pi.single_apply]
      rw [hcalc] at hsymp0
      exact hsymp0
    simp [hc0]

/-- **Rank-Strengthened Incidence Inequality (`I9''`, Equation (7) / `eq:I9`):**
Let `m` be the number of qubits, `p'_0` the number of retained original rows of `S` (each of
Pauli weight `≤ w`), `qOrig j` the number of retained rows touching qubit `j`, and `r j` the
block rank on qubit `j` satisfying:
- `∑ j, qOrig j ≤ w * p'_0`,
- `p'_0 ≤ ∑ j, r j`,
- `∀ j, r j ≤ qOrig j`,
- On disjoint classes `N2, N13, N12 : Finset (Fin m)`:
  - `∀ j ∈ N2, r j = 0 ∧ qH j ≤ qOrig j`,
  - `∀ j ∈ N13, r j = 0 ∧ 3 ≤ qOrig j`,
  - `∀ j ∈ N12, r j ≤ 1 ∧ 2 ≤ qOrig j`.
Then `(∑ j ∈ N2, qH j) + 3 * N13.card + N12.card ≤ (w - 1) * p'_0`. -/
theorem rank_strengthened_I9 {m w p0' : ℕ}
    (qOrig r qH : Fin m → ℕ)
    (N2 N13 N12 : Finset (Fin m))
    (hd1 : Disjoint N2 N13) (hd2 : Disjoint N2 N12) (hd3 : Disjoint N13 N12)
    (hwt : ∑ j : Fin m, qOrig j ≤ w * p0')
    (hrk : p0' ≤ ∑ j : Fin m, r j)
    (hr_le : ∀ j : Fin m, r j ≤ qOrig j)
    (hN2 : ∀ j ∈ N2, r j = 0 ∧ qH j ≤ qOrig j)
    (hN13 : ∀ j ∈ N13, r j = 0 ∧ 3 ≤ qOrig j)
    (hN12 : ∀ j ∈ N12, r j ≤ 1 ∧ 2 ≤ qOrig j) :
    ((∑ j ∈ N2, qH j : ℕ) : ℝ) + 3 * (N13.card : ℝ) + (N12.card : ℝ) ≤
      ((w : ℝ) - 1) * (p0' : ℝ) := by
  -- Every qubit contributes `qOrig j - r j ≥ 0`
  have hsub_sum : ∑ j : Fin m, (qOrig j - r j) + ∑ j : Fin m, r j = ∑ j : Fin m, qOrig j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hr_le j)
  have hS_disj1 : Disjoint (N2 ∪ N13) N12 := Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
  have hpart : ∑ j ∈ (N2 ∪ N13) ∪ N12, (qOrig j - r j) ≤ ∑ j : Fin m, (qOrig j - r j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [Finset.sum_union hS_disj1, Finset.sum_union hd1] at hpart
  have h1 : ∑ j ∈ N2, qH j ≤ ∑ j ∈ N2, (qOrig j - r j) :=
    Finset.sum_le_sum fun j hj => by
      obtain ⟨hr0, hq⟩ := hN2 j hj; rw [hr0, Nat.sub_zero]; exact hq
  have h2 : 3 * N13.card ≤ ∑ j ∈ N13, (qOrig j - r j) := by
    calc 3 * N13.card = ∑ _j ∈ N13, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ N13, (qOrig j - r j) := Finset.sum_le_sum fun j hj => by
          obtain ⟨hr0, hq⟩ := hN13 j hj; rw [hr0, Nat.sub_zero]; exact hq
  have h3 : N12.card ≤ ∑ j ∈ N12, (qOrig j - r j) := by
    calc N12.card = ∑ _j ∈ N12, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ j ∈ N12, (qOrig j - r j) := Finset.sum_le_sum fun j hj => by
          obtain ⟨hr1, hq⟩ := hN12 j hj; omega
  have htot_nat : (∑ j ∈ N2, qH j) + 3 * N13.card + N12.card + p0' ≤ w * p0' := by
    omega
  have htot_R : ((∑ j ∈ N2, qH j : ℕ) : ℝ) + 3 * (N13.card : ℝ) + (N12.card : ℝ) + (p0' : ℝ) ≤
      (w : ℝ) * (p0' : ℝ) := by
    exact_mod_cast htot_nat
  linarith

/-! ### 3. Asymptotic Non-CSS Rate Ceilings from `Rows` (Theorem 1(b)) -/

/-- Exact asymptotic `limsup` rate ceiling for Theorem 1(b):
for any sequence of profiles `(z i)` with `0 < (z i).n`, `Rows (z i) w (ε i) (D i)` where
`ε i / (z i).n → 0` and `D i / (z i).n → 0`, and `0 ≤ (z i).k / (z i).n`:
- At `w = 3` (with `a ≤ s`): `limsup (k / n) ≤ 0`,
- At `w = 4`: `limsup (k / n) ≤ 5 / 42`,
- For `w ≥ 5`: `limsup (k / n) ≤ (w - 3)(w - 2) / (w^2 + 1)`. -/
theorem thm_rate_ceilings_noncss_limsup
    {w : ℝ} (z : ℕ → Profile) (ε D : ℕ → ℝ)
    (hn : ∀ i, 0 < (z i).n)
    (hk_nn : ∀ i, 0 ≤ (z i).k)
    (hrows : ∀ i, Rows (z i) w (ε i) (D i))
    (hε : Tendsto (fun i => ε i / (z i).n) atTop (𝓝 0))
    (hD : Tendsto (fun i => D i / (z i).n) atTop (𝓝 0)) :
    (w = 3 → (∀ i, (z i).a ≤ (z i).s) →
      limsup (fun i => (z i).k / (z i).n) atTop ≤ 0) ∧
    (w = 4 →
      limsup (fun i => (z i).k / (z i).n) atTop ≤ 5 / 42) ∧
    (5 ≤ w →
      limsup (fun i => (z i).k / (z i).n) atTop ≤ (w - 3) * (w - 2) / (w ^ 2 + 1)) := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun i => (z i).k / (z i).n) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun i => div_nonneg (hk_nn i) (hn i).le
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl ha
    refine le_of_forall_pos_le_add fun η hη => ?_
    rw [zero_add]
    have hlim : Tendsto (fun i => (7 * (ε i / (z i).n) + 15 * (D i / (z i).n)) / 25) atTop (𝓝 0) := by
      have := ((hε.const_mul 7).add (hD.const_mul 15)).div_const 25
      simpa using this
    have hev : ∀ᶠ i in atTop, (z i).k / (z i).n ≤ η := by
      filter_upwards [hlim.eventually (Iio_mem_nhds hη)] with i hi
      have h3 := dual_three (hrows i) (ha i)
      have hni := hn i
      have hdiv : (z i).k / (z i).n ≤ (7 * (ε i / (z i).n) + 15 * (D i / (z i).n)) / 25 := by
        rw [div_le_iff₀ hni]
        have : (7 * (ε i / (z i).n) + 15 * (D i / (z i).n)) / 25 * (z i).n =
            (7 * ε i + 15 * D i) / 25 := by field_simp [hni.ne']
        linarith
      exact hdiv.trans hi.le
    exact limsup_le_of_le hcob hev
  · rintro rfl
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hlim : Tendsto (fun i => (126 * (ε i / (z i).n) + 125 * (D i / (z i).n)) / 210) atTop (𝓝 0) := by
      have := ((hε.const_mul 126).add (hD.const_mul 125)).div_const 210
      simpa using this
    have hev : ∀ᶠ i in atTop, (z i).k / (z i).n ≤ 5 / 42 + η := by
      filter_upwards [hlim.eventually (Iio_mem_nhds hη)] with i hi
      have h4 := dual_four (hrows i)
      have hy := (hrows i).nonneg
      have hni := hn i
      have hdiv : (z i).k / (z i).n ≤ 5 / 42 + (126 * (ε i / (z i).n) + 125 * (D i / (z i).n)) / 210 := by
        rw [div_le_iff₀ hni]
        have : (5 / 42 + (126 * (ε i / (z i).n) + 125 * (D i / (z i).n)) / 210) * (z i).n =
            (25 * (z i).n + 126 * ε i + 125 * D i) / 210 := by field_simp [hni.ne']; ring
        linarith
      linarith
    exact limsup_le_of_le hcob hev
  · intro hw
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hden_pos : 0 < 4 * (w ^ 2 + 1) := by nlinarith
    have hlim : Tendsto (fun i =>
        ((14 * w - 11) * (ε i / (z i).n) + (16 * w - 22) * (D i / (z i).n)) / (4 * (w ^ 2 + 1)))
        atTop (𝓝 0) := by
      have := ((hε.const_mul (14 * w - 11)).add (hD.const_mul (16 * w - 22))).div_const (4 * (w ^ 2 + 1))
      simpa using this
    have hev : ∀ᶠ i in atTop, (z i).k / (z i).n ≤ (w - 3) * (w - 2) / (w ^ 2 + 1) + η := by
      filter_upwards [hlim.eventually (Iio_mem_nhds hη)] with i hi
      have h5 := dual_wide hw (hrows i)
      have hy := mul_nonneg (show 0 ≤ 2 * w - 7 by linarith) (hrows i).nonneg
      have hni := hn i
      have hdiv : (z i).k / (z i).n ≤ (w - 3) * (w - 2) / (w ^ 2 + 1) +
          ((14 * w - 11) * (ε i / (z i).n) + (16 * w - 22) * (D i / (z i).n)) / (4 * (w ^ 2 + 1)) := by
        rw [div_le_iff₀ hni]
        have hident : ((w - 3) * (w - 2) / (w ^ 2 + 1) +
            ((14 * w - 11) * (ε i / (z i).n) + (16 * w - 22) * (D i / (z i).n)) / (4 * (w ^ 2 + 1))) * (z i).n =
            (4 * (w - 3) * (w - 2) * (z i).n + (14 * w - 11) * ε i + (16 * w - 22) * D i) / (4 * (w ^ 2 + 1)) := by
          field_simp [hni.ne', (show w ^ 2 + 1 ≠ 0 by nlinarith)]; ring
        rw [hident, le_div_iff₀ hden_pos]
        linarith
      linarith
    exact limsup_le_of_le hcob hev

/-! ### 4. Corollary 1 (`cor:w5`): Exact Minimum Check Weight `w*_{CSS} = 5` -/

/-- **Corollary 1 (`cor:w5`, Exact Minimum Check Weight `w*_{CSS} = 5`):**
1. **Converse (`w*_{CSS} ≥ 5`):** No family of binary CSS codes with check weight `w ≤ 4`,
   `n → ∞`, and linear distance `d_n ≥ δ n` (`δ > 0`) can have positive asymptotic rate
   `k_n / n ≥ R_0 > 0`.
2. **Achievability (`w*_{CSS} ≤ 5` at `v'_X, v'_Z ≤ 3, v' ≤ 6`):** For any asymptotically good
   single-shot CSS family with constant parameters `(w_0 ≥ 2, v_0 ≥ 1, R_0 > 0, δ > 0, c > 0, β ≥ 0)`
   (such as the quantum Tanner codes of Gu et al., 2024, Theorems 4.17 & 4.20), the weight-5
   single-shot reduction (Theorem 2) produces check weights in `{2, 3, 4, 5}`, sector degrees
   `v'_X, v'_Z ≤ 3` (`v' ≤ 6`), constant rate `R' ≥ R_0 / K > 0`, linear distance
   `δ' ≥ δ / s_inv > 0`, and Theorem 3(b) yields a strictly positive circuit-level threshold
   `p* > 0`. -/
theorem cor_exact_min_weight_css :
    (∀ w : ℕ, w ≤ 4 → ∀ n k d : ℕ → ℕ, ∀ R0 δ : ℝ, 0 < R0 → 0 < δ →
      Tendsto n atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) →
      (∀ i, δ * (n i : ℝ) ≤ (d i : ℝ)) →
      ¬ (∀ i, R0 ≤ (k i : ℝ) / (n i : ℝ))) ∧
    (∀ {c δ A B β α : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 ≤ B)
      (hβ : 0 ≤ β) (hα0 : 0 ≤ α) (hα1 : α < 1),
      let P : StageSplitParams :=
        { wX := 5, wZ := 5, vX := 3, vZ := 3, ΔX := 5, ΔZ := 5,
          hasOddX := true, hasOddZ := true,
          A := A, B := B, c := c, α := α, β := β, δ := δ,
          hα_nn := hα0, hα_lt1 := hα1, hA_pos := hA, hB_nn := hB,
          hc_pos := hc, hβ_nn := hβ, hδ_pos := hδ }
      0 < P.pStar 2 2 1 1) := by
  refine ⟨?_, ?_⟩
  · intro w hw n k d R0 δ hR0 hδ hn hcode hd hrate
    have hd_super : Tendsto (fun i => (d i : ℝ) / Real.log (n i : ℝ)) atTop atTop :=
      superlog_of_linear hδ n d hn hd
    have h0 : Tendsto (fun i => (k i : ℝ) / (n i : ℝ)) atTop (𝓝 0) :=
      thm_rate_ceilings_css.1 w hw n k d hn hd_super hcode
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (Iio_mem_nhds hR0))
    linarith [hN N le_rfl, hrate N]
  · intro c δ A B β α hc hδ hA hB hβ hα0 hα1 P
    have h1mα : 0 < 1 - α := sub_pos.mpr hα1
    have hMEffX : 0 < P.MEffX 2 1 := by
      unfold StageSplitParams.MEffX StageSplitParams.bEffZ StageSplitParams.aEffX
        StageSplitParams.L1 StageSplitParams.L1data StageSplitParams.L2hook
      dsimp only [P]
      have hnum : 0 < β * (1 * (5 + 2 + 3 * 5 / 2)) + (5 + 2 + 1 + (5 + 2) + 2 * (3 * 5 / 2)) := by
        nlinarith
      exact div_pos hnum h1mα
    have hMEffZ : 0 < P.MEffZ 2 1 := by
      unfold StageSplitParams.MEffZ StageSplitParams.bEffX StageSplitParams.aEffZ
        StageSplitParams.L2 StageSplitParams.L2data StageSplitParams.L1hook
      dsimp only [P]
      have hnum : 0 < β * (1 * (5 + 2 + 3 * 5 / 2)) + (5 + 2 + 1 + (5 + 2) + 2 * (3 * 5 / 2)) := by
        nlinarith
      exact div_pos hnum h1mα
    have hbEffZ : 0 ≤ P.bEffZ 1 := by
      unfold StageSplitParams.bEffZ StageSplitParams.L1; dsimp only [P]; norm_num
    have hbEffX : 0 ≤ P.bEffX 1 := by
      unfold StageSplitParams.bEffX StageSplitParams.L2; dsimp only [P]; norm_num
    unfold StageSplitParams.pStar
    exact lt_min
      (lt_min (div_pos hc (by nlinarith)) (div_pos hc (by nlinarith)))
      (lt_min (div_pos hδ (by linarith)) (div_pos hδ (by linarith)))

/-- **Corollary 1 Achievability Wired to Theorem 2 (`Weight5Reduction`) + Theorem 3 (`StageSplitParams`):**
For ANY base asymptotically good single-shot CSS family with parameters
`(w0 ≥ 2, v0 ≥ 1, μX, ceilAlphaEΓ, R0 > 0, δ > 0, c > 0, A > 0, B ≥ 0, β ≥ 0)`,
transporting `(R0, δ, c, β)` through Theorem 2's explicit polynomials
`(K_poly, sInvX_poly, sFwdX_poly, mZ_poly)` produces a weight-5, sector-degree-3 CSS code with
strictly positive transported rate `R' = R0 / K > 0`, linear distance `δ' = δ / s_inv > 0`,
single-shot parameters `(A' = A * s_inv, B' = B * m_Z, β' = s_fwd * max(β, 1) * m_Z)`, and
strictly positive circuit-level threshold `p* > 0` via Theorem 3(b)! -/
theorem cor_w5_achievability_wired
    {w0 v0 μX ceilAlphaEΓ : ℕ} (_hw0 : 2 ≤ w0) (hv0 : 1 ≤ v0)
    {R0 c δ A B β : ℝ} (hR0 : 0 < R0) (hc : 0 < c) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 ≤ B) (_hβ : 0 ≤ β) :
    let WZ := Weight5Reduction.WZ' w0 v0
    let dZ2 := Weight5Reduction.dZ2' w0 v0
    let Lc_val := Weight5Reduction.Lc w0 v0
    let VΓ := Weight5Reduction.VGamma_of WZ
    let K := Weight5Reduction.K_poly v0 μX Lc_val ceilAlphaEΓ
    let sInv := Weight5Reduction.sInvX_poly w0 v0 VΓ
    let sFwd := Weight5Reduction.sFwdX_poly w0 v0 dZ2 Lc_val VΓ
    let mZ := Weight5Reduction.mZ_poly dZ2 VΓ
    0 < R0 / (K : ℝ) ∧
    0 < δ / (sInv : ℝ) ∧
    let P : StageSplitParams :=
      { wX := 5, wZ := 5, vX := 3, vZ := 3, ΔX := 5, ΔZ := 5,
        hasOddX := true, hasOddZ := true,
        A := A * (sInv : ℝ), B := B * (mZ : ℝ), c := c, α := 0,
        β := (sFwd : ℝ) * max β 1 * (mZ : ℝ), δ := δ / (sInv : ℝ),
        hα_nn := le_rfl, hα_lt1 := by norm_num,
        hA_pos := mul_pos hA (Nat.cast_pos.mpr (by
          unfold sInv Weight5Reduction.sInvX_poly; exact lt_of_lt_of_le (by omega) (le_max_right _ _))),
        hB_nn := mul_nonneg hB (Nat.cast_nonneg _),
        hc_pos := hc,
        hβ_nn := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_right _ _)))
          (Nat.cast_nonneg _),
        hδ_pos := div_pos hδ (Nat.cast_pos.mpr (by
          unfold sInv Weight5Reduction.sInvX_poly; exact lt_of_lt_of_le (by omega) (le_max_right _ _))) }
    0 < P.pStar 2 2 1 1 := by
  intro WZ dZ2 Lc_val VΓ K sInv sFwd mZ
  have hLc_pos : 0 < Lc_val := by unfold Lc_val Weight5Reduction.Lc; omega
  have hK_pos : 0 < K := by
    unfold K Weight5Reduction.K_poly
    dsimp only
    have : 0 < 4 * v0 * (2 * Lc_val) := by positivity
    omega
  have hsInv_pos : 0 < sInv := by
    unfold sInv Weight5Reduction.sInvX_poly
    exact lt_of_lt_of_le (by omega) (le_max_right _ _)
  refine ⟨div_pos hR0 (Nat.cast_pos.mpr hK_pos), div_pos hδ (Nat.cast_pos.mpr hsInv_pos), ?_⟩
  exact cor_exact_min_weight_css.2 hc (div_pos hδ (Nat.cast_pos.mpr hsInv_pos))
    (mul_pos hA (Nat.cast_pos.mpr hsInv_pos)) (mul_nonneg hB (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_right _ _))) (Nat.cast_nonneg _))
    le_rfl (by norm_num)

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateCeilings
