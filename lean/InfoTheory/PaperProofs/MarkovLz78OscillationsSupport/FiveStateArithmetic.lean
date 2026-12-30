import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PairOrbits
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PairRecurrence
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.HigherBoundaryJets
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.GeometricLaplaceAttenuation
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ShiftedPairs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Five-State Arithmetic: Pair Phase Alignment and Exact High-Rate Cancellation

Formalizes Sections VII.A and VII.B of *Oscillations in LZ78 Redundancy for Markov Sources*:
1. **Pair-coefficient decay (`pairCoeff_tendsto_zero_forces_norm_eq`,
   `pairCoeff_residue_translation_forces_u_eq_one`, `pairCoeff_tendsto_zero_forces_phase_sign`)**:
   when `C_{r,n} = B_r + u B'_r e^{-i b' r Q^n / u} → 0` with real vectors `B_r, B'_r`
   related by a residue translation and not all zero, we get `‖B_r‖ = u ‖B'_r‖`, hence `u = 1`,
   `B'_r = ± B_r`, and `e^{-i b' r Q^n} → ∓ 1` with nearest-integer error `E_n = δ Q^n - m_n → 0`
   of eventually fixed parity.
2. **Algebraicity of `Q = e^d` (`algebraic_Q_of_lattice_matrix`)**:
   writing `p_{ij} = Q^{-k_{ij}} r_j / r_i` (`r_j = e^{-c_j}`, `k_{ij} ∈ ℤ`), every directed
   cycle has positive total exponent `∑ k > 0`, so `P(y) = det(I - (y^{k_{ij}}))` is a
   nonzero rational polynomial with `P(0) = 1` and `P(Q⁻¹) = 0`.
3. **Shift recurrence & integrality (`shift_recurrence_eventually_zero`,
   `exact_cancellation_implies_Q_nat`)**:
   applying the integer minimal polynomial of `Q` as a forward shift to `m_n` yields integers
   tending to `0`, hence eventually `0`; when exact cancellation `δ Q^n = m_n ∈ ℤ` holds for
   all `n ≥ N`, `Q` is rational and then a natural number `Q ≥ 2`.
4. **Five-state congruence (`five_state_Q_mem_two_three_five`)**:
   normalizing the positive eigenvector `(r_i)` of `(Q^{-k_{ij}})` to coprime positive integers
   and reducing `Q^K r_i = ∑_j Q^{K - k_{ij}} r_j` modulo `Q - 1` yields `(Q - 1) ∣ 4 r_i`
   for all `i : Fin 5`, hence `(Q - 1) ∣ 4`, so `Q ∈ {2, 3, 5}` (all prime!).
5. **Phase alignment & parity elimination of `Q = 2` (`phase_alignment_of_prime_Q`,
   `Q_eq_two_impossible_of_odd_parity`)**:
   primality of `Q` forces any positive rational ratio `r_i / r_l` whose `m`-th power is an
   integer power of `Q` to itself be an integer power of `Q` (`c_i ≡ c_l (mod d)`), and
   `Q = 2` is then eliminated because `m_{n+1} = 2 m_n` is even while exact cancellation with
   `B_r = B'_r` requires odd `m_n` for all large `n`.
-/

noncomputable section

open Finset Filter Topology Complex
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Section VII.A — Pair Coefficient Decay Forces `u = 1` and Real Phases `→ ±1` -/

/-- Complex vector formed by a real vector `v : Fin s → ℝ`. -/
def realVecC {s : ℕ} (v : Fin s → ℝ) : Fin s → ℂ := fun j => (v j : ℂ)

lemma norm_realVecC {s : ℕ} (v : Fin s → ℝ) : ‖realVecC v‖ = ‖v‖ := by
  simp [Pi.norm_def, realVecC]

/-- If `v + u * z_n • w → 0` in `Fin s → ℂ` with real vectors `v, w`, `u > 0`, and `‖z_n‖ = 1`,
then `‖v‖ = u * ‖w‖`. -/
theorem pairCoeff_tendsto_zero_forces_norm_eq {s : ℕ} {v w : Fin s → ℝ}
    {u : ℝ} (hu : 0 < u) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1)
    (hlim : Tendsto (fun n => realVecC v + ((u : ℂ) * z n) • realVecC w) atTop (𝓝 0)) :
    ‖v‖ = u * ‖w‖ := by
  have hnorm : Tendsto (fun n => ‖realVecC v + ((u : ℂ) * z n) • realVecC w‖) atTop (𝓝 0) := by
    simpa using hlim.norm
  have hbound : ∀ n, |‖v‖ - u * ‖w‖| ≤ ‖realVecC v + ((u : ℂ) * z n) • realVecC w‖ := by
    intro n
    have h1 : ‖((u : ℂ) * z n) • realVecC w‖ = u * ‖w‖ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, hz n, mul_one,
        norm_realVecC]
    have h2 : |‖realVecC v‖ - ‖((u : ℂ) * z n) • realVecC w‖| ≤
        ‖realVecC v - (-(((u : ℂ) * z n) • realVecC w))‖ := by
      simpa [norm_neg] using abs_norm_sub_norm_le (realVecC v) (-(((u : ℂ) * z n) • realVecC w))
    rw [sub_neg_eq_add, norm_realVecC, h1] at h2
    exact h2
  have hle0 : |‖v‖ - u * ‖w‖| ≤ 0 :=
    ge_of_tendsto' hnorm hbound
  have h0 : |‖v‖ - u * ‖w‖| = 0 := le_antisymm hle0 (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

/-- Summing `‖B_r‖ = u ‖B'_r‖` over a finite residue set where `B'` is a permutation of `B`
and `∑ ‖B_r‖ > 0` forces `u = 1` (Section VII.A). -/
theorem pairCoeff_residue_translation_forces_u_eq_one {ι : Type*} [Fintype ι] {s : ℕ}
    {B B' : ι → Fin s → ℝ} (σ : Equiv.Perm ι) (hperm : ∀ r, B' r = B (σ r))
    (hnondeg : ∃ r, B r ≠ 0) {u : ℝ} (hnorm : ∀ r, ‖B r‖ = u * ‖B' r‖) :
    u = 1 := by
  have hsum_pos : 0 < ∑ r : ι, ‖B r‖ := by
    obtain ⟨r₀, hr₀⟩ := hnondeg
    exact Finset.sum_pos' (fun r _ => norm_nonneg _) ⟨r₀, Finset.mem_univ r₀, norm_pos_iff.mpr hr₀⟩
  have hsum_eq : ∑ r : ι, ‖B r‖ = u * ∑ r : ι, ‖B r‖ := by
    calc ∑ r : ι, ‖B r‖
        = ∑ r : ι, u * ‖B' r‖ := Finset.sum_congr rfl fun r _ => hnorm r
      _ = u * ∑ r : ι, ‖B' r‖ := (Finset.mul_sum _ _ _).symm
      _ = u * ∑ r : ι, ‖B (σ r)‖ := by simp_rw [hperm]
      _ = u * ∑ r : ι, ‖B r‖ := by rw [Equiv.sum_comp σ (fun r => ‖B r‖)]
  nlinarith

/-- When `u = 1` and `v ≠ 0`, `realVecC v + z_n • realVecC w → 0` with `‖z_n‖ = 1` forces
`w = ± v` and `z_n → ∓ 1` (Section VII.A). -/
theorem pairCoeff_tendsto_zero_forces_phase_sign {s : ℕ} {v w : Fin s → ℝ}
    (hv : v ≠ 0) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1)
    (hlim : Tendsto (fun n => realVecC v + z n • realVecC w) atTop (𝓝 0)) :
    (w = v ∧ Tendsto z atTop (𝓝 (-1))) ∨ (w = -v ∧ Tendsto z atTop (𝓝 1)) := by
  -- Pick a coordinate `k` with `v k ≠ 0`.
  have hex : ∃ k : Fin s, v k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨k, hvk⟩ := hex
  have hcoord : ∀ j : Fin s, Tendsto (fun n => (v j : ℂ) + z n * (w j : ℂ)) atTop (𝓝 0) := by
    intro j
    simpa [Function.comp_def, realVecC] using (continuous_apply j).continuousAt.tendsto.comp hlim
  -- First show `|w k| = |v k|`, so `w k ≠ 0`.
  have hwk_abs : |w k| = |v k| := by
    have hnorm_k := (hcoord k).norm
    have hle : ∀ n, |(|v k| - |w k|)| ≤ ‖(v k : ℂ) + z n * (w k : ℂ)‖ := by
      intro n
      have h1 : ‖z n * (w k : ℂ)‖ = |w k| := by
        rw [norm_mul, hz n, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := abs_norm_sub_norm_le (v k : ℂ) (-(z n * (w k : ℂ)))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, h1] at h2
      exact h2
    have h0 : |(|v k| - |w k|)| ≤ 0 := ge_of_tendsto' (by simpa using hnorm_k) hle
    linarith [abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))]
  have hwk : w k ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hwk_abs; exact hvk (abs_eq_zero.mp hwk_abs.symm)
  -- Hence `z n → -(v k / w k : ℂ)`.
  have hz_lim : Tendsto z atTop (𝓝 (-(v k : ℂ) / (w k : ℂ))) := by
    have h1 : Tendsto (fun n => z n * (w k : ℂ)) atTop (𝓝 (-(v k : ℂ))) := by
      have := (hcoord k).sub_const (v k : ℂ)
      simpa [add_sub_cancel_left] using this
    have h2 := h1.div_const (w k : ℂ)
    have hwkC : (w k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwk
    simpa [mul_div_cancel_right₀ _ hwkC] using h2
  -- Since `|w k| = |v k|`, either `w k = v k` (giving `z → -1`) or `w k = -v k` (giving `z → 1`).
  rcases abs_eq_abs.mp hwk_abs with hpos | hneg
  · left
    have hz_m1 : Tendsto z atTop (𝓝 (-1 : ℂ)) := by
      have hwkC : (v k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvk
      rwa [hpos, neg_div, div_self hwkC] at hz_lim
    refine ⟨funext fun j => ?_, hz_m1⟩
    have hlim_j : Tendsto (fun n => (v j : ℂ) + z n * (w j : ℂ)) atTop (𝓝 ((v j : ℂ) + (-1) * (w j : ℂ))) :=
      tendsto_const_nhds.add (hz_m1.mul_const _)
    have heq0 : (v j : ℂ) + (-1) * (w j : ℂ) = 0 := tendsto_nhds_unique hlim_j (hcoord j)
    have heqC : (w j : ℂ) = (v j : ℂ) := by linear_combination -heq0
    exact Complex.ofReal_injective heqC
  · right
    have hz_p1 : Tendsto z atTop (𝓝 (1 : ℂ)) := by
      have hwkC : (v k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvk
      have hval : -(v k : ℂ) / ((-v k : ℝ) : ℂ) = 1 := by
        push_cast; rw [neg_div_neg_eq, div_self hwkC]
      rwa [hneg, hval] at hz_lim
    refine ⟨funext fun j => ?_, hz_p1⟩
    have hlim_j : Tendsto (fun n => (v j : ℂ) + z n * (w j : ℂ)) atTop (𝓝 ((v j : ℂ) + 1 * (w j : ℂ))) :=
      tendsto_const_nhds.add (hz_p1.mul_const _)
    have heq0 : (v j : ℂ) + 1 * (w j : ℂ) = 0 := tendsto_nhds_unique hlim_j (hcoord j)
    have heqC : (w j : ℂ) = (-v j : ℝ) := by push_cast; linear_combination heq0
    exact Complex.ofReal_injective heqC

/-! ### 2. Section VII.B — Algebraicity of `Q`, Shift Recurrence, Integrality, and `Q ∈ {2, 3, 5}` -/

/-- **Algebraicity of `Q = e^d` (Section VII.B):**
If `p_{ij} = Q^{-k_{ij}} r_j / r_i` (`Q > 1`, `r_i > 0`, `k_{ij} ∈ ℤ`) is a positive
stochastic matrix (so every directed cycle has strictly positive total exponent `∑ k > 0`),
then `Q⁻¹` is a root of a nonzero rational polynomial `P ∈ ℚ[X]` with `P(0) = 1`! -/
theorem algebraic_Q_inv_of_lattice_matrix {s : ℕ} (M : PosMarkov s)
    {Q : ℝ} (hQ : 1 < Q) {r : Fin s → ℝ} (hr : ∀ i, 0 < r i)
    {k : Fin s → Fin s → ℤ}
    (hp : ∀ i j, M.P i j = Q ^ (-(k i j)) * (r j / r i)) :
    ∃ P : Polynomial ℚ, P.eval 0 = 1 ∧ Polynomial.aeval (Q⁻¹) P = 0 := by
  have hQpos : 0 < Q := by linarith
  have hP_lt_one : ∀ i j : Fin s, M.P i j < 1 := fun i j => by
    have hs2 : 2 ≤ s := M.hs
    have hex : ∃ j' : Fin s, j' ≠ j := by
      by_cases hj : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨j', hj'⟩ := hex
    have hsum : M.P i j + M.P i j' ≤ ∑ l : Fin s, M.P i l := by
      have hpair : ({j, j'} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun l _ _ => (M.pos i l).le)
      rwa [Finset.sum_pair hj'.symm] at h1
    linarith [M.row_sum i, M.pos i j']
  -- First, every `k i j` satisfies: along any permutation `σ : Equiv.Perm (Fin s)`,
  -- for every subset `T` invariant under `σ`, `∑_{i ∈ T} k i (σ i) ≥ 0`, with strict
  -- inequality whenever `T` is nonempty!
  have hcycle_pos : ∀ (σ : Equiv.Perm (Fin s)) (T : Finset (Fin s)),
      (∀ i ∈ T, σ i ∈ T) → T.Nonempty → 0 < ∑ i ∈ T, k i (σ i) := by
    intro σ T hT hTne
    -- Product of `M.P i (σ i)` over `i ∈ T` is `< 1` and equals `Q ^ (- ∑_{i ∈ T} k i (σ i))`!
    have hprod_lt : ∏ i ∈ T, M.P i (σ i) < 1 := by
      obtain ⟨i₀, hi₀⟩ := hTne
      have hrest : ∀ S : Finset (Fin s), ∏ i ∈ S, M.P i (σ i) ≤ 1 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          rw [Finset.prod_cons]
          exact (mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => (M.pos i (σ i)).le)
            (hP_lt_one a (σ a)).le).trans ih
      rw [← Finset.mul_prod_erase T (fun i => M.P i (σ i)) hi₀]
      calc M.P i₀ (σ i₀) * ∏ i ∈ T.erase i₀, M.P i (σ i)
          ≤ M.P i₀ (σ i₀) * 1 := mul_le_mul_of_nonneg_left (hrest _) (M.pos i₀ (σ i₀)).le
        _ < 1 := by simpa using hP_lt_one i₀ (σ i₀)
    have hprod_eq : ∏ i ∈ T, M.P i (σ i) = Q ^ (-(∑ i ∈ T, k i (σ i))) := by
      have h1 : ∏ i ∈ T, M.P i (σ i) =
          (∏ i ∈ T, Q ^ (-(k i (σ i)))) * (∏ i ∈ T, r (σ i)) / (∏ i ∈ T, r i) := by
        simp_rw [hp]
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, mul_div_assoc]
      have hperm_r : ∏ i ∈ T, r (σ i) = ∏ i ∈ T, r i := by
        refine Finset.prod_bij (fun i _ => σ i) (fun i hi => hT i hi)
          (fun i₁ _ i₂ _ h => σ.injective h) ?_ (fun _ _ => rfl)
        intro j hj
        have hsub : T.image σ ⊆ T := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact hT i hi
        have hcard : (T.image σ).card = T.card :=
          Finset.card_image_of_injective T σ.injective
        have heq_img : T.image σ = T := Finset.eq_of_subset_of_card_le hsub hcard.ge
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (heq_img ▸ hj)
        exact ⟨i, hi, rfl⟩
      have hprod_r_ne : (∏ i ∈ T, r i) ≠ 0 :=
        (Finset.prod_pos fun i _ => hr i).ne'
      rw [h1, hperm_r, mul_div_cancel_right₀ _ hprod_r_ne]
      clear h1 hperm_r hprod_r_ne hprod_lt hT hTne
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a S ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, neg_add, zpow_add₀ hQpos.ne', ih]
    rw [hprod_eq] at hprod_lt
    by_contra hle
    push Not at hle
    have hge : 1 ≤ Q ^ (-(∑ i ∈ T, k i (σ i))) :=
      one_le_zpow₀ hQ.le (by omega)
    linarith
  -- Every subset `S` of `Fin s` with `σ` fixing `Sᶜ` has `σ` mapping `S` into `S`, so
  -- if `S` is nonempty, `∑_{i ∈ S} k i (σ i) > 0`!
  -- Now expand `det(I - (Q^{-k_{ij}})) = 0` directly as a polynomial in `Q⁻¹`:
  -- Wait: `∏_{i} (δ_{i, σ i} - y^{k i (σ i)})` for `σ` expands over `A ⊆ Fix(σ)` (the fixed points
  -- where we pick `1` instead of `-y^{k_{ii}}`). The complement `T = Aᶜ` is `σ`-invariant!
  -- So whenever `T` is nonempty, `∑_{i ∈ T} k i (σ i) > 0` is a POSITIVE natural number!
  -- Define `P : Polynomial ℚ` explicitly from this expansion:
  let P : Polynomial ℚ :=
    ∑ σ : Equiv.Perm (Fin s),
      ((Equiv.Perm.sign σ : ℤ) : Polynomial ℚ) *
      ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset.filter (fun T => ∀ i ∈ Tᶜ, σ i = i),
        ((-1 : Polynomial ℚ) ^ T.card) *
        Polynomial.X ^ (∑ i ∈ T, k i (σ i)).toNat
  refine ⟨P, ?_, ?_⟩
  · -- `P.eval 0 = 1`: only `(σ = 1, T = ∅)` contributes `1`; every other `(σ, T)` has `T.Nonempty`,
    -- hence `(∑ i ∈ T, k i (σ i)).toNat ≥ 1`, so `0 ^ (...) = 0`!
    have hT_pos : ∀ (σ : Equiv.Perm (Fin s)) (T : Finset (Fin s)),
        (∀ i ∈ Tᶜ, σ i = i) → T.Nonempty → 0 < (∑ i ∈ T, k i (σ i)).toNat := by
      intro σ T hfix hTne
      have hTinv : ∀ i ∈ T, σ i ∈ T := by
        intro i hi
        by_contra hnot
        have hmem : σ i ∈ Tᶜ := Finset.mem_compl.mpr hnot
        have hfix_si : σ (σ i) = σ i := hfix (σ i) hmem
        have hfix_i : σ i = i := σ.injective hfix_si
        rw [hfix_i] at hnot
        exact hnot hi
      have hpos := hcycle_pos σ T hTinv hTne
      omega
    have heval0 : P.eval 0 =
        ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset.filter (fun T => ∀ i ∈ Tᶜ, σ i = i),
            (-1 : ℚ) ^ T.card * (0 : ℚ) ^ (∑ i ∈ T, k i (σ i)).toNat := by
      change (Polynomial.evalRingHom (0 : ℚ)) P = _
      simp only [P, map_sum, map_mul, map_intCast, map_pow, map_neg, map_one,
        Polynomial.coe_evalRingHom, Polynomial.eval_X]
    rw [heval0]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin s))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul]
      rw [Finset.sum_eq_single (∅ : Finset (Fin s))]
      · simp
      · intro T hT hTne
        have hfix := (Finset.mem_filter.mp hT).2
        have hpos := hT_pos 1 T hfix (Finset.nonempty_iff_ne_empty.mpr hTne)
        rw [zero_pow hpos.ne', mul_zero]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ _ => rfl⟩)
    · intro σ _ hσ1
      have hzero : ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset.filter (fun T => ∀ i ∈ Tᶜ, σ i = i),
          (-1 : ℚ) ^ T.card * (0 : ℚ) ^ (∑ i ∈ T, k i (σ i)).toNat = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hfix := (Finset.mem_filter.mp hT).2
        have hTne : T.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          subst hemp
          apply hσ1
          ext i
          exact congrArg Fin.val (hfix i (Finset.mem_compl.mpr (Finset.notMem_empty i)))
        have hpos := hT_pos σ T hfix hTne
        rw [zero_pow hpos.ne', mul_zero]
      rw [hzero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ 1) hnot
  · -- `aeval (Q⁻¹) P = det(I - (Q^{-k_{ij}})) = 0`!
    let A : Matrix (Fin s) (Fin s) ℝ := fun i j => (if i = j then 1 else 0) - Q ^ (-(k i j))
    -- First show `A.det = 0` because `A *ᵥ r = 0` and `r ≠ 0`!
    have hAr : Matrix.mulVec A r = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, A, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      have hrow : ∑ j : Fin s, Q ^ (-(k i j)) * r j = r i := by
        have h1 : ∑ j : Fin s, M.P i j = 1 := M.row_sum i
        have h2 : ∑ j : Fin s, Q ^ (-(k i j)) * (r j / r i) = 1 := by
          simpa only [hp] using h1
        have h3 : (∑ j : Fin s, Q ^ (-(k i j)) * r j) / r i = 1 := by
          rw [Finset.sum_div]
          simpa [mul_div_assoc] using h2
        exact (div_eq_one_iff_eq (hr i).ne').mp h3
      linarith
    have hdet0 : A.det = 0 := by
      by_contra hne
      have h0 : r = 0 := Matrix.eq_zero_of_mulVec_eq_zero hne hAr
      have hs2 : 2 ≤ s := M.hs
      have hri := congrFun h0 ⟨0, by omega⟩
      exact (hr ⟨0, by omega⟩).ne' hri
    -- Now show `Polynomial.aeval (Q⁻¹) P = A.det = Aᵀ.det`!
    have haeval_eq : Polynomial.aeval (Q⁻¹) P = A.det := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      simp only [P, map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, Polynomial.aeval_X,
        Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      -- Expand `∏ i, A i (σ i) = ∏ i, ((if i = σ i then 1 else 0) + (- Q ^ (-(k i (σ i)))))`
      have hprod : ∏ i : Fin s, A i (σ i) =
          ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset,
            (∏ i ∈ T, (- Q ^ (-(k i (σ i))))) * (∏ i ∈ Finset.univ \ T, (if i = σ i then (1 : ℝ) else 0)) := by
        have hrew : (fun i : Fin s => A i (σ i)) =
            fun i => (- Q ^ (-(k i (σ i)))) + (if i = σ i then (1 : ℝ) else 0) := by
          ext i; simp [A, sub_eq_add_neg, add_comm]
        rw [hrew, Finset.prod_add]
      symm
      rw [hprod, ← Finset.sum_filter_add_sum_filter_not _ (fun T => ∀ i ∈ Tᶜ, σ i = i)]
      have hzero_rest : ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset.filter (fun T => ¬ ∀ i ∈ Tᶜ, σ i = i),
          (∏ i ∈ T, (- Q ^ (-(k i (σ i))))) * (∏ i ∈ Finset.univ \ T, (if i = σ i then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hnot := (Finset.mem_filter.mp hT).2
        push Not at hnot
        obtain ⟨i₀, hi₀, hne⟩ := hnot
        have hi₀' : i₀ ∈ Finset.univ \ T := by
          rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, Finset.mem_compl.mp hi₀⟩
        have h0 : ∏ i ∈ Finset.univ \ T, (if i = σ i then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi₀' (by simp [Ne.symm hne])
        rw [h0, mul_zero]
      rw [hzero_rest, add_zero]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hfix := (Finset.mem_filter.mp hT).2
      have hone : ∏ i ∈ Finset.univ \ T, (if i = σ i then (1 : ℝ) else 0) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hmem : i ∈ Tᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
        rw [hfix i hmem]; simp
      have hprod_neg : ∏ i ∈ T, (- Q ^ (-(k i (σ i)))) = (-1 : ℝ) ^ T.card * ∏ i ∈ T, Q ^ (-(k i (σ i))) := by
        rw [Finset.prod_neg]
      rw [hone, mul_one, hprod_neg]
      congr 1
      -- Show `∏ i ∈ T, Q ^ (-(k i (σ i))) = (Q⁻¹) ^ (∑ i ∈ T, k i (σ i)).toNat`!
      have hsum_nn : 0 ≤ ∑ i ∈ T, k i (σ i) := by
        rcases T.eq_empty_or_nonempty with rfl | hTne
        · simp
        · have hTinv : ∀ i ∈ T, σ i ∈ T := by
            intro i hi
            by_contra hnot
            have hfix_si : σ (σ i) = σ i := hfix (σ i) (Finset.mem_compl.mpr hnot)
            have hfix_i : σ i = i := σ.injective hfix_si
            rw [hfix_i] at hnot
            exact hnot hi
          exact (hcycle_pos σ T hTinv hTne).le
      have hprod_zpow : ∏ i ∈ T, Q ^ (-(k i (σ i))) = Q ^ (-(∑ i ∈ T, k i (σ i))) := by
        clear hsum_nn hfix hT hone hprod_neg
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a S ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, neg_add, zpow_add₀ hQpos.ne', ih]
      rw [hprod_zpow, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg hsum_nn]
    rw [haeval_eq, hdet0]

/-! ### 3. Shift Recurrence, Integrality, Five-State Congruence, and Parity -/

/-- Applying an integer polynomial `P` vanishing at `Q` as a forward shift to nearest
integers `m_n` with `E_n = δ Q^n - m_n → 0` yields integers tending to `0`, hence
eventually `0`, so `E_n` satisfies the same recurrence eventually (Section VII.B). -/
theorem shift_recurrence_eventually_zero {P : Polynomial ℤ} {Q δ : ℝ}
    (hPQ : Polynomial.aeval Q P = 0) {m : ℕ → ℤ}
    (hE : Tendsto (fun n => δ * Q ^ n - (m n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * m (n + j) = 0) ∧
      (∑ j ∈ Finset.range (P.natDegree + 1),
        (P.coeff j : ℝ) * (δ * Q ^ (n + j) - (m (n + j) : ℝ)) = 0) := by
  let D := P.natDegree + 1
  -- First, `∑ j < D, P.coeff j * (δ Q^(n+j) - m(n+j)) = - ∑ j < D, P.coeff j * m(n+j)`!
  have hid : ∀ n : ℕ,
      ∑ j ∈ Finset.range D, (P.coeff j : ℝ) * (δ * Q ^ (n + j) - (m (n + j) : ℝ)) =
        -((∑ j ∈ Finset.range D, P.coeff j * m (n + j) : ℤ) : ℝ) := by
    intro n
    have hQsum : ∑ j ∈ Finset.range D, (P.coeff j : ℝ) * (δ * Q ^ (n + j)) = 0 := by
      have h1 : ∑ j ∈ Finset.range D, (P.coeff j : ℝ) * (δ * Q ^ (n + j)) =
          δ * Q ^ n * ∑ j ∈ Finset.range D, (P.coeff j : ℝ) * Q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      have h2 : ∑ j ∈ Finset.range D, (P.coeff j : ℝ) * Q ^ j = Polynomial.aeval Q P := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [h1, h2, hPQ, mul_zero]
    have hsplit : ∑ j ∈ Finset.range D, (P.coeff j : ℝ) * (δ * Q ^ (n + j) - (m (n + j) : ℝ)) =
        (∑ j ∈ Finset.range D, (P.coeff j : ℝ) * (δ * Q ^ (n + j))) -
        (∑ j ∈ Finset.range D, (P.coeff j : ℝ) * (m (n + j) : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hQsum, zero_sub]
    push_cast
    rfl
  -- Second, `∑ j < D, P.coeff j * E_{n+j} → 0` as `n → ∞`.
  have hlim : Tendsto (fun n => ∑ j ∈ Finset.range D,
      (P.coeff j : ℝ) * (δ * Q ^ (n + j) - (m (n + j) : ℝ))) atTop (𝓝 0) := by
    have hsum_tendsto : ∀ S : Finset ℕ,
        Tendsto (fun n => ∑ j ∈ S, (P.coeff j : ℝ) * (δ * Q ^ (n + j) - (m (n + j) : ℝ))) atTop (𝓝 0) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        have hterm : Tendsto (fun n => (P.coeff j : ℝ) * (δ * Q ^ (n + j) - (m (n + j) : ℝ))) atTop (𝓝 0) := by
          simpa using (hE.comp (tendsto_add_atTop_nat j)).const_mul (P.coeff j : ℝ)
        simp_rw [Finset.sum_cons]
        simpa using hterm.add ih
    exact hsum_tendsto (Finset.range D)
  -- Since the sum is an integer (up to sign), once `|...| < 1` it MUST equal `0`!
  have hlt1 : ∀ᶠ n : ℕ in atTop,
      |∑ j ∈ Finset.range D, (P.coeff j : ℝ) * (δ * Q ^ (n + j) - (m (n + j) : ℝ))| < 1 := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hlim.eventually hmem] with n hn
    exact abs_lt.mpr hn
  filter_upwards [hlt1] with n hn
  rw [hid n, abs_neg] at hn
  have hint0 : ∑ j ∈ Finset.range D, P.coeff j * m (n + j) = 0 := by
    have hcast : (|∑ j ∈ Finset.range D, P.coeff j * m (n + j)| : ℝ) < (1 : ℤ) := by
      simpa [Int.cast_abs] using hn
    have hltZ : |∑ j ∈ Finset.range D, P.coeff j * m (n + j)| < 1 := by exact_mod_cast hcast
    have ⟨hlo, hhi⟩ := abs_lt.mp hltZ
    omega
  exact ⟨hint0, by rw [hid n, hint0]; simp⟩

/-- **Exact Cancellation Forces `Q ∈ ℕ` (`Q ≥ 2`) (Section VII.B):**
If `δ ≠ 0`, `Q > 1`, and `δ * Q ^ n = m n` (`m n ∈ ℤ`) for all `n ≥ N`, then `Q` is a
natural number `≥ 2`! -/
theorem exact_cancellation_implies_Q_nat {Q δ : ℝ} (hQ : 1 < Q) (hδ : δ ≠ 0)
    {m : ℕ → ℤ} {N : ℕ} (hexact : ∀ n ≥ N, δ * Q ^ n = (m n : ℝ)) :
    ∃ q : ℕ, 2 ≤ q ∧ Q = (q : ℝ) := by
  have hQpos : 0 < Q := by linarith
  have hmN_ne : m N ≠ 0 := by
    intro h0
    have := hexact N le_rfl
    rw [h0, Int.cast_zero] at this
    exact mul_ne_zero hδ (pow_ne_zero N hQpos.ne') this
  -- `Q = m (N + 1) / m N` is a positive rational number!
  have hQ_rat : Q = ((m (N + 1) : ℚ) / (m N : ℚ) : ℚ) := by
    have h1 := hexact N le_rfl
    have h2 := hexact (N + 1) (Nat.le_succ N)
    rw [pow_succ, ← mul_assoc, h1] at h2
    have hmNR : (m N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hmN_ne
    have hQeq : Q = (m (N + 1) : ℝ) / (m N : ℝ) := (eq_div_iff hmNR).mpr (by linarith)
    push_cast; exact hQeq
  let r : ℚ := (m (N + 1) : ℚ) / (m N : ℚ)
  have hQr : Q = (r : ℝ) := hQ_rat
  have hr_gt1 : (1 : ℚ) < r := by
    have : ((1 : ℚ) : ℝ) < (r : ℝ) := by simpa [hQr] using hQ
    exact_mod_cast this
  -- Show `r.den = 1`! For every `k : ℕ`, `m (N + k) = m N * r ^ k` in `ℚ`, so
  -- `r.den ^ k ∣ (m N).natAbs`!
  have hden_dvd : ∀ k : ℕ, r.den ^ k ∣ (m N).natAbs := by
    intro k
    have h1 := hexact N le_rfl
    have h2 := hexact (N + k) (Nat.le_add_right N k)
    rw [pow_add, ← mul_assoc, h1, hQr] at h2
    have hQ_eq : ((m (N + k) : ℚ)) = (m N : ℚ) * r ^ k := by
      have : ((m (N + k) : ℚ) : ℝ) = (((m N : ℚ) * r ^ k : ℚ) : ℝ) := by
        push_cast; exact h2.symm
      exact_mod_cast this
    -- Rewrite `r = r.num / r.den` in `ℚ`:
    have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr_eq, div_pow] at hQ_eq
    have hden_ne : ((r.den : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr r.pos.ne')
    have hmul : (m (N + k) : ℚ) * (r.den : ℚ) ^ k = (m N : ℚ) * (r.num : ℚ) ^ k := by
      field_simp [hden_ne] at hQ_eq ⊢
      linarith
    have hmulZ : m (N + k) * (r.den : ℤ) ^ k = m N * r.num ^ k := by exact_mod_cast hmul
    have hdvdZ : (r.den : ℤ) ^ k ∣ m N * r.num ^ k := ⟨m (N + k), by linarith⟩
    have hdvdN : r.den ^ k ∣ (m N).natAbs * r.num.natAbs ^ k := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (r.den ^ k) (r.num.natAbs ^ k) :=
      (r.reduced.symm).pow k k
    exact hcop.dvd_of_dvd_mul_right hdvdN
  have hden_eq1 : r.den = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ r.den := by have := r.pos; omega
    have hle : r.den ^ (m N).natAbs ≤ (m N).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hmN_ne) (hden_dvd (m N).natAbs)
    have hlt : (m N).natAbs < 2 ^ (m N).natAbs := Nat.lt_two_pow_self
    have hpow : 2 ^ (m N).natAbs ≤ r.den ^ (m N).natAbs := Nat.pow_le_pow_left hge2 _
    omega
  -- Hence `r = r.num` is a positive integer `≥ 2`!
  have hr_num_ge2 : 2 ≤ r.num := by
    have hr_int : r = (r.num : ℚ) := by
      rw [← Rat.num_div_den r, hden_eq1]; simp
    rw [hr_int] at hr_gt1
    have : (1 : ℤ) < r.num := by exact_mod_cast hr_gt1
    omega
  refine ⟨r.num.toNat, by omega, ?_⟩
  rw [hQr, ← Rat.num_div_den r, hden_eq1]
  have hnonneg : 0 ≤ r.num := by omega
  simp
  exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm

/-- **Five-State Congruence (`Q ∈ {2, 3, 5}`, Section VII.B):**
If `Q : ℕ` (`Q ≥ 2`) and there exists a positive integer vector `r : Fin 5 → ℕ` satisfying
`r i = ∑ j : Fin 5, (Q : ℚ) ^ (-(k i j)) * r j` for some integers `k : Fin 5 → Fin 5 → ℤ`,
then `Q = 2 ∨ Q = 3 ∨ Q = 5` (and in particular `Q.Prime`)! -/
theorem five_state_Q_mem_two_three_five {Q : ℕ} (hQ : 2 ≤ Q)
    {k : Fin 5 → Fin 5 → ℤ} {r : Fin 5 → ℕ} (hr : ∀ i, 0 < r i)
    (heig : ∀ i : Fin 5, (r i : ℚ) = ∑ j : Fin 5, (Q : ℚ) ^ (-(k i j)) * (r j : ℚ)) :
    (Q = 2 ∨ Q = 3 ∨ Q = 5) ∧ Q.Prime := by
  -- Divide `r` by `g = Finset.univ.gcd r` to obtain coprime positive integers `u i = r i / g`.
  let g : ℕ := Finset.univ.gcd r
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have h0' := Finset.gcd_eq_zero_iff.mp hg0 (0 : Fin 5) (Finset.mem_univ _)
    exact (hr 0).ne' h0'
  let u : Fin 5 → ℕ := fun i => r i / g
  have hu_mul : ∀ i, g * u i = r i := fun i =>
    Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hu_gcd : Finset.univ.gcd u = 1 := by
    have h1 : g * Finset.univ.gcd u = Finset.univ.gcd (fun i => g * u i) := by
      rw [Finset.gcd_mul_left]
      simp [normalize_eq]
    have h2 : Finset.univ.gcd (fun i => g * u i) = g := by
      simp_rw [hu_mul]; rfl
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  have hu_eig : ∀ i : Fin 5, (u i : ℚ) = ∑ j : Fin 5, (Q : ℚ) ^ (-(k i j)) * (u j : ℚ) := by
    intro i
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have h1 := heig i
    have h2 : ∀ j, (r j : ℚ) = (g : ℚ) * (u j : ℚ) := fun j => by exact_mod_cast (hu_mul j).symm
    simp_rw [h2] at h1
    have h3 : (g : ℚ) * (u i : ℚ) = (g : ℚ) * ∑ j : Fin 5, (Q : ℚ) ^ (-(k i j)) * (u j : ℚ) := by
      rw [Finset.mul_sum]
      simpa [mul_left_comm] using h1
    exact mul_left_cancel₀ hgQ h3
  -- Clear negative powers of `Q` by multiplying by `Q ^ K` where `K = max_ij |k i j|`:
  let K : ℕ := (Finset.univ : Finset (Fin 5 × Fin 5)).sup (fun p => (k p.1 p.2).natAbs)
  have hK_ge : ∀ i j, k i j ≤ (K : ℤ) := fun i j => by
    have hle : (k i j).natAbs ≤ K := Finset.le_sup (f := fun p : Fin 5 × Fin 5 => (k p.1 p.2).natAbs)
      (Finset.mem_univ (i, j))
    omega
  have hQ_ne0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNat_eq : ∀ i : Fin 5, Q ^ K * u i = ∑ j : Fin 5, Q ^ ((K : ℤ) - k i j).toNat * u j := by
    intro i
    have h1 : ((Q ^ K * u i : ℕ) : ℚ) = ((∑ j : Fin 5, Q ^ ((K : ℤ) - k i j).toNat * u j : ℕ) : ℚ) := by
      push_cast
      rw [hu_eig i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc]
      congr 1
      have hnonneg : 0 ≤ (K : ℤ) - k i j := by linarith [hK_ge i j]
      rw [← zpow_natCast (Q : ℚ) K, ← zpow_add₀ hQ_ne0, ← zpow_natCast (Q : ℚ)]
      congr 1
      omega
    exact_mod_cast h1
  -- Reduce modulo `Q - 1`: `Q ≡ 1 [MOD Q - 1]`, so `Q ^ n ≡ 1 [MOD Q - 1]` for every `n : ℕ`!
  have hQ_mod : Q ≡ 1 [MOD Q - 1] := by
    rw [Nat.ModEq]
    have : Q = (Q - 1) + 1 := by omega
    conv_lhs => rw [this]
    simp
  have hpow_mod : ∀ n : ℕ, Q ^ n ≡ 1 [MOD Q - 1] := fun n => by
    simpa using hQ_mod.pow n
  have hmod_sum : ∀ (S : Finset (Fin 5)) (f₁ f₂ : Fin 5 → ℕ),
      (∀ x ∈ S, f₁ x ≡ f₂ x [MOD Q - 1]) → ∑ x ∈ S, f₁ x ≡ ∑ x ∈ S, f₂ x [MOD Q - 1] := by
    intro S f₁ f₂ h
    induction S using Finset.cons_induction with
    | empty => simp [Nat.ModEq]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (h a (Finset.mem_cons_self a s)).add (ih fun x hx => h x (Finset.mem_cons_of_mem hx))
  have hu_mod_sum : ∀ i : Fin 5, u i ≡ ∑ j : Fin 5, u j [MOD Q - 1] := by
    intro i
    have hL : Q ^ K * u i ≡ u i [MOD Q - 1] := by
      simpa using (hpow_mod K).mul_right (u i)
    have hR : ∑ j : Fin 5, Q ^ ((K : ℤ) - k i j).toNat * u j ≡ ∑ j : Fin 5, u j [MOD Q - 1] :=
      hmod_sum Finset.univ _ _ fun j _ => by simpa using (hpow_mod _).mul_right (u j)
    rw [← hNat_eq i] at hR
    exact hL.symm.trans hR
  -- Hence all `u i` are congruent modulo `Q - 1`, so `u i ≡ 5 * u i [MOD Q - 1]`,
  -- i.e. `(Q - 1) ∣ 4 * u i` for every `i : Fin 5`!
  have hdvd4u : ∀ i : Fin 5, (Q - 1) ∣ 4 * u i := by
    intro i
    have hsum5 : ∑ j : Fin 5, u j ≡ 5 * u i [MOD Q - 1] := by
      have h1 : ∑ j : Fin 5, u j ≡ ∑ _j : Fin 5, u i [MOD Q - 1] :=
        hmod_sum Finset.univ _ _ fun j _ => (hu_mod_sum j).trans (hu_mod_sum i).symm
      simpa using h1
    have hmod5 : u i ≡ 5 * u i [MOD Q - 1] := (hu_mod_sum i).trans hsum5
    have h5 : 5 * u i = u i + 4 * u i := by ring
    have hdvd := (Nat.modEq_iff_dvd' (by omega : u i ≤ 5 * u i)).mp hmod5
    have hsub : 5 * u i - u i = 4 * u i := by omega
    rwa [hsub] at hdvd
  -- Since `gcd_i u i = 1`, `Q - 1 ∣ gcd_i (4 * u i) = 4 * gcd_i u i = 4`!
  have hdvd4 : (Q - 1) ∣ 4 := by
    have h1 : (Q - 1) ∣ Finset.univ.gcd (fun i => 4 * u i) :=
      Finset.dvd_gcd fun i _ => hdvd4u i
    rw [Finset.gcd_mul_left, hu_gcd, mul_one] at h1
    simpa [normalize_eq] using h1
  have hQ_cases : Q = 2 ∨ Q = 3 ∨ Q = 5 := by
    have hle : Q - 1 ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
    interval_cases h : Q - 1
    · omega
    · left; omega
    · right; left; omega
    · exfalso; norm_num at hdvd4
    · right; right; omega
  refine ⟨hQ_cases, ?_⟩
  rcases hQ_cases with rfl | rfl | rfl <;> decide

/-- **Phase Alignment from Primality of `Q` (Section VII.B):**
If `Q : ℕ` is prime, `r_i, r_l : ℕ` are positive, and `(r_i / r_l : ℚ) ^ m = (Q : ℚ) ^ a`
for some `m ≥ 1` and `a : ℤ`, then `r_i / r_l = (Q : ℚ) ^ t` for some `t : ℤ`! -/
theorem phase_alignment_of_prime_Q {Q : ℕ} (hQ : Q.Prime)
    {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {m : ℕ} (hm : 1 ≤ m) {a : ℤ}
    (hpow : ((r₁ : ℚ) / (r₂ : ℚ)) ^ m = (Q : ℚ) ^ a) :
    ∃ t : ℤ, (r₁ : ℚ) / (r₂ : ℚ) = (Q : ℚ) ^ t := by
  have hQne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have hr₂ne : (r₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr₂.ne'
  -- Split on the sign of `a`:
  rcases le_or_gt 0 a with ha | ha
  · lift a to ℕ using ha
    have hnat : r₁ ^ m = r₂ ^ m * Q ^ a := by
      have h1 : ((r₁ ^ m : ℕ) : ℚ) = ((r₂ ^ m * Q ^ a : ℕ) : ℚ) := by
        push_cast
        rw [div_pow, zpow_natCast] at hpow
        have := (div_eq_iff (pow_ne_zero m hr₂ne)).mp hpow
        linarith
      exact_mod_cast h1
    -- Every prime `p ≠ Q` has equal multiplicity in `r₁` and `r₂`, and for `Q` we have
    -- `m * v_Q(r₁) = m * v_Q(r₂) + a`, so `m ∣ a`!
    have hm_dvd : m ∣ a := by
      have hf := congrArg (fun n => n.factorization Q) hnat
      simp only [Nat.factorization_mul (pow_ne_zero m hr₂.ne') (pow_ne_zero a hQ.ne_zero),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hQ.factorization_self, mul_one] at hf
      refine ⟨r₁.factorization Q - r₂.factorization Q, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    obtain ⟨t, rfl⟩ := hm_dvd
    refine ⟨(t : ℤ), ?_⟩
    have h1 : r₁ ^ m = (r₂ * Q ^ t) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm t m, hnat]
    have heq : r₁ = r₂ * Q ^ t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Nat.pow_lt_pow_left hlt (by omega)).ne h1
      · exact (Nat.pow_lt_pow_left hgt (by omega)).ne h1.symm
    rw [heq, zpow_natCast]
    push_cast
    exact mul_div_cancel_left₀ _ hr₂ne
  · -- `a < 0`: let `b = (-a).toNat`, then `r₁ ^ m * Q ^ b = r₂ ^ m`.
    set b : ℕ := (-a).toNat
    have hab : a = -(b : ℤ) := by omega
    have hnat : r₁ ^ m * Q ^ b = r₂ ^ m := by
      have h1 : ((r₁ ^ m * Q ^ b : ℕ) : ℚ) = ((r₂ ^ m : ℕ) : ℚ) := by
        push_cast
        rw [div_pow, hab, zpow_neg, zpow_natCast] at hpow
        have hQb : (Q : ℚ) ^ b ≠ 0 := pow_ne_zero b hQne
        have h2 := congrArg (fun x => x * (r₂ : ℚ) ^ m * (Q : ℚ) ^ b) hpow
        field_simp [hr₂ne, hQb] at h2 ⊢
        linarith
      exact_mod_cast h1
    have hm_dvd : m ∣ b := by
      have hf := congrArg (fun n => n.factorization Q) hnat
      simp only [Nat.factorization_mul (pow_ne_zero m hr₁.ne') (pow_ne_zero b hQ.ne_zero),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hQ.factorization_self, mul_one] at hf
      refine ⟨r₂.factorization Q - r₁.factorization Q, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    obtain ⟨t, ht⟩ := hm_dvd
    refine ⟨-(t : ℤ), ?_⟩
    have h1 : (r₁ * Q ^ t) ^ m = r₂ ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm t m, ← ht, hnat]
    have heq : r₁ * Q ^ t = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Nat.pow_lt_pow_left hlt (by omega)).ne h1
      · exact (Nat.pow_lt_pow_left hgt (by omega)).ne h1.symm
    rw [← heq, zpow_neg, zpow_natCast]
    push_cast
    have hr₁ne : (r₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr₁.ne'
    have hQt : (Q : ℚ) ^ t ≠ 0 := pow_ne_zero t hQne
    field_simp [hr₁ne, hQt]

/-- **Parity Elimination of `Q = 2` (Section VII.B):**
When `Q = 2` and `m_{n+1} = 2 * m_n` for all `n ≥ N`, `m_{N+1}` is even, contradicting
that exact cancellation with `B_r = B'_r` requires odd `m_n` for all `n ≥ N`! -/
theorem Q_eq_two_impossible_of_odd_parity {m : ℕ → ℤ} {N : ℕ}
    (hstep : ∀ n ≥ N, m (n + 1) = 2 * m n)
    (hodd : ∀ n ≥ N, Odd (m n)) :
    False := by
  have h1 := hodd (N + 1) (Nat.le_succ N)
  have h2 := hstep N le_rfl
  rw [h2] at h1
  obtain ⟨k, hk⟩ := h1
  omega


namespace GeometricJet

variable {m s : ℕ} {Q A B : ℝ} {b : Fin m → ℝ}

theorem summable_major (hQ : 1 < Q) (hA : 1 < A) (ha : A ≤ Q)
    (hb : ∀ i, 0 < b i) (hB : 0 ≤ B) {a : ℝ} (ha' : 0 < a) :
    Summable (major Q A B b a) := by
  have hq := zero_lt_one.trans hQ
  have hp := zero_lt_one.trans hA
  have hnn (p) : 0 ≤ major Q A B b a p :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg hB (zpow_pos hp _).le)
  refine (summable_prod_of_nonneg hnn).mpr ⟨fun i => ?_,Summable.of_finite⟩
  have h := summable_attenuated_geometricLaplace hQ (div_pos hp hq)
    ((div_le_one hq).mpr ha) ha' (hb i) (m := 1) one_pos
    (by rw [pow_one,mul_div_cancel₀ _ hq.ne']; exact hA)
  refine (h.mul_left (B / b i)).congr fun n => ?_
  simp only [major,rate,pow_one,div_zpow]
  have hi := hb i
  field_simp

/-- The dominant normalized coefficient at any one base is killed by
every boundary differential. Its direction is fixed before the choice
of boundary point. -/
theorem kills_coefficient (k : ℕ) (hQ : 1 < Q) (hA : 1 < A) (ha : A ≤ Q)
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective (rate Q b))
    {c : Fin m × ℤ → Fin s → ℂ}
    (hB : 0 ≤ B) (hc : ∀ p, ‖c p‖ ≤ B*A^p.2)
    {i : Fin m} {v : Fin s → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hv : Tendsto (fun n => (((A^(σ n))⁻¹ : ℝ) : ℂ) • c (i,σ n)) atTop (𝓝 v))
    {X : ℕ → ℂ → Fin s → ℂ} {w : ℂ} (hw : w.re = 0)
    (hx : ContinuousWithinAt (X 0) {z | 0 ≤ z.re} w)
    (hd : ∀ j ≤ k+1, ∀ z : ℂ, 0 < z.re → HasDerivAt (X j) (X (j+1) z) z)
    (hX : ∀ z : ℂ, 0 < z.re → X (k+2) z = series Q b c z)
    {P : (Fin s → ℂ) → ℂ} (hP : AnalyticAt ℂ P (X 0 w))
    (hvan : ∀ᶠ z in 𝓝 w, 0 < z.re → P (X 0 z) = 0) :
    fderiv ℂ P (X 0 w) v = 0 := by
  have hs := fun a ha' => summable_major hQ hA ha hb hB (a := a) ha'
  obtain ⟨d,u,hd',hu,hdu,hl⟩ := extraction k hQ hA ha hb hc hs hσ hv hw hx rfl hd hX hP hvan
  let D := fderiv ℂ P (X 0 w)
  let r := rate Q b
  have hp (p) : 0 < r p := mul_pos (hb _) (zpow_pos (zero_lt_one.trans hQ) _)
  have hsum (t : ℝ) (ht : 0 < t) :
      Summable (fun p => Complex.exp (-(r p : ℂ) * (t : ℂ)) • d p) := by
    refine Summable.of_norm_bounded (hs t ht) ?_
    intro p
    rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,neg_mul,mul_comm _ t]
    exact mul_le_mul_of_nonneg_left (hd' _) (Real.exp_pos _).le
  have hf : ∑' p, (if r p = r (i,0) then D (d p) else 0) = 0 := by
    refine laplace_geometric_uniqueness hQ hb (c := fun p => D (d p)) ?_ ?_ _ (hp _)
    · refine ((D.summable (hsum 1 one_pos)).norm).congr fun p => ?_
      rw [map_smul,norm_smul,Complex.norm_exp,Complex.ofReal_one,mul_one,Complex.neg_re,
        Complex.ofReal_re,mul_comm]
      rfl
    intro t ht
    have hh : D (series Q b d (t : ℂ)) = 0 := hl t ht
    rw [series,D.map_tsum (hsum _ (zero_lt_one.trans_le ht))] at hh
    refine Eq.trans ?_ hh
    refine tsum_congr fun p => ?_
    rw [map_smul,smul_eq_mul,mul_comm,Complex.ofReal_mul,neg_mul]
    rfl
  rw [tsum_eq_single (i,0) (fun p hn => ite_eq_right (fun h => hn (hinj h))),
    ite_eq_left rfl,hdu,map_smul] at hf
  exact (smul_eq_zero.mp hf).resolve_left (norm_eq_zero.not.mp (by rw [hu];exact one_ne_zero))

end GeometricJet

open Set

/-- Contact of a one-variable sum at a point where the other parameter
remains interior. The last condition only asks for uncountably many
local lifts, without assuming an entire half-disc of lifted points. -/
structure PairContact {s : ℕ} (X Y : ℂ → Fin s → ℂ) (z p : ℂ) : Prop where
  boundary : z.re = 0
  interior : 0 < p.re
  common : X z = Y p
  continuous : ContinuousOn X closedRightHalfPlane
  analytic : DifferentiableOn ℂ X RightHalfPlane
  analyticY : DifferentiableOn ℂ Y RightHalfPlane
  nonlinear : ∀ (v : Fin s → ℂ), v ≠ 0 →
    ¬ ∀ u ∈ RightHalfPlane, ∃ a : ℂ, Y u - Y p = a • v
  lifts : ∀ U ∈ 𝓝 z, ∀ W ∈ 𝓝 p,
    ¬ {u ∈ U ∩ RightHalfPlane | X u ∈ Y '' W}.Countable

namespace PairContact

variable {s : ℕ} {X Y : ℂ → Fin s → ℂ} {z p : ℂ}

private theorem identity (h : PairContact X Y z p)
    {G : (Fin s → ℂ) → ℂ} (ha : AnalyticAt ℂ G (X z)) {W : Set ℂ} (hw : W ∈ 𝓝 p)
    (hv : ∀ᶠ x in 𝓝 (X z), x ∈ Y '' W → G x = 0) :
    ∀ᶠ u in 𝓝 z, 0 ≤ u.re → G (X u) = 0 := by
  have hz : z ∈ closedRightHalfPlane := h.boundary.ge
  have he := eventually_nhdsWithin_iff.mp ((h.continuous _ hz).tendsto.eventually
    (ha.eventually_analyticAt.and hv))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp he
  let U := Metric.ball z r
  have hu : IsOpen U := Metric.isOpen_ball
  have hc : ContinuousOn (G ∘ X) (U ∩ closedRightHalfPlane) := fun y hy =>
    (hh hy.1 hy.2).1.continuousAt.comp_continuousWithinAt
      ((h.continuous.mono inter_subset_right) y hy)
  have ht : IsOpen RightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (G ∘ X) (U ∩ RightHalfPlane) := by
    intro y hy
    have hpos : 0 < y.re := hy.2
    exact ((hh hy.1 hpos.le).1.differentiableAt.comp y
      (h.analytic.differentiableAt (ht.mem_nhds hy.2))).differentiableWithinAt
  have hf : EqOn (G ∘ X) (fun _ => 0) (U ∩ RightHalfPlane) := by
    by_contra hn
    have hct := countable_coincidences ((convex_ball z r).inter (convex_halfSpace_re_gt 0)).isPreconnected
      (hd.analyticOnNhd (hu.inter ht)) analyticOnNhd_const hn
    apply h.lifts U (Metric.ball_mem_nhds _ hr) W hw
    refine hct.mono ?_
    intro u hu
    exact ⟨(hh hu.1.1 ((show 0 < u.re from hu.1.2).le)).2 hu.2,hu.1⟩
  have hcl := closed_halfDisc_image hu hc (isClosed_singleton (x := (0:ℂ)))
    (fun u hu hp => hf ⟨hu,hp⟩)
  filter_upwards [hu.eventually_mem (Metric.mem_ball_self (x := z) hr)] with u hu hp
  exact hcl u hu hp

/-- No direction can be tangent to every analytic relation holding on
the half-disc. Otherwise project the opposite image along that direction.
The nonlinearity assumption yields an isolated one-dimensional fiber and
a transverse graph equation. -/
theorem transverse {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    (h : PairContact X Y z p) {v : Fin s → ℂ} (hv : v ≠ 0)
    (hkill : ∀ w : ℂ, w.re = 0 → ∀ P : (Fin s → ℂ) → ℂ, AnalyticAt ℂ P (X w) →
      (∀ᶠ u in 𝓝 w, 0 < u.re → P (X u) = 0) → fderiv ℂ P (X w) v = 0) : False := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  let l : (Fin s → ℂ) →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j
  have hl : l v = 1 := inv_mul_cancel₀ hj
  let T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) := ContinuousLinearMap.id ℂ _ - l.smulRight v
  let F := T.prod l
  have hev : F v = (0,1) := by simp [F,T,hl]
  have ho : IsOpen RightHalfPlane := isOpen_lt continuous_const continuous_re
  have hp : p ∈ RightHalfPlane := h.interior
  have hi : ∀ᶠ u in 𝓝 p, T (Y u) = T (Y p) → u = p := by
    have hh : ∀ᶠ u in 𝓝[≠] p, T (Y u) ≠ T (Y p) := by
      by_contra hn
      have hfreq : ∃ᶠ u in 𝓝[≠] p, T (Y u) = T (Y p) := hn
      have ha := (T.differentiable.comp_differentiableOn h.analyticY).analyticOnNhd ho
      have he : EqOn (T ∘ Y) (fun _ => T (Y p)) RightHalfPlane :=
        ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
          (convex_halfSpace_re_gt 0).isPreconnected hp hfreq
      apply h.nonlinear v hv
      intro u hu
      refine ⟨l (Y u - Y p),?_⟩
      have hh : T (Y u - Y p) = 0 := by rw [map_sub,show T (Y u) = T (Y p) from he hu,sub_self]
      exact sub_eq_zero.mp hh
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with u hu he
    exact Classical.byContradiction fun hn => hu hn he
  let a : Fin 1 → ℂ := fun _ => p
  let g := fun x : Fin 1 → ℂ => F (Y (x 0))
  have hg : ∀ᶠ x in 𝓝 a, DifferentiableAt ℂ g x := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually (ho.eventually_mem hp)] with x hx
    exact F.differentiableAt.comp x ((h.analyticY.differentiableAt (ho.mem_nhds hx)).comp x
      (differentiableAt_apply 0 _))
  have hgi : ∀ᶠ x in 𝓝 a, (g x).1 = (g a).1 → x = a := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually hi] with x hx h
    funext i
    fin_cases i
    exact hx h
  obtain ⟨W,hW,_,hrel⟩ := exists_local_graph_relation hD g hg hgi
  have hm : F (X z) ∈ g '' W := ⟨a,mem_of_mem_nhds hW,by rw [h.common]⟩
  obtain ⟨P,ha,hvan,hn⟩ := hrel _ hm
  have hPF := ha.comp (F.analyticAt (X z))
  let W' := (fun y : ℂ => fun _ : Fin 1 => y) ⁻¹' W
  have hw : W' ∈ 𝓝 p := (continuous_pi (fun _ => continuous_id)).continuousAt.preimage_mem_nhds hW
  have he := h.identity hPF hw (by
    filter_upwards [(F.continuous.tendsto _).eventually hvan] with x hx hx'
    obtain ⟨u,hu,rfl⟩ := hx'
    exact hx ⟨_,hu,rfl⟩)
  have hg' := boundary_relation_persists isOpen_univ (mem_univ z) h.boundary X v
    (h.continuous.mono inter_subset_right) (h.analytic.mono inter_subset_right)
    (fun U hU _ w hw h0 G hG hvan => (hG w hw h0).2
      (hkill w h0 G (hG w hw h0).1 ((hU.eventually_mem hw).mono fun _ hy => hvan _ hy)))
    hPF he
  apply hn
  filter_upwards [hg'] with t ht
  simpa only [Function.comp_apply,map_add,map_smul,hev] using ht

end PairContact

/-- Geometrically indexed expansion of derivatives of a pair sum. The
coefficient C includes the common factor from the second derivative. -/
structure PairExpansion {s : ℕ} (Q : ℝ) (X : ℂ → Fin s → ℂ) where
  m : ℕ
  b : Fin m → ℝ
  pos : ∀ i, 0 < b i
  inj : Function.Injective (GeometricJet.rate Q b)
  C : Fin m × ℤ → Fin s → ℂ
  F : ℕ → ℂ → Fin s → ℂ
  start : F 0 = X
  diff : ∀ j, ∀ z : ℂ, 0 < z.re → HasDerivAt (F j) (F (j+1) z) z
  expansion : ∀ k, ∀ z : ℂ, 0 < z.re →
    F (k+2) z = GeometricJet.series Q b
      (fun p => ((-((GeometricJet.rate Q b p : ℝ) : ℂ))^k *
        (GeometricJet.rate Q b p : ℂ)) • C p) z

namespace PairExpansion

variable {s : ℕ} {Q : ℝ} {X Y : ℂ → Fin s → ℂ} {z p : ℂ}

private theorem exists_order (hQ : 1 < Q) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ k : ℕ, 1 < Q^(k+1)*ρ ∧ Q^(k+1)*ρ ≤ Q := by
  have hh : ∃ k : ℕ, 1 < Q^(k+1)*ρ := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / ρ) hQ
    exact ⟨n,(div_lt_iff₀ hρ).mp (hn.trans_le (pow_le_pow_right₀ hQ.le (by omega)))⟩
  let k := Nat.find hh
  refine ⟨k,Nat.find_spec hh,?_⟩
  have hl : Q^k * ρ ≤ 1 := by
    by_cases hk : k = 0
    · simpa [hk] using hρ'
    · have h := not_lt.mp (Nat.find_min hh (m := k-1) (show k-1 < k by omega))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  rw [pow_succ',mul_assoc]
  exact mul_le_of_le_one_right (zero_lt_one.trans hQ).le hl

/-- Whenever all coefficients are O(ρⁿ), each is o(ρⁿ), including
the endpoint ρ = 1. This uses one higher derivative than the last order
whose geometric factor is at most one. -/
theorem little_of_bound {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    (h : PairContact X Y z p) (e : PairExpansion Q X) (hQ : 1 < Q)
    {ρ B : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hB : 0 ≤ B)
    (hc : ∀ a, ‖e.C a‖ ≤ B * ρ^a.2) (i : Fin e.m) :
    Tendsto (fun n : ℕ => (((ρ^n)⁻¹ : ℝ) : ℂ) • e.C (i,n)) atTop (𝓝 0) := by
  let f := fun n : ℕ => (((ρ^n)⁻¹ : ℝ) : ℂ) • e.C (i,n)
  have hf (n) : ‖f n‖ ≤ B := by
    unfold f
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (pow_pos hρ _)]
    simpa only [zpow_natCast,mul_comm] using hc (i,(n:ℤ))
  by_contra hn
  obtain ⟨U,hU,hfreq⟩ := not_forall.mp (show ¬ ∀ U ∈ 𝓝 (0 : Fin s → ℂ), f ⁻¹' U ∈ atTop from hn)
    |>.imp fun U h => Classical.not_imp.mp h
  obtain ⟨V,hVU,ho,h0⟩ := mem_nhds_iff.mp hU
  have hff : ∃ᶠ n in atTop, f n ∈ Metric.closedBall (0 : Fin s → ℂ) B ∩ Vᶜ := by
    intro hn'
    apply hfreq
    filter_upwards [hn'] with n he
    exact hVU (Classical.byContradiction fun h => he ⟨by simpa [Metric.mem_closedBall] using hf n,h⟩)
  obtain ⟨v,hv,σ,hσ,hl⟩ := ((isCompact_closedBall _ _).inter_right ho.isClosed_compl).tendsto_subseq' hff
  have hv' : v ≠ 0 := fun he => hv.2 (he ▸ h0)
  obtain ⟨k,hk,hk'⟩ := exists_order hQ hρ hρ'
  let A := Q^(k+1)*ρ
  let r := GeometricJet.rate Q e.b
  let u (i) := (-(e.b i : ℂ))^k * (e.b i : ℂ)
  let c := fun a => ((-(r a : ℂ))^k * (r a : ℂ)) • e.C a
  have hq := zero_lt_one.trans hQ
  have he (a : Fin e.m × ℤ) :
      c a = u a.1 • (((Q^(k+1))^a.2 : ℝ) : ℂ) • e.C a := by
    unfold c u r GeometricJet.rate
    rw [smul_smul,← zpow_natCast Q (k+1),← zpow_mul, mul_comm (((k+1 : ℕ) : ℤ)),
      zpow_mul,zpow_natCast]
    push_cast
    congr 1
    rw [← neg_mul,mul_pow,pow_succ]
    ring
  let L := ∑ j, ‖u j‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbc (a) : ‖c a‖ ≤ (L*B)*A^a.2 := by
    rw [he,norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have hl' : ‖u a.1‖ ≤ L := Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_univ _)
    refine (mul_le_mul hl' (mul_le_mul_of_nonneg_left (hc a) (by positivity))
      (by positivity) hL).trans_eq ?_
    unfold A
    rw [mul_zpow];ring
  have ht : Tendsto (fun n => (((A^(σ n))⁻¹ : ℝ) : ℂ) • c (i,σ n)) atTop (𝓝 (u i • v)) := by
    refine (hl.const_smul (u i)).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [he]
    simp only [Function.comp_apply,f,zpow_natCast,A,mul_pow,Complex.ofReal_mul,Complex.ofReal_inv,
      mul_inv_rev,smul_smul]
    congr 1
    have hz := Complex.ofReal_ne_zero.mpr (pow_pos (pow_pos hq (k+1)) (σ n)).ne'
    field_simp
  have hu : u i ≠ 0 := by
    have hn := Complex.ofReal_ne_zero.mpr (e.pos i).ne'
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hn)) hn
  apply h.transverse hD (smul_ne_zero hu hv')
  intro w hw G hG hg
  have hx := h.continuous w hw.ge
  rw [← e.start] at hG hg hx ⊢
  exact GeometricJet.kills_coefficient k hQ hk hk' e.pos e.inj (mul_nonneg hL hB) hbc
    hσ.tendsto_atTop ht hw hx (fun j _ => e.diff j) (e.expansion k) hG hg

end PairExpansion

namespace PairRecurrence

def turn (Q δ : ℝ) (n : ℕ) := Complex.exp (↑(δ * Q^n) * (Real.pi : ℂ) * I)

theorem turn_norm (Q δ : ℝ) (n : ℕ) : ‖turn Q δ n‖ = 1 := by
  rw [turn,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  simp only [Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,add_zero,
    sub_zero,Complex.ofReal_re,Real.exp_zero]

private theorem approximate_sign {Q δ : ℝ} {a : ℂ} (ha : a^2 = 1) (hu : ‖a‖ = 1)
    (ht : Tendsto (turn Q δ) atTop (𝓝 a)) :
    ∃ (m : ℕ → ℤ) (B : ℝ), 0 ≤ B ∧
      Tendsto (fun n => δ*Q^n - (m n : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ‖turn Q δ n - a‖ ≤ B*|δ*Q^n - (m n : ℝ)| ∧
        |δ*Q^n - (m n : ℝ)| ≤ B*‖turn Q δ n - a‖ := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  let y := fun n => turn Q δ n / a
  have hy : Tendsto y atTop (𝓝 1) := by simpa [div_self hn] using ht.div_const a
  have he (n : ℕ) : ∃ k : ℤ, Complex.log (y n) =
      ↑(δ*Q^n - (k:ℝ)) * (Real.pi : ℂ) * I := by
    have h : Complex.exp (2 * ((↑(δ * Q^n) : ℂ) * (Real.pi : ℂ) * I)) =
        Complex.exp (2 * Complex.log (y n)) := by
      rw [two_mul,two_mul,Complex.exp_add,Complex.exp_add,
        Complex.exp_log (show y n ≠ 0 from div_ne_zero (Complex.exp_ne_zero _) hn)]
      change turn Q δ n * turn Q δ n = y n * y n
      rw [← sq,← sq,show y n = turn Q δ n / a from rfl,div_pow,ha,div_one]
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨k,?_⟩
    rw [Complex.ofReal_sub,Complex.ofReal_intCast]
    linear_combination -hk/2
  choose m hm using he
  have hnorm (n) : ‖Complex.log (y n)‖ = |δ*Q^n - (m n:ℝ)| * Real.pi := by
    rw [hm,norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_of_nonneg Real.pi_pos.le]
  have heq (n) : ‖y n - 1‖ = ‖turn Q δ n - a‖ := by
    rw [show y n - 1 = (turn Q δ n - a) / a by rw [sub_div,div_self hn],
      norm_div,hu,div_one]
  have hl : Tendsto (fun n => Complex.log (y n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Complex.hasDerivAt_log (by simp : (1:ℂ) ∈ slitPlane)).continuousAt).tendsto.comp hy
  have hd := (Complex.hasDerivAt_log (by simp : (1:ℂ) ∈ slitPlane)).isBigO_sub
  obtain ⟨C,hC⟩ := hd.bound
  obtain ⟨B,hB⟩ := exists_gt (max (2*Real.pi) (C/Real.pi))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hB
  refine ⟨m,B,by linarith [Real.pi_pos],?_,?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have htt := hl.norm.div_const Real.pi
    simpa only [norm_zero,zero_div,Real.norm_eq_abs,hnorm,mul_div_cancel_right₀ _ Real.pi_pos.ne'] using htt
  · filter_upwards [hy.eventually hC,hl.norm.eventually (Iio_mem_nhds
      (by simp : ‖(0:ℂ)‖ < 1))] with n hc hh
    simp only [Complex.log_one,sub_zero,hnorm,heq] at hc
    constructor
    · have hlim := Complex.norm_exp_sub_one_le (show ‖Complex.log (y n)‖ ≤ 1 from le_of_lt hh)
      rw [Complex.exp_log (show y n ≠ 0 from div_ne_zero (Complex.exp_ne_zero _) hn),heq,hnorm] at hlim
      exact hlim.trans (by nlinarith [abs_nonneg (δ*Q^n - (m n:ℝ))])
    · have hle := (div_lt_iff₀ Real.pi_pos).mp h₂
      exact le_of_mul_le_mul_right (hc.trans (by
        rw [mul_right_comm B];exact mul_le_mul_of_nonneg_right hle.le (norm_nonneg _))) Real.pi_pos


variable {s : ℕ}

theorem approximate_coefficients {Q δ : ℝ} {v w : Fin s → ℝ} {c : ℕ → Fin s → ℂ}
    (he : ∀ n, c n = realVecC v + turn Q δ n • realVecC w)
    (hc : Tendsto c atTop (𝓝 0)) :
    ∃ (δ' : ℝ) (m : ℕ → ℤ) (B : ℝ), 0 ≤ B ∧ (v ≠ 0 → δ' = δ) ∧
      Tendsto (fun n => δ'*Q^n - (m n : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ‖c n‖ ≤ B*|δ'*Q^n - (m n : ℝ)| ∧
        |δ'*Q^n - (m n : ℝ)| ≤ B*‖c n‖ := by
  have hlim := hc.congr' (Eventually.of_forall he)
  have hnorm : ‖v‖ = ‖w‖ := by
    simpa using pairCoeff_tendsto_zero_forces_norm_eq (v := v) (w := w)
      one_pos (turn_norm Q δ) (by simpa using hlim)
  by_cases hv : v = 0
  · have hw := norm_eq_zero.mp (hnorm.symm.trans (by simp [hv]))
    refine ⟨0,0,0,le_rfl,fun hn => (hn hv).elim,by simp,Eventually.of_forall fun n => ?_⟩
    have hn : realVecC (0 : Fin s → ℝ) = 0 := by ext; simp [realVecC]
    simp [he,hv,hw,hn]
  have hw : 0 < ‖w‖ := hnorm ▸ norm_pos_iff.mpr hv
  obtain ⟨a,ha,hu,ht,heq⟩ : ∃ a : ℂ, a^2 = 1 ∧ ‖a‖ = 1 ∧ Tendsto (turn Q δ) atTop (𝓝 a) ∧
      realVecC v + a • realVecC w = 0 := by
    rcases pairCoeff_tendsto_zero_forces_phase_sign hv (turn_norm Q δ) hlim with h|h
    · exact ⟨-1,by norm_num,by simp,h.2,by simp [h.1]⟩
    · refine ⟨1,by simp,by simp,h.2,?_⟩
      have hh : realVecC (-v) = -realVecC v := by ext; simp [realVecC]
      simp [h.1,hh]
  obtain ⟨m,B,hB,he',hh⟩ := approximate_sign ha hu ht
  refine ⟨δ,m,max (B*‖w‖) (B/‖w‖),by positivity,fun _ => rfl,he',?_⟩
  filter_upwards [hh] with n hn
  have hnm : ‖c n‖ = ‖turn Q δ n - a‖ * ‖w‖ := by
    have h : c n = (turn Q δ n - a) • realVecC w := by
      rw [he,sub_smul,eq_neg_of_add_eq_zero_left heq];abel
    rw [h,norm_smul,norm_realVecC]
  rw [hnm]
  constructor
  · exact (mul_le_mul_of_nonneg_right hn.1 hw.le).trans (by
      rw [mul_right_comm];exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · refine hn.2.trans ?_
    rw [← mul_assoc,mul_right_comm _ _ ‖w‖]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mp (le_max_right _ _)) (norm_nonneg _)

end PairRecurrence

open PairRecurrence in
theorem PairExpansion.exact_tail {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    {s : ℕ} {X Y : ℂ → Fin s → ℂ} {z p : ℂ} (h : PairContact X Y z p)
    {Q : ℝ} (e : PairExpansion Q X) (hQ : 1 < Q) (halg : IsAlgebraic ℚ Q)
    {δ : Fin e.m → ℝ} {v w : Fin e.m → Fin s → ℝ}
    (he : ∀ i (n : ℕ), e.C (i,(n:ℤ)) = realVecC (v i) + turn Q (δ i) n • realVecC (w i))
    {U : ℝ} (hU : 0 ≤ U) (hb : ∀ a, ‖e.C a‖ ≤ U) :
    ∃ m : Fin e.m → ℕ → ℤ, ∀ᶠ n : ℕ in atTop, ∀ i,
      e.C (i,(n:ℤ)) = 0 ∧ (v i ≠ 0 → δ i*Q^n = (m i n : ℝ)) := by
  have ht (i) : Tendsto (fun n : ℕ => e.C (i,(n:ℤ))) atTop (𝓝 0) := by
    simpa only [one_pow,inv_one,Complex.ofReal_one,one_smul] using
      e.little_of_bound hD h hQ one_pos le_rfl hU (fun a => by simpa using hb a) i
  choose a m B hB ha hlim hn using fun i => approximate_coefficients (he i) (ht i)
  let x := fun (n : ℕ) (i : Fin e.m) => ((a i*Q^n - (m i n:ℝ) : ℝ) : ℂ)
  have hx : Tendsto x atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [Complex.ofReal_zero,Pi.zero_apply,Function.comp_def] using!
      (Complex.continuous_ofReal.tendsto _).comp (hlim i)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i, ‖e.C (i,(n:ℤ))‖ ≤ B i * ‖x n i‖ ∧
      ‖x n i‖ ≤ B i * ‖e.C (i,(n:ℤ))‖ :=
    Filter.eventually_all.mpr fun i => by simpa only [x,Complex.norm_real,Real.norm_eq_abs] using hn i
  have hz : ∀ᶠ n : ℕ in atTop, x n = 0 := by
    by_contra hn'
    have hrec (P : Polynomial ℤ) (hP : Polynomial.aeval Q P = 0) :
        ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range (P.natDegree+1), (P.coeff j : ℂ) • x (n+j) = 0 := by
      have hr := Filter.eventually_all.mpr (fun i => shift_recurrence_eventually_zero hP (hlim i))
      filter_upwards [hr] with n hn
      funext i
      simpa only [x,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_zero,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
        congrArg Complex.ofReal (hn i).2
    obtain ⟨ρ,C,hρ,hl,hC,hbound,hnot⟩ := exists_optimal_rate halg hx hn' hrec
    let L := ∑ i, B i
    have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hB i
    have hbc : ∀ᶠ n : ℕ in atTop, ∀ i, ‖e.C (i,(n:ℤ))‖ ≤ L*C*ρ^n := by
      filter_upwards [hall,hbound] with n hn hc i
      exact (hn i).1.trans ((mul_le_mul
        (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))
        ((norm_le_pi_norm (x n) i).trans hc) (norm_nonneg _) hL).trans_eq (mul_assoc L C _).symm)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hbc
    let K := max (L*C) (U / ρ^N)
    have hK : 0 ≤ K := by unfold K; positivity
    have hdom (a : Fin e.m × ℤ) : ‖e.C a‖ ≤ K*ρ^a.2 := by
      by_cases hh : a.2 ≤ N
      · refine (hb a).trans ?_
        exact ((div_le_iff₀ (pow_pos hρ N)).mp (show U / ρ^N ≤ K from le_max_right _ _)).trans
          (mul_le_mul_of_nonneg_left (by
            rw [← zpow_natCast];exact zpow_le_zpow_right_of_le_one₀ hρ hl.le hh) hK)
      · obtain ⟨n,he'⟩ : ∃ n : ℕ, a.2 = (n : ℤ) := ⟨a.2.toNat,by omega⟩
        rw [he',zpow_natCast]
        have he'' : a = (a.1,(n : ℤ)) := Prod.ext rfl he'
        exact (congrArg (fun p => ‖e.C p‖) he'').trans_le ((hN n (by omega) a.1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hρ n).le))
    apply hnot
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hcc := (e.little_of_bound hD h hQ hρ hl.le hK hdom i).norm.const_mul (B i)
    rw [norm_zero,mul_zero] at hcc
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hcc
    filter_upwards [hall] with n hh
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_smul]
    rw [mul_left_comm (B i)]
    exact mul_le_mul_of_nonneg_left (hh i).2 (norm_nonneg _)
  refine ⟨m,?_⟩
  filter_upwards [hz,hall] with n hn hh i
  have ht := (hh i).1
  rw [hn,Pi.zero_apply,norm_zero,mul_zero] at ht
  refine ⟨norm_le_zero_iff.mp ht,fun hi => ?_⟩
  have he := congrFun hn i
  rw [← ha i hi]
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp he)

/-- A shifted affine pair, with its first coordinate as parameter. -/
structure DefectPair (m : ℕ) where
  i : Fin m
  j : Fin m
  ne : i ≠ j
  u : ℝ
  pos : 0 < u
  a : ℝ
  shift : a ≠ 0

namespace DefectPair

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ}
    (A : DefectPair m) (S : ProjectedDefects M d m)

def indices := ({A.i,A.j} : Finset (Fin m))

def param (z : ℂ) := (A.u : ℂ)*z + I*(A.a : ℂ)

def value (z : ℂ) := S.row A.i z + S.row A.j (A.param z)

def unshifted (z : ℂ) := S.row A.i z + S.row A.j ((A.u : ℂ)*z)

theorem param_re (z) : (A.param z).re = A.u*z.re := by simp [param]

theorem continuous (hd : 0 < d) : ContinuousOn (A.value S) closedRightHalfPlane := by
  refine (S.row_continuous hd _).add ((S.row_continuous hd _).comp
    (show Continuous A.param by unfold param;fun_prop).continuousOn ?_)
  intro z hz
  change 0 ≤ (A.param z).re
  rw [A.param_re];exact mul_nonneg A.pos.le hz

theorem differentiable (hd : 0 < d) : DifferentiableOn ℂ (A.value S) RightHalfPlane := by
  intro z hz
  have hp : 0 < (A.param z).re := by rw [A.param_re];exact mul_pos A.pos hz
  exact ((S.row_differentiable hd _ hz).add ((S.row_differentiable hd _ hp).comp z
    (show DifferentiableAt ℂ A.param z by unfold param;fun_prop))).differentiableWithinAt

theorem of_shifted {C : Set (Fin m → ℂ)} (hne : C.Nonempty)
    (hC : C ⊆ RightHalfPlanePow m) {J : Finset (Fin m)} (h : IsShiftedClass C J)
    (hj : J.card = 2) :
    ∃ A : DefectPair m, A.indices = J ∧ ∀ x ∈ C, x A.j = A.param (x A.i) := by
  obtain ⟨j,hj',i,hi,u,hu,a,ha,he⟩ := h.2.2
  have hn : i ≠ j := by
    rintro rfl
    obtain ⟨x,hx⟩ := hne
    have hr := congrArg Complex.re (he x hx)
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,zero_mul,one_mul,sub_zero,add_zero] at hr
    have h1 : u = 1 := mul_right_cancel₀ (hC hx i).ne' (hr.symm.trans (one_mul _).symm)
    have hh := he x hx
    rw [h1,Complex.ofReal_one,one_mul] at hh
    exact ha (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp hh.symm)).resolve_left
      Complex.I_ne_zero))
  refine ⟨⟨i,j,hn,u,hu,a,ha⟩,?_,he⟩
  change ({i,j} : Finset _) = J
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj')
  rw [hj,Finset.card_pair hn]

theorem shift_decay (hd : 0 < d) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {x : ℕ → ℂ} {z : ℂ}
    (hpos : ∀ n, 0 ≤ (x n).re)
    (hx : Tendsto (fun n => (delta (Real.exp d) (σ n) : ℂ) * x n) atTop (𝓝 z)) :
    Tendsto (fun n => (delta (Real.exp d) (σ n) : ℂ) • A.value S (x n)) atTop
      (𝓝 (A.unshifted S z)) := by
  have hδ : Tendsto (fun n => (delta (Real.exp d) (σ n) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp ((tendsto_delta (Real.one_lt_exp_iff.mpr hd)).comp hσ)
  have hy : Tendsto (fun n => (delta (Real.exp d) (σ n) : ℂ) * A.param (x n)) atTop
      (𝓝 ((A.u : ℂ)*z)) := by
    have ht := (hx.const_mul (A.u : ℂ)).add (hδ.mul_const (I * (A.a : ℂ)))
    rw [zero_mul,add_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => by unfold param;ring)
  have hh (i : Fin m) (y : ℕ → ℂ) {w} (hp : ∀ n, 0 ≤ (y n).re)
      (ht : Tendsto (fun n => (delta (Real.exp d) (σ n) : ℂ) * y n) atTop (𝓝 w)) :
      Tendsto (fun n => (delta (Real.exp d) (σ n) : ℂ) • S.row i (y n)) atTop (𝓝 (S.row i w)) := by
    have hnn (n) : 0 ≤ ((delta (Real.exp d) (σ n) : ℂ) * y n).re := by
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg (by unfold delta;positivity) (hp n)
    have hw : w ∈ closedRightHalfPlane :=
      ge_of_tendsto' (continuous_re.continuousAt.tendsto.comp ht) hnn
    have h := (S.row_continuous hd i w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht,Eventually.of_forall hnn⟩)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hpow (k : ℕ) (a : ℂ) : S.row i ((Real.exp d : ℂ)^k*a) =
        (Real.exp d : ℂ)^k • S.row i a := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',mul_assoc,mul_smul,← ih]
        simp only [ProjectedDefects.row,canonicalHalfPlaneDefect_scale M hd,map_smul]
    have hn := pow_ne_zero (σ n) (Complex.ofReal_ne_zero.mpr (Real.exp_pos d).ne')
    simp only [Function.comp_apply,delta,Complex.ofReal_inv,Complex.ofReal_pow]
    rw [eq_inv_smul_iff₀ hn,← hpow,mul_inv_cancel_left₀ hn]
  exact (hh _ x hpos hx).add (hh _ _ (fun n => by
    rw [A.param_re];exact mul_nonneg A.pos.le (hpos n)) hy) |>.congr'
      (Eventually.of_forall fun n => (smul_add _ _ _).symm)

def tangent := S.T (positiveTangent M d (S.e A.i) 1) +
    (A.u : ℂ) • S.T (positiveTangent M d (S.e A.j) A.u)

theorem unshifted_derivative (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d) :
    HasDerivAt (A.unshifted S) (A.tangent S) 1 := by
  have hi := S.row_hasDerivAt hJ hd A.i one_pos
  have hj := S.row_hasDerivAt hJ hd A.j A.pos
  rw [Complex.ofReal_one] at hi
  have h : HasDerivAt (S.row A.j) (S.T (positiveTangent M d (S.e A.j) A.u)) ((A.u : ℂ) * 1) := by rw [mul_one]; exact hj
  exact hi.add (h.scomp 1 (by simpa using (hasDerivAt_id' (1:ℂ)).const_mul (A.u : ℂ)))

theorem tangent_killed (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    (T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) {b}
    (hc : ∀ w ∈ RightHalfPlane, T (A.value S w) = b) : T (A.tangent S) = 0 := by
  have hU : IsOpen RightHalfPlane := isOpen_lt continuous_const continuous_re
  have he : (fun _ : ℂ => (0 : Fin s → ℂ)) =ᶠ[𝓝 1] T ∘ A.unshifted S := by
    filter_upwards [hU.eventually_mem (show (1:ℂ) ∈ RightHalfPlane by simp [RightHalfPlane])] with t ht
    let x := fun n : ℕ => ((Real.exp d : ℂ)^n) * t
    have hx (n) : 0 < (x n).re := by
      simp only [x,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_pos (pow_pos (Real.exp_pos _) _) ht
    have hh := A.shift_decay S hd.1 tendsto_id (x := x) (z := t) (fun n => (hx n).le)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
        simp only [x,id_eq,delta,Complex.ofReal_inv,Complex.ofReal_pow,
          inv_mul_cancel_left₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.exp_pos d).ne'))]))
    have hδ : Tendsto (fun n => (delta (Real.exp d) n : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_delta (Real.one_lt_exp_iff.mpr hd.1))
    have hl := hδ.smul_const b
    rw [zero_smul] at hl
    exact tendsto_nhds_unique (hl.congr' (f₂ := T ∘ fun n => (delta (Real.exp d) n : ℂ) • A.value S (x n))
      (Eventually.of_forall fun n => by rw [Function.comp_apply,map_smul,hc _ (hx n)]))
      (T.continuous.continuousAt.tendsto.comp hh)
  exact ((T.hasFDerivAt.comp_hasDerivAt 1 (A.unshifted_derivative S hJ hd)).congr_of_eventuallyEq he).unique
    (hasDerivAt_const 1 0)


theorem tangent_support {f : Fin m → ℝ} (hf : ∀ i, 0 < f i)
    (hi : f A.i = 1) (hj : f A.j = A.u) :
    A.tangent S ≠ 0 ∧ A.tangent S ∈ Submodule.span ℂ
      ((fun i => S.T (positiveTangent M d (S.e i) (f i))) '' (A.indices : Set (Fin m))) := by
  let V := fun i => S.T (positiveTangent M d (S.e i) (f i))
  have he : A.tangent S = V A.i + (A.u : ℂ) • V A.j := by simp [tangent,V,hi,hj]
  rw [he]
  constructor
  · intro hh
    have hn := (S.independent f hf).notMem_span_image (s := {A.j}) (x := A.i)
      (show A.i ∉ ({A.j} : Set _) from A.ne)
    apply hn
    change V A.i ∈ Submodule.span ℂ (V '' {A.j})
    rw [eq_neg_of_add_eq_zero_left hh]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      (mem_image_of_mem V (mem_singleton A.j))))
  · refine Submodule.add_mem _ (Submodule.subset_span (mem_image_of_mem V ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem V ?_)))
    · simp [indices]
    · simp [indices]

theorem tangent_exclusive (B : DefectPair m) (hdis : Disjoint A.indices B.indices)
    (v : Fin s → ℂ) (hA : ∃ a : ℂ, A.tangent S = a • v)
    (hB : ∃ b : ℂ, B.tangent S = b • v) : False := by
  let f := fun i => if i = A.j then A.u else if i = B.j then B.u else (1 : ℝ)
  have hf (i) : 0 < f i := by unfold f;split_ifs <;> first | exact A.pos | exact B.pos | exact one_pos
  have hd : Disjoint (A.indices : Set (Fin m)) (B.indices : Set (Fin m)) :=
    Finset.disjoint_coe.mpr hdis
  have hn (i j) (hi : i ∈ A.indices) (hj : j ∈ B.indices) : i ≠ j :=
    fun he => Set.disjoint_left.mp hd hi (he ▸ hj)
  have hab : A.i ≠ B.j := hn _ _ (by simp [indices]) (by simp [indices])
  have hba : B.i ≠ A.j := (hn _ _ (by simp [indices]) (by simp [indices])).symm
  have hj : B.j ≠ A.j := (hn _ _ (by simp [indices]) (by simp [indices])).symm
  obtain ⟨ha,ha'⟩ := A.tangent_support S hf (by simp [f,A.ne,hab]) (by simp [f])
  obtain ⟨hb,hb'⟩ := B.tangent_support S hf (by simp [f,B.ne,hba]) (by simp [f,hj])
  have hsep := (S.independent f hf).disjoint_span_image hd
  obtain ⟨a,he⟩ := hA
  obtain ⟨b,he'⟩ := hB
  have hb₀ : b ≠ 0 := fun h => hb (he'.trans (by rw [h,zero_smul]))
  apply ha
  refine (Submodule.disjoint_def.mp hsep) _ ha' ?_
  have hvi : v = b⁻¹ • B.tangent S := by rw [he',inv_smul_smul₀ hb₀]
  rw [he,hvi]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hb')

private theorem no_line (B : DefectPair m) (hdis : Disjoint A.indices B.indices)
    (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    {b : Fin s → ℂ} {p : ℂ} (v : Fin s → ℂ) (hv : v ≠ 0)
    (hline : ∀ w ∈ RightHalfPlane, ∃ a : ℂ,
      (b - B.value S w) - (b - B.value S p) = a • v)
    (hl : ¬ {u ∈ RightHalfPlane | A.value S u ∈ (fun w => b - B.value S w) ''
      RightHalfPlane}.Countable) : False := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! hn;exact hv (funext hn)
  let l : (Fin s → ℂ) →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j
  have hlv : l v = 1 := inv_mul_cancel₀ hj
  let T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) := ContinuousLinearMap.id ℂ _ - l.smulRight v
  have htv : T v = 0 := by simp [T,hlv]
  have hB (w) (hw : w ∈ RightHalfPlane) : T (B.value S w) = T (B.value S p) := by
    obtain ⟨a,ha⟩ := hline w hw
    have he := congrArg T ha
    rw [map_sub,map_sub,map_sub,map_smul,htv,smul_zero,sub_eq_zero] at he
    exact sub_right_injective he
  have hA (u) (hu : u ∈ RightHalfPlane) : T (A.value S u) = T b - T (B.value S p) := by
    have ht : IsOpen RightHalfPlane := isOpen_lt continuous_const continuous_re
    funext i
    let g := fun t => T (A.value S t) i
    have hgd : DifferentiableOn ℂ g RightHalfPlane :=
      differentiableOn_pi.mp (T.differentiable.comp_differentiableOn (A.differentiable S hd.1)) i
    by_contra hn
    apply hl
    have hct := countable_coincidences (convex_halfSpace_re_gt 0).isPreconnected
      (hgd.analyticOnNhd ht) (g := fun _ => (T b - T (B.value S p)) i)
      analyticOnNhd_const (fun h => hn (h hu))
    refine hct.mono ?_
    rintro y ⟨hy,w,hw,he⟩
    refine ⟨?_,hy⟩
    change T (A.value S y) i = _
    rw [← he,map_sub,hB _ hw]
  exact A.tangent_exclusive S B hdis v
    ⟨_,sub_eq_zero.mp (A.tangent_killed S hJ hd T hA)⟩
    ⟨_,sub_eq_zero.mp (B.tangent_killed S hJ hd T hB)⟩


theorem pair_contact (B : DefectPair m) (hdis : Disjoint A.indices B.indices)
    (hcover : A.indices ∪ B.indices = Finset.univ)
    (hs : s ≤ 5) (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {C : Set (Fin m → ℂ)} (hC : HasLocalDiscs C) (hc : C ⊆ RightHalfPlanePow m)
    (hA : ∀ x ∈ C, x A.j = A.param (x A.i)) (hB : ∀ x ∈ C, x B.j = B.param (x B.i))
    {b : Fin s → ℂ} (hbal : ∀ x ∈ C, S.total x = b)
    {p : Fin m → ℂ} (hp : p ∈ closure C) (ha : (p A.i).re = 0) (hb : 0 < (p B.i).re) :
    PairContact (A.value S) (fun w => b - B.value S w) (p A.i) (p B.i) := by
  have he (x) (hx : x ∈ C) : b - B.value S (x B.i) = A.value S (x A.i) := by
    rw [sub_eq_iff_eq_add,← hbal _ hx,ProjectedDefects.total,← hcover,
      Finset.sum_union hdis]
    simp only [indices,Finset.sum_pair A.ne,Finset.sum_pair B.ne,value,hA x hx,hB x hx]
  have hun (U) (hu : U ∈ 𝓝 (p A.i)) (W) (hw : W ∈ 𝓝 (p B.i)) :
      ¬ {u ∈ U ∩ RightHalfPlane | A.value S u ∈ (fun w => b - B.value S w) '' W}.Countable := by
    obtain ⟨o,ho,hopen,hpo⟩ := mem_nhds_iff.mp
      (inter_mem ((continuous_apply A.i).continuousAt.preimage_mem_nhds hu)
        ((continuous_apply B.i).continuousAt.preimage_mem_nhds hw) : _ ∈ 𝓝 p)
    obtain ⟨x,hxo,hx⟩ := mem_closure_iff.mp hp o hopen hpo
    obtain ⟨γ,hγ,hana,hm,hγn⟩ := hC x hx
    have ht := hana.continuousAt.tendsto
    rw [hγ] at ht
    have hsub := S.coordinate_isolated hs hmin (hc hx) A.i
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
      (((hm.and (ht.eventually (hopen.eventually_mem hxo))).and
        (ht.eventually hsub)).and hana.eventually_analyticAt)
    let f := fun w => γ w A.i
    have hf : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun w h =>
      (ContinuousLinearMap.proj A.i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt _ |>.comp (hr' h).2
    have hnc (c) (hh : EqOn f (fun _ => c) (Metric.ball 0 r)) : False := by
      obtain ⟨w,hw,hwr⟩ := (hγn.and ((Metric.isOpen_ball.eventually_mem
        (Metric.mem_ball_self hr)).filter_mono nhdsWithin_le_nhds)).exists
      have h' := hr' hwr
      apply hw
      exact h'.1.2 ((hbal _ h'.1.1.1).trans (hbal _ hx).symm)
        ((hh hwr).trans (((hh (Metric.mem_ball_self hr)).symm).trans (congrFun hγ _)))
    intro hct
    apply uncountable_coordinate_image (convex_ball _ _).isPreconnected Metric.isOpen_ball
      ⟨0,Metric.mem_ball_self hr⟩ (Set.Subset.rfl) hf hnc
    refine hct.mono ?_
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨htc,hto⟩ := (hr' ht).1.1
    exact ⟨⟨(ho hto).1,hc htc A.i⟩,_,(ho hto).2,he _ htc⟩
  refine ⟨ha,hb,?_,A.continuous S hd.1,A.differentiable S hd.1,
    differentiableOn_const b |>.sub (B.differentiable S hd.1),?_,hun⟩
  · obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hp
    have hlim (D : DefectPair m) (hh : 0 ≤ (p D.i).re) :=
      (D.continuous S hd.1 (p D.i) hh).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mp ht D.i,
          Eventually.of_forall fun n => (hc (hx n) D.i).le⟩)
    exact tendsto_nhds_unique_of_eventuallyEq (hlim A ha.ge) ((hlim B hb.le).const_sub b)
      (Eventually.of_forall fun n => (he _ (hx n)).symm)
  · intro v hv hline
    apply A.no_line S B hdis hJ hd v hv hline
    simpa using hun Set.univ Filter.univ_mem RightHalfPlane
      ((isOpen_lt continuous_const continuous_re).mem_nhds hb)

end DefectPair

namespace GeometricJet

variable {s m : ℕ} {Q : ℝ} {b : Fin m → ℝ} {c : Fin m × ℤ → Fin s → ℂ}

def momentCoeff (Q : ℝ) (b : Fin m → ℝ) (c : Fin m × ℤ → Fin s → ℂ) (k : ℕ)
    (p : Fin m × ℤ) := ((-(rate Q b p : ℂ))^k * (rate Q b p : ℂ)) • c p

def atom (Q : ℝ) (b : Fin m → ℝ) (c : Fin m × ℤ → Fin s → ℂ) (k : ℕ)
    (p : Fin m × ℤ) (z : ℂ) := Complex.exp (-(rate Q b p : ℂ) * z) • momentCoeff Q b c k p

theorem atom_deriv (Q : ℝ) (b : Fin m → ℝ) (c : Fin m × ℤ → Fin s → ℂ)
    (k : ℕ) (p : Fin m × ℤ) (z : ℂ) :
    HasDerivAt (atom Q b c k p) (atom Q b c (k+1) p z) z := by
  have hh := ((Complex.hasDerivAt_exp _).comp z
    (hasDerivAt_const_mul (-(rate Q b p : ℂ)))).smul_const (momentCoeff Q b c k p)
  convert! hh using 1
  simp only [atom,momentCoeff,smul_smul,pow_succ',mul_assoc]

theorem atom_norm (hQ : 1 < Q) (hb : ∀ i, 0 < b i) (k : ℕ) (p : Fin m × ℤ) (z : ℂ) :
    ‖atom Q b c k p z‖ =
      (rate Q b p)^(k+1) * Real.exp (-(z.re * rate Q b p)) * ‖c p‖ := by
  have hp : 0 < rate Q b p := mul_pos (hb _) (zpow_pos (zero_lt_one.trans hQ) _)
  simp only [atom,momentCoeff,norm_smul,norm_mul,norm_pow,norm_neg,Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.norm_real,Real.norm_of_nonneg hp.le,
    neg_mul,mul_comm z.re (rate Q b p),pow_succ]
  ring

theorem atom_majorant (hQ : 1 < Q) (hb : ∀ i, 0 < b i)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ p, ‖c p‖ ≤ B) (k : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∃ f : Fin m × ℤ → ℝ, Summable f ∧ ∀ z : ℂ, a ≤ z.re → ∀ p,
      ‖atom Q b c k p z‖ ≤ f p := by
  let f p := (rate Q b p)^(k+1) * Real.exp (-(a * rate Q b p)) * B
  have hp (p) : 0 < rate Q b p := mul_pos (hb _) (zpow_pos (zero_lt_one.trans hQ) _)
  refine ⟨f,?_,?_⟩
  · have hn (p) : 0 ≤ f p := by have := hp p; unfold f; positivity
    exact (summable_prod_of_nonneg hn).mpr ⟨fun i =>
      (summable_geometricRate_pow_mul_exp hQ ha (hb i) (Nat.succ_pos k)).mul_right B,
      Summable.of_finite⟩
  intro z hz p
  rw [atom_norm hQ hb]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hz (hp p).le)))
    (pow_pos (hp p) _).le) (hc p) (norm_nonneg _) (by have := hp p; positivity)

theorem moment_deriv (hQ : 1 < Q) (hb : ∀ i, 0 < b i)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ p, ‖c p‖ ≤ B) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (series Q b (momentCoeff Q b c k)) (series Q b (momentCoeff Q b c (k+1)) z) z := by
  let a := z.re / 2
  have ha : 0 < a := half_pos hz
  have hu : z ∈ {w : ℂ | a < w.re} := half_lt_self hz
  obtain ⟨f,hf,hf'⟩ := atom_majorant hQ hb hB hc (k+1) ha
  obtain ⟨g,hg,hg'⟩ := atom_majorant hQ hb hB hc k hz
  exact hasDerivAt_tsum_of_isPreconnected (g := atom Q b c k) (g' := atom Q b c (k+1))
    hf (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt a).isPreconnected
    (fun p w _ => atom_deriv _ _ _ _ _ _) (fun p w hw => hf' w (le_of_lt hw) p) hu
    (Summable.of_norm_bounded hg (hg' z le_rfl)) hu

def of_second {X Y : ℂ → Fin s → ℂ}
    (hQ : 1 < Q) (hb : ∀ i, 0 < b i) (hi : Function.Injective (rate Q b))
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ p, ‖c p‖ ≤ B)
    (hd : ∀ z : ℂ, 0 < z.re → HasDerivAt X (Y z) z)
    (hd' : ∀ z : ℂ, 0 < z.re → HasDerivAt Y (series Q b (momentCoeff Q b c 0) z) z) :
    PairExpansion Q X where
  m := m
  b := b
  pos := hb
  inj := hi
  C := c
  F := fun n => match n with
    | 0 => X
    | 1 => Y
    | k+2 => series Q b (momentCoeff Q b c k)
  start := rfl
  diff := by
    intro n z hz
    match n with
    | 0 => exact hd z hz
    | 1 => exact hd' z hz
    | k+2 => exact moment_deriv hQ hb hB hc k hz
  expansion := fun _ _ _ => rfl

end GeometricJet

namespace PairOrbits

variable {s m : ℕ} {Q : ℝ} {r : Fin s → ℝ} {b : Fin m → ℝ}

theorem normalized_series (hQ : 1 < Q) {x : ℝ} (_hx : 0 < x) (z : ℂ) :
    geometricLaplaceSeries Q (rep Q x) 1 z = geometricLaplaceSeries Q x 1 z := by
  unfold geometricLaplaceSeries
  refine Eq.trans ?_ ((Equiv.addLeft (-order Q x)).tsum_eq _)
  refine tsum_congr fun n => ?_
  have he : rep Q x * Q^n = x*Q^(-order Q x+n) := by
    rw [rep,mul_assoc,zpow_add₀ (zero_lt_one.trans hQ).ne']
  change ((rep Q x * Q^n : ℝ) : ℂ)^1 * Complex.exp (-((rep Q x * Q^n : ℝ) : ℂ)*z) =
    ((x * Q^(-order Q x+n) : ℝ) : ℂ)^1 * Complex.exp (-((x * Q^(-order Q x+n) : ℝ) : ℂ)*z)
  rw [he]

theorem group_series (hQ : 1 < Q) (hr : ∀ j, 0 < r j)
    (hi : Function.Injective (GeometricJet.rate Q b))
    (hcov : ∀ i, ∃ j, b j = rep Q (r i))
    (v : Fin s → Fin s → ℝ) (l : Fin s) (z : ℂ) :
    (∑ j, (v j l : ℂ) * geometricLaplaceSeries Q (r j) 1 z) =
      ∑ i, (grouped Q r v (b i) l : ℂ) * geometricLaplaceSeries Q (b i) 1 z := by
  have hinj : Function.Injective b := fun i j he =>
    congrArg Prod.fst (hi (show GeometricJet.rate Q b (i,0) =
      GeometricJet.rate Q b (j,0) by simp [GeometricJet.rate,he]))
  simp only [grouped,Finset.sum_apply,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin m))]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i,hi⟩ := hcov j
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hn => ?_)]
  · rw [hi,normalized_series hQ (hr j)]
    simp
  · have hne : rep Q (r j) ≠ b k := fun he => hn (hinj (he.symm.trans hi.symm))
    simp [hne]


open GeometricJet

def combine (Q : ℝ) (b : Fin m → ℝ) (v w : Fin m → Fin s → ℝ) (y : ℝ) (p : Fin m × ℤ) :=
  realVecC (v p.1) + Complex.exp (-(rate Q b p : ℂ)*(I*(y : ℂ))) • realVecC (w p.1)

theorem combine_bounded (Q : ℝ) (b : Fin m → ℝ) (v w : Fin m → Fin s → ℝ) (y : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖combine Q b v w y p‖ ≤ B := by
  refine ⟨∑ i, (‖v i‖ + ‖w i‖),sum_nonneg fun _ _ => by positivity,?_⟩
  intro p
  refine (norm_add_le _ _).trans ?_
  have h : ‖Complex.exp (-(rate Q b p : ℂ)*(I*(y : ℂ)))‖ = 1 := by simp [Complex.norm_exp]
  rw [norm_smul,h,one_mul,norm_realVecC,norm_realVecC]
  exact single_le_sum (f := fun i => ‖v i‖ + ‖w i‖)
    (fun _ _ => by positivity) (Finset.mem_univ p.1)

theorem combine_nat (Q : ℝ) (b : Fin m → ℝ) (v w : Fin m → Fin s → ℝ) (y : ℝ)
    (i : Fin m) (n : ℕ) :
    combine Q b v w y (i,n) = realVecC (v i) +
      PairRecurrence.turn Q (-y * b i / Real.pi) n • realVecC (w i) := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  simp only [combine,PairRecurrence.turn,rate,zpow_natCast]
  congr 3
  push_cast
  field_simp

private theorem gl_summable (hQ : 1 < Q) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : 0 < z.re) :
    Summable fun n : ℤ => ((x*Q^n : ℝ) : ℂ) * Complex.exp (-((x*Q^n : ℝ) : ℂ) * z) := by
  refine Summable.of_norm_bounded (summable_geometricRate_pow_mul_exp hQ hz hx
    (m := 1) one_pos) fun n => ?_
  have hp := mul_pos hx (zpow_pos (zero_lt_one.trans hQ) n)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,Complex.norm_exp,Complex.mul_re,
    Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,
    sub_zero,pow_one,neg_mul,mul_comm z.re]

theorem gl_scale (u x : ℝ) (z : ℂ) :
    geometricLaplaceSeries Q (u*x) 1 z =
      (u : ℂ) * geometricLaplaceSeries Q x 1 ((u : ℂ)*z) := by
  unfold geometricLaplaceSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  change ((u*x*Q^n : ℝ) : ℂ)^1 * Complex.exp (-((u*x*Q^n : ℝ) : ℂ)*z) =
    (u : ℂ)*(((x*Q^n : ℝ) : ℂ)^1 * Complex.exp (-((x*Q^n : ℝ) : ℂ)*((u : ℂ)*z)))
  rw [pow_one,pow_one,mul_assoc u,Complex.ofReal_mul,mul_assoc,neg_mul,mul_right_comm,
    ← neg_mul]
  ring_nf

theorem combine_moment (hQ : 1 < Q) (hb : ∀ i, 0 < b i)
    (v w : Fin m → Fin s → ℝ) (y : ℝ) {z : ℂ} (hz : 0 < z.re) (l : Fin s) :
    series Q b (momentCoeff Q b (combine Q b v w y) 0) z l =
      (∑ i, (v i l : ℂ) * geometricLaplaceSeries Q (b i) 1 z) +
      ∑ i, (w i l : ℂ) * geometricLaplaceSeries Q (b i) 1 (z + I*(y : ℂ)) := by
  obtain ⟨B,hB,hc⟩ := combine_bounded Q b v w y
  obtain ⟨f,hf,hh⟩ := atom_majorant hQ hb hB hc 0 hz
  have hs := Summable.of_norm_bounded hf (hh z le_rfl)
  let L := (ContinuousLinearMap.proj l : (Fin s → ℂ) →L[ℂ] ℂ)
  change L (∑' p, atom Q b (combine Q b v w y) 0 p z) = _
  rw [L.map_tsum hs,(L.summable hs).tsum_prod,tsum_fintype,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy : 0 < (z + I*(y : ℂ)).re := by simpa using hz
  have hs' (x : ℂ) (hx : 0 < x.re) (c : ℂ) :
      c * geometricLaplaceSeries Q (b i) 1 x =
       ∑' n : ℤ, c * (((b i * Q^n : ℝ) : ℂ) * Complex.exp (-((b i * Q^n : ℝ) : ℂ)*x)) := by
    unfold geometricLaplaceSeries
    rw [tsum_mul_left]
    congr 1
    refine tsum_congr fun n => ?_
    exact congrArg (fun t : ℂ => t * Complex.exp (-((b i*Q^n : ℝ) : ℂ)*x))
      (pow_one ((b i*Q^n : ℝ) : ℂ))
  rw [hs' _ hz,hs' _ hy,← ((gl_summable hQ (hb i) hz).mul_left (v i l : ℂ)).tsum_add
    ((gl_summable hQ (hb i) hy).mul_left (w i l : ℂ))]
  refine tsum_congr fun n => ?_
  simp only [atom,L,ContinuousLinearMap.proj_apply,Pi.smul_apply,smul_eq_mul,momentCoeff,
    pow_zero,one_mul,combine,Pi.add_apply,realVecC,rate,mul_add,Complex.exp_add]
  ring

end PairOrbits

namespace DefectPair

open PairOrbits GeometricJet

variable {s m k : ℕ} {M : PosMarkov s} {d : ℝ} (A : DefectPair m)
    (S : ProjectedDefects M d m)

def bases (l : Fin s) := Real.exp (M.potential (S.e A.i) - M.potential l)

def shiftRatio := A.u * Real.exp (M.potential (S.e A.j) - M.potential (S.e A.i))

def weights (M : PosMarkov s) (d : ℝ) (i l : Fin s) := -d * M.betaWeight i l

def leftVector (x : ℝ) := grouped (Real.exp d) (A.bases S) (weights M d) x

def rightVector (x : ℝ) := grouped (Real.exp d)
    (fun l => A.shiftRatio S * A.bases S l) (weights M d) x

def coeff (b : Fin k → ℝ) (y : ℝ) := combine (Real.exp d) b
  (A.leftVector S ∘ b) (fun i => A.u • A.rightVector S (b i)) y

def displaced (y : ℝ) (z : ℂ) :=
  S.row A.i z + S.row A.j ((A.u : ℂ) * (z + I*(y : ℂ)))

theorem displaced_shift : A.displaced S (A.a/A.u) = A.value S := by
  funext z
  have hn := Complex.ofReal_ne_zero.mpr A.pos.ne'
  unfold displaced value param
  push_cast
  congr 2
  field_simp

theorem displaced_zero : A.displaced S 0 = A.unshifted S := by
  funext z
  simp [displaced,unshifted]

def rowVelocity (i : Fin m) (z : ℂ) (l : Fin s) :=
  (if l = S.e i then 1 else 0) - deriv (canonicalHalfPlaneMark M d (S.e i) l) z

def velocity (y : ℝ) (z : ℂ) := rowVelocity S A.i z + (A.u : ℂ) •
  rowVelocity S A.j ((A.u : ℂ)*(z + I*(y : ℂ)))

theorem displaced_deriv (hm : 4 ≤ m) (hd : 0 < d) (y : ℝ) (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt (A.displaced S y) (A.velocity S y z) z := by
  have hh (i) (w : ℂ) (hw : 0 < w.re) : HasDerivAt (S.row i) (rowVelocity S i w) w := by
    rw [show S.row i = canonicalHalfPlaneDefect M d (S.e i) by
      funext x;rw [ProjectedDefects.row,S.full hm];rfl]
    apply hasDerivAt_pi.mpr
    intro l
    have hc : HasDerivAt (fun x : ℂ => if l = S.e i then x else 0)
        (if l = S.e i then (1:ℂ) else 0) w := by
      split_ifs
      · exact hasDerivAt_id' _
      · exact hasDerivAt_const _ _
    exact hc.fun_sub (differentiableAt_mark_rhp M hd (S.e i) l hw).hasDerivAt
  have hp : 0 < ((A.u : ℂ)*(z + I*(y : ℂ))).re := by simpa using mul_pos A.pos hz
  have h : HasDerivAt (fun x => (A.u : ℂ)*(x + I*(y : ℂ))) (A.u : ℂ) z := by
    simpa using ((hasDerivAt_id' z).add_const (I*(y : ℂ))).const_mul (A.u : ℂ)
  have hhj := (hh A.j _ hp).scomp z h
  exact (hh A.i z hz).fun_add hhj

theorem velocity_deriv (hd : 0 < d) {b : Fin k → ℝ} (hb : ∀ i, 0 < b i)
    (hi : Function.Injective (rate (Real.exp d) b))
    (hleft : ∀ i, ∃ j, b j = rep (Real.exp d) (A.bases S i))
    (hright : ∀ i, ∃ j, b j = rep (Real.exp d) (A.shiftRatio S * A.bases S i))
    (y : ℝ) (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt (A.velocity S y) (series (Real.exp d) b
      (momentCoeff (Real.exp d) b (A.coeff S b y) 0) z) z := by
  have hQ := Real.one_lt_exp_iff.mpr hd
  let w := z + I*(y : ℂ)
  have hp : 0 < ((A.u : ℂ)*w).re := by simpa [w] using mul_pos A.pos hz
  have ht : HasDerivAt (fun x => (A.u : ℂ)*(x + I*(y : ℂ))) (A.u : ℂ) z := by
    simpa using ((hasDerivAt_id' z).add_const (I*(y : ℂ))).const_mul (A.u : ℂ)
  have hratio (i) : A.shiftRatio S * A.bases S i =
      A.u * Real.exp (M.potential (S.e A.j) - M.potential i) := by
    unfold shiftRatio bases
    rw [mul_assoc,← Real.exp_add,sub_add_sub_cancel]
  apply hasDerivAt_pi.mpr
  intro l
  have hh (i) (u : ℂ) (hu : 0 < u.re) :
      HasDerivAt (fun x => rowVelocity S i x l)
      (∑ a, (weights M d a l : ℂ) *
        geometricLaplaceSeries (Real.exp d) (Real.exp (M.potential (S.e i) - M.potential a)) 1 u) u := by
    have h := ((hasDerivAt_deriv_canonicalHalfPlaneMark M hd (S.e i) l hu).differentiableAt.hasDerivAt).const_sub
      (if l = S.e i then (1:ℂ) else 0)
    rw [deriv2_canonicalHalfPlaneMark M hd _ _ hu,canonicalHalfPlaneRateSum] at h
    convert! h using 1
    simp only [weights,Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,mul_assoc,Finset.mul_sum,
      Finset.sum_neg_distrib]
  have ha := (hh A.i z hz).add (((hh A.j _ hp).comp z ht).const_mul (A.u : ℂ))
  convert! ha using 1
  rw [coeff,combine_moment hQ hb _ _ _ hz,group_series hQ (fun i => Real.exp_pos _)
    hi hleft (weights M d) l z]
  apply congrArg (HAdd.hAdd _)
  have hs := group_series hQ (fun i => show 0 < A.shiftRatio S * A.bases S i by
    rw [hratio];exact mul_pos A.pos (Real.exp_pos _)) hi hright (weights M d) l w
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum]
  unfold rightVector
  rw [← hs]
  simp only [hratio,gl_scale,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring


def ratioVector (M : PosMarkov s) (i : Fin s) := Real.exp (-M.potential i)

theorem lattice_matrix (M : PosMarkov s) (hd : M.IsLattice d) :
    ∃ k : Fin s → Fin s → ℤ, ∀ i j,
      M.P i j = Real.exp d ^ (-(k i j)) * (ratioVector M j / ratioVector M i) := by
  choose k hk using M.exists_int_cost_eq_potential_diff hd
  refine ⟨k,fun i j => ?_⟩
  rw [ratioVector,ratioVector,← Real.exp_sub,← Real.rpow_intCast,← Real.exp_mul,
    ← Real.exp_add,Int.cast_neg]
  have he := hk i j
  unfold PosMarkov.cost at he
  exact (Real.exp_log (M.pos i j)).symm.trans (congrArg Real.exp (by linarith))

theorem lattice_algebraic (M : PosMarkov s) (hd : M.IsLattice d) :
    IsAlgebraic ℚ (Real.exp d) := by
  obtain ⟨_,hk⟩ := lattice_matrix M hd
  obtain ⟨P,hP,he⟩ := algebraic_Q_inv_of_lattice_matrix M (Real.one_lt_exp_iff.mpr hd.1)
    (fun _ => Real.exp_pos _) hk
  exact IsAlgebraic.inv_iff.mp ⟨P,by intro h; simp [h] at hP,he⟩

structure BaseData {s m : ℕ} {M : PosMarkov s} {d : ℝ} (A : DefectPair m)
    (S : ProjectedDefects M d m) where
  k : ℕ
  b : Fin k → ℝ
  pos : ∀ i, 0 < b i
  inj : Function.Injective (rate (Real.exp d) b)
  left : ∀ i, ∃ j, b j = rep (Real.exp d) (A.bases S i)
  right : ∀ i, ∃ j, b j = rep (Real.exp d) (A.shiftRatio S * A.bases S i)

theorem has_bases (hd : 0 < d) : Nonempty (BaseData A S) := by
  obtain ⟨k,b,hb,hi,hl,hr⟩ := exists_bases (Real.one_lt_exp_iff.mpr hd) (A.bases S)
    (fun _ => Real.exp_pos _) (show 0 < A.shiftRatio S from mul_pos A.pos (Real.exp_pos _))
  exact ⟨k,b,hb,hi,hl,hr⟩

set_option maxHeartbeats 650000 in
theorem canonical_exact_tail {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    (hm : 4 ≤ m) (hd : M.IsLattice d)
    {Y : ℂ → Fin s → ℂ} {z p : ℂ} (h : PairContact (A.value S) Y z p)
    (R : BaseData A S) :
    ∃ m : Fin R.k → ℕ → ℤ, ∀ᶠ n : ℕ in atTop, ∀ i,
      A.coeff S R.b (A.a/A.u) (i,(n:ℤ)) = 0 ∧
      (A.leftVector S (R.b i) ≠ 0 →
        (-(A.a/A.u) * R.b i / Real.pi) * Real.exp d ^ n = (m i n : ℝ)) := by
  let y := A.a/A.u
  have hQ := Real.one_lt_exp_iff.mpr hd.1
  obtain ⟨U,hU,hu⟩ := combine_bounded (Real.exp d) R.b (A.leftVector S ∘ R.b)
    (fun i => A.u • A.rightVector S (R.b i)) y
  let e := of_second hQ R.pos R.inj hU hu (A.displaced_deriv S hm hd.1 y)
    (A.velocity_deriv S hd.1 R.pos R.inj R.left R.right y)
  have h' : PairContact (A.displaced S y) Y z p := by rw [show y = A.a/A.u from rfl,A.displaced_shift];exact h
  exact e.exact_tail hD h' hQ (lattice_algebraic M hd)
    (δ := fun i => -y*R.b i/Real.pi) (v := A.leftVector S ∘ R.b)
    (w := fun i => A.u • A.rightVector S (R.b i))
    (combine_nat (Real.exp d) R.b (A.leftVector S ∘ R.b)
      (fun i => A.u • A.rightVector S (R.b i)) y) hU hu


theorem derivative_affine {X Y : ℂ → Fin s → ℂ}
    (hx : ∀ z : ℂ, 0 < z.re → HasDerivAt X (Y z) z)
    (hy : ∀ z : ℂ, 0 < z.re → HasDerivAt Y 0 z)
    {p : ℂ} (hp : 0 < p.re) (z : ℂ) (hz : 0 < z.re) : X z - X p = (z-p) • Y p := by
  have ho : IsOpen RightHalfPlane := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected RightHalfPlane := (convex_halfSpace_re_gt 0).isPreconnected
  have he (w : ℂ) (hw : 0 < w.re) : Y w = Y p :=
    ho.is_const_of_deriv_eq_zero hc
      (show DifferentiableOn ℂ Y RightHalfPlane from fun y h => (hy y h).differentiableAt.differentiableWithinAt)
      (fun _ h => (hy _ h).deriv) hw hp
  have ht (w : ℂ) (hw : 0 < w.re) : HasDerivAt (fun u => X u - u • Y p) 0 w := by
    have h := (hx w hw).fun_sub ((hasDerivAt_id' w).smul_const (Y p))
    rwa [one_smul,he w hw,sub_self] at h
  rw [sub_smul,sub_eq_sub_iff_sub_eq_sub]
  exact ho.is_const_of_deriv_eq_zero hc
    (show DifferentiableOn ℂ (fun u => X u - u • Y p) RightHalfPlane from
      fun y h => (ht y h).differentiableAt.differentiableWithinAt)
    (fun _ h => (ht _ h).deriv) hz hp

theorem norm_match (_hd : 0 < d) (R : BaseData A S)
    {n : ℤ} (he : ∀ i, A.coeff S R.b (A.a/A.u) (i,n) = 0)
    (x : ℝ) : ‖A.leftVector S x‖ = A.u * ‖A.rightVector S x‖ := by
  by_cases hx : ∃ i, R.b i = x
  · obtain ⟨i,rfl⟩ := hx
    have hh := congrArg norm (eq_neg_of_add_eq_zero_left (he i))
    dsimp only [Function.comp_apply] at hh
    simpa only [norm_neg,norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
      Complex.I_re,Complex.ofReal_im,Complex.neg_im,mul_zero,zero_mul,neg_zero,sub_zero,
      Real.exp_zero,one_mul,norm_realVecC,Real.norm_of_nonneg A.pos.le] using hh
  · have ha : A.leftVector S x = 0 := by
      by_contra h
      obtain ⟨j,hj⟩ := grouped_support h
      obtain ⟨i,hi⟩ := R.left j
      exact hx ⟨i,hi.trans hj⟩
    have hb : A.rightVector S x = 0 := by
      by_contra h
      obtain ⟨j,hj⟩ := grouped_support h
      obtain ⟨i,hi⟩ := R.right j
      exact hx ⟨i,hi.trans hj⟩
    simp [ha,hb]

theorem active (hm : 4 ≤ m) (hd : 0 < d) (R : BaseData A S)
    {Z : ℂ → Fin s → ℂ} {b : Fin s → ℂ} {z p : ℂ}
    (hopp : PairContact Z (fun t => b - A.value S t) z p)
    (hmch : ∀ x, ‖A.leftVector S x‖ = A.u * ‖A.rightVector S x‖) :
    ∃ i, A.leftVector S (R.b i) ≠ 0 := by
  by_contra! hh
  have hr (i) : A.rightVector S (R.b i) = 0 := by
    have h := hmch (R.b i)
    rw [hh,norm_zero,eq_comm,mul_eq_zero] at h
    exact norm_eq_zero.mp (h.resolve_left A.pos.ne')
  let y := A.a/A.u
  have hv (t) (ht : 0 < (t : ℂ).re) : HasDerivAt (A.velocity S y) 0 t := by
    have hc (q) : A.coeff S R.b y q = 0 := by
      have hz : realVecC (0 : Fin s → ℝ) = 0 := by ext;simp [realVecC]
      simp [coeff,combine,hh,hr,hz]
    simpa only [series,momentCoeff,hc,smul_zero,tsum_zero] using
      A.velocity_deriv S hd R.pos R.inj R.left R.right y t ht
  have he (w) (hw : w ∈ RightHalfPlane) :
      (b - A.value S w) - (b - A.value S p) = (p-w) • A.velocity S y p := by
    have h := derivative_affine (A.displaced_deriv S hm hd y) hv hopp.interior w hw
    rw [show A.displaced S y = A.value S from A.displaced_shift S] at h
    rw [sub_sub_sub_cancel_left,← neg_sub w p,neg_smul,← h,neg_sub]
  by_cases hn : A.velocity S y p = 0
  · let _ : NeZero s := ⟨M.s_pos.ne'⟩
    exact hopp.nonlinear 1 one_ne_zero fun w hw => ⟨0,by rw [he w hw,hn,smul_zero,zero_smul]⟩
  exact hopp.nonlinear _ hn fun w hw => ⟨_,he w hw⟩

theorem arithmetic {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    (hm : 4 ≤ m) (hd : M.IsLattice d)
    {Y Z : ℂ → Fin s → ℂ} {b : Fin s → ℂ} {z p w q : ℂ}
    (h : PairContact (A.value S) Y z p)
    (hopp : PairContact Z (fun t => b - A.value S t) w q)
    (R : BaseData A S) :
    A.u = 1 ∧ (∃ n : ℕ, 2 ≤ n ∧ Real.exp d = (n : ℝ)) ∧
      ∃ (l : ℕ) (k : ℤ), 1 ≤ l ∧ (A.shiftRatio S)^l = Real.exp d ^ k := by
  obtain ⟨m,hlim⟩ := A.canonical_exact_tail S hD hm hd h R
  obtain ⟨n,hn⟩ := hlim.exists
  have he := A.norm_match S hd.1 R (n := n) (fun i => (hn i).1)
  obtain ⟨i,hi⟩ := A.active S hm hd.1 R hopp he
  have hQ := Real.one_lt_exp_iff.mpr hd.1
  have hg : 0 < A.shiftRatio S := mul_pos A.pos (Real.exp_pos _)
  obtain ⟨hu,hl⟩ := orbit_period hQ hg (r := A.bases S) (fun _ => Real.exp_pos _)
    (v := weights M d) A.pos he ⟨_,hi⟩
  refine ⟨hu,?_,hl⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hlim
  exact exact_cancellation_implies_Q_nat hQ
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero A.shift A.pos.ne')) (R.pos i).ne')
      Real.pi_pos.ne') (m := m i) (N := N) (fun n hn => (hN n hn i).2 hi)


theorem prime_ratio {M : PosMarkov 5} (hd : M.IsLattice d) {Q : ℕ} (hq : 2 ≤ Q)
    (hq' : Real.exp d = (Q : ℝ)) {i j : Fin 5} {n : ℕ} {a : ℤ} (hn : 1 ≤ n)
    (hpow : Real.exp (M.potential j - M.potential i)^n = Real.exp d^a) :
    ∃ k : ℤ, Real.exp (M.potential j - M.potential i) = Real.exp d^k := by
  obtain ⟨k,he⟩ := lattice_matrix M hd
  let P : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => (Q : ℚ)^(-(k i j))
  have hP (i j) : (P i j : ℝ) = (Real.exp d)^(-(k i j)) := by
    rw [hq'];simp [P]
  have hr (i) : 0 < ratioVector M i := Real.exp_pos _
  have hh (i) : ratioVector M i = ∑ j, (P i j : ℝ)*ratioVector M j := by
    nth_rw 1 [← one_mul (ratioVector M i)]
    apply (eq_div_iff (hr i).ne').mp
    rw [Finset.sum_div,← M.row_sum i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP,he,mul_div_assoc]
  obtain ⟨u,hu,heig,hratio⟩ := PairRecurrence.positive_integral_ray (A := P)
    (fun i j => by rw [hP]; exact zpow_pos (Real.exp_pos _) _) M.s_pos hr hh
  have hprime := (five_state_Q_mem_two_three_five hq (k := k) hu heig).2
  have hh' : Real.exp (M.potential j - M.potential i) = (u i : ℝ) / (u j : ℝ) := by
    rw [← hratio,ratioVector,ratioVector,← Real.exp_sub]
    congr 1;ring
  rw [hh',hq'] at hpow ⊢
  have hqpow : ((u i : ℚ) / (u j : ℚ))^n = (Q : ℚ)^a := by
    apply Rat.cast_injective (α := ℝ)
    push_cast;exact hpow
  obtain ⟨k,hk⟩ := phase_alignment_of_prime_Q hprime (hu i) (hu j) hn hqpow
  exact ⟨k,by simpa using congrArg (fun x : ℚ => (x : ℝ)) hk⟩

structure Aligned {s m : ℕ} {M : PosMarkov s} {d : ℝ} {A : DefectPair m}
    {S : ProjectedDefects M d m} (R : BaseData A S) : Prop where
  unit : A.u = 1
  equal : ∀ x, A.rightVector S x = A.leftVector S x
  tail : ∀ᶠ n : ℕ in atTop, ∀ i, A.coeff S R.b (A.a/A.u) (i,(n:ℤ)) = 0

theorem aligned_of_pair {M : PosMarkov 5} (S : ProjectedDefects M d m)
    {D : DemaillyAnalyticSetInput} (hD : LocalAnalyticEquations D)
    (hm : 4 ≤ m) (hd : M.IsLattice d)
    {Y Z : ℂ → Fin 5 → ℂ} {b : Fin 5 → ℂ} {z p w q : ℂ}
    (h : PairContact (A.value S) Y z p)
    (hopp : PairContact Z (fun t => b - A.value S t) w q)
    (R : BaseData A S) : Aligned R := by
  obtain ⟨hu,⟨Q,hq,hq'⟩,n,k,hn,hpow⟩ := A.arithmetic S hD hm hd h hopp R
  obtain ⟨_,he⟩ := A.canonical_exact_tail S hD hm hd h R
  refine ⟨hu,?_,he.mono fun n h i => (h i).1⟩
  rw [shiftRatio,hu,one_mul] at hpow
  obtain ⟨l,hl⟩ := prime_ratio hd hq hq' hn hpow
  intro x
  unfold rightVector leftVector grouped
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  simp only [shiftRatio,hu,one_mul,hl,mul_comm _ (A.bases S i),
    rep_mul (Real.one_lt_exp_iff.mpr hd.1) (show 0 < A.bases S i from Real.exp_pos _)]

end DefectPair
end InfoTheory.PaperProofs.MarkovLz78Oscillations
