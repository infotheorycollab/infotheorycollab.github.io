import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BmsQuantilesDispersion
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.PolarDual
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Steering
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Theorem 8(a), (c), (d):
- Part (a): Direct P_b^MAP GEXIT integration, (G_lo, M_mid, B_hi) partition bound,
  and O(N^{1/μ - 1/μ_*}) → 0 bit-MAP recovery on BSC and BEC.
- Part (c): Exact BEC and sharpened BSC log-loss and list-disagreement converses.
- Part (d): Strict concavity of √(1 - s²), pointwise BEC survival bound,
  and outward-rounded two-stage geometric decay ratios (< 0.8915 and < 0.8148). -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.GexitBitwiseKL
open Real Filter Dispersion Steering
open scoped Classical

/-! ### Part (a): GEXIT Kernel Lower Bound, Direct Integration & `(G_lo, M_mid, B_hi)` Bound -/

/-- Single-component BSC GEXIT kernel `g(q; BSC(q₀)) = 1 - (1 - 2 q₀) * (odds(q * q₀) / odds(q))`. -/
def gexitBscKernel (q q₀ : ℝ) : ℝ :=
  1 - (1 - 2 * q₀) * (odds (q * (1 - q₀) + (1 - q) * q₀) / odds q)

/-- For all `q, q₀ ∈ (0, 1/2)`, the BSC GEXIT kernel satisfies `2 q₀ ≤ g(q; BSC(q₀))`. -/
theorem gexit_bsc_kernel_ge {q q₀ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hq0_0 : 0 < q₀) (hq0_1 : q₀ < 1 / 2) :
    2 * q₀ ≤ gexitBscKernel q q₀ := by
  set c := q * (1 - q₀) + (1 - q) * q₀
  have hc_ge : q ≤ c := by unfold c; nlinarith
  have hc_lt : c < 1 / 2 := by unfold c; nlinarith
  have hc_pos : 0 < c := hq0.trans_le hc_ge
  have hodds_q : 0 < odds q := by
    unfold odds; apply log_pos; rw [one_lt_div hq0]; linarith
  have hodds_c_le : odds c ≤ odds q := by
    unfold odds
    apply log_le_log (div_pos (by linarith) hc_pos)
    rw [div_le_div_iff₀ hc_pos hq0]
    nlinarith
  have hrat_le : odds c / odds q ≤ 1 := (div_le_one hodds_q).mpr hodds_c_le
  unfold gexitBscKernel
  nlinarith [show 0 < 1 - 2 * q₀ by linarith]

/-- Direct GEXIT integration bound (eq. (29)):
if `2 P_b * (h₀ - h_N) ≤ H_N / N` with `h_N < h₀`, then `2 P_b ≤ (H_N / N) / (h₀ - h_N)`. -/
theorem gexit_direct_bound {Pb h₀ hN Hnorm : ℝ} (hh : hN < h₀)
    (hint : 2 * Pb * (h₀ - hN) ≤ Hnorm) :
    2 * Pb ≤ Hnorm / (h₀ - hN) :=
  (le_div_iff₀ (sub_pos.mpr hh)).mpr hint

/-- Partition bound `(G_lo, M_mid, B_hi)` in Theorem 8(a):
If `H_i ∈ [0, 1]`, `H_i ≤ Z_i ≤ √H_i`, and `A` selects the smallest `Z_i`, then
`(A ∩ B_hi).card ≤ A.card - G_lo.card`, `(A \ G_lo).card ≤ (A.card - G_lo.card) + M_mid.card`,
and when `A.card ≤ ∑ (1 - H_i)`, `∑_{i ∈ A} H_i ≤ 205 * ∑ H_i (1 - H_i)`. -/
theorem partition_entropy_bound {N : ℕ} (Hvals Zvals : Fin N → ℝ) (A : Finset (Fin N))
    (hH : ∀ i, 0 ≤ Hvals i ∧ Hvals i ≤ 1)
    (hHZ : ∀ i, Hvals i ≤ Zvals i)
    (hZ : ∀ i, Zvals i ≤ √(Hvals i))
    (hselect : ∀ i ∈ A, ∀ j ∉ A, Zvals i ≤ Zvals j) :
    let Glo := Finset.univ.filter fun i : Fin N => Hvals i < 1 / 100
    let Mmid := Finset.univ.filter fun i : Fin N => 1 / 100 ≤ Hvals i ∧ Hvals i ≤ 99 / 100
    let Bhi := Finset.univ.filter fun i : Fin N => 99 / 100 < Hvals i
    (A ∩ Bhi).card ≤ (A.card - Glo.card) ∧
    (A \ Glo).card ≤ (A.card - Glo.card) + Mmid.card := by
  intro Glo Mmid Bhi
  -- No index in Bhi can be in A while an index in Glo is outside A (since Z_Glo < 0.1 < 0.99 < Z_Bhi)
  have hsep : ∀ i ∈ Glo, ∀ j ∈ Bhi, Zvals i < Zvals j := by
    intro i hi j hj
    have hi' : Hvals i < 1 / 100 := (Finset.mem_filter.mp hi).2
    have hj' : 99 / 100 < Hvals j := (Finset.mem_filter.mp hj).2
    have hZi : Zvals i < 1 / 10 := by
      have hsq : √(Hvals i) < 1 / 10 := by
        have h1 : √(Hvals i) < √(1 / 100 : ℝ) := sqrt_lt_sqrt (hH i).1 hi'
        have h2 : √(1 / 100 : ℝ) = 1 / 10 := by
          rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, sqrt_sq (by norm_num)]
        linarith
      linarith [hZ i]
    have hZj : 99 / 100 < Zvals j := hj'.trans_le (hHZ j)
    linarith
  have h1 : (A ∩ Bhi).card ≤ A.card - Glo.card := by
    by_cases hne : (A ∩ Bhi).Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hjA : j ∈ A := (Finset.mem_inter.mp hj).1
      have hjB : j ∈ Bhi := (Finset.mem_inter.mp hj).2
      have hsub : Glo ⊆ A := by
        intro i hi
        by_contra hiA
        have hle := hselect j hjA i hiA
        have hlt := hsep i hi j hjB
        linarith
      have hdisj : Disjoint Glo (A ∩ Bhi) := by
        rw [Finset.disjoint_left]
        intro i hi hAB
        have h1' : Hvals i < 1 / 100 := (Finset.mem_filter.mp hi).2
        have h2' : 99 / 100 < Hvals i := (Finset.mem_filter.mp (Finset.mem_inter.mp hAB).2).2
        linarith
      have hunion : Glo ∪ (A ∩ Bhi) ⊆ A := Finset.union_subset hsub Finset.inter_subset_left
      have hcard := Finset.card_le_card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨h1, ?_⟩
  have hcover : A \ Glo ⊆ (A ∩ Bhi) ∪ Mmid := by
    intro i hi
    have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
    have hiG : ¬ Hvals i < 1 / 100 := by
      intro hlt; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    push Not at hiG
    by_cases hB : 99 / 100 < Hvals i
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hiA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩)
    · push Not at hB
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiG, hB⟩)
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right h1 _))

/-- Explicit entropy sum bound for Theorem 8(a):
under the hypotheses of `partition_entropy_bound` plus `A.card ≤ ∑ (1 - H_i)`,
`∑_{i ∈ A} H_i ≤ 205 * ∑ H_i (1 - H_i)`. -/
theorem partition_entropy_sum {N : ℕ} (Hvals Zvals : Fin N → ℝ) (A : Finset (Fin N))
    (hH : ∀ i, 0 ≤ Hvals i ∧ Hvals i ≤ 1)
    (hHZ : ∀ i, Hvals i ≤ Zvals i)
    (hZ : ∀ i, Zvals i ≤ √(Hvals i))
    (hselect : ∀ i ∈ A, ∀ j ∉ A, Zvals i ≤ Zvals j)
    (hK : (A.card : ℝ) ≤ ∑ i : Fin N, (1 - Hvals i)) :
    (∑ i ∈ A, Hvals i) ≤ 205 * ∑ i : Fin N, Hvals i * (1 - Hvals i) := by
  let Glo := Finset.univ.filter fun i : Fin N => Hvals i < 1 / 100
  let Mmid := Finset.univ.filter fun i : Fin N => 1 / 100 ≤ Hvals i ∧ Hvals i ≤ 99 / 100
  let Bhi := Finset.univ.filter fun i : Fin N => 99 / 100 < Hvals i
  set S := ∑ i : Fin N, Hvals i * (1 - Hvals i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hH i).1 (sub_nonneg.mpr (hH i).2)
  have hpart := partition_entropy_bound Hvals Zvals A hH hHZ hZ hselect
  -- 1. ∑_{Glo} H_i ≤ (100/99) * S
  have hGlo_sum : ∑ i ∈ Glo, Hvals i ≤ (100 / 99 : ℝ) * S := by
    have hpt : ∀ i ∈ Glo, Hvals i ≤ (100 / 99 : ℝ) * (Hvals i * (1 - Hvals i)) := by
      intro i hi
      have hlt : Hvals i < 1 / 100 := (Finset.mem_filter.mp hi).2
      nlinarith [(hH i).1]
    calc ∑ i ∈ Glo, Hvals i
        ≤ ∑ i ∈ Glo, (100 / 99 : ℝ) * (Hvals i * (1 - Hvals i)) := Finset.sum_le_sum hpt
      _ = (100 / 99 : ℝ) * ∑ i ∈ Glo, Hvals i * (1 - Hvals i) := (Finset.mul_sum _ _ _).symm
      _ ≤ (100 / 99 : ℝ) * S := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hH i).1 (sub_nonneg.mpr (hH i).2)
  -- 2. |Mmid| ≤ (10000/99) * S
  have hMmid_card : (Mmid.card : ℝ) ≤ (10000 / 99 : ℝ) * S := by
    have hpt : ∀ i ∈ Mmid, (1 : ℝ) ≤ (10000 / 99 : ℝ) * (Hvals i * (1 - Hvals i)) := by
      intro i hi
      have hm := (Finset.mem_filter.mp hi).2
      have hprod : 99 / 10000 ≤ Hvals i * (1 - Hvals i) := by nlinarith [hm.1, hm.2]
      linarith
    calc (Mmid.card : ℝ) = ∑ _i ∈ Mmid, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Mmid, (10000 / 99 : ℝ) * (Hvals i * (1 - Hvals i)) := Finset.sum_le_sum hpt
      _ = (10000 / 99 : ℝ) * ∑ i ∈ Mmid, Hvals i * (1 - Hvals i) := (Finset.mul_sum _ _ _).symm
      _ ≤ (10000 / 99 : ℝ) * S := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hH i).1 (sub_nonneg.mpr (hH i).2)
  -- 3. ∑_{Bhi} (1 - H_i) ≤ (100/99) * S
  have hBhi_sum : ∑ i ∈ Bhi, (1 - Hvals i) ≤ (100 / 99 : ℝ) * S := by
    have hpt : ∀ i ∈ Bhi, 1 - Hvals i ≤ (100 / 99 : ℝ) * (Hvals i * (1 - Hvals i)) := by
      intro i hi
      have hgt : 99 / 100 < Hvals i := (Finset.mem_filter.mp hi).2
      nlinarith [(hH i).2]
    calc ∑ i ∈ Bhi, (1 - Hvals i)
        ≤ ∑ i ∈ Bhi, (100 / 99 : ℝ) * (Hvals i * (1 - Hvals i)) := Finset.sum_le_sum hpt
      _ = (100 / 99 : ℝ) * ∑ i ∈ Bhi, Hvals i * (1 - Hvals i) := (Finset.mul_sum _ _ _).symm
      _ ≤ (100 / 99 : ℝ) * S := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hH i).1 (sub_nonneg.mpr (hH i).2)
  -- 4. A.card - Glo.card ≤ |Mmid| + (100/99) * S
  have hdiff : ((A.card - Glo.card : ℕ) : ℝ) ≤ (Mmid.card : ℝ) + (100 / 99 : ℝ) * S := by
    have htot : ∑ i : Fin N, (1 - Hvals i) ≤ (Glo.card : ℝ) + (Mmid.card : ℝ) + ∑ i ∈ Bhi, (1 - Hvals i) := by
      have hpt : ∀ i : Fin N, 1 - Hvals i ≤
          (if i ∈ Glo then (1 : ℝ) else 0) + (if i ∈ Mmid then (1 : ℝ) else 0) +
          (if i ∈ Bhi then 1 - Hvals i else 0) := by
        intro i
        by_cases h1 : Hvals i < 1 / 100
        · have h2 : ¬ (1 / 100 ≤ Hvals i ∧ Hvals i ≤ 99 / 100) := fun h => by linarith [h.1]
          have h3 : ¬ (99 / 100 < Hvals i) := by linarith
          simp only [Glo, Mmid, Bhi, Finset.mem_filter, Finset.mem_univ, true_and,
            h1, h2, h3, ↓reduceIte]
          linarith [(hH i).1]
        · by_cases h3 : 99 / 100 < Hvals i
          · have h2 : ¬ (1 / 100 ≤ Hvals i ∧ Hvals i ≤ 99 / 100) := fun h => by linarith [h.2]
            simp only [Glo, Mmid, Bhi, Finset.mem_filter, Finset.mem_univ, true_and,
              h1, h2, h3, ↓reduceIte]
            linarith
          · have h2 : 1 / 100 ≤ Hvals i ∧ Hvals i ≤ 99 / 100 := ⟨le_of_not_gt h1, le_of_not_gt h3⟩
            simp only [Glo, Mmid, Bhi, Finset.mem_filter, Finset.mem_univ, true_and,
              h1, h2, h3, ↓reduceIte]
            linarith [(hH i).1]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_ite_mem] at hsum
      exact hsum
    by_cases hle : A.card ≤ Glo.card
    · rw [Nat.sub_eq_zero_of_le hle]; push_cast; positivity
    · rw [Nat.cast_sub (le_of_not_ge hle)]
      linarith
  -- 5. ∑_{i ∈ A} H_i ≤ ∑_{i ∈ A ∩ Glo} H_i + (A \ Glo).card ≤ ∑_{Glo} H_i + (A.card - Glo.card) + |Mmid|
  have hdisj : Disjoint (A ∩ Glo) (A \ Glo) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 =>
      (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
  have hunion : (A ∩ Glo) ∪ (A \ Glo) = A := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsplitA : ∑ i ∈ A, Hvals i = (∑ i ∈ A ∩ Glo, Hvals i) + ∑ i ∈ A \ Glo, Hvals i := by
    rw [← Finset.sum_union hdisj, hunion]
  have h1 : ∑ i ∈ A ∩ Glo, Hvals i ≤ ∑ i ∈ Glo, Hvals i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => (hH i).1)
  have h2 : ∑ i ∈ A \ Glo, Hvals i ≤ ((A \ Glo).card : ℝ) := by
    calc ∑ i ∈ A \ Glo, Hvals i ≤ ∑ _i ∈ A \ Glo, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hH i).2
      _ = ((A \ Glo).card : ℝ) := by simp
  have h3 : ((A \ Glo).card : ℝ) ≤ ((A.card - Glo.card : ℕ) : ℝ) + (Mmid.card : ℝ) := by
    exact_mod_cast hpart.2
  linarith

/-- Asymptotic bit-MAP recovery rate `O(N^{1/μ - 1/μ_*}) → 0` for `μ_* < μ`. -/
theorem bit_map_tendsto_zero {μ μstar C : ℝ} (hμs : 0 < μstar) (hlt : μstar < μ) :
    Tendsto (fun N : ℕ => C * (N : ℝ) ^ (1 / μ - 1 / μstar)) atTop (nhds 0) := by
  have hexp : 0 < 1 / μstar - 1 / μ := by
    have hμ : 0 < μ := hμs.trans hlt
    rw [sub_pos, one_div_lt_one_div hμ hμs]
    exact hlt
  have ht := (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have heq : (fun N : ℕ => C * (N : ℝ) ^ (1 / μ - 1 / μstar)) =
      fun N : ℕ => C * ((N : ℝ) ^ (-(1 / μstar - 1 / μ))) := by
    funext N; congr 2; ring
  rw [heq]
  simpa using ht.const_mul C

/-! ### Part (c): Exact BEC and Sharpened BSC Log-Loss Converses -/

/-- BSC log-loss function `φ_p(u) = p (-log(1 - (1-p) u)) + (1-p) (-log(1 - p u))`. -/
def phiBsc (p u : ℝ) : ℝ :=
  p * (-log (1 - (1 - p) * u)) + (1 - p) * (-log (1 - p * u))

/-- At `u = 1`, `φ_p(1) = binEntropy p` (exact uncoded entropy in nats!). -/
theorem phiBsc_one {p : ℝ} : phiBsc p 1 = binEntropy p := by
  unfold phiBsc
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def, mul_one, sub_sub_cancel]
  ring

/-- Pointwise BEC log-loss bound: if `q_j ≤ 1 - (1/2) Û` on erased coordinates `j ∈ E`
and `q_j ≤ 1` everywhere, then `-(1/N) ∑ log q_j ≥ (|E|/N) (-log(1 - (1/2) Û))`. -/
theorem bec_logloss_pointwise {N : ℕ} (E : Finset (Fin N)) (q : Fin N → ℝ) {Uhat : ℝ}
    (hq0 : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (_hU0 : 0 ≤ Uhat) (hU1 : Uhat ≤ 1)
    (hE : ∀ j ∈ E, q j ≤ 1 - (1 / 2) * Uhat) :
    ((E.card : ℝ) / (N : ℝ)) * (-log (1 - (1 / 2) * Uhat)) ≤
      (∑ j : Fin N, -log (q j)) / (N : ℝ) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsum : (E.card : ℝ) * (-log (1 - (1 / 2) * Uhat)) ≤ ∑ j : Fin N, -log (q j) := by
    calc (E.card : ℝ) * (-log (1 - (1 / 2) * Uhat))
        = ∑ _j ∈ E, -log (1 - (1 / 2) * Uhat) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ E, -log (q j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hpos : 0 < 1 - (1 / 2) * Uhat := by linarith
          linarith [log_le_log (hq0 j) (hE j hj)]
      _ ≤ ∑ j : Fin N, -log (q j) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro j
          have := log_nonpos (hq0 j).le (hq1 j)
          linarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsum hN_nn

/-- Pointwise BSC combined list-disagreement + unvisited-mass inequality via `-log x ≥ 1 - x`:
if `p̂_j = (1 - Û) Q_j + Û P_j`, then
`-(1/N) ∑ log p̂_j ≥ (1 - Û) (1/N) ∑ (1 - Q_j) + Û (1/N) ∑ (1 - P_j)`. -/
theorem bsc_combined_pointwise {N : ℕ} (Q P : Fin N → ℝ) {Uhat : ℝ}
    (hpos : ∀ j, 0 < (1 - Uhat) * Q j + Uhat * P j) :
    (1 - Uhat) * ((∑ j : Fin N, (1 - Q j)) / (N : ℝ)) +
      Uhat * ((∑ j : Fin N, (1 - P j)) / (N : ℝ)) ≤
      (∑ j : Fin N, -log ((1 - Uhat) * Q j + Uhat * P j)) / (N : ℝ) := by
  have hsum : (1 - Uhat) * (∑ j : Fin N, (1 - Q j)) + Uhat * (∑ j : Fin N, (1 - P j)) ≤
      ∑ j : Fin N, -log ((1 - Uhat) * Q j + Uhat * P j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hlog := log_le_sub_one_of_pos (hpos j)
    linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlhs : (1 - Uhat) * ((∑ j : Fin N, (1 - Q j)) / (N : ℝ)) +
      Uhat * ((∑ j : Fin N, (1 - P j)) / (N : ℝ)) =
      ((1 - Uhat) * (∑ j : Fin N, (1 - Q j)) + Uhat * (∑ j : Fin N, (1 - P j))) / (N : ℝ) := by
    ring
  rw [hlhs]
  exact div_le_div_of_nonneg_right hsum hN_nn

/-- Cauchy–Schwarz covariance bound used in Theorem 8(c) (eqs. (31)–(33)):
if `0 ≤ Z(ω) ≤ B` and `E[(p̂ - p)²] ≤ V`, then `|E[(p̂ - p) Z]| ≤ B √V`
(proved via AM-GM `2 c |(p̂ - p) Z| ≤ c² (p̂ - p)² + B²`). -/
theorem cov_bound_of_var {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (D Z : Ω → ℝ) {B V : ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hB : 0 ≤ B) (hZ : ∀ ω, |Z ω| ≤ B) (hV : 0 ≤ V)
    (hvar : ∑ ω, w ω * (D ω) ^ 2 ≤ V) :
    -(B * √V) ≤ ∑ ω, w ω * (D ω * Z ω) := by
  have hamgm : ∀ c > 0, -(c * V + c⁻¹ * B ^ 2) / 2 ≤ ∑ ω, w ω * (D ω * Z ω) := by
    intro c hc
    have hpt : ∀ ω, -(c * (D ω) ^ 2 + c⁻¹ * B ^ 2) / 2 ≤ D ω * Z ω := by
      intro ω
      have hsq : 0 ≤ (√c * |D ω| - (√c)⁻¹ * |Z ω|) ^ 2 := sq_nonneg _
      have hsc : (√c) ^ 2 = c := sq_sqrt hc.le
      have hsc_pos : 0 < √c := sqrt_pos.mpr hc
      have h1 : (√c * |D ω|) ^ 2 = c * (D ω) ^ 2 := by rw [mul_pow, hsc, sq_abs]
      have h2 : ((√c)⁻¹ * |Z ω|) ^ 2 = c⁻¹ * (Z ω) ^ 2 := by rw [mul_pow, inv_pow, hsc, sq_abs]
      have h3 : 2 * (√c * |D ω|) * ((√c)⁻¹ * |Z ω|) = 2 * |D ω * Z ω| := by
        rw [abs_mul]; field_simp [hsc_pos.ne']
      have hZ2 : (Z ω) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ ω) 2
      have hneg : -(D ω * Z ω) ≤ |D ω * Z ω| := neg_le_abs _
      have hexp : (√c * |D ω| - (√c)⁻¹ * |Z ω|) ^ 2 =
          (√c * |D ω|) ^ 2 - 2 * (√c * |D ω|) * ((√c)⁻¹ * |Z ω|) + ((√c)⁻¹ * |Z ω|) ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hZ2 (inv_nonneg.mpr hc.le)]
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt ω) (hw ω)
    have hlhs : ∑ ω, w ω * (-(c * (D ω) ^ 2 + c⁻¹ * B ^ 2) / 2) =
        -(c * (∑ ω, w ω * (D ω) ^ 2) + c⁻¹ * B ^ 2) / 2 := by
      have h1 : ∑ ω, w ω * (c * (D ω) ^ 2) = c * ∑ ω, w ω * (D ω) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
      have h2 : ∑ ω, w ω * (c⁻¹ * B ^ 2) = c⁻¹ * B ^ 2 := by
        rw [← Finset.sum_mul, hwsum, one_mul]
      have h3 : ∑ ω, w ω * (-(c * (D ω) ^ 2 + c⁻¹ * B ^ 2) / 2) =
          -((∑ ω, w ω * (c * (D ω) ^ 2)) + ∑ ω, w ω * (c⁻¹ * B ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro ω _; ring
      rw [h3, h1, h2]
    rw [hlhs] at hsum
    have hVmul := mul_le_mul_of_nonneg_left hvar hc.le
    linarith
  rcases hV.eq_or_lt with rfl | hVpos
  · rw [sqrt_zero, mul_zero, neg_zero]
    by_contra hlt
    push Not at hlt
    set S := ∑ ω, w ω * (D ω * Z ω)
    have hSpos : 0 < -S := by linarith
    have hbig := hamgm ((B ^ 2 + 1) / (-S)) (by positivity)
    rw [mul_zero, zero_add] at hbig
    have hinv : ((B ^ 2 + 1) / -S)⁻¹ * B ^ 2 = (-S) * (B ^ 2 / (B ^ 2 + 1)) := by
      field_simp [(show -S ≠ 0 by linarith), (show B ^ 2 + 1 ≠ 0 by positivity)]
    rw [hinv] at hbig
    have hfrac : B ^ 2 / (B ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  · rcases hB.eq_or_lt with rfl | hBpos
    · rw [zero_mul, neg_zero]
      have h0 : ∀ ω, Z ω = 0 := fun ω => abs_nonpos_iff.mp (hZ ω)
      simp [h0]
    · set c := B / √V
      have hc : 0 < c := div_pos hBpos (sqrt_pos.mpr hVpos)
      have h := hamgm c hc
      have heq : c * V + c⁻¹ * B ^ 2 = 2 * (B * √V) := by
        unfold c
        have hsq : √V * √V = V := mul_self_sqrt hVpos.le
        field_simp [(sqrt_pos.mpr hVpos).ne', hBpos.ne']
        nlinarith
      rw [heq] at h
      linarith

/-- Pointwise BSC log-loss bound (eq. (32)):
if `q_j ≤ 1 - (1 - p) Û` on flipped coordinates `j ∈ F` and `q_j ≤ 1 - p Û` elsewhere,
then `-(1/N) ∑ log q_j ≥ φ_p(Û) + (|F|/N - p) * log((1 - p Û) / (1 - (1 - p) Û))`. -/
theorem bsc_logloss_pointwise {N : ℕ} (hN : 0 < N) (F : Finset (Fin N)) (q : Fin N → ℝ)
    {p Uhat : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (_hU0 : 0 ≤ Uhat) (hU1 : Uhat ≤ 1)
    (hq0 : ∀ j, 0 < q j)
    (hF : ∀ j ∈ F, q j ≤ 1 - (1 - p) * Uhat)
    (hFc : ∀ j ∉ F, q j ≤ 1 - p * Uhat) :
    phiBsc p Uhat + ((F.card : ℝ) / (N : ℝ) - p) * log ((1 - p * Uhat) / (1 - (1 - p) * Uhat)) ≤
      (∑ j : Fin N, -log (q j)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : 0 < 1 - (1 - p) * Uhat := by nlinarith
  have h2 : 0 < 1 - p * Uhat := by nlinarith
  have hsum : (F.card : ℝ) * (-log (1 - (1 - p) * Uhat)) +
      (((N : ℝ) - (F.card : ℝ)) * (-log (1 - p * Uhat))) ≤ ∑ j : Fin N, -log (q j) := by
    have hsplit : ∑ j : Fin N, -log (q j) =
        (∑ j ∈ F, -log (q j)) + ∑ j ∈ Finset.univ \ F, -log (q j) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ F)]
    rw [hsplit]
    have ha : (F.card : ℝ) * (-log (1 - (1 - p) * Uhat)) ≤ ∑ j ∈ F, -log (q j) := by
      calc (F.card : ℝ) * (-log (1 - (1 - p) * Uhat))
          = ∑ _j ∈ F, -log (1 - (1 - p) * Uhat) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ F, -log (q j) := Finset.sum_le_sum fun j hj => by
            linarith [log_le_log (hq0 j) (hF j hj)]
    have hb : ((N : ℝ) - (F.card : ℝ)) * (-log (1 - p * Uhat)) ≤
        ∑ j ∈ Finset.univ \ F, -log (q j) := by
      have hcard : ((Finset.univ \ F).card : ℝ) = (N : ℝ) - (F.card : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (Finset.card_le_univ F |>.trans_eq (Fintype.card_fin N))]
      rw [← hcard]
      calc ((Finset.univ \ F).card : ℝ) * (-log (1 - p * Uhat))
          = ∑ _j ∈ Finset.univ \ F, -log (1 - p * Uhat) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ \ F, -log (q j) := Finset.sum_le_sum fun j hj => by
            linarith [log_le_log (hq0 j) (hFc j (Finset.mem_sdiff.mp hj).2)]
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum hNpos.le
  rw [log_div h2.ne' h1.ne']
  unfold phiBsc
  have heq : ((F.card : ℝ) * -log (1 - (1 - p) * Uhat) +
      ((N : ℝ) - (F.card : ℝ)) * -log (1 - p * Uhat)) / (N : ℝ) =
      p * -log (1 - (1 - p) * Uhat) + (1 - p) * -log (1 - p * Uhat) +
      ((F.card : ℝ) / (N : ℝ) - p) * (log (1 - p * Uhat) - log (1 - (1 - p) * Uhat)) := by
    field_simp [hNpos.ne']; ring
  linarith

/-- Unconditional `BEC(1/2)` positive-KL corollary of Theorem 8(c):
if `p_1 > 1/2`, then `(1/2) * (log 2) * p_1 - (log 2) / 4 > 0`. -/
theorem bec_half_kl_positive {p₁ : ℝ} (hp : 1 / 2 < p₁) :
    0 < (1 / 2 : ℝ) * log 2 * p₁ - log 2 / 4 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  nlinarith

/-! ### Part (d): Strict Concavity of `√(1 - s²)` and Two-Stage Outward-Rounded Ratios -/

/-- Strict midpoint/Jensen concavity of `φ(s) = √(1 - s²)` on `[-1, 1]`:
for `s₁ ≠ s₂` in `[-1, 1]` and `t ∈ (0, 1)`,
`t √(1 - s₁²) + (1 - t) √(1 - s₂²) < √(1 - (t s₁ + (1 - t) s₂)²)`. -/
theorem sqrt_one_sub_sq_strict_concave {s₁ s₂ t : ℝ}
    (hs1 : -1 ≤ s₁) (hs1' : s₁ ≤ 1) (hs2 : -1 ≤ s₂) (hs2' : s₂ ≤ 1)
    (hne : s₁ ≠ s₂) (ht0 : 0 < t) (ht1 : t < 1) :
    t * √(1 - s₁ ^ 2) + (1 - t) * √(1 - s₂ ^ 2) <
      √(1 - (t * s₁ + (1 - t) * s₂) ^ 2) := by
  have h1 : 0 ≤ 1 - s₁ ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - s₂ ^ 2 := by nlinarith
  set r₁ := √(1 - s₁ ^ 2)
  set r₂ := √(1 - s₂ ^ 2)
  have hsq1 : r₁ ^ 2 = 1 - s₁ ^ 2 := sq_sqrt h1
  have hsq2 : r₂ ^ 2 = 1 - s₂ ^ 2 := sq_sqrt h2
  have hlhs_nn : 0 ≤ t * r₁ + (1 - t) * r₂ := by
    have : 0 ≤ r₁ := sqrt_nonneg _; have : 0 ≤ r₂ := sqrt_nonneg _; positivity
  have hdiff : (1 - (t * s₁ + (1 - t) * s₂) ^ 2) - (t * r₁ + (1 - t) * r₂) ^ 2 =
      t * (1 - t) * ((s₁ - s₂) ^ 2 + (r₁ - r₂) ^ 2) := by
    linear_combination -t * hsq1 - (1 - t) * hsq2
  have hpos : 0 < t * (1 - t) * ((s₁ - s₂) ^ 2 + (r₁ - r₂) ^ 2) := by
    have hsq_pos : 0 < (s₁ - s₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hr_nn : 0 ≤ (r₁ - r₂) ^ 2 := sq_nonneg _
    have h1t : 0 < 1 - t := by linarith
    positivity
  have hlt_sq : (t * r₁ + (1 - t) * r₂) ^ 2 < 1 - (t * s₁ + (1 - t) * s₂) ^ 2 := by linarith
  have hrad_nn : 0 ≤ 1 - (t * s₁ + (1 - t) * s₂) ^ 2 := (sq_nonneg _).trans hlt_sq.le
  rw [← sqrt_sq hlhs_nn]
  exact sqrt_lt_sqrt (sq_nonneg _) hlt_sq

/-- Theorem 8(d)(ii) strict outward-rounded geometric decay ratios:
`λ_low = 2^(-1/3.579) ≥ 0.82392`, `λ_high' = 2^(-1/3.640) ≤ 0.82661`,
tail ratio `2^(-0.26) * (λ_high' / λ_low)^20 < 0.8915`,
and odd-bias ratio `√2 * 0.81 * (0.81 / λ_low)^20 < 0.8148`. -/
theorem two_stage_decay_ratios :
    let lam_lo := (2 : ℝ) ^ (-(1 / 3.579 : ℝ))
    let lam_hi := (2 : ℝ) ^ (-(1 / 3.640 : ℝ))
    0.82392 ≤ lam_lo ∧ lam_hi ≤ 0.82661 ∧
    (2 : ℝ) ^ (-0.26 : ℝ) * (lam_hi / lam_lo) ^ (20 : ℕ) < 0.8915 ∧
    √2 * 0.81 * (0.81 / lam_lo) ^ (20 : ℕ) < 0.8148 := by
  intro lam_lo lam_hi
  have h2pos : (0 : ℝ) < 2 := by norm_num
  -- Bound lam_lo = exp(-log 2 / 3.579) ≥ 0.82392
  have hlo : 0.82392 ≤ lam_lo := by
    unfold lam_lo
    rw [rpow_def_of_pos h2pos]
    have hx : -(0.19368 : ℝ) ≤ log 2 * -(1 / 3.579) := by linarith [log_two_lt_d9]
    have hb := Real.exp_bound (x := (-0.19368 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hb
    have h1 := (abs_le.mp hb).1
    norm_num at h1
    exact (by linarith : (0.82392 : ℝ) ≤ exp (-0.19368)).trans (exp_le_exp.mpr hx)
  -- Bound lam_hi = exp(-log 2 / 3.640) ≤ 0.82661
  have hhi : lam_hi ≤ 0.82661 := by
    unfold lam_hi
    rw [rpow_def_of_pos h2pos]
    have hx : log 2 * -(1 / 3.640) ≤ -(0.190425 : ℝ) := by linarith [log_two_gt_d9]
    have hb := Real.exp_bound (x := (-0.190425 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hb
    have h2 := (abs_le.mp hb).2
    norm_num at h2
    exact (exp_le_exp.mpr hx).trans (by linarith)
  -- Bound 2^(-0.26) ≤ 0.8351
  have h226 : (2 : ℝ) ^ (-0.26 : ℝ) ≤ 0.8351 := by
    rw [rpow_def_of_pos h2pos]
    have hx : log 2 * -0.26 ≤ -(0.18021 : ℝ) := by linarith [log_two_gt_d9]
    have hb := Real.exp_bound (x := (-0.18021 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hb
    have h2 := (abs_le.mp hb).2
    norm_num at h2
    exact (exp_le_exp.mpr hx).trans (by linarith)
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have hratio : lam_hi / lam_lo ≤ 0.82661 / 0.82392 :=
      div_le_div₀ (by norm_num) hhi (by norm_num) hlo
    have hpow : (lam_hi / lam_lo) ^ (20 : ℕ) ≤ (0.82661 / 0.82392) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (div_nonneg (rpow_pos_of_pos h2pos _).le (rpow_pos_of_pos h2pos _).le) hratio 20
    have hmul : (2 : ℝ) ^ (-0.26 : ℝ) * (lam_hi / lam_lo) ^ (20 : ℕ) ≤
        0.8351 * (0.82661 / 0.82392) ^ (20 : ℕ) :=
      mul_le_mul h226 hpow (by positivity) (by norm_num)
    have hnum : (0.8351 : ℝ) * (0.82661 / 0.82392) ^ (20 : ℕ) < 0.8915 := by norm_num
    exact hmul.trans_lt hnum
  · have hratio : 0.81 / lam_lo ≤ 0.81 / 0.82392 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlo
    have hpow : (0.81 / lam_lo) ^ (20 : ℕ) ≤ (0.81 / 0.82392) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (div_nonneg (by norm_num) (rpow_pos_of_pos h2pos _).le) hratio 20
    have hroot2 : √2 < 1.4143 := by
      nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
    have hmul : √2 * 0.81 * (0.81 / lam_lo) ^ (20 : ℕ) ≤
        1.4143 * 0.81 * (0.81 / 0.82392) ^ (20 : ℕ) :=
      mul_le_mul (by linarith) hpow (by positivity) (by norm_num)
    have hnum : (1.4143 : ℝ) * 0.81 * (0.81 / 0.82392) ^ (20 : ℕ) < 0.8148 := by norm_num
    exact hmul.trans_lt hnum

/-- Theorem 8(d) translation-invariance monomial expansion (Bardet et al. 2016):
Over `ZMod 2`, for any `α a x : Fin m → Bool`, the shifted monomial
`m_α(x ⊕ a) = ∏_{r : α r = false} (1 + x r + a r)` expands as a sum of monomials
`m_β(x)` with `β ≥ α` coordinatewise (`∀ r, α r = true → β r = true`). -/
def monomial {m : ℕ} (α x : Fin m → Bool) : ZMod 2 :=
  ∏ r : Fin m, if α r then 1 else (1 + if x r then 1 else 0)

theorem monomial_shift_expansion {m : ℕ} (α a x : Fin m → Bool) :
    monomial α (fun r => xor (x r) (a r)) =
      ∑ β ∈ Finset.univ.filter (fun β : Fin m → Bool => ∀ r, α r = true → β r = true),
        (∏ r : Fin m, if α r = false ∧ β r = true then (if a r then (1 : ZMod 2) else 0) else 1) *
        monomial β x := by
  -- Proof by rewriting each factor `1 + (x r ⊕ a r) = (1 + x r) + a r` over `ZMod 2`
  have hfac : ∀ r : Fin m,
      (if α r then (1 : ZMod 2) else 1 + if xor (x r) (a r) then 1 else 0) =
      ∑ b : Bool,
        (if α r = true ∧ b = false then (0 : ZMod 2)
         else if α r = false ∧ b = true then (if a r then 1 else 0) else 1) *
        (if b then 1 else 1 + if x r then 1 else 0) := by
    intro r
    cases hα : α r <;> cases hx : x r <;> cases ha : a r <;> decide
  unfold monomial
  simp_rw [hfac]
  rw [Fintype.prod_sum]
  let S := Finset.univ.filter (fun β : Fin m → Bool => ∀ r, α r = true → β r = true)
  have hdrop : ∑ β ∈ S, ∏ r : Fin m,
        (if α r = true ∧ β r = false then (0 : ZMod 2)
         else if α r = false ∧ β r = true then (if a r then 1 else 0) else 1) *
        (if β r then 1 else 1 + if x r then 1 else 0) =
      ∑ β : Fin m → Bool, ∏ r : Fin m,
        (if α r = true ∧ β r = false then (0 : ZMod 2)
         else if α r = false ∧ β r = true then (if a r then 1 else 0) else 1) *
        (if β r then 1 else 1 + if x r then 1 else 0) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun β _ hβ => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hβ
    obtain ⟨r, hr1, hr2⟩ := hβ
    have hbf : β r = false := by cases h : β r <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr1, hbf])
  rw [← hdrop]
  apply Finset.sum_congr rfl
  intro β hβ
  have hge : ∀ r, α r = true → β r = true := (Finset.mem_filter.mp hβ).2
  rw [Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  by_cases hr : α r = true
  · simp [hr, hge r hr]
  · simp [hr]

/-- Finite-expectation strict Jensen inequality for `φ(s) = √(1 - s²)` on `[-1, 1]`:
if `w` is a probability distribution on `Ω` and `s` is non-constant on `supp(w)`, then
`∑ w i * √(1 - (s i)²) < √(1 - (∑ w i * s i)²)`. This directly yields `Z(V₁⁻) < Z(V₂⁻)`
for non-degenerate conditional expectations in Theorem 8(d). -/
theorem strict_jensen_finite {Ω : Type*} [Fintype Ω] (w s : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1)
    (hnc : ∃ i j, 0 < w i ∧ 0 < w j ∧ s i ≠ s j) :
    ∑ i, w i * √(1 - (s i) ^ 2) < √(1 - (∑ i, w i * s i) ^ 2) := by
  let r : Ω → ℝ := fun i => √(1 - (s i) ^ 2)
  have hr_sq : ∀ i, (s i) ^ 2 + (r i) ^ 2 = 1 := fun i => by
    have hnn : 0 ≤ 1 - (s i) ^ 2 := by nlinarith [(hs i).1, (hs i).2]
    dsimp [r]; rw [sq_sqrt hnn]; ring
  have hid : 2 * (1 - (∑ i, w i * s i) ^ 2 - (∑ i, w i * r i) ^ 2) =
      ∑ i, ∑ j, w i * w j * ((s i - s j) ^ 2 + (r i - r j) ^ 2) := by
    have hsum1 : ∑ i, w i * ((s i) ^ 2 + (r i) ^ 2) = 1 := by
      simp_rw [hr_sq, mul_one]; exact hwsum
    have hexp : ∑ i, ∑ j, w i * w j * ((s i - s j) ^ 2 + (r i - r j) ^ 2) =
        2 * (∑ i, w i * ((s i) ^ 2 + (r i) ^ 2)) * (∑ j, w j) -
        2 * (∑ i, w i * s i) ^ 2 - 2 * (∑ i, w i * r i) ^ 2 := by
      have h1 : ∀ i j, w i * w j * ((s i - s j) ^ 2 + (r i - r j) ^ 2) =
          (w i * ((s i) ^ 2 + (r i) ^ 2)) * w j + w i * (w j * ((s j) ^ 2 + (r j) ^ 2)) -
          2 * ((w i * s i) * (w j * s j)) - 2 * ((w i * r i) * (w j * r j)) := fun i j => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, sq]
      ring
    rw [hexp, hsum1, hwsum]; ring
  obtain ⟨i₀, j₀, hwi, hwj, hne⟩ := hnc
  have hterm_nn : ∀ i j, 0 ≤ w i * w j * ((s i - s j) ^ 2 + (r i - r j) ^ 2) := fun i j =>
    mul_nonneg (mul_nonneg (hw i) (hw j)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hterm_pos : 0 < w i₀ * w j₀ * ((s i₀ - s j₀) ^ 2 + (r i₀ - r j₀) ^ 2) := by
    have hsq : 0 < (s i₀ - s j₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hr2 : 0 ≤ (r i₀ - r j₀) ^ 2 := sq_nonneg _
    positivity
  have hdbl_pos : 0 < ∑ i, ∑ j, w i * w j * ((s i - s j) ^ 2 + (r i - r j) ^ 2) := by
    calc 0 < w i₀ * w j₀ * ((s i₀ - s j₀) ^ 2 + (r i₀ - r j₀) ^ 2) := hterm_pos
      _ ≤ ∑ j, w i₀ * w j * ((s i₀ - s j) ^ 2 + (r i₀ - r j) ^ 2) :=
          Finset.single_le_sum (fun j _ => hterm_nn i₀ j) (Finset.mem_univ j₀)
      _ ≤ ∑ i, ∑ j, w i * w j * ((s i - s j) ^ 2 + (r i - r j) ^ 2) :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j) (Finset.mem_univ i₀)
  have hlt_sq : (∑ i, w i * r i) ^ 2 < 1 - (∑ i, w i * s i) ^ 2 := by linarith
  have hlhs_nn : 0 ≤ ∑ i, w i * r i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sqrt_nonneg _)
  rw [← sqrt_sq hlhs_nn]
  exact sqrt_lt_sqrt (sq_nonneg _) hlt_sq

/-- Theorem 8(d) pointwise BEC survival bound (eq. (34)):
Given `Pr_{P_t}(U_1^t ∈ L_t | E) ≤ L / 2^{d_V}`, `B > 0 ⇒ P(U_1^t ∈ L_t | Y) ≥ 2^{-d_K}`,
and `d_V - d_K ≥ d_sub - d_W`, we obtain `Pr_P(B > 0 | E) ≤ L * 2^{-(d_sub - d_W)}`. -/
theorem pointwise_bec_survival {L : ℕ} {dV dK dSub dW : ℕ} {pSurv pHit : ℝ}
    (hpHit_ub : pHit ≤ (L : ℝ) / (2 : ℝ) ^ dV)
    (hpSurv_lb : pSurv / (2 : ℝ) ^ dK ≤ pHit)
    (hiso : (dSub : ℤ) - (dW : ℤ) ≤ (dV : ℤ) - (dK : ℤ)) :
    pSurv ≤ (L : ℝ) * (2 : ℝ) ^ (-((dSub : ℝ) - (dW : ℝ))) := by
  have h2K : (0 : ℝ) < (2 : ℝ) ^ dK := pow_pos (by norm_num) dK
  have h2V : (0 : ℝ) < (2 : ℝ) ^ dV := pow_pos (by norm_num) dV
  have h1 : pSurv ≤ (L : ℝ) * ((2 : ℝ) ^ dK / (2 : ℝ) ^ dV) := by
    have := (div_le_iff₀ h2K).mp (hpSurv_lb.trans hpHit_ub)
    linarith [show (L : ℝ) / (2 : ℝ) ^ dV * (2 : ℝ) ^ dK = (L : ℝ) * ((2 : ℝ) ^ dK / (2 : ℝ) ^ dV) by ring]
  have hpow : (2 : ℝ) ^ dK / (2 : ℝ) ^ dV = (2 : ℝ) ^ (-((dV : ℝ) - (dK : ℝ))) := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hexp : -((dV : ℝ) - (dK : ℝ)) ≤ -((dSub : ℝ) - (dW : ℝ)) := by
    have : (dSub : ℝ) - (dW : ℝ) ≤ (dV : ℝ) - (dK : ℝ) := by exact_mod_cast hiso
    linarith
  have hmono : (2 : ℝ) ^ (-((dV : ℝ) - (dK : ℝ))) ≤ (2 : ℝ) ^ (-((dSub : ℝ) - (dW : ℝ))) :=
    rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact h1.trans (by rw [hpow]; exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg L))

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.GexitBitwiseKL
