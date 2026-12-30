import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.MidpointUpperBound
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.HausdorffContinuity

/-!
# Theorem 1, Part 1: All-Auxiliary Short-Block Converse (`thm:unbounded-depth`)

Proves that for every `K ≥ 2`, every `k ∈ {1, ..., K}`, and every
`(R₁, R₂) ∈ hanKobayashiKLetterRegion k (rotatingZChannel K hK)`:
  `R₁ + R₂ ≤ capBits K`  and
  `R₁ ≤ (k / 4) * (1 + 1 / (10 * K)) * (capBits K - R₁ - R₂)`.
-/

open Set InfoTheory InfoTheory.Bridge InfoTheory.Problems.DmInterferenceChannelCapacity
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

private theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

/-! ### 1. Conditional mutual information as an expectation over the conditioning variable -/

/-- `I(A; B | C) = ∑ c, P_C(c) * I(A; B | C = c)` for any `P : ProbDist (α × β × γ)`. -/
theorem condMutualInfo_eq_sum_cond {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) (cond : γ → ProbDist (α × β))
    (hcond : ∀ c, (P.map (fun t => t.2.2)).pmf c ≠ 0 →
      ∀ a b, (cond c).pmf (a, b) = P.pmf (a, b, c) / (P.map (fun t => t.2.2)).pmf c) :
    condMutualInfo P = ∑ c : γ, (P.map (fun t => t.2.2)).pmf c * mutualInfo (cond c) := by
  classical
  let Pc : ProbDist γ := P.map (fun t => t.2.2)
  have hPc_eq (c : γ) : Pc.pmf c = ∑ a : α, ∑ b : β, P.pmf (a, b, c) := by
    simp only [Pc, ProbDist.map]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hc']
    · simp
  have hP_ac (a : α) (c : γ) : (P.map (fun t => (t.1, t.2.2))).pmf (a, c) = ∑ b : β, P.pmf (a, b, c) := by
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Prod.ext_iff, hc']
      · simp
    · intro a' _ ha'
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c' _ => by simp [Prod.ext_iff, ha']
    · simp
  have hP_bc (b : β) (c : γ) : (P.map (fun t => (t.2.1, t.2.2))).pmf (b, c) = ∑ a : α, P.pmf (a, b, c) := by
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Prod.ext_iff, hc']
      · simp
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun c' _ => by simp [Prod.ext_iff, hb']
    · simp
  -- Rewrite condMutualInfo P = H(A | C) + H(B | C) - H(A, B | C) using condEntropy_eq_sum_cond.
  have h1 : shannonEntropy (P.map (fun t => (t.1, t.2.2))) - shannonEntropy Pc =
      ∑ c : γ, Pc.pmf c * shannonEntropy (cond c).fst := by
    have hce := condEntropy_eq_sum_cond (P.map (fun t => (t.1, t.2.2))) (fun c => (cond c).fst) ?_
    · have hsnd : (P.map (fun t => (t.1, t.2.2))).snd = Pc := by
        apply probDist_ext; intro c
        change ∑ a, (P.map (fun t => (t.1, t.2.2))).pmf (a, c) = Pc.pmf c
        simp_rw [hP_ac, hPc_eq]
      unfold condEntropy at hce
      rw [hsnd] at hce
      exact hce
    · intro c hc a
      have hsnd : (P.map (fun t => (t.1, t.2.2))).snd.pmf c = Pc.pmf c := by
        change ∑ a', (P.map (fun t => (t.1, t.2.2))).pmf (a', c) = Pc.pmf c
        simp_rw [hP_ac, hPc_eq]
      rw [hsnd] at hc ⊢
      change ∑ b : β, (cond c).pmf (a, b) = (P.map (fun t => (t.1, t.2.2))).pmf (a, c) / Pc.pmf c
      simp_rw [hcond c hc a, ← Finset.sum_div, hP_ac]
      rfl
  have h2 : shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) - shannonEntropy Pc =
      ∑ c : γ, Pc.pmf c * shannonEntropy (cond c).snd := by
    have hce := condEntropy_eq_sum_cond (P.map (fun t => (t.2.1, t.2.2))) (fun c => (cond c).snd) ?_
    · have hsnd : (P.map (fun t => (t.2.1, t.2.2))).snd = Pc := by
        apply probDist_ext; intro c
        change ∑ b, (P.map (fun t => (t.2.1, t.2.2))).pmf (b, c) = Pc.pmf c
        simp_rw [hP_bc, hPc_eq]
        exact Finset.sum_comm
      unfold condEntropy at hce
      rw [hsnd] at hce
      exact hce
    · intro c hc b
      have hsnd : (P.map (fun t => (t.2.1, t.2.2))).snd.pmf c = Pc.pmf c := by
        change ∑ b', (P.map (fun t => (t.2.1, t.2.2))).pmf (b', c) = Pc.pmf c
        simp_rw [hP_bc, hPc_eq]; exact Finset.sum_comm
      rw [hsnd] at hc ⊢
      change ∑ a : α, (cond c).pmf (a, b) = (P.map (fun t => (t.2.1, t.2.2))).pmf (b, c) / Pc.pmf c
      simp_rw [fun a => hcond c hc a b, ← Finset.sum_div, hP_bc]
      rfl
  have h3 : shannonEntropy P - shannonEntropy Pc =
      ∑ c : γ, Pc.pmf c * shannonEntropy (cond c) := by
    let P' : ProbDist ((α × β) × γ) := P.map (fun t => ((t.1, t.2.1), t.2.2))
    have hsh : shannonEntropy P' = shannonEntropy P := by
      refine shannonEntropy_map_injective P ?_
      intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
    have hP'_pmf (a : α) (b : β) (c : γ) : P'.pmf ((a, b), c) = P.pmf (a, b, c) := by
      simp only [P', ProbDist.map]
      rw [Finset.sum_eq_single (a, b, c)]
      · simp
      · intro ⟨a', b', c'⟩ _ hne
        have : ¬ ((a', b'), c') = ((a, b), c) := by
          intro heq; apply hne
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1.1 (Prod.ext heq.1.2 heq.2)
        simp [this]
      · simp
    have hsnd : P'.snd = Pc := by
      apply probDist_ext; intro c
      change ∑ ab : α × β, P'.pmf (ab, c) = Pc.pmf c
      rw [Fintype.sum_prod_type]
      simp_rw [hP'_pmf, hPc_eq]
    have hce := condEntropy_eq_sum_cond P' cond ?_
    · unfold condEntropy at hce
      rw [hsh, hsnd] at hce
      exact hce
    · intro c hc ⟨a, b⟩
      rw [hsnd] at hc ⊢
      rw [hP'_pmf]
      exact hcond c hc a b
  unfold condMutualInfo mutualInfo
  dsimp only
  calc shannonEntropy (P.map (fun t => (t.1, t.2.2))) +
        shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) -
        shannonEntropy P - shannonEntropy Pc
      = (shannonEntropy (P.map (fun t => (t.1, t.2.2))) - shannonEntropy Pc) +
        (shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) - shannonEntropy Pc) -
        (shannonEntropy P - shannonEntropy Pc) := by ring
    _ = (∑ c, Pc.pmf c * shannonEntropy (cond c).fst) +
        (∑ c, Pc.pmf c * shannonEntropy (cond c).snd) -
        (∑ c, Pc.pmf c * shannonEntropy (cond c)) := by rw [h1, h2, h3]
    _ = ∑ c, Pc.pmf c * (shannonEntropy (cond c).fst + shannonEntropy (cond c).snd -
          shannonEntropy (cond c)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring

/-- `k * log₂ 4 - H(μ) = D(μ ‖ u^{⊗ k})` for any `μ : ProbDist (Fin k → AxisSym)`. -/
theorem log2_four_pow_sub_entropy_eq_kl (k : ℕ) (μ : ProbDist (Fin k → AxisSym)) :
    (k : ℝ) * log2 4 - shannonEntropy μ = klDivergence μ (unifEPow k) := by
  have hunif : ∀ y : Fin k → AxisSym, (unifEPow k).pmf y = (1 / 4 : ℝ) ^ k := fun y => by
    simp [unifEPow, unifE_pmf]
  unfold shannonEntropy klDivergence
  have h1 : (k : ℝ) * log2 4 = ∑ y : Fin k → AxisSym, μ.pmf y * ((k : ℝ) * log2 4) := by
    rw [← Finset.sum_mul, μ.sum_one, one_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : μ.pmf y ≤ 0
  · have hy0 : μ.pmf y = 0 := le_antisymm hy (μ.nonneg y)
    simp [hy, hy0, negPLogP]
  · have hy_pos : 0 < μ.pmf y := lt_of_not_ge hy
    rw [ite_eq_right hy, hunif y]
    unfold negPLogP log2
    rw [ite_eq_right hy]
    have h4 : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    rw [Real.log_div hy_pos.ne' h4.ne', Real.log_pow, Real.log_div one_ne_zero (by norm_num),
      Real.log_one, zero_sub]
    ring

/-! ### 2. Elementary Bernoulli prefactor bound -/

/-- For `K ≥ 2`, `1 ≤ k ≤ K`, and `d = 1 / (100 K²)`,
    `(1 + 2d)^{k-1} / (1 - d)^k ≤ 1 + 1 / (10 K)`. -/
theorem bernoulli_prefactor_le {K k : ℕ} (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (1 + 2 * paramD K) ^ (k - 1) / (1 - paramD K) ^ k ≤ 1 + 1 / (10 * (K : ℝ)) := by
  let d := paramD K
  have hd_pos : 0 < d := paramD_pos hK
  have hd_le : d ≤ 1 / 400 := paramD_le hK
  have h1md_pos : 0 < 1 - d := by linarith
  have h1m2d_pos : 0 < 1 - 2 * d := by linarith
  have h1p2d_pos : 0 < 1 + 2 * d := by linarith
  -- (1 - d)^k ≥ 1 - k * d and (1 - 2d)^{k-1} ≥ 1 - 2(k-1)d by Bernoulli.
  have hB1 : 1 - (k : ℝ) * d ≤ (1 - d) ^ k := by
    have h := one_add_mul_le_pow (a := -d) (by linarith) k
    have heq : (1 + -d) ^ k = (1 - d) ^ k := by ring
    linarith
  have hB2 : 1 - 2 * ((k - 1 : ℕ) : ℝ) * d ≤ (1 - 2 * d) ^ (k - 1) := by
    have h := one_add_mul_le_pow (a := -(2 * d)) (by linarith) (k - 1)
    have heq : (1 + -(2 * d)) ^ (k - 1) = (1 - 2 * d) ^ (k - 1) := by ring
    linarith
  -- (1 + 2d)^{-1} ≥ 1 - 2d.
  have hinv : 1 - 2 * d ≤ (1 + 2 * d)⁻¹ := by
    have h1 : (1 - 2 * d) * (1 + 2 * d) ≤ 1 := by nlinarith [sq_nonneg d]
    have h2 : 1 - 2 * d ≤ 1 / (1 + 2 * d) := (le_div_iff₀ h1p2d_pos).mpr h1
    rwa [one_div] at h2
  have hpow_inv : (1 - 2 * d) ^ (k - 1) ≤ ((1 + 2 * d) ^ (k - 1))⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ h1m2d_pos.le hinv (k - 1)
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk1
  have h3Kd : 3 * (K : ℝ) * d = 3 / (100 * (K : ℝ)) := by
    dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]
  have hprod_ge : 1 - 3 / (100 * (K : ℝ)) ≤ (1 - d) ^ k / (1 + 2 * d) ^ (k - 1) := by
    have h1 : 1 - (k : ℝ) * d ≥ 0 := by
      have : (k : ℝ) * d ≤ (K : ℝ) * d := mul_le_mul_of_nonneg_right hk' hd_pos.le
      have : (K : ℝ) * d = 1 / (100 * (K : ℝ)) := by dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]
      have : 1 / (100 * (K : ℝ)) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h2 : 1 - 2 * ((k - 1 : ℕ) : ℝ) * d ≥ 0 := by
      rw [hkm1]
      have : ((k : ℝ) - 1) * d ≤ (K : ℝ) * d := mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
      have : (K : ℝ) * d = 1 / (100 * (K : ℝ)) := by dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]
      have : 1 / (100 * (K : ℝ)) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hmul : (1 - (k : ℝ) * d) * (1 - 2 * ((k - 1 : ℕ) : ℝ) * d) ≤
        (1 - d) ^ k * ((1 + 2 * d) ^ (k - 1))⁻¹ :=
      mul_le_mul hB1 (hB2.trans hpow_inv) h2 (pow_nonneg h1md_pos.le k)
    conv_rhs => rw [div_eq_mul_inv]
    refine le_trans ?_ hmul
    rw [hkm1]
    have h3 : (3 * (k : ℝ) - 2) * d ≤ 3 * (K : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
    have h4 : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) - 1) * d ^ 2 := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : 0 ≤ (k : ℝ) - 1 := by linarith
      positivity
    nlinarith [h3Kd]
  have h1m3 : 0 < 1 - 3 / (100 * (K : ℝ)) := by
    have : 3 / (100 * (K : ℝ)) ≤ 3 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hratio_pos : 0 < (1 - d) ^ k / (1 + 2 * d) ^ (k - 1) := div_pos (pow_pos h1md_pos k) (pow_pos h1p2d_pos _)
  have h1p10 : 1 ≤ (1 - 3 / (100 * (K : ℝ))) * (1 + 1 / (10 * (K : ℝ))) := by
    have hK_ne : (K : ℝ) ≠ 0 := by linarith
    have heq : (1 - 3 / (100 * (K : ℝ))) * (1 + 1 / (10 * (K : ℝ))) =
        1 + (70 * (K : ℝ) - 3) / (1000 * (K : ℝ) ^ 2) := by
      field_simp [hK_ne]; ring
    rw [heq]
    have : 0 ≤ (70 * (K : ℝ) - 3) / (1000 * (K : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hinv_le : (1 + 2 * d) ^ (k - 1) / (1 - d) ^ k =
      ((1 - d) ^ k / (1 + 2 * d) ^ (k - 1))⁻¹ := by
    rw [inv_div]
  rw [hinv_le]
  calc ((1 - d) ^ k / (1 + 2 * d) ^ (k - 1))⁻¹
      ≤ (1 - 3 / (100 * (K : ℝ)))⁻¹ := inv_anti₀ h1m3 hprod_ge
    _ ≤ 1 + 1 / (10 * (K : ℝ)) := by
        rw [inv_le_iff_one_le_mul₀' h1m3]
        exact h1p10

/-! ### 3. Theorem 1, Part 1 (All-Auxiliary Short-Block Converse) -/

/-- Unnormalized `k`-letter HK converse on `(W^{(K)})^{⊗ k}`. -/
theorem hanKobayashiRegion_rotatingZ_converse {K k : ℕ} (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {r : ℝ × ℝ} (hr : r ∈ hanKobayashiRegion (icPower (rotatingZChannel K hK) k)) :
    r.1 + r.2 ≤ (k : ℝ) * capBits K ∧
    r.1 ≤ ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) * ((k : ℝ) * capBits K - r.1 - r.2) := by
  classical
  obtain ⟨hr1, hr2, kQ, kU₁, kU₂, Pq, P₁, P₂, h7⟩ := hr
  obtain ⟨ha1_le, _, hb1c2_le, _, _, _, _⟩ := h7
  let W := rotatingZChannel K hK
  let J : ProbDist (Fin kQ × (Fin kU₁ × (Fin k → Bool)) × (Fin kU₂ × (Fin k → AxisSym)) ×
      ((Fin k → AxisSym) × (Fin k → Option AxisSym))) :=
    { pmf := fun t => Pq.pmf t.1 * (P₁ t.1).pmf t.2.1 * (P₂ t.1).pmf t.2.2.1 *
        (icPower W k).trans (t.2.1.2, t.2.2.1.2) t.2.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg (Pq.nonneg _)
        ((P₁ _).nonneg _)) ((P₂ _).nonneg _)) ((icPower W k).nonneg _ _)
      sum_one := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        have hW : ∀ x₁ x₂, ∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
            (icPower W k).trans (x₁, x₂) (y₁, y₂) = 1 :=
          fun x₁ x₂ => by rw [← Fintype.sum_prod_type]; exact (icPower W k).sum_one (x₁, x₂)
        simp_rw [← Finset.mul_sum, hW, mul_one]
        have h2 : ∀ q, ∑ u₂ : Fin kU₂, ∑ x₂ : Fin k → AxisSym, (P₂ q).pmf (u₂, x₂) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₂ q).sum_one
        simp_rw [← Finset.mul_sum, h2, mul_one]
        have h1 : ∀ q, ∑ u₁ : Fin kU₁, ∑ x₁ : Fin k → Bool, (P₁ q).pmf (u₁, x₁) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₁ q).sum_one
        simp_rw [← Finset.mul_sum, h1, mul_one, Pq.sum_one] }
  -- Notice (icPower W k).trans (t, s) (y, z) = (channelAPow K hK k t).trans s y * (channelBPow K hK k).trans s z.
  have hW_factor (t : Fin k → Bool) (s y : Fin k → AxisSym) (z : Fin k → Option AxisSym) :
      (icPower W k).trans (t, s) (y, z) =
        (channelAPow K hK k t).trans s y * (channelBPow K hK k).trans s z := by
    simp only [icPower, W, rotatingZChannel, channelAPow, channelBPow, Finset.prod_mul_distrib]
  -- Define marginal weight P_QU2(u₂, q) = Pq(q) * (P₂ q).fst(u₂),
  -- conditional law PT_q = (P₁ q).snd, and conditional law PS_{u₂, q} of S^k given (U₂ = u₂, Q = q).
  let P_QU2 : ProbDist (Fin kU₂ × Fin kQ) :=
    { pmf := fun uq => Pq.pmf uq.2 * (P₂ uq.2).fst.pmf uq.1
      nonneg := fun uq => mul_nonneg (Pq.nonneg _) ((P₂ _).fst.nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type_right]
        simp_rw [← Finset.mul_sum, (P₂ _).fst.sum_one, mul_one, Pq.sum_one] }
  let PT (q : Fin kQ) : ProbDist (Fin k → Bool) := (P₁ q).snd
  let PS (uq : Fin kU₂ × Fin kQ) : ProbDist (Fin k → AxisSym) :=
    if h : (P₂ uq.2).fst.pmf uq.1 = 0 then unifEPow k
    else
      { pmf := fun s => (P₂ uq.2).pmf (uq.1, s) / (P₂ uq.2).fst.pmf uq.1
        nonneg := fun s => div_nonneg ((P₂ _).nonneg _) ((P₂ _).fst.nonneg _)
        sum_one := by rw [← Finset.sum_div]; exact div_self h }
  -- Key identity 1: a1 = I(T^k; Y^k | U₂, Q) = ∑_{u₂, q} P_QU2(u₂, q) * I(jointTY (PT q) (PS (u₂, q))).
  have ha1_eq : condMutualInfo (J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))) =
      ∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq * mutualInfo (jointTY K hK k (PT uq.2) (PS uq)) := by
    let P_a1 := J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))
    have hP_a1_pmf (t : Fin k → Bool) (y : Fin k → AxisSym) (uq : Fin kU₂ × Fin kQ) :
        P_a1.pmf (t, y, uq) =
          P_QU2.pmf uq * (jointTY K hK k (PT uq.2) (PS uq)).pmf (t, y) := by
      simp only [P_a1, ProbDist.map, J]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single uq.2]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        -- Fix u₁ summed out, x₁ = t, u₂ = uq.1, x₂ = s, y₁ = y, y₂ = z summed out.
        have hstep :
            (∑ u₁ : Fin kU₁, ∑ x₁ : Fin k → Bool, ∑ u₂ : Fin kU₂, ∑ s : Fin k → AxisSym,
              ∑ y₁ : Fin k → AxisSym, ∑ z : Fin k → Option AxisSym,
                if (x₁, y₁, u₂, uq.2) = (t, y, uq) then
                  Pq.pmf uq.2 * (P₁ uq.2).pmf (u₁, x₁) * (P₂ uq.2).pmf (u₂, s) *
                    (icPower W k).trans (x₁, s) (y₁, z)
                else 0) =
            ∑ u₁ : Fin kU₁, ∑ s : Fin k → AxisSym, ∑ z : Fin k → Option AxisSym,
              Pq.pmf uq.2 * (P₁ uq.2).pmf (u₁, t) * (P₂ uq.2).pmf (uq.1, s) *
                (icPower W k).trans (t, s) (y, z) := by
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_eq_single t]
          · rw [Finset.sum_eq_single uq.1]
            · refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_eq_single y]
              · refine Finset.sum_congr rfl fun z _ => by simp
              · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun z _ => by simp [Prod.ext_iff, hy₁]
              · simp
            · intro u₂ _ hu₂
              exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun y₁ _ =>
                Finset.sum_eq_zero fun z _ => by simp [Prod.ext_iff, hu₂]
            · simp
          · intro x₁ _ hx₁
            exact Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun s _ =>
              Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun z _ => by simp [Prod.ext_iff, hx₁]
          · simp
        rw [hstep]
        simp_rw [hW_factor]
        have hsumz (u₁ : Fin kU₁) (s : Fin k → AxisSym) :
            (∑ z : Fin k → Option AxisSym,
              Pq.pmf uq.2 * (P₁ uq.2).pmf (u₁, t) * (P₂ uq.2).pmf (uq.1, s) *
                ((channelAPow K hK k t).trans s y * (channelBPow K hK k).trans s z)) =
            Pq.pmf uq.2 * (P₁ uq.2).pmf (u₁, t) * (P₂ uq.2).pmf (uq.1, s) *
              (channelAPow K hK k t).trans s y := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum, (channelBPow K hK k).sum_one, mul_one]
        simp_rw [hsumz]
        by_cases h2 : (P₂ uq.2).fst.pmf uq.1 = 0
        · have hzero : ∀ s, (P₂ uq.2).pmf (uq.1, s) = 0 := fun s => by
            have hle : (P₂ uq.2).pmf (uq.1, s) ≤ (P₂ uq.2).fst.pmf uq.1 :=
              Finset.single_le_sum (fun s' _ => (P₂ uq.2).nonneg (uq.1, s')) (Finset.mem_univ s)
            linarith [(P₂ uq.2).nonneg (uq.1, s)]
          simp [P_QU2, h2, hzero]
        · dsimp only [P_QU2, jointTY, PT, PS, pushAPow, DMC.joint, ProbDist.snd]
          rw [dite_eq_right h2]
          have hfactor :
              (∑ u₁ : Fin kU₁, ∑ s : Fin k → AxisSym,
                Pq.pmf uq.2 * (P₁ uq.2).pmf (u₁, t) * (P₂ uq.2).pmf (uq.1, s) *
                  (channelAPow K hK k t).trans s y) =
              Pq.pmf uq.2 * (∑ u₁ : Fin kU₁, (P₁ uq.2).pmf (u₁, t)) *
                (∑ s : Fin k → AxisSym, (P₂ uq.2).pmf (uq.1, s) * (channelAPow K hK k t).trans s y) := by
            have h1 : Pq.pmf uq.2 * (∑ u₁ : Fin kU₁, (P₁ uq.2).pmf (u₁, t)) =
                ∑ u₁ : Fin kU₁, Pq.pmf uq.2 * (P₁ uq.2).pmf (u₁, t) := Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
          rw [hfactor]
          have hps : (P₂ uq.2).fst.pmf uq.1 *
              (∑ s : Fin k → AxisSym, (P₂ uq.2).pmf (uq.1, s) / (P₂ uq.2).fst.pmf uq.1 *
                (channelAPow K hK k t).trans s y) =
              ∑ s : Fin k → AxisSym, (P₂ uq.2).pmf (uq.1, s) * (channelAPow K hK k t).trans s y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by field_simp [h2]
          calc Pq.pmf uq.2 * (∑ u₁, (P₁ uq.2).pmf (u₁, t)) *
                (∑ s, (P₂ uq.2).pmf (uq.1, s) * (channelAPow K hK k t).trans s y)
              = Pq.pmf uq.2 * (∑ u₁, (P₁ uq.2).pmf (u₁, t)) *
                ((P₂ uq.2).fst.pmf uq.1 *
                  ∑ s, (P₂ uq.2).pmf (uq.1, s) / (P₂ uq.2).fst.pmf uq.1 *
                    (channelAPow K hK k t).trans s y) := by rw [hps]
            _ = _ := by ring
      · intro q' _ hq'
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hq']
      · simp
    have hmarg : P_a1.map (fun t => t.2.2) = P_QU2 := by
      apply probDist_ext; intro uq
      have h1' : (P_a1.map (fun t => t.2.2)).pmf uq = ∑ t, ∑ y, P_a1.pmf (t, y, uq) := by
        simp only [ProbDist.map]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single uq]
        · simp
        · intro uq' _ huq'; simp [huq']
        · simp
      rw [h1']
      simp_rw [hP_a1_pmf, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, (jointTY K hK k (PT uq.2) (PS uq)).sum_one, mul_one]
    rw [condMutualInfo_eq_sum_cond P_a1 (fun uq => jointTY K hK k (PT uq.2) (PS uq))]
    · rw [hmarg]
    · intro uq huq t y
      rw [hmarg] at huq ⊢
      rw [hP_a1_pmf, mul_div_cancel_left₀ _ huq]
  -- Key identity 2: c2 = I(S^k; Z^k | U₁, U₂, Q) = k * capBits K - ∑_{u₂, q} P_QU2(u₂, q) * D_B(PS(u₂, q)).
  have hc2_eq : condMutualInfo (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))) =
      (k : ℝ) * capBits K -
        ∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq * klDivergence (pushBPow K hK k (PS uq)) (refVPow k) := by
    let P_c2 := J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))
    let P_U1U2Q : ProbDist (Fin kU₁ × Fin kU₂ × Fin kQ) :=
      { pmf := fun c => Pq.pmf c.2.2 * (P₁ c.2.2).fst.pmf c.1 * (P₂ c.2.2).fst.pmf c.2.1
        nonneg := fun c => mul_nonneg (mul_nonneg (Pq.nonneg _) ((P₁ _).fst.nonneg _)) ((P₂ _).fst.nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
          have h1 (q : Fin kQ) (u₂ : Fin kU₂) :
              ∑ u₁ : Fin kU₁, Pq.pmf q * (P₁ q).fst.pmf u₁ * (P₂ q).fst.pmf u₂ =
                Pq.pmf q * (P₂ q).fst.pmf u₂ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, (P₁ q).fst.sum_one, mul_one]
          simp_rw [h1, ← Finset.mul_sum, (P₂ _).fst.sum_one, mul_one, Pq.sum_one] }
    have hP_c2_pmf (s : Fin k → AxisSym) (z : Fin k → Option AxisSym)
        (c : Fin kU₁ × Fin kU₂ × Fin kQ) :
        P_c2.pmf (s, z, c) =
          P_U1U2Q.pmf c * ((channelBPow K hK k).joint (PS (c.2.1, c.2.2))).pmf (s, z) := by
      simp only [P_c2, ProbDist.map, J]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c.2.2]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hstep :
            (∑ u₁ : Fin kU₁, ∑ x₁ : Fin k → Bool, ∑ u₂ : Fin kU₂, ∑ x₂ : Fin k → AxisSym,
              ∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
                if (x₂, y₂, u₁, u₂, c.2.2) = (s, z, c) then
                  Pq.pmf c.2.2 * (P₁ c.2.2).pmf (u₁, x₁) * (P₂ c.2.2).pmf (u₂, x₂) *
                    (icPower W k).trans (x₁, x₂) (y₁, y₂)
                else 0) =
            ∑ x₁ : Fin k → Bool, ∑ y₁ : Fin k → AxisSym,
              Pq.pmf c.2.2 * (P₁ c.2.2).pmf (c.1, x₁) * (P₂ c.2.2).pmf (c.2.1, s) *
                (icPower W k).trans (x₁, s) (y₁, z) := by
          rw [Finset.sum_eq_single c.1]
          · refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single c.2.1]
            · rw [Finset.sum_eq_single s]
              · refine Finset.sum_congr rfl fun y₁ _ => ?_
                rw [Finset.sum_eq_single z]
                · simp
                · intro y₂ _ hy₂; simp [Prod.ext_iff, hy₂]
                · simp
              · intro x₂ _ hx₂
                exact Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hx₂]
              · simp
            · intro u₂ _ hu₂
              exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₁ _ =>
                Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hu₂]
            · simp
          · intro u₁ _ hu₁
            exact Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun u₂ _ =>
              Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₁ _ =>
                Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hu₁]
          · simp
        rw [hstep]
        simp_rw [hW_factor]
        have hsumy (x₁ : Fin k → Bool) :
            (∑ y₁ : Fin k → AxisSym,
              Pq.pmf c.2.2 * (P₁ c.2.2).pmf (c.1, x₁) * (P₂ c.2.2).pmf (c.2.1, s) *
                ((channelAPow K hK k x₁).trans s y₁ * (channelBPow K hK k).trans s z)) =
            Pq.pmf c.2.2 * (P₁ c.2.2).pmf (c.1, x₁) * (P₂ c.2.2).pmf (c.2.1, s) *
              (channelBPow K hK k).trans s z := by
          have hre (y₁ : Fin k → AxisSym) :
              Pq.pmf c.2.2 * (P₁ c.2.2).pmf (c.1, x₁) * (P₂ c.2.2).pmf (c.2.1, s) *
                ((channelAPow K hK k x₁).trans s y₁ * (channelBPow K hK k).trans s z) =
              (Pq.pmf c.2.2 * (P₁ c.2.2).pmf (c.1, x₁) * (P₂ c.2.2).pmf (c.2.1, s) *
                (channelBPow K hK k).trans s z) * (channelAPow K hK k x₁).trans s y₁ := by ring
          simp_rw [hre, ← Finset.mul_sum, (channelAPow K hK k x₁).sum_one, mul_one]
        simp_rw [hsumy]
        have hsumx :
            (∑ x₁ : Fin k → Bool, Pq.pmf c.2.2 * (P₁ c.2.2).pmf (c.1, x₁) *
              (P₂ c.2.2).pmf (c.2.1, s) * (channelBPow K hK k).trans s z) =
            Pq.pmf c.2.2 * (P₁ c.2.2).fst.pmf c.1 * (P₂ c.2.2).pmf (c.2.1, s) *
              (channelBPow K hK k).trans s z := by
          change _ = Pq.pmf c.2.2 * (∑ x₁, (P₁ c.2.2).pmf (c.1, x₁)) *
            (P₂ c.2.2).pmf (c.2.1, s) * (channelBPow K hK k).trans s z
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        rw [hsumx]
        by_cases h2 : (P₂ c.2.2).fst.pmf c.2.1 = 0
        · have hzero : (P₂ c.2.2).pmf (c.2.1, s) = 0 := by
            have hle : (P₂ c.2.2).pmf (c.2.1, s) ≤ (P₂ c.2.2).fst.pmf c.2.1 :=
              Finset.single_le_sum (fun s' _ => (P₂ c.2.2).nonneg (c.2.1, s')) (Finset.mem_univ s)
            linarith [(P₂ c.2.2).nonneg (c.2.1, s)]
          simp [P_U1U2Q, h2, hzero]
        · dsimp only [P_U1U2Q, DMC.joint, PS]
          rw [dite_eq_right h2]
          field_simp [h2]
      · intro q' _ hq'
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hq']
      · simp
    have hmarg : P_c2.map (fun t => t.2.2) = P_U1U2Q := by
      apply probDist_ext; intro c
      have h1' : (P_c2.map (fun t => t.2.2)).pmf c = ∑ s, ∑ z, P_c2.pmf (s, z, c) := by
        simp only [ProbDist.map]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · simp
      rw [h1']
      simp_rw [hP_c2_pmf, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, ((channelBPow K hK k).joint (PS (c.2.1, c.2.2))).sum_one, mul_one]
    rw [condMutualInfo_eq_sum_cond P_c2 (fun c => (channelBPow K hK k).joint (PS (c.2.1, c.2.2)))]
    · rw [hmarg]
      simp_rw [mi_B_eq hK k]
      -- Sum out u₁ from P_U1U2Q to get P_QU2.
      rw [Fintype.sum_prod_type_right]
      have hsumu1 (uq : Fin kU₂ × Fin kQ) :
          ∑ u₁ : Fin kU₁, P_U1U2Q.pmf (u₁, uq) *
            ((k : ℝ) * capBits K - klDivergence (pushBPow K hK k (PS uq)) (refVPow k)) =
          P_QU2.pmf uq *
            ((k : ℝ) * capBits K - klDivergence (pushBPow K hK k (PS uq)) (refVPow k)) := by
        rw [← Finset.sum_mul]
        congr 1
        dsimp only [P_U1U2Q, P_QU2]
        rw [← Finset.sum_mul, ← Finset.mul_sum, (P₁ uq.2).fst.sum_one, mul_one]
      simp_rw [hsumu1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P_QU2.sum_one, one_mul]
    · intro c hc s z
      rw [hmarg] at hc ⊢
      rw [hP_c2_pmf, mul_div_cancel_left₀ _ hc]
  -- Key inequality 3: b1 = I(T^k, U₂; Y^k | Q) ≤ ∑_{u₂, q} P_QU2(u₂, q) * ∑_t PT(q)(t) * D_t(PS(u₂, q)).
  have hb1_le : condMutualInfo (J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1))) ≤
      ∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq *
        ∑ t : Fin k → Bool, (PT uq.2).pmf t * klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k) := by
    let P_b1 := J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1))
    rw [condMutualInfo_eq_sub_condEntropy]
    -- H(Y^k | Q) ≤ H(Y^k) ≤ k * log₂ 4.
    have hH1 : condEntropy (P_b1.map (fun t => (t.2.1, t.2.2))) ≤ (k : ℝ) * log2 4 := by
      have h1 := condEntropy_le_shannonEntropy (P_b1.map (fun t => (t.2.1, t.2.2)))
      have h2 := shannonEntropy_le_log2_card (P_b1.map (fun t => (t.2.1, t.2.2))).fst
      have hcard : log2 (Fintype.card (Fin k → AxisSym) : ℝ) = (k : ℝ) * log2 4 := by
        rw [Fintype.card_fun, Fintype.card_fin]
        have h4 : Fintype.card AxisSym = 4 := by decide
        rw [h4]; unfold log2; push_cast; rw [Real.log_pow]; ring
      linarith
    -- H(Y^k | T^k, U₂, Q) = ∑_{u₂, q} P_QU2(u₂, q) * ∑_t PT(q)(t) * H(pushAPow t (PS(u₂, q))).
    let P_cond := P_b1.map (fun t => (t.2.1, (t.1, t.2.2)))
    let P_TU2Q : ProbDist (((Fin k → Bool) × Fin kU₂) × Fin kQ) :=
      { pmf := fun c => P_QU2.pmf (c.1.2, c.2) * (PT c.2).pmf c.1.1
        nonneg := fun c => mul_nonneg (P_QU2.nonneg _) ((PT _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type_right]
          have hq (q : Fin kQ) : ∑ tu : (Fin k → Bool) × Fin kU₂,
              P_QU2.pmf (tu.2, q) * (PT q).pmf tu.1 = Pq.pmf q := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, (PT q).sum_one, mul_one]
            dsimp only [P_QU2]
            rw [← Finset.mul_sum, (P₂ q).fst.sum_one, mul_one]
          simp_rw [hq, Pq.sum_one] }
    have hP_cond_pmf (y : Fin k → AxisSym) (c : ((Fin k → Bool) × Fin kU₂) × Fin kQ) :
        P_cond.pmf (y, c) = P_TU2Q.pmf c * (pushAPow K hK k c.1.1 (PS (c.1.2, c.2))).pmf y := by
      simp only [P_cond, P_b1, map_comp_eq, Function.comp_def, ProbDist.map, J]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c.2]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hstep :
            (∑ u₁ : Fin kU₁, ∑ x₁ : Fin k → Bool, ∑ u₂ : Fin kU₂, ∑ s : Fin k → AxisSym,
              ∑ y₁ : Fin k → AxisSym, ∑ z : Fin k → Option AxisSym,
                if (y₁, (x₁, u₂), c.2) = (y, c) then
                  Pq.pmf c.2 * (P₁ c.2).pmf (u₁, x₁) * (P₂ c.2).pmf (u₂, s) *
                    (icPower W k).trans (x₁, s) (y₁, z)
                else 0) =
            ∑ u₁ : Fin kU₁, ∑ s : Fin k → AxisSym, ∑ z : Fin k → Option AxisSym,
              Pq.pmf c.2 * (P₁ c.2).pmf (u₁, c.1.1) * (P₂ c.2).pmf (c.1.2, s) *
                (icPower W k).trans (c.1.1, s) (y, z) := by
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_eq_single c.1.1]
          · rw [Finset.sum_eq_single c.1.2]
            · refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_eq_single y]
              · refine Finset.sum_congr rfl fun z _ => by simp
              · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun z _ => by simp [Prod.ext_iff, hy₁]
              · simp
            · intro u₂ _ hu₂
              exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun y₁ _ =>
                Finset.sum_eq_zero fun z _ => by simp [Prod.ext_iff, hu₂]
            · simp
          · intro x₁ _ hx₁
            exact Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun s _ =>
              Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun z _ => by simp [Prod.ext_iff, hx₁]
          · simp
        rw [hstep]
        simp_rw [hW_factor]
        have hsumz (u₁ : Fin kU₁) (s : Fin k → AxisSym) :
            (∑ z : Fin k → Option AxisSym,
              Pq.pmf c.2 * (P₁ c.2).pmf (u₁, c.1.1) * (P₂ c.2).pmf (c.1.2, s) *
                ((channelAPow K hK k c.1.1).trans s y * (channelBPow K hK k).trans s z)) =
            Pq.pmf c.2 * (P₁ c.2).pmf (u₁, c.1.1) * (P₂ c.2).pmf (c.1.2, s) *
              (channelAPow K hK k c.1.1).trans s y := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum, (channelBPow K hK k).sum_one, mul_one]
        simp_rw [hsumz]
        by_cases h2 : (P₂ c.2).fst.pmf c.1.2 = 0
        · have hzero : ∀ s, (P₂ c.2).pmf (c.1.2, s) = 0 := fun s => by
            have hle : (P₂ c.2).pmf (c.1.2, s) ≤ (P₂ c.2).fst.pmf c.1.2 :=
              Finset.single_le_sum (fun s' _ => (P₂ c.2).nonneg (c.1.2, s')) (Finset.mem_univ s)
            linarith [(P₂ c.2).nonneg (c.1.2, s)]
          simp [P_TU2Q, P_QU2, h2, hzero]
        · dsimp only [P_TU2Q, P_QU2, PT, PS, pushAPow, DMC.joint, ProbDist.snd]
          rw [dite_eq_right h2]
          have hfactor :
              (∑ u₁ : Fin kU₁, ∑ s : Fin k → AxisSym,
                Pq.pmf c.2 * (P₁ c.2).pmf (u₁, c.1.1) * (P₂ c.2).pmf (c.1.2, s) *
                  (channelAPow K hK k c.1.1).trans s y) =
              Pq.pmf c.2 * (∑ u₁, (P₁ c.2).pmf (u₁, c.1.1)) *
                (∑ s, (P₂ c.2).pmf (c.1.2, s) * (channelAPow K hK k c.1.1).trans s y) := by
            have h1 : Pq.pmf c.2 * (∑ u₁ : Fin kU₁, (P₁ c.2).pmf (u₁, c.1.1)) =
                ∑ u₁ : Fin kU₁, Pq.pmf c.2 * (P₁ c.2).pmf (u₁, c.1.1) := Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
          rw [hfactor]
          have hps : (P₂ c.2).fst.pmf c.1.2 *
              (∑ s : Fin k → AxisSym, (P₂ c.2).pmf (c.1.2, s) / (P₂ c.2).fst.pmf c.1.2 *
                (channelAPow K hK k c.1.1).trans s y) =
              ∑ s : Fin k → AxisSym, (P₂ c.2).pmf (c.1.2, s) * (channelAPow K hK k c.1.1).trans s y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by field_simp [h2]
          calc Pq.pmf c.2 * (∑ u₁, (P₁ c.2).pmf (u₁, c.1.1)) *
                (∑ s, (P₂ c.2).pmf (c.1.2, s) * (channelAPow K hK k c.1.1).trans s y)
              = Pq.pmf c.2 * (∑ u₁, (P₁ c.2).pmf (u₁, c.1.1)) *
                ((P₂ c.2).fst.pmf c.1.2 *
                  ∑ s, (P₂ c.2).pmf (c.1.2, s) / (P₂ c.2).fst.pmf c.1.2 *
                    (channelAPow K hK k c.1.1).trans s y) := by rw [hps]
            _ = _ := by ring
      · intro q' _ hq'
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hq']
      · simp
    have hP_cond_snd : P_cond.snd = P_TU2Q := by
      apply probDist_ext; intro c
      change ∑ y, P_cond.pmf (y, c) = P_TU2Q.pmf c
      simp_rw [hP_cond_pmf, ← Finset.mul_sum, (pushAPow K hK k c.1.1 (PS (c.1.2, c.2))).sum_one, mul_one]
    have hH2 : condEntropy P_cond =
        ∑ c : ((Fin k → Bool) × Fin kU₂) × Fin kQ,
          P_TU2Q.pmf c * shannonEntropy (pushAPow K hK k c.1.1 (PS (c.1.2, c.2))) := by
      rw [condEntropy_eq_sum_cond P_cond (fun c => pushAPow K hK k c.1.1 (PS (c.1.2, c.2)))]
      · rw [hP_cond_snd]
      · intro c hc y
        rw [hP_cond_snd] at hc ⊢
        rw [hP_cond_pmf, mul_div_cancel_left₀ _ hc]
    have hkl_sum :
        (k : ℝ) * log2 4 - condEntropy P_cond =
        ∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq *
          ∑ t : Fin k → Bool, (PT uq.2).pmf t * klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k) := by
      rw [hH2]
      have hconst : (k : ℝ) * log2 4 = ∑ c : ((Fin k → Bool) × Fin kU₂) × Fin kQ,
          P_TU2Q.pmf c * ((k : ℝ) * log2 4) := by
        rw [← Finset.sum_mul, P_TU2Q.sum_one, one_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      have hterm (c : ((Fin k → Bool) × Fin kU₂) × Fin kQ) :
          P_TU2Q.pmf c * ((k : ℝ) * log2 4) -
            P_TU2Q.pmf c * shannonEntropy (pushAPow K hK k c.1.1 (PS (c.1.2, c.2))) =
          P_TU2Q.pmf c * klDivergence (pushAPow K hK k c.1.1 (PS (c.1.2, c.2))) (unifEPow k) := by
        rw [← mul_sub, log2_four_pow_sub_entropy_eq_kl]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by dsimp [P_TU2Q]; ring
    linarith
  -- Combine Lemmas 2 and 3!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := paramD K
  let ρ := paramRho K
  let S_low := ∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq *
    ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
      (J.card : ℝ) * momentEnergy K (PS uq) J * (ρ ^ 2) ^ (J.card - 1)
  let S_high := ∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq *
    ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
      ((J.card : ℝ) ^ 2) * momentEnergy K (PS uq) J * (ρ ^ 2) ^ J.card
  have hS_low_nonneg : 0 ≤ S_low := Finset.sum_nonneg fun uq _ =>
    mul_nonneg (P_QU2.nonneg uq) (Finset.sum_nonneg fun J _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (momentEnergy_nonneg K _ J)) (pow_nonneg (sq_nonneg _) _))
  have hS_cmp : S_high ≤ (k : ℝ) * S_low := by
    dsimp only [S_high, S_low]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun uq _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (P_QU2.nonneg uq)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hJne : J.Nonempty := (Finset.mem_filter.mp hJ).2
    have hcard_pos : 1 ≤ J.card := Finset.card_pos.mpr hJne
    have hcard_le : (J.card : ℝ) ≤ k := by exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin k)
    have hρ_le : (ρ ^ 2) ^ J.card ≤ (ρ ^ 2) ^ (J.card - 1) := by
      have hρ1 : ρ ^ 2 ≤ 1 := by dsimp [ρ]; rw [paramRho_sq hK]; linarith [sq_nonneg (paramD K)]
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hcard_pos, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _) hρ1
    have hJ2 : (J.card : ℝ) ^ 2 ≤ (k : ℝ) * (J.card : ℝ) := by nlinarith
    have hw : 0 ≤ momentEnergy K (PS uq) J := momentEnergy_nonneg K _ J
    calc ((J.card : ℝ) ^ 2) * momentEnergy K (PS uq) J * (ρ ^ 2) ^ J.card
        ≤ ((k : ℝ) * (J.card : ℝ)) * momentEnergy K (PS uq) J * (ρ ^ 2) ^ (J.card - 1) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hJ2 hw) hρ_le
            (pow_nonneg (sq_nonneg _) _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg J.card)) hw)
      _ = (k : ℝ) * ((J.card : ℝ) * momentEnergy K (PS uq) J * (ρ ^ 2) ^ (J.card - 1)) := by ring
  -- Lower bound on (k * capBits K - r.1 - r.2) * log 2 via Lemma 2.
  have hloss_ge : d ^ 2 / (2 * (1 + 2 * d) ^ (k - 1)) * S_low ≤
      ((k : ℝ) * capBits K - r.1 - r.2) * Real.log 2 := by
    have hdiff_ge :
        ∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq *
          ∑ t : Fin k → Bool, (PT uq.2).pmf t *
            ((klDivergence (pushBPow K hK k (PS uq)) (refVPow k) -
              klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k)) * Real.log 2) ≤
        ((k : ℝ) * capBits K - r.1 - r.2) * Real.log 2 := by
      have h1 : (∑ uq, P_QU2.pmf uq * ∑ t, (PT uq.2).pmf t *
            ((klDivergence (pushBPow K hK k (PS uq)) (refVPow k) -
              klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k)) * Real.log 2)) =
          ((∑ uq, P_QU2.pmf uq * klDivergence (pushBPow K hK k (PS uq)) (refVPow k)) -
           (∑ uq, P_QU2.pmf uq * ∑ t, (PT uq.2).pmf t *
             klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k))) * Real.log 2 := by
        rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun uq _ => ?_
        have hinner :
            (∑ t : Fin k → Bool, (PT uq.2).pmf t *
              ((klDivergence (pushBPow K hK k (PS uq)) (refVPow k) -
                klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k)) * Real.log 2)) =
            (klDivergence (pushBPow K hK k (PS uq)) (refVPow k) -
              ∑ t : Fin k → Bool, (PT uq.2).pmf t *
                klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k)) * Real.log 2 := by
          have hpull :
              (∑ t : Fin k → Bool, (PT uq.2).pmf t *
                ((klDivergence (pushBPow K hK k (PS uq)) (refVPow k) -
                  klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k)) * Real.log 2)) =
              (∑ t : Fin k → Bool, (PT uq.2).pmf t *
                (klDivergence (pushBPow K hK k (PS uq)) (refVPow k) -
                  klDivergence (pushAPow K hK k t (PS uq)) (unifEPow k))) * Real.log 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by ring
          rw [hpull]
          congr 1
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (PT uq.2).sum_one, one_mul]
        rw [hinner]; ring
      rw [h1]
      apply mul_le_mul_of_nonneg_right _ hlog2_pos.le
      linarith
    refine le_trans ?_ hdiff_ge
    dsimp only [S_low]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun uq _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (P_QU2.nonneg uq)
    calc d ^ 2 / (2 * (1 + 2 * d) ^ (k - 1)) *
          ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
            (J.card : ℝ) * momentEnergy K (PS uq) J * (ρ ^ 2) ^ (J.card - 1)
        = ∑ t : Fin k → Bool, (PT uq.2).pmf t *
            (d ^ 2 / (2 * (1 + 2 * d) ^ (k - 1)) *
              ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
                (J.card : ℝ) * momentEnergy K (PS uq) J * (ρ ^ 2) ^ (J.card - 1)) := by
          rw [← Finset.sum_mul, (PT uq.2).sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (lem_hybrid hK t (PS uq)) ((PT uq.2).nonneg t)
  -- Upper bound on r.1 * log 2 via Lemma 3.
  have hr1_le : r.1 * Real.log 2 ≤ d ^ 2 / (8 * (1 - d) ^ k) * S_high := by
    have h1 : r.1 * Real.log 2 ≤
        (∑ uq : Fin kU₂ × Fin kQ, P_QU2.pmf uq * mutualInfo (jointTY K hK k (PT uq.2) (PS uq))) *
          Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hlog2_pos.le
      linarith
    refine h1.trans ?_
    rw [Finset.sum_mul]
    dsimp only [S_high]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun uq _ => ?_
    rw [mul_assoc]
    conv_rhs => rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lem_mi_upper hK (PT uq.2) (PS uq)) (P_QU2.nonneg uq)
  -- Deduce both inequalities!
  have hsum_le : r.1 + r.2 ≤ (k : ℝ) * capBits K := by
    have h0 : 0 ≤ d ^ 2 / (2 * (1 + 2 * d) ^ (k - 1)) * S_low := by
      have h1 : 0 < 1 + 2 * d := by linarith [paramD_pos hK]
      positivity
    have hmul : 0 ≤ ((k : ℝ) * capBits K - r.1 - r.2) * Real.log 2 := h0.trans hloss_ge
    nlinarith
  have hslope_le : r.1 ≤ ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) * ((k : ℝ) * capBits K - r.1 - r.2) := by
    have h1md_pos : 0 < (1 - d) ^ k := pow_pos (by linarith [paramD_le hK]) k
    have h1p2d_pos : 0 < (1 + 2 * d) ^ (k - 1) := pow_pos (by linarith [paramD_pos hK]) _
    have hratio : r.1 * Real.log 2 ≤
        ((k : ℝ) / 4) * ((1 + 2 * d) ^ (k - 1) / (1 - d) ^ k) *
          (((k : ℝ) * capBits K - r.1 - r.2) * Real.log 2) := by
      calc r.1 * Real.log 2
          ≤ d ^ 2 / (8 * (1 - d) ^ k) * S_high := hr1_le
        _ ≤ d ^ 2 / (8 * (1 - d) ^ k) * ((k : ℝ) * S_low) :=
            mul_le_mul_of_nonneg_left hS_cmp (by positivity)
        _ = ((k : ℝ) / 4) * ((1 + 2 * d) ^ (k - 1) / (1 - d) ^ k) *
              (d ^ 2 / (2 * (1 + 2 * d) ^ (k - 1)) * S_low) := by
            have h1md_ne : 1 - d ≠ 0 := by linarith [paramD_le hK]
            have h1p2d_ne : 1 + 2 * d ≠ 0 := by linarith [paramD_pos hK]
            have hcan : (1 + 2 * d) ^ (k - 1) * ((1 + 2 * d) ^ (k - 1))⁻¹ = 1 :=
              mul_inv_cancel₀ h1p2d_pos.ne'
            calc d ^ 2 / (8 * (1 - d) ^ k) * ((k : ℝ) * S_low)
                = d ^ 2 / (8 * (1 - d) ^ k) * ((k : ℝ) * S_low) * 1 := by ring
              _ = d ^ 2 / (8 * (1 - d) ^ k) * ((k : ℝ) * S_low) *
                    ((1 + 2 * d) ^ (k - 1) * ((1 + 2 * d) ^ (k - 1))⁻¹) := by rw [hcan]
              _ = ((k : ℝ) / 4) * ((1 + 2 * d) ^ (k - 1) / (1 - d) ^ k) *
                    (d ^ 2 / (2 * (1 + 2 * d) ^ (k - 1)) * S_low) := by
                  simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ ((k : ℝ) / 4) * ((1 + 2 * d) ^ (k - 1) / (1 - d) ^ k) *
              (((k : ℝ) * capBits K - r.1 - r.2) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hloss_ge (by positivity)
    have hbern := bernoulli_prefactor_le hK hk1 hkK
    have hfinal : r.1 * Real.log 2 ≤
        ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) *
          (((k : ℝ) * capBits K - r.1 - r.2) * Real.log 2) := by
      refine hratio.trans ?_
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by linarith) hlog2_pos.le)
      exact mul_le_mul_of_nonneg_left hbern (by positivity)
    nlinarith
  exact ⟨hsum_le, hslope_le⟩

/-- **Theorem 1, Part 1 (`thm:unbounded-depth` (1))**:
    For every `K ≥ 2`, every `k ∈ {1, ..., K}`, and every
    `(R₁, R₂) ∈ H_k(W^{(K)}) = hanKobayashiKLetterRegion k (rotatingZChannel K hK)`,
    we have `R₁ + R₂ ≤ C` and `R₁ ≤ (k / 4) (1 + 1 / (10 K)) (C - R₁ - R₂)`. -/
theorem thm_unbounded_depth_converse {K k : ℕ} (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {R : ℝ × ℝ} (hR : R ∈ hanKobayashiKLetterRegion k (rotatingZChannel K hK)) :
    R.1 + R.2 ≤ capBits K ∧
    R.1 ≤ ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) * (capBits K - R.1 - R.2) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let S : Set (ℝ × ℝ) :=
    { p | p.1 + p.2 ≤ capBits K ∧
          p.1 ≤ ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) * (capBits K - p.1 - p.2) }
  have hS_closed : IsClosed S :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
      (isClosed_le continuous_fst (continuous_const.mul
        ((continuous_const.sub continuous_fst).sub continuous_snd)))
  refine closure_minimal (fun p hp => ?_) hS_closed hR
  have hconv := hanKobayashiRegion_rotatingZ_converse hK hk1 hkK hp
  constructor
  · nlinarith [hconv.1]
  · have h1 : (k : ℝ) * p.1 ≤
        ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) * ((k : ℝ) * (capBits K - p.1 - p.2)) := by
      linarith [hconv.2]
    nlinarith

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
