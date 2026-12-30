import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.BaireLocalization
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.UnboundedDepthWitness

/-!
# Corollary 2: Exceptional Limit Channel `W_0` (`cor:exceptional-limit`)

Defines the input-independent limit channel `W_0(y, z | t, s) = u(y) v(z)`, proves:
1. `τ(W^{(K)}, W_0) ≤ 1 / (200 K²)` (hence `W^{(K)} → W_0`),
2. `H_k(W_0) = {(0, 0)}` for all `k ≥ 1`, so `W_0 ∈ F_1` (`C(W_0) = H_1(W_0) = {(0, 0)}`),
3. `W_0 ∉ ⋃_{k ≥ 1} int(F_k)`, so `Wcal \ ⋃_{k ≥ 1} int(F_k)` is unconditionally nonempty.
-/

open Set Filter Topology InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.DmInterferenceChannelCapacity
open InfoTheory.PaperProofs.IcDepthBaire
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

/-- The input-independent limit channel `W_0(y, z | t, s) = u(y) v(z)`. -/
noncomputable def limitChannelW0 :
    InterferenceChannel Bool AxisSym AxisSym (Option AxisSym) where
  trans := fun _ yz => unifE.pmf yz.1 * refV.pmf yz.2
  nonneg := fun _ yz => mul_nonneg (unifE.nonneg yz.1) (refV.nonneg yz.2)
  sum_one := fun _ => by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, refV.sum_one, mul_one, unifE.sum_one]

/-- TV distance bound `τ(W^{(K)}, W_0) ≤ 1 / (200 K²)` for all `K ≥ 2`. -/
theorem icTvDist_rotatingZ_limitW0_le {K : ℕ} (hK : 2 ≤ K) :
    icTvDist (rotatingZChannel K hK) limitChannelW0 ≤ 1 / (200 * (K : ℝ) ^ 2) := by
  rw [icTvDist_le_iff]
  intro ⟨t, s⟩
  have hprod : tvDistance (dmcRow (rotatingZChannel K hK) (t, s)) (dmcRow limitChannelW0 (t, s)) ≤
      tvDistance (channelA K hK t s) unifE + tvDistance (channelB K hK s) refV := by
    exact tvDistance_prod_le (channelA K hK t s) unifE (channelB K hK s) refV
  let d := paramD K
  let ρ := paramRho K
  have hd_pos : 0 < d := paramD_pos hK
  have hρ_pos : 0 < ρ := paramRho_pos hK
  have hρ_le : ρ ≤ 1 := paramRho_le_one hK
  -- TV(A_t(·|s), u) = (d ρ / 4) (|v₁| + |v₂|) ≤ (√2 / 4) d.
  have htvA : tvDistance (channelA K hK t s) unifE ≤ (Real.sqrt 2 / 4) * d := by
    unfold tvDistance
    let v := rot2 (rotAngle K t) (vecE s)
    have hv_norm : v.1 ^ 2 + v.2 ^ 2 = 1 := by
      change normSq2 v = 1; rw [rot2_normSq, vecE_normSq]
    have hsumA : ∑ y : AxisSym, |(channelA K hK t s).pmf y - unifE.pmf y| =
        (d * ρ / 2) * (|v.1| + |v.2|) := by
      simp_rw [channelA_pmf, unifE_pmf]
      have hterm (y : AxisSym) :
          |(1 + paramD K * paramRho K * dot2 (vecE y) v) / 4 - 1 / 4| =
            (d * ρ / 4) * |dot2 (vecE y) v| := by
        have h1 : (1 + paramD K * paramRho K * dot2 (vecE y) v) / 4 - 1 / 4 = (d * ρ / 4) * dot2 (vecE y) v := by
          dsimp [d, ρ]; ring
        rw [h1, abs_mul, abs_of_pos (by positivity)]
      trans ∑ y : AxisSym, (d * ρ / 4) * |dot2 (vecE y) v|
      · exact Finset.sum_congr rfl fun y _ => hterm y
      · simp [Fintype.sum_prod_type, vecE, dot2]; ring
    rw [hsumA]
    have hl1_le : |v.1| + |v.2| ≤ Real.sqrt 2 := by
      have hsq : (|v.1| + |v.2|) ^ 2 ≤ 2 := by
        have h1 : (|v.1| - |v.2|) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith [sq_abs v.1, sq_abs v.2]
      rw [← Real.sqrt_sq (add_nonneg (abs_nonneg v.1) (abs_nonneg v.2))]
      exact Real.sqrt_le_sqrt hsq
    have h1 : (1 / 2 : ℝ) * (d * ρ / 2 * (|v.1| + |v.2|)) ≤ (1 / 2 : ℝ) * (d * 1 / 2 * Real.sqrt 2) := by
      have h2 : d * ρ / 2 ≤ d * 1 / 2 := by nlinarith
      have h3 : (d * ρ / 2) * (|v.1| + |v.2|) ≤ (d * 1 / 2) * Real.sqrt 2 :=
        mul_le_mul h2 hl1_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      linarith
    linarith
  -- TV(B(·|s), v) = d / 8.
  have htvB : tvDistance (channelB K hK s) refV = d / 8 := by
    unfold tvDistance
    rw [Fintype.sum_option]
    simp only [channelB_pmf_none, refV_pmf_none, sub_self, abs_zero, zero_add]
    simp_rw [channelB_pmf_some, refV_pmf_some]
    have hterm (z : AxisSym) :
        |(1 + 2 * paramD K * dot2 (vecE z) (vecE s)) / 16 - 1 / 16| =
          (d / 8) * |dot2 (vecE z) (vecE s)| := by
      have h1 : (1 + 2 * paramD K * dot2 (vecE z) (vecE s)) / 16 - 1 / 16 = (d / 8) * dot2 (vecE z) (vecE s) := by
        dsimp [d]; ring
      rw [h1, abs_mul, abs_of_pos (by positivity)]
    simp_rw [hterm]
    rcases s with ⟨a, b⟩
    cases a <;> cases b <;>
      simp [Fintype.sum_prod_type, Fintype.sum_bool, vecE, dot2] <;> ring
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hd_half : d / 2 = 1 / (200 * (K : ℝ) ^ 2) := by
    dsimp [d, paramD]; ring
  nlinarith

private theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

private theorem condMutualInfo_eq_zero_of_indep {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) (Q : ProbDist β)
    (hind : ∀ a b c, P.pmf (a, b, c) = (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * Q.pmf b) :
    condMutualInfo P = 0 := by
  classical
  have hcond (c : γ) (hc : (P.map (fun t => t.2.2)).pmf c ≠ 0) :
      let Pa : ProbDist α :=
        { pmf := fun a => (P.map (fun t => (t.1, t.2.2))).pmf (a, c) / (P.map (fun t => t.2.2)).pmf c
          nonneg := fun a => div_nonneg ((P.map _).nonneg _) ((P.map _).nonneg _)
          sum_one := by
            rw [← Finset.sum_div]
            have hsum : ∑ a : α, (P.map (fun t => (t.1, t.2.2))).pmf (a, c) =
                (P.map (fun t => t.2.2)).pmf c := by
              simp only [ProbDist.map]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases ht : t.2.2 = c
              · subst ht
                rw [ite_eq_left rfl, Finset.sum_eq_single t.1]
                · simp
                · intro a _ ha; simp [Prod.ext_iff, Ne.symm ha]
                · simp
              · rw [ite_eq_right ht]
                exact Finset.sum_eq_zero fun a _ => by simp [Prod.ext_iff, ht]
            rw [hsum, div_self hc] }
      ∀ a b, (prodProbDist Pa Q).pmf (a, b) = P.pmf (a, b, c) / (P.map (fun t => t.2.2)).pmf c := by
    intro Pa a b
    dsimp only [prodProbDist, Pa]
    rw [hind a b c, div_mul_eq_mul_div]
  let condDist (c : γ) : ProbDist (α × β) :=
    if hc : (P.map (fun t => t.2.2)).pmf c = 0 then prodProbDist (P.map Prod.fst) Q
    else prodProbDist
      { pmf := fun a => (P.map (fun t => (t.1, t.2.2))).pmf (a, c) / (P.map (fun t => t.2.2)).pmf c
        nonneg := fun a => div_nonneg ((P.map _).nonneg _) ((P.map _).nonneg _)
        sum_one := by
          rw [← Finset.sum_div]
          have hsum : ∑ a : α, (P.map (fun t => (t.1, t.2.2))).pmf (a, c) =
              (P.map (fun t => t.2.2)).pmf c := by
            simp only [ProbDist.map]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : t.2.2 = c
            · subst ht
              rw [ite_eq_left rfl, Finset.sum_eq_single t.1]
              · simp
              · intro a _ ha; simp [Prod.ext_iff, Ne.symm ha]
              · simp
            · rw [ite_eq_right ht]
              exact Finset.sum_eq_zero fun a _ => by simp [Prod.ext_iff, ht]
          rw [hsum, div_self hc] } Q
  have hmi_prod (A : ProbDist α) : mutualInfo (prodProbDist A Q) = 0 := by
    have hfst : (prodProbDist A Q).fst = A := by
      apply probDist_ext; intro a
      change ∑ b, A.pmf a * Q.pmf b = A.pmf a
      rw [← Finset.mul_sum, Q.sum_one, mul_one]
    have hsnd : (prodProbDist A Q).snd = Q := by
      apply probDist_ext; intro b
      change ∑ a, A.pmf a * Q.pmf b = Q.pmf b
      rw [← Finset.sum_mul, A.sum_one, one_mul]
    have hjoint : shannonEntropy (prodProbDist A Q) = shannonEntropy A + shannonEntropy Q := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      have hterm (a : α) : ∑ b : β, negPLogP (A.pmf a * Q.pmf b) =
          negPLogP (A.pmf a) + A.pmf a * ∑ b : β, negPLogP (Q.pmf b) := by
        by_cases ha : A.pmf a = 0
        · simp [ha, negPLogP]
        · have ha_pos : 0 < A.pmf a := lt_of_le_of_ne (A.nonneg a) (Ne.symm ha)
          have hsub (b : β) : negPLogP (A.pmf a * Q.pmf b) =
              Q.pmf b * negPLogP (A.pmf a) + A.pmf a * negPLogP (Q.pmf b) := by
            by_cases hb : Q.pmf b = 0
            · simp [hb, negPLogP]
            · have hb_pos : 0 < Q.pmf b := lt_of_le_of_ne (Q.nonneg b) (Ne.symm hb)
              unfold negPLogP log2
              rw [ite_eq_right (not_le.mpr (mul_pos ha_pos hb_pos)),
                  ite_eq_right (not_le.mpr ha_pos), ite_eq_right (not_le.mpr hb_pos),
                  Real.log_mul ha_pos.ne' hb_pos.ne']
              ring
          simp_rw [hsub, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_one, one_mul,
            ← Finset.mul_sum]
      trans ∑ a : α, (negPLogP (A.pmf a) + A.pmf a * ∑ b : β, negPLogP (Q.pmf b))
      · exact Finset.sum_congr rfl fun a _ => hterm a
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, A.sum_one, one_mul]
    unfold mutualInfo
    rw [hfst, hsnd, hjoint]; ring
  rw [condMutualInfo_eq_sum_cond P condDist]
  · refine Finset.sum_eq_zero fun c _ => ?_
    have h0 : mutualInfo (condDist c) = 0 := by
      dsimp only [condDist]; split_ifs <;> exact hmi_prod _
    rw [h0, mul_zero]
  · intro c hc a b
    dsimp only [condDist]
    rw [dite_eq_right hc]
    exact hcond c hc a b

/-- For every `k ≥ 1`, the `k`-letter Han–Kobayashi region of the input-independent channel `W_0`
    is `{(0, 0)}`. -/
theorem hanKobayashiKLetterRegion_limitW0 {k : ℕ} (hk : 1 ≤ k) :
    hanKobayashiKLetterRegion k limitChannelW0 = {(0, 0)} := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  apply le_antisymm
  · refine closure_minimal (fun r hr => ?_) isClosed_singleton
    obtain ⟨hr1, hr2, kQ, kU₁, kU₂, Pq, P₁, P₂, h7⟩ := hr
    obtain ⟨ha1_le, ha2_le, -⟩ := h7
    let J : ProbDist (Fin kQ × (Fin kU₁ × (Fin k → Bool)) × (Fin kU₂ × (Fin k → AxisSym)) ×
        ((Fin k → AxisSym) × (Fin k → Option AxisSym))) :=
      { pmf := fun t => Pq.pmf t.1 * (P₁ t.1).pmf t.2.1 * (P₂ t.1).pmf t.2.2.1 *
          (icPower limitChannelW0 k).trans (t.2.1.2, t.2.2.1.2) t.2.2.2
        nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg (Pq.nonneg _)
          ((P₁ _).nonneg _)) ((P₂ _).nonneg _)) ((icPower limitChannelW0 k).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
          have hW : ∀ x₁ x₂, ∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
              (icPower limitChannelW0 k).trans (x₁, x₂) (y₁, y₂) = 1 :=
            fun x₁ x₂ => by rw [← Fintype.sum_prod_type]; exact (icPower limitChannelW0 k).sum_one (x₁, x₂)
          simp_rw [← Finset.mul_sum, hW, mul_one]
          have h2 : ∀ q, ∑ u₂ : Fin kU₂, ∑ x₂ : Fin k → AxisSym, (P₂ q).pmf (u₂, x₂) = 1 :=
            fun q => by rw [← Fintype.sum_prod_type]; exact (P₂ q).sum_one
          simp_rw [← Finset.mul_sum, h2, mul_one]
          have h1 : ∀ q, ∑ u₁ : Fin kU₁, ∑ x₁ : Fin k → Bool, (P₁ q).pmf (u₁, x₁) = 1 :=
            fun q => by rw [← Fintype.sum_prod_type]; exact (P₁ q).sum_one
          simp_rw [← Finset.mul_sum, h1, mul_one, Pq.sum_one] }
    have hW0_trans (x₁ : Fin k → Bool) (x₂ : Fin k → AxisSym) (y₁ : Fin k → AxisSym) (y₂ : Fin k → Option AxisSym) :
        (icPower limitChannelW0 k).trans (x₁, x₂) (y₁, y₂) = (unifEPow k).pmf y₁ * (refVPow k).pmf y₂ := by
      simp only [icPower, limitChannelW0, unifEPow, refVPow, Finset.prod_mul_distrib]
    have ha1_zero : condMutualInfo (J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))) = 0 := by
      refine condMutualInfo_eq_zero_of_indep _ (unifEPow k) fun a y c => ?_
      rw [map_comp_eq]
      simp only [ProbDist.map, Function.comp_def, J]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      simp_rw [hW0_trans]
      by_cases hcond : (x₁, (u₂, q)) = (a, c)
      · rw [Finset.sum_eq_single y]
        · have h1 : (∑ y₂ : Fin k → Option AxisSym,
              if (x₁, y, u₂, q) = (a, y, c) then
                Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y * (refVPow k).pmf y₂)
              else 0) =
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (unifEPow k).pmf y := by
            have hcond' : (x₁, y, u₂, q) = (a, y, c) := by
              simp only [Prod.ext_iff] at hcond ⊢; exact ⟨hcond.1, trivial, hcond.2⟩
            simp_rw [ite_eq_left hcond']
            have hre (y₂ : Fin k → Option AxisSym) :
                Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y * (refVPow k).pmf y₂) =
                (Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (unifEPow k).pmf y) * (refVPow k).pmf y₂ := by ring
            simp_rw [hre, ← Finset.mul_sum, (refVPow k).sum_one, mul_one]
          have h2 : (∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
              if (x₁, u₂, q) = (a, c) then
                Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
              else 0) =
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) := by
            simp_rw [ite_eq_left hcond]
            have hinner (y₁ : Fin k → AxisSym) :
                (∑ y₂ : Fin k → Option AxisSym,
                  Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)) =
                Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (unifEPow k).pmf y₁ := by
              have hre (y₂ : Fin k → Option AxisSym) :
                  Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂) =
                  (Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (unifEPow k).pmf y₁) * (refVPow k).pmf y₂ := by ring
              simp_rw [hre, ← Finset.mul_sum, (refVPow k).sum_one, mul_one]
            simp_rw [hinner, ← Finset.mul_sum, (unifEPow k).sum_one, mul_one]
          rw [h1, h2]
        · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hy₁]
        · simp
      · have hzero1 : (∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
            if (x₁, y₁, u₂, q) = (a, y, c) then
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
          have hne : ¬ (x₁, y₁, u₂, q) = (a, y, c) := by
            intro h; apply hcond; simp only [Prod.ext_iff] at h ⊢; exact ⟨h.1, h.2.2⟩
          simp [hne]
        have hzero2 : (∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
            if (x₁, u₂, q) = (a, c) then
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
            else 0) = 0 := by
          simp [hcond]
        rw [hzero1, hzero2, zero_mul]
    have ha2_zero : condMutualInfo (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))) = 0 := by
      refine condMutualInfo_eq_zero_of_indep _ (refVPow k) fun a z c => ?_
      rw [map_comp_eq]
      simp only [ProbDist.map, Function.comp_def, J]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      simp_rw [hW0_trans]
      by_cases hcond : (x₂, (u₁, q)) = (a, c)
      · have h1 : (∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
            if (x₂, y₂, u₁, q) = (a, z, c) then
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
            else 0) =
            Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (refVPow k).pmf z := by
          have hinner (y₁ : Fin k → AxisSym) :
              (∑ y₂ : Fin k → Option AxisSym,
                if (x₂, y₂, u₁, q) = (a, z, c) then
                  Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
                else 0) =
              (Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (refVPow k).pmf z) * (unifEPow k).pmf y₁ := by
            rw [Finset.sum_eq_single z]
            · have hcond' : (x₂, z, u₁, q) = (a, z, c) := by
                simp only [Prod.ext_iff] at hcond ⊢; exact ⟨hcond.1, trivial, hcond.2⟩
              rw [ite_eq_left hcond']; ring
            · intro y₂ _ hy₂; simp [Prod.ext_iff, hy₂]
            · simp
          simp_rw [hinner, ← Finset.mul_sum, (unifEPow k).sum_one, mul_one]
        have h2 : (∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
            if (x₂, u₁, q) = (a, c) then
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
            else 0) =
            Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) := by
          simp_rw [ite_eq_left hcond]
          have hinner (y₁ : Fin k → AxisSym) :
              (∑ y₂ : Fin k → Option AxisSym,
                Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)) =
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (unifEPow k).pmf y₁ := by
            have hre (y₂ : Fin k → Option AxisSym) :
                Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂) =
                (Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * (unifEPow k).pmf y₁) * (refVPow k).pmf y₂ := by ring
            simp_rw [hre, ← Finset.mul_sum, (refVPow k).sum_one, mul_one]
          simp_rw [hinner, ← Finset.mul_sum, (unifEPow k).sum_one, mul_one]
        rw [h1, h2]
      · have hzero1 : (∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
            if (x₂, y₂, u₁, q) = (a, z, c) then
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
          have hne : ¬ (x₂, y₂, u₁, q) = (a, z, c) := by
            intro h; apply hcond; simp only [Prod.ext_iff] at h ⊢; exact ⟨h.1, h.2.2⟩
          simp [hne]
        have hzero2 : (∑ y₁ : Fin k → AxisSym, ∑ y₂ : Fin k → Option AxisSym,
            if (x₂, u₁, q) = (a, c) then
              Pq.pmf q * (P₁ q).pmf (u₁, x₁) * (P₂ q).pmf (u₂, x₂) * ((unifEPow k).pmf y₁ * (refVPow k).pmf y₂)
            else 0) = 0 := by
          simp [hcond]
        rw [hzero1, hzero2, zero_mul]
    dsimp only at ha1_le ha2_le
    rw [ha1_zero] at ha1_le
    rw [ha2_zero] at ha2_le
    have hr1_0 : r.1 = 0 := by nlinarith
    have hr2_0 : r.2 = 0 := by nlinarith
    exact mem_singleton_iff.mpr (Prod.ext hr1_0 hr2_0)
  · rw [singleton_subset_iff]
    exact InfoTheory.Known.Certificates.DmInterferenceChannelCapacity.zero_mem_hanKobayashiKLetterRegion
      k limitChannelW0

/-- **Corollary 2 (`cor:exceptional-limit`)**:
    For any capacity-region map `C` on `(2, 4, 4, 5)` alphabets satisfying the multi-letter
    exhaustion `C(W) = closure (⋃ m ≥ 1, H_m(W))`:
    1. `τ(W^{(K)}, W_0) ≤ 1 / (200 K²)` for all `K ≥ 2` and explicitly `W^{(K)} → W_0`,
    2. `C(W_0) = H_1(W_0) = {(0, 0)}` (i.e., `W_0 ∈ F_1`),
    3. `W_0 ∉ ⋃_{k ≥ 1} int(F_k)`,
    4. `k(·)` is not upper semicontinuous at `W_0`, and
    5. `Wcal \ ⋃_{k ≥ 1} int(F_k)` is unconditionally nonempty. -/
theorem cor_exceptional_limit
    (C : InterferenceChannel Bool AxisSym AxisSym (Option AxisSym) → Set (ℝ × ℝ))
    (hC : ∀ W, C W = closure (⋃ m : ℕ, hkHierarchy m W)) :
    (∀ (K : ℕ) (hK : 2 ≤ K), icTvDist (rotatingZChannel K hK) limitChannelW0 ≤ 1 / (200 * (K : ℝ) ^ 2)) ∧
    Tendsto (fun K : ℕ => rotatingZChannel (K + 2) (by omega)) atTop (𝓝 limitChannelW0) ∧
    (C limitChannelW0 = {(0, 0)} ∧ hkHierarchy 0 limitChannelW0 = {(0, 0)} ∧
      limitChannelW0 ∈ stabSet C hkHierarchy 0) ∧
    (limitChannelW0 ∉ ⋃ k : ℕ, interior (stabSet C hkHierarchy k)) ∧
    ¬ UpperSemicontinuousAt (stabDepth1 C hkHierarchy) limitChannelW0 ∧
    (⋃ k : ℕ, interior (stabSet C hkHierarchy k))ᶜ.Nonempty := by
  have hW0_H : ∀ m : ℕ, hkHierarchy m limitChannelW0 = {(0, 0)} := fun m =>
    hanKobayashiKLetterRegion_limitW0 (Nat.succ_pos m)
  have hW0_C : C limitChannelW0 = {(0, 0)} := by
    rw [hC limitChannelW0]
    simp_rw [hW0_H]
    rw [iUnion_const, isClosed_singleton.closure_eq]
  have hW0_F1 : limitChannelW0 ∈ stabSet C hkHierarchy 0 := by
    simp [stabSet, hW0_C, hW0_H 0]
  have htend : Tendsto (fun K : ℕ => rotatingZChannel (K + 2) (by omega)) atTop (𝓝 limitChannelW0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun K hKN => ?_⟩
    rw [dist_dmc_eq_icTvDist]
    refine (icTvDist_rotatingZ_limitW0_le (by omega : 2 ≤ K + 2)).trans_lt ?_
    have hK_ge : (N : ℝ) ≤ (K + 2 : ℕ) := by exact_mod_cast (by omega : N ≤ K + 2)
    have hK_gt : 1 / ε < ((K + 2 : ℕ) : ℝ) := hN.trans_le hK_ge
    have hK_pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    have hK2 : (2 : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ K + 2)
    have h1 : 1 / (200 * ((K + 2 : ℕ) : ℝ) ^ 2) < 1 / ((K + 2 : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt hK_pos (by nlinarith)
    have h2 : 1 / ((K + 2 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hK_pos]
      have := (div_lt_iff₀ hε).mp hK_gt
      linarith
    exact h1.trans h2
  have hnot_mem : limitChannelW0 ∉ ⋃ k : ℕ, interior (stabSet C hkHierarchy k) := by
    refine not_mem_iUnion_interior_stabSet C hkHierarchy limitChannelW0 fun k => ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- Choose K ≥ max 2 (k + 2) with 1 / (200 * K^2) < ε.
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    let K := max (max 2 (k + 2)) N
    have hK2 : 2 ≤ K := le_trans (le_max_left 2 (k + 2)) (le_max_left _ N)
    have hKk : k + 1 ≤ K - 1 := by
      have : k + 2 ≤ K := le_trans (le_max_right 2 (k + 2)) (le_max_left _ N)
      omega
    refine ⟨rotatingZChannel K hK2, ?_, ?_⟩
    · -- C(W^{(K)}) ≠ H_{k+1}(W^{(K)}) by Corollary 1!
      have hH_sub_C : hanKobayashiKLetterRegion K (rotatingZChannel K hK2) ⊆
          C (rotatingZChannel K hK2) := by
        rw [hC]
        have hKm1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
        have : hanKobayashiKLetterRegion K (rotatingZChannel K hK2) =
            hkHierarchy (K - 1) (rotatingZChannel K hK2) := by
          unfold hkHierarchy; rw [hKm1]
        rw [this]
        exact (subset_iUnion (fun m => hkHierarchy m (rotatingZChannel K hK2)) (K - 1)).trans
          subset_closure
      exact cor_no_uniform_depth_neq hK2 (Nat.succ_pos k) hKk C hH_sub_C
    · rw [dist_comm, dist_dmc_eq_icTvDist]
      refine (icTvDist_rotatingZ_limitW0_le hK2).trans_lt ?_
      have hK_ge_N : (N : ℝ) ≤ K := by exact_mod_cast le_max_right (max 2 (k + 2)) N
      have hK_gt : 1 / ε < (K : ℝ) := hN.trans_le hK_ge_N
      have hK_pos : (0 : ℝ) < K := by positivity
      have h1 : 1 / (200 * (K : ℝ) ^ 2) < 1 / (K : ℝ) := by
        apply one_div_lt_one_div_of_lt hK_pos
        have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
        nlinarith
      have h2 : 1 / (K : ℝ) < ε := by
        rw [div_lt_iff₀ hK_pos]
        have := (div_lt_iff₀ hε).mp hK_gt
        linarith
      exact h1.trans h2
  have hnot_usc : ¬ UpperSemicontinuousAt (stabDepth1 C hkHierarchy) limitChannelW0 := by
    intro husc
    have hdepth_le : stabDepth1 C hkHierarchy limitChannelW0 ≤ (1 : ℕ∞) := by
      have hmem : limitChannelW0 ∈ ⋃ k ∈ Finset.range 1, stabSet C hkHierarchy k :=
        mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), hW0_F1⟩
      rw [← sublevel_stabDepth1_eq C hkHierarchy 1] at hmem
      exact hmem
    have hlt2 : stabDepth1 C hkHierarchy limitChannelW0 < (2 : ℕ∞) :=
      lt_of_le_of_lt hdepth_le (by norm_num)
    have hev : ∀ᶠ W in 𝓝 limitChannelW0, stabDepth1 C hkHierarchy W < (2 : ℕ∞) :=
      husc (2 : ℕ∞) hlt2
    have hevK : ∀ᶠ K : ℕ in atTop,
        stabDepth1 C hkHierarchy (rotatingZChannel (K + 2) (by omega)) < (2 : ℕ∞) :=
      htend.eventually hev
    obtain ⟨K, hK_lt⟩ := hevK.exists
    have hK_le1 : stabDepth1 C hkHierarchy (rotatingZChannel (K + 2) (by omega)) ≤ (1 : ℕ∞) := by
      cases hval : stabDepth1 C hkHierarchy (rotatingZChannel (K + 2) (by omega)) with
      | top => rw [hval] at hK_lt; exact (not_top_lt hK_lt).elim
      | coe m =>
        rw [hval] at hK_lt
        have hm : m < 2 := by exact_mod_cast hK_lt
        exact_mod_cast (by omega : m ≤ 1)
    have hmem1 : rotatingZChannel (K + 2) (by omega) ∈
        ⋃ k ∈ Finset.range 1, stabSet C hkHierarchy k := by
      rw [← sublevel_stabDepth1_eq C hkHierarchy 1]; exact hK_le1
    obtain ⟨j, hj, hstab⟩ := mem_iUnion₂.mp hmem1
    have hj0 : j = 0 := by simp [Finset.mem_range] at hj; omega
    subst hj0
    have hH_sub_C : hanKobayashiKLetterRegion (K + 2) (rotatingZChannel (K + 2) (by omega)) ⊆
        C (rotatingZChannel (K + 2) (by omega)) := by
      rw [hC]
      have : hanKobayashiKLetterRegion (K + 2) (rotatingZChannel (K + 2) (by omega)) =
          hkHierarchy (K + 1) (rotatingZChannel (K + 2) (by omega)) := rfl
      rw [this]
      exact (subset_iUnion (fun m => hkHierarchy m (rotatingZChannel (K + 2) (by omega)))
        (K + 1)).trans subset_closure
    exact cor_no_uniform_depth_neq (by omega : 2 ≤ K + 2) (by omega : 1 ≤ 1)
      (by omega : 1 ≤ K + 2 - 1) C hH_sub_C hstab
  exact ⟨fun K hK => icTvDist_rotatingZ_limitW0_le hK, htend,
    ⟨hW0_C, hW0_H 0, hW0_F1⟩, hnot_mem, hnot_usc, ⟨limitChannelW0, hnot_mem⟩⟩

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
