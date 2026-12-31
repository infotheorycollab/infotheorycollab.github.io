import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.DiamondCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorPart2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

/-!
# Theorem 9 Part 3: Universal `R_2 = 1/3` Zero-Noise Theorem, `K_4 - e` Rigidity, and Characteristic-2 Obstruction

This module formalizes Part 3 of Theorem 9 (`thm:c5-k4e`) of the manuscript:
1. Universal `R_2 = 1/3` zero-noise theorem (`eq:zero-noise`, Eq. (21)) on any 4-user hypergraph
   at `(K, U, T) = (4, 3, 0)` (arbitrary blocklength `L`, linear or non-linear).
2. `K_4 - e` information-theoretic rigidity identities at `(R_1, R_2) = (4/3, 1/3)` for users 0 and 1.
3. Canonical `L = 3` coordinate-plane family: matching all four size-3 dropouts forces a nonzero
   Round-1 leak `2 (w_{2,0} + γ⁻¹ w_{0,2}) ∈ span(X_{[4]})` whenever `char(F) ≠ 2`.
4. Explicit `ZMod 2` `(4, 4, 4, 4)` `L = 3` (`R_e = 1`, 15 keys) scheme passing Round-1 privacy and
   all four size-3 dropouts with zero leakage, together with the exact `A = [4]` linear rank
   obstruction (`rank(X_{[4]}) = rank(X_{[4]}|_Z) = 15`, `rank(X_{[4]}, Σ_{[4]}) = 18`, nonzero
   `T_4 ∩ Z_u` counts `(1, 3, 1, 3)`, and `rank(X_{[4]} + ⋃_u (T_4 ∩ Z_u)) = 17 < 18`).
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

open scoped BigOperators
open Matrix

-- ============================================================================
-- Section 1: Universal `R_2 = 1/3` Zero-Noise Theorem (Eq. (21))
-- ============================================================================

/-- Data-processing inequality for conditional mutual information on the left argument. -/
private lemma i2Cond_comp_left_le {Ω α β γ δ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (X : Ω → α) (φ : α → δ) (Y : Ω → β) (Z : Ω → γ) :
    I2Cond P (φ ∘ X) Y Z ≤ I2Cond P X Y Z := by
  have h1 := I2Cond_comm P (φ ∘ X) Y Z
  have h2 := I2Cond_comm P X Y Z
  rw [h1, h2, I2Cond_eq_sub, I2Cond_eq_sub]
  have hcomp : H2Cond P Y (fun ω => (X ω, Z ω)) ≤ H2Cond P Y (fun ω => ((φ ∘ X) ω, Z ω)) :=
    H2Cond_comp_right_le P Y (fun ω => (X ω, Z ω)) (fun p => (φ p.1, p.2))
  linarith

/-- Universal `R_2 = 1/3` zero-noise theorem (Theorem 9 Part 3, Eq. (21)):
    On any 4-user hypergraph `H` at `(K, U, T) = (4, 3, 0)`, every valid scheme achieving
    `R_2 = 1/3` satisfies `H_q(Y_{U2}^A | X_A, Σ_A) = 0` for all `|A| ≥ 3`, `U2 ⊆ A`, `|U2| = 3`,
    and in particular `H_q(Y_A^A | X_A, Σ_A) = 0` for every `A ⊆ [4]` with `|A| ≥ 3`. -/
theorem thm_r2_third_zero_noise {H : Hypergraph 4} (sch : SecAggScheme H 3 0)
    (hvalid : sch.IsValid) {R1 : ℝ} {Re : ↥H.edges → ℝ}
    (hach : sch.AchievesRates R1 (1 / 3 : ℝ) Re) :
    (∀ (A U2 : Finset (Fin 4)) (hA : 3 ≤ A.card) (hsub : U2 ⊆ A),
      U2.card = 3 →
      HqCond sch.q sch.dist (sch.YSet A U2 hA hsub) (fun ω => (sch.XSet A ω, sch.Sigma A ω)) = 0) ∧
    (∀ (A : Finset (Fin 4)) (hA : 3 ≤ A.card),
      HqCond sch.q sch.dist (sch.YSet A A hA Finset.Subset.rfl)
        (fun ω => (sch.XSet A ω, sch.Sigma A ω)) = 0) := by
  classical
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hpart1 : ∀ (A U2 : Finset (Fin 4)) (hA : 3 ≤ A.card) (hsub : U2 ⊆ A),
      U2.card = 3 →
      HqCond sch.q sch.dist (sch.YSet A U2 hA hsub) (fun ω => (sch.XSet A ω, sch.Sigma A ω)) = 0 := by
    intro A U2 hA hsub hU2card
    have hU2 : 3 ≤ U2.card := by omega
    -- 1. Round-1 privacy gives `Hq(Sigma A | XSet A) = L`
    have hsig_eq_L : HqCond sch.q sch.dist (sch.Sigma A) (sch.XSet A) = (sch.L : ℝ) := by
      have hpriv := (sch.lem_prelim_round1_privacy hvalid (by omega) (by omega) ∅ (by simp)).2
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hge : (sch.L : ℝ) ≤ HqCond sch.q sch.dist (sch.Sigma A) (sch.XSet A) := by
        have h1 : HqCond sch.q sch.dist (sch.Sigma A) (sch.D ∅) = (sch.L : ℝ) :=
          sch.HqCond_Sigma_D ∅ A hA_ne (Finset.disjoint_empty_right A)
        have hW_D : HqCond sch.q sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (sch.D ∅) =
            ((4 - (∅ : Finset (Fin 4)).card : ℕ) : ℝ) * (sch.L : ℝ) := by
          simpa [Hypergraph.honestUsers] using sch.HqCond_WSet_D ∅
        have hI0 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) = 0 := by
          rw [I2Cond_eq_sub]
          unfold HqCond at hpriv hW_D
          have hEq : H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (fun ω => (sch.XAll ω, sch.D ∅ ω)) =
              H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (sch.D ∅) := by
            have := hpriv.trans hW_D.symm
            exact (div_left_inj' (ne_of_gt hqpos)).mp this
          linarith
        have hsig_f : ∃ φ : (↥(Hypergraph.honestUsers (∅ : Finset (Fin 4))) → Fin sch.L → sch.F) → (Fin sch.L → sch.F),
            sch.Sigma A = φ ∘ sch.WSet (Hypergraph.honestUsers ∅) := by
          refine ⟨fun w l => ∑ k ∈ A, w ⟨k, by simp [Hypergraph.honestUsers]⟩ l, ?_⟩
          funext ω l; rfl
        rcases hsig_f with ⟨φ, hφ⟩
        have h2 : HqCond sch.q sch.dist (sch.Sigma A) (fun ω => (sch.XAll ω, sch.D ∅ ω)) =
            HqCond sch.q sch.dist (sch.Sigma A) (sch.D ∅) := by
          have hI_sig : I2Cond sch.dist (sch.Sigma A) sch.XAll (sch.D ∅) = 0 := by
            have hI_le' : I2Cond sch.dist (sch.Sigma A) sch.XAll (sch.D ∅) ≤
                I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) := by
              rw [hφ]
              exact i2Cond_comp_left_le sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) φ sch.XAll (sch.D ∅)
            exact le_antisymm (hI_le'.trans hI0.le) (I2Cond_nonneg _ _ _ _)
          unfold HqCond
          rw [I2Cond_eq_sub] at hI_sig
          congr 1; linarith
        have h3 : HqCond sch.q sch.dist (sch.Sigma A) (fun ω => (sch.XAll ω, sch.D ∅ ω)) ≤
            HqCond sch.q sch.dist (sch.Sigma A) (sch.XSet A) := by
          unfold HqCond
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
          have h3a : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XAll ω, sch.D ∅ ω)) ≤
              H2Cond sch.dist (sch.Sigma A) sch.XAll :=
            H2Cond_comp_right_le sch.dist (sch.Sigma A) (fun ω => (sch.XAll ω, sch.D ∅ ω)) Prod.fst
          have h3b : H2Cond sch.dist (sch.Sigma A) sch.XAll ≤
              H2Cond sch.dist (sch.Sigma A) (sch.XSet A) :=
            H2Cond_comp_right_le sch.dist (sch.Sigma A) sch.XAll (fun x (k : ↥A) => x k.1)
          exact h3a.trans h3b
        linarith
      have hle : HqCond sch.q sch.dist (sch.Sigma A) (sch.XSet A) ≤ (sch.L : ℝ) := by
        have h1 : HqCond sch.q sch.dist (sch.Sigma A) (sch.XSet A) ≤ Hq sch.q sch.dist (sch.Sigma A) := by
          unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
        have h2 : Hq sch.q sch.dist (sch.Sigma A) ≤ (sch.L : ℝ) := by
          unfold Hq
          have hc : H2 sch.dist (sch.Sigma A) ≤ Real.logb 2 (Fintype.card (Fin sch.L → sch.F)) :=
            H2_le_log2_card _ _
          have hcard : (Fintype.card (Fin sch.L → sch.F) : ℝ) = (sch.q : ℝ) ^ sch.L := by
            simp [SecAggScheme.q]
          rw [hcard, Real.logb_pow] at hc
          exact (div_le_iff₀ hqpos).mpr (by rw [Real.logb] at hc; unfold log2; linarith)
        linarith
      exact le_antisymm hle hge
    -- 2. Chain rule + decodability: `Hq(Sigma A | XSet A) + Hq(YSet A U2 | XSet A, Sigma A) = Hq(YSet A U2 | XSet A)`
    have hdec0_q : HqCond sch.q sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A U2 hA hsub ω)) = 0 :=
      hvalid.1 A U2 hA hsub hU2
    have hdec0 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A U2 hA hsub ω)) = 0 := by
      unfold HqCond at hdec0_q
      exact (div_eq_zero_iff.mp hdec0_q).resolve_right (ne_of_gt hqpos)
    have hchain1 := H2Cond_pair_left sch.dist (sch.Sigma A) (sch.YSet A U2 hA hsub) (sch.XSet A)
    have hchain2 := H2Cond_pair_left sch.dist (sch.YSet A U2 hA hsub) (sch.Sigma A) (sch.XSet A)
    have hswap : H2Cond sch.dist (fun ω => (sch.Sigma A ω, sch.YSet A U2 hA hsub ω)) (sch.XSet A) =
        H2Cond sch.dist (fun ω => (sch.YSet A U2 hA hsub ω, sch.Sigma A ω)) (sch.XSet A) :=
      H2Cond_left_eq_of_bij sch.dist _ _ (sch.XSet A) Prod.swap Prod.swap rfl rfl
    have hY_eq : HqCond sch.q sch.dist (sch.Sigma A) (sch.XSet A) +
        HqCond sch.q sch.dist (sch.YSet A U2 hA hsub) (fun ω => (sch.XSet A ω, sch.Sigma A ω)) =
        HqCond sch.q sch.dist (sch.YSet A U2 hA hsub) (sch.XSet A) := by
      unfold HqCond
      have hcomm : H2Cond sch.dist (sch.YSet A U2 hA hsub) (fun ω => (sch.Sigma A ω, sch.XSet A ω)) =
          H2Cond sch.dist (sch.YSet A U2 hA hsub) (fun ω => (sch.XSet A ω, sch.Sigma A ω)) :=
        H2Cond_eq_of_bij sch.dist _ _ _ Prod.swap Prod.swap rfl rfl
      have hcomm2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.YSet A U2 hA hsub ω, sch.XSet A ω)) =
          H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A U2 hA hsub ω)) :=
        H2Cond_eq_of_bij sch.dist _ _ _ Prod.swap Prod.swap rfl rfl
      rw [← add_div]
      congr 1
      linarith
    -- 3. Subadditivity: `Hq(YSet A U2 | XSet A) ≤ ∑ k ∈ U2, Hq(Y A k) ≤ 3 * (1/3) * L = L`
    have hY_le_L : HqCond sch.q sch.dist (sch.YSet A U2 hA hsub) (sch.XSet A) ≤ (sch.L : ℝ) := by
      have h2 : HqCond sch.q sch.dist (sch.YSet A U2 hA hsub) (sch.XSet A) ≤
          ∑ k : ↥U2, Hq sch.q sch.dist (sch.Y A hA k.1 (hsub k.2)) := by
        unfold HqCond Hq
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
        let fY : (k : ↥U2) → sch.Omega → sch.YType A hA k.1 := fun k ω => sch.Y A hA k.1 (hsub k.2) ω
        have hsub1 : H2Cond sch.dist (restrictTuple fY Finset.univ) (sch.XSet A) ≤
            ∑ k : ↥U2, H2Cond sch.dist (fY k) (sch.XSet A) :=
          H2Cond_restrict_le_sum sch.dist fY (sch.XSet A) Finset.univ
        have hbij : H2Cond sch.dist (sch.YSet A U2 hA hsub) (sch.XSet A) ≤
            H2Cond sch.dist (restrictTuple fY Finset.univ) (sch.XSet A) := by
          let proj : (∀ k : ↥(Finset.univ : Finset ↥U2), sch.YType A hA k.1.1) →
              (∀ k : ↥U2, sch.YType A hA k.1) := fun g k => g ⟨k, Finset.mem_univ k⟩
          have hfg : sch.YSet A U2 hA hsub = proj ∘ restrictTuple fY Finset.univ := rfl
          rw [hfg]
          exact H2Cond_comp_left_le sch.dist (restrictTuple fY Finset.univ) proj (sch.XSet A)
        calc H2Cond sch.dist (sch.YSet A U2 hA hsub) (sch.XSet A)
            ≤ ∑ k : ↥U2, H2Cond sch.dist (sch.Y A hA k.1 (hsub k.2)) (sch.XSet A) := hbij.trans hsub1
          _ ≤ ∑ k : ↥U2, H2 sch.dist (sch.Y A hA k.1 (hsub k.2)) :=
              Finset.sum_le_sum fun k _ => H2Cond_le _ _ _
      have h3 : ∑ k : ↥U2, Hq sch.q sch.dist (sch.Y A hA k.1 (hsub k.2)) ≤
          ∑ _k : ↥U2, (1 / 3 : ℝ) * (sch.L : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have := hach.2.2.1 A hA k.1 (hsub k.2)
        have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
        exact (div_le_iff₀ hLpos).mp this
      have h4 : ∑ _k : ↥U2, (1 / 3 : ℝ) * (sch.L : ℝ) = (sch.L : ℝ) := by
        simp [Finset.sum_const, hU2card]
      linarith
    have hnn : 0 ≤ HqCond sch.q sch.dist (sch.YSet A U2 hA hsub) (fun ω => (sch.XSet A ω, sch.Sigma A ω)) :=
      div_nonneg (H2Cond_nonneg _ _ _) (le_of_lt hqpos)
    linarith
  refine ⟨hpart1, fun A hA => ?_⟩
  by_cases hcard3 : A.card = 3
  · exact hpart1 A A hA Finset.Subset.rfl hcard3
  · -- `A.card = 4`, so `A = univ`
    have hA4 : A = Finset.univ := Finset.eq_univ_of_card A (by
      have hle := Finset.card_le_univ A
      rw [Fintype.card_fin] at hle ⊢
      omega)
    subst hA4
    have hnn : 0 ≤ HqCond sch.q sch.dist (sch.YSet Finset.univ Finset.univ hA Finset.Subset.rfl)
        (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) :=
      div_nonneg (H2Cond_nonneg _ _ _) (le_of_lt hqpos)
    refine le_antisymm ?_ hnn
    -- Subadditivity over `k ∈ Finset.univ`: each `k` lies in a size-3 subset `U2_k`
    have hsum : H2Cond sch.dist (sch.YSet Finset.univ Finset.univ hA Finset.Subset.rfl)
        (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) ≤
        ∑ k : ↥(Finset.univ : Finset (Fin 4)),
          H2Cond sch.dist (sch.Y Finset.univ hA k.1 (Finset.mem_univ _))
            (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) := by
      let fY : (k : ↥(Finset.univ : Finset (Fin 4))) → sch.Omega → sch.YType Finset.univ hA k.1 :=
        fun k ω => sch.Y Finset.univ hA k.1 (Finset.mem_univ _) ω
      have h1 := H2Cond_restrict_le_sum sch.dist fY
        (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) Finset.univ
      have h2 : H2Cond sch.dist (sch.YSet Finset.univ Finset.univ hA Finset.Subset.rfl)
          (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) ≤
          H2Cond sch.dist (restrictTuple fY Finset.univ)
            (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) := by
        let proj : (∀ k : ↥(Finset.univ : Finset ↥(Finset.univ : Finset (Fin 4))), sch.YType Finset.univ hA k.1.1) →
            (∀ k : ↥(Finset.univ : Finset (Fin 4)), sch.YType Finset.univ hA k.1) :=
          fun g k => g ⟨k, Finset.mem_univ k⟩
        have hfg : sch.YSet Finset.univ Finset.univ hA Finset.Subset.rfl = proj ∘ restrictTuple fY Finset.univ := rfl
        rw [hfg]
        exact H2Cond_comp_left_le sch.dist (restrictTuple fY Finset.univ) proj _
      exact h2.trans h1
    have hzero : ∀ k : ↥(Finset.univ : Finset (Fin 4)),
        H2Cond sch.dist (sch.Y Finset.univ hA k.1 (Finset.mem_univ _))
          (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) = 0 := by
      intro k
      let d : Fin 4 := if k.1 = 0 then 1 else 0
      have hkd : k.1 ≠ d := by dsimp [d]; split_ifs with h <;> intro heq <;> simp_all
      let U2 : Finset (Fin 4) := Finset.univ.erase d
      have hkU2 : k.1 ∈ U2 := Finset.mem_erase.mpr ⟨hkd, Finset.mem_univ _⟩
      have hU2card : U2.card = 3 := by simp [U2]
      have h0 := hpart1 Finset.univ U2 hA (Finset.subset_univ U2) hU2card
      unfold HqCond at h0
      have h0' : H2Cond sch.dist (sch.YSet Finset.univ U2 hA (Finset.subset_univ U2))
          (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hqpos)
      have hle : H2Cond sch.dist (sch.Y Finset.univ hA k.1 (Finset.mem_univ _))
          (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) ≤
          H2Cond sch.dist (sch.YSet Finset.univ U2 hA (Finset.subset_univ U2))
            (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) :=
        H2Cond_comp_left_le sch.dist (sch.YSet Finset.univ U2 hA (Finset.subset_univ U2))
          (fun f => f ⟨k.1, hkU2⟩) _
      exact le_antisymm (hle.trans h0'.le) (H2Cond_nonneg _ _ _)
    unfold HqCond
    refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hqpos)
    calc H2Cond sch.dist (sch.YSet Finset.univ Finset.univ hA Finset.Subset.rfl)
            (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω))
        ≤ ∑ k : ↥(Finset.univ : Finset (Fin 4)),
            H2Cond sch.dist (sch.Y Finset.univ hA k.1 (Finset.mem_univ _))
              (fun ω => (sch.XSet Finset.univ ω, sch.Sigma Finset.univ ω)) := hsum
      _ = 0 := Finset.sum_eq_zero fun k _ => hzero k

-- ============================================================================
-- Section 2: `K_4 - e` Rigidity at `(R_1, R_2) = (4/3, 1/3)`
-- ============================================================================

set_option maxHeartbeats 400000 in
/-- `K_4 - e` rigidity at `(R_1, R_2) = (4/3, 1/3)` (Theorem 9 Part 3):
    Every valid scheme on `diamondGraph` achieving `(4/3, 1/3)` satisfies the rigid
    independence and conditional-entropy identities for user 0 and user 1 (and by symmetry 2, 3). -/
theorem thm_diamond_rigidity (sch : SecAggScheme diamondGraph 3 0)
    (hvalid : sch.IsValid) {Re : ↥diamondGraph.edges → ℝ}
    (hach : sch.AchievesRates (4 / 3 : ℝ) (1 / 3 : ℝ) Re) :
    -- User 0 rigidity:
    (Hq sch.q sch.dist (sch.X 0) = (4 / 3 : ℝ) * sch.L) ∧
    (HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) = Hq sch.q sch.dist (sch.X 0)) ∧
    (HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 3)) = Hq sch.q sch.dist (sch.X 0)) ∧
    (HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) = (2 / 3 : ℝ) * sch.L) ∧
    (HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) = (2 / 3 : ℝ) * sch.L) ∧
    (HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) +
      HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) =
      HqCond sch.q sch.dist (sch.X 0) (sch.W 0)) ∧
    -- User 1 rigidity:
    (HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) = Hq sch.q sch.dist (sch.X 1)) ∧
    (HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) = (sch.L : ℝ)) ∧
    (HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) = (sch.L : ℝ)) ∧
    (∀ e ∈ ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges),
      HqCond sch.q sch.dist (sch.X 1)
        (fun ω => (sch.W 1 ω,
          restrictTuple (fun e' ω => sch.Z e' ω) (({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase e) ω)) ≤
      (2 / 3 : ℝ) * sch.L) := by
  classical
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hX0_le : Hq sch.q sch.dist (sch.X 0) ≤ (4 / 3 : ℝ) * sch.L := (div_le_iff₀ hLpos).mp (hach.2.1 0)
  have hX1_le : Hq sch.q sch.dist (sch.X 1) ≤ (4 / 3 : ℝ) * sch.L := (div_le_iff₀ hLpos).mp (hach.2.1 1)
  -- Helper: `Hq(X_v | W_v) = Hq(X_v)` by Round-1 privacy (`W_v ⊥ X_v`)
  have hW_indep_X : ∀ v : Fin 4, HqCond sch.q sch.dist (sch.X v) (sch.W v) = Hq sch.q sch.dist (sch.X v) := by
    intro v
    have hpriv := (sch.lem_prelim_round1_privacy hvalid (by omega) (by omega) ∅ (by simp)).2
    have hW_D : HqCond sch.q sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (sch.D ∅) =
        ((4 - (∅ : Finset (Fin 4)).card : ℕ) : ℝ) * (sch.L : ℝ) := by
      simpa [Hypergraph.honestUsers] using sch.HqCond_WSet_D ∅
    have hI0 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) = 0 := by
      rw [I2Cond_eq_sub]
      unfold HqCond at hpriv hW_D
      have hEq : H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (fun ω => (sch.XAll ω, sch.D ∅ ω)) =
          H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (sch.D ∅) :=
        (div_left_inj' (ne_of_gt hqpos)).mp (hpriv.trans hW_D.symm)
      linarith
    have hI_le1 : I2Cond sch.dist (sch.W v) sch.XAll (sch.D ∅) ≤
        I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) := by
      have hWv : sch.W v = (fun f : ↥(Hypergraph.honestUsers (∅ : Finset (Fin 4))) → Fin sch.L → sch.F =>
          f ⟨v, by simp [Hypergraph.honestUsers]⟩) ∘ sch.WSet (Hypergraph.honestUsers ∅) := rfl
      rw [hWv]
      exact i2Cond_comp_left_le sch.dist (sch.WSet (Hypergraph.honestUsers ∅))
        (fun f => f ⟨v, by simp [Hypergraph.honestUsers]⟩) sch.XAll (sch.D ∅)
    have hI_le2 : I2Cond sch.dist (sch.W v) (sch.X v) (sch.D ∅) ≤
        I2Cond sch.dist (sch.W v) sch.XAll (sch.D ∅) := by
      rw [I2Cond_eq_sub, I2Cond_eq_sub]
      have hfg : (fun ω => (sch.X v ω, sch.D ∅ ω)) =
          (fun p => (p.1 v, p.2)) ∘ (fun ω => (sch.XAll ω, sch.D ∅ ω)) := rfl
      have hcomp : H2Cond sch.dist (sch.W v) (fun ω => (sch.XAll ω, sch.D ∅ ω)) ≤
          H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.D ∅ ω)) := by
        rw [hfg]; exact H2Cond_comp_right_le sch.dist (sch.W v) (fun ω => (sch.XAll ω, sch.D ∅ ω)) (fun p => (p.1 v, p.2))
      linarith
    have hI_eq : I2Cond sch.dist (sch.W v) (sch.X v) (sch.D ∅) = 0 :=
      le_antisymm (hI_le2.trans (hI_le1.trans hI0.le)) (I2Cond_nonneg _ _ _ _)
    let d0val : (↥(∅ : Finset (Fin 4)) → Fin sch.L → sch.F) ×
        (∀ e : {e : ↥diamondGraph.edges // e.1 ∈ diamondGraph.colludingEdges ∅}, sch.KeyType e.1) :=
      (fun x => absurd x.2 (Finset.notMem_empty x.1),
       fun e => absurd e.2 (by simp [Hypergraph.colludingEdges]))
    have hDsub : ∀ ω : sch.Omega, sch.D ∅ ω = d0val := by
      intro ω; refine Prod.ext (funext fun x => absurd x.2 (Finset.notMem_empty x.1)) (funext fun e => ?_)
      exact absurd e.2 (by simp [Hypergraph.colludingEdges])
    have hI2_0 : H2 sch.dist (sch.W v) - H2Cond sch.dist (sch.W v) (sch.X v) = 0 := by
      rw [I2Cond_eq_sub] at hI_eq
      have h1 : H2Cond sch.dist (sch.W v) (sch.D ∅) = H2 sch.dist (sch.W v) := by
        have hle := H2Cond_le sch.dist (sch.W v) (sch.D ∅)
        have hge : H2 sch.dist (sch.W v) ≤ H2Cond sch.dist (sch.W v) (sch.D ∅) := by
          unfold H2Cond
          have h0 : H2 sch.dist (sch.D ∅) = 0 := by
            have hconst : sch.D ∅ = (fun _ : Unit => d0val) ∘ (fun _ : sch.Omega => ()) := by
              funext ω; exact hDsub ω
            have hle0 : H2 sch.dist (sch.D ∅) ≤ H2 sch.dist (fun _ : sch.Omega => ()) := by
              rw [hconst]; exact H2_comp_le sch.dist (fun _ : sch.Omega => ()) _
            have hunit : H2 sch.dist (fun _ : sch.Omega => ()) ≤ 0 := by
              have hc := H2_le_log2_card sch.dist (fun _ : sch.Omega => ())
              simpa [log2] using hc
            exact le_antisymm (hle0.trans hunit) (H2_nonneg _ _)
          have hpair : H2 sch.dist (sch.W v) ≤ H2 sch.dist (fun ω => (sch.W v ω, sch.D ∅ ω)) :=
            H2_comp_le sch.dist (fun ω => (sch.W v ω, sch.D ∅ ω)) Prod.fst
          linarith
        exact le_antisymm hle hge
      have h2 : H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.D ∅ ω)) =
          H2Cond sch.dist (sch.W v) (sch.X v) := by
        refine le_antisymm ?_ ?_
        · exact H2Cond_comp_right_le sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.D ∅ ω)) Prod.fst
        · have hfg : (fun ω => (sch.X v ω, sch.D ∅ ω)) =
              (fun x => (x, d0val)) ∘ sch.X v := by
            funext ω; exact Prod.ext rfl (hDsub ω)
          rw [hfg]
          exact H2Cond_comp_right_le sch.dist (sch.W v) (sch.X v) (fun x => (x, d0val))
      linarith
    have hchainW := H2Cond_chain sch.dist (sch.W v) (sch.X v)
    have hchainX := H2Cond_chain sch.dist (sch.X v) (sch.W v)
    have hswap := H2_pair_comm sch.dist (sch.W v) (sch.X v)
    unfold HqCond Hq; congr 1; linarith
  -- Helper: `Hq(X_v | W_v, Z_e) + Hq(W_v) = Hq(X_v | Z_e) + Hq(W_v | X_v, Z_e)` for any `Z_f`
  have hchain_WX : ∀ (v : Fin 4) {β : Type} [Fintype β] [DecidableEq β] (Zf : sch.Omega → β),
      H2Cond sch.dist (sch.W v) Zf = H2 sch.dist (sch.W v) →
      HqCond sch.q sch.dist (sch.X v) (fun ω => (sch.W v ω, Zf ω)) =
        HqCond sch.q sch.dist (sch.X v) Zf + HqCond sch.q sch.dist (sch.W v) (fun ω => (sch.X v ω, Zf ω)) - (sch.L : ℝ) := by
    intro v β _ _ Zf hWZf
    have h1 := H2Cond_pair_left sch.dist (sch.W v) (sch.X v) Zf
    have h2 := H2Cond_pair_left sch.dist (sch.X v) (sch.W v) Zf
    have hswap := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.W v ω, sch.X v ω))
      (fun ω => (sch.X v ω, sch.W v ω)) Zf Prod.swap Prod.swap rfl rfl
    have hWL : Hq sch.q sch.dist (sch.W v) = (sch.L : ℝ) := sch.Hq_W v
    unfold HqCond; unfold Hq at hWL
    rw [← hWL, ← add_div, ← sub_div]
    congr 1; linarith
  -- Helper: `W_v` is independent of any collection of keys `Z_{Eset}`
  have hW_indep_Z : ∀ (v : Fin 4) (Eset : Finset ↥diamondGraph.edges),
      H2Cond sch.dist (sch.W v) (restrictTuple (fun e ω => sch.Z e ω) Eset) = H2 sch.dist (sch.W v) := by
    intro v Eset
    have hind := I2Cond_piDist_eq_zero sch.primDist
      ({Sum.inl v} : Finset (Fin 4 ⊕ ↥diamondGraph.edges))
      (Eset.image Sum.inr) ∅
      (by intro x hx; simp at hx)
      (fun f => f ⟨Sum.inl v, Finset.mem_singleton_self _⟩)
      (fun f (e : ↥Eset) => f ⟨Sum.inr e.1, Finset.mem_image_of_mem Sum.inr e.2⟩)
    rw [I2Cond_eq_sub] at hind
    have hle := H2Cond_le sch.dist (sch.W v) (restrictTuple (fun e ω => sch.Z e ω) Eset)
    refine le_antisymm hle ?_
    have h1 : H2Cond (piDist sch.primDist) (sch.W v) (restrictTuple (fun i ω => ω i) ∅) = H2 sch.dist (sch.W v) :=
      SecAggScheme.H2Cond_empty_prim sch (sch.W v)
    have h2 : H2Cond (piDist sch.primDist) (sch.W v)
        (fun ω => (restrictTuple (fun e ω => sch.Z e ω) Eset ω, restrictTuple (fun i ω => ω i) ∅ ω)) =
        H2Cond sch.dist (sch.W v) (restrictTuple (fun e ω => sch.Z e ω) Eset) :=
      SecAggScheme.H2Cond_pair_empty_prim sch (sch.W v) (restrictTuple (fun e ω => sch.Z e ω) Eset)
    change H2Cond (piDist sch.primDist) (sch.W v) (restrictTuple (fun i ω => ω i) ∅) -
      H2Cond (piDist sch.primDist) (sch.W v)
        (fun ω => (restrictTuple (fun e ω => sch.Z e ω) Eset ω, restrictTuple (fun i ω => ω i) ∅ ω)) = 0 at hind
    linarith
  -- Helper: `H2Cond (W v) (Z e) = H2 (W v)` for single edge `e`
  have hW_indep_Z1 : ∀ (v : Fin 4) (e : ↥diamondGraph.edges),
      H2Cond sch.dist (sch.W v) (sch.Z e) = H2 sch.dist (sch.W v) := by
    intro v e
    have hle := H2Cond_le sch.dist (sch.W v) (sch.Z e)
    have hge : H2Cond sch.dist (sch.W v) (restrictTuple (fun e' ω => sch.Z e' ω) {e}) ≤
        H2Cond sch.dist (sch.W v) (sch.Z e) :=
      H2Cond_comp_right_le sch.dist (sch.W v) (restrictTuple (fun e' ω => sch.Z e' ω) {e})
        (fun f => f ⟨e, Finset.mem_singleton_self _⟩)
    linarith [hW_indep_Z v {e}]
  -- Helper: Keep-v on `diamondGraph` at `R2 = 1/3`
  have hkeep0_01 : HqCond sch.q sch.dist (sch.W 0) (fun ω => (sch.X 0 ω, sch.Z (dEdge 0) ω)) ≤ (1 / 3 : ℝ) * sch.L := by
    have hk := sch.keep_i_bound hvalid.1 ∅ 0 (by simp) {0, 1, 2} (by decide) (by decide)
    have hP : ((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)) \
        (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)).filter
          (fun e => e.1 ∩ {0, 1, 2} = {0})) = {dEdge 0} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> decide
    have hle1 : HqCond sch.q sch.dist (sch.W 0) (fun ω => (sch.X 0 ω, sch.Z (dEdge 0) ω)) ≤
        HqCond sch.q sch.dist (sch.W 0)
          (fun ω => (sch.X 0 ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω)
              (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)) \
                (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)).filter
                  (fun e => e.1 ∩ {0, 1, 2} = {0}))) ω)) := by
      unfold HqCond; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
      let d0val : (↥(∅ : Finset (Fin 4)) → Fin sch.L → sch.F) ×
          (∀ e : {e : ↥diamondGraph.edges // e.1 ∈ diamondGraph.colludingEdges ∅}, sch.KeyType e.1) :=
        (fun x => absurd x.2 (Finset.notMem_empty x.1),
         fun e => absurd e.2 (by simp [Hypergraph.colludingEdges]))
      have hDsub : ∀ ω : sch.Omega, sch.D ∅ ω = d0val := by
        intro ω; refine Prod.ext (funext fun x => absurd x.2 (Finset.notMem_empty x.1)) (funext fun e => ?_)
        exact absurd e.2 (by simp [Hypergraph.colludingEdges])
      have hfg : (fun ω => (sch.X 0 ω, sch.D ∅ ω,
          restrictTuple (fun e ω => sch.Z e ω)
            (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)) \
              (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)).filter
                (fun e => e.1 ∩ {0, 1, 2} = {0}))) ω)) =
          (fun p => (p.1, d0val,
            fun e => cast (congrArg sch.KeyType (Finset.mem_singleton.mp (by rw [← hP]; exact e.2)).symm) p.2)) ∘
          (fun ω => (sch.X 0 ω, sch.Z (dEdge 0) ω)) := by
        funext ω; refine Prod.ext rfl (Prod.ext (hDsub ω) ?_)
        funext e; have he : e.1 = dEdge 0 := Finset.mem_singleton.mp (by rw [← hP]; exact e.2)
        cases e with | mk e' he' => subst he; rfl
      rw [hfg]
      exact H2Cond_comp_right_le sch.dist (sch.W 0) (fun ω => (sch.X 0 ω, sch.Z (dEdge 0) ω)) _
    have hY0 : Hq sch.q sch.dist (sch.Y {0, 1, 2} (by decide) 0 (by decide)) ≤ (1 / 3 : ℝ) * sch.L :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 {0, 1, 2} (by decide) 0 (by decide))
    linarith
  have hkeep0_03 : HqCond sch.q sch.dist (sch.W 0) (fun ω => (sch.X 0 ω, sch.Z (dEdge 3) ω)) ≤ (1 / 3 : ℝ) * sch.L := by
    have hk := sch.keep_i_bound hvalid.1 ∅ 0 (by simp) {0, 2, 3} (by decide) (by decide)
    have hP : ((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)) \
        (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)).filter
          (fun e => e.1 ∩ {0, 2, 3} = {0})) = {dEdge 3} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> decide
    have hle1 : HqCond sch.q sch.dist (sch.W 0) (fun ω => (sch.X 0 ω, sch.Z (dEdge 3) ω)) ≤
        HqCond sch.q sch.dist (sch.W 0)
          (fun ω => (sch.X 0 ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω)
              (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)) \
                (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)).filter
                  (fun e => e.1 ∩ {0, 2, 3} = {0}))) ω)) := by
      unfold HqCond; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
      let d0val : (↥(∅ : Finset (Fin 4)) → Fin sch.L → sch.F) ×
          (∀ e : {e : ↥diamondGraph.edges // e.1 ∈ diamondGraph.colludingEdges ∅}, sch.KeyType e.1) :=
        (fun x => absurd x.2 (Finset.notMem_empty x.1),
         fun e => absurd e.2 (by simp [Hypergraph.colludingEdges]))
      have hDsub : ∀ ω : sch.Omega, sch.D ∅ ω = d0val := by
        intro ω; refine Prod.ext (funext fun x => absurd x.2 (Finset.notMem_empty x.1)) (funext fun e => ?_)
        exact absurd e.2 (by simp [Hypergraph.colludingEdges])
      have hfg : (fun ω => (sch.X 0 ω, sch.D ∅ ω,
          restrictTuple (fun e ω => sch.Z e ω)
            (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)) \
              (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1)).filter
                (fun e => e.1 ∩ {0, 2, 3} = {0}))) ω)) =
          (fun p => (p.1, d0val,
            fun e => cast (congrArg sch.KeyType (Finset.mem_singleton.mp (by rw [← hP]; exact e.2)).symm) p.2)) ∘
          (fun ω => (sch.X 0 ω, sch.Z (dEdge 3) ω)) := by
        funext ω; refine Prod.ext rfl (Prod.ext (hDsub ω) ?_)
        funext e; have he : e.1 = dEdge 3 := Finset.mem_singleton.mp (by rw [← hP]; exact e.2)
        cases e with | mk e' he' => subst he; rfl
      rw [hfg]
      exact H2Cond_comp_right_le sch.dist (sch.W 0) (fun ω => (sch.X 0 ω, sch.Z (dEdge 3) ω)) _
    have hY0 : Hq sch.q sch.dist (sch.Y {0, 2, 3} (by decide) 0 (by decide)) ≤ (1 / 3 : ℝ) * sch.L :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 {0, 2, 3} (by decide) 0 (by decide))
    linarith
  -- User 0 submodularity: `Hq(X_0 | W_0) ≤ Hq(X_0 | W_0, Z_{01}) + Hq(X_0 | W_0, Z_{03})`
  -- because `X_0` is deterministic given `(W_0, Z_{01}, Z_{03})`!
  have hX0_det : H2Cond sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω, sch.Z (dEdge 3) ω)) = 0 := by
    let φ : ((Fin sch.L → sch.F) × sch.KeyType (dEdge 0) × sch.KeyType (dEdge 3)) → sch.XType 0 :=
      fun p => sch.enc1 0 p.1 (fun e =>
        if h0 : e.1 = dEdge 0 then cast (congrArg sch.KeyType h0.symm) p.2.1
        else cast (congrArg sch.KeyType (by
          obtain ⟨i, hi⟩ := dEdge_bij.2 e.1
          have hm := e.2; rw [← hi] at hm
          fin_cases i
          · exact (h0 hi.symm).elim
          · simp [dEdge, diamondGraph] at hm
          · simp [dEdge, diamondGraph] at hm
          · exact hi
          · simp [dEdge, diamondGraph] at hm)) p.2.2)
    have hfg : sch.X 0 = φ ∘ (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω, sch.Z (dEdge 3) ω)) := by
      funext ω; simp only [SecAggScheme.X, Function.comp_apply, φ]
      congr 1; funext ⟨e', he'⟩
      obtain ⟨i, hi⟩ := dEdge_bij.2 e'
      have hm := he'; rw [← hi] at hm
      fin_cases i
      · subst hi; simp [SecAggScheme.ZUser]
      · simp [dEdge, diamondGraph] at hm
      · simp [dEdge, diamondGraph] at hm
      · subst hi; simp only [SecAggScheme.ZUser]; split_ifs with h
        · exact absurd h (by decide)
        · rfl
      · simp [dEdge, diamondGraph] at hm
    rw [hfg]
    exact H2Cond_zero_of_func sch.dist (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω, sch.Z (dEdge 3) ω)) φ
  have hX0_submod : HqCond sch.q sch.dist (sch.X 0) (sch.W 0) ≤
      HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) +
      HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) := by
    unfold HqCond; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
    have hZ01_indep : H2Cond sch.dist (sch.Z (dEdge 0)) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) =
        H2Cond sch.dist (sch.Z (dEdge 0)) (sch.W 0) := by
      have hind := I2Cond_piDist_eq_zero sch.primDist
        ({Sum.inr (dEdge 0)} : Finset (Fin 4 ⊕ ↥diamondGraph.edges))
        ({Sum.inl 0, Sum.inr (dEdge 3)} : Finset (Fin 4 ⊕ ↥diamondGraph.edges)) ∅
        (by
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert] at hx
          rcases hx with ⟨rfl, h2 | h2⟩
          · cases h2
          · exact absurd (Sum.inr.inj h2) (by decide))
        (fun f => f ⟨Sum.inr (dEdge 0), Finset.mem_singleton_self _⟩)
        (fun f => (f ⟨Sum.inl 0, by simp⟩, f ⟨Sum.inr (dEdge 3), by simp⟩))
      rw [I2Cond_eq_sub] at hind
      have h1 : H2Cond (piDist sch.primDist) (sch.Z (dEdge 0)) (restrictTuple (fun i ω => ω i) ∅) =
          H2 sch.dist (sch.Z (dEdge 0)) := SecAggScheme.H2Cond_empty_prim sch (sch.Z (dEdge 0))
      have h2 : H2Cond (piDist sch.primDist) (sch.Z (dEdge 0))
          (fun ω => ((sch.W 0 ω, sch.Z (dEdge 3) ω), restrictTuple (fun i ω => ω i) ∅ ω)) =
          H2Cond sch.dist (sch.Z (dEdge 0)) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) :=
        SecAggScheme.H2Cond_pair_empty_prim sch (sch.Z (dEdge 0)) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω))
      have hind' : H2Cond (piDist sch.primDist) (sch.Z (dEdge 0)) (restrictTuple (fun i ω => ω i) ∅) -
        H2Cond (piDist sch.primDist) (sch.Z (dEdge 0))
          (fun ω => ((sch.W 0 ω, sch.Z (dEdge 3) ω), restrictTuple (fun i ω => ω i) ∅ ω)) = 0 := hind
      have hle1 : H2Cond sch.dist (sch.Z (dEdge 0)) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) ≤
          H2Cond sch.dist (sch.Z (dEdge 0)) (sch.W 0) :=
        H2Cond_comp_right_le sch.dist (sch.Z (dEdge 0)) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) Prod.fst
      have hle2 := H2Cond_le sch.dist (sch.Z (dEdge 0)) (sch.W 0)
      linarith
    -- Chain rule on `(X_0, Z_{01}) | W_0` and `(X_0, Z_{01}) | (W_0, Z_{03})`:
    have hc1 := H2Cond_pair_left sch.dist (sch.X 0) (sch.Z (dEdge 0)) (sch.W 0)
    have hc2 := H2Cond_pair_left sch.dist (sch.Z (dEdge 0)) (sch.X 0) (sch.W 0)
    have hsw1 := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.X 0 ω, sch.Z (dEdge 0) ω))
      (fun ω => (sch.Z (dEdge 0) ω, sch.X 0 ω)) (sch.W 0) Prod.swap Prod.swap rfl rfl
    have hc3 := H2Cond_pair_left sch.dist (sch.X 0) (sch.Z (dEdge 0)) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω))
    have hc4 := H2Cond_pair_left sch.dist (sch.Z (dEdge 0)) (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω))
    have hsw2 := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.X 0 ω, sch.Z (dEdge 0) ω))
      (fun ω => (sch.Z (dEdge 0) ω, sch.X 0 ω)) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) Prod.swap Prod.swap rfl rfl
    have hmon : H2Cond sch.dist (sch.Z (dEdge 0)) (fun ω => (sch.X 0 ω, (sch.W 0 ω, sch.Z (dEdge 3) ω))) ≤
        H2Cond sch.dist (sch.Z (dEdge 0)) (fun ω => (sch.X 0 ω, sch.W 0 ω)) :=
      H2Cond_comp_right_le sch.dist (sch.Z (dEdge 0)) (fun ω => (sch.X 0 ω, (sch.W 0 ω, sch.Z (dEdge 3) ω)))
        (fun p => (p.1, p.2.1))
    have hX0_det' : H2Cond sch.dist (sch.X 0) (fun ω => (sch.Z (dEdge 0) ω, (sch.W 0 ω, sch.Z (dEdge 3) ω))) = 0 := by
      have hbij : H2Cond sch.dist (sch.X 0) (fun ω => (sch.Z (dEdge 0) ω, (sch.W 0 ω, sch.Z (dEdge 3) ω))) =
          H2Cond sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω, sch.Z (dEdge 3) ω)) :=
        H2Cond_eq_of_bij sch.dist _ _ _ (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) rfl rfl
      rw [hbij, hX0_det]
    have hcomm0 : H2Cond sch.dist (sch.X 0) (fun ω => (sch.Z (dEdge 0) ω, sch.W 0 ω)) =
        H2Cond sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) :=
      H2Cond_eq_of_bij sch.dist _ _ _ Prod.swap Prod.swap rfl rfl
    linarith
  -- Now combine for User 0!
  have hX0_01_le : HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) ≤ (2 / 3 : ℝ) * sch.L := by
    have hch := hchain_WX 0 (sch.Z (dEdge 0)) (hW_indep_Z1 0 (dEdge 0))
    have hcond : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) ≤ Hq sch.q sch.dist (sch.X 0) := by
      unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
    linarith
  have hX0_03_le : HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) ≤ (2 / 3 : ℝ) * sch.L := by
    have hch := hchain_WX 0 (sch.Z (dEdge 3)) (hW_indep_Z1 0 (dEdge 3))
    have hcond : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 3)) ≤ Hq sch.q sch.dist (sch.X 0) := by
      unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
    linarith
  -- Lower bound `Hq(X_0) ≥ (4/3) L` from `R1 + 2 R2 ≥ 2`? Even more directly:
  -- `Hq(X_0) = Hq(X_0 | W_0)` and `Hq(W_0 | X_0) = L` (Wait: `X_0` and `W_0` are independent).
  -- Actually `Hq(X_0) ≥ (4/3) L` follows from `f_0(E_0) = Hq(X_0 | W_0) ≥ 2 * (1 - R_2) * L`!
  -- Wait: `Hq(X_0) = Hq(X_0 | W_0)` is bounded below by `(4/3) L`:
  -- By `hX0_01_eq`? No, `Hq(W_0 | X_0, Z_{01}) ≤ (1/3) L`, AND `Hq(W_0 | X_0) = L`, so:
  -- `L - Hq(W_0 | X_0, Z_{01}) = I(W_0; Z_{01} | X_0) ≤ Hq(X_0 | W_0) - Hq(X_0 | W_0, Z_{01})`?
  -- Yes! `Hq(X_0 | W_0, Z_{01}) + L = Hq(X_0 | Z_{01}) + Hq(W_0 | X_0, Z_{01})`, so
  -- `Hq(X_0 | W_0) - Hq(X_0 | W_0, Z_{01}) ≥ Hq(X_0 | Z_{01}) - Hq(X_0 | W_0, Z_{01}) = L - Hq(W_0 | X_0, Z_{01}) ≥ (2/3) L`!
  -- Wait: `Hq(X_0 | W_0) = Hq(X_0) ≥ Hq(X_0 | Z_{01})`, so:
  -- `Hq(X_0 | W_0, Z_{03}) ≥ Hq(X_0 | W_0) - Hq(X_0 | W_0, Z_{01}) ≥ L - Hq(W_0 | X_0, Z_{01}) ≥ (2/3) L`!
  -- AND symmetrically `Hq(X_0 | W_0, Z_{01}) ≥ (2/3) L`!
  -- OH!! THAT'S SO CLEAN!! Look at that 3-line chain:
  have hX0_01_ge : (2 / 3 : ℝ) * sch.L ≤ HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) := by
    have hch := hchain_WX 0 (sch.Z (dEdge 3)) (hW_indep_Z1 0 (dEdge 3))
    have hcond : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 3)) ≤ Hq sch.q sch.dist (sch.X 0) := by
      unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
    linarith [hW_indep_X 0, hX0_submod, hkeep0_03]
  have hX0_03_ge : (2 / 3 : ℝ) * sch.L ≤ HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) := by
    have hch := hchain_WX 0 (sch.Z (dEdge 0)) (hW_indep_Z1 0 (dEdge 0))
    have hcond : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) ≤ Hq sch.q sch.dist (sch.X 0) := by
      unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
    linarith [hW_indep_X 0, hX0_submod, hkeep0_01]
  -- Every single User 0 identity now drops out by `linarith`!!
  have hX0_01_eq : HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) = (2 / 3 : ℝ) * sch.L :=
    le_antisymm hX0_01_le hX0_01_ge
  have hX0_03_eq : HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) = (2 / 3 : ℝ) * sch.L :=
    le_antisymm hX0_03_le hX0_03_ge
  have hX0_eq : Hq sch.q sch.dist (sch.X 0) = (4 / 3 : ℝ) * sch.L := by
    have hge : (4 / 3 : ℝ) * sch.L ≤ Hq sch.q sch.dist (sch.X 0) := by
      have hch := hchain_WX 0 (sch.Z (dEdge 0)) (hW_indep_Z1 0 (dEdge 0))
      have hcond : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) ≤ Hq sch.q sch.dist (sch.X 0) := by
        unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
      linarith [hkeep0_01, hX0_01_eq]
    exact le_antisymm hX0_le hge
  have hX0_indep_01 : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) = Hq sch.q sch.dist (sch.X 0) := by
    have hch := hchain_WX 0 (sch.Z (dEdge 0)) (hW_indep_Z1 0 (dEdge 0))
    have hcond : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) ≤ Hq sch.q sch.dist (sch.X 0) := by
      unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
    linarith [hkeep0_01, hX0_01_eq, hX0_eq]
  have hX0_indep_03 : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 3)) = Hq sch.q sch.dist (sch.X 0) := by
    have hch := hchain_WX 0 (sch.Z (dEdge 3)) (hW_indep_Z1 0 (dEdge 3))
    have hcond : HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 3)) ≤ Hq sch.q sch.dist (sch.X 0) := by
      unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
    linarith [hkeep0_03, hX0_03_eq, hX0_eq]
  have hX0_cond_indep :
      HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) +
      HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) =
      HqCond sch.q sch.dist (sch.X 0) (sch.W 0) := by
    rw [hX0_01_eq, hX0_03_eq, hW_indep_X 0, hX0_eq]; ring
  -- Now User 1 rigidity via `thm_separator_sm_comm` on `A = {0, 1, 2}`, `S = {1}`, `P 0 = {0}`, `P 1 = {2}`!
  have hsep1 : ∀ (E0r : Fin 2 → Finset ↥diamondGraph.edges),
      (∀ r1 r2 : Fin 2, r1 ≠ r2 → Disjoint (E0r r1) (E0r r2)) →
      E0r 0 ∪ E0r 1 = {dEdge 4} →
      HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) +
        Hq sch.q sch.dist (sch.Y {0, 1, 2} (by decide) 1 (by decide)) +
        HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω,
          restrictTuple (fun e ω => sch.Z e ω) (({dEdge 0, dEdge 1, dEdge 4} : Finset _) \ ({dEdge 0} ∪ E0r 0)) ω)) +
        HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω,
          restrictTuple (fun e ω => sch.Z e ω) (({dEdge 0, dEdge 1, dEdge 4} : Finset _) \ ({dEdge 1} ∪ E0r 1)) ω)) ≥
      3 * (sch.L : ℝ) := by
    intro E0r hE0disj hE0uni
    let P : Fin 2 → Finset (Fin 4) := ![{0}, {2}]
    let Esc : Finset ↥diamondGraph.edges :=
      (Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ ¬ Disjoint e.1 {1})
    have hE0_eq : (Finset.univ : Finset ↥diamondGraph.edges).filter
        (fun e => Disjoint e.1 ∅ ∧ ¬ Disjoint e.1 {1} ∧ ∀ r : Fin 2, Disjoint e.1 (P r)) = {dEdge 4} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.forall_fin_two, P]
      fin_cases i <;> decide
    have hE1_eq : Esc = {dEdge 0, dEdge 1, dEdge 4} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
      simp only [Esc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i <;> decide
    have hEr0_eq : Esc.filter (fun e => ¬ Disjoint e.1 (P 0)) = {dEdge 0} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
      simp only [Esc, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> decide
    have hEr1_eq : Esc.filter (fun e => ¬ Disjoint e.1 (P 1)) = {dEdge 1} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
      simp only [Esc, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> decide
    have hsm := thm_separator_sm_comm (by omega) (by omega) sch hvalid
      {0, 1, 2} ∅ {1} {1} (by decide) (by simp) (by decide) (by decide) Finset.Subset.rfl (by decide)
      (m := 2) (by omega) P
      (fun r => by fin_cases r <;> decide)
      (fun r1 r2 h => by fin_cases r1 <;> fin_cases r2 <;> simp_all [P])
      (by ext x; simp [Fin.exists_fin_two, P]; fin_cases x <;> decide)
      (fun e he _ r1 r2 hne => by
        obtain ⟨i, hi⟩ := dEdge_bij.2 ⟨e, he⟩
        have heq : e = (dEdge i).1 := congrArg Subtype.val hi.symm
        rw [heq]
        fin_cases r1 <;> fin_cases r2
        · exact absurd rfl hne
        · fin_cases i <;> decide
        · fin_cases i <;> decide
        · exact absurd rfl hne)
      E0r hE0disj
      (by rw [hE0_eq]; ext e; simp [Fin.exists_fin_two, ← hE0uni])
    dsimp only at hsm
    have hPsubA : ∀ r : Fin 2, P r ⊆ {0, 1, 2} := fun r x hx => by
      fin_cases r <;> (simp [P] at hx; subst hx; decide)
    let B := fun ω => (sch.D ∅ ω, fun r : Fin 2 => (sch.XSet (P r) ω,
      sch.YSet {0, 1, 2} (P r) (by decide) (hPsubA r) ω))
    -- Upper bound `Hq(U' | B) ≤ Hq(X_1 | X_0, X_2) + Hq(Y_1^{012})`
    have hU'_le : HqCond sch.q sch.dist
        (fun ω => (sch.XSet {1} ω, sch.YSet {0, 1, 2} {1} (by decide) (by decide) ω)) B ≤
        HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) +
        Hq sch.q sch.dist (sch.Y {0, 1, 2} (by decide) 1 (by decide)) := by
      unfold HqCond Hq; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
      have hsub := H2Cond_subadd_pair sch.dist (sch.XSet {1}) (sch.YSet {0, 1, 2} {1} (by decide) (by decide)) B
      have h1 : H2Cond sch.dist (sch.XSet {1}) B ≤
          H2Cond sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) := by
        have hX1eq : H2Cond sch.dist (sch.XSet {1}) B ≤ H2Cond sch.dist (sch.X 1) B := by
          let g1 : sch.XType 1 → (∀ k : ↥({1} : Finset (Fin 4)), sch.XType k.1) :=
            fun x k => cast (congrArg sch.XType (Finset.mem_singleton.mp k.2).symm) x
          have hfg : sch.XSet {1} = g1 ∘ sch.X 1 := by
            funext ω k; rcases k with ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; rfl
          rw [hfg]; exact H2Cond_comp_left_le sch.dist (sch.X 1) g1 B
        refine hX1eq.trans ?_
        have h0P : (0 : Fin 4) ∈ P 0 := by simp [P]
        have h2P : (2 : Fin 4) ∈ P 1 := by simp [P]
        let gB : ((↥(∅ : Finset (Fin 4)) → Fin sch.L → sch.F) ×
            (∀ e : {e : ↥diamondGraph.edges // e.1 ∈ diamondGraph.colludingEdges ∅}, sch.KeyType e.1)) ×
            (∀ r : Fin 2, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType {0, 1, 2} (by decide) k.1)) →
            sch.XType 0 × sch.XType 2 := fun p => ((p.2 0).1 ⟨0, h0P⟩, (p.2 1).1 ⟨2, h2P⟩)
        have hfg : (fun ω => (sch.X 0 ω, sch.X 2 ω)) = gB ∘ B := rfl
        rw [hfg]
        exact H2Cond_comp_right_le sch.dist (sch.X 1) B gB
      have h2 : H2Cond sch.dist (sch.YSet {0, 1, 2} {1} (by decide) (by decide)) B ≤
          H2 sch.dist (sch.Y {0, 1, 2} (by decide) 1 (by decide)) := by
        have hY1eq : H2 sch.dist (sch.YSet {0, 1, 2} {1} (by decide) (by decide)) ≤
            H2 sch.dist (sch.Y {0, 1, 2} (by decide) 1 (by decide)) := by
          let gY : sch.YType {0, 1, 2} (by decide) 1 →
              (∀ k : ↥({1} : Finset (Fin 4)), sch.YType {0, 1, 2} (by decide) k.1) :=
            fun y k => cast (by rcases k with ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; rfl) y
          have hfg : sch.YSet {0, 1, 2} {1} (by decide) (by decide) = gY ∘ sch.Y {0, 1, 2} (by decide) 1 (by decide) := by
            funext ω k; rcases k with ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; rfl
          rw [hfg]; exact H2_comp_le sch.dist _ gY
        exact (H2Cond_le _ _ _).trans hY1eq
      linarith
    -- Upper bound each `r ∈ Fin 2` term by dropping `B` and `Y_1^{012}`
    have hterm_le : ∀ r : Fin 2,
        HqCond sch.q sch.dist (sch.WSet {1})
          (fun ω =>
            (B ω, (sch.XSet {1} ω, sch.YSet {0, 1, 2} {1} (by decide) (by decide) ω),
             restrictTuple (fun e ω => sch.Z e ω) (Esc \ (Esc.filter (fun e => ¬ Disjoint e.1 (P r)) ∪ E0r r)) ω)) ≤
        HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω,
          restrictTuple (fun e ω => sch.Z e ω)
            (({dEdge 0, dEdge 1, dEdge 4} : Finset _) \ ((if r = 0 then {dEdge 0} else {dEdge 1}) ∪ E0r r)) ω)) := by
      intro r
      unfold HqCond; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
      let Cbig := fun ω =>
        (B ω, (sch.XSet {1} ω, sch.YSet {0, 1, 2} {1} (by decide) (by decide) ω),
         restrictTuple (fun e ω => sch.Z e ω) (Esc \ (Esc.filter (fun e => ¬ Disjoint e.1 (P r)) ∪ E0r r)) ω)
      have hW1 : H2Cond sch.dist (sch.WSet {1}) Cbig ≤ H2Cond sch.dist (sch.W 1) Cbig := by
        let g1 : (Fin sch.L → sch.F) → (↥({1} : Finset (Fin 4)) → Fin sch.L → sch.F) := fun w _ => w
        have hfg : sch.WSet {1} = g1 ∘ sch.W 1 := by
          funext ω k; rcases k with ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; rfl
        rw [hfg]; exact H2Cond_comp_left_le sch.dist (sch.W 1) g1 Cbig
      refine hW1.trans ?_
      have hset_eq : Esc \ (Esc.filter (fun e => ¬ Disjoint e.1 (P r)) ∪ E0r r) =
          ({dEdge 0, dEdge 1, dEdge 4} : Finset _) \ ((if r = 0 then {dEdge 0} else {dEdge 1}) ∪ E0r r) := by
        fin_cases r
        · simp [hE1_eq, hEr0_eq]
        · simp [hE1_eq, hEr1_eq]
      let gC : (((↥(∅ : Finset (Fin 4)) → Fin sch.L → sch.F) ×
            (∀ e : {e : ↥diamondGraph.edges // e.1 ∈ diamondGraph.colludingEdges ∅}, sch.KeyType e.1)) ×
            (∀ r' : Fin 2, (∀ k : ↥(P r'), sch.XType k.1) × (∀ k : ↥(P r'), sch.YType {0, 1, 2} (by decide) k.1))) ×
          ((∀ k : ↥({1} : Finset (Fin 4)), sch.XType k.1) × (∀ k : ↥({1} : Finset (Fin 4)), sch.YType {0, 1, 2} (by decide) k.1)) ×
          (∀ e : ↥(Esc \ (Esc.filter (fun e => ¬ Disjoint e.1 (P r)) ∪ E0r r)), sch.KeyType e.1) →
          sch.XType 1 ×
          (∀ e : ↥(({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges) \ ((if r = 0 then {dEdge 0} else {dEdge 1}) ∪ E0r r)),
            sch.KeyType e.1) :=
        fun p => (p.2.1.1 ⟨1, Finset.mem_singleton_self _⟩,
          fun e => p.2.2 ⟨e.1, by rw [hset_eq]; exact e.2⟩)
      have hfg : (fun ω => (sch.X 1 ω,
          restrictTuple (fun e ω => sch.Z e ω)
            (({dEdge 0, dEdge 1, dEdge 4} : Finset _) \ ((if r = 0 then {dEdge 0} else {dEdge 1}) ∪ E0r r)) ω)) =
          gC ∘ Cbig := rfl
      rw [hfg]
      exact H2Cond_comp_right_le sch.dist (sch.W 1) Cbig gC
    have hsm' := hsm
    rw [Fin.sum_univ_two] at hsm'
    have h0 := hterm_le 0; rw [if_pos rfl] at h0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h1 := hterm_le 1; rw [if_neg h10] at h1
    have hcard1 : ({1} : Finset (Fin 4)).card = 1 := by decide
    rw [hcard1] at hsm'
    norm_num at hsm'
    linarith
  -- Helper: Keep-1 on all three dropouts (`{1,2,3}`, `{0,1,3}`, `{0,1,2}`)
  have hkeep1 : ∀ (A : Finset (Fin 4)) (hA : A.card = 3) (h1A : (1 : Fin 4) ∈ A)
      (Erem : Finset ↥diamondGraph.edges),
      ((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (1 : Fin 4) ∈ e.1)) \
        (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (1 : Fin 4) ∈ e.1)).filter
          (fun e => e.1 ∩ A = {1})) = Erem →
      HqCond sch.q sch.dist (sch.W 1)
        (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) Erem ω)) ≤ (1 / 3 : ℝ) * sch.L := by
    intro A hA h1A Erem hErem
    have hk := sch.keep_i_bound hvalid.1 ∅ 1 (by simp) A hA (by simp [h1A])
    have hY1 : Hq sch.q sch.dist (sch.Y A (le_of_eq hA.symm) 1 h1A) ≤ (1 / 3 : ℝ) * sch.L :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 A (le_of_eq hA.symm) 1 h1A)
    have hle1 : HqCond sch.q sch.dist (sch.W 1)
        (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) Erem ω)) ≤
        HqCond sch.q sch.dist (sch.W 1)
          (fun ω => (sch.X 1 ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω)
              (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (1 : Fin 4) ∈ e.1)) \
                (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (1 : Fin 4) ∈ e.1)).filter
                  (fun e => e.1 ∩ A = {1}))) ω)) := by
      unfold HqCond; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
      let d0val : (↥(∅ : Finset (Fin 4)) → Fin sch.L → sch.F) ×
          (∀ e : {e : ↥diamondGraph.edges // e.1 ∈ diamondGraph.colludingEdges ∅}, sch.KeyType e.1) :=
        (fun x => absurd x.2 (Finset.notMem_empty x.1),
         fun e => absurd e.2 (by simp [Hypergraph.colludingEdges]))
      have hDsub : ∀ ω : sch.Omega, sch.D ∅ ω = d0val := by
        intro ω; refine Prod.ext (funext fun x => absurd x.2 (Finset.notMem_empty x.1)) (funext fun e => ?_)
        exact absurd e.2 (by simp [Hypergraph.colludingEdges])
      have hfg : (fun ω => (sch.X 1 ω, sch.D ∅ ω,
          restrictTuple (fun e ω => sch.Z e ω)
            (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (1 : Fin 4) ∈ e.1)) \
              (((Finset.univ : Finset ↥diamondGraph.edges).filter (fun e => Disjoint e.1 ∅ ∧ (1 : Fin 4) ∈ e.1)).filter
                (fun e => e.1 ∩ A = {1}))) ω)) =
          (fun p => (p.1, d0val,
            fun e => p.2 ⟨e.1, hErem ▸ e.2⟩)) ∘
          (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) Erem ω)) := by
        funext ω; refine Prod.ext rfl (Prod.ext (hDsub ω) ?_); funext e; rfl
      rw [hfg]
      exact H2Cond_comp_right_le sch.dist (sch.W 1) _ _
    linarith
  have hkeep1_013 : HqCond sch.q sch.dist (sch.W 1)
      (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 0, dEdge 4} ω)) ≤ (1 / 3 : ℝ) * sch.L := by
    refine hkeep1 {0, 1, 3} (by decide) (by decide) {dEdge 0, dEdge 4} ?_
    ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> decide
  have hkeep1_123 : HqCond sch.q sch.dist (sch.W 1)
      (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 1, dEdge 4} ω)) ≤ (1 / 3 : ℝ) * sch.L := by
    refine hkeep1 {1, 2, 3} (by decide) (by decide) {dEdge 1, dEdge 4} ?_
    ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> decide
  have hkeep1_012 : HqCond sch.q sch.dist (sch.W 1)
      (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 0, dEdge 1} ω)) ≤ (1 / 3 : ℝ) * sch.L := by
    refine hkeep1 {0, 1, 2} (by decide) (by decide) {dEdge 0, dEdge 1} ?_
    ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> decide
  -- Apply `hsep1` with `E0r = ![{dEdge 4}, ∅]` and `E0r = ![∅, {dEdge 4}]`!
  have hY1_le : Hq sch.q sch.dist (sch.Y {0, 1, 2} (by decide) 1 (by decide)) ≤ (1 / 3 : ℝ) * sch.L :=
    (div_le_iff₀ hLpos).mp (hach.2.2.1 {0, 1, 2} (by decide) 1 (by decide))
  have hX1_cond_le : HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) ≤ Hq sch.q sch.dist (sch.X 1) := by
    unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
  have hW1_Z12_le : HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) ≤ (sch.L : ℝ) := by
    have h1 := H2Cond_le sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω))
    have hWL := sch.Hq_W 1
    unfold HqCond; unfold Hq at hWL
    rw [← hWL]; exact div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
  have hW1_Z01_le : HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) ≤ (sch.L : ℝ) := by
    have h1 := H2Cond_le sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω))
    have hWL := sch.Hq_W 1
    unfold HqCond; unfold Hq at hWL
    rw [← hWL]; exact div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
  -- Choice 1: `E0r = ![{dEdge 4}, ∅]` gives `{dEdge 1}` and `{dEdge 0, dEdge 4}`
  have hsep_c1 : HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) +
      Hq sch.q sch.dist (sch.Y {0, 1, 2} (by decide) 1 (by decide)) +
      HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) +
      HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 0, dEdge 4} ω)) ≥
      3 * (sch.L : ℝ) := by
    have hs := hsep1 ![{dEdge 4}, ∅]
      (fun r1 r2 h => by fin_cases r1 <;> fin_cases r2 <;> simp_all)
      (by simp)
    have hE0 : (![{dEdge 4}, ∅] : Fin 2 → Finset ↥diamondGraph.edges) 0 = {dEdge 4} := rfl
    have hE1 : (![{dEdge 4}, ∅] : Fin 2 → Finset ↥diamondGraph.edges) 1 = ∅ := rfl
    have hS0 : ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges) \ ({dEdge 0} ∪ {dEdge 4}) = {dEdge 1} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e; fin_cases i <;> decide
    have hS1 : ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges) \ ({dEdge 1} ∪ ∅) = {dEdge 0, dEdge 4} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e; fin_cases i <;> decide
    rw [hE0, hE1, hS0, hS1] at hs
    have heq_single : HqCond sch.q sch.dist (sch.W 1)
        (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 1} ω)) ≤
        HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) := by
      unfold HqCond; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
      have hfg : (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) =
          (fun p : sch.XType 1 × (∀ e : ↥({dEdge 1} : Finset ↥diamondGraph.edges), sch.KeyType e.1) =>
            (p.1, p.2 ⟨dEdge 1, Finset.mem_singleton_self _⟩)) ∘
          (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 1} ω)) := rfl
      rw [hfg]
      exact H2Cond_comp_right_le sch.dist (sch.W 1)
        (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 1} ω))
        (fun p => (p.1, p.2 ⟨dEdge 1, Finset.mem_singleton_self _⟩))
    linarith
  -- Choice 2: `E0r = ![∅, {dEdge 4}]` gives `{dEdge 1, dEdge 4}` and `{dEdge 0}`
  have hsep_c2 : HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) +
      Hq sch.q sch.dist (sch.Y {0, 1, 2} (by decide) 1 (by decide)) +
      HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 1, dEdge 4} ω)) +
      HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) ≥
      3 * (sch.L : ℝ) := by
    have hs := hsep1 ![∅, {dEdge 4}]
      (fun r1 r2 h => by fin_cases r1 <;> fin_cases r2 <;> simp_all)
      (by simp)
    have hE0 : (![∅, {dEdge 4}] : Fin 2 → Finset ↥diamondGraph.edges) 0 = ∅ := rfl
    have hE1 : (![∅, {dEdge 4}] : Fin 2 → Finset ↥diamondGraph.edges) 1 = {dEdge 4} := rfl
    have hS0 : ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges) \ ({dEdge 0} ∪ ∅) = {dEdge 1, dEdge 4} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e; fin_cases i <;> decide
    have hS1 : ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges) \ ({dEdge 1} ∪ {dEdge 4}) = {dEdge 0} := by
      ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e; fin_cases i <;> decide
    rw [hE0, hE1, hS0, hS1] at hs
    have heq_single : HqCond sch.q sch.dist (sch.W 1)
        (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 0} ω)) ≤
        HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) := by
      unfold HqCond; refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
      have hfg : (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) =
          (fun p : sch.XType 1 × (∀ e : ↥({dEdge 0} : Finset ↥diamondGraph.edges), sch.KeyType e.1) =>
            (p.1, p.2 ⟨dEdge 0, Finset.mem_singleton_self _⟩)) ∘
          (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 0} ω)) := rfl
      rw [hfg]
      exact H2Cond_comp_right_le sch.dist (sch.W 1)
        (fun ω => (sch.X 1 ω, restrictTuple (fun e ω => sch.Z e ω) {dEdge 0} ω))
        (fun p => (p.1, p.2 ⟨dEdge 0, Finset.mem_singleton_self _⟩))
    linarith
  have hX1_indep : HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) = Hq sch.q sch.dist (sch.X 1) := by
    linarith only [hsep_c1, hX1_le, hX1_cond_le, hY1_le, hW1_Z12_le, hkeep1_013]
  have hW1_Z12_eq : HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) = (sch.L : ℝ) := by
    linarith only [hsep_c1, hX1_le, hX1_cond_le, hY1_le, hW1_Z12_le, hkeep1_013]
  have hW1_Z01_eq : HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) = (sch.L : ℝ) := by
    linarith only [hsep_c2, hX1_le, hX1_cond_le, hY1_le, hW1_Z01_le, hkeep1_123]
  -- Finally: for each `e ∈ {dEdge 0, dEdge 1, dEdge 4}`, `Hq(X_1 | W_1, Z_{E_1 \ {e}}) ≤ (2/3) L`
  have hX1_erase : ∀ e ∈ ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges),
      HqCond sch.q sch.dist (sch.X 1)
        (fun ω => (sch.W 1 ω,
          restrictTuple (fun e' ω => sch.Z e' ω) (({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase e) ω)) ≤
      (2 / 3 : ℝ) * sch.L := by
    intro e he
    have hch := hchain_WX 1 (restrictTuple (fun e' ω => sch.Z e' ω)
      (({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase e)) (hW_indep_Z 1 _)
    have hcond : HqCond sch.q sch.dist (sch.X 1)
        (restrictTuple (fun e' ω => sch.Z e' ω) (({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase e)) ≤
        Hq sch.q sch.dist (sch.X 1) := by
      unfold HqCond Hq; exact div_le_div_of_nonneg_right (H2Cond_le _ _ _) (le_of_lt hqpos)
    have hkeep_e : HqCond sch.q sch.dist (sch.W 1)
        (fun ω => (sch.X 1 ω,
          restrictTuple (fun e' ω => sch.Z e' ω) (({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase e) ω)) ≤
        (1 / 3 : ℝ) * sch.L := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · have hEq : ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase (dEdge 0) = {dEdge 1, dEdge 4} := by
          ext e'; obtain ⟨i, rfl⟩ := dEdge_bij.2 e'; fin_cases i <;> decide
        rw [hEq]; exact hkeep1_123
      · have hEq : ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase (dEdge 1) = {dEdge 0, dEdge 4} := by
          ext e'; obtain ⟨i, rfl⟩ := dEdge_bij.2 e'; fin_cases i <;> decide
        rw [hEq]; exact hkeep1_013
      · have hEq : ({dEdge 0, dEdge 1, dEdge 4} : Finset ↥diamondGraph.edges).erase (dEdge 4) = {dEdge 0, dEdge 1} := by
          ext e'; obtain ⟨i, rfl⟩ := dEdge_bij.2 e'; fin_cases i <;> decide
        rw [hEq]; exact hkeep1_012
    linarith only [hch, hcond, hkeep_e, hX1_le]
  exact ⟨hX0_eq, hX0_indep_01, hX0_indep_03, hX0_01_eq, hX0_03_eq, hX0_cond_indep,
    hX1_indep, hW1_Z12_eq, hW1_Z01_eq, hX1_erase⟩

-- ============================================================================
-- Section 3: Canonical `L = 3` Coordinate-Plane Family & `char ≠ 2` Leak
-- ============================================================================

private lemma ovec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- Canonical `L = 3` coordinate-plane Round-1 messages on `K_4 - e` (Theorem 9 Part 3)
    parameterized by `(μ1, ν1, μ3, ν3) ∈ F^4`. -/
structure DiamondCanonicalInputs (F : Type) where
  w : Fin 4 → Fin 3 → F
  a0 : F
  ap0 : F
  q01 : F
  b2 : F
  bp2 : F
  r12 : F
  c2 : F
  cp2 : F
  r23 : F
  d0 : F
  dp0 : F
  q03 : F
  s13 : F
  s31 : F
  t13 : F

/-- Evaluate the canonical `L = 3` Round-1 symbols `(X_0, X_1, X_2, X_3)` at parameters
    `(μ1, ν1, μ3, ν3)` and inputs `I`. -/
abbrev diamondCanonX0 {F : Type} [Field F] (I : DiamondCanonicalInputs F) : Fin 4 → F :=
  ![I.w 0 1 + I.a0, I.w 0 2 + I.ap0, -(I.w 0 0 + I.w 0 1 + I.w 0 2) + I.d0, I.w 0 2 + I.dp0]

abbrev diamondCanonX2 {F : Type} [Field F] (I : DiamondCanonicalInputs F) : Fin 4 → F :=
  ![I.w 2 1 + I.b2, I.w 2 0 + I.bp2, -(I.w 2 0 + I.w 2 1 + I.w 2 2) + I.c2, I.w 2 0 + I.cp2]

abbrev diamondCanonX1 {F : Type} [Field F] (μ1 ν1 : F) (I : DiamondCanonicalInputs F) : Fin 4 → F :=
  ![I.w 1 0 - I.bp2 + I.q01, I.w 1 2 - I.ap0 + I.r12,
    -(I.w 1 0 + I.w 1 1 + I.w 1 2) + I.s13, I.w 1 0 + μ1 * I.q01 + ν1 * I.ap0 + I.t13]

abbrev diamondCanonX3 {F : Type} [Field F] (μ3 ν3 : F) (I : DiamondCanonicalInputs F) : Fin 4 → F :=
  ![I.w 3 0 - I.cp2 + I.q03, I.w 3 2 - I.dp0 + I.r23,
    -(I.w 3 0 + I.w 3 1 + I.w 3 2) + I.s31, I.w 3 0 + μ3 * I.q03 + ν3 * I.dp0 - I.t13]

/-- Theorem 9 Part 3 (Canonical `L = 3` `char ≠ 2` algebraic leak):
    In the canonical `L = 3` coordinate-plane family on `K_4 - e`, if there exist scalars
    `α0, α1, α3, β0, β1, β3 ∈ F` decoding `w_{1,2} + w_{3,2}` on `{1, 2, 3}` from
    `(X_1[0,1,3], X_3[0,1,3])` with zero `(e_{01}, e_{03}, e_{13})` key residual, then
    there exists `γ ≠ 0` such that `ν1 = ν3 = γ⁻¹`, `μ1 = μ3 = 1`, and identically
      `(X_2[1] + X_2[3]) + γ⁻¹ * (X_0[1] + X_0[3]) - (X_1[3] - X_1[0]) - (X_3[3] - X_3[0]) = 2 * (w_{2,0} + γ⁻¹ * w_{0,2})`,
    which is a nonzero Round-1 leak whenever `char(F) ≠ 2` (`[NeZero (2 : F)]`). -/
theorem thm_diamond_canonical_char_ne2_leak (F : Type) [Field F]
    (μ1 ν1 μ3 ν3 : F)
    (α0 α1 α3 β0 β1 β3 : F)
    (hdec123 : ∀ I : DiamondCanonicalInputs F,
      ∃ r_e12_e23 : F,
        -- `(r_e12_e23)` depends only on `b'2, r12, c'2, r23` (no `w`, no `e01/e03/e13` keys)
        (∀ I' : DiamondCanonicalInputs F,
          I'.bp2 = I.bp2 → I'.r12 = I.r12 → I'.cp2 = I.cp2 → I'.r23 = I.r23 →
          α0 * diamondCanonX1 μ1 ν1 I' 0 + α1 * diamondCanonX1 μ1 ν1 I' 1 + α3 * diamondCanonX1 μ1 ν1 I' 3 +
          β0 * diamondCanonX3 μ3 ν3 I' 0 + β1 * diamondCanonX3 μ3 ν3 I' 1 + β3 * diamondCanonX3 μ3 ν3 I' 3 =
          I'.w 1 2 + I'.w 3 2 + r_e12_e23)) :
    (∃ γ : F, γ ≠ 0 ∧ ν1 = γ⁻¹ ∧ ν3 = γ⁻¹ ∧ μ1 = 1 ∧ μ3 = 1 ∧
      ∀ I : DiamondCanonicalInputs F,
        (diamondCanonX2 I 1 + diamondCanonX2 I 3) +
        γ⁻¹ * (diamondCanonX0 I 1 + diamondCanonX0 I 3) -
        (diamondCanonX1 μ1 ν1 I 3 - diamondCanonX1 μ1 ν1 I 0) -
        (diamondCanonX3 μ3 ν3 I 3 - diamondCanonX3 μ3 ν3 I 0) =
        2 * (I.w 2 0 + γ⁻¹ * I.w 0 2)) ∧
    (∀ [NeZero (2 : F)], ∃ γ : F, ∃ I : DiamondCanonicalInputs F,
      (diamondCanonX2 I 1 + diamondCanonX2 I 3) +
      γ⁻¹ * (diamondCanonX0 I 1 + diamondCanonX0 I 3) -
      (diamondCanonX1 μ1 ν1 I 3 - diamondCanonX1 μ1 ν1 I 0) -
      (diamondCanonX3 μ3 ν3 I 3 - diamondCanonX3 μ3 ν3 I 0) ≠ 0) := by
  let I0 : DiamondCanonicalInputs F :=
    ⟨fun _ _ => 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  obtain ⟨r0, hr0⟩ := hdec123 I0
  have hr0_eq : r0 = 0 := by
    have h := hr0 I0 rfl rfl rfl rfl
    simp [I0, diamondCanonX1, diamondCanonX3] at h
    exact h.symm
  have heval : ∀ I : DiamondCanonicalInputs F,
      I.bp2 = 0 → I.r12 = 0 → I.cp2 = 0 → I.r23 = 0 →
      α0 * (I.w 1 0 + I.q01) + α1 * (I.w 1 2 - I.ap0) + α3 * (I.w 1 0 + μ1 * I.q01 + ν1 * I.ap0 + I.t13) +
      β0 * (I.w 3 0 + I.q03) + β1 * (I.w 3 2 - I.dp0) + β3 * (I.w 3 0 + μ3 * I.q03 + ν3 * I.dp0 - I.t13) =
      I.w 1 2 + I.w 3 2 := by
    intro I h1 h2 h3 h4
    have h := hr0 I h1 h2 h3 h4
    simp only [diamondCanonX1, diamondCanonX3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ovec4_3, Matrix.head_cons, h1, h2, h3, h4, sub_zero, add_zero, hr0_eq] at h
    exact h
  have hα1 : α1 = 1 := by
    have h := heval { I0 with w := fun k l => if k = 1 ∧ l = 2 then 1 else 0 } rfl rfl rfl rfl
    simpa [I0] using h
  have hβ1 : β1 = 1 := by
    have h := heval { I0 with w := fun k l => if k = 3 ∧ l = 2 then 1 else 0 } rfl rfl rfl rfl
    simpa [I0] using h
  have hα0 : α0 = -α3 := by
    have h := heval { I0 with w := fun k l => if k = 1 ∧ l = 0 then 1 else 0 } rfl rfl rfl rfl
    simp [I0] at h; linear_combination h
  have hβ0 : β0 = -β3 := by
    have h := heval { I0 with w := fun k l => if k = 3 ∧ l = 0 then 1 else 0 } rfl rfl rfl rfl
    simp [I0] at h; linear_combination h
  have hγ : α3 = β3 := by
    have h := heval { I0 with t13 := 1 } rfl rfl rfl rfl
    simp [I0] at h; linear_combination h
  have hν1 : α3 * ν1 = 1 := by
    have h := heval { I0 with ap0 := 1 } rfl rfl rfl rfl
    simp [I0, hα1] at h; linear_combination h
  have hν3 : β3 * ν3 = 1 := by
    have h := heval { I0 with dp0 := 1 } rfl rfl rfl rfl
    simp [I0, hβ1] at h; linear_combination h
  have hγne : α3 ≠ 0 := by intro h0; rw [h0, zero_mul] at hν1; exact zero_ne_one hν1
  have hν1_eq : ν1 = α3⁻¹ := by rw [← inv_mul_cancel_left₀ hγne ν1, hν1, mul_one]
  have hν3_eq : ν3 = α3⁻¹ := by rw [← hγ] at hν3; rw [← inv_mul_cancel_left₀ hγne ν3, hν3, mul_one]
  have hμ1 : μ1 = 1 := by
    have h := heval { I0 with q01 := 1 } rfl rfl rfl rfl
    simp [I0, hα0] at h
    have hfac : α3 * (μ1 - 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hγne)
  have hμ3 : μ3 = 1 := by
    have h := heval { I0 with q03 := 1 } rfl rfl rfl rfl
    simp [I0, hβ0, ← hγ] at h
    have hfac : α3 * (μ3 - 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hγne)
  have hleak : ∀ I : DiamondCanonicalInputs F,
      (diamondCanonX2 I 1 + diamondCanonX2 I 3) +
      α3⁻¹ * (diamondCanonX0 I 1 + diamondCanonX0 I 3) -
      (diamondCanonX1 μ1 ν1 I 3 - diamondCanonX1 μ1 ν1 I 0) -
      (diamondCanonX3 μ3 ν3 I 3 - diamondCanonX3 μ3 ν3 I 0) =
      2 * (I.w 2 0 + α3⁻¹ * I.w 0 2) := by
    intro I
    simp only [diamondCanonX0, diamondCanonX1, diamondCanonX2, diamondCanonX3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ovec4_3, Matrix.head_cons,
      hμ1, hμ3, hν1_eq, hν3_eq]
    ring
  refine ⟨⟨α3, hγne, hν1_eq, hν3_eq, hμ1, hμ3, hleak⟩, ?_⟩
  intro _
  refine ⟨α3, { I0 with w := fun k l => if k = 2 ∧ l = 0 then 1 else 0 }, ?_⟩
  rw [hleak]
  simp [I0, NeZero.ne (2 : F)]

-- ============================================================================
-- Section 4: Explicit `ZMod 2` `(4, 4, 4, 4)` Size-3 Scheme & `A = [4]` Obstruction
-- ============================================================================

/-- Round-1 encoder for the `ZMod 2` `(4, 4, 4, 4)` size-3 scheme (`L = 3`, `R_e = 1`, 15 keys)
    from Appendix C.3 item 3 (`q'03 := q03 + d'0`, `r'23 := r23 + c'2`, dropping `X_3[4]`). -/
abbrev dF2_enc1 (k : Fin 4) (w : Fin 3 → ZMod 2)
    (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 3 → ZMod 2) : Fin 4 → ZMod 2 :=
  let w3 := w 0 + w 1 + w 2
  match k with
  | 0 =>
    let a0 := getDK z 0 (by decide) 0
    let ap0 := getDK z 0 (by decide) 1
    let d0 := getDK z 3 (by decide) 0
    let dp0 := getDK z 3 (by decide) 1
    ![w 1 + a0, w 2 + ap0, w3 + d0, w 2 + dp0]
  | 1 =>
    let ap0 := getDK z 0 (by decide) 1
    let q01 := getDK z 0 (by decide) 2
    let bp2 := getDK z 1 (by decide) 1
    let r12 := getDK z 1 (by decide) 2
    let s13 := getDK z 4 (by decide) 0
    let t13 := getDK z 4 (by decide) 2
    ![w 0 + bp2 + q01, w 2 + ap0 + r12, w3 + s13, w 0 + q01 + ap0 + t13]
  | 2 =>
    let b2 := getDK z 1 (by decide) 0
    let bp2 := getDK z 1 (by decide) 1
    let c2 := getDK z 2 (by decide) 0
    let cp2 := getDK z 2 (by decide) 1
    ![w 1 + b2, w 0 + bp2, w3 + c2, w 0 + cp2]
  | 3 =>
    let cp2 := getDK z 2 (by decide) 1
    let r23 := getDK z 2 (by decide) 2
    let dp0 := getDK z 3 (by decide) 1
    let q03 := getDK z 3 (by decide) 2
    let s31 := getDK z 4 (by decide) 1
    let t13 := getDK z 4 (by decide) 2
    ![w 0 + cp2 + q03, w 2 + dp0 + r23, w 1 + s31, w 0 + q03 + dp0 + t13]

/-- Round-2 encoder for the four size-3 dropouts of the `ZMod 2` `(4,4,4,4)` scheme. -/
abbrev dF2_enc2 (U1 : Finset (Fin 4)) (k : Fin 4)
    (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 3 → ZMod 2) : Fin 1 → ZMod 2 :=
  fun _ =>
    match k with
    | 0 =>
      let a0 := getDK z 0 (by decide) 0
      let ap0 := getDK z 0 (by decide) 1
      let q01 := getDK z 0 (by decide) 2
      let d0 := getDK z 3 (by decide) 0
      let dp0 := getDK z 3 (by decide) 1
      let q03 := getDK z 3 (by decide) 2
      let m0 := a0 + ap0 + d0
      if U1 = {0, 1, 2} then m0 + q01
      else if U1 = {0, 2, 3} then m0 + q03
      else if U1 = {0, 1, 3} then m0 + q01 + ap0 + q03 + dp0
      else 0
    | 1 =>
      let a0 := getDK z 0 (by decide) 0
      let ap0 := getDK z 0 (by decide) 1
      let q01 := getDK z 0 (by decide) 2
      let b2 := getDK z 1 (by decide) 0
      let bp2 := getDK z 1 (by decide) 1
      let r12 := getDK z 1 (by decide) 2
      let s13 := getDK z 4 (by decide) 0
      let s31 := getDK z 4 (by decide) 1
      let m1 := bp2 + q01 + ap0 + r12 + s13
      if U1 = {0, 1, 2} then a0 + m1 + b2
      else if U1 = {0, 1, 3} then a0 + m1 + s31
      else if U1 = {1, 2, 3} then m1 + b2 + s31
      else 0
    | 2 =>
      let b2 := getDK z 1 (by decide) 0
      let bp2 := getDK z 1 (by decide) 1
      let r12 := getDK z 1 (by decide) 2
      let c2 := getDK z 2 (by decide) 0
      let cp2 := getDK z 2 (by decide) 1
      let r23 := getDK z 2 (by decide) 2
      let m2 := b2 + bp2 + c2
      if U1 = {0, 1, 2} then r12 + m2
      else if U1 = {0, 2, 3} then m2 + r23
      else if U1 = {1, 2, 3} then r12 + bp2 + m2 + r23 + cp2
      else 0
    | 3 =>
      let c2 := getDK z 2 (by decide) 0
      let cp2 := getDK z 2 (by decide) 1
      let r23 := getDK z 2 (by decide) 2
      let d0 := getDK z 3 (by decide) 0
      let dp0 := getDK z 3 (by decide) 1
      let q03 := getDK z 3 (by decide) 2
      let s13 := getDK z 4 (by decide) 0
      let s31 := getDK z 4 (by decide) 1
      let m3 := cp2 + q03 + dp0 + r23 + s31
      if U1 = {0, 2, 3} then d0 + c2 + m3
      else if U1 = {0, 1, 3} then d0 + s13 + m3
      else if U1 = {1, 2, 3} then s13 + c2 + m3
      else 0

/-- The explicit `ZMod 2` `(4,4,4,4)` size-3 scheme (`L = 3`, 15 keys, `R_e = 1`) passes all four
    size-3 dropouts with exact zero-error decodability and exact zero-leakage key-shift security. -/
lemma diamondF2_size3_dec_and_sec :
    -- 1. Zero-error decodability for every size-3 `U1`:
    (∀ U1 : Finset (Fin 4), U1.card = 3 →
      ∃ dec : ((∀ k : ↥U1, Fin 4 → ZMod 2) × (∀ k : ↥U1, Fin 1 → ZMod 2)) → (Fin 3 → ZMod 2),
        ∀ (w : Fin 4 → Fin 3 → ZMod 2) (z : ↥diamondGraph.edges → Fin 3 → ZMod 2),
          dec (fun k => dF2_enc1 k.1 (w k.1) (fun e => z e.1),
               fun k => dF2_enc2 U1 k.1 (fun e => z e.1)) =
            fun l => ∑ k ∈ U1, w k l) ∧
    -- 2. Zero delayed-dropout leakage (key-shift invariance) for every size-3 `U1`:
    (∀ U1 : Finset (Fin 4), U1.card = 3 →
      ∀ (Δw : Fin 4 → Fin 3 → ZMod 2),
        (∀ l : Fin 3, ∑ k ∈ U1, Δw k l = 0) →
        ∃ Δz : ↥diamondGraph.edges → Fin 3 → ZMod 2,
          (∀ k : Fin 4, dF2_enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k ∈ U1, dF2_enc2 U1 k (fun e => Δz e.1) = 0)) := by
  have hchar2 : ∀ x : ZMod 2, x + x = 0 := by intro x; fin_cases x <;> rfl
  constructor
  · intro U1 hU1card
    have hcases : U1 = {0, 1, 2} ∨ U1 = {0, 2, 3} ∨ U1 = {0, 1, 3} ∨ U1 = {1, 2, 3} := by
      have hsub := Finset.subset_univ U1
      have hcompl : (Finset.univ \ U1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ]; simp [hU1card]
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
      have hU1_eq : U1 = Finset.univ.erase d := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxd; subst hxd
          have : x ∈ Finset.univ \ U1 := by rw [hd]; exact Finset.mem_singleton_self x
          exact (Finset.mem_sdiff.mp this).2 hx
        · intro hne
          by_contra hx
          have : x ∈ Finset.univ \ U1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hd, Finset.mem_singleton] at this; exact hne this
      fin_cases d
      · right; right; right; rw [hU1_eq]; decide
      · right; left; rw [hU1_eq]; decide
      · right; right; left; rw [hU1_eq]; decide
      · left; rw [hU1_eq]; decide
    have hne012_023 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} := by decide
    have hne012_013 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
    have hne012_123 : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
    have hne023_013 : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
    have hne023_123 : ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
    have hne013_123 : ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h3 : (3 : ZMod 2) = 1 := rfl
    have h4 : (4 : ZMod 2) = 0 := rfl
    have h5 : (5 : ZMod 2) = 1 := rfl
    have h6 : (6 : ZMod 2) = 0 := rfl
    have h7 : (7 : ZMod 2) = 1 := rfl
    have h8 : (8 : ZMod 2) = 0 := rfl
    rcases hcases with rfl | rfl | rfl | rfl
    · -- `{0, 1, 2}`
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        ![X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2 + Y ⟨0, by decide⟩ 0,
          X ⟨0, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2 + Y ⟨1, by decide⟩ 0,
          X ⟨1, by decide⟩ 1 + X ⟨0, by decide⟩ 1 + X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2 + Y ⟨2, by decide⟩ 0],
        fun w z => ?_⟩
      funext l
      rcases dfin3_eq_012 l with rfl | rfl | rfl <;>
        (simp [dF2_enc1, dF2_enc2, getDK]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring)
    · -- `{0, 2, 3}`
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        let s0 := X ⟨3, by decide⟩ 0 + X ⟨2, by decide⟩ 3 + X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2 + Y ⟨0, by decide⟩ 0
        let s2 := X ⟨3, by decide⟩ 1 + X ⟨0, by decide⟩ 3 + X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2 + Y ⟨2, by decide⟩ 0
        let s3 := X ⟨0, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2 + Y ⟨3, by decide⟩ 0
        ![s0, s0 + s2 + s3, s2],
        fun w z => ?_⟩
      funext l
      rcases dfin3_eq_012 l with rfl | rfl | rfl <;>
        (simp [dF2_enc1, dF2_enc2, getDK, hne012_023.symm]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring)
    · -- `{0, 1, 3}`
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        let s0 := X ⟨1, by decide⟩ 3 + X ⟨3, by decide⟩ 3 + X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2 + Y ⟨0, by decide⟩ 0
        let s1 := X ⟨0, by decide⟩ 0 + X ⟨3, by decide⟩ 2 + X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2 + Y ⟨1, by decide⟩ 0
        let s3 := X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2 + Y ⟨3, by decide⟩ 0
        ![s0, s1, s0 + s1 + s3],
        fun w z => ?_⟩
      funext l
      rcases dfin3_eq_012 l with rfl | rfl | rfl <;>
        (simp [dF2_enc1, dF2_enc2, getDK, hne012_013.symm, hne023_013.symm]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring)
    · -- `{1, 2, 3}`
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        let s1 := X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 2 + X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2 + Y ⟨1, by decide⟩ 0
        let s2 := (X ⟨1, by decide⟩ 3 + X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1) +
          (X ⟨3, by decide⟩ 3 + X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1) +
          X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2 + Y ⟨2, by decide⟩ 0
        let s3 := X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2 + Y ⟨3, by decide⟩ 0
        ![s1 + s2 + s3, s1, s2],
        fun w z => ?_⟩
      funext l
      rcases dfin3_eq_012 l with rfl | rfl | rfl <;>
        (simp [dF2_enc1, dF2_enc2, getDK, hne012_123.symm, hne023_123.symm, hne013_123.symm]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring)
  · intro U1 hU1card Δw hsum
    have hcases : U1 = {0, 1, 2} ∨ U1 = {0, 2, 3} ∨ U1 = {0, 1, 3} ∨ U1 = {1, 2, 3} := by
      have hcompl : (Finset.univ \ U1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ]; simp [hU1card]
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
      have hU1_eq : U1 = Finset.univ.erase d := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxd; subst hxd
          exact (Finset.mem_sdiff.mp (hd ▸ Finset.mem_singleton_self x)).2 hx
        · intro hne; by_contra hx
          exact hne (Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))
      fin_cases d
      · right; right; right; rw [hU1_eq]; decide
      · right; left; rw [hU1_eq]; decide
      · right; right; left; rw [hU1_eq]; decide
      · left; rw [hU1_eq]; decide
    -- In all 4 cases, `Δz` is uniquely determined by `dF2_enc1 k (Δw k) Δz = 0`!
    -- Wait: let's write out the exact `Δz` for all 15 keys:
    -- `a0 = Δw 0 1`, `ap0 = Δw 0 2`, `d0 = Δw 0 3`, `dp0 = Δw 0 2`
    -- `b2 = Δw 2 1`, `bp2 = Δw 2 0`, `c2 = Δw 2 3`, `cp2 = Δw 2 0`
    -- `q01 = Δw 1 0 + bp2`, `r12 = Δw 1 2 + ap0`, `s13 = Δw 1 3`, `t13 = Δw 1 0 + q01 + ap0`
    -- `q03 = Δw 3 0 + cp2`, `r23 = Δw 3 2 + dp0`, `s31 = Δw 3 1`
    -- Notice `X3[3] = Δw 3 0 + q03 + dp0 + t13 = Δw 3 0 + (Δw 3 0 + Δw 2 0) + Δw 0 2 + (Δw 1 0 + (Δw 1 0 + Δw 2 0) + Δw 0 2) = 0` ALWAYS in `ZMod 2`!!
    let Δz : ↥diamondGraph.edges → Fin 3 → ZMod 2 := fun e =>
      let i := (dEdge_bij.2 e).choose
      match i with
      | ⟨0, _⟩ => ![Δw 0 1, Δw 0 2, Δw 1 0 + Δw 2 0]
      | ⟨1, _⟩ => ![Δw 2 1, Δw 2 0, Δw 1 2 + Δw 0 2]
      | ⟨2, _⟩ => ![Δw 2 0 + Δw 2 1 + Δw 2 2, Δw 2 0, Δw 3 2 + Δw 0 2]
      | ⟨3, _⟩ => ![Δw 0 0 + Δw 0 1 + Δw 0 2, Δw 0 2, Δw 3 0 + Δw 2 0]
      | ⟨4, _⟩ => ![Δw 1 0 + Δw 1 1 + Δw 1 2, Δw 3 1, Δw 2 0 + Δw 0 2]
    have hΔz : ∀ j : Fin 5, Δz (dEdge j) =
        match j with
        | ⟨0, _⟩ => ![Δw 0 1, Δw 0 2, Δw 1 0 + Δw 2 0]
        | ⟨1, _⟩ => ![Δw 2 1, Δw 2 0, Δw 1 2 + Δw 0 2]
        | ⟨2, _⟩ => ![Δw 2 0 + Δw 2 1 + Δw 2 2, Δw 2 0, Δw 3 2 + Δw 0 2]
        | ⟨3, _⟩ => ![Δw 0 0 + Δw 0 1 + Δw 0 2, Δw 0 2, Δw 3 0 + Δw 2 0]
        | ⟨4, _⟩ => ![Δw 1 0 + Δw 1 1 + Δw 1 2, Δw 3 1, Δw 2 0 + Δw 0 2] := by
      intro j
      have hc : (dEdge_bij.2 (dEdge j)).choose = j := dEdge_bij.1 (dEdge_bij.2 (dEdge j)).choose_spec
      simp only [Δz, hc]
    refine ⟨Δz, ?_, ?_⟩
    · intro k; funext j
      fin_cases k <;> fin_cases j <;>
        (simp [dF2_enc1, getDK, hΔz]; ring_nf; try simp [show (2 : ZMod 2) = 0 from rfl])
    · intro k hk; funext j; fin_cases j
      have h2 : (2 : ZMod 2) = 0 := rfl
      have h3 : (3 : ZMod 2) = 1 := rfl
      have h4 : (4 : ZMod 2) = 0 := rfl
      have h5 : (5 : ZMod 2) = 1 := rfl
      have h6 : (6 : ZMod 2) = 0 := rfl
      have h7 : (7 : ZMod 2) = 1 := rfl
      have h8 : (8 : ZMod 2) = 0 := rfl
      have hsum3 : ∀ a b c : ZMod 2, a + (b + c) = 0 → a = b + c := by decide
      have hne012_023 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} := by decide
      have hne012_013 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
      have hne012_123 : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
      have hne023_013 : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
      have hne023_123 : ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
      have hne013_123 : ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
      rcases hcases with rfl | rfl | rfl | rfl
      · have hs0 := hsum 0; have hs1 := hsum 1; have hs2 := hsum 2
        simp at hs0 hs1 hs2
        have h0 := hsum3 _ _ _ hs0; have h1 := hsum3 _ _ _ hs1; have h2' := hsum3 _ _ _ hs2
        fin_cases k
        · simp [dF2_enc2, getDK, hΔz, h0]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp [dF2_enc2, getDK, hΔz, h0, h1, h2']; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp [dF2_enc2, getDK, hΔz, h2']; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp at hk
      · have hs0 := hsum 0; have hs1 := hsum 1; have hs2 := hsum 2
        simp at hs0 hs1 hs2
        have h0 := hsum3 _ _ _ hs0; have h1 := hsum3 _ _ _ hs1; have h2' := hsum3 _ _ _ hs2
        fin_cases k
        · simp [dF2_enc2, getDK, hΔz, hne012_023.symm, h0]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp at hk
        · simp [dF2_enc2, getDK, hΔz, hne012_023.symm, h2']; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp [dF2_enc2, getDK, hΔz, h0, h1, h2']; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
      · have hs0 := hsum 0; have hs1 := hsum 1; have hs2 := hsum 2
        simp at hs0 hs1 hs2
        have h0 := hsum3 _ _ _ hs0; have h1 := hsum3 _ _ _ hs1; have h2' := hsum3 _ _ _ hs2
        fin_cases k
        · simp [dF2_enc2, getDK, hΔz, hne012_013.symm, hne023_013.symm, h0]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp [dF2_enc2, getDK, hΔz, hne012_013.symm, h1]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp at hk
        · simp [dF2_enc2, getDK, hΔz, hne023_013.symm, h0, h1, h2']; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
      · have hs0 := hsum 0; have hs1 := hsum 1; have hs2 := hsum 2
        simp at hs0 hs1 hs2
        have h0 := hsum3 _ _ _ hs0; have h1 := hsum3 _ _ _ hs1; have h2' := hsum3 _ _ _ hs2
        fin_cases k
        · simp at hk
        · simp [dF2_enc2, getDK, hΔz, hne012_123.symm, hne013_123.symm, h1]; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp [dF2_enc2, getDK, hΔz, hne012_123.symm, hne023_123.symm, h2']; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring
        · simp [dF2_enc2, getDK, hΔz, hne023_123.symm, hne013_123.symm, h0, h1, h2']; ring_nf; simp [h2, h3, h4, h5, h6, h7, h8]; try ring

-- ============================================================================
-- Section 5: Exact `A = [4]` `ZMod 2` Rank Obstruction (`15 < 17 < 18`)
-- ============================================================================

/-- The 16 × 27 matrix `X_{[4]}` of the `ZMod 2` `(4,4,4,4)` scheme (12 message columns + 15 key columns). -/
def dF2_MX : Matrix (Fin 16) (Fin 27) (ZMod 2) := ![
  ![0, 1, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,   1, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 1,  0, 0, 0,  0, 0, 0,  0, 0, 0,   0, 1, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![1, 1, 1,  0, 0, 0,  0, 0, 0,  0, 0, 0,   0, 0, 0,  0, 0, 0,  0, 0, 0,  1, 0, 0,  0, 0, 0],
  ![0, 0, 1,  0, 0, 0,  0, 0, 0,  0, 0, 0,   0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 1, 0,  0, 0, 0],
  ![0, 0, 0,  1, 0, 0,  0, 0, 0,  0, 0, 0,   0, 0, 1,  0, 1, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 0,  0, 0, 1,  0, 0, 0,  0, 0, 0,   0, 1, 0,  0, 0, 1,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 0,  1, 1, 1,  0, 0, 0,  0, 0, 0,   0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  1, 0, 0],
  ![0, 0, 0,  1, 0, 0,  0, 0, 0,  0, 0, 0,   0, 1, 1,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 1],
  ![0, 0, 0,  0, 0, 0,  0, 1, 0,  0, 0, 0,   0, 0, 0,  1, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 0,  0, 0, 0,  1, 0, 0,  0, 0, 0,   0, 0, 0,  0, 1, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 0,  0, 0, 0,  1, 1, 1,  0, 0, 0,   0, 0, 0,  0, 0, 0,  1, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 0,  0, 0, 0,  1, 0, 0,  0, 0, 0,   0, 0, 0,  0, 0, 0,  0, 1, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 0,  0, 0, 0,  0, 0, 0,  1, 0, 0,   0, 0, 0,  0, 0, 0,  0, 1, 0,  0, 0, 1,  0, 0, 0],
  ![0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 1,   0, 0, 0,  0, 0, 0,  0, 0, 1,  0, 1, 0,  0, 0, 0],
  ![0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 1, 0,   0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 1, 0],
  ![0, 0, 0,  0, 0, 0,  0, 0, 0,  1, 0, 0,   0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 1, 1,  0, 0, 1]
]

/-- The 16 × 15 key-part matrix `X_{[4]}|_Z`. -/
def dF2_MXZ : Matrix (Fin 16) (Fin 15) (ZMod 2) :=
  fun i j => dF2_MX i ⟨12 + j.1, by omega⟩

/-- The 3 × 27 target sum matrix `Σ_{[4]}`. -/
def dF2_Sigma : Matrix (Fin 3) (Fin 27) (ZMod 2) := ![
  ![1, 0, 0,  1, 0, 0,  1, 0, 0,  1, 0, 0,   0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 1, 0,  0, 1, 0,  0, 1, 0,  0, 1, 0,   0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0],
  ![0, 0, 1,  0, 0, 1,  0, 0, 1,  0, 0, 1,   0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0,  0, 0, 0]
]

/-- The 19 × 27 stacked matrix `(X_{[4]}, Σ_{[4]})`. -/
def dF2_MXS : Matrix (Fin 19) (Fin 27) (ZMod 2) :=
  fun i j => if h : i.1 < 16 then dF2_MX ⟨i.1, h⟩ j else dF2_Sigma ⟨i.1 - 16, by omega⟩ j

/-- Embed a 15-bit key vector as a 27-bit `(0, v)` vector. -/
def embedKey15 (v : Fin 15 → ZMod 2) : Fin 27 → ZMod 2 :=
  fun j => if h : 12 ≤ j.1 then v ⟨j.1 - 12, by omega⟩ else 0

/-- The pure-key target subspace `T_4 = {v ∈ F_2^{15} : (0, v) ∈ rowSpan(X_{[4]}, Σ_{[4]})}`. -/
def dF2_T4 : Submodule (ZMod 2) (Fin 15 → ZMod 2) :=
  { carrier := {v | embedKey15 v ∈ LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)}
    add_mem' := by
      intro a b ha hb
      change embedKey15 (a + b) ∈ LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)
      have h : embedKey15 (a + b) = embedKey15 a + embedKey15 b := by
        funext j; simp only [embedKey15, Pi.add_apply]; split_ifs <;> simp
      rw [h]; exact Submodule.add_mem _ ha hb
    zero_mem' := by
      change embedKey15 0 ∈ LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)
      have h : embedKey15 0 = 0 := by funext j; simp [embedKey15]
      rw [h]; exact Submodule.zero_mem _
    smul_mem' := by
      intro c a ha
      change embedKey15 (c • a) ∈ LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)
      have h : embedKey15 (c • a) = c • embedKey15 a := by
        funext j; simp only [embedKey15, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      rw [h]; exact Submodule.smul_mem _ c ha }

/-- User `u`'s local key subspace `Z_u ⊆ F_2^{15}` (3 keys per incident edge). -/
def dF2_Zu (u : Fin 4) : Submodule (ZMod 2) (Fin 15 → ZMod 2) :=
  { carrier := {v | ∀ j : Fin 15, u ∉ (dEdge ⟨j.1 / 3, by omega⟩).1 → v j = 0}
    add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ ha j hj => by simp [ha j hj] }

-- Witness matrices for exact `ZMod 2` rank & parity-check proofs
private def dF2_invXZ : Matrix (Fin 15) (Fin 15) (ZMod 2) := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]
]

private def dF2_invXS : Matrix (Fin 18) (Fin 18) (ZMod 2) := ![
  ![0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
  ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0],
  ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0]
]

private def dF2_H : Matrix (Fin 9) (Fin 27) (ZMod 2) := ![
  ![1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
  ![1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
  ![1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1]
]

private def dF2_Haug : Matrix (Fin 10) (Fin 27) (ZMod 2) := ![
  ![1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
  ![1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
  ![1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
  ![1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1]
]

private def dF2_invAug17 : Matrix (Fin 17) (Fin 17) (ZMod 2) := ![
  ![1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1],
  ![0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0]
]

/-- Helper: if an `r × r` submatrix of `M` has a right-inverse `inv`, then `r ≤ finrank (range (Matrix.mulVecLin Mᵀ))`. -/
private lemma rank_ge_of_sub_inv {m n r : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (rows : Fin r → Fin m) (cols : Fin r → Fin n) (inv : Matrix (Fin r) (Fin r) (ZMod 2))
    (hinv : (M.submatrix rows cols) * inv = 1) :
    r ≤ Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin Mᵀ)) := by
  have hinv' : inv * (M.submatrix rows cols) = 1 := mul_eq_one_comm.mp hinv
  let proj : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun v j => v (cols j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective (proj.comp (LinearMap.range (Matrix.mulVecLin Mᵀ)).subtype) := by
    intro y
    let c : Fin r → ZMod 2 := fun a => ∑ b : Fin r, y b * inv b a
    let v : Fin n → ZMod 2 := ∑ a : Fin r, c a • M (rows a)
    have hv_mem : v ∈ LinearMap.range (Matrix.mulVecLin Mᵀ) := by
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
      refine ⟨Pi.single (rows a) 1, ?_⟩
      funext j; simp [mulVec, dotProduct]
    refine ⟨⟨v, hv_mem⟩, ?_⟩
    funext j
    change (∑ a : Fin r, c a • M (rows a)) (cols j) = y j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ b : Fin r, ∑ a : Fin r, y b * inv b a * M (rows a) (cols j) =
        y b * (inv * (M.submatrix rows cols)) b j := by
      intro b
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change y b * inv b a * M (rows a) (cols j) = y b * (inv b a * M (rows a) (cols j))
      ring
    rw [Finset.sum_congr rfl fun b _ => h2 b]
    have h3 : ∀ b : Fin r, y b * (inv * M.submatrix rows cols) b j = if b = j then y b else 0 := by
      intro b; rw [hinv']; simp [Matrix.one_apply]
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa using hle

/-- Helper: if `S ≤ ker H.mulVecLin` and `H` has an `r × r` identity submatrix on `cols`,
    then `finrank S ≤ n - r`. -/
private lemma finrank_le_of_parity_check {n k : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (H : Matrix (Fin k) (Fin n) (ZMod 2)) (cols : Fin k → Fin n)
    (hS : S ≤ LinearMap.ker H.mulVecLin)
    (hH : ∀ i j : Fin k, H i (cols j) = if i = j then 1 else 0) :
    Module.finrank (ZMod 2) S ≤ n - k := by
  have hsurj : Function.Surjective H.mulVecLin := by
    intro y
    refine ⟨fun c => ∑ j : Fin k, if cols j = c then y j else 0, ?_⟩
    -- Wait: need `cols` injective! Follows from `hH`!
    have hinj : Function.Injective cols := by
      intro j1 j2 heq
      have h1 := hH j1 j1
      have h2 := hH j1 j2
      rw [heq] at h1
      simp only [ite_true] at h1
      by_contra hne
      simp [hne] at h2
      rw [h1] at h2; exact one_ne_zero h2
    funext i
    simp only [mulVecLin_apply, mulVec, dotProduct, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin k, ∑ x : Fin n, (if cols j = x then H i x * y j else 0) =
        H i (cols j) * y j := by
      intro j; simp [Finset.sum_ite_eq]
    simp_rw [hinner, hH, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have hrange : Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) = k := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]; simp
  have hker : Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) = n - k := by
    simp at hrn; omega
  calc Module.finrank (ZMod 2) S
      ≤ Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := Submodule.finrank_mono hS
    _ = n - k := hker

/-- The 6 basis vectors of `⋃ u, (T_4 ∩ Z_u)` embedded in `Fin 27 → ZMod 2`. -/
private def dF2_cands15 : Matrix (Fin 6) (Fin 15) (ZMod 2) := ![
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]
]

private def dF2_Maug : Matrix (Fin 22) (Fin 27) (ZMod 2) :=
  fun i j => if h : i.1 < 16 then dF2_MX ⟨i.1, h⟩ j else embedKey15 (dF2_cands15 ⟨i.1 - 16, by omega⟩) j

/-- Exact `A = [4]` `ZMod 2` rank obstruction (Theorem 9 Part 3):
    1. `rank(X_{[4]}) = rank(X_{[4]}|_Z) = 15`.
    2. `rank(X_{[4]}, Σ_{[4]}) = 18`.
    3. The nonzero pure-key candidates in `T_4 ∩ Z_u` have exact counts `(1, 3, 1, 3)` across
       users `u = 0, 1, 2, 3`.
    4. Appending all `⋃_{u : Fin 4} (T_4 ∩ Z_u)` to `rowSpan(X_{[4]})` yields exact dimension
       `17 < 18 = rank(X_{[4]}, Σ_{[4]})`, so `rowSpan(X_{[4]}, Σ_{[4]})` is NOT contained in
       `rowSpan(X_{[4]}) ⊔ ⨆ u, embedKey15 '' (T_4 ∩ Z_u)`. -/
theorem thm_diamond_f2_a4_rank_obstruction :
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXᵀ)) = 15 ∧
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXZᵀ)) = 15 ∧
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)) = 18 ∧
    (∀ u : Fin 4, Nat.card {v : Fin 15 → ZMod 2 // v ∈ dF2_T4 ⊓ dF2_Zu u ∧ v ≠ 0} =
      ![1, 3, 1, 3] u) ∧
    Module.finrank (ZMod 2)
      ↥(LinearMap.range (Matrix.mulVecLin dF2_MXᵀ) ⊔
        (⨆ u : Fin 4, Submodule.map
          ({ toFun := embedKey15
             map_add' := fun a b => by funext j; simp only [embedKey15, Pi.add_apply]; split_ifs <;> simp
             map_smul' := fun c a => by funext j; simp only [embedKey15, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp } :
            (Fin 15 → ZMod 2) →ₗ[ZMod 2] (Fin 27 → ZMod 2))
          (dF2_T4 ⊓ dF2_Zu u))) = 17 ∧
    ¬ (LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ) ≤
      LinearMap.range (Matrix.mulVecLin dF2_MXᵀ) ⊔
        (⨆ u : Fin 4, Submodule.map
          ({ toFun := embedKey15
             map_add' := fun a b => by funext j; simp only [embedKey15, Pi.add_apply]; split_ifs <;> simp
             map_smul' := fun c a => by funext j; simp only [embedKey15, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp } :
            (Fin 15 → ZMod 2) →ₗ[ZMod 2] (Fin 27 → ZMod 2))
          (dF2_T4 ⊓ dF2_Zu u))) := by
  classical
  -- 1. `rank(M_XZ) = 15` and `rank(M_X) = 15`
  have hinv_XZ : (dF2_MXZ.submatrix (fun i : Fin 15 => ⟨i.1, by omega⟩) id) * dF2_invXZ = 1 := by decide
  have hrXZ_ge : 15 ≤ Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXZᵀ)) :=
    rank_ge_of_sub_inv dF2_MXZ (fun i : Fin 15 => ⟨i.1, by omega⟩) id dF2_invXZ hinv_XZ
  have hrXZ_le : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXZᵀ)) ≤ 15 := by
    calc Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXZᵀ))
        ≤ Module.finrank (ZMod 2) (Fin 15 → ZMod 2) := Submodule.finrank_le _
      _ = 15 := by simp
  have hrXZ : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXZᵀ)) = 15 := le_antisymm hrXZ_le hrXZ_ge
  -- `rank(M_X) ≥ 15` via same 15 rows and key cols `12..26`
  have hinv_X : (dF2_MX.submatrix (fun i : Fin 15 => ⟨i.1, by omega⟩) (fun j : Fin 15 => ⟨12 + j.1, by omega⟩)) * dF2_invXZ = 1 :=
    hinv_XZ
  have hrX_ge : 15 ≤ Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXᵀ)) :=
    rank_ge_of_sub_inv dF2_MX (fun i : Fin 15 => ⟨i.1, by omega⟩) (fun j : Fin 15 => ⟨12 + j.1, by omega⟩) dF2_invXZ hinv_X
  -- `rank(M_X) ≤ 15` because row 15 is the sum of rows `{1, 3, 4, 7, 9, 11, 12}`
  have hrow15 : dF2_MX 15 = dF2_MX 1 + dF2_MX 3 + dF2_MX 4 + dF2_MX 7 + dF2_MX 9 + dF2_MX 11 + dF2_MX 12 := by decide
  have hrX_le : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXᵀ)) ≤ 15 := by
    let M15 : Matrix (Fin 15) (Fin 27) (ZMod 2) := fun i j => dF2_MX ⟨i.1, by omega⟩ j
    have hsub : LinearMap.range (Matrix.mulVecLin dF2_MXᵀ) ≤ LinearMap.range (Matrix.mulVecLin M15ᵀ) := by
      rintro _ ⟨c, rfl⟩
      have hvec : (Matrix.mulVecLin dF2_MXᵀ) c = ∑ i : Fin 16, c i • dF2_MX i := by
        funext j; simp only [mulVecLin_apply, mulVec, transpose_apply, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hvec, Fin.sum_univ_castSucc]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        refine ⟨Pi.single i 1, ?_⟩
        funext j; simp [M15, mulVec, dotProduct, Pi.single_apply]; rfl
      · refine Submodule.smul_mem _ _ ?_
        change dF2_MX 15 ∈ LinearMap.range (Matrix.mulVecLin M15ᵀ)
        rw [hrow15]
        have hmem : ∀ a : Fin 15, dF2_MX ⟨a.1, by omega⟩ ∈ LinearMap.range (Matrix.mulVecLin M15ᵀ) := fun a =>
          ⟨Pi.single a 1, by funext j; simp [M15, mulVec, dotProduct, Pi.single_apply]; rfl⟩
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.add_mem _ (hmem 1) (hmem 3)) (hmem 4)) (hmem 7)) (hmem 9)) (hmem 11)) (hmem 12)
    calc Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXᵀ))
        ≤ Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M15ᵀ)) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank (ZMod 2) (Fin 15 → ZMod 2) := LinearMap.finrank_range_le _
      _ = 15 := by simp
  have hrX : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXᵀ)) = 15 := le_antisymm hrX_le hrX_ge
  -- 2. `rank(M_XS) = 18` and `range(M_XS.vecMulLin) = ker(dF2_H.mulVecLin)`
  let rowsXS : Fin 18 → Fin 19 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18]
  let colsXS : Fin 18 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19]
  have hinv_XS : (dF2_MXS.submatrix rowsXS colsXS) * dF2_invXS = 1 := by decide
  have hrXS_ge : 18 ≤ Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)) :=
    rank_ge_of_sub_inv dF2_MXS rowsXS colsXS dF2_invXS hinv_XS
  have hH_orth : dF2_MXS * dF2_Hᵀ = 0 := by decide
  have hXS_le_kerH : LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ) ≤ LinearMap.ker dF2_H.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    simp only [mulVecLin_apply, mulVec, transpose_apply, dotProduct, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    have h0 : ∀ r : Fin 19, ∑ j : Fin 27, dF2_H i j * (dF2_MXS r j * c r) = c r * (dF2_MXS * dF2_Hᵀ) r i := by
      intro r
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change dF2_H i j * (dF2_MXS r j * c r) = c r * (dF2_MXS r j * dF2_H i j)
      ring
    calc ∑ r : Fin 19, ∑ j : Fin 27, dF2_H i j * (dF2_MXS r j * c r)
        = ∑ r : Fin 19, c r * (dF2_MXS * dF2_Hᵀ) r i := Finset.sum_congr rfl fun r _ => h0 r
      _ = ∑ r : Fin 19, c r * 0 := Finset.sum_congr rfl fun r _ => by rw [hH_orth]; rfl
      _ = 0 := by simp
  let freeXS : Fin 9 → Fin 27 := ![14, 17, 20, 21, 22, 23, 24, 25, 26]
  have hH_id : ∀ i j : Fin 9, dF2_H i (freeXS j) = if i = j then 1 else 0 := by decide
  have hrXS_le : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)) ≤ 18 := by
    have := finrank_le_of_parity_check (LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)) dF2_H freeXS hXS_le_kerH hH_id
    omega
  have hrXS : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)) = 18 := le_antisymm hrXS_le hrXS_ge
  have hXS_eq_kerH : LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ) = LinearMap.ker dF2_H.mulVecLin := by
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker dF2_H.mulVecLin) ≤ 18 := by
      have := finrank_le_of_parity_check (LinearMap.ker dF2_H.mulVecLin) dF2_H freeXS le_rfl hH_id
      omega
    exact Submodule.eq_of_le_of_finrank_le hXS_le_kerH (by omega)
  -- Characterization of `T_4`: `v ∈ dF2_T4 ↔ dF2_H.mulVec (embedKey15 v) = 0`
  have hT4_iff : ∀ v : Fin 15 → ZMod 2, v ∈ dF2_T4 ↔ dF2_H.mulVec (embedKey15 v) = 0 := by
    intro v
    change embedKey15 v ∈ LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ) ↔ _
    rw [hXS_eq_kerH, LinearMap.mem_ker]; rfl
  -- 3. Exact `T_4 ∩ Z_u` membership & nonzero counts `(1, 3, 1, 3)` via the 9 parity equations of `dF2_H`
  have hH_eqs : ∀ v : Fin 15 → ZMod 2, dF2_H.mulVec (embedKey15 v) = 0 →
      v 0 + v 2 = 0 ∧ v 3 + v 5 = 0 ∧ v 6 + v 8 = 0 ∧
      v 0 + v 3 + v 6 + v 9 = 0 ∧ v 1 + v 4 + v 7 + v 10 = 0 ∧ v 0 + v 3 + v 6 + v 11 = 0 ∧
      v 3 + v 6 + v 12 = 0 ∧ v 3 + v 6 + v 13 = 0 ∧ v 0 + v 4 + v 6 + v 7 + v 14 = 0 := by
    intro v hHv
    have hr : ∀ i : Fin 9, ∑ j : Fin 15, dF2_H i ⟨12 + j.1, by omega⟩ * v j = 0 := by
      intro i
      have hsplit : ∑ j : Fin 27, dF2_H i j * embedKey15 v j = ∑ j : Fin 15, dF2_H i ⟨12 + j.1, by omega⟩ * v j := by
        symm
        calc ∑ j : Fin 15, dF2_H i ⟨12 + j.1, by omega⟩ * v j
            = ∑ j ∈ (Finset.univ : Finset (Fin 27)).filter (fun j => 12 ≤ j.1), dF2_H i j * embedKey15 v j := by
              refine Finset.sum_nbij (fun j : Fin 15 => (⟨12 + j.1, by omega⟩ : Fin 27))
                (fun j _ => by simp) (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                (fun y hy => ⟨⟨y.1 - 12, by have := (Finset.mem_filter.mp hy).2; omega⟩, Finset.mem_univ _,
                  by ext; have := (Finset.mem_filter.mp hy).2; dsimp; omega⟩)
                (fun j _ => by simp [embedKey15])
          _ = ∑ j : Fin 27, dF2_H i j * embedKey15 v j := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              have hlt : ¬ 12 ≤ j.1 := by simpa using hj
              simp [embedKey15, hlt]
      have hi0 : ∑ j : Fin 27, dF2_H i j * embedKey15 v j = 0 := congrFun hHv i
      rw [← hsplit]; exact hi0
    have hr_eval : ∀ (i : Fin 9) (row : Fin 15 → ZMod 2),
        (∀ j : Fin 15, dF2_H i ⟨12 + j.1, by omega⟩ = row j) →
        ∑ j : Fin 15, row j * v j = 0 := fun i row hrow => by
      simpa only [← hrow] using hr i
    have h0 := hr_eval 0 ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)
    have h1 := hr_eval 1 ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)
    have h2 := hr_eval 2 ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (by decide)
    have h3 := hr_eval 3 ![1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] (by decide)
    have h4 := hr_eval 4 ![0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] (by decide)
    have h5 := hr_eval 5 ![1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] (by decide)
    have h6 := hr_eval 6 ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0] (by decide)
    have h7 := hr_eval 7 ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] (by decide)
    have h8 := hr_eval 8 ![1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1] (by decide)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      zero_mul, one_mul, zero_add, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    change v 0 + v 2 = 0 at h0
    change v 3 + v 5 = 0 at h1
    change v 6 + v 8 = 0 at h2
    change v 0 + (v 3 + (v 6 + v 9)) = 0 at h3
    change v 1 + (v 4 + (v 7 + v 10)) = 0 at h4
    change v 0 + (v 3 + (v 6 + v 11)) = 0 at h5
    change v 3 + (v 6 + v 12) = 0 at h6
    change v 3 + (v 6 + v 13) = 0 at h7
    change v 0 + (v 4 + (v 6 + (v 7 + v 14))) = 0 at h8
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4, by linear_combination h5,
      by linear_combination h6, by linear_combination h7, by linear_combination h8⟩
  have hz2_eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hz2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hU0_char : ∀ v : Fin 15 → ZMod 2, v ∈ dF2_T4 ⊓ dF2_Zu 0 →
      v = 0 ∨ v = dF2_cands15 0 := by
    rintro v ⟨hT, hZ⟩
    obtain ⟨e0, _, _, e3, e4, e5, _, _, e8⟩ := hH_eqs v ((hT4_iff v).mp hT)
    have h3 : v 3 = 0 := hZ 3 (by decide); have h4 : v 4 = 0 := hZ 4 (by decide)
    have h5 : v 5 = 0 := hZ 5 (by decide); have h6 : v 6 = 0 := hZ 6 (by decide)
    have h7 : v 7 = 0 := hZ 7 (by decide); have h8 : v 8 = 0 := hZ 8 (by decide)
    have h12 : v 12 = 0 := hZ 12 (by decide); have h13 : v 13 = 0 := hZ 13 (by decide); have h14 : v 14 = 0 := hZ 14 (by decide)
    rw [h4, h6, h7, h14] at e8; simp at e8
    rw [e8] at e0; simp at e0
    rw [e8, h3, h6] at e3; simp at e3
    rw [e8, h3, h6] at e5; simp at e5
    rw [h4, h7] at e4; simp at e4
    have h10 : v 10 = v 1 := (hz2_eq _ _ e4).symm
    have hvec : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] := by
      funext j; fin_cases j <;> rfl
    rcases hz2_cases (v 1) with hv1 | hv1
    · left; rw [hvec, e8, e0, e3, e5, h3, h4, h5, h6, h7, h8, h10, hv1, h12, h13, h14]; decide
    · right; rw [hvec, e8, e0, e3, e5, h3, h4, h5, h6, h7, h8, h10, hv1, h12, h13, h14]; decide
  have hU1_char : ∀ v : Fin 15 → ZMod 2, v ∈ dF2_T4 ⊓ dF2_Zu 1 →
      v = 0 ∨ v = dF2_cands15 1 ∨ v = dF2_cands15 2 ∨ v = dF2_cands15 1 + dF2_cands15 2 := by
    rintro v ⟨hT, hZ⟩
    obtain ⟨e0, e1, _, e3, e4, _, e6, e7, e8⟩ := hH_eqs v ((hT4_iff v).mp hT)
    have h6 : v 6 = 0 := hZ 6 (by decide); have h7 : v 7 = 0 := hZ 7 (by decide); have h8 : v 8 = 0 := hZ 8 (by decide)
    have h9 : v 9 = 0 := hZ 9 (by decide); have h10 : v 10 = 0 := hZ 10 (by decide); have h11 : v 11 = 0 := hZ 11 (by decide)
    rw [h6, h9] at e3; simp at e3; have hv3 : v 3 = v 0 := (hz2_eq _ _ e3).symm
    have hv2 : v 2 = v 0 := (hz2_eq _ _ e0).symm
    have hv5 : v 5 = v 0 := by rw [← hv3]; exact (hz2_eq _ _ e1).symm
    rw [h7, h10] at e4; simp at e4; have hv4 : v 4 = v 1 := (hz2_eq _ _ e4).symm
    rw [h6, hv3] at e6 e7; simp at e6 e7
    have hv12 : v 12 = v 0 := (hz2_eq _ _ e6).symm
    have hv13 : v 13 = v 0 := (hz2_eq _ _ e7).symm
    rw [hv4, h6, h7] at e8; simp at e8
    have hv14 : v 14 = v 0 + v 1 := (hz2_eq _ _ (by linear_combination e8)).symm
    have hvec : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] := by
      funext j; fin_cases j <;> rfl
    rcases hz2_cases (v 0) with hv0 | hv0 <;> rcases hz2_cases (v 1) with hv1 | hv1
    · left; rw [hvec, hv2, hv3, hv4, hv5, h6, h7, h8, h9, h10, h11, hv12, hv13, hv14, hv0, hv1]; decide
    · right; right; left; rw [hvec, hv2, hv3, hv4, hv5, h6, h7, h8, h9, h10, h11, hv12, hv13, hv14, hv0, hv1]; decide
    · right; right; right; rw [hvec, hv2, hv3, hv4, hv5, h6, h7, h8, h9, h10, h11, hv12, hv13, hv14, hv0, hv1]; decide
    · right; left; rw [hvec, hv2, hv3, hv4, hv5, h6, h7, h8, h9, h10, h11, hv12, hv13, hv14, hv0, hv1]; decide
  have hU2_char : ∀ v : Fin 15 → ZMod 2, v ∈ dF2_T4 ⊓ dF2_Zu 2 →
      v = 0 ∨ v = dF2_cands15 3 := by
    rintro v ⟨hT, hZ⟩
    obtain ⟨_, e1, e2, _, e4, _, e6, _, e8⟩ := hH_eqs v ((hT4_iff v).mp hT)
    have h0 : v 0 = 0 := hZ 0 (by decide); have h1 : v 1 = 0 := hZ 1 (by decide); have h2 : v 2 = 0 := hZ 2 (by decide)
    have h9 : v 9 = 0 := hZ 9 (by decide); have h10 : v 10 = 0 := hZ 10 (by decide); have h11 : v 11 = 0 := hZ 11 (by decide)
    have h12 : v 12 = 0 := hZ 12 (by decide); have h13 : v 13 = 0 := hZ 13 (by decide); have h14 : v 14 = 0 := hZ 14 (by decide)
    rw [h1, h10] at e4; simp at e4; have hv7 : v 7 = v 4 := (hz2_eq _ _ e4).symm
    rw [h0, hv7, h14] at e8; simp at e8
    have hv6 : v 6 = 0 := by
      have h2' : (2 : ZMod 2) = 0 := rfl
      have : v 6 = v 4 + v 6 + v 4 := by ring_nf; simp [h2']
      rw [this]; exact e8
    rw [hv6, h12] at e6; simp at e6
    rw [e6] at e1; simp at e1
    rw [hv6] at e2; simp at e2
    have hvec : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] := by
      funext j; fin_cases j <;> rfl
    rcases hz2_cases (v 4) with hv4 | hv4
    · left; rw [hvec, h0, h1, h2, e6, hv4, e1, hv6, hv7, hv4, e2, h9, h10, h11, h12, h13, h14]; decide
    · right; rw [hvec, h0, h1, h2, e6, hv4, e1, hv6, hv7, hv4, e2, h9, h10, h11, h12, h13, h14]; decide
  have hU3_char : ∀ v : Fin 15 → ZMod 2, v ∈ dF2_T4 ⊓ dF2_Zu 3 →
      v = 0 ∨ v = dF2_cands15 4 ∨ v = dF2_cands15 5 ∨ v = dF2_cands15 4 + dF2_cands15 5 := by
    rintro v ⟨hT, hZ⟩
    obtain ⟨_, _, e2, e3, e4, e5, e6, e7, e8⟩ := hH_eqs v ((hT4_iff v).mp hT)
    have h0 : v 0 = 0 := hZ 0 (by decide); have h1 : v 1 = 0 := hZ 1 (by decide); have h2 : v 2 = 0 := hZ 2 (by decide)
    have h3 : v 3 = 0 := hZ 3 (by decide); have h4 : v 4 = 0 := hZ 4 (by decide); have h5 : v 5 = 0 := hZ 5 (by decide)
    have hv8 : v 8 = v 6 := (hz2_eq _ _ e2).symm
    rw [h0, h3] at e3 e5; simp at e3 e5
    have hv9 : v 9 = v 6 := (hz2_eq _ _ e3).symm
    have hv11 : v 11 = v 6 := (hz2_eq _ _ e5).symm
    rw [h3] at e6 e7; simp at e6 e7
    have hv12 : v 12 = v 6 := (hz2_eq _ _ e6).symm
    have hv13 : v 13 = v 6 := (hz2_eq _ _ e7).symm
    rw [h1, h4] at e4; simp at e4; have hv10 : v 10 = v 7 := (hz2_eq _ _ e4).symm
    rw [h0, h4] at e8; simp at e8
    have hv14 : v 14 = v 6 + v 7 := (hz2_eq _ _ (by linear_combination e8)).symm
    have hvec : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] := by
      funext j; fin_cases j <;> rfl
    rcases hz2_cases (v 6) with hv6 | hv6 <;> rcases hz2_cases (v 7) with hv7 | hv7
    · left; rw [hvec, h0, h1, h2, h3, h4, h5, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv6, hv7]; decide
    · right; right; left; rw [hvec, h0, h1, h2, h3, h4, h5, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv6, hv7]; decide
    · right; right; right; rw [hvec, h0, h1, h2, h3, h4, h5, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv6, hv7]; decide
    · right; left; rw [hvec, h0, h1, h2, h3, h4, h5, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv6, hv7]; decide
  have hcands_mem : (dF2_cands15 0 ∈ dF2_T4 ⊓ dF2_Zu 0) ∧
      (dF2_cands15 1 ∈ dF2_T4 ⊓ dF2_Zu 1) ∧ (dF2_cands15 2 ∈ dF2_T4 ⊓ dF2_Zu 1) ∧
      (dF2_cands15 3 ∈ dF2_T4 ⊓ dF2_Zu 2) ∧
      (dF2_cands15 4 ∈ dF2_T4 ⊓ dF2_Zu 3) ∧ (dF2_cands15 5 ∈ dF2_T4 ⊓ dF2_Zu 3) := by
    refine ⟨⟨(hT4_iff _).mpr (by decide), fun j hj => by fin_cases j <;> first | rfl | exact absurd (by decide) hj⟩,
      ⟨(hT4_iff _).mpr (by decide), fun j hj => by fin_cases j <;> first | rfl | exact absurd (by decide) hj⟩,
      ⟨(hT4_iff _).mpr (by decide), fun j hj => by fin_cases j <;> first | rfl | exact absurd (by decide) hj⟩,
      ⟨(hT4_iff _).mpr (by decide), fun j hj => by fin_cases j <;> first | rfl | exact absurd (by decide) hj⟩,
      ⟨(hT4_iff _).mpr (by decide), fun j hj => by fin_cases j <;> first | rfl | exact absurd (by decide) hj⟩,
      ⟨(hT4_iff _).mpr (by decide), fun j hj => by fin_cases j <;> first | rfl | exact absurd (by decide) hj⟩⟩
  -- Compute exact nonzero cardinalities `(1, 3, 1, 3)`
  have hcounts : ∀ u : Fin 4, Nat.card {v : Fin 15 → ZMod 2 // v ∈ dF2_T4 ⊓ dF2_Zu u ∧ v ≠ 0} = ![1, 3, 1, 3] u := by
    intro u
    rw [Nat.card_eq_fintype_card]
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
    rcases hu with rfl | rfl | rfl | rfl
    · let S0 : Finset (Fin 15 → ZMod 2) := {dF2_cands15 0}
      have hS : ∀ v, (v ∈ dF2_T4 ⊓ dF2_Zu 0 ∧ v ≠ 0) ↔ v ∈ S0 := by
        intro v; simp only [S0, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hne⟩
          rcases hU0_char v hmem with h0 | h1
          · exact (hne h0).elim
          · exact h1
        · rintro rfl; exact ⟨hcands_mem.1, by decide⟩
      rw [Fintype.card_of_subtype S0 (fun v => (hS v).symm)]; decide
    · let S1 : Finset (Fin 15 → ZMod 2) := {dF2_cands15 1, dF2_cands15 2, dF2_cands15 1 + dF2_cands15 2}
      have hS1card : S1.card = 3 := by decide
      have hS : ∀ v, (v ∈ dF2_T4 ⊓ dF2_Zu 1 ∧ v ≠ 0) ↔ v ∈ S1 := by
        intro v; simp only [S1, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hne⟩
          rcases hU1_char v hmem with h0 | h1 | h2 | h3
          · exact (hne h0).elim
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hcands_mem.2.1, by decide⟩
          · exact ⟨hcands_mem.2.2.1, by decide⟩
          · exact ⟨Submodule.add_mem _ hcands_mem.2.1 hcands_mem.2.2.1, by decide⟩
      rw [Fintype.card_of_subtype S1 (fun v => (hS v).symm)]; exact hS1card
    · let S2 : Finset (Fin 15 → ZMod 2) := {dF2_cands15 3}
      have hS : ∀ v, (v ∈ dF2_T4 ⊓ dF2_Zu 2 ∧ v ≠ 0) ↔ v ∈ S2 := by
        intro v; simp only [S2, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hne⟩
          rcases hU2_char v hmem with h0 | h1
          · exact (hne h0).elim
          · exact h1
        · rintro rfl; exact ⟨hcands_mem.2.2.2.1, by decide⟩
      rw [Fintype.card_of_subtype S2 (fun v => (hS v).symm)]; decide
    · let S3 : Finset (Fin 15 → ZMod 2) := {dF2_cands15 4, dF2_cands15 5, dF2_cands15 4 + dF2_cands15 5}
      have hS3card : S3.card = 3 := by decide
      have hS : ∀ v, (v ∈ dF2_T4 ⊓ dF2_Zu 3 ∧ v ≠ 0) ↔ v ∈ S3 := by
        intro v; simp only [S3, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hne⟩
          rcases hU3_char v hmem with h0 | h1 | h2 | h3
          · exact (hne h0).elim
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hcands_mem.2.2.2.2.1, by decide⟩
          · exact ⟨hcands_mem.2.2.2.2.2, by decide⟩
          · exact ⟨Submodule.add_mem _ hcands_mem.2.2.2.2.1 hcands_mem.2.2.2.2.2, by decide⟩
      rw [Fintype.card_of_subtype S3 (fun v => (hS v).symm)]; exact hS3card
  -- 4. Identify `range(M_X) ⊔ ⨆ u, embedKey15 '' (T_4 ∩ Z_u) = range(dF2_Maug)` and prove `finrank = 17`!
  let embLin : (Fin 15 → ZMod 2) →ₗ[ZMod 2] (Fin 27 → ZMod 2) :=
    { toFun := embedKey15
      map_add' := fun a b => by funext j; simp only [embedKey15, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c a => by funext j; simp only [embedKey15, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let W_aug := LinearMap.range (Matrix.mulVecLin dF2_MXᵀ) ⊔ ⨆ u : Fin 4, Submodule.map embLin (dF2_T4 ⊓ dF2_Zu u)
  have hW_eq : W_aug = LinearMap.range (Matrix.mulVecLin dF2_Maugᵀ) := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ (iSup_le fun u => ?_)
      · rintro _ ⟨c, rfl⟩
        refine ⟨fun i => if h : i.1 < 16 then c ⟨i.1, h⟩ else 0, ?_⟩
        funext j; simp only [mulVecLin_apply, mulVec, transpose_apply, dotProduct, dF2_Maug]
        symm
        calc ∑ i : Fin 16, dF2_MX i j * c i
            = ∑ i ∈ (Finset.univ : Finset (Fin 22)).filter (fun i => i.1 < 16),
                (if h : i.1 < 16 then dF2_MX ⟨i.1, h⟩ j else embedKey15 (dF2_cands15 ⟨i.1 - 16, by omega⟩) j) *
                (if h : i.1 < 16 then c ⟨i.1, h⟩ else 0) := by
              refine Finset.sum_nbij (fun i : Fin 16 => (⟨i.1, by omega⟩ : Fin 22))
                (fun i _ => by simp) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun y hy => ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, by ext; rfl⟩)
                (fun i _ => by simp)
          _ = ∑ i : Fin 22,
                (if h : i.1 < 16 then dF2_MX ⟨i.1, h⟩ j else embedKey15 (dF2_cands15 ⟨i.1 - 16, by omega⟩) j) *
                (if h : i.1 < 16 then c ⟨i.1, h⟩ else 0) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
              have hnot : ¬ i.1 < 16 := by simpa using hi
              simp [hnot]
      · rintro _ ⟨v, hmem, rfl⟩
        have hcand_in : ∀ r : Fin 6, embedKey15 (dF2_cands15 r) ∈ LinearMap.range (Matrix.mulVecLin dF2_Maugᵀ) := by
          intro r
          refine ⟨Pi.single ⟨16 + r.1, by omega⟩ 1, ?_⟩
          funext j; simp [mulVecLin_apply, mulVec, transpose_apply, dotProduct, dF2_Maug]
        fin_cases u
        · rcases hU0_char v hmem with h0 | h1
          · rw [h0, map_zero]; exact Submodule.zero_mem _
          · rw [h1]; exact hcand_in 0
        · rcases hU1_char v hmem with h0 | h1 | h2 | h3
          · rw [h0, map_zero]; exact Submodule.zero_mem _
          · rw [h1]; exact hcand_in 1
          · rw [h2]; exact hcand_in 2
          · rw [h3, map_add]; exact Submodule.add_mem _ (hcand_in 1) (hcand_in 2)
        · rcases hU2_char v hmem with h0 | h1
          · rw [h0, map_zero]; exact Submodule.zero_mem _
          · rw [h1]; exact hcand_in 3
        · rcases hU3_char v hmem with h0 | h1 | h2 | h3
          · rw [h0, map_zero]; exact Submodule.zero_mem _
          · rw [h1]; exact hcand_in 4
          · rw [h2]; exact hcand_in 5
          · rw [h3, map_add]; exact Submodule.add_mem _ (hcand_in 4) (hcand_in 5)
    · rintro _ ⟨c, rfl⟩
      have hvec : (Matrix.mulVecLin dF2_Maugᵀ) c = ∑ i : Fin 22, c i • dF2_Maug i := by
        funext j; simp only [mulVecLin_apply, mulVec, transpose_apply, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hvec]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      by_cases hi : i.1 < 16
      · refine Submodule.mem_sup_left ⟨Pi.single ⟨i.1, hi⟩ 1, ?_⟩
        funext j; simp [mulVecLin_apply, mulVec, transpose_apply, dotProduct, dF2_Maug, hi]
      · refine Submodule.mem_sup_right ?_
        have hrow : dF2_Maug i = embLin (dF2_cands15 ⟨i.1 - 16, by omega⟩) := by
          funext j; simp [dF2_Maug, hi, embLin]
        rw [hrow]
        have hr_idx : i.1 - 16 < 6 := by omega
        have hmem_u : ∀ r : Fin 6, embLin (dF2_cands15 r) ∈ ⨆ u : Fin 4, Submodule.map embLin (dF2_T4 ⊓ dF2_Zu u) := by
          intro r
          fin_cases r
          · exact Submodule.mem_iSup_of_mem 0 ⟨dF2_cands15 0, hcands_mem.1, rfl⟩
          · exact Submodule.mem_iSup_of_mem 1 ⟨dF2_cands15 1, hcands_mem.2.1, rfl⟩
          · exact Submodule.mem_iSup_of_mem 1 ⟨dF2_cands15 2, hcands_mem.2.2.1, rfl⟩
          · exact Submodule.mem_iSup_of_mem 2 ⟨dF2_cands15 3, hcands_mem.2.2.2.1, rfl⟩
          · exact Submodule.mem_iSup_of_mem 3 ⟨dF2_cands15 4, hcands_mem.2.2.2.2.1, rfl⟩
          · exact Submodule.mem_iSup_of_mem 3 ⟨dF2_cands15 5, hcands_mem.2.2.2.2.2, rfl⟩
        exact hmem_u ⟨i.1 - 16, hr_idx⟩
  -- Prove `finrank(range (Matrix.mulVecLin dF2_Maugᵀ)) = 17`
  let rowsAug : Fin 17 → Fin 22 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20]
  let colsAug : Fin 17 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19]
  have hinv_aug : (dF2_Maug.submatrix rowsAug colsAug) * dF2_invAug17 = 1 := by decide
  have hrAug_ge : 17 ≤ Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_Maugᵀ)) :=
    rank_ge_of_sub_inv dF2_Maug rowsAug colsAug dF2_invAug17 hinv_aug
  have hHaug_orth : dF2_Maug * dF2_Haugᵀ = 0 := by decide
  have hAug_le_ker : LinearMap.range (Matrix.mulVecLin dF2_Maugᵀ) ≤ LinearMap.ker dF2_Haug.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    simp only [mulVecLin_apply, mulVec, transpose_apply, dotProduct, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    have h0 : ∀ r : Fin 22, ∑ j : Fin 27, dF2_Haug i j * (dF2_Maug r j * c r) = c r * (dF2_Maug * dF2_Haugᵀ) r i := by
      intro r
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change dF2_Haug i j * (dF2_Maug r j * c r) = c r * (dF2_Maug r j * dF2_Haug i j)
      ring
    calc ∑ r : Fin 22, ∑ j : Fin 27, dF2_Haug i j * (dF2_Maug r j * c r)
        = ∑ r : Fin 22, c r * (dF2_Maug * dF2_Haugᵀ) r i := Finset.sum_congr rfl fun r _ => h0 r
      _ = ∑ r : Fin 22, c r * 0 := Finset.sum_congr rfl fun r _ => by rw [hHaug_orth]; rfl
      _ = 0 := by simp
  let freeAug : Fin 10 → Fin 27 := ![14, 15, 17, 20, 21, 22, 23, 24, 25, 26]
  have hHaug_id : ∀ i j : Fin 10, dF2_Haug i (freeAug j) = if i = j then 1 else 0 := by decide
  have hrAug_le : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_Maugᵀ)) ≤ 17 := by
    have := finrank_le_of_parity_check (LinearMap.range (Matrix.mulVecLin dF2_Maugᵀ)) dF2_Haug freeAug hAug_le_ker hHaug_id
    omega
  have hrAug : Module.finrank (ZMod 2) W_aug = 17 := by
    rw [hW_eq]; exact le_antisymm hrAug_le hrAug_ge
  have hnot_le : ¬ LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ) ≤ W_aug := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    omega
  exact ⟨hrX, hrXZ, hrXS, hcounts, hrAug, hnot_le⟩

-- ============================================================================
-- Section 6: Unified Theorem 9 Part 3 Export
-- ============================================================================

/-- **Theorem 9 Part 3 (`thm:c5-k4e`, Part 3):**
    Universal `R_2 = 1/3` zero-noise theorem (Eq. (21)), `K_4 - e` rigidity at `(4/3, 1/3)`,
    canonical `L = 3` `char ≠ 2` algebraic leak, and explicit `ZMod 2` `(4,4,4,4)` size-3 scheme
    with `A = [4]` linear rank obstruction (`15 < 17 < 18`). -/
theorem thm_c5_k4e_part3 :
    (∀ {H : Hypergraph 4} (sch : SecAggScheme H 3 0) (_ : sch.IsValid)
      {R1 : ℝ} {Re : ↥H.edges → ℝ} (_ : sch.AchievesRates R1 (1 / 3 : ℝ) Re),
      ∀ (A : Finset (Fin 4)) (hA : 3 ≤ A.card),
        HqCond sch.q sch.dist (sch.YSet A A hA Finset.Subset.rfl)
          (fun ω => (sch.XSet A ω, sch.Sigma A ω)) = 0) ∧
    (∀ (sch : SecAggScheme diamondGraph 3 0) (_ : sch.IsValid)
      {Re : ↥diamondGraph.edges → ℝ} (_ : sch.AchievesRates (4 / 3 : ℝ) (1 / 3 : ℝ) Re),
      Hq sch.q sch.dist (sch.X 0) = (4 / 3 : ℝ) * sch.L ∧
      HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) = Hq sch.q sch.dist (sch.X 0) ∧
      HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 3)) = Hq sch.q sch.dist (sch.X 0) ∧
      HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) = (2 / 3 : ℝ) * sch.L ∧
      HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) = (2 / 3 : ℝ) * sch.L ∧
      HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) = Hq sch.q sch.dist (sch.X 1) ∧
      HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) = (sch.L : ℝ) ∧
      HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) = (sch.L : ℝ)) ∧
    (∀ (F : Type) [Field F] [NeZero (2 : F)] (μ1 ν1 μ3 ν3 α0 α1 α3 β0 β1 β3 : F),
      (∀ I : DiamondCanonicalInputs F,
        ∃ r_e12_e23 : F,
          ∀ I' : DiamondCanonicalInputs F,
            I'.bp2 = I.bp2 → I'.r12 = I.r12 → I'.cp2 = I.cp2 → I'.r23 = I.r23 →
            α0 * diamondCanonX1 μ1 ν1 I' 0 + α1 * diamondCanonX1 μ1 ν1 I' 1 + α3 * diamondCanonX1 μ1 ν1 I' 3 +
            β0 * diamondCanonX3 μ3 ν3 I' 0 + β1 * diamondCanonX3 μ3 ν3 I' 1 + β3 * diamondCanonX3 μ3 ν3 I' 3 =
            I'.w 1 2 + I'.w 3 2 + r_e12_e23) →
      ∃ γ : F, ∃ I : DiamondCanonicalInputs F,
        (diamondCanonX2 I 1 + diamondCanonX2 I 3) +
        γ⁻¹ * (diamondCanonX0 I 1 + diamondCanonX0 I 3) -
        (diamondCanonX1 μ1 ν1 I 3 - diamondCanonX1 μ1 ν1 I 0) -
        (diamondCanonX3 μ3 ν3 I 3 - diamondCanonX3 μ3 ν3 I 0) ≠ 0) ∧
    (Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXᵀ)) = 15 ∧
     Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXZᵀ)) = 15 ∧
     Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin dF2_MXSᵀ)) = 18 ∧
     (∀ u : Fin 4, Nat.card {v : Fin 15 → ZMod 2 // v ∈ dF2_T4 ⊓ dF2_Zu u ∧ v ≠ 0} = ![1, 3, 1, 3] u)) := by
  refine ⟨fun {H} sch hv {R1 Re} hach => (thm_r2_third_zero_noise sch hv hach).2, ?_, ?_, ?_⟩
  · intro sch hv Re hach
    have h := thm_diamond_rigidity sch hv hach
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · intro F _ _ μ1 ν1 μ3 ν3 α0 α1 α3 β0 β1 β3 hdec
    exact (thm_diamond_canonical_char_ne2_leak F μ1 ν1 μ3 ν3 α0 α1 α3 β0 β1 β3 hdec).2
  · have h := thm_diamond_f2_a4_rank_obstruction
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
