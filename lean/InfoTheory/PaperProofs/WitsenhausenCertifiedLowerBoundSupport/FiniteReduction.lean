import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Genie
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Mesh
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Rounding

/-!
# Finite Reduction to the Dynamic Programme (Proposition 2)

Formalization of **Proposition 2 (`prop:finite`)** with the overflow hypothesis `0 ≤ M ≤ (S + 1) h`:
Under the assumptions of Lemma 4, for componentwise weight lower bounds `0 < ŵ^{(j)} ≤ w(r_j)`
and admissible tables `(F_lo, DL_lo, DR_lo)`,
`J*(k, σ) ≥ (2 / (σ √(2π) (1 + q² / 4))) ∑_{j=0}^N c_j Φ_j - (k² / 4 + 3 / 4) h²`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

/-- Admissible lower-bound tables `(F_lo, DL_lo, DR_lo)` for weights `w` on grid step `h`
with parameters `K = d / h`, `S`, `P`, `Q`. -/
structure AdmissibleTables (n : ℕ) (K : ℤ) (S P Q : ℕ) (h : ℝ) (w : ℤ → ℝ) where
  F_lo : ℤ → ℤ → ℝ
  DL_lo : ℤ → ℤ → ℤ → ℝ
  DR_lo : ℤ → ℤ → ℤ → ℝ
  F_lo_nonneg : ∀ i τ, 0 ≤ F_lo i τ
  F_lo_le : ∀ i ∈ linkIdx n, ∀ τ : ℤ, 0 ≤ τ → τ ≤ K + 2 * (S : ℤ) →
    F_lo i τ ≤ F_bin (w i) (w (i + 1)) ((τ : ℝ) * h)
  DL_lo_nonneg : ∀ i γ τ, 0 ≤ DL_lo i γ τ
  DL_lo_zero_out : ∀ i γ τ, ¬ (0 ≤ γ ∧ γ ≤ (P : ℤ) ∧ 0 ≤ τ ∧ τ ≤ (Q : ℤ)) →
    DL_lo i γ τ = 0
  DL_lo_le : ∀ i ∈ linkIdx n, ∀ γ τ : ℤ,
    0 ≤ γ → γ ≤ (P : ℤ) → 0 ≤ τ → τ ≤ (Q : ℤ) →
    ∀ g t : ℝ, 0 ≤ g → 0 ≤ t → |g - (γ : ℝ) * h| ≤ h → |t - (τ : ℝ) * h| ≤ h →
    DL_lo i γ τ ≤ DL n w i g t
  DR_lo_nonneg : ∀ i τ γ, 0 ≤ DR_lo i τ γ
  DR_lo_zero_out : ∀ i τ γ, ¬ (0 ≤ τ ∧ τ ≤ (Q : ℤ) ∧ 0 ≤ γ ∧ γ ≤ (P : ℤ)) →
    DR_lo i τ γ = 0
  DR_lo_le : ∀ i ∈ linkIdx n, ∀ τ γ : ℤ,
    0 ≤ τ → τ ≤ (Q : ℤ) → 0 ≤ γ → γ ≤ (P : ℤ) →
    ∀ t g : ℝ, 0 ≤ t → 0 ≤ g → |t - (τ : ℝ) * h| ≤ h → |g - (γ : ℝ) * h| ≤ h →
    DR_lo i τ γ ≤ DR n w i t g

/-- Feasibility of a grid-or-overflow configuration `cfg : ℤ → Option ℤ`:
regular vertices lie in `[-S, S]` and consecutive regular vertices satisfy `K + m₂ - m₁ ≥ 0`. -/
def isFeasibleConfig (n : ℕ) (K : ℤ) (S : ℕ) (cfg : ℤ → Option ℤ) : Prop :=
  (∀ i ∈ chainIdx n, ∀ m, cfg i = some m → |m| ≤ (S : ℤ)) ∧
  (∀ i ∈ linkIdx n, ∀ m₁ m₂, cfg i = some m₁ → cfg (i + 1) = some m₂ → 0 ≤ K + m₂ - m₁)

/-- Control charge `c(u')`: `(m h)²` for regular `some m`, and `M²` for overflow `none`. -/
def gridCharge (h M : ℝ) : Option ℤ → ℝ
  | some m => ((m : ℝ) * h) ^ 2
  | none => M ^ 2

/-- Configuration cost in eq. (15). -/
def configCost {n : ℕ} {K : ℤ} {S P Q : ℕ} {h : ℝ} {w : ℤ → ℝ}
    (k M : ℝ) (tab : AdmissibleTables n K S P Q h w) (cfg : ℤ → Option ℤ) : ℝ :=
  ∑ i ∈ chainIdx n, k ^ 2 * w i * gridCharge h M (cfg i) +
  ∑ i ∈ linkIdx n,
    (match cfg i, cfg (i + 1) with
     | some m₁, some m₂ => tab.F_lo i (K + m₂ - m₁)
     | _, _ => 0) +
  ∑ i ∈ linkIdx n,
    (if i - 1 ∈ chainIdx n then
      match cfg (i - 1), cfg i, cfg (i + 1) with
      | some m₀, some m₁, some m₂ =>
          tab.DL_lo i (K + m₁ - m₀) (K + m₂ - m₁) +
          tab.DR_lo (i - 1) (K + m₁ - m₀) (K + m₂ - m₁)
      | _, _, _ => 0
    else 0)

/-- Finite-grid minimum `Φ(ŵ)` from eq. (15). -/
def Phi {n : ℕ} {K : ℤ} {S P Q : ℕ} {h : ℝ} {w : ℤ → ℝ}
    (k M : ℝ) (tab : AdmissibleTables n K S P Q h w) : ℝ :=
  ⨅ cfg : {cfg : ℤ → Option ℤ // isFeasibleConfig n K S cfg}, configCost k M tab cfg.1

lemma configCost_nonneg {n : ℕ} {K : ℤ} {S P Q : ℕ} {h : ℝ} {w : ℤ → ℝ}
    (hw : ∀ i ∈ chainIdx n, 0 < w i) (k M : ℝ) (tab : AdmissibleTables n K S P Q h w)
    (cfg : ℤ → Option ℤ) :
    0 ≤ configCost k M tab cfg := by
  unfold configCost
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine sum_nonneg fun i hi => ?_
    have hgc : 0 ≤ gridCharge h M (cfg i) := by
      cases cfg i <;> simp [gridCharge, sq_nonneg]
    exact mul_nonneg (mul_nonneg (sq_nonneg k) (hw i hi).le) hgc
  · refine sum_nonneg fun i _ => ?_
    cases cfg i <;> cases cfg (i + 1) <;> simp [tab.F_lo_nonneg]
  · refine sum_nonneg fun i _ => ?_
    split_ifs
    · cases cfg (i - 1) <;> cases cfg i <;> cases cfg (i + 1) <;>
        simp [add_nonneg, tab.DL_lo_nonneg, tab.DR_lo_nonneg]
    · exact le_rfl

lemma Phi_bddBelow {n : ℕ} {K : ℤ} {S P Q : ℕ} {h : ℝ} {w : ℤ → ℝ}
    (hw : ∀ i ∈ chainIdx n, 0 < w i) (k M : ℝ) (tab : AdmissibleTables n K S P Q h w) :
    BddBelow (Set.range fun cfg : {cfg : ℤ → Option ℤ // isFeasibleConfig n K S cfg} =>
      configCost k M tab cfg.1) :=
  ⟨0, by rintro _ ⟨cfg, rfl⟩; exact configCost_nonneg hw k M tab cfg.1⟩

/-- Single-node finite-reduction inequality:
`Φ(ŵ) - (k² / 4 + 3 / 4) h² ∑ ŵ_i ≤ G_four(ŵ)` for `0 ≤ M ≤ (S + 1) h`. -/
theorem Phi_sub_le_G_four {n : ℕ} {K : ℤ} {S P Q : ℕ} {k d h M : ℝ} {w : ℤ → ℝ}
    (hh : 0 < h) (hd : d = (K : ℝ) * h) (hd0 : 0 ≤ d)
    (hM0 : 0 ≤ M) (hM : M ≤ ((S : ℝ) + 1) * h)
    (hw : ∀ i ∈ chainIdx n, 0 < w i)
    (tab : AdmissibleTables n K S P Q h w) :
    Phi k M tab - (k ^ 2 / 4 + 3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, w i ≤
      G_four k d n w := by
  have := feasibleDisp_nonempty hd0 n
  refine le_ciInf fun u_sub => ?_
  rcases u_sub with ⟨u, hu⟩
  refine le_trans ?_ (T_split_le_T_four k d n w u hw)
  -- For each v ∈ [0, 1), map roundGrid h v (u i) to a feasible grid configuration cfg_v
  let cfgOf : ℝ → ℤ → Option ℤ := fun v i =>
    let m := ⌊u i / h + v⌋
    if |m| ≤ (S : ℤ) then some m else none
  have hfeas : ∀ v : ℝ, isFeasibleConfig n K S (cfgOf v) := by
    intro v
    constructor
    · intro i _ m hm
      dsimp only [cfgOf] at hm
      split_ifs at hm with hle
      injection hm with hmeq; subst hmeq; exact hle
    · intro i hi m₁ m₂ hm₁ hm₂
      dsimp only [cfgOf] at hm₁ hm₂
      split_ifs at hm₁ with h1
      split_ifs at hm₂ with h2
      injection hm₁ with e1; injection hm₂ with e2
      subst e1; subst e2
      have hgap := (grid_rounding_gap_values hh hd (u i) (u (i + 1)) v).2.1 (hu i hi)
      have heq : d + roundGrid h v (u (i + 1)) - roundGrid h v (u i) =
          ((K + ⌊u (i + 1) / h + v⌋ - ⌊u i / h + v⌋ : ℤ) : ℝ) * h := by
        unfold roundGrid; rw [hd]; push_cast; ring
      rw [heq] at hgap
      have hnonneg : (0 : ℝ) ≤ (K + ⌊u (i + 1) / h + v⌋ - ⌊u i / h + v⌋ : ℤ) :=
        nonneg_of_mul_nonneg_left hgap hh
      exact_mod_cast hnonneg
  -- Pointwise bound for every v: Phi ≤ configCost (cfgOf v) ≤ rounded control + F + true DL/DR
  have hpt : ∀ v : ℝ,
      Phi k M tab ≤
        ∑ i ∈ chainIdx n, k ^ 2 * w i * (roundGrid h v (u i)) ^ 2 +
        ∑ i ∈ linkIdx n, F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i)) +
        ∑ i ∈ linkIdx n,
          (DL n w i (d + u i - u (i - 1)) (d + u (i + 1) - u i) +
           DR n w i (d + u (i + 1) - u i) (d + u (i + 2) - u (i + 1))) := by
    intro v
    have hPhi_le : Phi k M tab ≤ configCost k M tab (cfgOf v) :=
      ciInf_le (Phi_bddBelow hw k M tab) ⟨cfgOf v, hfeas v⟩
    refine hPhi_le.trans ?_
    unfold configCost
    refine add_le_add (add_le_add ?_ ?_) ?_
    · -- Control cost: gridCharge (cfgOf v i) ≤ (roundGrid h v (u i))^2
      refine sum_le_sum fun i hi => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg k) (hw i hi).le)
      dsimp only [cfgOf]
      split_ifs with hle
      · simp only [gridCharge, roundGrid]; ring_nf; exact le_rfl
      · simp only [gridCharge, roundGrid]
        have hge : (S : ℤ) + 1 ≤ |⌊u i / h + v⌋| := by omega
        have hgeR : ((S : ℝ) + 1) * h ≤ |(⌊u i / h + v⌋ : ℝ)| * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hh.le
        have hMle : M ≤ |h * (⌊u i / h + v⌋ : ℝ)| := by
          rw [abs_mul, abs_of_pos hh, mul_comm]
          exact hM.trans hgeR
        rw [← sq_abs (h * (⌊u i / h + v⌋ : ℝ))]
        exact pow_le_pow_left₀ hM0 hMle 2
    · -- F_lo ≤ F_bin
      refine sum_le_sum fun i hi => ?_
      have hi0 : i ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
      have hi1 : i + 1 ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
      have hFnn : 0 ≤ F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i)) := by
        unfold F_bin
        exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y =>
          psi_nonneg (mul_nonneg (hw i hi0).le (phi_nonneg _)) (mul_nonneg (hw (i + 1) hi1).le (phi_nonneg _)))
      cases hci : cfgOf v i with
      | none => simpa using hFnn
      | some m₁ =>
        cases hci1 : cfgOf v (i + 1) with
        | none => simpa using hFnn
        | some m₂ =>
          have hm1_le : |m₁| ≤ (S : ℤ) := (hfeas v).1 i hi0 m₁ hci
          have hm2_le : |m₂| ≤ (S : ℤ) := (hfeas v).1 (i + 1) hi1 m₂ hci1
          have hgap0 : 0 ≤ K + m₂ - m₁ := (hfeas v).2 i hi m₁ m₂ hci hci1
          have hgap_ub : K + m₂ - m₁ ≤ K + 2 * (S : ℤ) := by
            have := abs_le.mp hm1_le; have := abs_le.mp hm2_le; omega
          have hm1_eq : ⌊u i / h + v⌋ = m₁ := by
            dsimp only [cfgOf] at hci; split_ifs at hci <;> simp_all
          have hm2_eq : ⌊u (i + 1) / h + v⌋ = m₂ := by
            dsimp only [cfgOf] at hci1; split_ifs at hci1 <;> simp_all
          have ht'_eq : d + roundGrid h v (u (i + 1)) - roundGrid h v (u i) =
              ((K + m₂ - m₁ : ℤ) : ℝ) * h := by
            unfold roundGrid; rw [hd, hm1_eq, hm2_eq]; push_cast; ring
          rw [ht'_eq]
          exact tab.F_lo_le i hi (K + m₂ - m₁) hgap0 hgap_ub
    · -- DL_lo + DR_lo ≤ DL + DR
      have hsplit_D : ∑ i ∈ linkIdx n,
          (if i - 1 ∈ chainIdx n then
            match cfgOf v (i - 1), cfgOf v i, cfgOf v (i + 1) with
            | some m₀, some m₁, some m₂ =>
                tab.DL_lo i (K + m₁ - m₀) (K + m₂ - m₁) +
                tab.DR_lo (i - 1) (K + m₁ - m₀) (K + m₂ - m₁)
            | _, _, _ => 0
          else 0) =
          (∑ i ∈ linkIdx n,
            if i - 1 ∈ chainIdx n then
              match cfgOf v (i - 1), cfgOf v i, cfgOf v (i + 1) with
              | some m₀, some m₁, some m₂ => tab.DL_lo i (K + m₁ - m₀) (K + m₂ - m₁)
              | _, _, _ => 0
            else 0) +
          (∑ i ∈ linkIdx n,
            if i - 1 ∈ chainIdx n then
              match cfgOf v (i - 1), cfgOf v i, cfgOf v (i + 1) with
              | some m₀, some m₁, some m₂ => tab.DR_lo (i - 1) (K + m₁ - m₀) (K + m₂ - m₁)
              | _, _, _ => 0
            else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs
        · cases cfgOf v (i - 1) <;> cases cfgOf v i <;> cases cfgOf v (i + 1) <;> simp
        · simp
      rw [hsplit_D, sum_add_distrib]
      refine add_le_add ?_ ?_
      · -- DL part
        refine sum_le_sum fun i hi => ?_
        have hDLnn : 0 ≤ DL n w i (d + u i - u (i - 1)) (d + u (i + 1) - u i) := by
          unfold DL
          split_ifs with hm
          · have hi0 : i ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
            have hi1 : i + 1 ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
            exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y =>
              dlKernel_nonneg (mul_pos (hw i hi0) (phi_pos _))
                (mul_nonneg (hw _ hm).le (phi_nonneg _))
                (mul_pos (hw (i + 1) hi1) (phi_pos _)))
          · exact le_rfl
        split_ifs with hm
        · cases hc0 : cfgOf v (i - 1) with
          | none => simpa using hDLnn
          | some m₀ =>
            cases hc1 : cfgOf v i with
            | none => simpa using hDLnn
            | some m₁ =>
              cases hc2 : cfgOf v (i + 1) with
              | none => simpa using hDLnn
              | some m₂ =>
                by_cases hrange : 0 ≤ K + m₁ - m₀ ∧ K + m₁ - m₀ ≤ (P : ℤ) ∧
                    0 ≤ K + m₂ - m₁ ∧ K + m₂ - m₁ ≤ (Q : ℤ)
                · have hm0_eq : ⌊u (i - 1) / h + v⌋ = m₀ := by
                    dsimp only [cfgOf] at hc0; split_ifs at hc0 <;> simp_all
                  have hm1_eq : ⌊u i / h + v⌋ = m₁ := by
                    dsimp only [cfgOf] at hc1; split_ifs at hc1 <;> simp_all
                  have hm2_eq : ⌊u (i + 1) / h + v⌋ = m₂ := by
                    dsimp only [cfgOf] at hc2; split_ifs at hc2 <;> simp_all
                  have hi_prev : i - 1 ∈ linkIdx n := by
                    simp only [linkIdx, chainIdx, mem_Icc] at hi hm ⊢; omega
                  have hg0 : 0 ≤ d + u i - u (i - 1) := by
                    simpa [sub_add_cancel] using hu (i - 1) hi_prev
                  have ht0 : 0 ≤ d + u (i + 1) - u i := hu i hi
                  have hgd : |d + u i - u (i - 1) - ((K + m₁ - m₀ : ℤ) : ℝ) * h| ≤ h := by
                    have hlt := (grid_rounding_gap_values hh hd (u (i - 1)) (u i) v).2.2
                    have heq : d + roundGrid h v (u i) - roundGrid h v (u (i - 1)) =
                        ((K + m₁ - m₀ : ℤ) : ℝ) * h := by
                      unfold roundGrid; rw [hd, hm0_eq, hm1_eq]; push_cast; ring
                    rw [heq, abs_sub_comm] at hlt
                    exact hlt.le
                  have htd : |d + u (i + 1) - u i - ((K + m₂ - m₁ : ℤ) : ℝ) * h| ≤ h := by
                    have hlt := (grid_rounding_gap_values hh hd (u i) (u (i + 1)) v).2.2
                    have heq : d + roundGrid h v (u (i + 1)) - roundGrid h v (u i) =
                        ((K + m₂ - m₁ : ℤ) : ℝ) * h := by
                      unfold roundGrid; rw [hd, hm1_eq, hm2_eq]; push_cast; ring
                    rw [heq, abs_sub_comm] at hlt
                    exact hlt.le
                  exact tab.DL_lo_le i hi (K + m₁ - m₀) (K + m₂ - m₁)
                    hrange.1 hrange.2.1 hrange.2.2.1 hrange.2.2.2 _ _ hg0 ht0 hgd htd
                · dsimp only
                  rw [tab.DL_lo_zero_out i _ _ hrange]
                  exact hDLnn
        · exact hDLnn
      · -- DR part: reindex i ↦ j = i - 1
        have hDRnn : ∀ j ∈ linkIdx n,
            0 ≤ DR n w j (d + u (j + 1) - u j) (d + u (j + 2) - u (j + 1)) := by
          intro j hj
          unfold DR
          split_ifs with hm
          · have hj0 : j ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hj ⊢; omega
            have hj1 : j + 1 ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hj ⊢; omega
            exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y =>
              drKernel_nonneg (mul_pos (hw j hj0) (phi_pos _))
                (mul_pos (hw (j + 1) hj1) (phi_pos _))
                (mul_nonneg (hw _ hm).le (phi_nonneg _)))
          · exact le_rfl
        have hreindex : ∑ i ∈ linkIdx n,
            (if i - 1 ∈ chainIdx n then
              match cfgOf v (i - 1), cfgOf v i, cfgOf v (i + 1) with
              | some m₀, some m₁, some m₂ => tab.DR_lo (i - 1) (K + m₁ - m₀) (K + m₂ - m₁)
              | _, _, _ => 0
            else 0) =
            ∑ j ∈ linkIdx n,
            (if j + 2 ∈ chainIdx n then
              match cfgOf v j, cfgOf v (j + 1), cfgOf v (j + 2) with
              | some m₀, some m₁, some m₂ => tab.DR_lo j (K + m₁ - m₀) (K + m₂ - m₁)
              | _, _, _ => 0
            else 0) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [mem_filter, linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
          · intro j hj
            simp only [mem_filter, linkIdx, chainIdx, mem_Icc] at hj ⊢; omega
          · intro i _; omega
          · intro j _; omega
          · intro i _
            have h1 : i - 1 + 1 = i := by omega
            have h2 : i - 1 + 2 = i + 1 := by omega
            rw [h1, h2]
        rw [hreindex]
        refine sum_le_sum fun j hj => ?_
        split_ifs with hm
        · cases hc0 : cfgOf v j with
          | none => simpa using hDRnn j hj
          | some m₀ =>
            cases hc1 : cfgOf v (j + 1) with
            | none => simpa using hDRnn j hj
            | some m₁ =>
              cases hc2 : cfgOf v (j + 2) with
              | none => simpa using hDRnn j hj
              | some m₂ =>
                by_cases hrange : 0 ≤ K + m₁ - m₀ ∧ K + m₁ - m₀ ≤ (Q : ℤ) ∧
                    0 ≤ K + m₂ - m₁ ∧ K + m₂ - m₁ ≤ (P : ℤ)
                · have hm0_eq : ⌊u j / h + v⌋ = m₀ := by
                    dsimp only [cfgOf] at hc0; split_ifs at hc0 <;> simp_all
                  have hm1_eq : ⌊u (j + 1) / h + v⌋ = m₁ := by
                    dsimp only [cfgOf] at hc1; split_ifs at hc1 <;> simp_all
                  have hm2_eq : ⌊u (j + 2) / h + v⌋ = m₂ := by
                    dsimp only [cfgOf] at hc2; split_ifs at hc2 <;> simp_all
                  have hj_next : j + 1 ∈ linkIdx n := by
                    simp only [linkIdx, chainIdx, mem_Icc] at hj hm ⊢; omega
                  have ht0 : 0 ≤ d + u (j + 1) - u j := hu j hj
                  have hg0 : 0 ≤ d + u (j + 2) - u (j + 1) := by
                    simpa [add_assoc] using hu (j + 1) hj_next
                  have htd : |d + u (j + 1) - u j - ((K + m₁ - m₀ : ℤ) : ℝ) * h| ≤ h := by
                    have hlt := (grid_rounding_gap_values hh hd (u j) (u (j + 1)) v).2.2
                    have heq : d + roundGrid h v (u (j + 1)) - roundGrid h v (u j) =
                        ((K + m₁ - m₀ : ℤ) : ℝ) * h := by
                      unfold roundGrid; rw [hd, hm0_eq, hm1_eq]; push_cast; ring
                    rw [heq, abs_sub_comm] at hlt
                    exact hlt.le
                  have hgd : |d + u (j + 2) - u (j + 1) - ((K + m₂ - m₁ : ℤ) : ℝ) * h| ≤ h := by
                    have hlt := (grid_rounding_gap_values hh hd (u (j + 1)) (u (j + 2)) v).2.2
                    have heq : d + roundGrid h v (u (j + 2)) - roundGrid h v (u (j + 1)) =
                        ((K + m₂ - m₁ : ℤ) : ℝ) * h := by
                      unfold roundGrid; rw [hd, hm1_eq, hm2_eq]; push_cast; ring
                    rw [heq, abs_sub_comm] at hlt
                    exact hlt.le
                  exact tab.DR_lo_le j hj (K + m₁ - m₀) (K + m₂ - m₁)
                    hrange.1 hrange.2.1 hrange.2.2.1 hrange.2.2.2 _ _ ht0 hg0 htd hgd
                · dsimp only
                  rw [tab.DR_lo_zero_out j _ _ hrange]
                  exact hDRnn j hj
        · exact hDRnn j hj
  -- Integrate hpt over v ∈ [0, 1] and apply Lemma 6 (grid_rounding_cost_bound)
  have hint_ctrl : IntervalIntegrable (fun v => ∑ i ∈ chainIdx n, k ^ 2 * w i * (roundGrid h v (u i)) ^ 2)
      volume 0 1 := intervalIntegrable_sum_finset _ _ fun i _ =>
    (intervalIntegrable_floor_add (u i / h) (fun m => (h * (m : ℝ)) ^ 2)).const_mul _
  have hint_F : IntervalIntegrable (fun v => ∑ i ∈ linkIdx n,
      F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i))) volume 0 1 :=
    intervalIntegrable_sum_finset _ _ fun i _ =>
      intervalIntegrable_gap_fn hh (u i) (u (i + 1)) (F_bin (w i) (w (i + 1)))
  set Dconst : ℝ := ∑ i ∈ linkIdx n,
    (DL n w i (d + u i - u (i - 1)) (d + u (i + 1) - u i) +
     DR n w i (d + u (i + 1) - u i) (d + u (i + 2) - u (i + 1)))
  have hint_all : IntervalIntegrable (fun v =>
      (∑ i ∈ chainIdx n, k ^ 2 * w i * (roundGrid h v (u i)) ^ 2 +
       ∑ i ∈ linkIdx n, F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i))) +
      Dconst) volume 0 1 := (hint_ctrl.add hint_F).add intervalIntegrable_const
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const (c := Phi k M tab)) hint_all (fun v _ => hpt v)
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hint_ctrl.add hint_F) (intervalIntegrable_const (c := Dconst)),
    intervalIntegral.integral_const] at hint_mono
  simp only [sub_zero, one_smul] at hint_mono
  have hround := grid_rounding_cost_bound (k := k) hh hd w u hw hu
  unfold T_split
  have hsplit_T : ∑ i ∈ linkIdx n,
      (F_bin (w i) (w (i + 1)) (d + u (i + 1) - u i) +
       DL n w i (d + u i - u (i - 1)) (d + u (i + 1) - u i) +
       DR n w i (d + u (i + 1) - u i) (d + u (i + 2) - u (i + 1))) =
      ∑ i ∈ linkIdx n, F_bin (w i) (w (i + 1)) (d + u (i + 1) - u i) + Dconst := by
    dsimp only [Dconst]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  linarith

/-- Total weight integral bound: `∫_0^{d/2} ∑_{|i| ≤ n} w_i(r) dr ≤ σ √(2π) / 2`. -/
lemma integral_sum_chainW_le {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (n : ℕ) :
    ∫ r in (0 : ℝ)..(d / 2), ∑ i ∈ chainIdx n, chainW σ d r i ≤
      σ * Real.sqrt (2 * Real.pi) / 2 := by
  have hcont : Continuous (fun r => ∑ i ∈ chainIdx n, chainW σ d r i) := by
    have h1 : ∀ i : ℤ, Continuous (fun r => chainW σ d r i) := fun i => by
      unfold chainW chainX; fun_prop
    classical
    induction (chainIdx n) using Finset.induction_on with
    | empty => simp; exact continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h1 a).add ih
  -- Evenness: ∑_{i ∈ chainIdx n} w_i(-r) = ∑_{i ∈ chainIdx n} w_i(r)
  have heven : ∀ r, ∑ i ∈ chainIdx n, chainW σ d (-r) i = ∑ i ∈ chainIdx n, chainW σ d r i := by
    intro r
    refine Finset.sum_nbij' (fun i => -i) (fun i => -i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [chainIdx, mem_Icc] at hi ⊢; omega
    · intro i hi; simp only [chainIdx, mem_Icc] at hi ⊢; omega
    · intro i _; exact neg_neg i
    · intro i _; exact neg_neg i
    · intro i _; unfold chainW chainX; push_cast; congr 2; ring
  -- Convert to lintegral and bound by full Gaussian integral using lintegral_lattice_decomp
  have hgauss_int : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * σ ^ 2))) =
      ENNReal.ofReal (σ * Real.sqrt (2 * Real.pi)) := by
    have hint : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
      have h := integrable_exp_neg_mul_sq (b := 1 / (2 * σ ^ 2)) (by positivity)
      convert h using 1; ext x; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
    congr 1
    have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) =
        fun x => Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by ext x; congr 1; ring
    rw [h1, integral_gaussian (1 / (2 * σ ^ 2))]
    have h2 : Real.pi / (1 / (2 * σ ^ 2)) = σ ^ 2 * (2 * Real.pi) := by field_simp
    rw [h2, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hdecomp := lintegral_lattice_decomp hd
    (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * σ ^ 2))))
    (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hle_full : ∫⁻ r in Set.Ico (-d / 2) (d / 2),
      ENNReal.ofReal (∑ i ∈ chainIdx n, chainW σ d r i) ≤
      ENNReal.ofReal (σ * Real.sqrt (2 * Real.pi)) := by
    rw [← hgauss_int, hdecomp]
    refine lintegral_mono fun r => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (chainW_pos σ d r i).le)]
    exact sum_le_tsum (chainIdx n)
  -- Split Ico (-d/2) (d/2) into Ico (-d/2) 0 ∪ Ico 0 (d/2)
  have hsplit_set : Set.Ico (-d / 2) (d / 2) = Set.Ico (-d / 2) 0 ∪ Set.Ico 0 (d / 2) := by
    ext r; simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨h1, h2⟩; rcases lt_or_ge r 0 with hr | hr
      · left; exact ⟨h1, hr⟩
      · right; exact ⟨hr, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj_set : Disjoint (Set.Ico (-d / 2) 0) (Set.Ico 0 (d / 2)) := by
    rw [Set.disjoint_left]; intro r h1 h2; linarith [h1.2, h2.1]
  have hsymm : ∫⁻ r in Set.Ico (-d / 2) 0, ENNReal.ofReal (∑ i ∈ chainIdx n, chainW σ d r i) =
      ∫⁻ r in Set.Ico 0 (d / 2), ENNReal.ofReal (∑ i ∈ chainIdx n, chainW σ d r i) := by
    have h1 : ∫⁻ r in Set.Ico (-d / 2) 0, ENNReal.ofReal (∑ i ∈ chainIdx n, chainW σ d r i) =
        ∫⁻ r in Set.Ioc 0 (d / 2), ENNReal.ofReal (∑ i ∈ chainIdx n, chainW σ d (-r) i) := by
      have hpre : (fun r : ℝ => -r) ⁻¹' Set.Ico (-d / 2) 0 = Set.Ioc 0 (d / 2) := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      rw [← hpre, ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        measurableEmbedding_neg]
    rw [h1]
    simp_rw [heven]
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  rw [hsplit_set, lintegral_union measurableSet_Ico hdisj_set, hsymm, ← two_mul] at hle_full
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc] at hle_full
  have hint_on : IntegrableOn (fun r => ∑ i ∈ chainIdx n, chainW σ d r i) (Set.Ioc 0 (d / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hcont.intervalIntegrable _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    (Filter.Eventually.of_forall fun r => sum_nonneg fun i _ => (chainW_pos σ d r i).le),
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ d / 2)] at hle_full
  have h2eq : (2 : ℝ≥0∞) * ENNReal.ofReal (∫ r in (0 : ℝ)..(d / 2), ∑ i ∈ chainIdx n, chainW σ d r i) =
      ENNReal.ofReal (2 * ∫ r in (0 : ℝ)..(d / 2), ∑ i ∈ chainIdx n, chainW σ d r i) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h2eq] at hle_full
  have hleR := (ENNReal.ofReal_le_ofReal_iff (mul_pos hσ sqrt_two_pi_pos).le).mp hle_full
  linarith

/-- **Proposition 2 (`prop:finite`)**: Finite reduction to the dynamic programme with the
repaired overflow hypothesis `0 ≤ M ≤ (S + 1) h`. -/
theorem finite_reduction {N n S P Q : ℕ} {K : ℤ} {k σ d h q M : ℝ}
    (hN : 0 < N) (hσ : 0 < σ) (hh : 0 < h) (hd : d = (K : ℝ) * h) (hd0 : 0 < d)
    (hM0 : 0 ≤ M) (hM : M ≤ ((S : ℝ) + 1) * h)
    (r : Fin (N + 1) → ℝ) (hr0 : r ⟨0, by omega⟩ = 0) (hrN : r ⟨N, by omega⟩ = d / 2)
    (hrmono : StrictMono r)
    (hq : ∀ j : Fin N, r j.succ - r j.castSucc ≤ q) (hq1 : q ≤ 1)
    (hbound : ((n : ℝ) + 1 / 2) * d ≤ σ ^ 2)
    (w_hat : Fin (N + 1) → ℤ → ℝ)
    (hw_pos : ∀ j, ∀ i ∈ chainIdx n, 0 < w_hat j i)
    (hw_le : ∀ j, ∀ i ∈ chainIdx n, w_hat j i ≤ chainW σ d (r j) i)
    (tabs : ∀ j : Fin (N + 1), AdmissibleTables n K S P Q h (w_hat j))
    (hVn_int : IntervalIntegrable (V_n k σ d n) volume 0 (d / 2))
    (hG_int : ∀ j : Fin N, IntervalIntegrable (fun t => G_four k d n (chainW σ d t)) volume
      (r j.castSucc) (r j.succ))
    (hne : Nonempty {p : (ℝ → ℝ) × (ℝ → ℝ) // Monotone p.1 ∧ Measurable p.2 ∧
      witsenhausenCostENN k σ p.1 p.2 ≠ ⊤}) :
    (2 / (σ * Real.sqrt (2 * Real.pi) * (1 + q ^ 2 / 4))) *
        (∑ j : Fin (N + 1), trapWeight hN r j * Phi k M (tabs j)) -
      (k ^ 2 / 4 + 3 / 4) * h ^ 2 ≤
      J_star_monotone k σ := by
  have hCpos : 0 < σ * Real.sqrt (2 * Real.pi) := mul_pos hσ sqrt_two_pi_pos
  have hqpos : 0 < 1 + q ^ 2 / 4 := by positivity
  -- Step 1: Lemma 1 + G_four ≤ V_n
  have hstep1 : (2 / (σ * Real.sqrt (2 * Real.pi))) *
      ∫ t in (0 : ℝ)..(d / 2), G_four k d n (chainW σ d t) ≤ J_star_monotone k σ := by
    refine le_trans ?_ (residue_genie_bound hσ hd0 hVn_int hne)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hG_int_full : IntervalIntegrable (fun t => G_four k d n (chainW σ d t)) volume 0 (d / 2) := by
      -- Chain the N subintervals
      have hrec : ∀ m (hm : m ≤ N),
          IntervalIntegrable (fun t => G_four k d n (chainW σ d t)) volume 0 (r ⟨m, Nat.lt_succ_of_le hm⟩) := by
        intro m
        induction m with
        | zero => intro _; rw [hr0]
        | succ m ih =>
          intro hm
          have hprev := ih (Nat.le_of_succ_le hm)
          exact hprev.trans (hG_int ⟨m, hm⟩)
      simpa [hrN] using hrec N le_rfl
    exact intervalIntegral.integral_mono_on (by linarith) hG_int_full hVn_int
      (fun t _ => G_four_le_V_n k σ d n t)
  -- Step 2: Lemma 4 (part 1) applied to G_four
  have hstep2 := residue_mesh_G_bound hN hσ hd0.le r hr0 hrN hrmono hq hq1 hbound
    (G := G_four k d n)
    (fun w w' hw hw' hle => G_four_mono k d hd0.le n w w' hw hw' hle)
    (fun c hc w _ => G_four_pos_hom k d hd0.le n hc w)
    (fun w₁ w₂ θ hw₁ hw₂ h0 h1 => G_four_concave k d hd0.le n w₁ w₂ hw₁ hw₂ h0 h1)
    hG_int
  -- Step 3: Per-node bound Φ_j - C h² ∑ w_i(r_j) ≤ G_four(w(r_j))
  have hnode : ∀ j : Fin (N + 1),
      Phi k M (tabs j) - (k ^ 2 / 4 + 3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, chainW σ d (r j) i ≤
        G_four k d n (chainW σ d (r j)) := by
    intro j
    have h1 := Phi_sub_le_G_four (k := k) hh hd hd0.le hM0 hM (hw_pos j) (tabs j)
    have h2 : G_four k d n (w_hat j) ≤ G_four k d n (chainW σ d (r j)) :=
      G_four_mono k d hd0.le n (w_hat j) (chainW σ d (r j)) (hw_pos j) (fun i _ => chainW_pos σ d (r j) i)
        (hw_le j)
    have h3 : ∑ i ∈ chainIdx n, w_hat j i ≤ ∑ i ∈ chainIdx n, chainW σ d (r j) i :=
      sum_le_sum fun i hi => hw_le j i hi
    have hCnn : 0 ≤ (k ^ 2 / 4 + 3 / 4) * h ^ 2 := by positivity
    nlinarith
  -- Trap weights are nonnegative
  have hc_nn : ∀ j : Fin (N + 1), 0 ≤ trapWeight hN r j := by
    intro j
    unfold trapWeight
    split_ifs with h0 hlast
    · exact div_nonneg (sub_nonneg.mpr (hrmono.monotone (by show (0 : ℕ) ≤ 1; omega))) (by norm_num)
    · exact div_nonneg (sub_nonneg.mpr (hrmono.monotone (by show N - 1 ≤ N; omega))) (by norm_num)
    · exact div_nonneg (sub_nonneg.mpr (hrmono.monotone (by show j.1 - 1 ≤ j.1 + 1; omega))) (by norm_num)
  have hsum_node : ∑ j : Fin (N + 1), trapWeight hN r j * Phi k M (tabs j) -
      (k ^ 2 / 4 + 3 / 4) * h ^ 2 *
        ∑ i ∈ chainIdx n, ∑ j : Fin (N + 1), trapWeight hN r j * chainW σ d (r j) i ≤
      ∑ j : Fin (N + 1), trapWeight hN r j * G_four k d n (chainW σ d (r j)) := by
    have h1 : ∑ j : Fin (N + 1), trapWeight hN r j *
        (Phi k M (tabs j) - (k ^ 2 / 4 + 3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, chainW σ d (r j) i) ≤
        ∑ j : Fin (N + 1), trapWeight hN r j * G_four k d n (chainW σ d (r j)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnode j) (hc_nn j)
    refine le_trans ?_ h1
    have hrew : ∑ j : Fin (N + 1), trapWeight hN r j *
        (Phi k M (tabs j) - (k ^ 2 / 4 + 3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, chainW σ d (r j) i) =
        ∑ j : Fin (N + 1), trapWeight hN r j * Phi k M (tabs j) -
        (k ^ 2 / 4 + 3 / 4) * h ^ 2 *
          ∑ i ∈ chainIdx n, ∑ j : Fin (N + 1), trapWeight hN r j * chainW σ d (r j) i := by
      simp_rw [mul_sub, sum_sub_distrib]
      congr 1
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, mul_sum]
      rw [show (k ^ 2 / 4 + 3 / 4) * h ^ 2 * ∑ x ∈ chainIdx n, trapWeight hN r j * chainW σ d (r j) x =
          ∑ x ∈ chainIdx n, (k ^ 2 / 4 + 3 / 4) * h ^ 2 * (trapWeight hN r j * chainW σ d (r j) x) by rw [mul_sum]]
      refine sum_congr rfl fun i _ => by ring
    exact hrew.ge
  -- Step 4: Lemma 4 (part 2) on the weight sum + total weight integral bound
  have hw_sum_le : ∑ i ∈ chainIdx n, ∑ j : Fin (N + 1), trapWeight hN r j * chainW σ d (r j) i ≤
      (1 + q ^ 2 / 4) * (σ * Real.sqrt (2 * Real.pi) / 2) := by
    have h1 : ∑ i ∈ chainIdx n, ∑ j : Fin (N + 1), trapWeight hN r j * chainW σ d (r j) i ≤
        ∑ i ∈ chainIdx n, (1 + q ^ 2 / 4) * ∫ t in (0 : ℝ)..(d / 2), chainW σ d t i :=
      sum_le_sum fun i hi => residue_mesh_weight_bound hN hσ hd0.le r hr0 hrN hrmono hq hq1 hbound hi
    rw [← mul_sum] at h1
    have hcont_w : ∀ i ∈ chainIdx n, IntervalIntegrable (fun t => chainW σ d t i) volume 0 (d / 2) :=
      fun i _ => (by unfold chainW chainX; fun_prop : Continuous fun t => chainW σ d t i).intervalIntegrable _ _
    rw [← intervalIntegral_sum_finset _ _ hcont_w] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_sum_chainW_le hσ hd0 n) hqpos.le)
  -- Assemble all four steps
  have hpref : 0 < 2 / (σ * Real.sqrt (2 * Real.pi) * (1 + q ^ 2 / 4)) := by positivity
  have hcomb : (2 / (σ * Real.sqrt (2 * Real.pi) * (1 + q ^ 2 / 4))) *
      (∑ j : Fin (N + 1), trapWeight hN r j * G_four k d n (chainW σ d (r j))) ≤
      J_star_monotone k σ := by
    have heq : 2 / (σ * Real.sqrt (2 * Real.pi) * (1 + q ^ 2 / 4)) =
        (2 / (σ * Real.sqrt (2 * Real.pi))) * (1 / (1 + q ^ 2 / 4)) := by
      field_simp [hCpos.ne', hqpos.ne']
    rw [heq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans hstep1
  have hded : (2 / (σ * Real.sqrt (2 * Real.pi) * (1 + q ^ 2 / 4))) *
      ((k ^ 2 / 4 + 3 / 4) * h ^ 2 *
        ∑ i ∈ chainIdx n, ∑ j : Fin (N + 1), trapWeight hN r j * chainW σ d (r j) i) ≤
      (k ^ 2 / 4 + 3 / 4) * h ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hw_sum_le
      (mul_nonneg hpref.le (by positivity : 0 ≤ (k ^ 2 / 4 + 3 / 4) * h ^ 2))
    have hcancel : 2 / (σ * Real.sqrt (2 * Real.pi) * (1 + q ^ 2 / 4)) *
        ((k ^ 2 / 4 + 3 / 4) * h ^ 2 * ((1 + q ^ 2 / 4) * (σ * Real.sqrt (2 * Real.pi) / 2))) =
        (k ^ 2 / 4 + 3 / 4) * h ^ 2 := by
      field_simp [hCpos.ne', hqpos.ne']
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hsum_node hpref.le
  rw [mul_sub] at hfinal
  linarith

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
