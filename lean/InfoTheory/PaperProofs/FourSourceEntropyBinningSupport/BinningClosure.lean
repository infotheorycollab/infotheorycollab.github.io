import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Minimax
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HashBinning

/-!
# Theorem 1 (`thm:binning-closure`): Universal Binning-Closure & `w₀ < 0` Minimax Reduction

This file proves all six parts of Theorem 1 of the manuscript:
1. **(a) `binningClamp_mem_kSourceRegion`**: For `v ∈ kSourceRegion P` and `t ∈ [0, v 0]`,
   `binningClamp P t v ∈ kSourceRegion P`.
2. **(b) `kSourceRegion_lower_v0_envelope`**: Exact lower `v₀`-boundary over `kSourceOutRegion P`.
3. **(c) `kSourceSupport_neg_w0_minimax`** (plus `P_+ = ∅`, `a₀ ≥ ∑_{P_+} w_j`, singleton `P_+`,
   and stochastically dominating channel `j_s` collapse).
4. **(d) `kSourceSupport_large_pos_w0`**: Closed-form support when `w 0 ≥ ∑_{j ∈ P_-} |w j.succ|`.
5. **(e) `kSourceSupport_nonneg_out`**: Simultaneous upper output boundary and breakpoint attainment
   when `∀ j, 0 ≤ w j.succ`.
6. **(f) `kSourceSupport_neg_w0_grid_approx`**: Convexity, Lipschitz constant `2 log₂(|Y₁||Y₂|)`,
   and uniform rational grid reduction of `w₀ < 0` to `w₀ = 0` for `m = 3`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### Part (a): Universal Binning-Closure (`binningClamp_mem_kSourceRegion`) -/

/-- Helper: `parallelPhi` for `d = 1` simplifies to `min (H(V₀ | Z)) (R 0)`. -/
lemma parallelPhi_one {Ω V₀ : Type} [Fintype Ω] [Fintype V₀]
    (J : ProbDist ((∀ _ : Fin 1, V₀) × Ω)) (R : Fin 1 → ℝ) :
    parallelPhi J R = min (condEntropy (J.map (fun t => (t.1 0, t.2)))) (R 0) := by
  unfold parallelPhi
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · have hle := Finset.inf'_le (f := fun S : Finset (Fin 1) =>
        condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, R l)
        (Finset.mem_univ Finset.univ)
      simp only [Finset.compl_univ, Finset.sum_empty, add_zero] at hle
      refine le_trans hle (le_of_eq ?_)
      let e1 : (∀ l : (Finset.univ : Finset (Fin 1)), V₀) ≃ V₀ :=
        { toFun := fun f => f ⟨0, Finset.mem_univ _⟩
          invFun := fun v _ => v
          left_inv := fun f => by funext ⟨l, hl⟩; fin_cases l; rfl
          right_inv := fun _ => rfl }
      have h := condEntropy_map_prodCongr
        (J.map (fun t => ((fun l : (Finset.univ : Finset (Fin 1)) => t.1 l.1), t.2)))
        e1 (Equiv.refl Ω)
      rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
    · have hle := Finset.inf'_le (f := fun S : Finset (Fin 1) =>
        condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, R l)
        (Finset.mem_univ ∅)
      simp only [Finset.compl_empty, Fin.sum_univ_one] at hle
      have h0 : condEntropy (J.map (fun t => ((fun l : (∅ : Finset (Fin 1)) => t.1 l.1), t.2))) = 0 := by
        apply le_antisymm _ (condEntropy_nonneg _)
        calc condEntropy _ ≤ shannonEntropy ((J.map (fun t => ((fun l : (∅ : Finset (Fin 1)) => t.1 l.1), t.2))).fst) :=
              condEntropy_le_shannonEntropy _
          _ ≤ log2 (Fintype.card (∀ l : (∅ : Finset (Fin 1)), V₀) : ℝ) := shannonEntropy_le_log2_card _
          _ = 0 := by
              haveI : Unique (∀ l : (∅ : Finset (Fin 1)), V₀) :=
                ⟨⟨fun l => absurd l.2 (Finset.notMem_empty _)⟩, fun g => funext fun l => absurd l.2 (Finset.notMem_empty _)⟩
              rw [Fintype.card_unique]; simp [log2]
      linarith
  · rw [Finset.le_inf'_iff]
    intro S _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = Finset.univ := by ext l; fin_cases l; simp [h0]
      subst hS
      simp only [Finset.compl_univ, Finset.sum_empty, add_zero]
      let e1 : (∀ l : (Finset.univ : Finset (Fin 1)), V₀) ≃ V₀ :=
        { toFun := fun f => f ⟨0, Finset.mem_univ _⟩
          invFun := fun v _ => v
          left_inv := fun f => by funext ⟨l, hl⟩; fin_cases l; rfl
          right_inv := fun _ => rfl }
      have h := condEntropy_map_prodCongr
        (J.map (fun t => ((fun l : (Finset.univ : Finset (Fin 1)) => t.1 l.1), t.2)))
        e1 (Equiv.refl Ω)
      rw [InfoTheory.Bridge.map_comp_eq] at h
      rw [← h]; exact min_le_left _ _
    · have hS : S = ∅ := by ext l; fin_cases l; simp [h0]
      subst hS
      simp only [Finset.compl_empty, Fin.sum_univ_one]
      have hnn := condEntropy_nonneg (J.map (fun t => ((fun l : (∅ : Finset (Fin 1)) => t.1 l.1), t.2)))
      linarith [min_le_right (condEntropy (J.map (fun t => (t.1 0, t.2)))) (R 0)]

/-- Binning-closure on a finite-block encoder tuple `v ∈ kSourceSet P`. -/
lemma binningClamp_mem_kSourceRegion_of_set {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {v : Fin (m + 1) → ℝ} (hv : v ∈ kSourceSet P)
    {t : ℝ} (ht0 : 0 ≤ t) (htv : t ≤ v 0) :
    binningClamp P t v ∈ kSourceRegion P := by
  classical
  rcases hv with ⟨n, K, f, hn, hK, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let v := kSourceTuple P n K f
  let R0 : ℝ := (n : ℝ) * (v 0 - t)
  have hR0_nn : 0 ≤ R0 := mul_nonneg hn_pos.le (by linarith)
  -- Super-letter distribution on (V₀ = X^n) × (Z₀ = Fin K, Z_{j+1} = Y_j^n × Fin K)
  let V : Fin 1 → Type := fun _ => Fin n → X
  let Z : Fin (m + 1) → Type := fun r =>
    if h0 : r.1 = 0 then Fin K else (Fin n → Y ⟨r.1 - 1, by omega⟩) × Fin K
  haveI : ∀ l : Fin 1, Fintype (V l) := fun _ => inferInstance
  haveI : ∀ l : Fin 1, DecidableEq (V l) := fun _ => Classical.decEq _
  haveI : ∀ r : Fin (m + 1), Fintype (Z r) := fun r => by
    dsimp only [Z]; split_ifs <;> infer_instance
  haveI : ∀ r : Fin (m + 1), DecidableEq (Z r) := fun _ => Classical.decEq _
  let extractZ : (Fin n → X × (∀ j : Fin m, Y j)) → (∀ r : Fin (m + 1), Z r) := fun w r =>
    if h0 : r.1 = 0 then cast (show Fin K = Z r by dsimp only [Z]; rw [dif_pos h0]) (f (fun i => (w i).1))
    else cast (show ((Fin n → Y ⟨r.1 - 1, by omega⟩) × Fin K) = Z r by dsimp only [Z]; rw [dif_neg h0])
      (fun i => (w i).2 ⟨r.1 - 1, by omega⟩, f (fun i => (w i).1))
  let Psup : ProbDist ((∀ l : Fin 1, V l) × (∀ r : Fin (m + 1), Z r)) :=
    (prodDist P n).map (fun w => (fun _ i => (w i).1, extractZ w))
  obtain ⟨C, hCnn, hhash⟩ := exists_good_parallel_hash Psup (fun _ => R0) (fun _ => hR0_nn)
  -- Key identity: H(X^n | Y_j^n, F) = n * (v 0 + H(Y_j | X) - v (j.succ))
  have hX_given_YjF : ∀ j : Fin m,
      condEntropy ((prodDist P n).map (fun w =>
        (fun i => (w i).1, (fun i => (w i).2 j, f (fun i => (w i).1))))) =
      (n : ℝ) * (v 0 + sourceHYGivenX P j - v j.succ) := by
    intro j
    -- H(X^n, Y_j^n | F) = H(X^n | F) + H(Y_j^n | X^n, F) = H(X^n | F) + n * H(Y_j | X)
    -- and also H(X^n, Y_j^n | F) = H(Y_j^n | F) + H(X^n | Y_j^n, F)!
    have h1 : condEntropy ((prodDist P n).map (fun w =>
          ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1)))) =
        condEntropy ((prodDist P n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1)))) +
        condEntropy ((prodDist P n).map (fun w => (fun i => (w i).2 j, (fun i => (w i).1, f (fun i => (w i).1))))) := by
      unfold condEntropy
      have hs1 : shannonEntropy ((prodDist P n).map (fun w =>
            ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1)))) =
          shannonEntropy ((prodDist P n).map (fun w =>
            (fun i => (w i).2 j, (fun i => (w i).1, f (fun i => (w i).1))))) := by
        have := InfoTheory.Bridge.shannonEntropy_map_injective
          ((prodDist P n).map (fun w => ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1))))
          (f := fun p => (p.1.2, (p.1.1, p.2)))
          (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1)
            (Prod.mk.inj (Prod.mk.inj h).2).2)
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
      have hs2 : ((prodDist P n).map (fun w =>
            (fun i => (w i).2 j, (fun i => (w i).1, f (fun i => (w i).1))))).snd =
          (prodDist P n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1))) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs3 : ((prodDist P n).map (fun w =>
            ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1)))).snd =
          ((prodDist P n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1)))).snd := by
        rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hs1, hs2, hs3]; ring
    have h2 : condEntropy ((prodDist P n).map (fun w =>
          ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1)))) =
        condEntropy ((prodDist P n).map (fun w => (fun i => (w i).2 j, f (fun i => (w i).1)))) +
        condEntropy ((prodDist P n).map (fun w => (fun i => (w i).1, (fun i => (w i).2 j, f (fun i => (w i).1))))) := by
      unfold condEntropy
      have hs1 : shannonEntropy ((prodDist P n).map (fun w =>
            ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1)))) =
          shannonEntropy ((prodDist P n).map (fun w =>
            (fun i => (w i).1, (fun i => (w i).2 j, f (fun i => (w i).1))))) := by
        have := InfoTheory.Bridge.shannonEntropy_map_injective
          ((prodDist P n).map (fun w => ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1))))
          (f := fun p => (p.1.1, (p.1.2, p.2)))
          (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
            (Prod.mk.inj (Prod.mk.inj h).2).2)
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
      have hs2 : ((prodDist P n).map (fun w =>
            (fun i => (w i).1, (fun i => (w i).2 j, f (fun i => (w i).1))))).snd =
          (prodDist P n).map (fun w => (fun i => (w i).2 j, f (fun i => (w i).1))) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs3 : ((prodDist P n).map (fun w =>
            ((fun i => (w i).1, fun i => (w i).2 j), f (fun i => (w i).1)))).snd =
          ((prodDist P n).map (fun w => (fun i => (w i).2 j, f (fun i => (w i).1)))).snd := by
        rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hs1, hs2, hs3]; ring
    have hY_given_XF : condEntropy ((prodDist P n).map (fun w =>
          (fun i => (w i).2 j, (fun i => (w i).1, f (fun i => (w i).1))))) = (n : ℝ) * sourceHYGivenX P j := by
      -- Since F = f(X^n), (X^n, F) is injective in X^n!
      have hdet : condEntropy ((prodDist P n).map (fun w =>
            (fun i => (w i).2 j, (fun i => (w i).1, f (fun i => (w i).1))))) =
          condEntropy ((prodDist P n).map (fun w => (fun i => (w i).2 j, fun i => (w i).1))) := by
        unfold condEntropy
        have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
          ((prodDist P n).map (fun w => (fun i => (w i).2 j, fun i => (w i).1)))
          (f := fun p => (p.1, (p.2, f p.2)))
          (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        have hs2 := InfoTheory.Bridge.shannonEntropy_map_injective
          ((prodDist P n).map (fun w => fun i => (w i).1))
          (f := fun x => (x, f x)) (fun a b h => (Prod.mk.inj h).1)
        rw [InfoTheory.Bridge.map_comp_eq] at hs1 hs2
        have hsd1 : ((prodDist P n).map (fun w => (fun i => (w i).2 j, (fun i => (w i).1, f (fun i => (w i).1))))).snd =
            (prodDist P n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1))) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have hsd2 : ((prodDist P n).map (fun w => (fun i => (w i).2 j, fun i => (w i).1))).snd =
            (prodDist P n).map (fun w => fun i => (w i).1) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hsd1, hsd2]
        exact congrArg₂ (· - ·) hs1 hs2
      rw [hdet]
      have hpair : (prodDist P n).map (fun w => (fun i => (w i).2 j, fun i => (w i).1)) =
          (prodDist (P.map (fun t => (t.2 j, t.1))) n).map (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
        rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hpair, condEntropy_prodDist_pair]; rfl
    have hv0 : condEntropy ((prodDist P n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1)))) = (n : ℝ) * v 0 := by
      dsimp only [v, kSourceTuple]; simp only [Fin.cases_zero]; field_simp [hn_pos.ne']
    have hvj : condEntropy ((prodDist P n).map (fun w => (fun i => (w i).2 j, f (fun i => (w i).1)))) = (n : ℝ) * v j.succ := by
      dsimp only [v, kSourceTuple]; simp only [Fin.cases_succ]; field_simp [hn_pos.ne']
    linarith
  -- Show binningClamp P t v ∈ closure (kSourceSet P)
  rw [kSourceRegion, Metric.mem_closure_iff]
  intro ε hε
  let A : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (4 * A / (ε * (n : ℝ)) + 1) ((4 * C / (ε * (n : ℝ)) + 1) ^ 2))
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_gt : max (4 * A / (ε * (n : ℝ)) + 1) ((4 * C / (ε * (n : ℝ)) + 1) ^ 2) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right _ _))
  have herr_lt : 2 * (A + C * Real.sqrt (N : ℝ)) / ((N : ℝ) * (n : ℝ)) < ε := by
    have hεn : 0 < ε * (n : ℝ) := mul_pos hε hn_pos
    have h1 : 4 * A / (ε * (n : ℝ)) < (N : ℝ) := by linarith [le_max_left (4 * A / (ε * (n : ℝ)) + 1) ((4 * C / (ε * (n : ℝ)) + 1) ^ 2)]
    have h2 : (4 * C / (ε * (n : ℝ)) + 1) ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have h2s : 4 * C / (ε * (n : ℝ)) < Real.sqrt (N : ℝ) := by
      have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h2
      rw [Real.sqrt_sq (by positivity)] at hlt; linarith
    have hA_term : 2 * A / ((N : ℝ) * (n : ℝ)) < ε / 2 := by
      rw [div_lt_iff₀ (mul_pos hN_pos hn_pos)]
      have := (div_lt_iff₀ hεn).mp h1; nlinarith
    have hC_term : 2 * (C * Real.sqrt (N : ℝ)) / ((N : ℝ) * (n : ℝ)) < ε / 2 := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have : 2 * (C * Real.sqrt (N : ℝ)) / ((N : ℝ) * (n : ℝ)) = 2 * C / (Real.sqrt (N : ℝ) * (n : ℝ)) := by
        calc 2 * (C * Real.sqrt (N : ℝ)) / ((N : ℝ) * (n : ℝ))
            = 2 * (C * Real.sqrt (N : ℝ)) / ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (n : ℝ)) := by rw [hsq]
          _ = 2 * C / (Real.sqrt (N : ℝ) * (n : ℝ)) := by field_simp [hsq_pos.ne', hn_pos.ne']
      rw [this, div_lt_iff₀ (mul_pos hsq_pos hn_pos)]
      have := (div_lt_iff₀ hεn).mp h2s; nlinarith
    have hsp : 2 * (A + C * Real.sqrt (N : ℝ)) / ((N : ℝ) * (n : ℝ)) =
        2 * A / ((N : ℝ) * (n : ℝ)) + 2 * (C * Real.sqrt (N : ℝ)) / ((N : ℝ) * (n : ℝ)) := by ring
    linarith
  -- Obtain good hash B at super-blocklength N
  let KB : Fin 1 → ℕ := fun _ => Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R0)))
  have hKB0 : 1 ≤ KB 0 := Nat.le_max_left _ _
  obtain ⟨B, hB⟩ := hhash N hN1
  -- Build combined encoder f̃ : (Fin (N * n) → X) → Fin (K^N * KB 0)
  let eNn : (Fin N × Fin n) ≃ Fin (N * n) := finProdFinEquiv
  let eOut : ((Fin N → Fin K) × Fin (KB 0)) ≃ Fin (K ^ N * KB 0) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
  let fTilde : (Fin (N * n) → X) → Fin (K ^ N * KB 0) := fun x =>
    eOut (fun a => f (fun b => x (eNn (a, b))), B 0 (fun a b => x (eNn (a, b))))
  refine ⟨kSourceTuple P (N * n) (K ^ N * KB 0) fTilde,
    ⟨N * n, K ^ N * KB 0, fTilde, Nat.mul_pos hN1 hn, Nat.mul_pos (Nat.pow_pos hK) hKB0, rfl⟩, ?_⟩
  -- Relate prodDist P (N * n) to prodDist (prodDist P n) N
  have hprod_Nn : prodDist P (N * n) =
      (prodDist (prodDist P n) N).map (fun w t => w (eNn.symm t).1 (eNn.symm t).2) := by
    let eW : (Fin N → Fin n → X × (∀ j, Y j)) ≃ (Fin (N * n) → X × (∀ j, Y j)) :=
      { toFun := fun w t => w (eNn.symm t).1 (eNn.symm t).2
        invFun := fun z a b => z (eNn (a, b))
        left_inv := fun _ => by funext a b; simp
        right_inv := fun _ => by funext t; simp }
    apply ProbDist.ext_pmf; funext z
    dsimp only [ProbDist.map]
    rw [Finset.sum_eq_single (eW.symm z)]
    · have hite : (fun t => (eW.symm z) (eNn.symm t).1 (eNn.symm t).2) = z := eW.apply_symm_apply z
      rw [if_pos hite]
      simp only [prodDist, eW, Equiv.coe_fn_symm_mk]
      rw [← Fintype.prod_prod_type']
      exact (Fintype.prod_equiv eNn _ _ (fun _ => rfl)).symm
    · intro w _ hne
      have : eW w ≠ z := fun h => hne (by rw [← h]; exact (eW.symm_apply_apply w).symm)
      simp only [show (fun t => w (eNn.symm t).1 (eNn.symm t).2) ≠ z from this, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite hash entropies in terms of prodDist (prodDist P n) N
  have hPsup_prod : prodDist Psup N =
      (prodDist (prodDist P n) N).map (fun w a => (fun _ i => (w a i).1, extractZ (w a))) := by
    dsimp only [Psup]; exact (prodDist_map (prodDist P n) _ N).symm
  -- Evaluate hB 0: Φ(F) = min(n * v 0, R0) = R0
  have hB0 := hB 0
  let eZ0 : Z 0 ≃ Fin K := Equiv.cast (by dsimp only [Z]; simp)
  have heZ0_ext : ∀ w, eZ0 (extractZ w 0) = f (fun i => (w i).1) := fun w => by
    dsimp only [eZ0, extractZ, Equiv.cast_apply]; simp
  have hphi0 : parallelPhi (Psup.map (fun t => (t.1, t.2 0))) (fun _ => R0) = R0 := by
    rw [parallelPhi_one]
    have hce0 : condEntropy ((Psup.map (fun t => (t.1, t.2 0))).map (fun t => (t.1 0, t.2))) = (n : ℝ) * v 0 := by
      have hc := condEntropy_map_prodCongr ((Psup.map (fun t => (t.1, t.2 0))).map (fun t => (t.1 0, t.2))) (Equiv.refl _) eZ0
      rw [← hc]
      dsimp only [Psup, v, kSourceTuple]
      simp only [InfoTheory.Bridge.map_comp_eq, Equiv.refl_apply, Fin.cases_zero]
      have hfn : (fun x => (fun i => (x i).1, eZ0 (extractZ x 0))) = (fun x => (fun i => (x i).1, f (fun i => (x i).1))) :=
        funext fun x => Prod.ext rfl (heZ0_ext x)
      change condEntropy ((prodDist P n).map (fun x => (fun i => (x i).1, eZ0 (extractZ x 0)))) = _
      rw [hfn]; field_simp [hn_pos.ne']
    rw [hce0, min_eq_right (by dsimp only [R0]; nlinarith)]
  have hHB0 : condEntropy ((prodDist Psup N).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 0))) =
      condEntropy ((prodDist (prodDist P n) N).map (fun w =>
        (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) := by
    rw [hPsup_prod, InfoTheory.Bridge.map_comp_eq]
    let e1 : (∀ l : Fin 1, Fin (KB l)) ≃ Fin (KB 0) :=
      { toFun := fun g => g 0, invFun := fun b _ => b
        left_inv := fun g => by funext l; rw [Subsingleton.elim l 0]
        right_inv := fun _ => rfl }
    let eFn0 : (Fin N → Z 0) ≃ (Fin N → Fin K) := Equiv.arrowCongr (Equiv.refl _) eZ0
    have hc := condEntropy_map_prodCongr
      ((prodDist (prodDist P n) N).map (fun w =>
        ((fun l : Fin 1 => B l (fun a b => (w a b).1)), fun a => extractZ (w a) 0)))
      e1 eFn0
    change condEntropy ((prodDist (prodDist P n) N).map (fun w =>
      ((fun l : Fin 1 => B l (fun a b => (w a b).1)), fun a => extractZ (w a) 0))) = _
    rw [← hc, InfoTheory.Bridge.map_comp_eq]
    congr 1
  dsimp only at hB0; rw [hphi0, hHB0] at hB0
  -- Coordinate-wise distance bound
  rw [dist_pi_lt_iff hε]
  intro idx
  refine Fin.cases ?_ ?_ idx
  · -- idx = 0: H(X^{Nn} | F^(N), B*) = N * n * v 0 - H(B* | F^(N))
    have hHX_tilde : condEntropy ((prodDist P (N * n)).map (fun z => (fun i => (z i).1, fTilde (fun i => (z i).1)))) =
        (N : ℝ) * (n : ℝ) * v 0 -
        condEntropy ((prodDist (prodDist P n) N).map (fun w =>
          (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) := by
      rw [hprod_Nn, InfoTheory.Bridge.map_comp_eq]
      let eX : (Fin N → Fin n → X) ≃ (Fin (N * n) → X) :=
        { toFun := fun w t => w (eNn.symm t).1 (eNn.symm t).2
          invFun := fun z a b => z (eNn (a, b))
          left_inv := fun _ => by funext a b; simp
          right_inv := fun _ => by funext t; simp }
      have h1 := condEntropy_map_prodCongr
        ((prodDist (prodDist P n) N).map (fun w =>
          (fun a b => (w a b).1, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1)))))
        eX eOut
      have hmap : (prodDist (prodDist P n) N).map ((fun z => (fun i => (z i).1, fTilde (fun i => (z i).1))) ∘
            (fun w t => w (eNn.symm t).1 (eNn.symm t).2)) =
          ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).1, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))).map
            (fun ab => (eX ab.1, eOut ab.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext w
        refine Prod.ext rfl ?_; simp [fTilde]
      rw [hmap, h1]
      -- Since B* is a function of X^{Nn}, H(X^{Nn} | F^(N), B*) = H(X^{Nn} | F^(N)) - H(B* | F^(N))!
      have hchain : condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).1, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))) =
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).1, fun a => f (fun b => (w a b).1)))) -
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) := by
        unfold condEntropy
        have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
          ((prodDist (prodDist P n) N).map (fun w => (fun a b => (w a b).1, fun a => f (fun b => (w a b).1))))
          (f := fun p => (p.1, (p.2, B 0 p.1)))
          (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        rw [InfoTheory.Bridge.map_comp_eq] at hs1
        have hs2 : shannonEntropy (((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).1, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))).snd) =
            shannonEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            ((prodDist (prodDist P n) N).map (fun w => (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1))))
            (f := fun p => (p.2, p.1)) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
        have hs3 : ((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).1, fun a => f (fun b => (w a b).1)))).snd =
            ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        have hs1' : shannonEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).1, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))) =
            shannonEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).1, fun a => f (fun b => (w a b).1)))) := hs1
        rw [hs1', hs2, hs3]; ring
      rw [hchain]
      have hrep : condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).1, fun a => f (fun b => (w a b).1)))) = (N : ℝ) * (n : ℝ) * v 0 := by
        have hpair : (prodDist (prodDist P n) N).map (fun w => (fun a b => (w a b).1, fun a => f (fun b => (w a b).1))) =
            (prodDist ((prodDist P n).map (fun w => (fun b => (w b).1, f (fun b => (w b).1)))) N).map
              (fun w => (fun a => (w a).1, fun a => (w a).2)) := by
          rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpair, condEntropy_prodDist_pair]
        dsimp only [v, kSourceTuple]; simp only [Fin.cases_zero]
        field_simp [hn_pos.ne']
      rw [hrep]
    change |binningClamp P t v 0 - kSourceTuple P (N * n) (K ^ N * KB 0) fTilde 0| < ε
    simp only [binningClamp, kSourceTuple, Fin.cases_zero]
    rw [hHX_tilde]
    have hdiff : t - ((N : ℝ) * (n : ℝ) * v 0 -
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1))))) / ((N * n : ℕ) : ℝ) =
        -((N : ℝ) * R0 - condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1))))) / ((N : ℝ) * (n : ℝ)) := by
      dsimp only [R0]; push_cast; field_simp [hN_pos.ne', hn_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos hN_pos hn_pos), div_lt_iff₀ (mul_pos hN_pos hn_pos)]
    have hbd := (div_lt_iff₀ (mul_pos hN_pos hn_pos)).mp herr_lt
    rw [abs_of_nonneg hB0.1]
    have hAnn : 0 ≤ A := by positivity
    have hB0_2 := hB0.2
    have hA_eq : A = 2 * ((m + 1 : ℕ) : ℝ) * (1 : ℕ) := by dsimp only [A]; norm_num
    rw [← hA_eq] at hB0_2
    linarith [hB0_2, mul_nonneg hCnn (Real.sqrt_nonneg (N : ℝ))]
  · -- idx = j.succ: H(Y_j^{Nn} | F^(N), B*) = N * n * v j.succ - H(B* | F^(N)) + H(B* | Y_j^{Nn}, F^(N))
    intro j
    have hBj := hB j.succ
    let eZj : Z j.succ ≃ ((Fin n → Y j) × Fin K) := Equiv.cast (by dsimp only [Z]; simp)
    have heZj_ext : ∀ w, eZj (extractZ w j.succ) = (fun i => (w i).2 j, f (fun i => (w i).1)) := fun w => by
      dsimp only [eZj, extractZ, Equiv.cast_apply]; simp
    have hphij : parallelPhi (Psup.map (fun t => (t.1, t.2 j.succ))) (fun _ => R0) =
        min ((n : ℝ) * (v 0 + sourceHYGivenX P j - v j.succ)) R0 := by
      rw [parallelPhi_one]
      congr 1
      have hc := condEntropy_map_prodCongr ((Psup.map (fun t => (t.1, t.2 j.succ))).map (fun t => (t.1 0, t.2))) (Equiv.refl _) eZj
      rw [← hc]
      dsimp only [Psup]; simp only [InfoTheory.Bridge.map_comp_eq, Equiv.refl_apply]
      have hfn : (fun x => (fun i => (x i).1, eZj (extractZ x j.succ))) =
          (fun x => (fun i => (x i).1, (fun i => (x i).2 j, f (fun i => (x i).1)))) :=
        funext fun x => Prod.ext rfl (heZj_ext x)
      change condEntropy ((prodDist P n).map (fun x => (fun i => (x i).1, eZj (extractZ x j.succ)))) = _
      rw [hfn]; exact hX_given_YjF j
    have hHBj : condEntropy ((prodDist Psup N).map (fun w =>
          ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 j.succ))) =
        condEntropy ((prodDist (prodDist P n) N).map (fun w =>
          (B 0 (fun a b => (w a b).1), (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1))))) := by
      rw [hPsup_prod, InfoTheory.Bridge.map_comp_eq]
      let e1 : (∀ l : Fin 1, Fin (KB l)) ≃ Fin (KB 0) :=
        { toFun := fun g => g 0, invFun := fun b _ => b
          left_inv := fun g => by funext l; rw [Subsingleton.elim l 0]
          right_inv := fun _ => rfl }
      let eYF : (Fin N → Z j.succ) ≃ ((Fin N → Fin n → Y j) × (Fin N → Fin K)) :=
        (Equiv.arrowCongr (Equiv.refl _) eZj).trans (Equiv.arrowProdEquivProdArrow _ _ _)
      have hc := condEntropy_map_prodCongr
        ((prodDist (prodDist P n) N).map (fun w =>
          ((fun l : Fin 1 => B l (fun a b => (w a b).1)), fun a => extractZ (w a) j.succ)))
        e1 eYF
      change condEntropy ((prodDist (prodDist P n) N).map (fun w =>
        ((fun l : Fin 1 => B l (fun a b => (w a b).1)), fun a => extractZ (w a) j.succ))) = _
      rw [← hc, InfoTheory.Bridge.map_comp_eq]
      congr 1
    dsimp only at hBj; rw [hphij, hHBj] at hBj
    have hHY_tilde : condEntropy ((prodDist P (N * n)).map (fun z => (fun i => (z i).2 j, fTilde (fun i => (z i).1)))) =
        (N : ℝ) * (n : ℝ) * v j.succ -
        condEntropy ((prodDist (prodDist P n) N).map (fun w =>
          (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) +
        condEntropy ((prodDist (prodDist P n) N).map (fun w =>
          (B 0 (fun a b => (w a b).1), (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1))))) := by
      rw [hprod_Nn, InfoTheory.Bridge.map_comp_eq]
      let eY : (Fin N → Fin n → Y j) ≃ (Fin (N * n) → Y j) :=
        { toFun := fun w t => w (eNn.symm t).1 (eNn.symm t).2
          invFun := fun z a b => z (eNn (a, b))
          left_inv := fun _ => by funext a b; simp
          right_inv := fun _ => by funext t; simp }
      have h1 := condEntropy_map_prodCongr
        ((prodDist (prodDist P n) N).map (fun w =>
          (fun a b => (w a b).2 j, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1)))))
        eY eOut
      have hmap : (prodDist (prodDist P n) N).map ((fun z => (fun i => (z i).2 j, fTilde (fun i => (z i).1))) ∘
            (fun w t => w (eNn.symm t).1 (eNn.symm t).2)) =
          ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).2 j, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))).map
            (fun ab => (eY ab.1, eOut ab.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext w
        refine Prod.ext rfl ?_; simp [fTilde]
      rw [hmap, h1]
      -- H(Y | F, B) = H(Y | F) - H(B | F) + H(B | Y, F)
      have hchain : condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).2 j, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))) =
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1)))) -
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) +
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (B 0 (fun a b => (w a b).1), (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1))))) := by
        unfold condEntropy
        have hs1 : shannonEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).2 j, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))) =
            shannonEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1))))) := by
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            ((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).2 j, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1)))))
            (f := fun p => (p.2.2, (p.1, p.2.1)))
            (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
              (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj h).1))
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        have hs2 : shannonEntropy (((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).2 j, (fun a => f (fun b => (w a b).1), B 0 (fun a b => (w a b).1))))).snd) =
            shannonEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            ((prodDist (prodDist P n) N).map (fun w => (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1))))
            (f := fun p => (p.2, p.1)) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
        have hs3 : ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1))))).snd =
            (prodDist (prodDist P n) N).map (fun w => (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1))) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have hs4 : ((prodDist (prodDist P n) N).map (fun w =>
              (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1)))).snd =
            ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs1, hs2, hs3, hs4]; ring
      rw [hchain]
      have hrep : condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1)))) = (N : ℝ) * (n : ℝ) * v j.succ := by
        have hpair : (prodDist (prodDist P n) N).map (fun w => (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1))) =
            (prodDist ((prodDist P n).map (fun w => (fun b => (w b).2 j, f (fun b => (w b).1)))) N).map
              (fun w => (fun a => (w a).1, fun a => (w a).2)) := by
          rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpair, condEntropy_prodDist_pair]
        dsimp only [v, kSourceTuple]; simp only [Fin.cases_succ]
        field_simp [hn_pos.ne']
      rw [hrep]
    change |binningClamp P t v j.succ - kSourceTuple P (N * n) (K ^ N * KB 0) fTilde j.succ| < ε
    simp only [binningClamp, kSourceTuple, Fin.cases_succ]
    rw [hHY_tilde]
    have hmin_eq : min (v j.succ) (sourceHYGivenX P j + t) =
        v j.succ - (v 0 - t) + min (v 0 + sourceHYGivenX P j - v j.succ) (v 0 - t) := by
      rcases le_total (v j.succ) (sourceHYGivenX P j + t) with h | h
      · rw [min_eq_left h, min_eq_right (by linarith)]; ring
      · rw [min_eq_right h, min_eq_left (by linarith)]; ring
    have hmin_scale : (n : ℝ) * min (v 0 + sourceHYGivenX P j - v j.succ) (v 0 - t) =
        min ((n : ℝ) * (v 0 + sourceHYGivenX P j - v j.succ)) R0 := by
      dsimp only [R0]; rw [mul_min_of_nonneg _ _ hn_pos.le]
    rw [hmin_eq]
    have hdiff : (v j.succ - (v 0 - t) + min (v 0 + sourceHYGivenX P j - v j.succ) (v 0 - t)) -
        ((N : ℝ) * (n : ℝ) * v j.succ -
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))) +
          condEntropy ((prodDist (prodDist P n) N).map (fun w =>
            (B 0 (fun a b => (w a b).1), (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1)))))) /
          ((N * n : ℕ) : ℝ) =
        (((N : ℝ) * min ((n : ℝ) * (v 0 + sourceHYGivenX P j - v j.succ)) R0 -
            condEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), (fun a b => (w a b).2 j, fun a => f (fun b => (w a b).1)))))) -
          ((N : ℝ) * R0 -
            condEntropy ((prodDist (prodDist P n) N).map (fun w =>
              (B 0 (fun a b => (w a b).1), fun a => f (fun b => (w a b).1)))))) / ((N : ℝ) * (n : ℝ)) := by
      rw [← hmin_scale]; dsimp only [R0]; push_cast; field_simp [hN_pos.ne', hn_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hN_pos hn_pos), div_lt_iff₀ (mul_pos hN_pos hn_pos)]
    have hbd := (div_lt_iff₀ (mul_pos hN_pos hn_pos)).mp herr_lt
    rw [abs_lt]
    have hB0_2 := hB0.2
    have hBj_2 := hBj.2
    have hA_eq : A = 2 * ((m + 1 : ℕ) : ℝ) * (1 : ℕ) := by dsimp only [A]; norm_num
    rw [← hA_eq] at hB0_2 hBj_2
    constructor <;> linarith [hB0.1, hB0_2, hBj.1, hBj_2]

/-- **Theorem 1(a) (`thm:binning-closure`)**: Universal binning-closure invariance on `kSourceRegion P`. -/
theorem binningClamp_mem_kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {v : Fin (m + 1) → ℝ} (hv : v ∈ kSourceRegion P)
    {t : ℝ} (ht0 : 0 ≤ t) (htv : t ≤ v 0) :
    binningClamp P t v ∈ kSourceRegion P := by
  rw [kSourceRegion, ← (isClosed_closure (s := kSourceSet P)).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  rw [kSourceRegion, Metric.mem_closure_iff] at hv
  obtain ⟨v', hv', hdist⟩ := hv (ε / 2) (half_pos hε)
  rw [dist_comm] at hdist
  let t' : ℝ := min t (v' 0)
  have ht'0 : 0 ≤ t' := le_min ht0 (kSourceRegion_universal_bounds P (subset_closure hv')).1.1
  have ht'v' : t' ≤ v' 0 := min_le_right _ _
  refine ⟨binningClamp P t' v', binningClamp_mem_kSourceRegion_of_set P hv' ht'0 ht'v', ?_⟩
  rw [dist_pi_lt_iff hε]
  have hdist_coord : ∀ i : Fin (m + 1), |v' i - v i| < ε / 2 := fun i => by
    have := dist_le_pi_dist v' v i
    rw [Real.dist_eq] at this
    linarith
  have ht_diff : |t - t'| < ε / 2 := by
    dsimp only [t']
    rcases le_total t (v' 0) with h | h
    · rw [min_eq_left h, sub_self, abs_zero]; exact half_pos hε
    · rw [min_eq_right h]
      have h0 := hdist_coord 0
      rw [abs_lt] at h0
      rw [abs_of_nonneg (by linarith)]
      linarith
  intro i
  refine Fin.cases ?_ ?_ i
  · change |t - t'| < ε; linarith
  · intro j
    change |min (v j.succ) (sourceHYGivenX P j + t) - min (v' j.succ) (sourceHYGivenX P j + t')| < ε
    have h1 : |min (v j.succ) (sourceHYGivenX P j + t) - min (v' j.succ) (sourceHYGivenX P j + t')| ≤
        max |v j.succ - v' j.succ| |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')| := by
      rw [abs_le]
      constructor
      · have ha : -max |v j.succ - v' j.succ| |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')| ≤ v j.succ - v' j.succ := by
          have := neg_abs_le (v j.succ - v' j.succ)
          linarith [le_max_left |v j.succ - v' j.succ| |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')|]
        have hb : -max |v j.succ - v' j.succ| |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')| ≤
            (sourceHYGivenX P j + t) - (sourceHYGivenX P j + t') := by
          have := neg_abs_le ((sourceHYGivenX P j + t) - (sourceHYGivenX P j + t'))
          linarith [le_max_right |v j.succ - v' j.succ| |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')|]
        rcases le_total (v j.succ) (sourceHYGivenX P j + t) with h | h
        · rw [min_eq_left h]; linarith [min_le_left (v' j.succ) (sourceHYGivenX P j + t')]
        · rw [min_eq_right h]; linarith [min_le_right (v' j.succ) (sourceHYGivenX P j + t')]
      · have ha : v j.succ - v' j.succ ≤ max |v j.succ - v' j.succ| |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')| :=
          le_trans (le_abs_self _) (le_max_left _ _)
        have hb : (sourceHYGivenX P j + t) - (sourceHYGivenX P j + t') ≤
            max |v j.succ - v' j.succ| |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')| :=
          le_trans (le_abs_self _) (le_max_right _ _)
        rcases le_total (v' j.succ) (sourceHYGivenX P j + t') with h | h
        · rw [min_eq_left h]; linarith [min_le_left (v j.succ) (sourceHYGivenX P j + t)]
        · rw [min_eq_right h]; linarith [min_le_right (v j.succ) (sourceHYGivenX P j + t)]
    have h2 : |v j.succ - v' j.succ| < ε / 2 := by rw [abs_sub_comm]; exact hdist_coord j.succ
    have h3 : |(sourceHYGivenX P j + t) - (sourceHYGivenX P j + t')| < ε / 2 := by
      have : (sourceHYGivenX P j + t) - (sourceHYGivenX P j + t') = t - t' := by ring
      rw [this]; exact ht_diff
    linarith [max_lt h2 h3]

/-! ### Part (b): Universal Lower `v₀`-Envelope -/

/-- **Theorem 1(b) (`thm:binning-closure`)**: For every `v_out ∈ kSourceOutRegion P`, the
    minimum `v₀` such that `(v₀, v_out) ∈ kSourceRegion P` is attained and equals
    `max ({0} ∪ {v_out j - H(Y_j | X)})`. -/
theorem kSourceRegion_lower_v0_envelope {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {v_out : Fin m → ℝ} (hv_out : v_out ∈ kSourceOutRegion P) :
    let tStar : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (Fin.cases (0 : ℝ) (fun j : Fin m => v_out j - sourceHYGivenX P j))
    (Fin.cases tStar v_out ∈ kSourceRegion P) ∧
    (∀ v₀ : ℝ, Fin.cases v₀ v_out ∈ kSourceRegion P → tStar ≤ v₀) := by
  intro tStar
  have hle : ∀ v₀ : ℝ, Fin.cases v₀ v_out ∈ kSourceRegion P → tStar ≤ v₀ := by
    intro v₀ hv
    have hb := kSourceRegion_universal_bounds P hv
    dsimp only [tStar]
    rw [Finset.sup'_le_iff]
    intro i _
    refine Fin.cases ?_ ?_ i
    · exact hb.1.1
    · intro j
      have hdiff := hb.2.2.1 j
      simp only [Fin.cases_zero, Fin.cases_succ] at hdiff ⊢
      linarith
  refine ⟨?_, hle⟩
  rcases hv_out with ⟨v, hv, rfl⟩
  have hvv : v = Fin.cases (v 0) (fun j => v j.succ) := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  have ht_le : tStar ≤ v 0 := hle (v 0) (by rwa [← hvv])
  have ht_nn : 0 ≤ tStar :=
    Finset.le_sup' (f := Fin.cases (0 : ℝ) (fun j : Fin m => v j.succ - sourceHYGivenX P j))
      (Finset.mem_univ (0 : Fin (m + 1)))
  have hclamp := binningClamp_mem_kSourceRegion P hv ht_nn ht_le
  convert hclamp using 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [binningClamp, Fin.cases_succ]
  have hj : v j.succ - sourceHYGivenX P j ≤ tStar :=
    Finset.le_sup' (f := Fin.cases (0 : ℝ) (fun j : Fin m => v j.succ - sourceHYGivenX P j))
      (Finset.mem_univ j.succ)
  rw [min_eq_left (by linarith)]

/-! ### Part (c): Minimax Reduction of `w₀ < 0` to `w₀ = 0` -/

private lemma kSourceRegion_exists_bound {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ kSourceRegion P, ∀ i : Fin (m + 1), |v i| ≤ M := by
  let B : Fin (m + 1) → ℝ := Fin.cases (log2 (Fintype.card X : ℝ)) (fun j => log2 (Fintype.card (Y j) : ℝ))
  let M : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty B)
  refine ⟨M, le_max_left _ _, fun v hv i => ?_⟩
  have hb := kSourceRegion_bounded P hv
  have hle : 0 ≤ v i ∧ v i ≤ B i := Fin.cases hb.1 hb.2 i
  rw [abs_of_nonneg hle.1]
  exact le_trans hle.2 (le_trans (Finset.le_sup' B (Finset.mem_univ i)) (le_max_right _ _))

/-- Support function of `kSourceRegion` equals `sSup` over `v ∈ kSourceRegion P`; since
    `kSourceRegion P` is compact and nonempty, `s_P(w) ≤ c ↔ ∀ v ∈ kSourceRegion P, dot w v ≤ c`. -/
lemma kSourceSupport_le_iff {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ) (c : ℝ) :
    kSourceSupport P w ≤ c ↔ ∀ v ∈ kSourceRegion P, dot w v ≤ c := by
  obtain ⟨vStar, hvStar, hsup⟩ := kSourceSupport_attained P w
  constructor
  · intro h v hv
    have : dot w v ≤ kSourceSupport P w := by
      unfold kSourceSupport
      have hbdd : BddAbove { val : ℝ | ∃ u ∈ kSourceRegion P, val = dot w u } := by
        obtain ⟨M, _, hM⟩ := kSourceRegion_exists_bound P
        refine ⟨∑ i, |w i| * M, ?_⟩
        rintro _ ⟨u', hu', rfl⟩
        calc dot w u' = ∑ i, w i * u' i := rfl
          _ ≤ ∑ i, |w i| * M := Finset.sum_le_sum fun i _ =>
              le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM u' hu' i) (abs_nonneg _))
      exact le_csSup hbdd ⟨v, hv, rfl⟩
    linarith
  · intro h; rw [← hsup]; exact h vStar hvStar

lemma dot_le_kSourceSupport {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    {v : Fin (m + 1) → ℝ} (hv : v ∈ kSourceRegion P) :
    dot w v ≤ kSourceSupport P w :=
  (kSourceSupport_le_iff P w (kSourceSupport P w)).mp le_rfl v hv

/-- **Theorem 1(c), trivial case (`P_+ = ∅`)**: when `a₀ > 0` and `∀ j, w_out j ≤ 0`,
    `s_P(-a₀, w_out) = ∑ j, w_out j * H(Y_j | X)`. -/
theorem kSourceSupport_neg_w0_nonpos_out {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (w_out : Fin m → ℝ) (hw : ∀ j, w_out j ≤ 0) :
    kSourceSupport P (Fin.cases (-a₀) w_out) = ∑ j : Fin m, w_out j * sourceHYGivenX P j := by
  apply le_antisymm
  · rw [kSourceSupport_le_iff]
    intro v hv
    have hb := kSourceRegion_universal_bounds P hv
    unfold dot; rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
    have h0 : -a₀ * v 0 ≤ 0 := by nlinarith [hb.1.1]
    have hj : ∑ j : Fin m, w_out j * v j.succ ≤ ∑ j : Fin m, w_out j * sourceHYGivenX P j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonpos_left (hb.2.1 j).1 (hw j)
    linarith
  · have hid := id_point_mem_kSourceRegion P
    have hle := dot_le_kSourceSupport P (Fin.cases (-a₀) w_out) hid
    refine le_trans ?_ hle
    unfold dot; rw [Fin.sum_univ_succ]; simp

/-- **Theorem 1(c), main minimax identity (`eq:sion-red`)**:
    For `a₀ > 0` and `P_+ := {j | 0 < w_out j}` nonempty,
    `s_P(-a₀, w_out) = min_{α ∈ Δ_{P_+}(a₀)} [∑_{j ∈ P_+} α j * H(Y_j | X) + s_P(0, w_out - α)]`. -/
theorem kSourceSupport_neg_w0_minimax {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (w_out : Fin m → ℝ)
    (hPpos : (Finset.univ.filter fun j : Fin m => 0 < w_out j).Nonempty) :
    let Ppos : Finset (Fin m) := Finset.univ.filter fun j => 0 < w_out j
    let Δ : Set (Fin m → ℝ) := { α | (∀ j, 0 ≤ α j) ∧ (∀ j, j ∉ Ppos → α j = 0) ∧ ∑ j ∈ Ppos, α j = a₀ }
    (∃ αStar ∈ Δ,
      kSourceSupport P (Fin.cases (-a₀) w_out) =
        ∑ j ∈ Ppos, αStar j * sourceHYGivenX P j + kSourceSupport P (Fin.cases 0 (w_out - αStar))) ∧
    (∀ α ∈ Δ,
      kSourceSupport P (Fin.cases (-a₀) w_out) ≤
        ∑ j ∈ Ppos, α j * sourceHYGivenX P j + kSourceSupport P (Fin.cases 0 (w_out - α))) := by
  intro Ppos Δ
  -- Bilinear payoff L(v_out, α) := ∑_{j ∈ Ppos} α j * H(Y_j | X) + ∑ j, (w_out j - α j) * v_out j
  let L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun v_out α =>
    ∑ j ∈ Ppos, α j * sourceHYGivenX P j + ∑ j : Fin m, (w_out j - α j) * v_out j
  -- Step 1: Δ is compact, convex, nonempty
  have hΔ_nonempty : Δ.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hPpos
    refine ⟨Pi.single j₀ a₀, ?_, ?_, ?_⟩
    · intro j; by_cases h : j = j₀ <;> simp [Pi.single_apply, h, ha₀.le]
    · intro j hj; have hne : j ≠ j₀ := fun h => hj (h ▸ hj₀); simp [Pi.single_apply, hne]
    · rw [Finset.sum_eq_single j₀]
      · simp [Pi.single_apply]
      · intro j _ hne; simp [Pi.single_apply, hne]
      · intro h; exact absurd hj₀ h
  have hΔ_convex : Convex ℝ Δ := by
    intro α₁ h₁ α₂ h₂ a b ha hb hab
    refine ⟨fun j => add_nonneg (mul_nonneg ha (h₁.1 j)) (mul_nonneg hb (h₂.1 j)),
      fun j hj => by simp [h₁.2.1 j hj, h₂.2.1 j hj], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h₁.2.2, h₂.2.2]
    nlinarith
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) a₀) := by
      intro α hα j _
      refine ⟨hα.1 j, ?_⟩
      by_cases hj : j ∈ Ppos
      · calc α j ≤ ∑ j' ∈ Ppos, α j' := Finset.single_le_sum (fun j' _ => hα.1 j') hj
          _ = a₀ := hα.2.2
      · rw [hα.2.1 j hj]; exact ha₀.le
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    have h1 : IsClosed { α : Fin m → ℝ | ∀ j, 0 ≤ α j } := by
      have : { α : Fin m → ℝ | ∀ j, 0 ≤ α j } = ⋂ j : Fin m, { α | 0 ≤ α j } := by ext α; simp
      rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed { α : Fin m → ℝ | ∀ j, j ∉ Ppos → α j = 0 } := by
      have : { α : Fin m → ℝ | ∀ j, j ∉ Ppos → α j = 0 } = ⋂ (j : Fin m) (_ : j ∉ Ppos), { α | α j = 0 } := by
        ext α; simp
      rw [this]; exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply j) continuous_const
    have h3 : IsClosed { α : Fin m → ℝ | ∑ j ∈ Ppos, α j = a₀ } :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  -- Step 2: Apply bilinear_minimax to X = kSourceOutRegion P, Y = Δ, and L
  have hX_nonempty : (kSourceOutRegion P).Nonempty :=
    ⟨fun j => sourceHYGivenX P j, _, id_point_mem_kSourceRegion P, rfl⟩
  have hL_cont : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) => L p.1 p.2) := by
    dsimp only [L]; fun_prop
  have hL_affL : ∀ y ∈ Δ, ∀ x₁ ∈ kSourceOutRegion P, ∀ x₂ ∈ kSourceOutRegion P,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L (a • x₁ + b • x₂) y = a * L x₁ y + b * L x₂ y := by
    intro y _ x₁ _ x₂ _ a b _ _ hab
    dsimp only [L]
    have h1 : ∑ j : Fin m, (w_out j - y j) * (a • x₁ + b • x₂) j =
        a * (∑ j : Fin m, (w_out j - y j) * x₁ j) + b * (∑ j : Fin m, (w_out j - y j) * x₂ j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j ∈ Ppos, y j * sourceHYGivenX P j =
        (a + b) * ∑ j ∈ Ppos, y j * sourceHYGivenX P j := by rw [hab, one_mul]
    linarith
  have hL_affR : ∀ x ∈ kSourceOutRegion P, ∀ y₁ ∈ Δ, ∀ y₂ ∈ Δ,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L x (a • y₁ + b • y₂) = a * L x y₁ + b * L x y₂ := by
    intro x _ y₁ _ y₂ _ a b _ _ hab
    dsimp only [L]
    have h1 : ∑ j ∈ Ppos, (a • y₁ + b • y₂) j * sourceHYGivenX P j =
        a * (∑ j ∈ Ppos, y₁ j * sourceHYGivenX P j) + b * (∑ j ∈ Ppos, y₂ j * sourceHYGivenX P j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin m, (w_out j - (a • y₁ + b • y₂) j) * x j =
        a * (∑ j : Fin m, (w_out j - y₁ j) * x j) + b * (∑ j : Fin m, (w_out j - y₂ j) * x j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hw : w_out j = (a + b) * w_out j := by rw [hab, one_mul]
      calc (w_out j - (a * y₁ j + b * y₂ j)) * x j
          = ((a + b) * w_out j - (a * y₁ j + b * y₂ j)) * x j := by rw [← hw]
        _ = _ := by ring
    linarith
  have hminimax := bilinear_minimax (kSourceOutRegion P) Δ hX_nonempty hΔ_nonempty
    (kSourceOutRegion_compact P) hΔ_compact (kSourceOutRegion_convex P) hΔ_convex
    L hL_cont hL_affL hL_affR
  -- Convert set-builder notation from bilinear_minimax to image notation
  have hminimax' : sSup ((fun x => sInf ((fun y => L x y) '' Δ)) '' kSourceOutRegion P) =
      sInf ((fun y => sSup ((fun x => L x y) '' kSourceOutRegion P)) '' Δ) := by
    have hLset : ((fun x => sInf ((fun y => L x y) '' Δ)) '' kSourceOutRegion P) =
        { sInf { L x y | y ∈ Δ } | x ∈ kSourceOutRegion P } := by
      ext r; simp only [Set.mem_image, Set.mem_setOf_eq]
      exact exists_congr fun x => and_congr_right fun _ => by
        have h1 : (fun y => L x y) '' Δ = { L x y | y ∈ Δ } := rfl
        rw [h1]
    have hRset : ((fun y => sSup ((fun x => L x y) '' kSourceOutRegion P)) '' Δ) =
        { sSup { L x y | x ∈ kSourceOutRegion P } | y ∈ Δ } := by
      ext r; simp only [Set.mem_image, Set.mem_setOf_eq]
      exact exists_congr fun y => and_congr_right fun _ => by
        have h1 : (fun x => L x y) '' kSourceOutRegion P = { L x y | x ∈ kSourceOutRegion P } := rfl
        rw [h1]
    rw [hLset, hRset]; exact hminimax
  -- Step 3: Identify LHS = s_P(-a₀, w_out) and RHS = inf_{α ∈ Δ} [∑ α_j H(Y_j|X) + s_P(0, w_out - α)]
  have hLHS : sSup ((fun x => sInf ((fun y => L x y) '' Δ)) '' kSourceOutRegion P) =
      kSourceSupport P (Fin.cases (-a₀) w_out) := by
    -- For every x ∈ kSourceOutRegion P, inf_{α ∈ Δ} L(x, α) = -a₀ * max_{j ∈ Ppos} (x j - H(Y_j | X)) + ∑ j, w_out j * x j
    have hinf_eq : ∀ x : Fin m → ℝ,
        sInf ((fun y => L x y) '' Δ) =
        -a₀ * Ppos.sup' hPpos (fun j => x j - sourceHYGivenX P j) + ∑ j : Fin m, w_out j * x j := by
      intro x
      set M := Ppos.sup' hPpos (fun j => x j - sourceHYGivenX P j)
      obtain ⟨j_s, hj_s, hM⟩ := Finset.exists_mem_eq_sup' hPpos (fun j => x j - sourceHYGivenX P j)
      have hα_j : Pi.single j_s a₀ ∈ Δ := by
        refine ⟨fun j => by by_cases h : j = j_s <;> simp [Pi.single_apply, h, ha₀.le],
          fun j hj => by have hne : j ≠ j_s := fun h => hj (h ▸ hj_s); simp [Pi.single_apply, hne], ?_⟩
        rw [Finset.sum_eq_single j_s]
        · simp [Pi.single_apply]
        · intro j _ hne; simp [Pi.single_apply, hne]
        · intro h; exact absurd hj_s h
      apply le_antisymm
      · refine csInf_le ?_ ⟨Pi.single j_s a₀, hα_j, ?_⟩
        · refine ⟨-a₀ * M + ∑ j : Fin m, w_out j * x j, ?_⟩
          rintro _ ⟨α, hα, rfl⟩
          dsimp only [L]
          have hsub : ∑ j : Fin m, (w_out j - α j) * x j =
              ∑ j : Fin m, w_out j * x j - ∑ j ∈ Ppos, α j * x j := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
            symm; refine Finset.sum_subset (Finset.subset_univ Ppos) fun j _ hj => ?_
            rw [hα.2.1 j hj, zero_mul]
          rw [hsub]
          have hle : ∑ j ∈ Ppos, α j * (x j - sourceHYGivenX P j) ≤ a₀ * M := by
            calc ∑ j ∈ Ppos, α j * (x j - sourceHYGivenX P j)
                ≤ ∑ j ∈ Ppos, α j * M := Finset.sum_le_sum fun j hj =>
                    mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => x j - sourceHYGivenX P j) hj) (hα.1 j)
              _ = a₀ * M := by rw [← Finset.sum_mul, hα.2.2]
          simp_rw [mul_sub, Finset.sum_sub_distrib] at hle
          linarith
        · dsimp only [L]
          have h1 : ∑ j ∈ Ppos, (Pi.single j_s a₀ : Fin m → ℝ) j * sourceHYGivenX P j = a₀ * sourceHYGivenX P j_s := by
            rw [Finset.sum_eq_single j_s]
            · simp [Pi.single_apply]
            · intro j _ hne; simp [Pi.single_apply, hne]
            · intro h; exact absurd hj_s h
          have h2 : ∑ j : Fin m, (w_out j - (Pi.single j_s a₀ : Fin m → ℝ) j) * x j =
              ∑ j : Fin m, w_out j * x j - a₀ * x j_s := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
            rw [Finset.sum_eq_single j_s]
            · simp [Pi.single_apply]
            · intro j _ hne; simp [Pi.single_apply, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2]; nlinarith [hM]
      · refine le_csInf ⟨L x (Pi.single j_s a₀), Pi.single j_s a₀, hα_j, rfl⟩ ?_
        rintro _ ⟨α, hα, rfl⟩
        dsimp only [L]
        have hsub : ∑ j : Fin m, (w_out j - α j) * x j =
            ∑ j : Fin m, w_out j * x j - ∑ j ∈ Ppos, α j * x j := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
          symm; refine Finset.sum_subset (Finset.subset_univ Ppos) fun j _ hj => ?_
          rw [hα.2.1 j hj, zero_mul]
        rw [hsub]
        have hle : ∑ j ∈ Ppos, α j * (x j - sourceHYGivenX P j) ≤ a₀ * M := by
          calc ∑ j ∈ Ppos, α j * (x j - sourceHYGivenX P j)
              ≤ ∑ j ∈ Ppos, α j * M := Finset.sum_le_sum fun j hj =>
                  mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => x j - sourceHYGivenX P j) hj) (hα.1 j)
            _ = a₀ * M := by rw [← Finset.sum_mul, hα.2.2]
        simp_rw [mul_sub, Finset.sum_sub_distrib] at hle
        linarith
    apply le_antisymm
    · refine csSup_le (hX_nonempty.image _) ?_
      rintro _ ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      dsimp only; rw [hinf_eq]
      let tv : ℝ := Ppos.sup' hPpos (fun j => v j.succ - sourceHYGivenX P j)
      have hb := kSourceRegion_universal_bounds P hv
      have htv_nn : 0 ≤ tv := by
        obtain ⟨j₀, hj₀⟩ := hPpos
        have h1 : 0 ≤ v j₀.succ - sourceHYGivenX P j₀ := by linarith [(hb.2.1 j₀).1]
        exact le_trans h1 (Finset.le_sup' (fun j => v j.succ - sourceHYGivenX P j) hj₀)
      have htv_le : tv ≤ v 0 := by
        rw [Finset.sup'_le_iff]; intro j _; linarith [hb.2.2.1 j]
      have hcl := binningClamp_mem_kSourceRegion P hv htv_nn htv_le
      have hle := dot_le_kSourceSupport P (Fin.cases (-a₀) w_out) hcl
      refine le_trans ?_ hle
      unfold dot; rw [Fin.sum_univ_succ]; simp only [binningClamp, Fin.cases_zero, Fin.cases_succ]
      have hsum_le : ∑ j : Fin m, w_out j * v j.succ ≤
          ∑ j : Fin m, w_out j * min (v j.succ) (sourceHYGivenX P j + tv) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : 0 < w_out j
        · have hjP : j ∈ Ppos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have htvj : v j.succ - sourceHYGivenX P j ≤ tv :=
            Finset.le_sup' (fun j => v j.succ - sourceHYGivenX P j) hjP
          rw [min_eq_left (by linarith)]
        · exact mul_le_mul_of_nonpos_left (min_le_left _ _) (not_lt.mp hj)
      linarith
    · rw [kSourceSupport_le_iff]
      intro v hv
      have hb := kSourceRegion_universal_bounds P hv
      let x : Fin m → ℝ := fun j => v j.succ
      have hx : x ∈ kSourceOutRegion P := ⟨v, hv, rfl⟩
      have hle_sup : sInf ((fun y => L x y) '' Δ) ≤
          sSup ((fun x => sInf ((fun y => L x y) '' Δ)) '' kSourceOutRegion P) := by
        refine le_csSup ?_ ⟨x, hx, rfl⟩
        -- Bounded above because kSourceOutRegion P is bounded
        obtain ⟨M, _, hM⟩ := kSourceRegion_exists_bound P
        refine ⟨a₀ * (M + ∑ j, |sourceHYGivenX P j|) + ∑ j, |w_out j| * M, ?_⟩
        rintro _ ⟨x', ⟨v', hv', rfl⟩, rfl⟩
        dsimp only; rw [hinf_eq]
        obtain ⟨j₀, hj₀⟩ := hPpos
        have hb' := kSourceRegion_universal_bounds P hv'
        have hsup_nn : 0 ≤ Ppos.sup' ⟨j₀, hj₀⟩ (fun j => v' j.succ - sourceHYGivenX P j) :=
          le_trans (by linarith [(hb'.2.1 j₀).1]) (Finset.le_sup' (fun j => v' j.succ - sourceHYGivenX P j) hj₀)
        have hsum_bd : ∑ j : Fin m, w_out j * v' j.succ ≤ ∑ j : Fin m, |w_out j| * M :=
          Finset.sum_le_sum fun j _ =>
            le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM v' hv' j.succ) (abs_nonneg _))
        have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM v' hv' 0)
        have hH_nn : 0 ≤ ∑ j, |sourceHYGivenX P j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith
      rw [hinf_eq] at hle_sup
      have htv_le : Ppos.sup' hPpos (fun j => v j.succ - sourceHYGivenX P j) ≤ v 0 := by
        rw [Finset.sup'_le_iff]; intro j _; linarith [hb.2.2.1 j]
      unfold dot; rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
      nlinarith
  -- Step 4: Identify RHS = inf_{α ∈ Δ} [∑_{j ∈ Ppos} α j * H(Y_j | X) + s_P(0, w_out - α)]
  have hsup_eq : ∀ α : Fin m → ℝ,
      sSup ((fun x => L x α) '' kSourceOutRegion P) =
      ∑ j ∈ Ppos, α j * sourceHYGivenX P j + kSourceSupport P (Fin.cases 0 (w_out - α)) := by
    intro α
    obtain ⟨vStar, hvStar, hsup⟩ := kSourceSupport_attained P (Fin.cases 0 (w_out - α))
    apply le_antisymm
    · refine csSup_le (hX_nonempty.image _) ?_
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      dsimp only [L]
      have hdot : ∑ j : Fin m, (w_out j - α j) * v j.succ = dot (Fin.cases 0 (w_out - α)) v := by
        unfold dot; rw [Fin.sum_univ_succ]; simp
      rw [hdot]
      linarith [dot_le_kSourceSupport P (Fin.cases 0 (w_out - α)) hv]
    · rw [← hsup]
      have hdot : dot (Fin.cases 0 (w_out - α)) vStar = ∑ j : Fin m, (w_out j - α j) * vStar j.succ := by
        unfold dot; rw [Fin.sum_univ_succ]; simp
      rw [hdot]
      refine le_csSup ?_ ⟨fun j => vStar j.succ, ⟨vStar, hvStar, rfl⟩, rfl⟩
      exact ⟨∑ j ∈ Ppos, α j * sourceHYGivenX P j + kSourceSupport P (Fin.cases 0 (w_out - α)), by
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        dsimp only [L]
        have hd : ∑ j : Fin m, (w_out j - α j) * v j.succ = dot (Fin.cases 0 (w_out - α)) v := by
          unfold dot; rw [Fin.sum_univ_succ]; simp
        rw [hd]; linarith [dot_le_kSourceSupport P (Fin.cases 0 (w_out - α)) hv]⟩
  -- Step 5: Continuity of g(α) := ∑_{j ∈ Ppos} α j * H(Y_j | X) + s_P(0, w_out - α) gives attainment on compact Δ!
  let g : (Fin m → ℝ) → ℝ := fun α =>
    ∑ j ∈ Ppos, α j * sourceHYGivenX P j + kSourceSupport P (Fin.cases 0 (w_out - α))
  have hg_cont : Continuous g := by
    have hsup_cont : Continuous (fun α : Fin m → ℝ => kSourceSupport P (Fin.cases 0 (w_out - α))) := by
      rw [Metric.continuous_iff]
      intro α ε hε
      obtain ⟨M, hM_nn, hM⟩ := kSourceRegion_exists_bound P
      let Lc : ℝ := (m : ℝ) * M + 1
      have hLc_pos : 0 < Lc := by positivity
      refine ⟨ε / Lc, div_pos hε hLc_pos, fun α' hdist => ?_⟩
      rw [Real.dist_eq]
      have hbound : ∀ u₁ u₂ : Fin m → ℝ,
          (∀ j, |u₁ j - u₂ j| < ε / Lc) →
          kSourceSupport P (Fin.cases 0 (w_out - u₁)) - kSourceSupport P (Fin.cases 0 (w_out - u₂)) ≤
            (m : ℝ) * M * (ε / Lc) := by
        intro u₁ u₂ hu
        obtain ⟨vStar, hvStar, hsup1⟩ := kSourceSupport_attained P (Fin.cases 0 (w_out - u₁))
        have hle2 := dot_le_kSourceSupport P (Fin.cases 0 (w_out - u₂)) hvStar
        rw [← hsup1]
        have hdiff : dot (Fin.cases 0 (w_out - u₁)) vStar - dot (Fin.cases 0 (w_out - u₂)) vStar =
            ∑ j : Fin m, (u₂ j - u₁ j) * vStar j.succ := by
          unfold dot; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Pi.sub_apply]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        calc dot (Fin.cases 0 (w_out - u₁)) vStar - kSourceSupport P (Fin.cases 0 (w_out - u₂))
            ≤ dot (Fin.cases 0 (w_out - u₁)) vStar - dot (Fin.cases 0 (w_out - u₂)) vStar := by linarith
          _ = ∑ j : Fin m, (u₂ j - u₁ j) * vStar j.succ := hdiff
          _ ≤ ∑ j : Fin m, (ε / Lc) * M := Finset.sum_le_sum fun j _ => by
              calc (u₂ j - u₁ j) * vStar j.succ ≤ |(u₂ j - u₁ j) * vStar j.succ| := le_abs_self _
                _ = |u₁ j - u₂ j| * |vStar j.succ| := by rw [abs_mul, abs_sub_comm]
                _ ≤ (ε / Lc) * M := mul_le_mul (hu j).le (hM vStar hvStar j.succ) (abs_nonneg _) (div_nonneg hε.le hLc_pos.le)
          _ = (m : ℝ) * M * (ε / Lc) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hu : ∀ j : Fin m, |α' j - α j| < ε / Lc := fun j =>
        lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist α' α j) hdist
      have hu' : ∀ j : Fin m, |α j - α' j| < ε / Lc := fun j => by rw [abs_sub_comm]; exact hu j
      have h1 := hbound α' α hu
      have h2 := hbound α α' hu'
      have hlt : (m : ℝ) * M * (ε / Lc) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hLc_pos]; dsimp only [Lc]; nlinarith
      rw [abs_lt]; constructor <;> linarith
    have hcont_sum : Continuous (fun α : Fin m → ℝ => ∑ j ∈ Ppos, α j * sourceHYGivenX P j) := by
      refine Finset.induction_on Ppos continuous_const fun a s ha ih => ?_
      have h1 : (fun α : Fin m → ℝ => ∑ j ∈ insert a s, α j * sourceHYGivenX P j) =
          fun α => α a * sourceHYGivenX P a + ∑ j ∈ s, α j * sourceHYGivenX P j := by
        funext α; exact Finset.sum_insert ha
      rw [h1]
      exact ((continuous_apply a).mul continuous_const).add ih
    exact hcont_sum.add hsup_cont
  obtain ⟨αStar, hαStar, hmin⟩ := hΔ_compact.exists_isMinOn hΔ_nonempty hg_cont.continuousOn
  have hRHS : sInf ((fun y => sSup ((fun x => L x y) '' kSourceOutRegion P)) '' Δ) = g αStar := by
    have himg : (fun y => sSup ((fun x => L x y) '' kSourceOutRegion P)) '' Δ = g '' Δ := by
      ext val; simp [hsup_eq, g]
    rw [himg]
    apply le_antisymm
    · exact csInf_le ⟨g αStar, by rintro _ ⟨α, hα, rfl⟩; exact hmin hα⟩ ⟨αStar, hαStar, rfl⟩
    · exact le_csInf ⟨g αStar, αStar, hαStar, rfl⟩ (by rintro _ ⟨α, hα, rfl⟩; exact hmin hα)
  have hval : kSourceSupport P (Fin.cases (-a₀) w_out) = g αStar := by
    rw [← hLHS, hminimax', hRHS]
  exact ⟨⟨αStar, hαStar, hval⟩, fun α hα => hval ▸ hmin hα⟩

/-- **Theorem 1(c), large `a₀ ≥ ∑_{j ∈ P_+} w_j` collapse**. -/
theorem kSourceSupport_neg_w0_large_a0 {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (w_out : Fin m → ℝ)
    (hge : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < w_out j), w_out j ≤ a₀) :
    kSourceSupport P (Fin.cases (-a₀) w_out) = ∑ j : Fin m, w_out j * sourceHYGivenX P j := by
  let Ppos := Finset.univ.filter fun j : Fin m => 0 < w_out j
  by_cases hne : Ppos.Nonempty
  · obtain ⟨_, hle_all⟩ := kSourceSupport_neg_w0_minimax P ha₀ w_out hne
    apply le_antisymm
    · -- Choose α ∈ Δ_{P_+}(a₀) with α j ≥ w_out j for all j ∈ P_+
      obtain ⟨j₀, hj₀⟩ := hne
      let S : ℝ := ∑ j ∈ Ppos, w_out j
      let α : Fin m → ℝ := fun j =>
        if j ∈ Ppos then w_out j + (if j = j₀ then a₀ - S else 0) else 0
      have hα_mem : (∀ j, 0 ≤ α j) ∧ (∀ j, j ∉ Ppos → α j = 0) ∧ ∑ j ∈ Ppos, α j = a₀ := by
        refine ⟨fun j => ?_, fun j hj => by simp [α, hj], ?_⟩
        · dsimp only [α]; split_ifs with h1 h2
          · have hpos : 0 < w_out j := (Finset.mem_filter.mp h1).2
            linarith
          · linarith [(Finset.mem_filter.mp h1).2]
          · exact le_rfl
        · have hsum : ∑ j ∈ Ppos, α j = (∑ j ∈ Ppos, w_out j) + ∑ j ∈ Ppos, (if j = j₀ then a₀ - S else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => by simp [α, hj]
          rw [hsum, Finset.sum_ite_eq' Ppos j₀, if_pos hj₀]; dsimp only [S]; ring
      have hle := hle_all α hα_mem
      have hnonpos : ∀ j : Fin m, (w_out - α) j ≤ 0 := by
        intro j; dsimp only [Pi.sub_apply, α]
        split_ifs with h1 h2
        · linarith
        · linarith
        · exact not_lt.mp (by simpa [Ppos] using h1)
      have hsup0 := kSourceSupport_neg_w0_nonpos_out P le_rfl (w_out - α) hnonpos
      rw [neg_zero] at hsup0
      rw [hsup0] at hle
      have hsimp : ∑ j ∈ Ppos, α j * sourceHYGivenX P j + ∑ j : Fin m, (w_out - α) j * sourceHYGivenX P j =
          ∑ j : Fin m, w_out j * sourceHYGivenX P j := by
        have h1 : ∑ j ∈ Ppos, α j * sourceHYGivenX P j = ∑ j : Fin m, α j * sourceHYGivenX P j :=
          Finset.sum_subset (Finset.subset_univ Ppos) fun j _ hj => by rw [hα_mem.2.1 j hj, zero_mul]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
      linarith
    · have hid := id_point_mem_kSourceRegion P
      have hle := dot_le_kSourceSupport P (Fin.cases (-a₀) w_out) hid
      refine le_trans ?_ hle
      unfold dot; rw [Fin.sum_univ_succ]; simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnw : ∀ j : Fin m, w_out j ≤ 0 := fun j => by
      by_contra hlt
      have : j ∈ Ppos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
      rw [hne] at this; exact Finset.notMem_empty _ this
    exact kSourceSupport_neg_w0_nonpos_out P ha₀.le w_out hnw

/-- **Theorem 1(c), singleton `P_+ = {j_s}` collapse**. -/
theorem kSourceSupport_neg_w0_singleton {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (w_out : Fin m → ℝ) (jStar : Fin m)
    (hpos : 0 < w_out jStar) (hother : ∀ j, j ≠ jStar → w_out j ≤ 0) :
    kSourceSupport P (Fin.cases (-a₀) w_out) =
      a₀ * sourceHYGivenX P jStar + kSourceSupport P (Fin.cases 0 (w_out - Pi.single jStar a₀)) := by
  have hPpos : Finset.univ.filter (fun j : Fin m => 0 < w_out j) = {jStar} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_contra hne; linarith [hother j hne]
    · rintro rfl; exact hpos
  obtain ⟨⟨αStar, hαStar, hval⟩, _⟩ := kSourceSupport_neg_w0_minimax P ha₀ w_out (by rw [hPpos]; exact Finset.singleton_nonempty _)
  have hα_eq : αStar = Pi.single jStar a₀ := by
    funext j
    by_cases hj : j = jStar
    · subst hj
      have hsum := hαStar.2.2
      rw [hPpos, Finset.sum_singleton] at hsum
      simp [Pi.single_apply, hsum]
    · have hnot : j ∉ Finset.univ.filter (fun j : Fin m => 0 < w_out j) := by rw [hPpos]; simp [hj]
      rw [hαStar.2.1 j hnot]; simp [Pi.single_apply, hj]
  rw [hval, hPpos, Finset.sum_singleton, hα_eq]
  simp [Pi.single_apply]

/-- **Theorem 1(c), dominating channel collapse**: if `j_s ∈ P_+` and for all `j ∈ P_+`,
    `v_j - H(Y_j | X) ≤ v_{j_s} - H(Y_{j_s} | X)` on `kSourceRegion P` (in particular whenever
    `X - Y_{j_s} - Y_j` for all `j ∈ P_+`), then `α = a₀ e_{j_s}` attains `eq:sion-red`. -/
theorem kSourceSupport_neg_w0_dominating {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (w_out : Fin m → ℝ) (jStar : Fin m)
    (hjStar : 0 < w_out jStar)
    (hdom : ∀ v ∈ kSourceRegion P, ∀ j : Fin m, 0 < w_out j →
      v j.succ - sourceHYGivenX P j ≤ v jStar.succ - sourceHYGivenX P jStar) :
    kSourceSupport P (Fin.cases (-a₀) w_out) =
      a₀ * sourceHYGivenX P jStar + kSourceSupport P (Fin.cases 0 (w_out - Pi.single jStar a₀)) := by
  let Ppos := Finset.univ.filter fun j : Fin m => 0 < w_out j
  have hjStar_mem : jStar ∈ Ppos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjStar⟩
  obtain ⟨_, hle_all⟩ := kSourceSupport_neg_w0_minimax P ha₀ w_out ⟨jStar, hjStar_mem⟩
  apply le_antisymm
  · have hα_mem : (∀ j, 0 ≤ (Pi.single jStar a₀ : Fin m → ℝ) j) ∧
        (∀ j, j ∉ Ppos → (Pi.single jStar a₀ : Fin m → ℝ) j = 0) ∧
        ∑ j ∈ Ppos, (Pi.single jStar a₀ : Fin m → ℝ) j = a₀ := by
      refine ⟨fun j => by by_cases h : j = jStar <;> simp [Pi.single_apply, h, ha₀.le],
        fun j hj => by have hne : j ≠ jStar := fun h => hj (h ▸ hjStar_mem); simp [Pi.single_apply, hne], ?_⟩
      rw [Finset.sum_eq_single jStar]
      · simp [Pi.single_apply]
      · intro j _ hne; simp [Pi.single_apply, hne]
      · intro h; exact absurd hjStar_mem h
    have hle := hle_all (Pi.single jStar a₀) hα_mem
    have hsum : ∑ j ∈ Ppos, (Pi.single jStar a₀ : Fin m → ℝ) j * sourceHYGivenX P j = a₀ * sourceHYGivenX P jStar := by
      rw [Finset.sum_eq_single jStar]
      · simp [Pi.single_apply]
      · intro j _ hne; simp [Pi.single_apply, hne]
      · intro h; exact absurd hjStar_mem h
    linarith
  · -- Lower bound: take vStar attaining s_P(0, w_out - a₀ e_{j_s}) and clamp at t = vStar_{j_s} - H(Y_{j_s} | X)
    obtain ⟨vStar, hvStar, hsup⟩ := kSourceSupport_attained P (Fin.cases 0 (w_out - Pi.single jStar a₀))
    rw [← hsup]
    have hb := kSourceRegion_universal_bounds P hvStar
    let t : ℝ := vStar jStar.succ - sourceHYGivenX P jStar
    have ht0 : 0 ≤ t := by linarith [(hb.2.1 jStar).1]
    have htv : t ≤ vStar 0 := by linarith [hb.2.2.1 jStar]
    have hcl := binningClamp_mem_kSourceRegion P hvStar ht0 htv
    have hle := dot_le_kSourceSupport P (Fin.cases (-a₀) w_out) hcl
    refine le_trans ?_ hle
    unfold dot; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [binningClamp, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Pi.sub_apply]
    have hsub : ∑ j : Fin m, (w_out j - (Pi.single jStar a₀ : Fin m → ℝ) j) * vStar j.succ =
        ∑ j : Fin m, w_out j * vStar j.succ - a₀ * vStar jStar.succ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
      rw [Finset.sum_eq_single jStar]
      · simp [Pi.single_apply]
      · intro j _ hne; simp [Pi.single_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_le : ∑ j : Fin m, w_out j * vStar j.succ ≤
        ∑ j : Fin m, w_out j * min (vStar j.succ) (sourceHYGivenX P j + t) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : 0 < w_out j
      · have hdj := hdom vStar hvStar j hj
        rw [min_eq_left (by dsimp only [t]; linarith)]
      · exact mul_le_mul_of_nonpos_left (min_le_left _ _) (not_lt.mp hj)
    dsimp only [t]; linarith

/-! ### Part (d): Large Positive Input Weight -/

/-- **Theorem 1(d) (`thm:binning-closure`)**: Whenever `w 0 ≥ ∑_{j ∈ P_-} |w j.succ|`,
    `s_P(w) = w 0 * H(X) + ∑ j, w j.succ * H(Y_j)` (attained by `F = const`). -/
theorem kSourceSupport_large_pos_w0 {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (hw0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => w j.succ < 0), |w j.succ| ≤ w 0) :
    kSourceSupport P w = w 0 * sourceHX P + ∑ j : Fin m, w j.succ * sourceHY P j := by
  let Pneg := Finset.univ.filter fun j : Fin m => w j.succ < 0
  let c : ℝ := w 0 - ∑ j ∈ Pneg, |w j.succ|
  have hc_nn : 0 ≤ c := by linarith
  apply le_antisymm
  · rw [kSourceSupport_le_iff]
    intro v hv
    have hb := kSourceRegion_universal_bounds P hv
    unfold dot; rw [Fin.sum_univ_succ]
    have hw_eq : w 0 = c + ∑ j ∈ Pneg, (-w j.succ) := by
      dsimp only [c]
      have : ∑ j ∈ Pneg, |w j.succ| = ∑ j ∈ Pneg, (-w j.succ) :=
        Finset.sum_congr rfl fun j hj => abs_of_neg (Finset.mem_filter.mp hj).2
      linarith
    have hsplit : w 0 * v 0 + ∑ j : Fin m, w j.succ * v j.succ =
        c * v 0 + ∑ j ∈ Pneg, (-w j.succ) * (v 0 - v j.succ) +
        ∑ j ∈ Pnegᶜ, w j.succ * v j.succ := by
      rw [hw_eq, add_mul, Finset.sum_mul]
      have hpart := (Finset.sum_add_sum_compl Pneg (fun j : Fin m => w j.succ * v j.succ)).symm
      rw [hpart]
      have hneg : ∑ j ∈ Pneg, (-w j.succ) * v 0 + ∑ j ∈ Pneg, w j.succ * v j.succ =
          ∑ j ∈ Pneg, (-w j.succ) * (v 0 - v j.succ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hsplit_H : w 0 * sourceHX P + ∑ j : Fin m, w j.succ * sourceHY P j =
        c * sourceHX P + ∑ j ∈ Pneg, (-w j.succ) * (sourceHX P - sourceHY P j) +
        ∑ j ∈ Pnegᶜ, w j.succ * sourceHY P j := by
      rw [hw_eq, add_mul, Finset.sum_mul]
      have hpart := (Finset.sum_add_sum_compl Pneg (fun j : Fin m => w j.succ * sourceHY P j)).symm
      rw [hpart]
      have hneg : ∑ j ∈ Pneg, (-w j.succ) * sourceHX P + ∑ j ∈ Pneg, w j.succ * sourceHY P j =
          ∑ j ∈ Pneg, (-w j.succ) * (sourceHX P - sourceHY P j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hsplit, hsplit_H]
    have h1 : c * v 0 ≤ c * sourceHX P := mul_le_mul_of_nonneg_left hb.1.2 hc_nn
    have h2 : ∑ j ∈ Pneg, (-w j.succ) * (v 0 - v j.succ) ≤
        ∑ j ∈ Pneg, (-w j.succ) * (sourceHX P - sourceHY P j) :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hb.2.2.2 j) (by linarith [(Finset.mem_filter.mp hj).2])
    have h3 : ∑ j ∈ Pnegᶜ, w j.succ * v j.succ ≤ ∑ j ∈ Pnegᶜ, w j.succ * sourceHY P j :=
      Finset.sum_le_sum fun j hj => by
        have hnn : 0 ≤ w j.succ := not_lt.mp (by simpa [Pneg] using hj)
        exact mul_le_mul_of_nonneg_left (hb.2.1 j).2 hnn
    linarith
  · have hconst := const_point_mem_kSourceRegion P
    have hle := dot_le_kSourceSupport P w hconst
    refine le_trans ?_ hle
    unfold dot; rw [Fin.sum_univ_succ]; simp

/-- The one-letter constant encoder attains support in Theorem 1(d). -/
theorem kSourceSupport_large_pos_w0_const {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (hw : ∑ j ∈ Finset.univ.filter (fun j : Fin m => w j.succ < 0), |w j.succ| ≤ w 0) :
    dot w (kSourceTuple P 1 1 (fun _ => 0)) = kSourceSupport P w := by
  rw [← const_singleLetterTuple, kSourceSupport_large_pos_w0 P w hw]
  simp [dot, Fin.sum_univ_succ]

/-- The one-letter identity encoder attains support in the large-penalty case of Theorem 1(c). -/
theorem kSourceSupport_neg_w0_large_a0_id {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) {a₀ : ℝ} (ha₀ : 0 < a₀) (u : Fin m → ℝ)
    (h : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < u j), u j ≤ a₀) :
    dot (Fin.cases (-a₀) u) (kSourceTuple P 1 (Fintype.card X) (fun x => Fintype.equivFin X (x 0))) =
      kSourceSupport P (Fin.cases (-a₀) u) := by
  rw [← id_singleLetterTuple, kSourceSupport_neg_w0_large_a0 P ha₀ u h]
  simp [dot, Fin.sum_univ_succ]

/-! ### Part (e): Simultaneous Upper Output Boundary (`w₁, ..., w_m ≥ 0`) -/

/-- **Theorem 1(e) (`thm:binning-closure`)**: At each `v₀ ∈ [0, H(X)]`, the tuple
    `(v₀, min(H(Y_1), H(Y_1|X) + v₀), ..., min(H(Y_m), H(Y_m|X) + v₀))` lies in `kSourceRegion P`
    and coordinatewise dominates every `v ∈ kSourceRegion P` with `v 0 = v₀`.
    Moreover, for `∀ j, 0 ≤ w j.succ`, `s_P(w)` is attained at a breakpoint
    `v₀ ∈ {0, H(X)} ∪ {I(X; Y_j)}`. -/
theorem kSourceSupport_nonneg_out {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    (∀ v₀ : ℝ, 0 ≤ v₀ → v₀ ≤ sourceHX P →
      Fin.cases v₀ (fun j => min (sourceHY P j) (sourceHYGivenX P j + v₀)) ∈ kSourceRegion P ∧
      ∀ v ∈ kSourceRegion P, v 0 = v₀ → ∀ j : Fin m, v j.succ ≤ min (sourceHY P j) (sourceHYGivenX P j + v₀)) ∧
    (∀ w : Fin (m + 1) → ℝ, (∀ j : Fin m, 0 ≤ w j.succ) →
      ∃ v₀ : ℝ, (v₀ = 0 ∨ v₀ = sourceHX P ∨ ∃ j : Fin m, v₀ = sourceIXY P j) ∧
        0 ≤ v₀ ∧ v₀ ≤ sourceHX P ∧
        kSourceSupport P w =
          w 0 * v₀ + ∑ j : Fin m, w j.succ * min (sourceHY P j) (sourceHYGivenX P j + v₀)) := by
  have hdom : ∀ v₀ : ℝ, 0 ≤ v₀ → v₀ ≤ sourceHX P →
      Fin.cases v₀ (fun j => min (sourceHY P j) (sourceHYGivenX P j + v₀)) ∈ kSourceRegion P ∧
      ∀ v ∈ kSourceRegion P, v 0 = v₀ → ∀ j : Fin m, v j.succ ≤ min (sourceHY P j) (sourceHYGivenX P j + v₀) := by
    intro v₀ hv0 hvH
    refine ⟨?_, ?_⟩
    · have hcl := binningClamp_mem_kSourceRegion P (const_point_mem_kSourceRegion P) hv0 (by simpa using hvH)
      convert hcl using 1
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    · intro v hv h0 j
      have hb := kSourceRegion_universal_bounds P hv
      rw [le_min_iff]
      exact ⟨(hb.2.1 j).2, by linarith [hb.2.2.1 j]⟩
  refine ⟨hdom, fun w hw => ?_⟩
  let φ : ℝ → ℝ := fun v₀ => w 0 * v₀ + ∑ j : Fin m, w j.succ * min (sourceHY P j) (sourceHYGivenX P j + v₀)
  -- First show s_P(w) = max_{v₀ ∈ [0, H(X)]} φ(v₀)
  have hle_φ : ∀ v₀ ∈ Set.Icc (0 : ℝ) (sourceHX P), φ v₀ ≤ kSourceSupport P w := by
    intro v₀ hv₀
    have hmem := (hdom v₀ hv₀.1 hv₀.2).1
    have hle := dot_le_kSourceSupport P w hmem
    refine le_trans (le_of_eq ?_) hle
    unfold dot; rw [Fin.sum_univ_succ]; simp [φ]
  -- Collect the finite set of breakpoints B ⊆ [0, H(X)]
  let B : Finset ℝ := ({0, sourceHX P} : Finset ℝ) ∪ Finset.univ.image (fun j : Fin m => sourceIXY P j)
  have hB_nonempty : B.Nonempty := ⟨0, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  have hB_in : ∀ b ∈ B, 0 ≤ b ∧ b ≤ sourceHX P := by
    intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · rcases Finset.mem_insert.mp h with rfl | h2
      · exact ⟨le_rfl, InfoTheory.Bridge.shannonEntropy_nonneg _⟩
      · rw [Finset.mem_singleton.mp h2]
        exact ⟨InfoTheory.Bridge.shannonEntropy_nonneg _, le_rfl⟩
    · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      unfold sourceIXY sourceHX
      refine ⟨InfoTheory.Bridge.mutualInfo_nonneg _, ?_⟩
      rw [mutualInfo_eq_shannon_sub_cond']
      have hfst : (P.map (fun t => (t.1, t.2 j))).fst = P.fst := by
        rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hfst]; linarith [condEntropy_nonneg (P.map (fun t => (t.1, t.2 j)))]
  obtain ⟨v₀Star, hv₀Star_mem, hv₀Star_max⟩ := Finset.exists_max_image B φ hB_nonempty
  refine ⟨v₀Star, ?_, (hB_in v₀Star hv₀Star_mem).1, (hB_in v₀Star hv₀Star_mem).2, ?_⟩
  · rcases Finset.mem_union.mp hv₀Star_mem with h | h
    · rcases Finset.mem_insert.mp h with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
    · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      exact Or.inr (Or.inr ⟨j, rfl⟩)
  · apply le_antisymm
    · rw [kSourceSupport_le_iff]
      intro v hv
      have hb := kSourceRegion_universal_bounds P hv
      -- dot w v ≤ φ (v 0)
      have hdot_le : dot w v ≤ φ (v 0) := by
        unfold dot; rw [Fin.sum_univ_succ]; dsimp only [φ]
        linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ =>
          mul_le_mul_of_nonneg_left ((hdom (v 0) hb.1.1 hb.1.2).2 v hv rfl j) (hw j)]
      -- Now show φ (v 0) ≤ φ v₀Star because φ is affine between consecutive breakpoints in B!
      -- Specifically, let a = max {b ∈ B | b ≤ v 0} and c = min {b ∈ B | v 0 ≤ b}.
      let Bl := B.filter (· ≤ v 0)
      let Br := B.filter (v 0 ≤ ·)
      have hBl_ne : Bl.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), hb.1.1⟩⟩
      have hBr_ne : Br.Nonempty := ⟨sourceHX P, Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hb.1.2⟩⟩
      let a := Bl.max' hBl_ne
      let c := Br.min' hBr_ne
      have ha_B : a ∈ B := (Finset.mem_filter.mp (Finset.max'_mem Bl hBl_ne)).1
      have ha_le : a ≤ v 0 := (Finset.mem_filter.mp (Finset.max'_mem Bl hBl_ne)).2
      have hc_B : c ∈ B := (Finset.mem_filter.mp (Finset.min'_mem Br hBr_ne)).1
      have hc_ge : v 0 ≤ c := (Finset.mem_filter.mp (Finset.min'_mem Br hBr_ne)).2
      -- Every breakpoint I(X; Y_j) is either ≤ a or ≥ c, so each min(H(Y_j), H(Y_j|X) + t) is affine on [a, c]!
      have hφ_le : φ (v 0) ≤ max (φ a) (φ c) := by
        by_cases hac : a = c
        · have hv0a : v 0 = a := le_antisymm (by linarith) ha_le
          rw [hv0a]; exact le_max_left _ _
        · have hlt : a < c := lt_of_le_of_ne (le_trans ha_le hc_ge) hac
          let lam : ℝ := (v 0 - a) / (c - a)
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
          have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hv0_comb : v 0 = (1 - lam) * a + lam * c := by
            dsimp only [lam]; field_simp [(sub_pos.mpr hlt).ne']; ring
          -- Each min(H(Y_j), H(Y_j|X) + t) is affine on [a, c]!
          have hmin_aff : ∀ j : Fin m,
              min (sourceHY P j) (sourceHYGivenX P j + v 0) =
              (1 - lam) * min (sourceHY P j) (sourceHYGivenX P j + a) +
              lam * min (sourceHY P j) (sourceHYGivenX P j + c) := by
            intro j
            have hI_eq : sourceIXY P j = sourceHY P j - sourceHYGivenX P j := by
              unfold sourceIXY sourceHY sourceHYGivenX
              rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond', InfoTheory.Bridge.map_comp_eq]
              have hfst : (P.map (Prod.swap ∘ fun t => (t.1, t.2 j))).fst = P.map (fun t => t.2 j) := by
                rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [hfst]; rfl
            have hI_B : sourceIXY P j ∈ B :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
            rcases le_total (sourceIXY P j) (v 0) with hle | hge
            · have hIa : sourceIXY P j ≤ a :=
                Finset.le_max' Bl _ (Finset.mem_filter.mpr ⟨hI_B, hle⟩)
              rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]; ring
            · have hIc : c ≤ sourceIXY P j :=
                Finset.min'_le Br _ (Finset.mem_filter.mpr ⟨hI_B, hge⟩)
              rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
              rw [hv0_comb]; ring
          have hφ_eq : φ (v 0) = (1 - lam) * φ a + lam * φ c := by
            dsimp only [φ]
            simp_rw [hmin_aff]
            rw [hv0_comb]
            simp only [mul_add, Finset.sum_add_distrib]
            have h1 : ∑ j : Fin m, w j.succ * ((1 - lam) * min (sourceHY P j) (sourceHYGivenX P j + a)) =
                (1 - lam) * ∑ j : Fin m, w j.succ * min (sourceHY P j) (sourceHYGivenX P j + a) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            have h2 : ∑ j : Fin m, w j.succ * (lam * min (sourceHY P j) (sourceHYGivenX P j + c)) =
                lam * ∑ j : Fin m, w j.succ * min (sourceHY P j) (sourceHYGivenX P j + c) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [h1, h2]; ring
          rw [hφ_eq]
          nlinarith [le_max_left (φ a) (φ c), le_max_right (φ a) (φ c)]
      have hmax_le : max (φ a) (φ c) ≤ φ v₀Star := max_le (hv₀Star_max a ha_B) (hv₀Star_max c hc_B)
      linarith
    · exact hle_φ v₀Star (hB_in v₀Star hv₀Star_mem)

/-! ### Part (f): Convexity, Lipschitz Constant, and Grid Reduction on `w₀ < 0` (`m = 3`) -/

/-- **Theorem 1(f) (`thm:binning-closure`)**: For `m = 3` (`k = 4`), `a₀ > 0`, and `P_+ = {j₁, j₂}`
    with `j₁ ≠ j₂`, the 1D minimax objective
    `g(α₁) = α₁ H(Y_{j₁}|X) + (a₀ - α₁) H(Y_{j₂}|X) + s_P(0, w_out - α₁ e_{j₁} - (a₀ - α₁) e_{j₂})`
    is convex and `L_g`-Lipschitz on `[0, a₀]` with `L_g = 2 * log2 (|Y_{j₁}| * |Y_{j₂}|)`.
    Consequently, evaluating `g` on a uniform grid of spacing `≤ ε / (3 L_g)` with `ε / 3`-accurate
    `w₀ = 0` queries computes `s_P(-a₀, w_out)` to precision `ε`. -/
theorem kSourceSupport_neg_w0_grid_approx {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (w_out : Fin 3 → ℝ)
    (j₁ j₂ : Fin 3) (hne : j₁ ≠ j₂)
    (hPpos : Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) = {j₁, j₂}) :
    let g : ℝ → ℝ := fun α₁ =>
      α₁ * sourceHYGivenX P j₁ + (a₀ - α₁) * sourceHYGivenX P j₂ +
        kSourceSupport P (Fin.cases 0 (w_out - Pi.single j₁ α₁ - Pi.single j₂ (a₀ - α₁)))
    let Lg : ℝ := 2 * log2 ((Fintype.card (Y j₁) : ℝ) * (Fintype.card (Y j₂) : ℝ))
    (ConvexOn ℝ (Set.Icc 0 a₀) g) ∧
    (∀ x y, |g x - g y| ≤ Lg * |x - y|) ∧
    (∀ (ε : ℝ), 0 < ε → ∀ (N : ℕ), 1 ≤ N → a₀ * Lg / (N : ℝ) ≤ ε / 3 →
      ∀ (ghat : Fin (N + 1) → ℝ),
        (∀ i : Fin (N + 1), |ghat i - g ((i.1 : ℝ) * a₀ / (N : ℝ))| ≤ ε / 3) →
        |Finset.univ.inf' Finset.univ_nonempty ghat - kSourceSupport P (Fin.cases (-a₀) w_out)| ≤ ε) := by
  intro g Lg
  have hY1_pos : 1 ≤ Fintype.card (Y j₁) := by
    haveI : Nonempty (X × (∀ j : Fin 3, Y j)) := probDist_nonempty P
    exact Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (X × (∀ j : Fin 3, Y j))).2 j₁⟩
  have hY2_pos : 1 ≤ Fintype.card (Y j₂) := by
    haveI : Nonempty (X × (∀ j : Fin 3, Y j)) := probDist_nonempty P
    exact Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (X × (∀ j : Fin 3, Y j))).2 j₂⟩
  haveI : Nonempty (Y j₁) := Fintype.card_pos_iff.mp hY1_pos
  haveI : Nonempty (Y j₂) := Fintype.card_pos_iff.mp hY2_pos
  have hH1_le : sourceHY P j₁ ≤ log2 (Fintype.card (Y j₁) : ℝ) := shannonEntropy_le_log2_card _
  have hH2_le : sourceHY P j₂ ≤ log2 (Fintype.card (Y j₂) : ℝ) := shannonEntropy_le_log2_card _
  have hH1_nn : 0 ≤ sourceHYGivenX P j₁ := condEntropy_nonneg _
  have hH2_nn : 0 ≤ sourceHYGivenX P j₂ := condEntropy_nonneg _
  have hH1_g_le : sourceHYGivenX P j₁ ≤ log2 (Fintype.card (Y j₁) : ℝ) :=
    le_trans (condEntropy_le_shannonEntropy _) (by
      have hfst : (P.map (fun t => (t.2 j₁, t.1))).fst = P.map (fun t => t.2 j₁) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hfst]; exact hH1_le)
  have hH2_g_le : sourceHYGivenX P j₂ ≤ log2 (Fintype.card (Y j₂) : ℝ) :=
    le_trans (condEntropy_le_shannonEntropy _) (by
      have hfst : (P.map (fun t => (t.2 j₂, t.1))).fst = P.map (fun t => t.2 j₂) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hfst]; exact hH2_le)
  have hLg_eq : Lg = 2 * (log2 (Fintype.card (Y j₁) : ℝ) + log2 (Fintype.card (Y j₂) : ℝ)) := by
    dsimp only [Lg, log2]
    rw [Real.log_mul (by positivity) (by positivity), add_div]
  -- (1) Convexity of g
  have hconv : ConvexOn ℝ (Set.Icc 0 a₀) g := by
    refine ⟨convex_Icc 0 a₀, fun x _ y _ a b ha hb hab => ?_⟩
    dsimp only [g]
    -- Support function is convex in w!
    have hsup_conv : kSourceSupport P (Fin.cases 0 (w_out - Pi.single j₁ (a * x + b * y) - Pi.single j₂ (a₀ - (a * x + b * y)))) ≤
        a * kSourceSupport P (Fin.cases 0 (w_out - Pi.single j₁ x - Pi.single j₂ (a₀ - x))) +
        b * kSourceSupport P (Fin.cases 0 (w_out - Pi.single j₁ y - Pi.single j₂ (a₀ - y))) := by
      rw [kSourceSupport_le_iff]
      intro v hv
      have hlin : dot (Fin.cases 0 (w_out - Pi.single j₁ (a * x + b * y) - Pi.single j₂ (a₀ - (a * x + b * y)))) v =
          a * dot (Fin.cases 0 (w_out - Pi.single j₁ x - Pi.single j₂ (a₀ - x))) v +
          b * dot (Fin.cases 0 (w_out - Pi.single j₁ y - Pi.single j₂ (a₀ - y))) v := by
        have hdot0 : ∀ (u : Fin 3 → ℝ), dot (Fin.cases 0 u) v = ∑ j : Fin 3, u j * v j.succ := fun u => by
          unfold dot; rw [Fin.sum_univ_succ]; simp
        rw [hdot0, hdot0, hdot0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : j = j₁ <;> by_cases h2 : j = j₂ <;> simp [h1, h2, hne, Ne.symm hne]
        · exact absurd (h1.symm.trans h2) hne
        · have hw : w_out j₁ = (a + b) * w_out j₁ := by rw [hab, one_mul]
          calc (w_out j₁ - (a * x + b * y)) * v j₁.succ = ((a + b) * w_out j₁ - (a * x + b * y)) * v j₁.succ := by rw [← hw]
            _ = a * ((w_out j₁ - x) * v j₁.succ) + b * ((w_out j₁ - y) * v j₁.succ) := by ring
        · have hw : w_out j₂ - a₀ = (a + b) * (w_out j₂ - a₀) := by rw [hab, one_mul]
          calc (w_out j₂ - (a₀ - (a * x + b * y))) * v j₂.succ = ((a + b) * (w_out j₂ - a₀) + (a * x + b * y)) * v j₂.succ := by rw [← hw]; ring
            _ = a * ((w_out j₂ - (a₀ - x)) * v j₂.succ) + b * ((w_out j₂ - (a₀ - y)) * v j₂.succ) := by ring
        · calc w_out j * v j.succ = (a + b) * (w_out j * v j.succ) := by rw [hab, one_mul]
            _ = a * (w_out j * v j.succ) + b * (w_out j * v j.succ) := by ring
      rw [hlin]
      have h1 := dot_le_kSourceSupport P (Fin.cases 0 (w_out - Pi.single j₁ x - Pi.single j₂ (a₀ - x))) hv
      have h2 := dot_le_kSourceSupport P (Fin.cases 0 (w_out - Pi.single j₁ y - Pi.single j₂ (a₀ - y))) hv
      linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    have hlin_H : (a * x + b * y) * sourceHYGivenX P j₁ + (a₀ - (a * x + b * y)) * sourceHYGivenX P j₂ =
        a * (x * sourceHYGivenX P j₁ + (a₀ - x) * sourceHYGivenX P j₂) +
        b * (y * sourceHYGivenX P j₁ + (a₀ - y) * sourceHYGivenX P j₂) := by
      have h1 : a₀ = (a + b) * a₀ := by rw [hab, one_mul]
      calc (a * x + b * y) * sourceHYGivenX P j₁ + (a₀ - (a * x + b * y)) * sourceHYGivenX P j₂
          = (a * x + b * y) * sourceHYGivenX P j₁ + ((a + b) * a₀ - (a * x + b * y)) * sourceHYGivenX P j₂ := by rw [← h1]
        _ = _ := by ring
    simp only [smul_eq_mul]; linarith
  -- (2) Lipschitz bound |g x - g y| ≤ Lg * |x - y|
  have hlip : ∀ x y, |g x - g y| ≤ Lg * |x - y| := by
    have hone : ∀ x y, g x - g y ≤ Lg * |x - y| := by
      intro x y
      obtain ⟨vStar, hvStar, hsup⟩ := kSourceSupport_attained P (Fin.cases 0 (w_out - Pi.single j₁ x - Pi.single j₂ (a₀ - x)))
      have hle2 := dot_le_kSourceSupport P (Fin.cases 0 (w_out - Pi.single j₁ y - Pi.single j₂ (a₀ - y))) hvStar
      have hb := kSourceRegion_universal_bounds P hvStar
      dsimp only [g]
      rw [← hsup]
      have hdot_diff : dot (Fin.cases 0 (w_out - Pi.single j₁ x - Pi.single j₂ (a₀ - x))) vStar -
          dot (Fin.cases 0 (w_out - Pi.single j₁ y - Pi.single j₂ (a₀ - y))) vStar =
          (y - x) * vStar j₁.succ + (x - y) * vStar j₂.succ := by
        have hdot0 : ∀ (u : Fin 3 → ℝ), dot (Fin.cases 0 u) vStar = ∑ j : Fin 3, u j * vStar j.succ := fun u => by
          unfold dot; rw [Fin.sum_univ_succ]; simp
        rw [hdot0, hdot0, ← Finset.sum_sub_distrib]
        have hsum : ∑ j : Fin 3,
            ((w_out j - (Pi.single j₁ x : Fin 3 → ℝ) j - (Pi.single j₂ (a₀ - x) : Fin 3 → ℝ) j) * vStar j.succ -
             (w_out j - (Pi.single j₁ y : Fin 3 → ℝ) j - (Pi.single j₂ (a₀ - y) : Fin 3 → ℝ) j) * vStar j.succ) =
            ∑ j : Fin 3, ((if j = j₁ then (y - x) * vStar j₁.succ else 0) + (if j = j₂ then (x - y) * vStar j₂.succ else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : j = j₁ <;> by_cases h2 : j = j₂ <;> simp [h1, h2, hne, Ne.symm hne]
          · exact absurd (h1.symm.trans h2) hne
          · ring
          · ring
        simp only [Pi.sub_apply]
        rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      have hdiff_le : g x - g y ≤ (x - y) * (sourceHYGivenX P j₁ - sourceHYGivenX P j₂ + vStar j₂.succ - vStar j₁.succ) := by
        dsimp only [g]; linarith
      have hcoef : |sourceHYGivenX P j₁ - sourceHYGivenX P j₂ + vStar j₂.succ - vStar j₁.succ| ≤ Lg := by
        rw [hLg_eq]
        have hv1_nn : 0 ≤ vStar j₁.succ := le_trans hH1_nn (hb.2.1 j₁).1
        have hv1_le : vStar j₁.succ ≤ log2 (Fintype.card (Y j₁) : ℝ) := le_trans (hb.2.1 j₁).2 hH1_le
        have hv2_nn : 0 ≤ vStar j₂.succ := le_trans hH2_nn (hb.2.1 j₂).1
        have hv2_le : vStar j₂.succ ≤ log2 (Fintype.card (Y j₂) : ℝ) := le_trans (hb.2.1 j₂).2 hH2_le
        rw [abs_le]; constructor <;> linarith
      have hgoal : g x - g y ≤ Lg * |x - y| :=
        calc g x - g y ≤ |(x - y) * (sourceHYGivenX P j₁ - sourceHYGivenX P j₂ + vStar j₂.succ - vStar j₁.succ)| :=
              le_trans hdiff_le (le_abs_self _)
          _ = |x - y| * |sourceHYGivenX P j₁ - sourceHYGivenX P j₂ + vStar j₂.succ - vStar j₁.succ| := abs_mul _ _
          _ ≤ |x - y| * Lg := mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)
          _ = Lg * |x - y| := mul_comm _ _
      dsimp only [g] at hgoal; rw [hsup]; exact hgoal
    intro x y
    rw [abs_le]; constructor
    · have := hone y x; rw [abs_sub_comm] at this; linarith
    · exact hone x y
  -- (3) Minimax identification: s_P(-a₀, w_out) = min_{α₁ ∈ [0, a₀]} g(α₁), hence grid error ≤ ε!
  refine ⟨hconv, hlip, fun ε hε N hN hgrid ghat hghat => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨⟨αStar, hαStar, hval⟩, hle_all⟩ := kSourceSupport_neg_w0_minimax P ha₀ w_out
    (by rw [hPpos]; exact Finset.insert_nonempty _ _)
  -- Connect g(α₁) to the minimax objective on Δ
  have hα_to_g : ∀ α : Fin 3 → ℝ,
      (∀ j, 0 ≤ α j) ∧ (∀ j, j ∉ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) → α j = 0) ∧
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), α j = a₀ →
      α j₁ ∈ Set.Icc 0 a₀ ∧
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), α j * sourceHYGivenX P j +
        kSourceSupport P (Fin.cases 0 (w_out - α)) = g (α j₁) := by
    intro α hα
    have hsum : α j₁ + α j₂ = a₀ := by
      have := hα.2.2; rw [hPpos, Finset.sum_pair hne] at this; exact this
    refine ⟨⟨hα.1 j₁, by linarith [hα.1 j₂]⟩, ?_⟩
    have hα_eq : α = Pi.single j₁ (α j₁) + Pi.single j₂ (a₀ - α j₁) := by
      funext j
      by_cases h1 : j = j₁
      · subst h1; simp [Pi.single_apply, hne]
      · by_cases h2 : j = j₂
        · subst h2; simp [Pi.single_apply, Ne.symm hne]; linarith
        · have hnot : j ∉ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) := by
            rw [hPpos]; simp [h1, h2]
          rw [hα.2.1 j hnot]; simp [Pi.single_apply, h1, h2]
    dsimp only [g]
    rw [hPpos, Finset.sum_pair hne]
    have h2 : α j₂ = a₀ - α j₁ := by linarith
    have harg : w_out - α = w_out - Pi.single j₁ (α j₁) - Pi.single j₂ (a₀ - α j₁) := by
      funext j; simp only [Pi.sub_apply]
      have h := congrFun hα_eq j; simp only [Pi.add_apply] at h; linarith
    rw [h2, harg]
  have hg_ge : ∀ x ∈ Set.Icc (0 : ℝ) a₀, kSourceSupport P (Fin.cases (-a₀) w_out) ≤ g x := by
    intro x hx
    let α : Fin 3 → ℝ := Pi.single j₁ x + Pi.single j₂ (a₀ - x)
    have hα_mem : (∀ j, 0 ≤ α j) ∧ (∀ j, j ∉ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) → α j = 0) ∧
        ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), α j = a₀ := by
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · dsimp only [α]; by_cases h1 : j = j₁ <;> by_cases h2 : j = j₂ <;> simp [Pi.single_apply, h1, h2, hne, Ne.symm hne]
        · exact absurd (h1.symm.trans h2) hne
        · exact hx.1
        · linarith [hx.2]
      · rw [hPpos] at hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [α, Pi.single_apply, hj.1, hj.2]
      · rw [hPpos, Finset.sum_pair hne]; simp [α, Pi.single_apply, hne, Ne.symm hne]
    have h1 := hle_all α hα_mem
    have h2 := (hα_to_g α hα_mem).2
    have hα1 : α j₁ = x := by simp [α, Pi.single_apply, hne]
    rw [hα1] at h2; linarith
  have hstar := hα_to_g αStar hαStar
  have hsup_eq_g : kSourceSupport P (Fin.cases (-a₀) w_out) = g (αStar j₁) := by rw [hval, hstar.2]
  -- Pick closest grid point i₀ to αStar j₁
  let k₀ : ℕ := min N (Nat.floor ((αStar j₁) * (N : ℝ) / a₀))
  let i₀ : Fin (N + 1) := ⟨k₀, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hk0_dist : |(i₀.1 : ℝ) * a₀ / (N : ℝ) - αStar j₁| ≤ a₀ / (N : ℝ) := by
    have hscaled_nn : 0 ≤ αStar j₁ * (N : ℝ) / a₀ := div_nonneg (mul_nonneg hstar.1.1 hN_pos.le) ha₀.le
    have hscaled_le : αStar j₁ * (N : ℝ) / a₀ ≤ (N : ℝ) := by
      rw [div_le_iff₀ ha₀]; nlinarith [hstar.1.2]
    have hfl_le : (Nat.floor (αStar j₁ * (N : ℝ) / a₀) : ℝ) ≤ (N : ℝ) :=
      le_trans (Nat.floor_le hscaled_nn) hscaled_le
    have hk0_eq : k₀ = Nat.floor (αStar j₁ * (N : ℝ) / a₀) :=
      Nat.min_eq_right (Nat.cast_le.mp hfl_le)
    have h1 : (i₀.1 : ℝ) ≤ αStar j₁ * (N : ℝ) / a₀ := by
      change (k₀ : ℝ) ≤ _; rw [hk0_eq]; exact Nat.floor_le hscaled_nn
    have h2 : αStar j₁ * (N : ℝ) / a₀ - 1 < (i₀.1 : ℝ) := by
      change _ < (k₀ : ℝ); rw [hk0_eq]; linarith [Nat.lt_floor_add_one (αStar j₁ * (N : ℝ) / a₀)]
    rw [abs_le]; constructor
    · have : (i₀.1 : ℝ) * a₀ / (N : ℝ) - αStar j₁ = ((i₀.1 : ℝ) - αStar j₁ * (N : ℝ) / a₀) * (a₀ / (N : ℝ)) := by
        field_simp [hN_pos.ne', ha₀.ne']
      rw [this]; nlinarith [div_pos ha₀ hN_pos]
    · have : (i₀.1 : ℝ) * a₀ / (N : ℝ) - αStar j₁ = ((i₀.1 : ℝ) - αStar j₁ * (N : ℝ) / a₀) * (a₀ / (N : ℝ)) := by
        field_simp [hN_pos.ne', ha₀.ne']
      rw [this]; nlinarith [div_pos ha₀ hN_pos]
  rw [abs_le]
  constructor
  · -- Lower bound: inf ghat ≥ s_P - ε/3 ≥ s_P - ε
    have hinf_ge : kSourceSupport P (Fin.cases (-a₀) w_out) - ε / 3 ≤ Finset.univ.inf' Finset.univ_nonempty ghat := by
      rw [Finset.le_inf'_iff]
      intro i _
      have hi_mem : (i.1 : ℝ) * a₀ / (N : ℝ) ∈ Set.Icc (0 : ℝ) a₀ := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hN_pos]
        have hi_le : (i.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.2
        nlinarith
      have h1 := hg_ge _ hi_mem
      have h2 := hghat i
      rw [abs_le] at h2; linarith
    linarith
  · -- Upper bound: inf ghat ≤ ghat i₀ ≤ g(grid i₀) + ε/3 ≤ g(αStar j₁) + Lg*(a₀/N) + ε/3 ≤ s_P + ε
    have h1 : Finset.univ.inf' Finset.univ_nonempty ghat ≤ ghat i₀ := Finset.inf'_le ghat (Finset.mem_univ i₀)
    have h2 := (abs_le.mp (hghat i₀)).2
    have h3 := (abs_le.mp (hlip ((i₀.1 : ℝ) * a₀ / (N : ℝ)) (αStar j₁))).2
    have hLg_nn : 0 ≤ Lg := by
      rw [hLg_eq]
      have h1' : 0 ≤ log2 (Fintype.card (Y j₁) : ℝ) :=
        div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hY1_pos)) (Real.log_pos (by norm_num)).le
      have h2' : 0 ≤ log2 (Fintype.card (Y j₂) : ℝ) :=
        div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hY2_pos)) (Real.log_pos (by norm_num)).le
      linarith
    have h4 : Lg * |(i₀.1 : ℝ) * a₀ / (N : ℝ) - αStar j₁| ≤ ε / 3 := by
      calc Lg * |(i₀.1 : ℝ) * a₀ / (N : ℝ) - αStar j₁| ≤ Lg * (a₀ / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hk0_dist hLg_nn
        _ = a₀ * Lg / (N : ℝ) := by ring
        _ ≤ ε / 3 := hgrid
    rw [hsup_eq_g]; linarith

end InfoTheory.PaperProofs.FourSourceEntropyBinning
