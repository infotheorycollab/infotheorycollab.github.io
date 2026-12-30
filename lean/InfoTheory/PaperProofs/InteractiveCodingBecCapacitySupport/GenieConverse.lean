import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.NoiselessTradeoff
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TwoPhaseToggle
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RevealedLower
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Spectral
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.OneWayBound

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 2 (`thm:genie`) & Theorem 6 (`thm:high-eps-limit`):
Universal Genie Converse, Revealed-Pattern Separation, and High-Erasure Limit -/

/-- Clean Fano bound: for any `NoiselessStrategy` on `π_tree` with
average error `δ = Pr[(s.decodeAlice, s.decodeBob) ≠ (P, P)]` under `treeLaw T`,
`pathEntropyErr s ≤ 2 * binaryEntropy δ + 2 * δ * T`. -/
theorem fano_pathEntropyErr {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    let δ := distExpect (treeLaw T) (fun xy =>
      if (s.decodeAlice xy.1 (s.transcript xy.1 xy.2), s.decodeBob xy.2 (s.transcript xy.1 xy.2)) =
         ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
      then (0 : ℝ) else 1)
    pathEntropyErr s ≤ 2 * binaryEntropy δ + 2 * δ * (T : ℝ) := by
  intro δ
  let toDel : (DeliveredBefore mask N → Bool) → (Delivered mask → Bool) :=
    fun π d => π ⟨d, d.1.isLt⟩
  have htr_eq : ∀ xy : TreeInput T 0 × TreeInput T 1,
      toDel (transcriptBefore s N xy) = s.transcript xy.1 xy.2 := fun _ => rfl
  let decB : (TreeInput T 1 × (DeliveredBefore mask N → Bool)) → (Fin T → Bool) :=
    fun q => s.decodeBob q.1 (toDel q.2)
  let decA : (TreeInput T 0 × (DeliveredBefore mask N → Bool)) → (Fin T → Bool) :=
    fun q => s.decodeAlice q.1 (toDel q.2)
  have hFano_gen : ∀ {β : Type} [Fintype β] (P : ProbDist ((Fin T → Bool) × β)) (dec : β → (Fin T → Bool)),
      condEntropy P ≤ binaryEntropy (distExpect P (fun ab => if dec ab.2 = ab.1 then (0 : ℝ) else 1)) +
        distExpect P (fun ab => if dec ab.2 = ab.1 then (0 : ℝ) else 1) * (T : ℝ) := by
    intro β _ P dec
    set d := distExpect P (fun ab => if dec ab.2 = ab.1 then (0 : ℝ) else 1)
    let err : ((Fin T → Bool) × β) → Bool := fun ab => decide (dec ab.2 ≠ ab.1)
    have h1 : condEntropy P ≤ condEntropy (P.map fun ab => ((err ab, ab.1), ab.2)) := by
      have hp := condEntropy_pair (P.map fun ab => (err ab, (ab.1, ab.2)))
      have hdet : condEntropy (P.map fun ab => (err ab, (ab.1, ab.2))) = 0 := by
        have h := condEntropy_det_zero P err; convert h using 2
      simp_rw [probDist_map_map] at hp
      dsimp only [Function.comp_def] at hp
      have hP : P.map (fun ab => (ab.1, ab.2)) = P := probDist_map_id P
      rw [hP] at hp; linarith
    have hpair := condEntropy_pair (P.map fun ab => (ab.1, (err ab, ab.2)))
    have hswap := condEntropy_map_equiv_fst
      (P.map fun ab => ((ab.1, err ab), ab.2)) (Equiv.prodComm (Fin T → Bool) Bool)
    simp_rw [probDist_map_map] at hpair hswap
    simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hpair hswap
    have hHE : condEntropy (P.map fun ab => (err ab, ab.2)) ≤ binaryEntropy d := by
      have hdrop := condEntropy_conditioning_le (P.map fun ab => (err ab, (ab.2, ())))
      simp_rw [probDist_map_map] at hdrop
      dsimp only [Function.comp_def] at hdrop
      have heqv := condEntropy_map_equiv_snd (P.map fun ab => (err ab, (ab.2, ()))) (Equiv.prodPUnit _)
      rw [probDist_map_map] at heqv
      have hunit : condEntropy (P.map fun ab => (err ab, ())) = shannonEntropy (P.map err) := by
        have hprod : (P.map fun ab => (err ab, ())) = (P.map err).prod (ProbDist.uniform : ProbDist Unit) := by
          apply probDist_eq_of_pmf'; intro ⟨e, ⟨⟩⟩
          simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
          apply Finset.sum_congr rfl; intro ab _; simp
        rw [hprod, condEntropy_prod]
      have hpmf : (P.map err).pmf true = d := by
        simp only [ProbDist.map, d, distExpect, err]
        apply Finset.sum_congr rfl; intro ab _; by_cases h : dec ab.2 = ab.1 <;> simp [h]
      rw [← heqv] at hdrop; rw [hunit, shannonEntropy_bool, hpmf] at hdrop; exact hdrop
    have hHA : condEntropy (P.map fun ab => (ab.1, (err ab, ab.2))) ≤ d * (T : ℝ) := by
      rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
      unfold distExpect
      calc ∑ ab, P.pmf ab * shannonEntropy (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2))
          ≤ ∑ ab, P.pmf ab * ((if dec ab.2 = ab.1 then (0 : ℝ) else 1) * (T : ℝ)) := by
            apply Finset.sum_le_sum; intro ab _
            by_cases hP0 : P.pmf ab = 0
            · simp [hP0]
            · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
              by_cases heq : dec ab.2 = ab.1
              · simp only [heq, ↓reduceIte, zero_mul]
                have hpos : 0 < (P.map fun ab' => (ab'.1, (err ab', ab'.2))).snd.pmf (err ab, ab.2) := by
                  rw [probDist_map_snd]; simp only [ProbDist.map]
                  have hPpos : 0 < P.pmf ab := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hP0)
                  have hle := Finset.single_le_sum
                    (f := fun a => if (err a, a.2) = (err ab, ab.2) then P.pmf a else 0)
                    (fun a _ => by by_cases h : (err a, a.2) = (err ab, ab.2) <;> simp [h, ProbDist.nonneg])
                    (Finset.mem_univ ab)
                  exact lt_of_lt_of_le hPpos (by simpa using hle)
                have hpm : ∀ a : Fin T → Bool, a ≠ dec ab.2 →
                    (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)).pmf a = 0 := by
                  intro a hne; rw [condDist_pmf _ hpos]
                  have hnum0 : (P.map fun ab' => (ab'.1, (err ab', ab'.2))).pmf (a, (err ab, ab.2)) = 0 := by
                    simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro ab' _
                    by_cases hEq : (ab'.1, (err ab', ab'.2)) = (a, (err ab, ab.2))
                    · exfalso
                      have ha : ab'.1 = a := congrArg Prod.fst hEq
                      have hb : ab'.2 = ab.2 := congrArg (fun q => q.2.2) hEq
                      have he : err ab' = err ab := congrArg (fun q => q.2.1) hEq
                      have herr0 : err ab = false := by simp [err, heq]
                      rw [herr0] at he
                      have hdec : dec ab'.2 = ab'.1 := by simp [err] at he; exact he
                      rw [ha, hb] at hdec; exact hne hdec.symm
                    · simp [hEq]
                  simp [hnum0]
                have h1 : (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)).pmf (dec ab.2) = 1 := by
                  have hsum := (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)).sum_one
                  rw [Finset.sum_eq_single (dec ab.2)] at hsum
                  · exact hsum
                  · intro a _ hne; exact hpm a hne
                  · simp
                have hH0 : shannonEntropy (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)) = 0 := by
                  unfold shannonEntropy
                  rw [Finset.sum_eq_single (dec ab.2)]
                  · simp [negPLogP, log2, h1]
                  · intro a _ hne; simp [negPLogP, hpm a hne]
                  · simp
                exact hH0.le
              · simp only [heq, ↓reduceIte, one_mul]
                simpa [Fintype.card_fin] using
                  shannonEntropy_le_card_bits (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2))
        _ = d * (T : ℝ) := by
            unfold d distExpect; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ab _; ring
    linarith
  have hFB := hFano_gen ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))) decB
  have hFA := hFano_gen ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))) decA
  rw [distExpect_map] at hFB hFA
  set δB := distExpect (treeLaw T) (fun xy => if decB (xy.2, transcriptBefore s N xy) = (treeProtocol T).transcript xy.1 xy.2 then (0 : ℝ) else 1)
  set δA := distExpect (treeLaw T) (fun xy => if decA (xy.1, transcriptBefore s N xy) = (treeProtocol T).transcript xy.1 xy.2 then (0 : ℝ) else 1)
  have hδB_le : δB ≤ δ := by
    apply distExpect_mono; intro xy
    by_cases h : (s.decodeAlice xy.1 (s.transcript xy.1 xy.2), s.decodeBob xy.2 (s.transcript xy.1 xy.2)) =
        ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
    · have hB : decB (xy.2, transcriptBefore s N xy) = (treeProtocol T).transcript xy.1 xy.2 :=
        congrArg Prod.snd h
      simp [h, hB]
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have hδA_le : δA ≤ δ := by
    apply distExpect_mono; intro xy
    by_cases h : (s.decodeAlice xy.1 (s.transcript xy.1 xy.2), s.decodeBob xy.2 (s.transcript xy.1 xy.2)) =
        ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
    · have hA : decA (xy.1, transcriptBefore s N xy) = (treeProtocol T).transcript xy.1 xy.2 :=
        congrArg Prod.fst h
      simp [h, hA]
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have hδB_nn : 0 ≤ δB := by
    exact (distExpect_const (treeLaw T) 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num
  have hδA_nn : 0 ≤ δA := by
    exact (distExpect_const (treeLaw T) 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num
  -- Note: `binaryEntropy` is increasing on `[0, 1/2]` and `≤ 1` everywhere; if `δ ≤ 1/2`, `h_2(δB) ≤ h_2(δ)`;
  -- if `δ > 1/2`, wait: `pathEntropyErr s ≤ T ≤ 2 * δ * T` directly!
  by_cases hδ_half : δ ≤ 1 / 2
  · have hB_ent : binaryEntropy δB ≤ binaryEntropy δ :=
      binaryEntropy_strictMonoOn.monotoneOn ⟨hδB_nn, hδB_le.trans hδ_half⟩ ⟨hδB_nn.trans hδB_le, hδ_half⟩ hδB_le
    have hA_ent : binaryEntropy δA ≤ binaryEntropy δ :=
      binaryEntropy_strictMonoOn.monotoneOn ⟨hδA_nn, hδA_le.trans hδ_half⟩ ⟨hδA_nn.trans hδA_le, hδ_half⟩ hδA_le
    unfold pathEntropyErr
    nlinarith [hFB, hFA]
  · -- `δ > 1 / 2`, so `2 * δ * T ≥ T ≥ pathEntropyErr s`!
    push_neg at hδ_half
    have hpe_le : pathEntropyErr s ≤ (T : ℝ) := by
      rw [← bitCondEntropy_sum_end s]
      calc ∑ k : Fin T, distExpect (treeLaw T) (fun xy =>
              bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s N xy))
          ≤ ∑ _k : Fin T, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
              (distExpect_mono _ fun xy => bitCondEntropy_le_one s k N _ _).trans (distExpect_const _ 1).le
        _ = (T : ℝ) := by simp
    have hδ_le1 : δ ≤ 1 :=
      (distExpect_mono _ fun _ => by split_ifs <;> norm_num).trans (distExpect_const _ 1).le
    have hbin_nn : 0 ≤ binaryEntropy δ := binaryEntropy_nonneg (by linarith) hδ_le1
    nlinarith

/-- **Theorem 2 (Part 1, `thm:genie`): Universal genie converse for revealed-pattern capacity.**
For every `ε ∈ (0, 1)`, `revealedCapacity ε ≤ (1 - ε) * (1 - genieBeta * ε / (1 + ε))`. -/
theorem revealed_capacity_upper {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    revealedCapacity ε hε0.le hε1.le ≤ (1 - ε) * (1 - genieBeta * ε / (1 + ε)) := by
  -- Show every `R` with `RevealedAchievable ε R` satisfies `R ≤ (1 - ε) * (1 - κ(η₀)/(1 + κ(η₀)) * ε/(1+ε))`
  -- for every `η₀ ∈ (0, 1/2)`, then let `η₀ → 0⁺` using `tendsto_kappaFn` and `genieBeta_eq_kappaInt`!
  apply csSup_le (Set.insert_nonempty 0 _)
  rintro R (rfl | hR)
  · have hβ : genieBeta ≤ 1 := by
      unfold genieBeta
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_le_one (by positivity)]; linarith
    have h1 : genieBeta * ε / (1 + ε) ≤ 1 := by
      rw [div_le_one (by linarith)]; nlinarith
    exact mul_nonneg (by linarith) (by linarith)
  · -- For every `η₀ ∈ (0, 1/2)`, prove `R ≤ (1 - ε) * (1 - kappaFn η₀ / (1 + kappaFn η₀) * ε / (1 + ε))`!
    have hfor_η : ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 / 2 →
        R ≤ (1 - ε) * (1 - (kappaFn η₀ / (1 + kappaFn η₀)) * (ε / (1 + ε))) := by
      intro η₀ hη0 hη1
      have hκ_nn : 0 ≤ kappaFn η₀ := by
        unfold kappaFn
        apply mul_nonneg (by norm_num)
        apply intervalIntegral.integral_nonneg hη1.le
        intro η hη
        apply div_nonneg _ (sq_nonneg _)
        linarith [binaryEntropy_le_one (hη0.le.trans hη.1) (hη.2.trans (by norm_num))]
      have hC_nn : 0 ≤ constCFn η₀ := by
        unfold constCFn
        apply mul_nonneg (by norm_num)
        apply intervalIntegral.integral_nonneg hη1.le
        intro η hη
        have hbin_pos : 0 < binaryEntropy η := by
          have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨(hη0.trans_le hη.1).le, hη.2⟩ (hη0.trans_le hη.1)
          rwa [binaryEntropy_zero] at this
        apply div_nonneg _ (mul_nonneg (sq_nonneg _) hbin_pos.le)
        linarith [binaryEntropy_le_one (hη0.le.trans hη.1) (hη.2.trans (by norm_num))]
      -- Show `∀ δ ∈ (0, 1/2), (1 + κ) * R ≤ (1 - ε) + κ * (1 - ε)/(1 + ε) + (1 + C) * (2 * δ * R + ...)`
      -- Specifically, for any `δ ∈ (0, 1/2)`, take `T ≥ T0` arbitrarily large!
      have hfor_δ : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          (1 + kappaFn η₀) * R ≤
            (1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε)) + (1 + constCFn η₀) * (2 * δ * R) := by
        intro δ hδ0 hδ1
        obtain ⟨T0, hT0⟩ := hR.2 δ hδ0
        -- For every `T ≥ max T0 1`, obtain `N ≤ T / R` and `sim : RevealedSimulation` with error `≤ δ`!
        have hfor_T : ∀ T : ℕ, max T0 1 ≤ T →
            (1 + kappaFn η₀) * (T : ℝ) ≤
              (T : ℝ) / R * ((1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε))) + kappaFn η₀ +
              (1 + constCFn η₀) * (2 * binaryEntropy δ + 2 * δ * (T : ℝ)) := by
          intro T hT
          obtain ⟨N, hN, sim, hsim⟩ := hT0 T (le_trans (le_max_left _ _) hT)
          -- Apply Theorem 1 (`noiseless_run_length_tradeoff`) to each `(a, e)` in `sim`,
          -- using `genie_reduction` (`fixed_mask_simulation`) and `fano_pathEntropyErr`, then average over `(a, e)`!
          -- First, average error of `sim` over `treeLaw T` is `≤ δ`!
          have hgen_out : ∀ a e (xy : TreeInput T 0 × TreeInput T 1),
              (((sim.fixed a e).noiseless e).decodeAlice xy.1 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2),
               ((sim.fixed a e).noiseless e).decodeBob xy.2 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2)) =
              (sim.fixed a e).outputs xy.1 xy.2 e := by
            intro a e xy
            obtain ⟨tr, hfol, hout⟩ := fixed_mask_simulation (sim.fixed a e) e xy.1 xy.2
            have hfol2 := ((sim.fixed a e).noiseless e).transcript_follows xy.1 xy.2
            have htr : tr = ((sim.fixed a e).noiseless e).transcript xy.1 xy.2 := by
              funext t
              suffices ∀ (k : ℕ) (t : Delivered e), t.1.val = k → tr t = ((sim.fixed a e).noiseless e).transcript xy.1 xy.2 t from
                this t.1.val t rfl
              intro k; induction k using Nat.strong_induction_on with
              | ind k ih =>
                intro t ht; rw [hfol t, hfol2 t]
                split_ifs <;> (congr 1; funext s; exact ih s.1.1.val (ht ▸ s.2) s.1 rfl)
            rwa [htr] at hout
          have havg_err : ∑ a : Fin sim.tapes, sim.law.pmf a *
              maskExpect ε hε0.le hε1.le (fun e =>
                distExpect (treeLaw T) (fun xy =>
                  if (((sim.fixed a e).noiseless e).decodeAlice xy.1 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2),
                      ((sim.fixed a e).noiseless e).decodeBob xy.2 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2)) =
                     ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
                  then (0 : ℝ) else 1)) ≤ δ := by
            have hswap : ∑ a : Fin sim.tapes, sim.law.pmf a *
                maskExpect ε hε0.le hε1.le (fun e =>
                  distExpect (treeLaw T) (fun xy =>
                    if (((sim.fixed a e).noiseless e).decodeAlice xy.1 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2),
                        ((sim.fixed a e).noiseless e).decodeBob xy.2 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2)) =
                       ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
                    then (0 : ℝ) else 1)) =
                distExpect (treeLaw T) (fun xy => sim.error ε hε0.le hε1.le (treeProtocol T) xy.1 xy.2) := by
              unfold RevealedSimulation.error maskExpect distExpect
              simp_rw [Finset.mul_sum]
              let g (a : Fin sim.tapes) (e : Fin N → Bool) (xy : TreeInput T 0 × TreeInput T 1) : ℝ :=
                sim.law.pmf a * ((Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N).pmf e *
                  ((treeLaw T).pmf xy *
                    if (((sim.fixed a e).noiseless e).decodeAlice xy.1 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2),
                        ((sim.fixed a e).noiseless e).decodeBob xy.2 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2)) =
                       ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
                    then (0 : ℝ) else 1))
              change ∑ a, ∑ e, ∑ xy, g a e xy = _
              trans (∑ a, ∑ xy, ∑ e, g a e xy)
              · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
              trans (∑ xy, ∑ a, ∑ e, g a e xy)
              · exact Finset.sum_comm
              refine Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
              dsimp only [g]; rw [hgen_out a e xy]
              by_cases h : (sim.fixed a e).outputs xy.1 xy.2 e =
                ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2) <;> simp [h] <;> ring
            rw [hswap]
            exact (distExpect_mono (treeLaw T) fun xy => hsim xy.1 xy.2).trans (distExpect_const _ δ).le
          -- Apply Theorem 1 + Fano to each `(a, e)`:
          let δ_ae (a : Fin sim.tapes) (e : Fin N → Bool) : ℝ :=
            distExpect (treeLaw T) (fun xy =>
              if (((sim.fixed a e).noiseless e).decodeAlice xy.1 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2),
                  ((sim.fixed a e).noiseless e).decodeBob xy.2 (((sim.fixed a e).noiseless e).transcript xy.1 xy.2)) =
                 ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
              then (0 : ℝ) else 1)
          have hbound_ae : ∀ a e,
              (1 + kappaFn η₀) * (T : ℝ) ≤
                (Fintype.card (Delivered e) : ℝ) +
                kappaFn η₀ * (runCount (deliveredSpeakers sim.schedule e) : ℝ) +
                (1 + constCFn η₀) * (2 * binaryEntropy (δ_ae a e) + 2 * δ_ae a e * (T : ℝ)) := by
            intro a e
            have h1 := noiseless_run_length_tradeoff ((sim.fixed a e).noiseless e) hη0 hη1
            have h2 := fano_pathEntropyErr ((sim.fixed a e).noiseless e)
            have hrun_eq : (computeRuns e ((sim.fixed a e).noiseless e).schedule).length =
                runCount (deliveredSpeakers sim.schedule e) := by
              apply computeRuns_spec e _ sim.schedule
              intro t
              exact congrFun (sim.schedule_fixed a e) t.1
            rw [hrun_eq] at h1
            have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + constCFn η₀)
            linarith
          -- Average `hbound_ae` over `a ~ sim.law` and `e ~ iid(Bernoulli ε)`!
          -- Note: `E[binaryEntropy (δ_ae a e)] ≤ binaryEntropy (E[δ_ae a e]) ≤ binaryEntropy δ` by concavity + monotonicity!
          have hconc : ∑ a : Fin sim.tapes, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => binaryEntropy (δ_ae a e)) ≤
              binaryEntropy δ := by
            -- Pair distribution `P_ae := sim.law.prod (iidDist (bernoulli ε) N)`!
            let P_ae := sim.law.prod (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N)
            have hLHS : ∑ a : Fin sim.tapes, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => binaryEntropy (δ_ae a e)) =
                distExpect P_ae (fun ae => binaryEntropy (δ_ae ae.1 ae.2)) := by
              unfold distExpect maskExpect P_ae ProbDist.prod
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
            have havg_eq : distExpect P_ae (fun ae => δ_ae ae.1 ae.2) =
                ∑ a : Fin sim.tapes, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => δ_ae a e) := by
              unfold distExpect maskExpect P_ae ProbDist.prod
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
            rw [hLHS]
            have hbounds : ∀ ae : Fin sim.tapes × (Fin N → Bool), 0 ≤ δ_ae ae.1 ae.2 ∧ δ_ae ae.1 ae.2 ≤ 1 := by
              intro ⟨a, e⟩
              refine ⟨(distExpect_const _ 0).symm.le.trans (distExpect_mono _ fun _ => by split_ifs <;> norm_num),
                (distExpect_mono _ fun _ => by split_ifs <;> norm_num).trans (distExpect_const _ 1).le⟩
            have hjens : distExpect P_ae (fun ae => binaryEntropy (δ_ae ae.1 ae.2)) ≤
                binaryEntropy (distExpect P_ae (fun ae => δ_ae ae.1 ae.2)) := by
              simpa [distExpect, smul_eq_mul] using
                ConcaveOn.le_map_sum binaryEntropy_concaveOn (t := Finset.univ)
                  (w := fun ae => P_ae.pmf ae) (p := fun ae => δ_ae ae.1 ae.2)
                  (fun ae _ => ProbDist.nonneg P_ae ae) P_ae.sum_one
                  (fun ae _ => ⟨(hbounds ae).1, (hbounds ae).2⟩)
            refine hjens.trans ?_
            have havg_nn : 0 ≤ distExpect P_ae (fun ae => δ_ae ae.1 ae.2) :=
              (distExpect_const P_ae 0).symm.le.trans (distExpect_mono P_ae fun ae => (hbounds ae).1)
            have havg_le : distExpect P_ae (fun ae => δ_ae ae.1 ae.2) ≤ δ := by rwa [havg_eq]
            exact binaryEntropy_strictMonoOn.monotoneOn ⟨havg_nn, havg_le.trans hδ1.le⟩ ⟨hδ0.le, hδ1.le⟩ havg_le
          -- Mean delivered slots = `N * (1 - ε)` (`mean_delivered`) and mean runs ≤ `1 + N * (1 - ε) / (1 + ε)` (`spectral_run_bound`)!
          have hdel : maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (Fintype.card (Delivered e) : ℝ)) =
              (N : ℝ) * (1 - ε) := by
            have h := mean_delivered (N := N) hε0.le hε1.le
            convert h using 2; funext e
            simp only [deliveredCount, Delivered, Fintype.card_subtype, Finset.card_filter,
              Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          have hspec : maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (runCount (deliveredSpeakers sim.schedule e) : ℝ)) ≤
              1 + (N : ℝ) * ((1 - ε) / (1 + ε)) := by
            have h := spectral_run_bound hε0 hε1 sim.schedule
            simpa [mul_div_assoc] using h
          -- Average `hbound_ae`!
          have havg_all : (1 + kappaFn η₀) * (T : ℝ) ≤
              (N : ℝ) * (1 - ε) + kappaFn η₀ * (1 + (N : ℝ) * ((1 - ε) / (1 + ε))) +
              (1 + constCFn η₀) * (2 * binaryEntropy δ + 2 * δ * (T : ℝ)) := by
            have h1 : ∑ a : Fin sim.tapes, sim.law.pmf a *
                maskExpect ε hε0.le hε1.le (fun _ : Fin N → Bool => (1 + kappaFn η₀) * (T : ℝ)) ≤
                ∑ a : Fin sim.tapes, sim.law.pmf a *
                  maskExpect ε hε0.le hε1.le (fun e =>
                    (Fintype.card (Delivered e) : ℝ) +
                    kappaFn η₀ * (runCount (deliveredSpeakers sim.schedule e) : ℝ) +
                    (1 + constCFn η₀) * (2 * binaryEntropy (δ_ae a e) + 2 * δ_ae a e * (T : ℝ))) := by
              apply Finset.sum_le_sum; intro a _
              apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
              exact maskExpect_mono fun e => hbound_ae a e
            have hLHS : ∑ a : Fin sim.tapes, sim.law.pmf a *
                maskExpect ε hε0.le hε1.le (fun _ : Fin N → Bool => (1 + kappaFn η₀) * (T : ℝ)) =
                (1 + kappaFn η₀) * (T : ℝ) := by
              simp_rw [maskExpect_const, ← Finset.sum_mul, sim.law.sum_one, one_mul]
            rw [hLHS] at h1
            -- Expand RHS linearly!
            have hRHS_eq : ∑ a : Fin sim.tapes, sim.law.pmf a *
                maskExpect ε hε0.le hε1.le (fun e =>
                  (Fintype.card (Delivered e) : ℝ) +
                  kappaFn η₀ * (runCount (deliveredSpeakers sim.schedule e) : ℝ) +
                  (1 + constCFn η₀) * (2 * binaryEntropy (δ_ae a e) + 2 * δ_ae a e * (T : ℝ))) =
                maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (Fintype.card (Delivered e) : ℝ)) +
                kappaFn η₀ * maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (runCount (deliveredSpeakers sim.schedule e) : ℝ)) +
                (1 + constCFn η₀) * (2 * (∑ a, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => binaryEntropy (δ_ae a e))) +
                  2 * (∑ a, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => δ_ae a e)) * (T : ℝ)) := by
              have hterm : ∀ a : Fin sim.tapes,
                  maskExpect ε hε0.le hε1.le (fun e =>
                    (Fintype.card (Delivered e) : ℝ) +
                    kappaFn η₀ * (runCount (deliveredSpeakers sim.schedule e) : ℝ) +
                    (1 + constCFn η₀) * (2 * binaryEntropy (δ_ae a e) + 2 * δ_ae a e * (T : ℝ))) =
                  maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (Fintype.card (Delivered e) : ℝ)) +
                  kappaFn η₀ * maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (runCount (deliveredSpeakers sim.schedule e) : ℝ)) +
                  (1 + constCFn η₀) * (2 * maskExpect ε hε0.le hε1.le (fun e => binaryEntropy (δ_ae a e)) +
                    2 * maskExpect ε hε0.le hε1.le (fun e => δ_ae a e) * (T : ℝ)) := by
                intro a
                unfold maskExpect
                simp only [mul_add, Finset.sum_add_distrib]
                congr 1
                · congr 1
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
                · simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro e _; ring
              have hstep1 : ∑ a : Fin sim.tapes, sim.law.pmf a *
                  maskExpect ε hε0.le hε1.le (fun e =>
                    (Fintype.card (Delivered e) : ℝ) +
                    kappaFn η₀ * (runCount (deliveredSpeakers sim.schedule e) : ℝ) +
                    (1 + constCFn η₀) * (2 * binaryEntropy (δ_ae a e) + 2 * δ_ae a e * (T : ℝ))) =
                  ∑ a : Fin sim.tapes, sim.law.pmf a *
                    (maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (Fintype.card (Delivered e) : ℝ)) +
                     kappaFn η₀ * maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (runCount (deliveredSpeakers sim.schedule e) : ℝ)) +
                     (1 + constCFn η₀) * (2 * maskExpect ε hε0.le hε1.le (fun e => binaryEntropy (δ_ae a e)) +
                       2 * maskExpect ε hε0.le hε1.le (fun e => δ_ae a e) * (T : ℝ))) :=
                Finset.sum_congr rfl fun a _ => congrArg (sim.law.pmf a * ·) (hterm a)
              rw [hstep1]
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sim.law.sum_one, one_mul]
              congr 1
              simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro a _; ring
            rw [hRHS_eq, hdel] at h1
            have havg_err' : ∑ a : Fin sim.tapes, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => δ_ae a e) ≤ δ := havg_err
            have h1C : 0 ≤ 1 + constCFn η₀ := by linarith
            have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
            have hterm1 : kappaFn η₀ * maskExpect ε hε0.le hε1.le (fun e : Fin N → Bool => (runCount (deliveredSpeakers sim.schedule e) : ℝ)) ≤
                kappaFn η₀ * (1 + (N : ℝ) * ((1 - ε) / (1 + ε))) :=
              mul_le_mul_of_nonneg_left hspec hκ_nn
            have hterm2 : (1 + constCFn η₀) *
                (2 * (∑ a, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => binaryEntropy (δ_ae a e))) +
                  2 * (∑ a, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => δ_ae a e)) * (T : ℝ)) ≤
                (1 + constCFn η₀) * (2 * binaryEntropy δ + 2 * δ * (T : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ h1C
              have hT2 : 2 * (∑ a, sim.law.pmf a * maskExpect ε hε0.le hε1.le (fun e => δ_ae a e)) * (T : ℝ) ≤ 2 * δ * (T : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) hTnn
              linarith
            linarith
          have hcoeff_nn : 0 ≤ (1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε)) := by positivity
          have hN_mul : (N : ℝ) * ((1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε))) ≤
              (T : ℝ) / R * ((1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε))) :=
            mul_le_mul_of_nonneg_right hN hcoeff_nn
          linarith
        -- Divide `hfor_T` by `T` and let `T → ∞`!
        by_contra hgt; push_neg at hgt
        set gap := (1 + kappaFn η₀) * R - ((1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε)) + (1 + constCFn η₀) * (2 * δ * R))
        have hgap : 0 < gap := sub_pos.mpr hgt
        set K := kappaFn η₀ + (1 + constCFn η₀) * (2 * binaryEntropy δ)
        obtain ⟨T1, hT1⟩ := exists_nat_gt (K * R / gap)
        let T := max (max T0 1) T1
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right T0 1) (le_max_left _ _)))
        have h1 := hfor_T T (le_max_left _ _)
        have hTR : K * R / gap < (T : ℝ) := lt_of_lt_of_le hT1 (by exact_mod_cast le_max_right _ _)
        have hKR : K * R < (T : ℝ) * gap := (div_lt_iff₀ hgap).mp hTR
        have hmulR := mul_le_mul_of_nonneg_right h1 hR.1.1.le
        have hdivR : (T : ℝ) / R * ((1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε))) * R =
            (T : ℝ) * ((1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε))) := by
          field_simp [hR.1.1.ne']
        nlinarith [hmulR, hdivR, hKR]
      -- Let `δ → 0⁺`!
      have hfinal : (1 + kappaFn η₀) * R ≤ (1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε)) := by
        apply le_of_forall_pos_le_add
        intro η hη
        have hRpos : 0 < R := hR.1.1
        let δ := min (1 / 4) (η / (2 * (1 + constCFn η₀) * R + 1))
        have hden : 0 < 2 * (1 + constCFn η₀) * R + 1 := by positivity
        have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη hden)
        have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hδ2 : δ ≤ η / (2 * (1 + constCFn η₀) * R + 1) := min_le_right _ _
        have h1 := hfor_δ δ hδ0 hδ1
        have hmul : (1 + constCFn η₀) * (2 * δ * R) ≤ η := by
          have h2 := (le_div_iff₀ hden).mp hδ2
          nlinarith [hδ0]
        linarith
      have h1κ : 0 < 1 + kappaFn η₀ := by linarith
      have h1ε : 0 < 1 + ε := by linarith
      exact le_of_mul_le_mul_left (by
        calc (1 + kappaFn η₀) * R ≤ (1 - ε) + kappaFn η₀ * ((1 - ε) / (1 + ε)) := hfinal
          _ = (1 + kappaFn η₀) * ((1 - ε) * (1 - (kappaFn η₀ / (1 + kappaFn η₀)) * (ε / (1 + ε)))) := by
              field_simp [h1κ.ne', h1ε.ne']; ring) h1κ
    -- Let `η₀ → 0⁺` using `tendsto_kappaFn` and `genieBeta_eq_kappaInt`!
    have hlim : Tendsto (fun η₀ : ℝ => (1 - ε) * (1 - (kappaFn η₀ / (1 + kappaFn η₀)) * (ε / (1 + ε))))
        (𝓝[>] 0) (𝓝 ((1 - ε) * (1 - (kappaInt / (1 + kappaInt)) * (ε / (1 + ε))))) := by
      have hkpos : 0 < 1 + kappaInt := by
        unfold kappaInt
        have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hpi : (0 : ℝ) < Real.pi ^ 2 := by positivity
        linarith [div_pos hpi (show 0 < 24 * Real.log 2 by positivity)]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
        ((tendsto_kappaFn.div (tendsto_const_nhds.add tendsto_kappaFn) hkpos.ne').mul tendsto_const_nhds))
    have hev : ∀ᶠ η₀ : ℝ in 𝓝[>] 0, R ≤ (1 - ε) * (1 - (kappaFn η₀ / (1 + kappaFn η₀)) * (ε / (1 + ε))) := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds] with η₀ h0 h1
      exact hfor_η η₀ h0 h1
    have hle := ge_of_tendsto hlim hev
    rw [← genieBeta_eq_kappaInt] at hle
    simpa [mul_div_assoc] using hle

/-- **Theorem 2 (`thm:genie`): Full statement (universal genie converse, revealed-pattern lower bound,
strict separation `C_int(ε) < 1 - ε`, and small-`ε` scaling `(1 + β)ε - O(ε^2) ≤ 1 - C_rev(ε) ≤ 2ε`).** -/
theorem universal_genie_converse {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    privateCapacity ε hε0.le hε1.le ≤ revealedCapacity ε hε0.le hε1.le ∧
    revealedCapacity ε hε0.le hε1.le ≤ (1 - ε) * (1 - genieBeta * ε / (1 + ε)) ∧
    (1 - ε) * (1 - genieBeta * ε / (1 + ε)) < 1 - ε ∧
    (1 - ε) / (1 + ε) ≤ revealedCapacity ε hε0.le hε1.le ∧
    (1 + genieBeta) * ε - 2 * genieBeta * ε ^ 2 ≤ 1 - revealedCapacity ε hε0.le hε1.le ∧
    1 - revealedCapacity ε hε0.le hε1.le ≤ 2 * ε := by
  have hpr := private_le_revealed ε hε0.le hε1.le
  have hup := revealed_capacity_upper hε0 hε1
  have hlo := revealed_capacity_lower ε hε0.le hε1
  have hβ := genieBeta_pos
  have hstrict : (1 - ε) * (1 - genieBeta * ε / (1 + ε)) < 1 - ε := by
    have hpos : 0 < genieBeta * ε / (1 + ε) := by positivity
    nlinarith
  have hgap_lo : (1 + genieBeta) * ε - 2 * genieBeta * ε ^ 2 ≤ 1 - revealedCapacity ε hε0.le hε1.le := by
    have h1 : 1 - (1 - ε) * (1 - genieBeta * ε / (1 + ε)) =
        ε + genieBeta * ε * (1 - ε) / (1 + ε) := by ring
    have h2 : genieBeta * ε * (1 - 2 * ε) ≤ genieBeta * ε * (1 - ε) / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg hβ.le hε0.le, sq_nonneg ε]
    linarith
  have hgap_hi : 1 - revealedCapacity ε hε0.le hε1.le ≤ 2 * ε := by
    have h1 : 1 - (1 - ε) / (1 + ε) = 2 * ε / (1 + ε) := by field_simp [show 1 + ε ≠ 0 by linarith]; ring
    have h2 : 2 * ε / (1 + ε) ≤ 2 * ε := div_le_self (by linarith) (by linarith)
    linarith
  exact ⟨hpr, hup, hstrict, hlo, hgap_lo, hgap_hi⟩

/-- **Theorem 6 (`thm:high-eps-limit`): Existence and quantitative bounds for the high-erasure limit.**
`lim_{ε → 1⁻} C_int(ε) / (1 - ε)` exists and equals `sup_{a ∈ (0, 1)} C_int(a) / (-log a)`,
and lies in `[1/4, 1 - β/2] ⊂ [0.25, 0.95734]`. -/
theorem high_erasure_capacity_ratio :
    let L := logCapacitySup capacityAt
    Tendsto (fun ε => capacityAt ε / (1 - ε)) (𝓝[<] 1) (𝓝 L) ∧
    L ∈ Icc (1 / 4 : ℝ) (1 - genieBeta / 2) ∧
    L ∈ Icc (0.25 : ℝ) 0.95734 := by
  intro L
  have hlim := high_erasure_limit
  have hlow : ∀ ε ∈ Ioo (0 : ℝ) 1, (1 - ε) / (2 * (1 + ε)) ≤ capacityAt ε := by
    intro ε hε
    simp only [capacityAt, dif_pos hε]
    exact two_phase_toggle_achievability hε.1 hε.2
  have hup : ∀ ε ∈ Ioo (0 : ℝ) 1, capacityAt ε ≤ (1 - ε) * (1 - genieBeta * ε / (1 + ε)) := by
    intro ε hε
    simp only [capacityAt, dif_pos hε]
    exact (private_le_revealed ε hε.1.le hε.2.le).trans (revealed_capacity_upper hε.1 hε.2)
  have hint := high_erasure_interval capacityAt L hlim hlow hup
  exact ⟨hlim, hint.1, hint.2⟩

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
