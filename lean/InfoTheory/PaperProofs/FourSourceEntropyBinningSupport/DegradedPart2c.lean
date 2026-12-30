import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2cKernels

/-!
# Theorem 5 (Part 2c): Partially Degraded Class I and Class II' (`X - Y₂ - Y₃`)

Establishes the remaining two orthant classes of Theorem 5(b) under physical degradedness
`sourceChannel P 2 = compChannel (sourceChannel P 1) D23`:
1. **`partially_degraded_classI`**: `w 1 ≥ 0, w 2 ≤ 0, w 3 ≤ 0`, arbitrary `w 0 ∈ ℝ`,
   attained in `RmBounded P 2 ((|X| + 1)^2)`.
2. **`partially_degraded_classII_prime`**: `w 1 ≤ 0, w 2 ≥ 0, w 3 ≥ 0`,
   `w 0 ≥ -w 2 ∨ w 0 ≤ -(w 2 + w 3)`, attained in `RmBounded P 1 (|X| + 1)` (hence `RmBounded P 2 ((|X| + 1)^2)`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 4. Theorem 5(b), Class I (`w₁ ≥ 0, w₂ ≤ 0, w₃ ≤ 0`, physical `X - Y₂ - Y₃`) -/

/-- The explicit Class I envelope in the nonnegative input-weight cases. -/
noncomputable def classIEnvelopeNonneg {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (b₀ b₁ a₂ a₃ : ℝ) : ℝ := by
  classical
  let w : Fin 4 → ℝ := ![b₀, b₁, -a₂, -a₃]
  let single := concaveEnvelope (linearEntropyObj P w) P.fst
  exact if a₂ + a₃ ≤ b₀ then b₀ * sourceHX P + ∑ j : Fin 3, w j.succ * sourceHY P j
    else if a₂ ≤ b₀ then
      if b₀ + b₁ < a₂ + a₃ then single
      else (b₀ + b₁ - a₂ - a₃) * sourceHY P 0 +
        concaveEnvelope (linearEntropyObj P ![b₀, a₂ + a₃ - b₀, -a₂, -a₃]) P.fst
    else if b₀ + b₁ ≤ a₂ then single
    else
      let β₃ := min (b₀ + b₁ - a₂) a₃
      let extra := max (b₀ + b₁ - a₂ - a₃) 0
      extra * sourceHY P 0 + nestedEnv (linearEntropyObj P ![0, β₃, 0, -a₃])
        (linearEntropyObj P ![b₀, a₂ - b₀, -a₂, 0]) P.fst

/-- The Class I envelope including the negative input-weight reduction. -/
noncomputable def classIEnvelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℝ) : ℝ := by
  classical
  exact if 0 ≤ w 0 then classIEnvelopeNonneg P (w 0) (w 1) (-w 2) (-w 3)
    else
      let a₀ := -w 0
      if w 1 ≤ a₀ then ∑ j : Fin 3, w j.succ * sourceHYGivenX P j
      else a₀ * sourceHYGivenX P 0 + classIEnvelopeNonneg P 0 (w 1 - a₀) (-w 2) (-w 3)

set_option maxHeartbeats 3600000 in
theorem partially_degraded_classI_envelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D23 : Channel (Y 1) (Y 2))
    (hdeg : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ) (hw1 : 0 ≤ w 1) (hw2 : w 2 ≤ 0) (hw3 : w 3 ≤ 0) :
    kSourceSupport P w = classIEnvelope P w ∧
      ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w := by
  classical
  have hB1 : 1 ≤ (Fintype.card X + 1) ^ 2 :=
    Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have hN_le : Fintype.card X + 1 ≤ (Fintype.card X + 1) ^ 2 := by nlinarith
  have hln23 : LessNoisy (sourceChannel P 1) (sourceChannel P 2) :=
    degraded_eq_implies_lessNoisy (sourceChannel P 1) (sourceChannel P 2) D23 hdeg
  let Pdeg := partiallyDegradedCoupling P D23
  have hPdeg_fst : Pdeg.fst = P.fst := partiallyDegradedCoupling_fst P D23
  have hPdeg_marg : ∀ j, Pdeg.map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) :=
    partiallyDegradedCoupling_marg P D23 hdeg
  have hPdeg_sup : ∀ w', kSourceSupport P w' = kSourceSupport Pdeg w' :=
    fun w' => (kSourceSupport_partiallyDegradedCoupling P D23 hdeg w').symm
  -- Handle w 0 ≥ 0 first, then lift w 0 < 0 via singleton P_+ ⊆ {0}!
  have hnonneg : ∀ (b₀ b₁ a₂ a₃ : ℝ), 0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ a₂ → 0 ≤ a₃ →
      let w : Fin 4 → ℝ := ![b₀, b₁, -a₂, -a₃]
      kSourceSupport P w = classIEnvelopeNonneg P b₀ b₁ a₂ a₃ ∧
        ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w := by
    intro b₀ b₁ a₂ a₃ hb0 hb1 ha2 ha3
    let w' : Fin 4 → ℝ := ![b₀, b₁, -a₂, -a₃]
    -- Case 0: b₀ ≥ a₂ + a₃ -> const encoder attains s_P(w')!
    by_cases hbig : a₂ + a₃ ≤ b₀
    · have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => w' j.succ < 0), |w' j.succ| ≤ w' 0 := by
        have hsub : Finset.univ.filter (fun j : Fin 3 => w' j.succ < 0) ⊆ ({1, 2} : Finset (Fin 3)) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          fin_cases j
          · change b₁ < 0 at hj
            exact (not_lt_of_ge hb1 hj).elim
          · simp
          · simp
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => w' j.succ < 0), |w' j.succ|
            ≤ ∑ j ∈ ({1, 2} : Finset (Fin 3)), |w' j.succ| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
          _ = |-a₂| + |-a₃| := by simp [w']
          _ = a₂ + a₃ := by rw [abs_neg, abs_neg, abs_of_nonneg ha2, abs_of_nonneg ha3]
          _ ≤ b₀ := hbig
      have hsup := kSourceSupport_large_pos_w0 P w' hge
      refine ⟨?_, Fin.cases (shannonEntropy P.fst) (fun j => sourceHY P j),
        RmBounded_mono_stages P (by omega) hB1 (const_encoder_mem_RmBounded P _), ?_⟩
      · simpa [classIEnvelopeNonneg, hbig, w'] using hsup
      · rw [hsup]
        rw [dot, Fin.sum_univ_succ]
        rfl
    push Not at hbig -- b₀ < a₂ + a₃
    -- Helper: Markov factorization for W_i and V_i on Pn
    have hmark_coord : ∀ {n K : ℕ} (f : (Fin n → X) → Fin K) (i : Fin n),
        let Pn := prodDist Pdeg n
        let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
        let W_i := fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
        let V_i := fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 1),
           InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
        Pn.map (fun z => (z i).1) = P.fst ∧
        (∀ j v x y, (Pn.map (fun z => (V_i z, (z i).1, (z i).2 j))).pmf (v, x, y) =
          (Pn.map (fun z => (V_i z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y) ∧
        (∀ j u x y, (Pn.map (fun z => (W_i z, (z i).1, (z i).2 j))).pmf (u, x, y) =
          (Pn.map (fun z => (W_i z, (z i).1))).pmf (u, x) * (sourceChannel P j x).pmf y) := by
      intro n K f i Pn F W_i V_i
      have hcoord_X : Pn.map (fun z => (z i).1) = P.fst := by
        have := congrArg (fun d => d.map Prod.fst) (prodDist_eval Pdeg n i)
        rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, hPdeg_fst] at this; exact this
      have hsc_bridge : ∀ {G : Type} [Fintype G] (g : (Fin n → X × (∀ j : Fin 3, Y j)) → G)
          (hg : ∀ z₁ z₂, (∀ r, (z₁ r).1 = (z₂ r).1) → (∀ r ≠ i, (z₁ r).2 = (z₂ r).2) → g z₁ = g z₂)
          (j : Fin 3) v x y,
          (Pn.map (fun z => (g z, (z i).1, (z i).2 j))).pmf (v, x, y) =
            (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := by
        intro G _ g hg j v x y
        refine (prodDist_otherCoords_markov Pdeg i g hg j v x y).trans ?_
        by_cases hx0 : 0 < P.fst.pmf x
        · congr 1
          have h1 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint Pdeg j)
          have h2 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
          rw [hPdeg_marg j] at h1; rw [h1] at h2
          dsimp only [jointOfChannel] at h2; rw [hPdeg_fst] at h2
          exact mul_left_cancel₀ hx0.ne' h2
        · have hpx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx0) (P.fst.nonneg x)
          have hle : (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) ≤ P.fst.pmf x := by
            rw [← hcoord_X]; have h2 : (Pn.map (fun z => (g z, (z i).1))).snd = Pn.map (fun z => (z i).1) := by
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [← h2]; exact Finset.single_le_sum (fun v' _ => ProbDist.nonneg _ (v', x)) (Finset.mem_univ v)
          have hvx0 : (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
          rw [hvx0, zero_mul, zero_mul]
      refine ⟨hcoord_X, hsc_bridge V_i (fun z₁ z₂ hx hy => by
          dsimp only [V_i, F, InfoTheory.Bridge.prefixVec, InfoTheory.Bridge.suffixVec]
          refine Prod.ext (congrArg f (funext hx)) (Prod.ext (funext fun r => ?_) (Prod.ext (funext fun r => ?_) (funext fun r => ?_)))
          · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 0
          · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 1
          · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 2),
        hsc_bridge W_i (fun z₁ z₂ hx hy => by
          dsimp only [W_i, F, InfoTheory.Bridge.prefixVec, InfoTheory.Bridge.suffixVec]
          refine Prod.ext (congrArg f (funext hx)) (Prod.ext (funext fun r => ?_) (funext fun r => ?_))
          · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 0
          · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 2)⟩
    -- Now split into Subcase I.1 (a₂ ≤ b₀ < a₂ + a₃) and Subcase I.2 (0 ≤ b₀ < a₂)!
    by_cases hI1 : a₂ ≤ b₀
    · -- Subcase I.1 (a₂ ≤ b₀ < a₂ + a₃)
      by_cases hI1a : b₀ + b₁ < a₂ + a₃
      · -- Subcase I.1a: unbinned single-auxiliary W_i -> S1 P ⊆ RmBounded P 2 ((|X|+1)^2)!
        have hsup_le : kSourceSupport P w' ≤ concaveEnvelope (linearEntropyObj P w') P.fst := by
          rw [hPdeg_sup]
          refine kSourceSupport_le_of_tuple_le Pdeg w' _ fun {n K} hn hK f => ?_
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          obtain ⟨h1, _, h3, h4, h5, h6, _, _, _⟩ := partiallyDegraded_block_history_bounds P D23 hdeg f
          let Pn := prodDist Pdeg n
          let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
          let W_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
            (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
          have hdot : dot w' (kSourceTuple Pdeg n K f) =
              (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
               b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
               a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
               a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
            rw [dot_kSourceTuple_four]
            change (b₀ * _ + b₁ * _ + -a₂ * _ + -a₃ * _) / n = _
            ring
          rw [hdot, div_le_iff₀ hn_pos]
          have h34 : condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
              condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) ≤
              ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z)))) :=
            h3.trans (Finset.sum_le_sum fun i _ => h4 i)
          have hcomb : b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
              b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
              a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
              a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
              ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) +
                b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) := by
            have ha := mul_le_mul_of_nonneg_left h34 ha2
            have hb := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ b₀ - a₂)
            have hc : b₁ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
                condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) =
                b₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) := congrArg _ h1
            have hd := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ a₂ + a₃ - b₀ - b₁)
            have hsum_rew : ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) +
                b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) =
                a₂ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z)))) +
                (b₀ - a₂) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) +
                b₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) -
                (a₂ + a₃ - b₀ - b₁) * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z))) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          refine hcomb.trans ?_
          calc ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) +
                b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z))))
              ≤ ∑ _i : Fin n, concaveEnvelope (linearEntropyObj P w') P.fst := Finset.sum_le_sum fun i _ => by
                obtain ⟨hx, _, hmw⟩ := hmark_coord f i
                have hce := condEntropy_single_le_concaveEnvelope P Pn (fun z => (z i).1) (fun j z => (z i).2 j) (W_i i) hx hmw w'
                rw [Fin.sum_univ_three] at hce
                change b₀ * _ + (b₁ * _ + (-a₂) * _ + (-a₃) * _) ≤ _ at hce
                linarith only [hce]
            _ = concaveEnvelope (linearEntropyObj P w') P.fst * n := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P w' P.fst
        obtain ⟨Q, hHX, hHY⟩ :=
          exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
        have hv_mem := RmBounded_mono_stages P (by omega : 1 ≤ 2) hB1
          (RmBounded_mono_cap P hN_le (singleAuxPoint_mem_RmBounded1 P Q (by simp)))
        have hv_R : Fin.cases (condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))))
            (fun j => condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1)))) ∈ kSourceRegion P := by
          obtain ⟨C, c, _, hfeas, hv⟩ := hv_mem
          exact Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, hv⟩
        have hscore : concaveEnvelope (linearEntropyObj P w') P.fst ≤ dot w' (singleAuxPoint P Q) := by
          rw [dot_singleAuxPoint_average P w' μ q Q hHX hHY, hval]
        have hle := dot_le_kSourceSupport P w' hv_R
        refine ⟨?_, (singleAuxPoint P Q), hv_mem, le_antisymm hle (hsup_le.trans hscore)⟩
        simpa [classIEnvelopeNonneg, not_le.mpr hbig, hI1, hI1a, w'] using le_antisymm hsup_le (hscore.trans hle)
      · -- Subcase I.1b (b₀ + b₁ ≥ a₂ + a₃): split off (b₀ + b₁ - a₂ - a₃) H(Y_1), single-stage binned RmBounded P 1!
        push Not at hI1a
        let aW : Fin 4 → ℝ := ![b₀, a₂ + a₃ - b₀, -a₂, -a₃]
        have hsup_le : kSourceSupport P w' ≤ (b₀ + b₁ - a₂ - a₃) * sourceHY P 0 + concaveEnvelope (linearEntropyObj P aW) P.fst := by
          rw [hPdeg_sup]
          refine kSourceSupport_le_of_tuple_le Pdeg w' _ fun {n K} hn hK f => ?_
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          obtain ⟨h1, _, h3, h4, h5, _, _, _, h9⟩ := partiallyDegraded_block_history_bounds P D23 hdeg f
          let Pn := prodDist Pdeg n
          let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
          let W_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
            (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
          have hdot : dot w' (kSourceTuple Pdeg n K f) =
              (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
               b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
               a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
               a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
            rw [dot_kSourceTuple_four]
            change (b₀ * _ + b₁ * _ + -a₂ * _ + -a₃ * _) / n = _
            ring
          rw [hdot, div_le_iff₀ hn_pos]
          have h34 : condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
              condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) ≤
              ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z)))) :=
            h3.trans (Finset.sum_le_sum fun i _ => h4 i)
          have hcomb : b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
              b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
              a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
              a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
              (b₀ + b₁ - a₂ - a₃) * ((n : ℝ) * sourceHY P 0) +
              ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) +
                (a₂ + a₃ - b₀) * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) := by
            have ha := mul_le_mul_of_nonneg_left h34 ha2
            have hb := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ b₀ - a₂)
            have hc : (a₂ + a₃ - b₀) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
                condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) =
                (a₂ + a₃ - b₀) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) := congrArg _ h1
            have hd := mul_le_mul_of_nonneg_left h9 (by linarith : 0 ≤ b₀ + b₁ - a₂ - a₃)
            have hsum_rew : ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) +
                (a₂ + a₃ - b₀) * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) =
                a₂ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z)))) +
                (b₀ - a₂) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) +
                (a₂ + a₃ - b₀) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          refine hcomb.trans ?_
          have hsum_le : ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, W_i i z))) +
              (a₂ + a₃ - b₀) * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
              a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, W_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) ≤
              concaveEnvelope (linearEntropyObj P aW) P.fst * n := by
            calc _ ≤ ∑ _i : Fin n, concaveEnvelope (linearEntropyObj P aW) P.fst := Finset.sum_le_sum fun i _ => by
                  obtain ⟨hx, _, hmw⟩ := hmark_coord f i
                  have hce := condEntropy_single_le_concaveEnvelope P Pn (fun z => (z i).1) (fun j z => (z i).2 j) (W_i i) hx hmw aW
                  rw [Fin.sum_univ_three] at hce
                  change b₀ * _ + ((a₂ + a₃ - b₀) * _ + (-a₂) * _ + (-a₃) * _) ≤ _ at hce
                  linarith only [hce]
              _ = concaveEnvelope (linearEntropyObj P aW) P.fst * n := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          linarith
        obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P aW P.fst
        obtain ⟨v, hv1, hv0, hv_le, hv_ge, _⟩ := singleStage_binned_RmBounded1 P μ q havg 0
        have hv2 : v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2) := RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv1)
        have hv_R : v ∈ kSourceRegion P := by
          obtain ⟨C, c, _, hfeas, hv⟩ := hv2
          exact Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, hv⟩
        have hscore : (b₀ + b₁ - a₂ - a₃) * sourceHY P 0 + concaveEnvelope (linearEntropyObj P aW) P.fst ≤ dot w' v := by
          rw [← hval]
          have hdot_ge : dot w' v ≥ (b₀ + b₁ - a₂ - a₃) * sourceHY P 0 +
              (b₀ * (∑ u, μ.pmf u * shannonEntropy (q u)) +
               (a₂ + a₃ - b₀) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 0))) -
               a₂ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) -
               a₃ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) := by
            rw [dot, Fin.sum_univ_four]
            change _ ≤ b₀ * v 0 + b₁ * v 1 + (-a₂) * v 2 + (-a₃) * v 3
            have h1 := mul_le_mul_of_nonneg_left (hv_ge 0 le_rfl) hb1
            have h2 := mul_le_mul_of_nonneg_left (hv_le 1) ha2
            have h3 := mul_le_mul_of_nonneg_left (hv_le 2) ha3
            have h0 := congrArg (fun x : ℝ => b₀ * x) hv0
            change _ ≤ b₁ * v 1 at h1
            change a₂ * v 2 ≤ _ at h2
            change a₃ * v 3 ≤ _ at h3
            dsimp only at h0 h1 h2 h3
            linarith only [h0, h1, h2, h3]
          refine le_trans (le_of_eq ?_) hdot_ge
          rw [linearEntropyObj_average, Fin.sum_univ_three]
          change _ + (b₀ * (∑ u, μ.pmf u * shannonEntropy (q u)) +
            ((a₂ + a₃ - b₀) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 0))) +
             (-a₂) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) +
             (-a₃) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2))))) = _
          ring
        have hle := dot_le_kSourceSupport P w' hv_R
        refine ⟨?_, v, hv2, le_antisymm hle (hsup_le.trans hscore)⟩
        simpa [classIEnvelopeNonneg, not_le.mpr hbig, hI1, not_lt.mpr hI1a, w', aW] using le_antisymm hsup_le (hscore.trans hle)
    · -- Subcase I.2 (0 ≤ b₀ < a₂)
      push Not at hI1
      by_cases hI2a : b₀ + b₁ ≤ a₂
      · -- Subcase I.2a: single-auxiliary V_i -> S1 P ⊆ RmBounded P 2!
        have hsup_le : kSourceSupport P w' ≤ concaveEnvelope (linearEntropyObj P w') P.fst := by
          rw [hPdeg_sup]
          refine kSourceSupport_le_of_tuple_le Pdeg w' _ fun {n K} hn hK f => ?_
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          obtain ⟨_, h2, h3, _, _, _, h7, h8, _⟩ := partiallyDegraded_block_history_bounds P D23 hdeg f
          let Pn := prodDist Pdeg n
          let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
          let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
            (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 1),
             InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
          have hdot : dot w' (kSourceTuple Pdeg n K f) =
              (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
               b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
               a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
               a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
            rw [dot_kSourceTuple_four]
            change (b₀ * _ + b₁ * _ + -a₂ * _ + -a₃ * _) / n = _
            ring
          rw [hdot, div_le_iff₀ hn_pos]
          have hcomb : b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
              b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
              a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
              a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
              ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) +
                b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z)))) := by
            have ha := mul_le_mul_of_nonneg_left h3 hb0
            have hb : b₁ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
                condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z)))) =
                b₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) := congrArg _ h2
            have hc := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ a₂ - b₀ - b₁)
            have hd := mul_le_mul_of_nonneg_left h8 ha3
            have hsum_rew : ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) +
                b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z)))) =
                b₀ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) +
                b₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) -
                (a₂ - b₀ - b₁) * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                a₃ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          refine hcomb.trans ?_
          calc ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) +
                b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))))
              ≤ ∑ _i : Fin n, concaveEnvelope (linearEntropyObj P w') P.fst := Finset.sum_le_sum fun i _ => by
                obtain ⟨hx, hmv, _⟩ := hmark_coord f i
                have hce := condEntropy_single_le_concaveEnvelope P Pn (fun z => (z i).1) (fun j z => (z i).2 j) (V_i i) hx hmv w'
                rw [Fin.sum_univ_three] at hce
                change b₀ * _ + (b₁ * _ + (-a₂) * _ + (-a₃) * _) ≤ _ at hce
                linarith only [hce]
            _ = concaveEnvelope (linearEntropyObj P w') P.fst * n := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P w' P.fst
        obtain ⟨Q, hHX, hHY⟩ :=
          exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
        have hv_mem := RmBounded_mono_stages P (by omega : 1 ≤ 2) hB1
          (RmBounded_mono_cap P hN_le (singleAuxPoint_mem_RmBounded1 P Q (by simp)))
        have hv_R : Fin.cases (condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))))
            (fun j => condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1)))) ∈ kSourceRegion P := by
          obtain ⟨C, c, _, hfeas, hv⟩ := hv_mem
          exact Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, hv⟩
        have hscore : concaveEnvelope (linearEntropyObj P w') P.fst ≤ dot w' (singleAuxPoint P Q) := by
          rw [dot_singleAuxPoint_average P w' μ q Q hHX hHY, hval]
        have hle := dot_le_kSourceSupport P w' hv_R
        refine ⟨?_, (singleAuxPoint P Q), hv_mem, le_antisymm hle (hsup_le.trans hscore)⟩
        simpa [classIEnvelopeNonneg, not_le.mpr hbig, not_le.mpr hI1, hI2a, w'] using le_antisymm hsup_le (hscore.trans hle)
      · -- Subcase I.2b & I.2c (b₀ + b₁ > a₂): unified nestedEnv with β₃ = min (b₀ + b₁ - a₂) a₃ and extra = max (b₀ + b₁ - a₂ - a₃) 0!
        push Not at hI2a
        let β₃ : ℝ := min (b₀ + b₁ - a₂) a₃
        let extra : ℝ := max (b₀ + b₁ - a₂ - a₃) 0
        have hβ₃_nn : 0 ≤ β₃ := le_min (by linarith) ha3
        have hβ₃_le : β₃ ≤ a₃ := min_le_right _ _
        have hextra_nn : 0 ≤ extra := le_max_right _ _
        have hsum_β : β₃ + extra = b₀ + b₁ - a₂ := by
          dsimp only [β₃, extra]; rcases le_total (b₀ + b₁ - a₂) a₃ with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]; ring
          · rw [min_eq_right h, max_eq_left (by linarith)]; ring
        let aW : Fin 4 → ℝ := ![0, β₃, 0, -a₃]
        let aV : Fin 4 → ℝ := ![b₀, a₂ - b₀, -a₂, 0]
        have hsup_le : kSourceSupport P w' ≤ extra * sourceHY P 0 + nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst := by
          rw [hPdeg_sup]
          refine kSourceSupport_le_of_tuple_le Pdeg w' _ fun {n K} hn hK f => ?_
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          obtain ⟨h1, h2, h3, _, _, h6, _, _, h9⟩ := partiallyDegraded_block_history_bounds P D23 hdeg f
          let Pn := prodDist Pdeg n
          let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
          let W_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
            (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
          let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
            (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 0), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 1),
             InfoTheory.Bridge.suffixVec i (fun r => (z r).2 2))
          have hdot : dot w' (kSourceTuple Pdeg n K f) =
              (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
               b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
               a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
               a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
            rw [dot_kSourceTuple_four]
            change (b₀ * _ + b₁ * _ + -a₂ * _ + -a₃ * _) / n = _
            ring
          rw [hdot, div_le_iff₀ hn_pos]
          have hcomb : b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) +
              b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
              a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
              a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
              extra * ((n : ℝ) * sourceHY P 0) +
              ∑ i : Fin n, ((β₃ * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) +
                (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) +
                 (a₂ - b₀) * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                 a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))))) := by
            have ha := mul_le_mul_of_nonneg_left h3 hb0
            have hb : (a₂ - b₀) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
                condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z)))) =
                (a₂ - b₀) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) := congrArg _ h2
            have hc : β₃ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
                condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) =
                β₃ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) := congrArg _ h1
            have hd := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ a₃ - β₃)
            have he := mul_le_mul_of_nonneg_left h9 hextra_nn
            have hsum_rew : ∑ i : Fin n, ((β₃ * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) +
                (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) +
                 (a₂ - b₀) * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                 a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))))) =
                b₀ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) +
                (a₂ - b₀) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) +
                β₃ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
                  condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) -
                (a₃ - β₃) * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z))) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            have hweighted := congrArg (fun x : ℝ => x *
              condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) hsum_β
            linarith only [ha, hb, hc, hd, he, hsum_rew, hweighted]
          refine hcomb.trans ?_
          have hsum_le : ∑ i : Fin n, ((β₃ * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) +
              (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) +
               (a₂ - b₀) * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
               a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))))) ≤
              nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst * n := by
            calc _ ≤ ∑ _i : Fin n, nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst :=
                  Finset.sum_le_sum fun i _ => by
                    obtain ⟨hx, hmv, _⟩ := hmark_coord f i
                    have hne := condEntropy_pair_le_nestedEnv P Pn (fun z => (z i).1) (fun j z => (z i).2 j)
                      (W_i i) (V_i i) hx hmv (fun v => (v.1, v.2.1, v.2.2.2)) (fun _ => rfl) aW aV
                    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hne
                    change (0 * _ + (β₃ * _ + 0 * _ + (-a₃) * _)) +
                      (b₀ * _ + ((a₂ - b₀) * _ + (-a₂) * _ + 0 * _)) ≤ _ at hne
                    linarith only [hne]
              _ = nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst * n := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          linarith
        -- Achievability in RmBounded P 2 ((|X| + 1)^2)!
        obtain ⟨μ, q, ν, r, havg1, havg2, hval, _, _, _⟩ := nestedEnv_linear_attained P aW aV P.fst
        obtain ⟨C, hcardC0, hcardC1, hHX1, hHX2, hHY1, hHY2⟩ :=
          mixture_to_NestedChain2 P μ q ν r havg1 havg2
        have hcardC (s : Fin 2) : Fintype.card (C.U s) ≤ (Fintype.card X + 1) ^ 2 := by
          fin_cases s
          · change Fintype.card (C.U 0) ≤ _
            simpa only [hcardC0, Fintype.card_fin] using hN_le
          · change Fintype.card (C.U 1) ≤ _
            simp only [hcardC1, Fintype.card_fin, pow_two, le_refl]
        let HU1 := condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t)))
        let HV1 := condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 2 t)))
        let HXV := condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t)))
        let HXU := condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t)))
        -- Set c₁ = if extra > 0 then I(Y_1; W*) else 0, c₂ = c₁ + I(Y_1; V*|W*), c₃ = H(X|V*) + c₂!
        let c1 : ℝ := if extra = 0 then 0 else sourceHY P 0 - HU1
        have hc1_nn : 0 ≤ c1 := by
          dsimp only [c1]; split_ifs
          · exact le_rfl
          · have hpf : pushforward P.fst (sourceChannel P 0) = P.map (fun t => t.2 0) := by
              have h := congrArg ProbDist.snd (sourceChannel_joint P 0)
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
            have hc := mixture_channel_entropy_gain_nonneg μ q P.fst havg1 (sourceChannel P 0)
            rw [hpf] at hc
            dsimp only [HU1]
            rw [hHY1 0]
            exact hc
        have hc1_le : c1 ≤ C.stageStepInfo 0 := by
          dsimp only [c1]; split_ifs
          · exact InfoTheory.Bridge.condMutualInfo_nonneg _
          · have hstep0 : C.stageStepInfo 0 = shannonEntropy P.fst - HXU := by
              unfold NestedChain.stageStepInfo; rw [condMutualInfo_eq_condEntropy_sub']; simp_rw [InfoTheory.Bridge.map_comp_eq]
              have h0 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) = shannonEntropy P.fst := by
                let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
                have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) (Equiv.refl _) e0
                rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
                rw [← h]; congr 1; trans (C.joint.map Prod.snd).map Prod.fst
                · rw [InfoTheory.Bridge.map_comp_eq]; rfl
                · rw [C.margXY, ← fst_eq_map]
              have h1 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) = HXU := by
                let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
                have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t))))
                  (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) e0).trans (Equiv.prodPUnit _))
                rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
              change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) -
                condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) = _
              rw [h0, h1]
            rw [hstep0]; dsimp only [HU1, HXU]; rw [hHY1 0, hHX1]
            have hp := pushforward_info_le_input μ q P.fst havg1 (sourceChannel P 0)
            have hpf : pushforward P.fst (sourceChannel P 0) = P.map (fun t => t.2 0) := by
              have h := congrArg ProbDist.snd (sourceChannel_joint P 0)
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
            rw [hpf] at hp; exact hp
        have hI1_nn : 0 ≤ HU1 - HV1 := by
          dsimp only [HU1, HV1]; rw [hHY1 0, hHY2 0]
          apply sub_nonneg.mpr
          refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg u)
          exact sub_nonneg.mp (mixture_channel_entropy_gain_nonneg
            (ν u) (r u) (q u) (havg2 u) (sourceChannel P 0))
        have hI1_le_step1 : HU1 - HV1 ≤ C.stageStepInfo 1 := by
          have hstep1_ge : HXU - HXV ≤ C.stageStepInfo 1 := by
            unfold NestedChain.stageStepInfo; rw [condMutualInfo_eq_condEntropy_sub']; simp_rw [InfoTheory.Bridge.map_comp_eq]
            have hle := InfoTheory.Bridge.condEntropy_le_map_right
              (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) Prod.fst
            rw [InfoTheory.Bridge.map_comp_eq] at hle
            change condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) ≤ HXV at hle
            change HXU - HXV ≤ HXU - condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t))))
            exact sub_le_sub_left hle HXU
          have hdpi : HU1 - HV1 ≤ HXU - HXV := by
            dsimp only [HU1, HV1, HXU, HXV]; rw [hHY1 0, hHY2 0, hHX1, hHX2]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun u _ => ?_
            simp_rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (pushforward_info_le_input (ν u) (r u) (q u) (havg2 u) (sourceChannel P 0)) (μ.nonneg u)
          linarith
        have hstep2 : C.stageStepInfo 2 = HXV := by
          unfold NestedChain.stageStepInfo; rw [condMutualInfo_eq_condEntropy_sub']; simp_rw [InfoTheory.Bridge.map_comp_eq]
          have h0 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t)))) = 0 := by
            let eX : C.stageType 3 ≃ X := Equiv.cast (by unfold NestedChain.stageType; rfl)
            let M := C.joint.map (fun t => (C.stageVal 3 t, C.stageVal 2 t))
            have hmap : M.map (fun t => (eX t.1, t)) =
                C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t))) := by
              dsimp only [M]
              rw [InfoTheory.Bridge.map_comp_eq]
              rfl
            rw [← hmap]
            exact condEntropy_eq_zero_of_det M (fun t => eX t.1)
          change HXV - condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t)))) = HXV
          rw [h0, sub_zero]
        let c : Fin 4 → ℝ := ![0, c1, c1 + (HU1 - HV1), HXV + c1 + (HU1 - HV1)]
        have hfeas : C.FeasibleCosts c := by
          refine ⟨rfl, fun s => ?_⟩
          fin_cases s
          · change 0 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ C.stageStepInfo 0
            simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, sub_zero]
            exact ⟨hc1_nn, hc1_le⟩
          · change 0 ≤ c 2 - c 1 ∧ c 2 - c 1 ≤ C.stageStepInfo 1
            simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
            exact ⟨by linarith, by linarith⟩
          · change 0 ≤ c 3 - c 2 ∧ c 3 - c 2 ≤ C.stageStepInfo 2
            rw [hstep2]; simp only [c, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
            exact ⟨by linarith [condEntropy_nonneg (C.joint.map (fun t => (t.2.1, C.stageVal 2 t)))], by linarith⟩
        have hv_mem : C.tuple c ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2) := ⟨C, c, hcardC, hfeas, rfl⟩
        have hv_R : C.tuple c ∈ kSourceRegion P := Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, rfl⟩
        have hscore : extra * sourceHY P 0 + nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst ≤ dot w' (C.tuple c) := by
          have hv0 : C.tuple c 0 = HXV + c1 + (HU1 - HV1) := rfl
          have hv2 : C.tuple c 2 ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 2 t))) + c1 + (HU1 - HV1) := by
            change Finset.univ.inf' Finset.univ_nonempty
              (fun s : Fin 4 => condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + c s) ≤ _
            refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))).trans ?_
            change _ + (c1 + (HU1 - HV1)) ≤ _
            linarith only
          have hv3 : C.tuple c 3 ≤ condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal 1 t))) + c1 := by
            change Finset.univ.inf' Finset.univ_nonempty
              (fun s : Fin 4 => condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + c s) ≤ _
            exact Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))
          have hv1 : HU1 + c1 ≤ C.tuple c 1 := by
            change HU1 + c1 ≤ Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
              condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + c s
            rw [Finset.le_inf'_iff]; intro s _; fin_cases s
            · change HU1 + c1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 0 t))) + c 0
              simp only [c, Matrix.cons_val_zero, add_zero]
              let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
              have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 0, C.stageVal 0 t))) (Equiv.refl _) e0
              rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
              rw [← h]
              have hY0 : shannonEntropy (C.joint.map (fun t => t.2.2 0)) = sourceHY P 0 := by
                unfold sourceHY; congr 1; trans (C.joint.map Prod.snd).map (fun t => t.2 0)
                · rw [InfoTheory.Bridge.map_comp_eq]; rfl
                · rw [C.margXY]
              change HU1 + c1 ≤ shannonEntropy (C.joint.map (fun t => t.2.2 0))
              rw [hY0]; dsimp only [c1]; split_ifs
              · have hle := condEntropy_le_shannonEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t)))
                have hfst : (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))).fst = C.joint.map (fun t => t.2.2 0) := by
                  rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
                rw [hfst, hY0] at hle; linarith
              · linarith
            · change HU1 + c1 ≤ HU1 + c 1; simp [c]
            · change HU1 + c1 ≤ HV1 + c 2; simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]; linarith
            · change HU1 + c1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 3 t))) + c 3
              simp only [c, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
              have hY1_X : condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 3 t))) = sourceHYGivenX P 0 := by
                let eX : C.stageType 3 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
                have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 0, C.stageVal 3 t))) (Equiv.refl _) eX
                rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
                have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 0, C.stageVal 3 t)) = P.map (fun t => (t.2 0, t.1)) := by
                  trans (C.joint.map Prod.snd).map (fun t => (t.2 0, t.1))
                  · rw [InfoTheory.Bridge.map_comp_eq]; congr 1
                  · rw [C.margXY]
                rw [hm]; rfl
              rw [hY1_X]
              -- HV1 ≤ sourceHYGivenX P 0 + HXV
              have hle_sub : HV1 ≤ sourceHYGivenX P 0 + HXV := by
                have hsub : ∀ p : ProbDist X, shannonEntropy (pushforward p (sourceChannel P 0)) ≤
                    (∑ x : X, p.pmf x * shannonEntropy (sourceChannel P 0 x)) + shannonEntropy p := fun p => by
                  have hfst : (jointOfChannel p (sourceChannel P 0)).fst = p := by
                    apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
                    rw [← Finset.mul_sum, (sourceChannel P 0 x').sum_one, mul_one]
                  have hJ := shannonEntropy_eq_add_kernel (jointOfChannel p (sourceChannel P 0)) (sourceChannel P 0) (fun x y => by rw [hfst]; rfl)
                  rw [hfst] at hJ
                  have hle_snd : shannonEntropy (pushforward p (sourceChannel P 0)) ≤ shannonEntropy (jointOfChannel p (sourceChannel P 0)) := by
                    unfold pushforward
                    rw [snd_eq_map]
                    exact InfoTheory.Bridge.shannonEntropy_map_le Prod.snd _
                  linarith
                dsimp only [HV1, HXV]; rw [hHY2 0, hHX2]
                have hsum1 :
                    (∑ u, μ.pmf u * ∑ v, (ν u).pmf v *
                      shannonEntropy (pushforward (r u v) (sourceChannel P 0))) ≤
                    ∑ u, μ.pmf u * ∑ v, (ν u).pmf v *
                      ((∑ x : X, (r u v).pmf x * shannonEntropy (sourceChannel P 0 x)) +
                        shannonEntropy (r u v)) :=
                  Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hsub (r u v)) ((ν u).nonneg v)) (μ.nonneg u)
                have hrew : ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * ((∑ x : X, (r u v).pmf x * shannonEntropy (sourceChannel P 0 x)) + shannonEntropy (r u v)) =
                    (∑ x : X, P.fst.pmf x * shannonEntropy (sourceChannel P 0 x)) + ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * shannonEntropy (r u v) := by
                  simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]; congr 1
                  have hpull : ∀ u, ∑ v, (ν u).pmf v * ∑ x : X, (r u v).pmf x * shannonEntropy (sourceChannel P 0 x) =
                      ∑ x : X, (q u).pmf x * shannonEntropy (sourceChannel P 0 x) := fun u => by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
                    rw [havg2 u x, Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
                  simp_rw [hpull, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
                  rw [havg1 x, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
                have hhy : ∑ x : X, P.fst.pmf x * shannonEntropy (sourceChannel P 0 x) = sourceHYGivenX P 0 := by
                  have hfst : (jointOfChannel P.fst (sourceChannel P 0)).fst = P.fst := by
                    apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
                    rw [← Finset.mul_sum, (sourceChannel P 0 x').sum_one, mul_one]
                  have hJ := shannonEntropy_eq_add_kernel (jointOfChannel P.fst (sourceChannel P 0)) (sourceChannel P 0) (fun x y => by rw [hfst]; rfl)
                  rw [hfst] at hJ
                  have hce0 : sourceHYGivenX P 0 = shannonEntropy (jointOfChannel P.fst (sourceChannel P 0)) - shannonEntropy P.fst := by
                    unfold sourceHYGivenX
                    have hsw : P.map (fun t => (t.2 0, t.1)) = (jointOfChannel P.fst (sourceChannel P 0)).map Prod.swap := by
                      rw [← sourceChannel_joint P 0, InfoTheory.Bridge.map_comp_eq]; rfl
                    rw [hsw]; unfold condEntropy
                    have h1 := InfoTheory.Bridge.shannonEntropy_map_injective (jointOfChannel P.fst (sourceChannel P 0)) (f := Prod.swap) (fun _ _ h => Prod.swap_injective h)
                    have hsnd : ((jointOfChannel P.fst (sourceChannel P 0)).map Prod.swap).snd = P.fst := by
                      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
                      exact (fst_eq_map _).symm.trans hfst
                    rw [h1, hsnd]
                  linarith
                linarith
              linarith
          -- Key algebraic identity: (b₀ + b₁ - a₂ - a₃) * c₁ = extra * (sourceHY P 0 - HU1) (both when extra = 0 and extra > 0)!
          have hc1_id : (b₀ + b₁ - a₂ - a₃) * c1 = extra * (sourceHY P 0 - HU1) := by
            dsimp only [c1]; split_ifs with h0
            · rw [h0]; ring
            · have hpos : 0 < extra := lt_of_le_of_ne hextra_nn (Ne.symm h0)
              have heq : extra = b₀ + b₁ - a₂ - a₃ := by
                dsimp only [extra] at hpos ⊢; rw [max_eq_left]; by_contra hc; push Not at hc; rw [max_eq_right hc.le] at hpos; linarith
              rw [heq]
          have hdot_ge : dot w' (C.tuple c) ≥ extra * sourceHY P 0 +
              (β₃ * HU1 - a₃ * condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal 1 t))) +
               (b₀ * HXV + (a₂ - b₀) * HV1 - a₂ * condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 2 t))))) := by
            rw [dot, Fin.sum_univ_four]
            change _ ≤ b₀ * C.tuple c 0 + b₁ * C.tuple c 1 +
              (-a₂) * C.tuple c 2 + (-a₃) * C.tuple c 3
            have h1 := mul_le_mul_of_nonneg_left hv1 hb1
            have h2 := mul_le_mul_of_nonneg_left hv2 ha2
            have h3 := mul_le_mul_of_nonneg_left hv3 ha3
            have h0 := congrArg (fun x : ℝ => b₀ * x) hv0
            have hweighted := congrArg (fun x : ℝ => x * HU1) hsum_β
            linarith only [h0, h1, h2, h3, hc1_id, hweighted]
          rw [← hval]
          refine le_trans (le_of_eq ?_) hdot_ge
          dsimp only [HU1, HV1, HXV]
          rw [hHY1 0, hHY1 2, hHX2, hHY2 0, hHY2 1]
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [linearEntropyObj_average, linearEntropyObj_nested_average,
            Fin.sum_univ_three, Fin.sum_univ_three]
          change _ + (((0 : ℝ) * _ + (β₃ * _ + 0 * _ + (-a₃) * _)) +
            (b₀ * _ + ((a₂ - b₀) * _ + (-a₂) * _ + 0 * _))) = _
          ring
        have hle := dot_le_kSourceSupport P w' hv_R
        refine ⟨?_, (C.tuple c), hv_mem, le_antisymm hle (hsup_le.trans hscore)⟩
        simpa [classIEnvelopeNonneg, not_le.mpr hbig, not_le.mpr hI1, not_le.mpr hI2a, w', aW, aV, β₃, extra] using le_antisymm hsup_le (hscore.trans hle)
  unfold classIEnvelope
  by_cases hw0 : 0 ≤ w 0
  · have hweq : w = ![w 0, w 1, -(-w 2), -(-w 3)] := by funext i; fin_cases i <;> simp
    rw [if_pos hw0]
    obtain ⟨hFormula, hAttained⟩ := hnonneg (w 0) (w 1) (-w 2) (-w 3) hw0 hw1 (by linarith) (by linarith)
    rw [← hweq] at hFormula hAttained
    exact ⟨hFormula, hAttained⟩
  · rw [if_neg hw0]
    push Not at hw0
    set a₀ := -w 0
    have ha0 : 0 < a₀ := by linarith
    let w_out : Fin 3 → ℝ := fun j => w j.succ
    have hweq : w = Fin.cases (-a₀) w_out := by
      funext i; refine Fin.cases (by dsimp [a₀]; ring) (fun j => rfl) i
    by_cases h1 : w 1 ≤ a₀
    · rw [if_pos h1]
      have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j ≤ a₀ := by
        have hsub : Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          fin_cases j
          · simp
          · change 0 < w 2 at hj
            exact (not_lt_of_ge hw2 hj).elim
          · change 0 < w 3 at hj
            exact (not_lt_of_ge hw3 hj).elim
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j
            ≤ ∑ j ∈ ({0} : Finset (Fin 3)), w_out j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
                have : j = 0 := Finset.mem_singleton.mp ‹_›; subst this; exact hw1
          _ = w 1 := by simp [w_out]
          _ ≤ a₀ := h1
      have hsup := kSourceSupport_neg_w0_large_a0 P ha0 w_out hge
      refine ⟨?_, Fin.cases 0 (fun j => sourceHYGivenX P j),
        RmBounded_mono_stages P (by omega) hB1 (zero_encoder_mem_RmBounded P _), ?_⟩
      · rw [hweq]
        exact hsup
      · rw [hweq, hsup]
        unfold dot
        rw [Fin.sum_univ_succ]
        simp
    · rw [if_neg h1]
      push Not at h1
      obtain ⟨hFormula, vStar, hvStar_mem, hvStar_att⟩ :=
        hnonneg 0 (w 1 - a₀) (-w 2) (-w 3) le_rfl (by linarith) (by linarith) (by linarith)
      have hweq0 : Fin.cases 0 (w_out - Pi.single 0 a₀) = ![0, w 1 - a₀, -(-w 2), -(-w 3)] := by
        funext i
        refine Fin.cases (by simp) (fun j => ?_) i
        fin_cases j
        · change w_out 0 - ((Pi.single (0 : Fin 3) a₀ : Fin 3 → ℝ) 0) = w 1 - a₀
          simp [w_out, Pi.single_apply]
        · change w_out 1 - ((Pi.single (0 : Fin 3) a₀ : Fin 3 → ℝ) 1) = -(-w 2)
          simp [w_out, Pi.single_apply]
        · change w_out 2 - ((Pi.single (0 : Fin 3) a₀ : Fin 3 → ℝ) 2) = -(-w 3)
          simp [w_out, Pi.single_apply]
      rw [← hweq0] at hFormula hvStar_att
      have hj : 0 < w_out 0 := by dsimp [w_out]; linarith
      have hdom : ∀ v ∈ kSourceRegion P, ∀ j : Fin 3, 0 < w_out j →
          v j.succ - sourceHYGivenX P j ≤ v (0 : Fin 3).succ - sourceHYGivenX P 0 := by
        intro v _ j hj'
        have hj0 : j = 0 := by
          fin_cases j
          · rfl
          · change 0 < w 2 at hj'
            exact (not_lt_of_ge hw2 hj').elim
          · change 0 < w 3 at hj'
            exact (not_lt_of_ge hw3 hj').elim
        subst hj0
        exact le_rfl
      refine ⟨?_, ?_⟩
      · rw [hweq, kSourceSupport_neg_w0_dominating P ha0 w_out 0 hj hdom, hFormula]
        rfl
      · rw [hweq]
        exact RmBounded_neg_w0_dominating P ha0 w_out 0 hj hdom hvStar_mem hvStar_att

/-- **Theorem 5(b), Class I (`w₁ ≥ 0, w₂ ≤ 0, w₃ ≤ 0`, arbitrary `w₀`)**:
    Under physical degradedness `sourceChannel P 2 = compChannel (sourceChannel P 1) D23`,
    `kSourceSupport P w` is attained in `RmBounded P 2 ((|X| + 1)^2)`. -/
theorem partially_degraded_classI {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D23 : Channel (Y 1) (Y 2))
    (hdeg : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ) (hw1 : 0 ≤ w 1) (hw2 : w 2 ≤ 0) (hw3 : w 3 ≤ 0) :
    ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w := by
  exact (partially_degraded_classI_envelope P D23 hdeg w hw1 hw2 hw3).2

/-! ### 5. Theorem 5(b), Class II' (`w₁ ≤ 0, w₂ ≥ 0, w₃ ≥ 0`, physical `X - Y₂ - Y₃`) -/

/-- The explicit Class II' envelope for nonnegative input weight. -/
noncomputable def classIIPrimeEnvelopeNonneg {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (b₀ a₁ b₂ b₃ : ℝ) : ℝ := by
  classical
  let w : Fin 4 → ℝ := ![b₀, -a₁, b₂, b₃]
  exact if a₁ ≤ b₀ then b₀ * sourceHX P + ∑ j : Fin 3, w j.succ * sourceHY P j
    else if a₁ ≤ b₀ + b₂ then
      (b₂ + b₀ - a₁) * sourceHY P 1 + b₃ * sourceHY P 2 +
        concaveEnvelope (linearEntropyObj P ![b₀, -a₁, a₁ - b₀, 0]) P.fst
    else
      let β₃ := min (a₁ - b₀ - b₂) b₃
      let extra₃ := max (b₃ - (a₁ - b₀ - b₂)) 0
      extra₃ * sourceHY P 2 + concaveEnvelope (linearEntropyObj P ![b₀, -a₁, b₂, β₃]) P.fst

/-- The Class II' envelope on the weight ranges solved by the degraded comparison. -/
noncomputable def classIIPrimeEnvelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℝ) : ℝ := by
  classical
  exact if 0 ≤ w 0 then classIIPrimeEnvelopeNonneg P (w 0) (-w 1) (w 2) (w 3)
    else
      let a₀ := -w 0
      if a₀ ≤ w 2 then a₀ * sourceHYGivenX P 1 + classIIPrimeEnvelopeNonneg P 0 (-w 1) (w 2 - a₀) (w 3)
      else ∑ j : Fin 3, w j.succ * sourceHYGivenX P j

set_option maxHeartbeats 3600000 in
theorem partially_degraded_classII_prime_envelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D23 : Channel (Y 1) (Y 2))
    (hdeg : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ) (hw1 : w 1 ≤ 0) (hw2 : 0 ≤ w 2) (hw3 : 0 ≤ w 3)
    (hw0_side : -w 2 ≤ w 0 ∨ w 0 ≤ -(w 2 + w 3)) :
    kSourceSupport P w = classIIPrimeEnvelope P w ∧
      ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
  classical
  have hln23 : LessNoisy (sourceChannel P 1) (sourceChannel P 2) :=
    degraded_eq_implies_lessNoisy (sourceChannel P 1) (sourceChannel P 2) D23 hdeg
  let Pdeg := partiallyDegradedCoupling P D23
  have hPdeg_fst : Pdeg.fst = P.fst := partiallyDegradedCoupling_fst P D23
  have hPdeg_marg : ∀ j, Pdeg.map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) :=
    partiallyDegradedCoupling_marg P D23 hdeg
  have hPdeg_sup : ∀ w', kSourceSupport P w' = kSourceSupport Pdeg w' :=
    fun w' => (kSourceSupport_partiallyDegradedCoupling P D23 hdeg w').symm
  -- Core w 0 ≥ 0 theorem
  have hnonneg : ∀ (b₀ a₁ b₂ b₃ : ℝ), 0 ≤ b₀ → 0 ≤ a₁ → 0 ≤ b₂ → 0 ≤ b₃ →
      let w : Fin 4 → ℝ := ![b₀, -a₁, b₂, b₃]
      kSourceSupport P w = classIIPrimeEnvelopeNonneg P b₀ a₁ b₂ b₃ ∧
        ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
    intro b₀ a₁ b₂ b₃ hb0 ha1 hb2 hb3
    let w' : Fin 4 → ℝ := ![b₀, -a₁, b₂, b₃]
    by_cases hbig : a₁ ≤ b₀
    · -- b₀ ≥ a₁: const encoder attains s_P(w')!
      have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => w' j.succ < 0), |w' j.succ| ≤ w' 0 := by
        have hsub : Finset.univ.filter (fun j : Fin 3 => w' j.succ < 0) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          fin_cases j
          · simp
          · change b₂ < 0 at hj
            exact (not_lt_of_ge hb2 hj).elim
          · change b₃ < 0 at hj
            exact (not_lt_of_ge hb3 hj).elim
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => w' j.succ < 0), |w' j.succ|
            ≤ ∑ j ∈ ({0} : Finset (Fin 3)), |w' j.succ| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
          _ = |-a₁| := by simp [w']
          _ = a₁ := by rw [abs_neg, abs_of_nonneg ha1]
          _ ≤ b₀ := hbig
      have hsup := kSourceSupport_large_pos_w0 P w' hge
      refine ⟨?_, Fin.cases (shannonEntropy P.fst) (fun j => sourceHY P j),
        RmBounded_mono_stages P (by omega) (by omega) (const_encoder_mem_RmBounded P _), ?_⟩
      · simpa [classIIPrimeEnvelopeNonneg, hbig, w'] using hsup
      · rw [hsup]
        rw [dot, Fin.sum_univ_succ]
        rfl
    push Not at hbig -- b₀ < a₁
    -- Multi-letter converse for any encoder f under Pdeg:
    -- W_i = (F, Y_{3,<i}, Y_{1,>i}), V_i = (F, Y_{2,<i}, Y_{3,<i}, Y_{1,>i})
    by_cases hsub1 : a₁ ≤ b₀ + b₂
    · -- Subcase II'.1 (b₀ < a₁ ≤ b₀ + b₂): single-stage binned RmBounded P 1 with c_V = I(Y_2; V*)!
      let aV : Fin 4 → ℝ := ![b₀, -a₁, a₁ - b₀, 0]
      have hsup_le : kSourceSupport P w' ≤ (b₂ + b₀ - a₁) * sourceHY P 1 + b₃ * sourceHY P 2 +
          concaveEnvelope (linearEntropyObj P aV) P.fst := by
        rw [← kSourceSupport_condIndepCoupling P w']
        let Pci := condIndepCoupling P
        have hPci_fst := condIndepCoupling_fst P
        have hPci_marg := condIndepCoupling_marg P
        refine kSourceSupport_le_of_tuple_le Pci w' _ fun {n K} hn hK f => ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        let Pn := prodDist Pci n
        let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
        let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 0))
        have hcoord_X : ∀ i : Fin n, Pn.map (fun z => (z i).1) = P.fst := fun i => by
          have := congrArg (fun d => d.map Prod.fst) (prodDist_eval Pci n i)
          rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, hPci_fst] at this; exact this
        have hcoord_Y : ∀ (j : Fin 3) (i : Fin n), Pn.map (fun z => (z i).2 j) = P.map (fun t => t.2 j) := fun j i => by
          have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin 3, Y l) => t.2 j)) (prodDist_eval Pci n i)
          rw [InfoTheory.Bridge.map_comp_eq] at this
          have h2 := congrArg (fun d => d.map Prod.snd) (hPci_marg j)
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h2
          exact this.trans h2
        have hmark_V : ∀ (i : Fin n) (j : Fin 3) v x y,
            (Pn.map (fun z => (V_i i z, (z i).1, (z i).2 j))).pmf (v, x, y) =
            (Pn.map (fun z => (V_i i z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := by
          intro i j v x y
          refine (prodDist_otherCoords_markov Pci i (V_i i) (fun z₁ z₂ hx hy => by
            dsimp only [V_i, F, InfoTheory.Bridge.prefixVec, InfoTheory.Bridge.suffixVec]
            refine Prod.ext (congrArg f (funext hx)) (Prod.ext (funext fun r => ?_) (funext fun r => ?_))
            · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 1
            · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 0) j v x y).trans ?_
          by_cases hx0 : 0 < P.fst.pmf x
          · congr 1
            have h1 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint Pci j)
            have h2 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
            rw [hPci_marg j] at h1; rw [h1] at h2
            dsimp only [jointOfChannel] at h2; rw [hPci_fst] at h2
            exact mul_left_cancel₀ hx0.ne' h2
          · have hpx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx0) (P.fst.nonneg x)
            have hle : (Pn.map (fun z => (V_i i z, (z i).1))).pmf (v, x) ≤ P.fst.pmf x := by
              rw [← hcoord_X i]; have h2 : (Pn.map (fun z => (V_i i z, (z i).1))).snd = Pn.map (fun z => (z i).1) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [← h2]; exact Finset.single_le_sum (fun v' _ => ProbDist.nonneg _ (v', x)) (Finset.mem_univ v)
            have hvx0 : (Pn.map (fun z => (V_i i z, (z i).1))).pmf (v, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
            rw [hvx0, zero_mul, zero_mul]
        have hY_le : ∀ j : Fin 3, condEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z))) ≤ (n : ℝ) * sourceHY P j := fun j => by
          have hle := condEntropy_le_shannonEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z)))
          have hfst : (Pn.map (fun z => (fun i => (z i).2 j, F z))).fst = prodDist (P.map (fun t => t.2 j)) n := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            have := (prodDist_map Pci (fun t => t.2 j) n).symm
            have h2 := congrArg (fun d => d.map Prod.snd) (hPci_marg j)
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h2
            change Pci.map (fun t => t.2 j) = P.map (fun t => t.2 j) at h2
            rw [h2] at this
            exact this.symm
          rw [hfst, shannonEntropy_prodDist] at hle; exact hle
        have hcsi : condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) =
            ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := by
          exact condEntropy_diff_csiszar_prodDist Pci F (fun t => t.2 1) (fun t => t.2 0)
        have hdpi : condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) ≤
            ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := by
          refine degraded_diff_le_ext Pn (P.map (fun t => (t.1, t.2 0)))
            F (fun z i => (z i).1) (fun z i => (z i).2 0) ?_
            (fun i => Fin i.1 → Y 1) _ (fun i z => InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1)) V_i
            (fun i => prodDist_condIndep_prefix_indep P f 1 0 (by decide) i)
            (fun i => ⟨fun p => (p.2.2.2, p.1, InfoTheory.Bridge.suffixVec i p.2.2.1), fun _ => rfl⟩) ?_
          · have hdrop : condEntropy (Pn.map (fun z => (fun r => (z r).2 0, (fun r => (z r).1, F z)))) =
                condEntropy (Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1))) := by
              apply le_antisymm
              · have := InfoTheory.Bridge.condEntropy_le_map_right (Pn.map (fun z => (fun r => (z r).2 0, (fun r => (z r).1, F z)))) Prod.fst
                rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
              · have := InfoTheory.Bridge.condEntropy_le_map_right (Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1))) (fun xs => (xs, f xs))
                rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
            rw [hdrop]
            have hP0 : Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1)) =
                (prodDist (P.map (fun t => (t.2 0, t.1))) n).map (fun w => (fun r => (w r).1, fun r => (w r).2)) := by
              have h1 := (prodDist_map Pci (fun t => (t.2 0, t.1)) n).symm
              have h2 : Pci.map (fun t => (t.2 0, t.1)) = P.map (fun t => (t.2 0, t.1)) := by
                have := congrArg (fun d => d.map Prod.swap) (hPci_marg 0)
                rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at this; exact this
              rw [h2] at h1; rw [h1, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hP0, condEntropy_prodDist_pair]
            have hsw : (P.map (fun t => (t.1, t.2 0))).map Prod.swap = P.map (fun t => (t.2 0, t.1)) := by
              rw [InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hsw]
          · intro i
            have hfac : ∀ y1 v x, (Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))).pmf (y1, v, x) =
                ((Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))).map (fun t => (t.2.1, t.2.2))).pmf (v, x) *
                (sourceChannel P 0 x).pmf y1 := fun y1 v x => by
              rw [InfoTheory.Bridge.map_comp_eq]
              have h1 : (Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))).pmf (y1, v, x) =
                  (Pn.map (fun z => (V_i i z, (z i).1, (z i).2 0))).pmf (v, x, y1) := by
                dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun z _ => ?_
                by_cases h : ((z i).2 0, V_i i z, (z i).1) = (y1, v, x)
                · have h' : (V_i i z, (z i).1, (z i).2 0) = (v, x, y1) :=
                    Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj h).1)
                  rw [if_pos h, if_pos h']
                · have h' : (V_i i z, (z i).1, (z i).2 0) ≠ (v, x, y1) := fun hc => h
                    (Prod.ext (Prod.mk.inj (Prod.mk.inj hc).2).2 (Prod.ext (Prod.mk.inj hc).1 (Prod.mk.inj (Prod.mk.inj hc).2).1))
                  rw [if_neg h, if_neg h']
              rw [h1]; exact hmark_V i 0 v x y1
            have hce := condEntropy_eq_channel_of_factor (Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))) (sourceChannel P 0) hfac
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hce
            change condEntropy (Pn.map (fun z => ((z i).2 0, ((z i).1, V_i i z)))) =
              ∑ x : X, (Pn.map (fun z => (z i).1)).pmf x * shannonEntropy (sourceChannel P 0 x) at hce
            rw [hce, hcoord_X i]
            have hfst : (jointOfChannel P.fst (sourceChannel P 0)).fst = P.fst := by
              apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
              rw [← Finset.mul_sum, (sourceChannel P 0 x').sum_one, mul_one]
            have hJ := shannonEntropy_eq_add_kernel (jointOfChannel P.fst (sourceChannel P 0)) (sourceChannel P 0) (fun x y => by rw [hfst]; rfl)
            rw [hfst] at hJ
            have hce0 : condEntropy ((P.map (fun t => (t.1, t.2 0))).map Prod.swap) =
                shannonEntropy (jointOfChannel P.fst (sourceChannel P 0)) - shannonEntropy P.fst := by
              rw [sourceChannel_joint P 0]; unfold condEntropy
              have hsw := InfoTheory.Bridge.shannonEntropy_map_injective (jointOfChannel P.fst (sourceChannel P 0)) (f := Prod.swap) (fun _ _ h => Prod.swap_injective h)
              have hsnd : ((jointOfChannel P.fst (sourceChannel P 0)).map Prod.swap).snd = P.fst := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
                exact (fst_eq_map _).symm.trans hfst
              rw [hsw, hsnd]
            linarith
        have hdot : dot w' (kSourceTuple Pci n K f) =
            (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
             a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
             b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) +
             b₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
          rw [dot_kSourceTuple_four]
          change (b₀ * _ + -a₁ * _ + b₂ * _ + b₃ * _) / n = _
          ring
        rw [hdot, div_le_iff₀ hn_pos]
        have ha := mul_le_mul_of_nonneg_left hdpi hb0
        have hb : (a₁ - b₀) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) =
            (a₁ - b₀) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := congrArg _ hcsi
        have hc := mul_le_mul_of_nonneg_left (hY_le 1) (by linarith : 0 ≤ b₂ + b₀ - a₁)
        have hd := mul_le_mul_of_nonneg_left (hY_le 2) hb3
        have hsum_le : ∑ i : Fin n, (b₀ * (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) +
            (a₁ - b₀) * (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))))) ≤
            concaveEnvelope (linearEntropyObj P aV) P.fst * n := by
          calc _ ≤ ∑ _i : Fin n, concaveEnvelope (linearEntropyObj P aV) P.fst := Finset.sum_le_sum fun i _ => by
                have hce := condEntropy_single_le_concaveEnvelope P Pn (fun z => (z i).1) (fun j z => (z i).2 j) (V_i i) (hcoord_X i) (hmark_V i) aV
                rw [Fin.sum_univ_three] at hce
                change b₀ * _ + ((-a₁) * _ + (a₁ - b₀) * _ + 0 * _) ≤ _ at hce
                linarith only [hce]
            _ = concaveEnvelope (linearEntropyObj P aV) P.fst * n := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hsum_rew : ∑ i : Fin n, (b₀ * (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) +
            (a₁ - b₀) * (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))))) =
            b₀ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) +
            (a₁ - b₀) * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        linarith
      -- Attained in RmBounded P 1 (|X| + 1) by singleStage_binned_RmBounded1 at j₀ = 1!
      obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P aV P.fst
      obtain ⟨v, hv1, hv0, hv_le, hv_ge, _⟩ := singleStage_binned_RmBounded1 P μ q havg 1
      have hv_R : v ∈ kSourceRegion P := by rcases hv1 with ⟨C, c, _, hfeas, rfl⟩; exact Rm_subset_kSourceRegion P 1 ⟨C, c, hfeas, rfl⟩
      have hI3_le_I2 : sourceHY P 2 - (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2))) ≤
          sourceHY P 1 - (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) := by
        have h := pushforward_info_le_of_lessNoisy (sourceChannel P 1) (sourceChannel P 2) hln23 μ q P.fst havg
        have hpf1 : pushforward P.fst (sourceChannel P 1) = P.map (fun t => t.2 1) := by
          have := congrArg ProbDist.snd (sourceChannel_joint P 1); rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        have hpf2 : pushforward P.fst (sourceChannel P 2) = P.map (fun t => t.2 2) := by
          have := congrArg ProbDist.snd (sourceChannel_joint P 2); rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        rw [hpf1, hpf2] at h; exact h
      have hscore : (b₂ + b₀ - a₁) * sourceHY P 1 + b₃ * sourceHY P 2 + concaveEnvelope (linearEntropyObj P aV) P.fst ≤ dot w' v := by
        rw [← hval]
        have hdot_ge : dot w' v ≥ (b₂ + b₀ - a₁) * sourceHY P 1 + b₃ * sourceHY P 2 +
            (b₀ * (∑ u, μ.pmf u * shannonEntropy (q u)) -
             a₁ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 0))) +
             (a₁ - b₀) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1)))) := by
          rw [dot, Fin.sum_univ_four]
          change _ ≤ b₀ * v 0 + (-a₁) * v 1 + b₂ * v 2 + b₃ * v 3
          have h1 := mul_le_mul_of_nonneg_left (hv_le 0) ha1
          have h2 := mul_le_mul_of_nonneg_left (hv_ge 1 le_rfl) hb2
          have h3 := mul_le_mul_of_nonneg_left (hv_ge 2 hI3_le_I2) hb3
          have h0 := congrArg (fun t : ℝ => b₀ * t) hv0
          change a₁ * v 1 ≤ _ at h1
          change _ ≤ b₂ * v 2 at h2
          change _ ≤ b₃ * v 3 at h3
          dsimp only at h0 h1 h2 h3
          linarith only [h0, h1, h2, h3]
        refine le_trans (le_of_eq ?_) hdot_ge
        rw [linearEntropyObj_average, Fin.sum_univ_three]
        change (b₂ + b₀ - a₁) * sourceHY P 1 + b₃ * sourceHY P 2 +
          (b₀ * (∑ u, μ.pmf u * shannonEntropy (q u)) +
            ((-a₁) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 0))) +
              (a₁ - b₀) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) +
              0 * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2))))) = _
        ring
      have hle := dot_le_kSourceSupport P w' hv_R
      refine ⟨?_, v, hv1, le_antisymm hle (hsup_le.trans hscore)⟩
      simpa [classIIPrimeEnvelopeNonneg, not_le.mpr hbig, hsub1, w', aV] using le_antisymm hsup_le (hscore.trans hle)
    · -- Subcase II'.2 & II'.3 (a₁ > b₀ + b₂): nestedEnv collapses to single-auxiliary concaveEnvelope!
      push Not at hsub1
      let β₃ : ℝ := min (a₁ - b₀ - b₂) b₃
      let extra3 : ℝ := max (b₃ - (a₁ - b₀ - b₂)) 0
      let rem1 : ℝ := max ((a₁ - b₀ - b₂) - b₃) 0
      have hβ₃_nn : 0 ≤ β₃ := le_min (by linarith) hb3
      have hextra3_nn : 0 ≤ extra3 := le_max_right _ _
      have hrem1_nn : 0 ≤ rem1 := le_max_right _ _
      have hβ₃_eq : β₃ + extra3 = b₃ := by
        dsimp only [β₃, extra3]; rcases le_total (a₁ - b₀ - b₂) b₃ with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      have hrem1_eq : β₃ + rem1 = a₁ - b₀ - b₂ := by
        dsimp only [β₃, rem1]; rcases le_total (a₁ - b₀ - b₂) b₃ with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      let aW : Fin 4 → ℝ := ![0, -(a₁ - b₀ - b₂), 0, β₃]
      let aV : Fin 4 → ℝ := ![b₀, -(b₀ + b₂), b₂, 0]
      let aSum : Fin 4 → ℝ := ![b₀, -a₁, b₂, β₃]
      -- Step A: Prove nestedEnv aW aV P.fst ≤ concaveEnvelope aSum P.fst!
      have hcollapse : nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst ≤
          concaveEnvelope (linearEntropyObj P aSum) P.fst := by
        by_cases hb02 : b₀ + b₂ = 0
        · have hb0z : b₀ = 0 := by linarith
          have hb2z : b₂ = 0 := by linarith
          have haV0 : ∀ p, linearEntropyObj P aV p = 0 := fun p => by
            unfold linearEntropyObj; rw [Fin.sum_univ_three]
            change b₀ * _ + ((-(b₀ + b₂)) * _ + b₂ * _ + 0 * _) = 0
            rw [hb0z, hb2z]
            ring
          have hconc0 : ∀ p, concaveEnvelope (linearEntropyObj P aV) p = 0 := fun p => by
            unfold concaveEnvelope
            have hset : { v : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
                (∀ x : X, p.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
                v = ∑ u : U, μ.pmf u * linearEntropyObj P aV (q u) } = {0} := by
              ext v; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
              constructor
              · rintro ⟨U, _, μ, q, _, rfl⟩; simp [haV0]
              · rintro rfl; exact ⟨Unit, inferInstance, pointMass (), fun _ => p, fun x => by simp [pointMass], by simp [haV0]⟩
            rw [hset, csSup_singleton]
          have haW_eq : aW = aSum := by
            funext i; fin_cases i <;> simp [aW, aSum, hb0z, hb2z]
          unfold nestedEnv; simp_rw [hconc0, add_zero, haW_eq]; exact le_rfl
        have hb02_pos : 0 < b₀ + b₂ := lt_of_le_of_ne (by linarith) (Ne.symm hb02)
        obtain ⟨μ, q, ν, r, havg1, havg2, hval, _, hcomp2, _⟩ := nestedEnv_linear_attained P aW aV P.fst
        rw [← hval]
        -- Show ∑ u, μ u * (f1(q u) - ∑ v, ν u v * f1(r u v)) ≤ 0!
        have hf1_le : ∑ u, μ.pmf u * linearEntropyObj P aW (q u) ≤
            ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * linearEntropyObj P aW (r u v) := by
          let IX := ∑ u, μ.pmf u * (shannonEntropy (q u) - ∑ v, (ν u).pmf v * shannonEntropy (r u v))
          let IY : Fin 3 → ℝ := fun j => ∑ u, μ.pmf u * (shannonEntropy (pushforward (q u) (sourceChannel P j)) -
              ∑ v, (ν u).pmf v * shannonEntropy (pushforward (r u v) (sourceChannel P j)))
          have hIY2_le_IX : IY 1 ≤ IX :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (pushforward_info_le_input (ν u) (r u) (q u) (havg2 u) (sourceChannel P 1)) (μ.nonneg u)
          have hIY3_le_IY2 : IY 2 ≤ IY 1 :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (pushforward_info_le_of_lessNoisy (sourceChannel P 1) (sourceChannel P 2) hln23 (ν u) (r u) (q u) (havg2 u)) (μ.nonneg u)
          have hIY_nn (j : Fin 3) : 0 ≤ IY j := Finset.sum_nonneg fun u _ =>
            mul_nonneg (μ.nonneg u)
              (mixture_channel_entropy_gain_nonneg (ν u) (r u) (q u) (havg2 u) (sourceChannel P j))
          have hcomp2' : b₀ * IX + b₂ * IY 1 ≤ (b₀ + b₂) * IY 0 := by
            have h := sub_nonpos.mpr hcomp2
            rw [linearEntropyObj_mixture_gap, dot, Fin.sum_univ_four] at h
            change b₀ * IX + (-(b₀ + b₂)) * IY 0 + b₂ * IY 1 + 0 * IY 2 ≤ 0 at h
            linarith only [h]
          have hIY2_le_IY0 : IY 1 ≤ IY 0 := by
            apply le_of_mul_le_mul_left ?_ hb02_pos
            have hscaled := mul_le_mul_of_nonneg_left hIY2_le_IX hb0
            linarith only [hscaled, hcomp2']
          have hIY3_le_IY0 := hIY3_le_IY2.trans hIY2_le_IY0
          have hβ_le : β₃ ≤ a₁ - b₀ - b₂ := min_le_left _ _
          have hscaled := mul_le_mul_of_nonneg_left hIY3_le_IY0 hβ₃_nn
          have hscaled' := mul_le_mul_of_nonneg_right hβ_le (hIY_nn 0)
          apply sub_nonpos.mp
          rw [linearEntropyObj_mixture_gap, dot, Fin.sum_univ_four]
          change 0 * IX + (-(a₁ - b₀ - b₂)) * IY 0 + 0 * IY 1 + β₃ * IY 2 ≤ 0
          linarith only [hscaled, hscaled']
        -- Combine into flattened mixture μflat on Fin N × Fin N!
        let μflat : ProbDist (Fin (Fintype.card X + 1) × Fin (Fintype.card X + 1)) :=
          { pmf := fun uv => μ.pmf uv.1 * (ν uv.1).pmf uv.2
            nonneg := fun uv => mul_nonneg (μ.nonneg _) ((ν _).nonneg _)
            sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (ν _).sum_one, mul_one]; exact μ.sum_one }
        have havg_flat : ∀ x : X, P.fst.pmf x = ∑ uv, μflat.pmf uv * (r uv.1 uv.2).pmf x := fun x => by
          rw [Fintype.sum_prod_type]; dsimp only [μflat]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← havg2 _ x]; exact havg1 x
        have hsum_eq : ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * linearEntropyObj P aW (r u v) +
            ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * linearEntropyObj P aV (r u v) =
            ∑ uv, μflat.pmf uv * linearEntropyObj P aSum (r uv.1 uv.2) := by
          rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hWeights : aW + aV = aSum := by
            funext i
            fin_cases i
            · change 0 + b₀ = b₀
              ring
            · change -(a₁ - b₀ - b₂) + -(b₀ + b₂) = -a₁
              ring
            · change 0 + b₂ = b₂
              ring
            · change β₃ + 0 = β₃
              ring
          rw [← mul_add, ← linearEntropyObj_weight_add, hWeights]
          dsimp only [μflat]
          ring
        obtain ⟨M, hM⟩ := linearEntropyObj_bddAbove P aSum
        have hle_env := sum_le_concaveEnvelope _ hM μflat (fun uv => r uv.1 uv.2) P.fst havg_flat
        have hsplit : ∑ u, μ.pmf u * (linearEntropyObj P aW (q u) + ∑ v, (ν u).pmf v * linearEntropyObj P aV (r u v)) =
            ∑ u, μ.pmf u * linearEntropyObj P aW (q u) + ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * linearEntropyObj P aV (r u v) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        linarith
      -- Step B: Multi-letter converse kSourceSupport P w' ≤ extra3 * H(Y_3) + nestedEnv aW aV P.fst!
      have hsup_le : kSourceSupport P w' ≤ extra3 * sourceHY P 2 + concaveEnvelope (linearEntropyObj P aSum) P.fst := by
        refine le_trans ?_ (add_le_add le_rfl hcollapse)
        rw [hPdeg_sup]
        refine kSourceSupport_le_of_tuple_le Pdeg w' _ fun {n K} hn hK f => ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        let Pn := prodDist Pdeg n
        let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
        let W_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 2), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 0))
        let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1), InfoTheory.Bridge.prefixVec i (fun r => (z r).2 2),
           InfoTheory.Bridge.suffixVec i (fun r => (z r).2 0))
        have hcoord_X : ∀ i : Fin n, Pn.map (fun z => (z i).1) = P.fst := fun i => by
          have := congrArg (fun d => d.map Prod.fst) (prodDist_eval Pdeg n i)
          rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, hPdeg_fst] at this; exact this
        have hcoord_Y : ∀ (j : Fin 3) (i : Fin n), Pn.map (fun z => (z i).2 j) = P.map (fun t => t.2 j) := fun j i => by
          have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin 3, Y l) => t.2 j)) (prodDist_eval Pdeg n i)
          rw [InfoTheory.Bridge.map_comp_eq] at this
          have h2 := congrArg (fun d => d.map Prod.snd) (hPdeg_marg j)
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h2
          exact this.trans h2
        have hmark_V : ∀ (i : Fin n) (j : Fin 3) v x y,
            (Pn.map (fun z => (V_i i z, (z i).1, (z i).2 j))).pmf (v, x, y) =
            (Pn.map (fun z => (V_i i z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := by
          intro i j v x y
          refine (prodDist_otherCoords_markov Pdeg i (V_i i) (fun z₁ z₂ hx hy => by
            dsimp only [V_i, F, InfoTheory.Bridge.prefixVec, InfoTheory.Bridge.suffixVec]
            refine Prod.ext (congrArg f (funext hx)) (Prod.ext (funext fun r => ?_) (Prod.ext (funext fun r => ?_) (funext fun r => ?_)))
            · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 1
            · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 2
            · exact congrFun (hy ⟨i.1 + 1 + r.1, by have := r.2; have := i.2; omega⟩ (by intro hc; have hidx := congrArg (fun idx : Fin n => idx.1) hc; dsimp only at hidx; omega)) 0) j v x y).trans ?_
          by_cases hx0 : 0 < P.fst.pmf x
          · congr 1
            have h1 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint Pdeg j)
            have h2 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
            rw [hPdeg_marg j] at h1; rw [h1] at h2
            dsimp only [jointOfChannel] at h2; rw [hPdeg_fst] at h2
            exact mul_left_cancel₀ hx0.ne' h2
          · have hpx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx0) (P.fst.nonneg x)
            have hle : (Pn.map (fun z => (V_i i z, (z i).1))).pmf (v, x) ≤ P.fst.pmf x := by
              rw [← hcoord_X i]; have h2 : (Pn.map (fun z => (V_i i z, (z i).1))).snd = Pn.map (fun z => (z i).1) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [← h2]; exact Finset.single_le_sum (fun v' _ => ProbDist.nonneg _ (v', x)) (Finset.mem_univ v)
            have hvx0 : (Pn.map (fun z => (V_i i z, (z i).1))).pmf (v, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
            rw [hvx0, zero_mul, zero_mul]
        -- Csiszár diff for (Y_j, Y_0)
        have hcsi_j0 : ∀ (j : Fin 3),
            condEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) =
            ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 j, (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 j), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 0))))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, (F z, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 j), InfoTheory.Bridge.suffixVec i (fun r => (z r).2 0)))))) := fun j => by
          exact condEntropy_diff_csiszar_prodDist Pdeg F (fun t => t.2 j) (fun t => t.2 0)
        have hcsi_30 : condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) =
            ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z)))) :=
          hcsi_j0 2
        have hcsi_20 : condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) =
            ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := by
          rw [hcsi_j0 1]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [prodDist_deg_drop_Y3_prefix P D23 f i 1 (by decide), prodDist_deg_drop_Y3_prefix P D23 f i 0 (by decide)]
        have hdpi_X0 : condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) ≤
            ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := by
          refine degraded_diff_le_ext Pn (P.map (fun t => (t.1, t.2 0)))
            F (fun z i => (z i).1) (fun z i => (z i).2 0) ?_
            (fun i => (Fin i.1 → Y 1) × (Fin i.1 → Y 2)) _
            (fun i z => (InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1), InfoTheory.Bridge.prefixVec i (fun r => (z r).2 2)))
            V_i (fun i => prodDist_deg_Y23_prefix_indep P D23 f i)
            (fun i => ⟨fun p => (p.2.2.2, p.1.1, p.1.2, InfoTheory.Bridge.suffixVec i p.2.2.1), fun _ => rfl⟩) ?_
          · have hdrop : condEntropy (Pn.map (fun z => (fun r => (z r).2 0, (fun r => (z r).1, F z)))) =
                condEntropy (Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1))) := by
              apply le_antisymm
              · have := InfoTheory.Bridge.condEntropy_le_map_right (Pn.map (fun z => (fun r => (z r).2 0, (fun r => (z r).1, F z)))) Prod.fst
                rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
              · have := InfoTheory.Bridge.condEntropy_le_map_right (Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1))) (fun xs => (xs, f xs))
                rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
            rw [hdrop]
            have hP0 : Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1)) =
                (prodDist (P.map (fun t => (t.2 0, t.1))) n).map (fun w => (fun r => (w r).1, fun r => (w r).2)) := by
              have h1 := (prodDist_map Pdeg (fun t => (t.2 0, t.1)) n).symm
              have h2 : Pdeg.map (fun t => (t.2 0, t.1)) = P.map (fun t => (t.2 0, t.1)) := by
                have := congrArg (fun d => d.map Prod.swap) (hPdeg_marg 0)
                rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at this; exact this
              rw [h2] at h1; rw [h1, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hP0, condEntropy_prodDist_pair]
            have hsw : (P.map (fun t => (t.1, t.2 0))).map Prod.swap = P.map (fun t => (t.2 0, t.1)) := by
              rw [InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hsw]
          · intro i
            have hfac : ∀ y0 v x, (Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))).pmf (y0, v, x) =
                ((Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))).map (fun t => (t.2.1, t.2.2))).pmf (v, x) *
                (sourceChannel P 0 x).pmf y0 := fun y0 v x => by
              rw [InfoTheory.Bridge.map_comp_eq]
              have h1 : (Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))).pmf (y0, v, x) =
                  (Pn.map (fun z => (V_i i z, (z i).1, (z i).2 0))).pmf (v, x, y0) := by
                dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun z _ => ?_
                by_cases h : ((z i).2 0, V_i i z, (z i).1) = (y0, v, x)
                · have h' : (V_i i z, (z i).1, (z i).2 0) = (v, x, y0) :=
                    Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj h).1)
                  rw [if_pos h, if_pos h']
                · have h' : (V_i i z, (z i).1, (z i).2 0) ≠ (v, x, y0) := fun hc => h
                    (Prod.ext (Prod.mk.inj (Prod.mk.inj hc).2).2 (Prod.ext (Prod.mk.inj hc).1 (Prod.mk.inj (Prod.mk.inj hc).2).1))
                  rw [if_neg h, if_neg h']
              rw [h1]; exact hmark_V i 0 v x y0
            have hce := condEntropy_eq_channel_of_factor (Pn.map (fun z => ((z i).2 0, V_i i z, (z i).1))) (sourceChannel P 0) hfac
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hce
            change condEntropy (Pn.map (fun z => ((z i).2 0, ((z i).1, V_i i z)))) =
              ∑ x : X, (Pn.map (fun z => (z i).1)).pmf x * shannonEntropy (sourceChannel P 0 x) at hce
            rw [hce, hcoord_X i]
            have hfst : (jointOfChannel P.fst (sourceChannel P 0)).fst = P.fst := by
              apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
              rw [← Finset.mul_sum, (sourceChannel P 0 x').sum_one, mul_one]
            have hJ := shannonEntropy_eq_add_kernel (jointOfChannel P.fst (sourceChannel P 0)) (sourceChannel P 0) (fun x y => by rw [hfst]; rfl)
            rw [hfst] at hJ
            have hce0 : condEntropy ((P.map (fun t => (t.1, t.2 0))).map Prod.swap) =
                shannonEntropy (jointOfChannel P.fst (sourceChannel P 0)) - shannonEntropy P.fst := by
              rw [sourceChannel_joint P 0]; unfold condEntropy
              have hsw := InfoTheory.Bridge.shannonEntropy_map_injective (jointOfChannel P.fst (sourceChannel P 0)) (f := Prod.swap) (fun _ _ h => Prod.swap_injective h)
              have hsnd : ((jointOfChannel P.fst (sourceChannel P 0)).map Prod.swap).snd = P.fst := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
                exact (fst_eq_map _).symm.trans hfst
              rw [hsw, hsnd]
            linarith
        have hY1W : ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) ≤
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) := by
          rw [condEntropy_pi_eq_sum_suffix]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [InfoTheory.Bridge.map_comp_eq]
          have h := InfoTheory.Bridge.condEntropy_le_map_right
            (Pn.map (fun z => ((z i).2 0, W_i i z))) (fun v => (v.2.2, v.1))
          rw [InfoTheory.Bridge.map_comp_eq] at h
          exact h
        have hY3_le : condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤ (n : ℝ) * sourceHY P 2 := by
          have hle := condEntropy_le_shannonEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))
          have hfst : (Pn.map (fun z => (fun i => (z i).2 2, F z))).fst = prodDist (P.map (fun t => t.2 2)) n := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            have := (prodDist_map Pdeg (fun t => t.2 2) n).symm
            have h2 := congrArg (fun d => d.map Prod.snd) (hPdeg_marg 2)
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h2
            change Pdeg.map (fun t => t.2 2) = P.map (fun t => t.2 2) at h2
            rw [h2] at this
            exact this.symm
          rw [hfst, shannonEntropy_prodDist] at hle; exact hle
        have hdot : dot w' (kSourceTuple Pdeg n K f) =
            (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
             a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
             b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) +
             b₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
          rw [dot_kSourceTuple_four]
          change (b₀ * _ + -a₁ * _ + b₂ * _ + b₃ * _) / n = _
          ring
        rw [hdot, div_le_iff₀ hn_pos]
        have ha := mul_le_mul_of_nonneg_left hdpi_X0 hb0
        have hb : b₂ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) =
            b₂ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := congrArg _ hcsi_20
        have hc : β₃ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) =
            β₃ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z)))) := congrArg _ hcsi_30
        have hd := mul_le_mul_of_nonneg_left hY1W hrem1_nn
        have he := mul_le_mul_of_nonneg_left hY3_le hextra3_nn
        have hsum_le : ∑ i : Fin n, ((-(a₁ - b₀ - b₂) * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) +
              β₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) +
            (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
             (b₀ + b₂) * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
             b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))))) ≤
            nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst * n := by
          calc _ ≤ ∑ _i : Fin n, nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst :=
                Finset.sum_le_sum fun i _ => by
                  have hne := condEntropy_pair_le_nestedEnv P Pn (fun z => (z i).1) (fun j z => (z i).2 j)
                    (W_i i) (V_i i) (hcoord_X i) (hmark_V i) (fun v => (v.1, v.2.2.1, v.2.2.2)) (fun _ => rfl) aW aV
                  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hne
                  change (0 * _ + ((-(a₁ - b₀ - b₂)) * _ + 0 * _ + β₃ * _)) +
                    (b₀ * _ + ((-(b₀ + b₂)) * _ + b₂ * _ + 0 * _)) ≤ _ at hne
                  linarith only [hne]
            _ = nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst * n := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hsum_rew : ∑ i : Fin n, ((-(a₁ - b₀ - b₂) * condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) +
              β₃ * condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z)))) +
            (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
             (b₀ + b₂) * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
             b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))))) =
            b₀ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) +
            b₂ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) +
            β₃ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 2, W_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z)))) -
            rem1 * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hweighted := congrArg (fun x : ℝ => x *
            condEntropy (Pn.map (fun z => ((z i).2 0, W_i i z)))) hrem1_eq
          linarith only [hweighted]
        have hweighted₀ := congrArg (fun x : ℝ => x *
          condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) hrem1_eq
        have hweighted₂ := congrArg (fun x : ℝ => x *
          condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) hβ₃_eq
        linarith only [ha, hb, hc, hd, he, hsum_le, hsum_rew, hweighted₀, hweighted₂]
      -- Step C: Achievability in RmBounded P 1 (|X| + 1)!
      obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P aSum P.fst
      by_cases hex0 : extra3 = 0
      · -- a₁ ≥ b₀ + b₂ + b₃: β₃ = b₃, aSum = w', attained in S1 P ⊆ RmBounded P 1 (|X| + 1)!
        have hβ_eq : β₃ = b₃ := by linarith [hβ₃_eq]
        obtain ⟨Q, hHX, hHY⟩ :=
          exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
        have hv_mem : singleAuxPoint P Q ∈ RmBounded P 1 (Fintype.card X + 1) :=
          singleAuxPoint_mem_RmBounded1 P Q (by simp)
        have hv_R : Fin.cases (condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))))
            (fun j => condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1)))) ∈ kSourceRegion P := by
          obtain ⟨C, c, _, hfeas, hv⟩ := hv_mem
          exact Rm_subset_kSourceRegion P 1 ⟨C, c, hfeas, hv⟩
        have hscore : extra3 * sourceHY P 2 + concaveEnvelope (linearEntropyObj P aSum) P.fst ≤ dot w' (singleAuxPoint P Q) := by
          have hWeights : aSum = w' := by simp [aSum, w', hβ_eq]
          rw [hex0, zero_mul, zero_add, ← hval, hWeights,
            dot_singleAuxPoint_average P w' μ q Q hHX hHY]
        have hle := dot_le_kSourceSupport P w' hv_R
        refine ⟨?_, (singleAuxPoint P Q), hv_mem, le_antisymm hle (hsup_le.trans hscore)⟩
        simpa [classIIPrimeEnvelopeNonneg, not_le.mpr hbig, not_le.mpr hsub1, w', aSum, β₃, extra3] using le_antisymm hsup_le (hscore.trans hle)
      · -- extra3 > 0: β₃ = a₁ - b₀ - b₂, attained in RmBounded P 1 (|X| + 1) at j₀ = 2 (c_V = I(Y_3; W*))!
        have hβ_eq : β₃ = a₁ - b₀ - b₂ := by
          have hex_pos : 0 < extra3 := lt_of_le_of_ne hextra3_nn (Ne.symm hex0)
          dsimp only [extra3] at hex_pos
          have hle : a₁ - b₀ - b₂ ≤ b₃ := by by_contra hc; push Not at hc; rw [max_eq_right (by linarith)] at hex_pos; linarith
          exact min_eq_left hle
        obtain ⟨v, hv1, hv0, hv_le, hv_ge, hv_ge_sum⟩ := singleStage_binned_RmBounded1 P μ q havg 2
        have hv_R : v ∈ kSourceRegion P := by rcases hv1 with ⟨C, c, _, hfeas, rfl⟩; exact Rm_subset_kSourceRegion P 1 ⟨C, c, hfeas, rfl⟩
        have hI3_le_I2 : sourceHY P 2 - (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2))) ≤
            sourceHY P 1 - (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) := by
          have h := pushforward_info_le_of_lessNoisy (sourceChannel P 1) (sourceChannel P 2) hln23 μ q P.fst havg
          have hpf1 : pushforward P.fst (sourceChannel P 1) = P.map (fun t => t.2 1) := by
            have := congrArg ProbDist.snd (sourceChannel_joint P 1); rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
          have hpf2 : pushforward P.fst (sourceChannel P 2) = P.map (fun t => t.2 2) := by
            have := congrArg ProbDist.snd (sourceChannel_joint P 2); rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
          rw [hpf1, hpf2] at h; exact h
        have hscore : extra3 * sourceHY P 2 + concaveEnvelope (linearEntropyObj P aSum) P.fst ≤ dot w' v := by
          rw [← hval]
          have hdot_ge : dot w' v ≥ extra3 * sourceHY P 2 +
              (b₀ * (∑ u, μ.pmf u * shannonEntropy (q u)) -
               a₁ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 0))) +
               b₂ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) +
               β₃ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) := by
            rw [dot, Fin.sum_univ_four]
            change _ ≤ b₀ * v 0 + (-a₁) * v 1 + b₂ * v 2 + b₃ * v 3
            have h1 := mul_le_mul_of_nonneg_left (hv_le 0) ha1
            have h2 := mul_le_mul_of_nonneg_left (hv_ge_sum 1 hI3_le_I2) hb2
            have h3 := mul_le_mul_of_nonneg_left (hv_ge 2 le_rfl) hb3
            have h0 := congrArg (fun x : ℝ => b₀ * x) hv0
            have hweighted := congrArg (fun x : ℝ => x * sourceHY P 2) hβ₃_eq
            have hweighted' := congrArg (fun x : ℝ => x * (sourceHY P 2 -
              ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) hβ_eq
            change a₁ * v 1 ≤ _ at h1
            change _ ≤ b₂ * v 2 at h2
            change _ ≤ b₃ * v 3 at h3
            dsimp only at h0 h1 h2 h3
            linarith only [h0, h1, h2, h3, hweighted, hweighted']
          refine le_trans (le_of_eq ?_) hdot_ge
          rw [linearEntropyObj_average, Fin.sum_univ_three]
          change _ + (b₀ * (∑ u, μ.pmf u * shannonEntropy (q u)) +
            ((-a₁) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 0))) +
             b₂ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) +
             β₃ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2))))) = _
          ring
        have hle := dot_le_kSourceSupport P w' hv_R
        refine ⟨?_, v, hv1, le_antisymm hle (hsup_le.trans hscore)⟩
        simpa [classIIPrimeEnvelopeNonneg, not_le.mpr hbig, not_le.mpr hsub1, w', aSum, β₃, extra3] using le_antisymm hsup_le (hscore.trans hle)
  unfold classIIPrimeEnvelope
  by_cases hw0 : 0 ≤ w 0
  · have hweq : w = ![w 0, -(-w 1), w 2, w 3] := by funext i; fin_cases i <;> simp
    rw [if_pos hw0]
    obtain ⟨hFormula, hAttained⟩ := hnonneg (w 0) (-w 1) (w 2) (w 3) hw0 (by linarith) hw2 hw3
    rw [← hweq] at hFormula hAttained
    exact ⟨hFormula, hAttained⟩
  · rw [if_neg hw0]
    push Not at hw0
    set a₀ := -w 0
    have ha0 : 0 < a₀ := by linarith
    let w_out : Fin 3 → ℝ := fun j => w j.succ
    have hweq : w = Fin.cases (-a₀) w_out := by
      funext i; refine Fin.cases (by dsimp [a₀]; ring) (fun j => rfl) i
    by_cases ha0_le : a₀ ≤ w 2
    · rw [if_pos ha0_le]
      obtain ⟨hFormula, vStar, hvStar_mem, hvStar_att⟩ :=
        hnonneg 0 (-w 1) (w 2 - a₀) (w 3) le_rfl (by linarith) (by linarith) hw3
      have hweq0 : Fin.cases 0 (w_out - Pi.single 1 a₀) = ![0, -(-w 1), w 2 - a₀, w 3] := by
        funext i
        refine Fin.cases (by simp) (fun j => ?_) i
        fin_cases j
        · change w_out 0 - ((Pi.single (1 : Fin 3) a₀ : Fin 3 → ℝ) 0) = -(-w 1)
          simp [w_out, Pi.single_apply]
        · change w_out 1 - ((Pi.single (1 : Fin 3) a₀ : Fin 3 → ℝ) 1) = w 2 - a₀
          simp [w_out, Pi.single_apply]
        · change w_out 2 - ((Pi.single (1 : Fin 3) a₀ : Fin 3 → ℝ) 2) = w 3
          simp [w_out, Pi.single_apply]
      rw [← hweq0] at hFormula hvStar_att
      have hj : 0 < w_out 1 := by dsimp [w_out]; linarith
      have hdom : ∀ v ∈ kSourceRegion P, ∀ j : Fin 3, 0 < w_out j →
          v j.succ - sourceHYGivenX P j ≤ v (1 : Fin 3).succ - sourceHYGivenX P 1 := by
        intro v hv j hj'
        fin_cases j
        · change 0 < w 1 at hj'
          exact (not_lt_of_ge hw1 hj').elim
        · exact le_rfl
        · exact degraded_dominates P (j₁ := 1) (j₂ := 2) D23 hdeg v hv
      refine ⟨?_, ?_⟩
      · rw [hweq, kSourceSupport_neg_w0_dominating P ha0 w_out 1 hj hdom, hFormula]
        rfl
      · rw [hweq]
        exact RmBounded_neg_w0_dominating P ha0 w_out 1 hj hdom hvStar_mem hvStar_att
    · rw [if_neg ha0_le]
      have hge23 := hw0_side.resolve_left (by intro h; apply ha0_le; linarith)
      have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j ≤ a₀ := by
        have hsub : Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) ⊆ ({1, 2} : Finset (Fin 3)) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          fin_cases j
          · change 0 < w 1 at hj
            exact (not_lt_of_ge hw1 hj).elim
          · simp
          · simp
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j
            ≤ ∑ j ∈ ({1, 2} : Finset (Fin 3)), w_out j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl
                · exact hw2
                · exact hw3
          _ = w 2 + w 3 := by simp [w_out]
          _ ≤ a₀ := by linarith
      have hsup := kSourceSupport_neg_w0_large_a0 P ha0 w_out hge
      refine ⟨?_, Fin.cases 0 (fun j => sourceHYGivenX P j),
        RmBounded_mono_stages P (by omega) (by omega) (zero_encoder_mem_RmBounded P _), ?_⟩
      · rw [hweq]
        exact hsup
      · rw [hweq, hsup]
        unfold dot
        rw [Fin.sum_univ_succ]
        simp

/-- **Theorem 5(b), Class II' (`w₁ ≤ 0, w₂ ≥ 0, w₃ ≥ 0`, `w₀ ≥ -w₂ ∨ w₀ ≤ -(w₂ + w₃)`)**:
    Under physical degradedness `sourceChannel P 2 = compChannel (sourceChannel P 1) D23`,
    `kSourceSupport P w` is attained in `RmBounded P 1 (|X| + 1)` (hence in `RmBounded P 2 ((|X| + 1)^2)`). -/
theorem partially_degraded_classII_prime {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D23 : Channel (Y 1) (Y 2))
    (hdeg : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ) (hw1 : w 1 ≤ 0) (hw2 : 0 ≤ w 2) (hw3 : 0 ≤ w 3)
    (hw0_side : -w 2 ≤ w 0 ∨ w 0 ≤ -(w 2 + w 3)) :
    ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
  exact (partially_degraded_classII_prime_envelope P D23 hdeg w hw1 hw2 hw3 hw0_side).2

end InfoTheory.PaperProofs.FourSourceEntropyBinning
