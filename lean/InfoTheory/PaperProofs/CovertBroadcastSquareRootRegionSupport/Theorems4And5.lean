import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ProfileOps

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Theorems4And5

variable {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Given a single-letter hybrid inequality `∑ E[D_1(p_i) - D_2(p_i)] ≤ F_1 - F_2` on all codes
    and `D_2 ≤ D_1` pointwise, every achievable stochastic rate pair lies in `Rstar(k)`. -/
lemma hybrid_ineq_converse_achievable
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p)
    (hhybrid : ∀ {n : ℕ} (c : StochBCCode X Y1 Y2 n),
      ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Z n i,
        c.tDist.pmf t * contextProb c W2 WZ i t u *
          (divFunc W1 x0 (hybridPosterior c W2 WZ x0 i t u) -
           divFunc W2 x0 (hybridPosterior c W2 WZ x0 i t u)) ≤
        c.condDivF W1 x0 - c.condDivF W2 x0)
    {δ k L1 L2 : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (hach : AchievableStoch W1 W2 WZ x0 δ k L1 L2) :
    (L1, L2) ∈ Rstar W1 W2 WZ x0 k := by
  rcases hach with ⟨hL1_nn, hL2_nn, c, _, hkey, herr, hcov, hrate1, hrate2⟩
  -- For each `n`, construct the empirical profile `π_n` of `hybridPosterior` scaled by `s_n = √((n+1)δ)`
  -- and reduce it by 4-channel Carathéodory (`|π| ≤ |X| + 2`).
  have hseq : ∀ n : ℕ, ∃ π : Profile X x0,
      π.length ≤ Fintype.card X + 2 ∧
      bVec π = (fun x : Active X x0 => (c n).activeMass x0 x.1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
      Real.log ((c n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
        ((c n).err2 W2 * Real.log ((c n).M2 : ℝ) + Real.log 2) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
          BFunc W2 x0 π ∧
      BFunc WZ x0 π ≤ BFunc W2 x0 π +
        (entNats (c n).keyDist + δ + (c n).err2 W2 * Real.log ((c n).M2 : ℝ) + Real.log 2) /
          Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ∧
      (Real.log ((c n).M1 : ℝ) + Real.log ((c n).M2 : ℝ)) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
        ((c n).err1 W1 * Real.log ((c n).M1 : ℝ) + (c n).err2 W2 * Real.log ((c n).M2 : ℝ) + 2 * Real.log 2) /
          Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
          AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π := by
    intro n
    set s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
    let π0 := empiricalProfile (c n) W2 WZ x0 hs_pos
    obtain ⟨π, hlen, hb_eq, hB1_eq, hB2_eq, hC_eq⟩ := lemma2_caratheodory_four W1 W2 WZ x0 π0
    have hb0 : bVec π = fun x => (c n).activeMass x0 x.1 / s := by
      rw [hb_eq, empiricalProfile_bVec]; funext x; exact (c n).empActiveVec_eq_activeMass_div x0 s x
    have hB1_0 : s * BFunc W1 x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS,
        ∑ u : ContextOut Y2 Z (n + 1) i,
          (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
            divFunc W1 x0 (hybridPosterior (c n) W2 WZ x0 i t u) := by
      rw [hB1_eq, empiricalProfile_BFunc (c n) W2 WZ x0 hs_pos W1]; field_simp [hs_pos.ne']
    have hB2_0 : s * BFunc W2 x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS,
        ∑ u : ContextOut Y2 Z (n + 1) i,
          (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
            divFunc W2 x0 (hybridPosterior (c n) W2 WZ x0 i t u) := by
      rw [hB2_eq, empiricalProfile_BFunc (c n) W2 WZ x0 hs_pos W2]; field_simp [hs_pos.ne']
    have hCZ_0 : s * BFunc WZ x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS,
        ∑ u : ContextOut Y2 Z (n + 1) i,
          (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
            divFunc WZ x0 (hybridPosterior (c n) W2 WZ x0 i t u) := by
      rw [show BFunc WZ x0 π = CFunc WZ x0 π from rfl, hC_eq]
      change s * BFunc WZ x0 π0 = _
      rw [empiricalProfile_BFunc (c n) W2 WZ x0 hs_pos WZ]
      field_simp [hs_pos.ne']
    have hA_0 : s * AFunc W1 x0 π = ∑ x : X, (c n).activeMass x0 x * dFunc W1 x0 x := by
      unfold AFunc
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
      have hd0 : dFunc W1 x0 x0 = 0 := klNats_self (dmcRow W1 x0)
      rw [hd0, mul_zero, zero_add]
      refine Finset.sum_bij (fun (x : Active X x0) _ => x.1)
        (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => by
          rw [hb0]; unfold dFunc; field_simp [hs_pos.ne'])
    -- Now assemble the three inequalities from Lemma 3, Theorem 1(1), and `hhybrid`:
    have hF2_low := lemma3_F2_lower (c n) W2 x0 hstand.user2_absCont
    have hFZ_up : (c n).condDivF WZ x0 ≤ Real.log ((c n).M2 : ℝ) + entNats (c n).keyDist + δ :=
      (lemma3_FZ_upper (c n) WZ x0 hstand.warden_absCont).trans (by linarith [hcov n])
    have hF1_up : Real.log ((c n).M1 : ℝ) - ((c n).err1 W1 * Real.log ((c n).M1 : ℝ) + Real.log 2) ≤
        s * AFunc W1 x0 π - (c n).condDivF W1 x0 := by
      have h := lemma3_m1_F1_upper (c n) W1 x0 hstand.user1_absCont hs_pos
      have heq : (∑ x : Active X x0, (c n).empActiveVec x0 s x * dFunc W1 x0 x.1) = AFunc W1 x0 π := by
        unfold AFunc; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hb0, (c n).empActiveVec_eq_activeMass_div x0 s x]
      rwa [heq] at h
    have htel := theorem1_hybrid_telescope (c n) W2 WZ x0 hstand.user2_absCont hstand.warden_absCont
    have hhyb := hhybrid (c n)
    -- Rewrite `hhyb` using `hB1_0` and `hB2_0`
    have hhyb' : s * BFunc W1 x0 π - s * BFunc W2 x0 π ≤ (c n).condDivF W1 x0 - (c n).condDivF W2 x0 := by
      rw [hB1_0, hB2_0]
      have hsub : (∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u * divFunc W1 x0 (hybridPosterior (c n) W2 WZ x0 i t u)) -
          (∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u * divFunc W2 x0 (hybridPosterior (c n) W2 WZ x0 i t u)) =
          ∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
              (divFunc W1 x0 (hybridPosterior (c n) W2 WZ x0 i t u) -
               divFunc W2 x0 (hybridPosterior (c n) W2 WZ x0 i t u)) := by
        simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      rw [hsub]; exact hhyb
    -- From `htel`: `F2 ≤ s * B2(π)` and `s * C(π) - s * B2(π) = FZ - F2`
    have hB2_ge_F2 : (c n).condDivF W2 x0 ≤ s * BFunc W2 x0 π := by
      rw [hB2_0]; exact htel.2
    have hCZ_sub : s * BFunc WZ x0 π - s * BFunc W2 x0 π = (c n).condDivF WZ x0 - (c n).condDivF W2 x0 := by
      rw [hCZ_0, hB2_0]
      have hsub : (∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u * divFunc WZ x0 (hybridPosterior (c n) W2 WZ x0 i t u)) -
          (∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u * divFunc W2 x0 (hybridPosterior (c n) W2 WZ x0 i t u)) =
          -(∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
              (divFunc W2 x0 (hybridPosterior (c n) W2 WZ x0 i t u) -
               divFunc WZ x0 (hybridPosterior (c n) W2 WZ x0 i t u))) := by
        simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; congr 1; ext i; congr 1; ext t; congr 1; ext u; ring
      rw [hsub, ← htel.1]; ring
    refine ⟨π, hlen, hb0, ?_, ?_, ?_⟩
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
      linarith [hF2_low, hB2_ge_F2]
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_add, mul_div_cancel₀ _ hs_pos.ne']
      linarith [hF2_low, hFZ_up, hCZ_sub]
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne',
        mul_add, mul_sub]
      linarith [hF1_up, hF2_low, hhyb']
  choose π_seq hπ_seq using hseq
  -- Pass to a convergent subsequence via `ProfileParam` compactness!
  obtain ⟨c2, hc2_pos, hcoerc⟩ :=
    lemma2_GForm_coercive WZ x0 hstand.active_nonempty hstand.warden_absCont hstand.warden_nonRedundant
  have hbudget_ev : ∀ᶠ n in atTop, GForm WZ x0 (bVec (π_seq n)) ≤ 3 := by
    obtain ⟨_, _, C3, hC3_pos, hbd⟩ := lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstand.active_nonempty
      hstand.warden_absCont hstand.warden_nonRedundant hδ
    have hinv_n : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    have hsmall : ∀ᶠ n in atTop, C3 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      have hlim : Tendsto (fun n : ℕ => C3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv_n.const_mul C3
      exact hlim.eventually (Iic_mem_nhds one_pos)
    filter_upwards [hsmall] with n hn
    have hb := (hbd (n + 1) (Nat.succ_pos n) (c n) (hcov n)).2
    have hbeq : bVec (π_seq n) = (c n).empActiveVec x0 (Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) := by
      rw [(hπ_seq n).2.1]; funext x; exact ((c n).empActiveVec_eq_activeMass_div x0 _ x).symm
    rw [hbeq]
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hbudget_ev
  let Wmax : ℝ := Real.sqrt (3 / c2)
  have hWmax_nn : 0 ≤ Wmax := Real.sqrt_nonneg _
  let m := Fintype.card X + 2
  have hex_θ : ∀ n : ℕ, ∃ θ : ProfileParam X x0 m Wmax,
      bVec (tupleToProfile θ) = bVec (π_seq (n + N0)) ∧
      BFunc W1 x0 (tupleToProfile θ) = BFunc W1 x0 (π_seq (n + N0)) ∧
      BFunc W2 x0 (tupleToProfile θ) = BFunc W2 x0 (π_seq (n + N0)) ∧
      BFunc WZ x0 (tupleToProfile θ) = BFunc WZ x0 (π_seq (n + N0)) := by
    intro n
    have hG3 : GForm WZ x0 (bVec (π_seq (n + N0))) ≤ 3 := hN0 (n + N0) (Nat.le_add_left N0 n)
    have hsum_w : ((π_seq (n + N0)).map fun e => e.w).sum ≤ Wmax := by
      have hsum_eq : ((π_seq (n + N0)).map fun e => e.w).sum = ∑ x : Active X x0, bVec (π_seq (n + N0)) x := by
        generalize π_seq (n + N0) = π
        induction π with
        | nil => simp [bVec]
        | cons e l ih =>
          simp only [bVec, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
            ProbDist.sum_one, mul_one] at ih ⊢; linarith
      rw [hsum_eq]
      have hsq := hcoerc (bVec (π_seq (n + N0))) (fun x => bVec_nonneg _ x)
      have hle : (∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2 ≤ 3 / c2 := by
        rw [le_div_iff₀ hc2_pos]; linarith
      calc ∑ x : Active X x0, bVec (π_seq (n + N0)) x
          = Real.sqrt ((∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg _ x)).symm
        _ ≤ Real.sqrt (3 / c2) := Real.sqrt_le_sqrt hle
    obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstand.active_nonempty hWmax_nn (π_seq (n + N0)) (hπ_seq (n + N0)).1 hsum_w
    exact ⟨θ, hθ_b,
      hθ_g (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
      hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
      hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr])⟩
  choose θ hθ using hex_θ
  have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
  obtain ⟨θstar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := θ) (fun _ => Set.mem_univ _)
  have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hψ_atTop : Tendsto (fun j => φ j + N0) atTop atTop := (tendsto_add_atTop_nat N0).comp hφ_atTop
  let πstar := tupleToProfile θstar
  have hlimG : Tendsto (fun j => GForm WZ x0 (bVec (tupleToProfile (θ (φ j))))) atTop (𝓝 (GForm WZ x0 (bVec πstar))) :=
    (continuous_GForm_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
  have hlimA : Tendsto (fun j => AFunc W1 x0 (tupleToProfile (θ (φ j)))) atTop (𝓝 (AFunc W1 x0 πstar)) :=
    (continuous_AFunc_tuple W1 x0).continuousAt.tendsto.comp hφ_lim
  have hlimB1 : Tendsto (fun j => BFunc W1 x0 (tupleToProfile (θ (φ j)))) atTop (𝓝 (BFunc W1 x0 πstar)) :=
    (continuous_BFunc_tuple W1 x0 hstand.user1_absCont).continuousAt.tendsto.comp hφ_lim
  have hlimB2 : Tendsto (fun j => BFunc W2 x0 (tupleToProfile (θ (φ j)))) atTop (𝓝 (BFunc W2 x0 πstar)) :=
    (continuous_BFunc_tuple W2 x0 hstand.user2_absCont).continuousAt.tendsto.comp hφ_lim
  have hlimBZ : Tendsto (fun j => BFunc WZ x0 (tupleToProfile (θ (φ j)))) atTop (𝓝 (BFunc WZ x0 πstar)) :=
    (continuous_BFunc_tuple WZ x0 hstand.warden_absCont).continuousAt.tendsto.comp hφ_lim
  have hinv_s : Tendsto (fun n : ℕ => 1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const hδ))
  have herr1_0 : Tendsto (fun n => (c n).err1 W1) atTop (𝓝 0) :=
    squeeze_zero (fun n => (c n).err1_nonneg W1) (fun n => le_add_of_nonneg_right ((c n).err2_nonneg W2)) herr
  have herr2_0 : Tendsto (fun n => (c n).err2 W2) atTop (𝓝 0) :=
    squeeze_zero (fun n => (c n).err2_nonneg W2) (fun n => le_add_of_nonneg_left ((c n).err1_nonneg W1)) herr
  -- 1) `G(b(πstar)) ≤ 2`
  have hG_star : GForm WZ x0 (bVec πstar) ≤ 2 := by
    obtain ⟨_, _, C3, _, hbd⟩ := lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstand.active_nonempty
      hstand.warden_absCont hstand.warden_nonRedundant hδ
    have hinv_n : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    have hRHS : Tendsto (fun j => 2 + C3 * (1 / Real.sqrt ((φ j + N0 + 1 : ℕ) : ℝ))) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add ((hinv_n.comp hψ_atTop).const_mul C3)
    refine le_of_tendsto_of_tendsto hlimG hRHS (Filter.Eventually.of_forall fun j => ?_)
    have hbeq : bVec (tupleToProfile (θ (φ j))) =
        (c (φ j + N0)).empActiveVec x0 (Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) := by
      rw [(hθ (φ j)).1, (hπ_seq (φ j + N0)).2.1]; funext x
      exact ((c (φ j + N0)).empActiveVec_eq_activeMass_div x0 _ x).symm
    dsimp only; rw [hbeq]
    have := (hbd (φ j + N0 + 1) (Nat.succ_pos _) (c (φ j + N0)) (hcov (φ j + N0))).2
    simpa [div_eq_mul_inv] using this
  -- 2) `L2 ≤ B2(πstar)`
  have hL2_star : L2 ≤ BFunc W2 x0 πstar := by
    by_contra hlt; push Not at hlt
    set ε := L2 - BFunc W2 x0 πstar
    have hε : 0 < ε := sub_pos.mpr hlt
    have hM2_ev := hrate2 (ε / 4) (by linarith)
    have herr2_half : ∀ᶠ j in atTop, (c (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimLHS : Tendsto (fun j => (1 - (c (φ j + N0)).err2 W2) * (L2 - ε / 4) -
        Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop (𝓝 (L2 - ε / 4)) := by
      have h1 : Tendsto (fun j => (1 - (c (φ j + N0)).err2 W2) * (L2 - ε / 4)) atTop (𝓝 ((1 - 0) * (L2 - ε / 4))) :=
        (tendsto_const_nhds.sub (herr2_0.comp hψ_atTop)).mul_const _
      have h2 : Tendsto (fun j => Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop (𝓝 (Real.log 2 * 0)) :=
        (hinv_s.comp hψ_atTop).const_mul _
      simpa using h1.sub h2
    have hev : ∀ᶠ j in atTop, (1 - (c (φ j + N0)).err2 W2) * (L2 - ε / 4) -
        Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) ≤ BFunc W2 x0 (tupleToProfile (θ (φ j))) := by
      filter_upwards [hψ_atTop.eventually hM2_ev, herr2_half] with j hM2j herrj
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h1 : L2 - ε / 4 ≤ Real.log ((c (φ j + N0)).M2 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM2j
      have h2 := (hπ_seq (φ j + N0)).2.2.1
      rw [← (hθ (φ j)).2.2.1] at h2
      have hrew : Real.log ((c (φ j + N0)).M2 : ℝ) / sj -
          ((c (φ j + N0)).err2 W2 * Real.log ((c (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
          (1 - (c (φ j + N0)).err2 W2) * (Real.log ((c (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
        field_simp [hsj_pos.ne']; ring
      nlinarith [h1, h2, hrew, herrj]
    have hle := le_of_tendsto_of_tendsto hlimLHS hlimB2 hev
    linarith
  -- 3) `C(πstar) ≤ B2(πstar) + k`
  have hC_star : CFunc WZ x0 πstar ≤ BFunc W2 x0 πstar + k := by
    unfold CFunc
    by_contra hlt; push Not at hlt
    set ε := BFunc WZ x0 πstar - (BFunc W2 x0 πstar + k)
    have hε : 0 < ε := sub_pos.mpr hlt
    have hkey_ev := hkey (ε / 2) (by linarith)
    have herr2_half : ∀ᶠ j in atTop, (c (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimRHS : Tendsto (fun j => BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
        (δ + Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * (c (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)))) atTop
        (𝓝 (BFunc W2 x0 πstar + (k + ε / 2))) := by
      have h2 := (hinv_s.comp hψ_atTop).const_mul (δ + Real.log 2)
      have h3 := (hinv_s.comp hψ_atTop).const_mul (Real.log 2)
      have h4 := ((herr2_0.comp hψ_atTop).const_mul 2).mul (hlimB2.add h3)
      simpa using ((hlimB2.add tendsto_const_nhds).add h2).add h4
    have hev : ∀ᶠ j in atTop, BFunc WZ x0 (tupleToProfile (θ (φ j))) ≤
        BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
        (δ + Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * (c (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) := by
      filter_upwards [hψ_atTop.eventually hkey_ev, herr2_half] with j hkj herrj
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h2 := (hπ_seq (φ j + N0)).2.2.1
      have h3 := (hπ_seq (φ j + N0)).2.2.2.1
      rw [← (hθ (φ j)).2.2.1] at h2 h3
      rw [← (hθ (φ j)).2.2.2] at h3
      have hM2_nn : 0 ≤ Real.log ((c (φ j + N0)).M2 : ℝ) / sj :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (c (φ j + N0)).hM2)) hsj_pos.le
      have hM2_le : Real.log ((c (φ j + N0)).M2 : ℝ) / sj ≤
          2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
        have hrew : Real.log ((c (φ j + N0)).M2 : ℝ) / sj -
            ((c (φ j + N0)).err2 W2 * Real.log ((c (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
            (1 - (c (φ j + N0)).err2 W2) * (Real.log ((c (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
          field_simp [hsj_pos.ne']; ring
        nlinarith [h2, hrew, herrj, hM2_nn]
      have hmul := mul_le_mul_of_nonneg_left hM2_le ((c (φ j + N0)).err2_nonneg W2)
      have hkeyj : entNats (c (φ j + N0)).keyDist / sj ≤ k + ε / 2 := (div_le_iff₀ hsj_pos).mpr hkj
      have hrew3 : (entNats (c (φ j + N0)).keyDist + δ + (c (φ j + N0)).err2 W2 * Real.log ((c (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
          entNats (c (φ j + N0)).keyDist / sj + (δ + Real.log 2) * (1 / sj) +
            (c (φ j + N0)).err2 W2 * (Real.log ((c (φ j + N0)).M2 : ℝ) / sj) := by
        field_simp [hsj_pos.ne']; ring
      linarith [h3, hrew3, hkeyj, hmul]
    have hle := le_of_tendsto_of_tendsto hlimBZ hlimRHS hev
    linarith
  -- 4) `L1 + L2 ≤ A(πstar) - B1(πstar) + B2(πstar)`
  have hsum_star : L1 + L2 ≤ AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar := by
    by_contra hlt; push Not at hlt
    set ε := L1 + L2 - (AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar)
    have hε : 0 < ε := sub_pos.mpr hlt
    have hM1_ev := hrate1 (ε / 8) (by linarith)
    have hM2_ev := hrate2 (ε / 8) (by linarith)
    have herr1_half : ∀ᶠ j in atTop, (c (φ j + N0)).err1 W1 ≤ 1 / 2 :=
      (herr1_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have herr2_half : ∀ᶠ j in atTop, (c (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimLHS : Tendsto (fun j =>
        (1 - (c (φ j + N0)).err1 W1) * (L1 - ε / 8) +
        (1 - (c (φ j + N0)).err2 W2) * (L2 - ε / 8) -
        2 * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop
        (𝓝 ((L1 - ε / 8) + (L2 - ε / 8))) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr1_0.comp hψ_atTop)).mul_const (L1 - ε / 8)
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr2_0.comp hψ_atTop)).mul_const (L2 - ε / 8)
      have h3 := (hinv_s.comp hψ_atTop).const_mul (2 * Real.log 2)
      simpa using (h1.add h2).sub h3
    have hlimRHS : Tendsto (fun j =>
        AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) +
        BFunc W2 x0 (tupleToProfile (θ (φ j)))) atTop
        (𝓝 (AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar)) :=
      (hlimA.sub hlimB1).add hlimB2
    have hev : ∀ᶠ j in atTop,
        (1 - (c (φ j + N0)).err1 W1) * (L1 - ε / 8) +
        (1 - (c (φ j + N0)).err2 W2) * (L2 - ε / 8) -
        2 * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) ≤
        AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) +
        BFunc W2 x0 (tupleToProfile (θ (φ j))) := by
      filter_upwards [hψ_atTop.eventually hM1_ev, hψ_atTop.eventually hM2_ev, herr1_half, herr2_half] with j hM1j hM2j he1j he2j
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h1 : L1 - ε / 8 ≤ Real.log ((c (φ j + N0)).M1 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM1j
      have h2 : L2 - ε / 8 ≤ Real.log ((c (φ j + N0)).M2 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM2j
      have hsum := (hπ_seq (φ j + N0)).2.2.2.2
      have hAeq : AFunc W1 x0 (tupleToProfile (θ (φ j))) = AFunc W1 x0 (π_seq (φ j + N0)) := by
        simp only [AFunc, (hθ (φ j)).1]
      rw [← hAeq, ← (hθ (φ j)).2.1, ← (hθ (φ j)).2.2.1] at hsum
      have hrew : (Real.log ((c (φ j + N0)).M1 : ℝ) + Real.log ((c (φ j + N0)).M2 : ℝ)) / sj -
          ((c (φ j + N0)).err1 W1 * Real.log ((c (φ j + N0)).M1 : ℝ) +
           (c (φ j + N0)).err2 W2 * Real.log ((c (φ j + N0)).M2 : ℝ) + 2 * Real.log 2) / sj =
          (1 - (c (φ j + N0)).err1 W1) * (Real.log ((c (φ j + N0)).M1 : ℝ) / sj) +
          (1 - (c (φ j + N0)).err2 W2) * (Real.log ((c (φ j + N0)).M2 : ℝ) / sj) -
          2 * Real.log 2 * (1 / sj) := by
        field_simp [hsj_pos.ne']; ring
      nlinarith [h1, h2, hsum, hrew, he1j, he2j]
    have hle := le_of_tendsto_of_tendsto hlimLHS hlimRHS hev
    linarith
  -- 5) Pentagon-to-rectangle reduction via `thinProfile` with `θ = L2 / B2(πstar)`!
  have hB12 : BFunc W2 x0 πstar ≤ BFunc W1 x0 πstar := BFunc_le_of_divFunc_le W1 W2 x0 hD21 πstar
  by_cases hB20 : BFunc W2 x0 πstar = 0
  · have hL2z : L2 = 0 := by linarith
    let π' := thinProfile 0 le_rfl zero_le_one πstar
    have hb' : bVec π' = bVec πstar := bVec_thinProfile 0 le_rfl zero_le_one πstar
    have hA' : AFunc W1 x0 π' = AFunc W1 x0 πstar := by simp only [AFunc, hb']
    have hB1' : BFunc W1 x0 π' = 0 := by rw [BFunc_thinProfile]; ring
    have hB2' : BFunc W2 x0 π' = 0 := by rw [BFunc_thinProfile]; ring
    have hC' : CFunc WZ x0 π' = 0 := by unfold CFunc; rw [BFunc_thinProfile]; ring
    refine ⟨hL1_nn, hL2_nn, π', by rw [hb']; exact hG_star, by rw [hC', hB2']; linarith, ?_, by rw [hB2']; linarith⟩
    rw [hA', hB1', sub_zero]
    have hB1_nn : 0 ≤ BFunc W1 x0 πstar := BFunc_nonneg W1 x0 hstand.user1_absCont πstar
    linarith
  · have hB2_pos : 0 < BFunc W2 x0 πstar := lt_of_le_of_ne (by linarith) (Ne.symm hB20)
    set θr : ℝ := L2 / BFunc W2 x0 πstar
    have hθ0 : 0 ≤ θr := div_nonneg hL2_nn hB2_pos.le
    have hθ1 : θr ≤ 1 := (div_le_one hB2_pos).mpr hL2_star
    let π' := thinProfile θr hθ0 hθ1 πstar
    have hb' : bVec π' = bVec πstar := bVec_thinProfile θr hθ0 hθ1 πstar
    have hA' : AFunc W1 x0 π' = AFunc W1 x0 πstar := by simp only [AFunc, hb']
    have hB1' : BFunc W1 x0 π' = θr * BFunc W1 x0 πstar := BFunc_thinProfile W1 x0 θr hθ0 hθ1 πstar
    have hB2' : BFunc W2 x0 π' = L2 := by
      rw [BFunc_thinProfile W2 x0 θr hθ0 hθ1 πstar]; exact div_mul_cancel₀ _ hB2_pos.ne'
    have hC' : CFunc WZ x0 π' = θr * CFunc WZ x0 πstar := BFunc_thinProfile WZ x0 θr hθ0 hθ1 πstar
    refine ⟨hL1_nn, hL2_nn, π', by rw [hb']; exact hG_star, ?_, ?_, by rw [hB2']⟩
    · rw [hC', hB2']
      have hθB2 : θr * BFunc W2 x0 πstar = L2 := div_mul_cancel₀ _ hB2_pos.ne'
      nlinarith [hC_star, hθ0, hθ1, hk, hθB2]
    · rw [hA', hB1']
      have hθB2 : θr * BFunc W2 x0 πstar = L2 := div_mul_cancel₀ _ hB2_pos.ne'
      nlinarith [hsum_star, hB12, hθ1, hθB2]

/-- Unified exact-region engine for Theorems 4 and 5:
    Given `StandingAssumptions`, `D_2 ≤ D_1`, `Y_1 ⪰_mc Z`, and the hybrid inequality
    `∑ E[D_1(p_i) - D_2(p_i)] ≤ F_1 - F_2`, proves all three claims of Theorems 4 and 5. -/
lemma hybrid_ineq_exact_region
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p)
    (hmc : MoreCapable W1 WZ)
    (hhybrid : ∀ {n : ℕ} (c : StochBCCode X Y1 Y2 n),
      ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Z n i,
        c.tDist.pmf t * contextProb c W2 WZ i t u *
          (divFunc W1 x0 (hybridPosterior c W2 WZ x0 i t u) -
           divFunc W2 x0 (hybridPosterior c W2 WZ x0 i t u)) ≤
        c.condDivF W1 x0 - c.condDivF W2 x0)
    {δ : ℝ} (hδ : 0 < δ) :
    -- (1) Outer bound for every `k ≥ 0`
    (∀ k ≥ 0, Cdet W1 W2 WZ x0 δ k ⊆ Cstoch W1 W2 WZ x0 δ k ∧
      Cstoch W1 W2 WZ x0 δ k ⊆ Rstar W1 W2 WZ x0 k) ∧
    -- (2) Exact region whenever `k > 0` or `∃ p*, D_2(p*) > D_Z(p*)`
    (∀ k ≥ 0, (0 < k ∨ ∃ p : ProbDist X, divFunc WZ x0 p < divFunc W2 x0 p) →
      Cdet W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k ∧
      Cstoch W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k) ∧
    -- (3) Degenerate keyless boundary eq. (27)
    ((∀ p : ProbDist X, p ≠ pointMass x0 → divFunc W2 x0 p < divFunc WZ x0 p) →
      (∃ xstar : Active X x0, dFunc WZ x0 xstar.1 < dFunc W1 x0 xstar.1) →
      Cdet W1 W2 WZ x0 δ 0 = Rstar W1 W2 WZ x0 0 ∧
      Cstoch W1 W2 WZ x0 δ 0 = Rstar W1 W2 WZ x0 0 ∧
      Rstar W1 W2 WZ x0 0 =
        { q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1 ∧ ∃ b : Active X x0 → ℝ,
            (∀ x, 0 ≤ b x) ∧ GForm WZ x0 b ≤ 2 ∧ q.1 ≤ ∑ x : Active X x0, b x * dFunc W1 x0 x.1 }) := by
  have houter : ∀ k ≥ 0, Cdet W1 W2 WZ x0 δ k ⊆ Cstoch W1 W2 WZ x0 δ k ∧
      Cstoch W1 W2 WZ x0 δ k ⊆ Rstar W1 W2 WZ x0 k := fun k hk => by
    refine ⟨Cdet_subset_Cstoch W1 W2 WZ x0 δ k, ?_⟩
    have hclosed : IsClosed (Rstar W1 W2 WZ x0 k) :=
      (lemma2_Rstar_compact W1 W2 WZ x0 hstand k).isClosed
    exact closure_minimal (fun ⟨L1, L2⟩ hach =>
      hybrid_ineq_converse_achievable W1 W2 WZ x0 hstand hD21 hhybrid hδ hk hach) hclosed
  refine ⟨houter, ?_, ?_⟩
  · -- Claim (2): Exact region when `k > 0` or `∃ p*, D_2(p*) > D_Z(p*)`
    intro k hk hwit
    have hsub_R : Rstar W1 W2 WZ x0 k ⊆ Cdet W1 W2 WZ x0 δ k := by
      -- Build a strict witness profile `πstar`
      have hπstar : ∃ πstar : Profile X x0,
          GForm WZ x0 (bVec πstar) < 2 ∧
          CFunc WZ x0 πstar < BFunc W2 x0 πstar + k ∧
          EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k := by
        rcases hwit with hk_pos | ⟨p, hp⟩
        · refine ⟨[], ?_, ?_, ?_⟩
          · simp [GForm, bVec]
          · simp [CFunc, BFunc]; exact hk_pos
          · simp [EFunc, AFunc, BFunc, bVec]; exact hk_pos
        · -- Extract `(t, r)` from `p` with `t > 0` (since `D_2(p) > D_Z(p) ≥ 0` implies `p ≠ δ_{x0}`)
          set t : ℝ := 1 - p.pmf x0
          have ht_pos : 0 < t := by
            by_contra h; push Not at h
            have hp0_le : p.pmf x0 ≤ 1 := by
              rw [← p.sum_one]; exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x0)
            have hp0 : p.pmf x0 = 1 := le_antisymm hp0_le (by linarith)
            have hpeq : p = pointMass x0 := by
              apply probDist_ext; intro x
              by_cases hx : x = x0
              · subst hx; simp [pointMass, hp0]
              · simp only [pointMass, if_neg hx]
                have hle : p.pmf x0 + p.pmf x ≤ ∑ y : X, p.pmf y := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
                  linarith [Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)]
                rw [p.sum_one, hp0] at hle
                exact le_antisymm (by linarith) (p.nonneg x)
            rw [hpeq] at hp
            have h02 : divFunc W2 x0 (pointMass x0) = 0 := by unfold divFunc; rw [outDist_pointMass]; exact klNats_self _
            have h0Z : divFunc WZ x0 (pointMass x0) = 0 := by unfold divFunc; rw [outDist_pointMass]; exact klNats_self _
            linarith
          have ht_le1 : t ≤ 1 := by linarith [p.nonneg x0]
          let r : ProbDist (Active X x0) :=
            { pmf := fun x => p.pmf x.1 / t
              nonneg := fun x => div_nonneg (p.nonneg x.1) ht_pos.le
              sum_one := by
                rw [← Finset.sum_div]
                have hsum : (∑ x : Active X x0, p.pmf x.1) = t := by
                  have h1 := p.sum_one
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)] at h1
                  have h2 : (∑ x : Active X x0, p.pmf x.1) = ∑ x ∈ Finset.univ.erase x0, p.pmf x :=
                    Finset.sum_bij (fun (x : Active X x0) _ => x.1)
                      (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
                      (fun _ _ _ _ h => Subtype.ext h)
                      (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
                      (fun _ _ => rfl)
                  linarith
                rw [hsum, div_self ht_pos.ne'] }
          have hmix : activeMix x0 t ht_pos.le ht_le1 r = p := by
            apply probDist_ext; intro x
            by_cases hx : x = x0
            · subst hx; simp [activeMix, mixDist, pointMass, embedActive, t]
            · simp only [activeMix, mixDist, pointMass, embedActive, r, if_neg hx, mul_zero, zero_add]
              rw [dif_neg hx]; field_simp [ht_pos.ne']
          let e0 : ProfileEntry X x0 := ⟨1, zero_le_one, t, ht_pos.le, ht_le1, r⟩
          let π1 : Profile X x0 := [e0]
          have hG1_nn : 0 ≤ GForm WZ x0 (bVec π1) := by
            unfold GForm
            refine Finset.sum_nonneg fun z _ => ?_
            split_ifs
            · exact le_rfl
            · exact div_nonneg (sq_nonneg _) (WZ.nonneg x0 z)
          set γ : ℝ := 1 / (Real.sqrt (GForm WZ x0 (bVec π1)) + 1)
          have hγ0 : 0 < γ := by positivity
          let πstar := scaleProfile γ hγ0.le π1
          have hG_s : GForm WZ x0 (bVec πstar) < 2 := by
            have hb : bVec πstar = fun x => γ * bVec π1 x := funext fun x => bVec_scaleProfile γ hγ0.le π1 x
            rw [hb, GForm_smul]
            have h1 : γ ^ 2 * GForm WZ x0 (bVec π1) < 1 := by
              have hden : 0 < Real.sqrt (GForm WZ x0 (bVec π1)) + 1 := by positivity
              have hsq : GForm WZ x0 (bVec π1) = Real.sqrt (GForm WZ x0 (bVec π1)) ^ 2 :=
                (Real.sq_sqrt hG1_nn).symm
              dsimp only [γ]
              rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_lt_one (sq_pos_of_pos hden)]
              nlinarith [Real.sqrt_nonneg (GForm WZ x0 (bVec π1))]
            linarith
          have hC_s : CFunc WZ x0 πstar < BFunc W2 x0 πstar + k := by
            unfold CFunc
            rw [BFunc_scaleProfile, BFunc_scaleProfile]
            have hlt1 : BFunc WZ x0 π1 < BFunc W2 x0 π1 := by
              simp only [π1, BFunc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e0, one_mul]
              unfold divRatio; rw [if_neg ht_pos.ne', if_neg ht_pos.ne', hmix]
              exact div_lt_div_of_pos_right hp ht_pos
            nlinarith
          have hE_s : EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k := by
            have hmc_s := moreCapable_profile_ineq W1 WZ hstand.user1_absCont hstand.warden_absCont hmc πstar
            linarith
          exact ⟨πstar, hG_s, hC_s, hE_s⟩
      obtain ⟨πstar, hG_s, hC_s, hE_s⟩ := hπstar
      rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, π, hG, hC, hL1, hL2⟩
      have hE : EFunc WZ x0 π ≤ AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k := by
        have hmc_π := moreCapable_profile_ineq W1 WZ hstand.user1_absCont hstand.warden_absCont hmc π
        linarith
      have hdom := strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk π πstar hG hC hE hG_s hC_s hE_s
      exact Cdet_downwardClosed W1 W2 WZ x0 δ k hdom hL1_nn hL2_nn hL1 hL2
    have h1 := (houter k hk).1
    have h2 := (houter k hk).2
    exact ⟨Set.Subset.antisymm (h1.trans h2) hsub_R, Set.Subset.antisymm h2 (hsub_R.trans h1)⟩
  · -- Claim (3): Degenerate keyless boundary eq. (27)
    intro hstrict_lt ⟨xstar, hxstar⟩
    set Sdeg : Set (ℝ × ℝ) :=
      { q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1 ∧ ∃ b : Active X x0 → ℝ,
          (∀ x, 0 ≤ b x) ∧ GForm WZ x0 b ≤ 2 ∧ q.1 ≤ ∑ x : Active X x0, b x * dFunc W1 x0 x.1 }
    have hRstar_eq : Rstar W1 W2 WZ x0 0 = Sdeg := by
      ext ⟨L1, L2⟩
      constructor
      · rintro ⟨hL1_nn, hL2_nn, π, hG, hC, hL1, hL2⟩
        -- Show `BFunc W2 x0 π = 0` because every entry with `w > 0, t > 0` has `D_2 < D_Z`
        have hB2_zero : BFunc W2 x0 π = 0 := by
          let fdiff : ProfileEntry X x0 → ℝ := fun e =>
            e.w * (divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r -
              divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
          have hdiff_le : ∀ e ∈ π, 0 ≤ fdiff e := fun e _ => by
            dsimp only [fdiff]
            apply mul_nonneg e.w_nonneg
            unfold divRatio; split_ifs with ht
            · linarith
            · have ht_pos : 0 < e.t := lt_of_le_of_ne e.t_nonneg (Ne.symm ht)
              have hne : activeMix x0 e.t e.t_nonneg e.t_le_one e.r ≠ pointMass x0 := by
                intro heq
                have h0 := congrArg (fun p : ProbDist X => p.pmf x0) heq
                simp [activeMix, mixDist, pointMass, embedActive] at h0; linarith
              rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr (hstrict_lt _ hne).le) ht_pos.le
          have hsum_diff : CFunc WZ x0 π - BFunc W2 x0 π = (π.map fdiff).sum := by
            unfold CFunc BFunc
            have hgen : ∀ l : Profile X x0,
                (l.map fun e => e.w * divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r).sum -
                (l.map fun e => e.w * divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r).sum =
                (l.map fdiff).sum := fun l => by
              induction l with
              | nil => simp
              | cons e es ih => simp only [List.map_cons, List.sum_cons, fdiff] at ih ⊢; linarith
            exact hgen π
          have hsum_zero : (π.map fdiff).sum = 0 := by
            have hnn : 0 ≤ (π.map fdiff).sum :=
              List.sum_nonneg fun y hy => by rcases List.mem_map.mp hy with ⟨e, he, rfl⟩; exact hdiff_le e he
            linarith
          have hterm0 : ∀ e ∈ π, fdiff e = 0 := by
            have hlist0 : ∀ (l : List ℝ), (∀ y ∈ l, 0 ≤ y) → l.sum = 0 → ∀ y ∈ l, y = 0 := by
              intro l; induction l with
              | nil => intro _ _ _ h; cases h
              | cons a tl ih =>
                intro hnn hsum y hy
                have ha : 0 ≤ a := hnn a List.mem_cons_self
                have htl : 0 ≤ tl.sum := List.sum_nonneg fun z hz => hnn z (List.mem_cons_of_mem _ hz)
                simp only [List.sum_cons] at hsum
                rcases List.mem_cons.mp hy with rfl | hy'
                · linarith
                · exact ih (fun z hz => hnn z (List.mem_cons_of_mem _ hz)) (by linarith) y hy'
            intro e he
            exact hlist0 (π.map fdiff)
              (fun y hy => by rcases List.mem_map.mp hy with ⟨e', he', rfl⟩; exact hdiff_le e' he')
              hsum_zero (fdiff e) (List.mem_map.mpr ⟨e, he, rfl⟩)
          have hall_zero : ∀ e ∈ π, e.w * divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r = 0 := by
            intro e he
            have h0 := hterm0 e he
            dsimp only [fdiff] at h0
            rcases mul_eq_zero.mp h0 with hw0 | hsub0
            · rw [hw0, zero_mul]
            · by_cases ht : e.t = 0
              · simp [divRatio, ht]
              · exfalso
                have ht_pos : 0 < e.t := lt_of_le_of_ne e.t_nonneg (Ne.symm ht)
                have hne : activeMix x0 e.t e.t_nonneg e.t_le_one e.r ≠ pointMass x0 := by
                  intro heq
                  have h0 := congrArg (fun p : ProbDist X => p.pmf x0) heq
                  simp [activeMix, mixDist, pointMass, embedActive] at h0; linarith
                have hlt : divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r <
                    divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r := by
                  unfold divRatio; rw [if_neg ht, if_neg ht]
                  exact div_lt_div_of_pos_right (hstrict_lt _ hne) ht_pos
                linarith
          unfold BFunc
          exact List.sum_eq_zero fun y hy => by
            rcases List.mem_map.mp hy with ⟨e, he, rfl⟩; exact hall_zero e he
        have hL2_zero : L2 = 0 := by linarith
        have hB1_nn : 0 ≤ BFunc W1 x0 π := BFunc_nonneg W1 x0 hstand.user1_absCont π
        refine ⟨hL2_zero, hL1_nn, bVec π, fun x => bVec_nonneg π x, hG, ?_⟩
        unfold AFunc at hL1; linarith
      · rintro ⟨hL2_zero, hL1_nn, b, hb_nn, hG, hL1_le⟩
        -- Build a `t = 0` profile `π` with `bVec π = b`
        let π : Profile X x0 := (Finset.univ : Finset (Active X x0)).toList.map fun x =>
          { w := b x, w_nonneg := hb_nn x, t := 0, t_nonneg := le_rfl, t_le_one := zero_le_one,
            r := pointMass x }
        have hb_eq : bVec π = b := by
          funext x
          unfold bVec
          simp only [π, List.map_map]
          have hcomp : ((fun e : ProfileEntry X x0 => e.w * e.r.pmf x) ∘
              fun a : Active X x0 => ProfileEntry.mk (b a) (hb_nn a) 0 le_rfl zero_le_one (pointMass a)) =
              fun a : Active X x0 => b a * (pointMass a).pmf x := rfl
          change (List.map ((fun e : ProfileEntry X x0 => e.w * e.r.pmf x) ∘
              fun a : Active X x0 => ProfileEntry.mk (b a) (hb_nn a) 0 le_rfl zero_le_one (pointMass a))
              (Finset.univ : Finset (Active X x0)).toList).sum = b x
          rw [hcomp]
          have hsum_f : ((Finset.univ : Finset (Active X x0)).toList.map fun a => b a * (pointMass a).pmf x).sum =
              ∑ a : Active X x0, b a * (pointMass a).pmf x := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          rw [hsum_f]
          simp [pointMass]
        have hB0_W1 : BFunc W1 x0 π = 0 := by
          unfold BFunc; simp only [π, List.map_map]
          have : ∀ l : List (Active X x0), (l.map fun a => b a * divRatio W1 x0 0 le_rfl zero_le_one (pointMass a)).sum = 0 := fun l => by
            induction l with | nil => simp | cons a tl ih => simp [divRatio, ih]
          exact this _
        have hB0_W2 : BFunc W2 x0 π = 0 := by
          unfold BFunc; simp only [π, List.map_map]
          have : ∀ l : List (Active X x0), (l.map fun a => b a * divRatio W2 x0 0 le_rfl zero_le_one (pointMass a)).sum = 0 := fun l => by
            induction l with | nil => simp | cons a tl ih => simp [divRatio, ih]
          exact this _
        have hB0_WZ : BFunc WZ x0 π = 0 := by
          unfold BFunc; simp only [π, List.map_map]
          have : ∀ l : List (Active X x0), (l.map fun a => b a * divRatio WZ x0 0 le_rfl zero_le_one (pointMass a)).sum = 0 := fun l => by
            induction l with | nil => simp | cons a tl ih => simp [divRatio, ih]
          exact this _
        refine ⟨hL1_nn, by linarith, π, by rw [hb_eq]; exact hG, ?_, ?_, ?_⟩
        · unfold CFunc; rw [hB0_WZ, hB0_W2]; linarith
        · rw [hB0_W1, sub_zero]; unfold AFunc dFunc; rw [hb_eq]; exact hL1_le
        · rw [hB0_W2]; linarith
    -- Achievability of `Sdeg` via `theorem2_superposition_L2_zero`
    have hSdeg_sub : Sdeg ⊆ Cdet W1 W2 WZ x0 δ 0 := by
      rintro ⟨L1, L2⟩ ⟨hL2_zero, hL1_nn, b, hb_nn, hG, hL1_le⟩
      subst hL2_zero
      -- Notice `d_1(x) ≥ d_Z(x)` for all active `x` by `moreCapable_profile_ineq` on `t = 0` singleton
      have hd_ge : ∀ x : Active X x0, dFunc WZ x0 x.1 ≤ dFunc W1 x0 x.1 := fun x => by
        let πx : Profile X x0 := [⟨1, zero_le_one, 0, le_rfl, zero_le_one, pointMass x⟩]
        have hmc_x := moreCapable_profile_ineq W1 WZ hstand.user1_absCont hstand.warden_absCont hmc πx
        have hA : AFunc W1 x0 πx = dFunc W1 x0 x.1 := by
          unfold AFunc bVec dFunc; simp [πx, pointMass]
        have hE : EFunc WZ x0 πx = dFunc WZ x0 x.1 := by
          unfold EFunc bVec dFunc; simp [πx, pointMass]
        have hB1 : BFunc W1 x0 πx = 0 := by simp [πx, BFunc, divRatio]
        have hC : CFunc WZ x0 πx = 0 := by simp [πx, CFunc, BFunc, divRatio]
        linarith
      -- Choose `α > 0` with `G(α δ_{xstar}) < 2`
      let bstar : Active X x0 → ℝ := fun x => if x = xstar then 1 else 0
      have hGstar_nn : 0 ≤ GForm WZ x0 bstar := by
        unfold GForm; refine Finset.sum_nonneg fun z _ => by split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) (WZ.nonneg x0 z)]
      set α : ℝ := 1 / (Real.sqrt (GForm WZ x0 bstar) + 1)
      have hα0 : 0 < α := by positivity
      have hGα : GForm WZ x0 (fun x => α * bstar x) < 2 := by
        rw [GForm_smul]
        have hden : 0 < Real.sqrt (GForm WZ x0 bstar) + 1 := by positivity
        have h1 : α ^ 2 * GForm WZ x0 bstar < 1 := by
          dsimp only [α]
          rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_lt_one (sq_pos_of_pos hden)]
          nlinarith [Real.sqrt_nonneg (GForm WZ x0 bstar), Real.sq_sqrt hGstar_nn]
        linarith
      -- Show `(L1, 0) ∈ closure { AchievableDet }` by approximating with `b' = (1-η)((1-η)b + η α bstar)`
      have hA_b : (∑ x : Active X x0, b x * dFunc W1 x0 x.1) ≥ 0 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hb_nn x) (klNats_nonneg _ _ (hstand.user1_absCont x.1))
      have htop : (∑ x : Active X x0, b x * dFunc W1 x0 x.1, (0 : ℝ)) ∈ Cdet W1 W2 WZ x0 δ 0 := by
        rw [Cdet, Metric.mem_closure_iff]
        intro r hr
        set A0 := ∑ x : Active X x0, b x * dFunc W1 x0 x.1
        set Astar := α * dFunc W1 x0 xstar.1
        set M_A := |A0| + |Astar| + 1
        set η := min (1 / 4 : ℝ) (r / (8 * M_A))
        have hη0 : 0 < η := lt_min (by norm_num) (div_pos hr (by positivity))
        have hη1 : 0 ≤ 1 - η := by linarith [min_le_left (1 / 4 : ℝ) (r / (8 * M_A))]
        let b' : Active X x0 → ℝ := fun x => (1 - η) * ((1 - η) * b x + η * (α * bstar x))
        have hb'_nn : ∀ x, 0 ≤ b' x := fun x => by
          dsimp only [b', bstar]; split_ifs
          · exact mul_nonneg hη1 (add_nonneg (mul_nonneg hη1 (hb_nn x)) (mul_nonneg hη0.le (mul_nonneg hα0.le zero_le_one)))
          · exact mul_nonneg hη1 (add_nonneg (mul_nonneg hη1 (hb_nn x)) (by simp))
        have hG' : GForm WZ x0 b' < 2 := by
          change GForm WZ x0 (fun x => (1 - η) * ((1 - η) * b x + η * (α * bstar x))) < 2
          rw [GForm_smul]
          have hconv := GForm_convex WZ b (fun x => α * bstar x) hη0.le (by linarith)
          have hinner_lt : GForm WZ x0 (fun x => (1 - η) * b x + η * (α * bstar x)) < 2 := by nlinarith
          have hinner_nn : 0 ≤ GForm WZ x0 (fun x => (1 - η) * b x + η * (α * bstar x)) := by
            unfold GForm; refine Finset.sum_nonneg fun z _ => by split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) (WZ.nonneg x0 z)]
          nlinarith
        have hstrict_d : (∑ x : Active X x0, b' x * dFunc WZ x0 x.1) <
            (∑ x : Active X x0, b' x * dFunc W1 x0 x.1) := by
          have hsub : (∑ x : Active X x0, b' x * dFunc W1 x0 x.1) - (∑ x : Active X x0, b' x * dFunc WZ x0 x.1) =
              ∑ x : Active X x0, b' x * (dFunc W1 x0 x.1 - dFunc WZ x0 x.1) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [← sub_pos, hsub]
          refine Finset.sum_pos' (fun x _ => mul_nonneg (hb'_nn x) (sub_nonneg.mpr (hd_ge x))) ⟨xstar, Finset.mem_univ _, ?_⟩
          have hbx_pos : 0 < b' xstar := by
            dsimp only [b', bstar]; rw [if_pos rfl]
            have h1 : 0 < 1 - η := by linarith [min_le_left (1 / 4 : ℝ) (r / (8 * M_A))]
            have h2 : 0 ≤ (1 - η) * b xstar := mul_nonneg hη1 (hb_nn xstar)
            have h3 : 0 < η * (α * 1) := by rw [mul_one]; exact mul_pos hη0 hα0
            exact mul_pos h1 (by linarith)
          exact mul_pos hbx_pos (sub_pos.mpr hxstar)
        have hmem_b' : (∑ x : Active X x0, b' x * dFunc W1 x0 x.1, (0 : ℝ)) ∈ Cdet W1 W2 WZ x0 δ 0 :=
          theorem2_superposition_L2_zero W1 W2 WZ x0 hstand hδ le_rfl b' hb'_nn hG' (by unfold dFunc at hstrict_d; linarith)
        rw [Cdet, Metric.mem_closure_iff] at hmem_b'
        obtain ⟨q, hq_ach, hq_dist⟩ := hmem_b' (r / 2) (by linarith)
        refine ⟨q, hq_ach, ?_⟩
        have hdist_b' : dist (∑ x : Active X x0, b' x * dFunc W1 x0 x.1, (0 : ℝ)) (A0, (0 : ℝ)) < r / 2 := by
          rw [Prod.dist_eq, dist_self, max_lt_iff]
          refine ⟨?_, by linarith⟩
          rw [Real.dist_eq]
          have hA' : (∑ x : Active X x0, b' x * dFunc W1 x0 x.1) = (1 - η) * ((1 - η) * A0 + η * Astar) := by
            dsimp only [b', A0, Astar, bstar]
            simp_rw [mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            congr 1; congr 1
            have : (∑ x : Active X x0, (if x = xstar then (1 : ℝ) else 0) * dFunc W1 x0 x.1) = dFunc W1 x0 xstar.1 := by
              simp
            rw [this]
          rw [hA']
          have hη_le : η ≤ 1 / 4 := min_le_left _ _
          have happrox : |(1 - η) * ((1 - η) * A0 + η * Astar) - A0| ≤ 3 * η * M_A := by
            have heq : (1 - η) * ((1 - η) * A0 + η * Astar) - A0 = η * (-(2 - η) * A0 + (1 - η) * Astar) := by ring
            rw [heq, abs_mul, abs_of_pos hη0]
            have h1 : |-(2 - η) * A0| = (2 - η) * |A0| := by
              rw [abs_mul, abs_neg, abs_of_nonneg (by linarith)]
            have h2 : |(1 - η) * Astar| = (1 - η) * |Astar| := by
              rw [abs_mul, abs_of_nonneg hη1]
            have htri : |-(2 - η) * A0 + (1 - η) * Astar| ≤ (2 - η) * |A0| + (1 - η) * |Astar| := by
              linarith [abs_add_le (-(2 - η) * A0) ((1 - η) * Astar)]
            have hle3 : (2 - η) * |A0| + (1 - η) * |Astar| ≤ 3 * M_A := by
              dsimp only [M_A]; nlinarith [abs_nonneg A0, abs_nonneg Astar]
            nlinarith
          have hηM : η * M_A ≤ r / 8 := by
            have := min_le_right (1 / 4 : ℝ) (r / (8 * M_A))
            have hMA_pos : 0 < M_A := by positivity
            calc η * M_A ≤ (r / (8 * M_A)) * M_A := mul_le_mul_of_nonneg_right this hMA_pos.le
              _ = r / 8 := by field_simp [hMA_pos.ne']
          linarith
        exact (dist_triangle_left (A0, (0 : ℝ)) q (∑ x, b' x * dFunc W1 x0 x.1, (0 : ℝ))).trans_lt
          (by linarith)
      exact Cdet_downwardClosed W1 W2 WZ x0 δ 0 htop hL1_nn le_rfl hL1_le le_rfl
    have h1 := (houter 0 le_rfl).1
    have h2 := (houter 0 le_rfl).2
    rw [hRstar_eq] at h2 ⊢
    exact ⟨Set.Subset.antisymm (h1.trans h2) hSdeg_sub, Set.Subset.antisymm h2 (hSdeg_sub.trans h1), rfl⟩

/-- **Theorem 4 (Degraded BC with a Less-Noisy Warden, Parts 1–3, eq. (27)).** -/
theorem theorem4_deg_ln
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hdeg : StochDegraded W1 W2) (hln : LessNoisy W1 WZ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ k ≥ 0, Cdet W1 W2 WZ x0 δ k ⊆ Cstoch W1 W2 WZ x0 δ k ∧
      Cstoch W1 W2 WZ x0 δ k ⊆ Rstar W1 W2 WZ x0 k) ∧
    (∀ k ≥ 0, (0 < k ∨ ∃ p : ProbDist X, divFunc WZ x0 p < divFunc W2 x0 p) →
      Cdet W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k ∧
      Cstoch W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k) ∧
    ((∀ p : ProbDist X, p ≠ pointMass x0 → divFunc W2 x0 p < divFunc WZ x0 p) →
      (∃ xstar : Active X x0, dFunc WZ x0 xstar.1 < dFunc W1 x0 xstar.1) →
      Cdet W1 W2 WZ x0 δ 0 = Rstar W1 W2 WZ x0 0 ∧
      Cstoch W1 W2 WZ x0 δ 0 = Rstar W1 W2 WZ x0 0 ∧
      Rstar W1 W2 WZ x0 0 =
        { q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1 ∧ ∃ b : Active X x0 → ℝ,
            (∀ x, 0 ≤ b x) ∧ GForm WZ x0 b ≤ 2 ∧ q.1 ≤ ∑ x : Active X x0, b x * dFunc W1 x0 x.1 }) :=
  hybrid_ineq_exact_region W1 W2 WZ x0 hstand
    (fun p => by
      have h := lemma1_lessNoisy_nonneg W1 W2 x0 hstand.user1_absCont hstand.user2_absCont hdeg.lessNoisy p
      linarith)
    hln.moreCapable
    (fun c => lemma4_backward_induction_code W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hdeg hln c)
    hδ

/-- **Theorem 5 (Non-Degraded Less-Noisy BC with a Degraded Warden, Parts 1–3).** -/
theorem theorem5_ln_deg
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hln : LessNoisy W1 W2) (hdegZ : StochDegraded W1 WZ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ k ≥ 0, Cdet W1 W2 WZ x0 δ k ⊆ Cstoch W1 W2 WZ x0 δ k ∧
      Cstoch W1 W2 WZ x0 δ k ⊆ Rstar W1 W2 WZ x0 k) ∧
    (∀ k ≥ 0, (0 < k ∨ ∃ p : ProbDist X, divFunc WZ x0 p < divFunc W2 x0 p) →
      Cdet W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k ∧
      Cstoch W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k) ∧
    ((∀ p : ProbDist X, p ≠ pointMass x0 → divFunc W2 x0 p < divFunc WZ x0 p) →
      (∃ xstar : Active X x0, dFunc WZ x0 xstar.1 < dFunc W1 x0 xstar.1) →
      Cdet W1 W2 WZ x0 δ 0 = Rstar W1 W2 WZ x0 0 ∧
      Cstoch W1 W2 WZ x0 δ 0 = Rstar W1 W2 WZ x0 0 ∧
      Rstar W1 W2 WZ x0 0 =
        { q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1 ∧ ∃ b : Active X x0 → ℝ,
            (∀ x, 0 ≤ b x) ∧ GForm WZ x0 b ≤ 2 ∧ q.1 ≤ ∑ x : Active X x0, b x * dFunc W1 x0 x.1 }) :=
  hybrid_ineq_exact_region W1 W2 WZ x0 hstand
    (fun p => by
      have h := lemma1_lessNoisy_nonneg W1 W2 x0 hstand.user1_absCont hstand.user2_absCont hln p
      linarith)
    hdegZ.lessNoisy.moreCapable
    (fun c => theorem5_jensen_hybrid_code W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hln hdegZ c)
    hδ

end Theorems4And5

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
