import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Theorem6Prop

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Theorem6Complementary

variable {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

theorem theorem6_pointwise_ordered
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hDZ2 : ∀ p : ProbDist X, divFunc WZ x0 p ≤ divFunc W2 x0 p)
    (hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (hwit : 0 < k ∨
      ((∃ pstar : ProbDist X, divFunc WZ x0 pstar < divFunc W2 x0 pstar) ∧
       (∃ xstar : Active X x0, dFunc WZ x0 xstar.1 < dFunc W1 x0 xstar.1))) :
    Cdet W1 W2 WZ x0 δ k = Rord W1 W2 WZ x0 ∧
    Cstoch W1 W2 WZ x0 δ k = Rord W1 W2 WZ x0 := by
  -- Notice `Rord = Rstar(k)` because `C(π) ≤ B2(π) ≤ B2(π) + k` holds for EVERY profile `π`!
  have hC_le_B2 : ∀ π : Profile X x0, CFunc WZ x0 π ≤ BFunc W2 x0 π :=
    fun π => BFunc_le_of_divFunc_le W2 WZ x0 hDZ2 π
  have hRord_eq : Rord W1 W2 WZ x0 = Rstar W1 W2 WZ x0 k := by
    ext ⟨L1, L2⟩
    simp only [Rord, Rstar, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, π, hG, hL1, hL2⟩
      exact ⟨h1, h2, π, hG, by linarith [hC_le_B2 π], hL1, hL2⟩
    · rintro ⟨h1, h2, π, hG, _, hL1, hL2⟩
      exact ⟨h1, h2, π, hG, hL1, hL2⟩
  -- 1) Converse: `Cstoch ⊆ Rord` via `theorem1_hybrid_telescope` at `j = 1`!
  have hstoch_sub : Cstoch W1 W2 WZ x0 δ k ⊆ Rord W1 W2 WZ x0 := by
    rw [hRord_eq]
    refine closure_minimal ?_ (lemma2_Rstar_compact W1 W2 WZ x0 hstand k).isClosed
    rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, code, _, _, herr, hcov, hrate1, hrate2⟩
    -- Empirical profile of `hybridPosterior (code n) W2 W1 x0` + 4-channel Carathéodory
    have hseq : ∀ n : ℕ, ∃ π : Profile X x0,
        π.length ≤ Fintype.card X + 2 ∧
        bVec π = (fun x : Active X x0 => (code n).activeMass x0 x.1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
        Real.log ((code n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
          ((code n).err2 W2 * Real.log ((code n).M2 : ℝ) + Real.log 2) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
            BFunc W2 x0 π ∧
        (Real.log ((code n).M1 : ℝ) + Real.log ((code n).M2 : ℝ)) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
          ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + (code n).err2 W2 * Real.log ((code n).M2 : ℝ) + 2 * Real.log 2) /
            Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
            AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π := by
      intro n
      set s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
      let π0 := empiricalProfile (code n) W2 W1 x0 hs_pos
      obtain ⟨π, hlen, hb_eq, hB1_eq, hB2_eq, _⟩ := lemma2_caratheodory_four W1 W2 WZ x0 π0
      have hb0 : bVec π = fun x => (code n).activeMass x0 x.1 / s := by
        rw [hb_eq, empiricalProfile_bVec]; funext x; exact (code n).empActiveVec_eq_activeMass_div x0 s x
      have hB1_0 : s * BFunc W1 x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS,
          ∑ u : ContextOut Y2 Y1 (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 W1 i t u *
              divFunc W1 x0 (hybridPosterior (code n) W2 W1 x0 i t u) := by
        rw [hB1_eq, empiricalProfile_BFunc (code n) W2 W1 x0 hs_pos W1]; field_simp [hs_pos.ne']
      have hB2_0 : s * BFunc W2 x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS,
          ∑ u : ContextOut Y2 Y1 (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 W1 i t u *
              divFunc W2 x0 (hybridPosterior (code n) W2 W1 x0 i t u) := by
        rw [hB2_eq, empiricalProfile_BFunc (code n) W2 W1 x0 hs_pos W2]; field_simp [hs_pos.ne']
      have hF2_low := lemma3_F2_lower (code n) W2 x0 hstand.user2_absCont
      have hF1_up : Real.log ((code n).M1 : ℝ) - ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + Real.log 2) ≤
          s * AFunc W1 x0 π - (code n).condDivF W1 x0 := by
        have h := lemma3_m1_F1_upper (code n) W1 x0 hstand.user1_absCont hs_pos
        have heq : (∑ x : Active X x0, (code n).empActiveVec x0 s x * dFunc W1 x0 x.1) = AFunc W1 x0 π := by
          unfold AFunc; refine Finset.sum_congr rfl fun x _ => ?_
          rw [hb0, (code n).empActiveVec_eq_activeMass_div x0 s x]
        rwa [heq] at h
      have htel := theorem1_hybrid_telescope (code n) W2 W1 x0 hstand.user2_absCont hstand.user1_absCont
      have hsub12 : s * BFunc W1 x0 π - s * BFunc W2 x0 π = (code n).condDivF W1 x0 - (code n).condDivF W2 x0 := by
        rw [hB1_0, hB2_0]
        have hsub : (∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Y1 (n + 1) i,
              (code n).tDist.pmf t * contextProb (code n) W2 W1 i t u * divFunc W1 x0 (hybridPosterior (code n) W2 W1 x0 i t u)) -
            (∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Y1 (n + 1) i,
              (code n).tDist.pmf t * contextProb (code n) W2 W1 i t u * divFunc W2 x0 (hybridPosterior (code n) W2 W1 x0 i t u)) =
            -(∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Y1 (n + 1) i,
              (code n).tDist.pmf t * contextProb (code n) W2 W1 i t u *
                (divFunc W2 x0 (hybridPosterior (code n) W2 W1 x0 i t u) -
                 divFunc W1 x0 (hybridPosterior (code n) W2 W1 x0 i t u))) := by
          simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; congr 1; ext i; congr 1; ext t; congr 1; ext u; ring
        rw [hsub, ← htel.1]; ring
      refine ⟨π, hlen, hb0, ?_, ?_⟩
      · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
        linarith [hF2_low, htel.2, hB2_0]
      · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne',
          mul_add, mul_sub]
        linarith [hF1_up, hF2_low, hsub12]
    choose π_seq hπ_seq using hseq
    obtain ⟨c2, hc2_pos, hcoerc⟩ :=
      lemma2_GForm_coercive WZ x0 hstand.active_nonempty hstand.warden_absCont hstand.warden_nonRedundant
    have hinv_s : Tendsto (fun n : ℕ => 1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const hδ))
    have hinv_n : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    have hbudget_ev : ∀ᶠ n in atTop, GForm WZ x0 (bVec (π_seq n)) ≤ 3 := by
      obtain ⟨_, _, C3, _, hbd⟩ := lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstand.active_nonempty
        hstand.warden_absCont hstand.warden_nonRedundant hδ
      have hsmall : ∀ᶠ n in atTop, C3 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
        ((by simpa using hinv_n.const_mul C3 : Tendsto (fun n : ℕ => C3 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0))).eventually
          (Iic_mem_nhds one_pos)
      filter_upwards [hsmall] with n hn
      have hbeq : bVec (π_seq n) = (code n).empActiveVec x0 (Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) := by
        rw [(hπ_seq n).2.1]; funext x; exact ((code n).empActiveVec_eq_activeMass_div x0 _ x).symm
      rw [hbeq]
      have := (hbd (n + 1) (Nat.succ_pos n) (code n) (hcov n)).2
      simp only [div_eq_mul_inv] at this hn; linarith
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hbudget_ev
    let Wmax : ℝ := Real.sqrt (3 / c2)
    have hWmax_nn : 0 ≤ Wmax := Real.sqrt_nonneg _
    let m := Fintype.card X + 2
    have hex_θ : ∀ n : ℕ, ∃ θ : ProfileParam X x0 m Wmax,
        bVec (tupleToProfile θ) = bVec (π_seq (n + N0)) ∧
        BFunc W1 x0 (tupleToProfile θ) = BFunc W1 x0 (π_seq (n + N0)) ∧
        BFunc W2 x0 (tupleToProfile θ) = BFunc W2 x0 (π_seq (n + N0)) := by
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
        have hle : (∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2 ≤ 3 / c2 := by rw [le_div_iff₀ hc2_pos]; linarith
        calc ∑ x : Active X x0, bVec (π_seq (n + N0)) x
            = Real.sqrt ((∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg _ x)).symm
          _ ≤ Real.sqrt (3 / c2) := Real.sqrt_le_sqrt hle
      obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstand.active_nonempty hWmax_nn (π_seq (n + N0)) (hπ_seq (n + N0)).1 hsum_w
      exact ⟨θ, hθ_b,
        hθ_g (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
        hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr])⟩
    choose θ hθ using hex_θ
    have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
    obtain ⟨θstar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := θ) (fun _ => Set.mem_univ _)
    have hψ_atTop : Tendsto (fun j => φ j + N0) atTop atTop := (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
    let πstar := tupleToProfile θstar
    have hlimG := (continuous_GForm_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
    have hlimA := (continuous_AFunc_tuple W1 x0).continuousAt.tendsto.comp hφ_lim
    have hlimB1 := (continuous_BFunc_tuple W1 x0 hstand.user1_absCont).continuousAt.tendsto.comp hφ_lim
    have hlimB2 := (continuous_BFunc_tuple W2 x0 hstand.user2_absCont).continuousAt.tendsto.comp hφ_lim
    have herr1_0 : Tendsto (fun n => (code n).err1 W1) atTop (𝓝 0) :=
      squeeze_zero (fun n => (code n).err1_nonneg W1) (fun n => le_add_of_nonneg_right ((code n).err2_nonneg W2)) herr
    have herr2_0 : Tendsto (fun n => (code n).err2 W2) atTop (𝓝 0) :=
      squeeze_zero (fun n => (code n).err2_nonneg W2) (fun n => le_add_of_nonneg_left ((code n).err1_nonneg W1)) herr
    have hG_star : GForm WZ x0 (bVec πstar) ≤ 2 := by
      obtain ⟨_, _, C3, _, hbd⟩ := lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstand.active_nonempty
        hstand.warden_absCont hstand.warden_nonRedundant hδ
      have hRHS : Tendsto (fun j => 2 + C3 * (1 / Real.sqrt ((φ j + N0 + 1 : ℕ) : ℝ))) atTop (𝓝 2) := by
        simpa using tendsto_const_nhds.add ((hinv_n.comp hψ_atTop).const_mul C3)
      refine le_of_tendsto_of_tendsto hlimG hRHS (Filter.Eventually.of_forall fun j => ?_)
      dsimp only [Function.comp_apply]
      have hbeq : bVec (tupleToProfile (θ (φ j))) =
          (code (φ j + N0)).empActiveVec x0 (Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) := by
        rw [(hθ (φ j)).1, (hπ_seq (φ j + N0)).2.1]; funext x
        exact ((code (φ j + N0)).empActiveVec_eq_activeMass_div x0 _ x).symm
      rw [hbeq]
      simpa [div_eq_mul_inv] using (hbd (φ j + N0 + 1) (Nat.succ_pos _) (code (φ j + N0)) (hcov (φ j + N0))).2
    have hL2_star : L2 ≤ BFunc W2 x0 πstar := by
      by_contra hlt; push Not at hlt
      set ε := L2 - BFunc W2 x0 πstar; have hε : 0 < ε := sub_pos.mpr hlt
      have hM2_ev := hrate2 (ε / 4) (by linarith)
      have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
        (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
      have hlimLHS : Tendsto (fun j => (1 - (code (φ j + N0)).err2 W2) * (L2 - ε / 4) -
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop (𝓝 (L2 - ε / 4)) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (herr2_0.comp hψ_atTop)).mul_const (L2 - ε / 4)).sub
          ((hinv_s.comp hψ_atTop).const_mul (Real.log 2))
      have hev : ∀ᶠ j in atTop, (1 - (code (φ j + N0)).err2 W2) * (L2 - ε / 4) -
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) ≤ BFunc W2 x0 (tupleToProfile (θ (φ j))) := by
        filter_upwards [hψ_atTop.eventually hM2_ev, herr2_half] with j hM2j herrj
        set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
        have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
        have h1 : L2 - ε / 4 ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM2j
        have h2 := (hπ_seq (φ j + N0)).2.2.1; rw [← (hθ (φ j)).2.2] at h2
        have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
            ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
            (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
          field_simp [hsj_pos.ne']; ring
        nlinarith [h1, h2, hrew, herrj]
      linarith [le_of_tendsto_of_tendsto hlimLHS hlimB2 hev]
    have hsum_star : L1 + L2 ≤ AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar := by
      by_contra hlt; push Not at hlt
      set ε := L1 + L2 - (AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar)
      have hε : 0 < ε := sub_pos.mpr hlt
      have hM1_ev := hrate1 (ε / 8) (by linarith); have hM2_ev := hrate2 (ε / 8) (by linarith)
      have herr1_half : ∀ᶠ j in atTop, (code (φ j + N0)).err1 W1 ≤ 1 / 2 :=
        (herr1_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
      have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
        (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
      have hlimLHS : Tendsto (fun j =>
          (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / 8) + (1 - (code (φ j + N0)).err2 W2) * (L2 - ε / 8) -
          2 * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop
          (𝓝 ((L1 - ε / 8) + (L2 - ε / 8))) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr1_0.comp hψ_atTop)).mul_const (L1 - ε / 8)
        have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr2_0.comp hψ_atTop)).mul_const (L2 - ε / 8)
        have h3 := (hinv_s.comp hψ_atTop).const_mul (2 * Real.log 2)
        simpa using (h1.add h2).sub h3
      have hev : ∀ᶠ j in atTop,
          (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / 8) + (1 - (code (φ j + N0)).err2 W2) * (L2 - ε / 8) -
          2 * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) ≤
          AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) +
          BFunc W2 x0 (tupleToProfile (θ (φ j))) := by
        filter_upwards [hψ_atTop.eventually hM1_ev, hψ_atTop.eventually hM2_ev, herr1_half, herr2_half] with j hM1j hM2j he1j he2j
        set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
        have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
        have h1 : L1 - ε / 8 ≤ Real.log ((code (φ j + N0)).M1 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM1j
        have h2 : L2 - ε / 8 ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM2j
        have hsum := (hπ_seq (φ j + N0)).2.2.2
        have hAeq : AFunc W1 x0 (tupleToProfile (θ (φ j))) = AFunc W1 x0 (π_seq (φ j + N0)) := by simp only [AFunc, (hθ (φ j)).1]
        rw [← hAeq, ← (hθ (φ j)).2.1, ← (hθ (φ j)).2.2] at hsum
        have hrew : (Real.log ((code (φ j + N0)).M1 : ℝ) + Real.log ((code (φ j + N0)).M2 : ℝ)) / sj -
            ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
             (code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + 2 * Real.log 2) / sj =
            (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) +
            (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) -
            2 * Real.log 2 * (1 / sj) := by field_simp [hsj_pos.ne']; ring
        nlinarith [h1, h2, hsum, hrew, he1j, he2j]
      linarith [le_of_tendsto_of_tendsto hlimLHS ((hlimA.sub hlimB1).add hlimB2) hev]
    -- Pentagon-to-rectangle via `thinProfile`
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
      linarith [BFunc_nonneg W1 x0 hstand.user1_absCont πstar]
    · have hB2_pos : 0 < BFunc W2 x0 πstar := lt_of_le_of_ne (by linarith) (Ne.symm hB20)
      set θr : ℝ := L2 / BFunc W2 x0 πstar
      have hθ0 : 0 ≤ θr := div_nonneg hL2_nn hB2_pos.le
      have hθ1 : θr ≤ 1 := (div_le_one hB2_pos).mpr hL2_star
      let π' := thinProfile θr hθ0 hθ1 πstar
      have hb' : bVec π' = bVec πstar := bVec_thinProfile θr hθ0 hθ1 πstar
      have hA' : AFunc W1 x0 π' = AFunc W1 x0 πstar := by simp only [AFunc, hb']
      have hB1' : BFunc W1 x0 π' = θr * BFunc W1 x0 πstar := BFunc_thinProfile W1 x0 θr hθ0 hθ1 πstar
      have hB2' : BFunc W2 x0 π' = L2 := by rw [BFunc_thinProfile]; exact div_mul_cancel₀ _ hB2_pos.ne'
      have hθB2 : θr * BFunc W2 x0 πstar = L2 := div_mul_cancel₀ _ hB2_pos.ne'
      exact ⟨hL1_nn, hL2_nn, π', by rw [hb']; exact hG_star, by linarith [hC_le_B2 π'],
        by rw [hA', hB1']; nlinarith [hsum_star, hB12, hθ1, hθB2], by rw [hB2']⟩
  -- 2) Achievability: `Rord ⊆ Cdet`
  have hsub_R : Rord W1 W2 WZ x0 ⊆ Cdet W1 W2 WZ x0 δ k := by
    -- Build strict witness `πstar`
    have hπstar : ∃ πstar : Profile X x0,
        GForm WZ x0 (bVec πstar) < 2 ∧
        CFunc WZ x0 πstar < BFunc W2 x0 πstar + k ∧
        EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k := by
      rcases hwit with hk_pos | ⟨⟨pstar, hpstar⟩, ⟨xstar, hxstar⟩⟩
      · exact ⟨[], by simp [GForm, bVec], by simp [CFunc, BFunc]; exact hk_pos,
          by simp [EFunc, AFunc, BFunc, bVec]; exact hk_pos⟩
      · -- Combine a `t = 0` entry on `xstar` with small weight `η` on `pstar`, then scale to `G < 2`!
        set t : ℝ := 1 - pstar.pmf x0
        have ht_pos : 0 < t := by
          by_contra h; push Not at h
          have hp0_le : pstar.pmf x0 ≤ 1 := by
            rw [← pstar.sum_one]; exact Finset.single_le_sum (fun y _ => pstar.nonneg y) (Finset.mem_univ x0)
          have hp0 : pstar.pmf x0 = 1 := le_antisymm hp0_le (by linarith)
          have hpeq : pstar = pointMass x0 := by
            apply probDist_ext; intro x
            by_cases hx : x = x0
            · subst hx; simp [pointMass, hp0]
            · simp only [pointMass, if_neg hx]
              have hle : pstar.pmf x0 + pstar.pmf x ≤ ∑ y : X, pstar.pmf y := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
                linarith [Finset.single_le_sum (fun y _ => pstar.nonneg y) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)]
              rw [pstar.sum_one, hp0] at hle; exact le_antisymm (by linarith) (pstar.nonneg x)
          rw [hpeq] at hpstar
          have h02 : divFunc W2 x0 (pointMass x0) = 0 := by unfold divFunc; rw [outDist_pointMass]; exact klNats_self _
          have h0Z : divFunc WZ x0 (pointMass x0) = 0 := by unfold divFunc; rw [outDist_pointMass]; exact klNats_self _
          linarith
        have ht_le1 : t ≤ 1 := by linarith [pstar.nonneg x0]
        let r : ProbDist (Active X x0) :=
          { pmf := fun x => pstar.pmf x.1 / t
            nonneg := fun x => div_nonneg (pstar.nonneg x.1) ht_pos.le
            sum_one := by
              rw [← Finset.sum_div]
              have hsum : (∑ x : Active X x0, pstar.pmf x.1) = t := by
                have h1 := pstar.sum_one
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)] at h1
                have h2 : (∑ x : Active X x0, pstar.pmf x.1) = ∑ x ∈ Finset.univ.erase x0, pstar.pmf x :=
                  Finset.sum_bij (fun (x : Active X x0) _ => x.1)
                    (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
                    (fun _ _ _ _ h => Subtype.ext h)
                    (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
                linarith
              rw [hsum, div_self ht_pos.ne'] }
        have hmix : activeMix x0 t ht_pos.le ht_le1 r = pstar := by
          apply probDist_ext; intro x
          by_cases hx : x = x0
          · subst hx; simp [activeMix, mixDist, pointMass, embedActive, t]
          · simp only [activeMix, mixDist, pointMass, embedActive, r, if_neg hx, mul_zero, zero_add]
            rw [dif_neg hx]; field_simp [ht_pos.ne']
        let e1 : ProfileEntry X x0 := ⟨1, zero_le_one, 0, le_rfl, zero_le_one, pointMass xstar⟩
        let e2 : ProfileEntry X x0 := ⟨1, zero_le_one, t, ht_pos.le, ht_le1, r⟩
        set gap1 := dFunc W1 x0 xstar.1 - dFunc WZ x0 xstar.1
        have hgap1 : 0 < gap1 := sub_pos.mpr hxstar
        set M2 := |EFunc WZ x0 [e2] - (AFunc W1 x0 [e2] - BFunc W1 x0 [e2] + BFunc W2 x0 [e2])| + 1
        set η := gap1 / (2 * M2)
        have hη0 : 0 < η := div_pos hgap1 (by positivity)
        let π1 : Profile X x0 := [e1] ++ scaleProfile η hη0.le [e2]
        have hG1_nn : 0 ≤ GForm WZ x0 (bVec π1) := by
          unfold GForm; refine Finset.sum_nonneg fun z _ => by split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) (WZ.nonneg x0 z)]
        set γ : ℝ := 1 / (Real.sqrt (GForm WZ x0 (bVec π1)) + 1)
        have hγ0 : 0 < γ := by positivity
        let πstar := scaleProfile γ hγ0.le π1
        refine ⟨πstar, ?_, ?_, ?_⟩
        · have hb : bVec πstar = fun x => γ * bVec π1 x := funext fun x => bVec_scaleProfile γ hγ0.le π1 x
          rw [hb, GForm_smul]
          have hden : 0 < Real.sqrt (GForm WZ x0 (bVec π1)) + 1 := by positivity
          have h1 : γ ^ 2 * GForm WZ x0 (bVec π1) < 1 := by
            dsimp only [γ]; rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_lt_one (sq_pos_of_pos hden)]
            nlinarith [Real.sqrt_nonneg (GForm WZ x0 (bVec π1)), Real.sq_sqrt hG1_nn]
          linarith
        · unfold CFunc
          simp only [πstar, π1, BFunc_scaleProfile, BFunc_append]
          have hB0_2 : BFunc W2 x0 [e1] = 0 := by simp [e1, BFunc, divRatio]
          have hB0_Z : BFunc WZ x0 [e1] = 0 := by simp [e1, BFunc, divRatio]
          have hlt2 : BFunc WZ x0 [e2] < BFunc W2 x0 [e2] := by
            simp only [e2, BFunc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
            unfold divRatio; rw [if_neg ht_pos.ne', if_neg ht_pos.ne', hmix]
            exact div_lt_div_of_pos_right hpstar ht_pos
          rw [hB0_2, hB0_Z]; nlinarith [mul_pos hγ0 hη0]
        · simp only [πstar, π1, EFunc_scaleProfile, EFunc_append, AFunc_scaleProfile, AFunc_append,
            BFunc_scaleProfile, BFunc_append]
          have hA1 : AFunc W1 x0 [e1] = dFunc W1 x0 xstar.1 := by unfold AFunc bVec dFunc; simp [e1, pointMass]
          have hE1 : EFunc WZ x0 [e1] = dFunc WZ x0 xstar.1 := by unfold EFunc bVec dFunc; simp [e1, pointMass]
          have hB11 : BFunc W1 x0 [e1] = 0 := by simp [e1, BFunc, divRatio]
          have hB21 : BFunc W2 x0 [e1] = 0 := by simp [e1, BFunc, divRatio]
          rw [hA1, hE1, hB11, hB21]
          have hηM : η * (EFunc WZ x0 [e2] - (AFunc W1 x0 [e2] - BFunc W1 x0 [e2] + BFunc W2 x0 [e2])) ≤ gap1 / 2 := by
            have hle : EFunc WZ x0 [e2] - (AFunc W1 x0 [e2] - BFunc W1 x0 [e2] + BFunc W2 x0 [e2]) ≤ M2 := by
              dsimp only [M2]; linarith [le_abs_self (EFunc WZ x0 [e2] - (AFunc W1 x0 [e2] - BFunc W1 x0 [e2] + BFunc W2 x0 [e2]))]
            have hM2_pos : 0 < M2 := by positivity
            calc η * (EFunc WZ x0 [e2] - (AFunc W1 x0 [e2] - BFunc W1 x0 [e2] + BFunc W2 x0 [e2]))
                ≤ η * M2 := mul_le_mul_of_nonneg_left hle hη0.le
              _ = gap1 / 2 := by dsimp only [η]; field_simp [hM2_pos.ne']
          nlinarith [hγ0, hgap1, hk]
    obtain ⟨πstar, hG_s, hC_s, hE_s⟩ := hπstar
    rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, π, hG, hL1, hL2⟩
    by_cases hE_ok : EFunc WZ x0 π ≤ AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k
    · exact Cdet_downwardClosed W1 W2 WZ x0 δ k
        (strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk π πstar hG
          (by linarith [hC_le_B2 π]) hE_ok hG_s hC_s hE_s)
        hL1_nn hL2_nn hL1 hL2
    · -- Pure-active replacement `πhat` with `q = B2(π) / H`, `H = d2 · b(π)`!
      push Not at hE_ok
      set H := AFunc W2 x0 π
      have hB2_le_H : BFunc W2 x0 π ≤ H := BFunc_le_AFunc W2 x0 hstand.user2_absCont π
      have hE_le_H : EFunc WZ x0 π ≤ H := by
        unfold EFunc H AFunc
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (bVec_nonneg π x)
        have h1 := hDZ2 (pointMass x.1)
        unfold divFunc at h1; rw [outDist_pointMass, outDist_pointMass] at h1; exact h1
      have hH_le_A : H ≤ AFunc W1 x0 π := by
        unfold H AFunc
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (bVec_nonneg π x)
        have h1 := hD21 (pointMass x.1)
        unfold divFunc at h1; rw [outDist_pointMass, outDist_pointMass] at h1; exact h1
      have hH_pos : 0 < H := by
        have h1 : 0 ≤ AFunc W1 x0 π - BFunc W1 x0 π := sub_nonneg.mpr (BFunc_le_AFunc W1 x0 hstand.user1_absCont π)
        have h2 : 0 ≤ BFunc W2 x0 π := BFunc_nonneg W2 x0 hstand.user2_absCont π
        linarith
      set q := BFunc W2 x0 π / H
      have hq0 : 0 ≤ q := div_nonneg (BFunc_nonneg W2 x0 hstand.user2_absCont π) hH_pos.le
      have hq1 : q ≤ 1 := (div_le_one hH_pos).mpr hB2_le_H
      let π1_pure : Profile X x0 := (Finset.univ : Finset (Active X x0)).toList.map fun x =>
        { w := q * bVec π x, w_nonneg := mul_nonneg hq0 (bVec_nonneg π x),
          t := 1, t_nonneg := zero_le_one, t_le_one := le_rfl, r := pointMass x }
      let π0_pure : Profile X x0 := (Finset.univ : Finset (Active X x0)).toList.map fun x =>
        { w := (1 - q) * bVec π x, w_nonneg := mul_nonneg (sub_nonneg.mpr hq1) (bVec_nonneg π x),
          t := 0, t_nonneg := le_rfl, t_le_one := zero_le_one, r := pointMass x }
      let πhat : Profile X x0 := π1_pure ++ π0_pure
      have hb_hat : bVec πhat = bVec π := by
        funext x
        rw [bVec_append]; dsimp only
        have h1 : bVec π1_pure x = q * bVec π x := by
          unfold bVec; simp only [π1_pure, List.map_map]
          have hsum_f : ((Finset.univ : Finset (Active X x0)).toList.map fun a => q * bVec π a * (pointMass a).pmf x).sum =
              ∑ a : Active X x0, q * bVec π a * (pointMass a).pmf x := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          change ((Finset.univ : Finset (Active X x0)).toList.map fun a => q * bVec π a * (pointMass a).pmf x).sum = _
          rw [hsum_f]; simp [pointMass, bVec]
        have h0 : bVec π0_pure x = (1 - q) * bVec π x := by
          unfold bVec; simp only [π0_pure, List.map_map]
          have hsum_f : ((Finset.univ : Finset (Active X x0)).toList.map fun a => (1 - q) * bVec π a * (pointMass a).pmf x).sum =
              ∑ a : Active X x0, (1 - q) * bVec π a * (pointMass a).pmf x := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          change ((Finset.univ : Finset (Active X x0)).toList.map fun a => (1 - q) * bVec π a * (pointMass a).pmf x).sum = _
          rw [hsum_f]; simp [pointMass, bVec]
        rw [h1, h0]; ring
      have hB1_hat : BFunc W1 x0 πhat = q * AFunc W1 x0 π := by
        rw [BFunc_append]
        have h0 : BFunc W1 x0 π0_pure = 0 := by
          unfold BFunc; simp only [π0_pure, List.map_map]
          have : ∀ l : List (Active X x0),
              (l.map fun a => (1 - q) * bVec π a * divRatio W1 x0 0 le_rfl zero_le_one (pointMass a)).sum = 0 := fun l => by
            induction l with | nil => simp | cons a tl ih => simp [divRatio]
          exact this _
        have h1 : BFunc W1 x0 π1_pure = q * AFunc W1 x0 π := by
          unfold BFunc AFunc; simp only [π1_pure, List.map_map]
          have hsum_f : ((Finset.univ : Finset (Active X x0)).toList.map fun a =>
              q * bVec π a * divRatio W1 x0 1 zero_le_one le_rfl (pointMass a)).sum =
              ∑ a : Active X x0, q * bVec π a * divRatio W1 x0 1 zero_le_one le_rfl (pointMass a) := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          change ((Finset.univ : Finset (Active X x0)).toList.map fun a =>
              q * bVec π a * divRatio W1 x0 1 zero_le_one le_rfl (pointMass a)).sum = _
          rw [hsum_f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hr : divRatio W1 x0 1 zero_le_one le_rfl (pointMass a) = klNats (dmcRow W1 a.1) (dmcRow W1 x0) := by
            unfold divRatio; rw [if_neg one_ne_zero, div_one]
            have hpm : activeMix x0 1 zero_le_one le_rfl (pointMass a) = pointMass a.1 := by
              apply probDist_ext; intro y
              by_cases hy : y = x0
              · subst hy; simp [activeMix, mixDist, pointMass, embedActive, a.2.symm]
              · simp [activeMix, mixDist, pointMass, embedActive, hy, Subtype.ext_iff]
            unfold divFunc; rw [hpm, outDist_pointMass]
          rw [hr]; unfold dFunc; ring
        rw [h1, h0, add_zero]
      have hB2_hat : BFunc W2 x0 πhat = BFunc W2 x0 π := by
        rw [BFunc_append]
        have h0 : BFunc W2 x0 π0_pure = 0 := by
          unfold BFunc; simp only [π0_pure, List.map_map]
          have : ∀ l : List (Active X x0),
              (l.map fun a => (1 - q) * bVec π a * divRatio W2 x0 0 le_rfl zero_le_one (pointMass a)).sum = 0 := fun l => by
            induction l with | nil => simp | cons a tl ih => simp [divRatio]
          exact this _
        have h1 : BFunc W2 x0 π1_pure = q * H := by
          unfold BFunc H AFunc; simp only [π1_pure, List.map_map]
          have hsum_f : ((Finset.univ : Finset (Active X x0)).toList.map fun a =>
              q * bVec π a * divRatio W2 x0 1 zero_le_one le_rfl (pointMass a)).sum =
              ∑ a : Active X x0, q * bVec π a * divRatio W2 x0 1 zero_le_one le_rfl (pointMass a) := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          change ((Finset.univ : Finset (Active X x0)).toList.map fun a =>
              q * bVec π a * divRatio W2 x0 1 zero_le_one le_rfl (pointMass a)).sum = _
          rw [hsum_f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hr : divRatio W2 x0 1 zero_le_one le_rfl (pointMass a) = klNats (dmcRow W2 a.1) (dmcRow W2 x0) := by
            unfold divRatio; rw [if_neg one_ne_zero, div_one]
            have hpm : activeMix x0 1 zero_le_one le_rfl (pointMass a) = pointMass a.1 := by
              apply probDist_ext; intro y
              by_cases hy : y = x0
              · subst hy; simp [activeMix, mixDist, pointMass, embedActive, a.2.symm]
              · simp [activeMix, mixDist, pointMass, embedActive, hy, Subtype.ext_iff]
            unfold divFunc; rw [hpm, outDist_pointMass]
          rw [hr]; unfold dFunc; ring
        rw [h1, h0, add_zero]; exact div_mul_cancel₀ _ hH_pos.ne'
      have hA_hat : AFunc W1 x0 πhat = AFunc W1 x0 π := by simp only [AFunc, hb_hat]
      have hE_hat : EFunc WZ x0 πhat = EFunc WZ x0 π := by simp only [EFunc, hb_hat]
      have hqH : q * H = BFunc W2 x0 π := div_mul_cancel₀ _ hH_pos.ne'
      have hA1_hat_ge : AFunc W1 x0 π - BFunc W1 x0 π ≤ AFunc W1 x0 πhat - BFunc W1 x0 πhat := by
        rw [hA_hat, hB1_hat]
        have h1 : (1 - q) * H ≤ (1 - q) * AFunc W1 x0 π := mul_le_mul_of_nonneg_left hH_le_A (sub_nonneg.mpr hq1)
        linarith
      have hE_hat_ok : EFunc WZ x0 πhat ≤ AFunc W1 x0 πhat - BFunc W1 x0 πhat + BFunc W2 x0 πhat + k := by
        rw [hE_hat, hA_hat, hB1_hat, hB2_hat]
        have h1 : (1 - q) * H ≤ (1 - q) * AFunc W1 x0 π := mul_le_mul_of_nonneg_left hH_le_A (sub_nonneg.mpr hq1)
        linarith
      have hdom := strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk πhat πstar
        (by rw [hb_hat]; exact hG) (by linarith [hC_le_B2 πhat]) hE_hat_ok hG_s hC_s hE_s
      exact Cdet_downwardClosed W1 W2 WZ x0 δ k hdom hL1_nn hL2_nn (by linarith) (by rw [hB2_hat]; exact hL2)
  have h1 := Cdet_subset_Cstoch W1 W2 WZ x0 δ k
  exact ⟨Set.Subset.antisymm (h1.trans hstoch_sub) hsub_R, Set.Subset.antisymm hstoch_sub (hsub_R.trans h1)⟩

end Theorem6Complementary

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
