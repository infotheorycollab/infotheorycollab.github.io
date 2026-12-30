import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Theorems4And5

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Theorem6Complementary

variable {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Proportional-divergence deterministic covert capacity region (eq. (31)). -/
def Rprop (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (c k : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ ∃ π : Profile X x0,
      GForm WZ x0 (bVec π) ≤ 2 ∧
      CFunc WZ x0 π ≤ BFunc W2 x0 π + k ∧
      q.2 ≤ BFunc W2 x0 π ∧
      q.1 + c * q.2 ≤ AFunc W1 x0 π ∧
      EFunc WZ x0 π ≤ AFunc W1 x0 π - (c - 1) * q.2 + k }

/-- Pointwise-ordered covert capacity region (eq. (32)). -/
def Rord (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ ∃ π : Profile X x0,
      GForm WZ x0 (bVec π) ≤ 2 ∧
      q.1 ≤ AFunc W1 x0 π - BFunc W1 x0 π ∧
      q.2 ≤ BFunc W2 x0 π }

/-- `Rprop` is closed under standing assumptions (via 3-channel Carathéodory + `ProfileParam` compactness). -/
lemma isClosed_Rprop (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0) (c k : ℝ) :
    IsClosed (Rprop W1 W2 WZ x0 c k) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u q hu hlim
  obtain ⟨c2, hc2_pos, hcoerc⟩ :=
    lemma2_GForm_coercive WZ x0 hstand.active_nonempty hstand.warden_absCont hstand.warden_nonRedundant
  let Wmax : ℝ := Real.sqrt (2 / c2)
  have hWmax_nn : 0 ≤ Wmax := Real.sqrt_nonneg _
  let m := Fintype.card X + 1
  have hex_θ : ∀ n : ℕ, ∃ θ : ProfileParam X x0 m Wmax,
      GForm WZ x0 (bVec (tupleToProfile θ)) ≤ 2 ∧
      CFunc WZ x0 (tupleToProfile θ) ≤ BFunc W2 x0 (tupleToProfile θ) + k ∧
      (u n).2 ≤ BFunc W2 x0 (tupleToProfile θ) ∧
      (u n).1 + c * (u n).2 ≤ AFunc W1 x0 (tupleToProfile θ) ∧
      EFunc WZ x0 (tupleToProfile θ) ≤ AFunc W1 x0 (tupleToProfile θ) - (c - 1) * (u n).2 + k := by
    intro n
    rcases hu n with ⟨_, _, π, hG, hC, hL2, hsum, hE⟩
    obtain ⟨π', hlen, hb_eq, hB2_eq, hC_eq⟩ := lemma2_caratheodory_three W2 WZ x0 π
    have hsum_w : (π'.map fun e => e.w).sum ≤ Wmax := by
      have hsum_eq : (π'.map fun e => e.w).sum = ∑ x : Active X x0, bVec π' x := by
        generalize π' = π0
        induction π0 with
        | nil => simp [bVec]
        | cons e l ih =>
          simp only [bVec, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
            ProbDist.sum_one, mul_one] at ih ⊢; linarith
      rw [hsum_eq, hb_eq]
      have hsq := hcoerc (bVec π) (fun x => bVec_nonneg _ x)
      have hle : (∑ x : Active X x0, bVec π x) ^ 2 ≤ 2 / c2 := by rw [le_div_iff₀ hc2_pos]; linarith
      calc ∑ x : Active X x0, bVec π x
          = Real.sqrt ((∑ x : Active X x0, bVec π x) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg _ x)).symm
        _ ≤ Real.sqrt (2 / c2) := Real.sqrt_le_sqrt hle
    obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstand.active_nonempty hWmax_nn π' hlen hsum_w
    have hB2_t : BFunc W2 x0 (tupleToProfile θ) = BFunc W2 x0 π :=
      (hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr])).trans hB2_eq
    have hC_t : CFunc WZ x0 (tupleToProfile θ) = CFunc WZ x0 π :=
      (hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr])).trans hC_eq
    have hA_t : AFunc W1 x0 (tupleToProfile θ) = AFunc W1 x0 π := by simp only [AFunc, hθ_b, hb_eq]
    have hE_t : EFunc WZ x0 (tupleToProfile θ) = EFunc WZ x0 π := by simp only [EFunc, hθ_b, hb_eq]
    exact ⟨θ, by rw [hθ_b, hb_eq]; exact hG, by rw [hC_t, hB2_t]; exact hC,
      by rw [hB2_t]; exact hL2, by rw [hA_t]; exact hsum, by rw [hE_t, hA_t]; exact hE⟩
  choose θ hθ using hex_θ
  have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
  obtain ⟨θstar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := θ) (fun _ => Set.mem_univ _)
  have hlim1 : Tendsto (fun j => (u (φ j)).1) atTop (𝓝 q.1) := (continuous_fst.continuousAt.tendsto.comp hlim).comp hφ_mono.tendsto_atTop
  have hlim2 : Tendsto (fun j => (u (φ j)).2) atTop (𝓝 q.2) := (continuous_snd.continuousAt.tendsto.comp hlim).comp hφ_mono.tendsto_atTop
  let πstar := tupleToProfile θstar
  have hlimG := (continuous_GForm_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
  have hlimA := (continuous_AFunc_tuple W1 x0).continuousAt.tendsto.comp hφ_lim
  have hlimE := (continuous_AFunc_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
  have hlimB2 := (continuous_BFunc_tuple W2 x0 hstand.user2_absCont).continuousAt.tendsto.comp hφ_lim
  have hlimBZ := (continuous_BFunc_tuple WZ x0 hstand.warden_absCont).continuousAt.tendsto.comp hφ_lim
  refine ⟨ge_of_tendsto hlim1 (Filter.Eventually.of_forall fun j => (hu (φ j)).1),
    ge_of_tendsto hlim2 (Filter.Eventually.of_forall fun j => (hu (φ j)).2.1),
    πstar,
    le_of_tendsto hlimG (Filter.Eventually.of_forall fun j => (hθ (φ j)).1),
    le_of_tendsto_of_tendsto hlimBZ (hlimB2.add tendsto_const_nhds) (Filter.Eventually.of_forall fun j => (hθ (φ j)).2.1),
    le_of_tendsto_of_tendsto hlim2 hlimB2 (Filter.Eventually.of_forall fun j => (hθ (φ j)).2.2.1),
    le_of_tendsto_of_tendsto (hlim1.add (hlim2.const_mul c)) hlimA (Filter.Eventually.of_forall fun j => (hθ (φ j)).2.2.2.1),
    le_of_tendsto_of_tendsto hlimE ((hlimA.sub (hlim2.const_mul (c - 1))).add tendsto_const_nhds)
      (Filter.Eventually.of_forall fun j => (hθ (φ j)).2.2.2.2)⟩

private lemma prop_F1_ge_cF2
    (W1 : DMC X Y1) (W2 : DMC X Y2) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    {c : ℝ} (hc : 1 ≤ c) (hprop : ∀ p : ProbDist X, divFunc W1 x0 p = c * divFunc W2 x0 p)
    {n : ℕ} (code : StochBCCode X Y1 Y2 n) :
    c * code.condDivF W2 x0 ≤ code.condDivF W1 x0 := by
  have htel := theorem1_hybrid_telescope code W2 W1 x0 hac2 hac1
  have hsub : (∑ i : Fin _, ∑ t : Fin code.M2 × Fin code.KS, ∑ u : ContextOut Y2 Y1 _ i,
        code.tDist.pmf t * contextProb code W2 W1 i t u *
          (divFunc W2 x0 (hybridPosterior code W2 W1 x0 i t u) -
           divFunc W1 x0 (hybridPosterior code W2 W1 x0 i t u))) =
      -((c - 1) * (∑ i : Fin _, ∑ t : Fin code.M2 × Fin code.KS, ∑ u : ContextOut Y2 Y1 _ i,
        code.tDist.pmf t * contextProb code W2 W1 i t u *
          divFunc W2 x0 (hybridPosterior code W2 W1 x0 i t u))) := by
    rw [← neg_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [hprop]; ring
  have hge := mul_le_mul_of_nonneg_left htel.2 (sub_nonneg.mpr hc)
  linarith [htel.1, hsub, hge]

private lemma prop_conv_stoch
  (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
  (hstand : StandingAssumptions W1 W2 WZ x0)
  {c δ k : ℝ} (hc : 1 ≤ c) (hprop : ∀ p : ProbDist X, divFunc W1 x0 p = c * divFunc W2 x0 p)
  (hδ : 0 < δ) {L1 L2 : ℝ} (hach : AchievableStoch W1 W2 WZ x0 δ k L1 L2) :
  ∃ π : Profile X x0,
    GForm WZ x0 (bVec π) ≤ 2 ∧ CFunc WZ x0 π ≤ BFunc W2 x0 π + k ∧
    L2 ≤ BFunc W2 x0 π ∧ L1 + c * L2 ≤ AFunc W1 x0 π := by
  have hF1_ge_cF2 : ∀ {n : ℕ} (code : StochBCCode X Y1 Y2 n),
    c * code.condDivF W2 x0 ≤ code.condDivF W1 x0 := fun code =>
  prop_F1_ge_cF2 W1 W2 x0 hstand.user1_absCont hstand.user2_absCont hc hprop code
  rcases hach with ⟨hL1_nn, hL2_nn, code, _, hkey, herr, hcov, hrate1, hrate2⟩
  -- Use `empiricalProfile (code n) W2 WZ x0 s` + 3-channel Carathéodory
  have hseq : ∀ n : ℕ, ∃ π : Profile X x0,
      π.length ≤ Fintype.card X + 1 ∧
      bVec π = (fun x : Active X x0 => (code n).activeMass x0 x.1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
      Real.log ((code n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
        ((code n).err2 W2 * Real.log ((code n).M2 : ℝ) + Real.log 2) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
          BFunc W2 x0 π ∧
      BFunc WZ x0 π ≤ BFunc W2 x0 π +
        (entNats (code n).keyDist + δ + (code n).err2 W2 * Real.log ((code n).M2 : ℝ) + Real.log 2) /
          Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ∧
      (Real.log ((code n).M1 : ℝ) + c * Real.log ((code n).M2 : ℝ)) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
        ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + c * ((code n).err2 W2 * Real.log ((code n).M2 : ℝ)) + (1 + c) * Real.log 2) /
          Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
          AFunc W1 x0 π := by
    intro n
    set s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
    let π0 := empiricalProfile (code n) W2 WZ x0 hs_pos
    obtain ⟨π, hlen, hb_eq, hB2_eq, hC_eq⟩ := lemma2_caratheodory_three W2 WZ x0 π0
    have hb0 : bVec π = fun x => (code n).activeMass x0 x.1 / s := by
      rw [hb_eq, empiricalProfile_bVec]; funext x; exact (code n).empActiveVec_eq_activeMass_div x0 s x
    have hB2_0 : s * BFunc W2 x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS,
        ∑ u : ContextOut Y2 Z (n + 1) i,
          (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u *
            divFunc W2 x0 (hybridPosterior (code n) W2 WZ x0 i t u) := by
      rw [hB2_eq, empiricalProfile_BFunc (code n) W2 WZ x0 hs_pos W2]; field_simp [hs_pos.ne']
    have hCZ_0 : s * BFunc WZ x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS,
        ∑ u : ContextOut Y2 Z (n + 1) i,
          (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u *
            divFunc WZ x0 (hybridPosterior (code n) W2 WZ x0 i t u) := by
      rw [show BFunc WZ x0 π = CFunc WZ x0 π from rfl, hC_eq]
      change s * BFunc WZ x0 π0 = _
      rw [empiricalProfile_BFunc (code n) W2 WZ x0 hs_pos WZ]; field_simp [hs_pos.ne']
    have hF2_low := lemma3_F2_lower (code n) W2 x0 hstand.user2_absCont
    have hFZ_up : (code n).condDivF WZ x0 ≤ Real.log ((code n).M2 : ℝ) + entNats (code n).keyDist + δ :=
      (lemma3_FZ_upper (code n) WZ x0 hstand.warden_absCont).trans (by linarith [hcov n])
    have hF1_up : Real.log ((code n).M1 : ℝ) - ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + Real.log 2) ≤
        s * AFunc W1 x0 π - (code n).condDivF W1 x0 := by
      have h := lemma3_m1_F1_upper (code n) W1 x0 hstand.user1_absCont hs_pos
      have heq : (∑ x : Active X x0, (code n).empActiveVec x0 s x * dFunc W1 x0 x.1) = AFunc W1 x0 π := by
        unfold AFunc; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hb0, (code n).empActiveVec_eq_activeMass_div x0 s x]
      rwa [heq] at h
    have htel := theorem1_hybrid_telescope (code n) W2 WZ x0 hstand.user2_absCont hstand.warden_absCont
    have hFc := hF1_ge_cF2 (code n)
    have hCZ_sub : s * BFunc WZ x0 π - s * BFunc W2 x0 π = (code n).condDivF WZ x0 - (code n).condDivF W2 x0 := by
      rw [hCZ_0, hB2_0]
      have hsub : (∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u * divFunc WZ x0 (hybridPosterior (code n) W2 WZ x0 i t u)) -
          (∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u * divFunc W2 x0 (hybridPosterior (code n) W2 WZ x0 i t u)) =
          -(∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u *
              (divFunc W2 x0 (hybridPosterior (code n) W2 WZ x0 i t u) -
               divFunc WZ x0 (hybridPosterior (code n) W2 WZ x0 i t u))) := by
        simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; congr 1; ext i; congr 1; ext t; congr 1; ext u; ring
      rw [hsub, ← htel.1]; ring
    refine ⟨π, hlen, hb0, ?_, ?_, ?_⟩
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
      linarith [hF2_low, htel.2, hB2_0]
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_add, mul_div_cancel₀ _ hs_pos.ne']
      linarith [hF2_low, hFZ_up, hCZ_sub]
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
      nlinarith [hF1_up, hF2_low, hFc, hc]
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
  let m := Fintype.card X + 1
  have hex_θ : ∀ n : ℕ, ∃ θ : ProfileParam X x0 m Wmax,
      bVec (tupleToProfile θ) = bVec (π_seq (n + N0)) ∧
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
      have hle : (∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2 ≤ 3 / c2 := by rw [le_div_iff₀ hc2_pos]; linarith
      calc ∑ x : Active X x0, bVec (π_seq (n + N0)) x
          = Real.sqrt ((∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg _ x)).symm
        _ ≤ Real.sqrt (3 / c2) := Real.sqrt_le_sqrt hle
    obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstand.active_nonempty hWmax_nn (π_seq (n + N0)) (hπ_seq (n + N0)).1 hsum_w
    exact ⟨θ, hθ_b,
      hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
      hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr])⟩
  choose θ hθ using hex_θ
  have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
  obtain ⟨θstar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := θ) (fun _ => Set.mem_univ _)
  have hψ_atTop : Tendsto (fun j => φ j + N0) atTop atTop := (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
  let πstar := tupleToProfile θstar
  have hlimG := (continuous_GForm_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
  have hlimA := (continuous_AFunc_tuple W1 x0).continuousAt.tendsto.comp hφ_lim
  have hlimB2 := (continuous_BFunc_tuple W2 x0 hstand.user2_absCont).continuousAt.tendsto.comp hφ_lim
  have hlimBZ := (continuous_BFunc_tuple WZ x0 hstand.warden_absCont).continuousAt.tendsto.comp hφ_lim
  have herr1_0 : Tendsto (fun n => (code n).err1 W1) atTop (𝓝 0) :=
    squeeze_zero (fun n => (code n).err1_nonneg W1) (fun n => le_add_of_nonneg_right ((code n).err2_nonneg W2)) herr
  have herr2_0 : Tendsto (fun n => (code n).err2 W2) atTop (𝓝 0) :=
    squeeze_zero (fun n => (code n).err2_nonneg W2) (fun n => le_add_of_nonneg_left ((code n).err1_nonneg W1)) herr
  refine ⟨πstar, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, _, C3, _, hbd⟩ := lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstand.active_nonempty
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
  · unfold CFunc
    by_contra hlt; push Not at hlt
    set ε := BFunc WZ x0 πstar - (BFunc W2 x0 πstar + k)
    have hε : 0 < ε := sub_pos.mpr hlt
    have hkey_ev := hkey (ε / 2) (by linarith)
    have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimRHS : Tendsto (fun j => BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
        (δ + Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)))) atTop
        (𝓝 (BFunc W2 x0 πstar + (k + ε / 2))) := by
      have h2 := (hinv_s.comp hψ_atTop).const_mul (δ + Real.log 2)
      have h3 := (hinv_s.comp hψ_atTop).const_mul (Real.log 2)
      have h4 := ((herr2_0.comp hψ_atTop).const_mul 2).mul (hlimB2.add h3)
      simpa using ((hlimB2.add tendsto_const_nhds).add h2).add h4
    have hev : ∀ᶠ j in atTop, BFunc WZ x0 (tupleToProfile (θ (φ j))) ≤
        BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
        (δ + Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) := by
      filter_upwards [hψ_atTop.eventually hkey_ev, herr2_half] with j hkj herrj
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h2 := (hπ_seq (φ j + N0)).2.2.1
      have h3 := (hπ_seq (φ j + N0)).2.2.2.1
      rw [← (hθ (φ j)).2.1] at h2 h3; rw [← (hθ (φ j)).2.2] at h3
      have hM2_nn : 0 ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (code (φ j + N0)).hM2)) hsj_pos.le
      have hM2_le : Real.log ((code (φ j + N0)).M2 : ℝ) / sj ≤
          2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
        have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
            ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
            (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
          field_simp [hsj_pos.ne']; ring
        nlinarith [h2, hrew, herrj, hM2_nn]
      have hmul := mul_le_mul_of_nonneg_left hM2_le ((code (φ j + N0)).err2_nonneg W2)
      have hkeyj : entNats (code (φ j + N0)).keyDist / sj ≤ k + ε / 2 := (div_le_iff₀ hsj_pos).mpr hkj
      have hrew3 : (entNats (code (φ j + N0)).keyDist + δ + (code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
          entNats (code (φ j + N0)).keyDist / sj + (δ + Real.log 2) * (1 / sj) +
            (code (φ j + N0)).err2 W2 * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) := by
        field_simp [hsj_pos.ne']; ring
      linarith [h3, hrew3, hkeyj, hmul]
    linarith [le_of_tendsto_of_tendsto hlimBZ hlimRHS hev]
  · by_contra hlt; push Not at hlt
    set ε := L2 - BFunc W2 x0 πstar
    have hε : 0 < ε := sub_pos.mpr hlt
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
      have h2 := (hπ_seq (φ j + N0)).2.2.1; rw [← (hθ (φ j)).2.1] at h2
      have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
          ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
          (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
        field_simp [hsj_pos.ne']; ring
      nlinarith [h1, h2, hrew, herrj]
    linarith [le_of_tendsto_of_tendsto hlimLHS hlimB2 hev]
  · by_contra hlt; push Not at hlt
    set ε := L1 + c * L2 - AFunc W1 x0 πstar
    have hε : 0 < ε := sub_pos.mpr hlt
    have hM1_ev := hrate1 (ε / (4 * (1 + c))) (by positivity)
    have hM2_ev := hrate2 (ε / (4 * (1 + c))) (by positivity)
    have herr1_half : ∀ᶠ j in atTop, (code (φ j + N0)).err1 W1 ≤ 1 / 2 :=
      (herr1_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimLHS : Tendsto (fun j =>
        (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / (4 * (1 + c))) +
        c * ((1 - (code (φ j + N0)).err2 W2) * (L2 - ε / (4 * (1 + c)))) -
        (1 + c) * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop
        (𝓝 ((L1 - ε / (4 * (1 + c))) + c * (L2 - ε / (4 * (1 + c))))) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr1_0.comp hψ_atTop)).mul_const (L1 - ε / (4 * (1 + c)))
      have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (herr2_0.comp hψ_atTop)).mul_const (L2 - ε / (4 * (1 + c)))).const_mul c
      have h3 := (hinv_s.comp hψ_atTop).const_mul ((1 + c) * Real.log 2)
      simpa using (h1.add h2).sub h3
    have hev : ∀ᶠ j in atTop,
        (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / (4 * (1 + c))) +
        c * ((1 - (code (φ j + N0)).err2 W2) * (L2 - ε / (4 * (1 + c)))) -
        (1 + c) * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) ≤
        AFunc W1 x0 (tupleToProfile (θ (φ j))) := by
      filter_upwards [hψ_atTop.eventually hM1_ev, hψ_atTop.eventually hM2_ev, herr1_half, herr2_half] with j hM1j hM2j he1j he2j
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h1 : L1 - ε / (4 * (1 + c)) ≤ Real.log ((code (φ j + N0)).M1 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM1j
      have h2 : L2 - ε / (4 * (1 + c)) ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM2j
      have hsum := (hπ_seq (φ j + N0)).2.2.2.2
      have hAeq : AFunc W1 x0 (tupleToProfile (θ (φ j))) = AFunc W1 x0 (π_seq (φ j + N0)) := by
        simp only [AFunc, (hθ (φ j)).1]
      rw [← hAeq] at hsum
      have hrew : (Real.log ((code (φ j + N0)).M1 : ℝ) + c * Real.log ((code (φ j + N0)).M2 : ℝ)) / sj -
          ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
           c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj =
          (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) +
          c * ((1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) -
          (1 + c) * Real.log 2 * (1 / sj) := by
        field_simp [hsj_pos.ne']; ring
      have hsum' : (Real.log ((code (φ j + N0)).M1 : ℝ) + c * Real.log ((code (φ j + N0)).M2 : ℝ)) / sj -
          ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
           c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj ≤
          AFunc W1 x0 (tupleToProfile (θ (φ j))) := hsum
      rw [hrew] at hsum'
      have hm1 : (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / (4 * (1 + c))) ≤
          (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have hm2 : c * ((1 - (code (φ j + N0)).err2 W2) * (L2 - ε / (4 * (1 + c)))) ≤
          c * ((1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) (by linarith)
      linarith
    have hle := le_of_tendsto_of_tendsto hlimLHS hlimA hev
    have hsimp : (L1 - ε / (4 * (1 + c))) + c * (L2 - ε / (4 * (1 + c))) = L1 + c * L2 - ε / 4 := by
      have h1c : (1 + c) ≠ 0 := by linarith
      field_simp [h1c]; ring
    linarith

private lemma prop_conv_det
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    {c δ k : ℝ} (hc : 1 ≤ c) (hprop : ∀ p : ProbDist X, divFunc W1 x0 p = c * divFunc W2 x0 p)
    (hδ : 0 < δ) :
    Cdet W1 W2 WZ x0 δ k ⊆ Rprop W1 W2 WZ x0 c k := by
  have hF1_ge_cF2 : ∀ {n : ℕ} (code : StochBCCode X Y1 Y2 n),
  c * code.condDivF W2 x0 ≤ code.condDivF W1 x0 := fun code =>
    prop_F1_ge_cF2 W1 W2 x0 hstand.user1_absCont hstand.user2_absCont hc hprop code
  refine closure_minimal ?_ (isClosed_Rprop W1 W2 WZ x0 hstand c k)
  rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, dcode, _, hkey, herr, hcov, hrate1, hrate2⟩
  let code := fun n => (dcode n).toStoch
  have hseq : ∀ n : ℕ, ∃ π : Profile X x0,
      π.length ≤ Fintype.card X + 1 ∧
      bVec π = (fun x : Active X x0 => (code n).activeMass x0 x.1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
      Real.log ((code n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
        ((code n).err2 W2 * Real.log ((code n).M2 : ℝ) + Real.log 2) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
          BFunc W2 x0 π ∧
      BFunc WZ x0 π ≤ BFunc W2 x0 π +
        (entNats (code n).keyDist + δ + (code n).err2 W2 * Real.log ((code n).M2 : ℝ) + Real.log 2) /
          Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ∧
      (Real.log ((code n).M1 : ℝ) + c * Real.log ((code n).M2 : ℝ)) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
        ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + c * ((code n).err2 W2 * Real.log ((code n).M2 : ℝ)) + (1 + c) * Real.log 2) /
          Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
          AFunc W1 x0 π ∧
      EFunc WZ x0 π ≤ AFunc W1 x0 π - (c - 1) * (Real.log ((code n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) +
        (entNats (code n).keyDist + δ + (code n).err1 W1 * Real.log ((code n).M1 : ℝ) +
          c * ((code n).err2 W2 * Real.log ((code n).M2 : ℝ)) + (1 + c) * Real.log 2) /
          Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := by
    intro n
    set s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
    let π0 := empiricalProfile (code n) W2 WZ x0 hs_pos
    obtain ⟨π, hlen, hb_eq, hB2_eq, hC_eq⟩ := lemma2_caratheodory_three W2 WZ x0 π0
    have hb0 : bVec π = fun x => (code n).activeMass x0 x.1 / s := by
      rw [hb_eq, empiricalProfile_bVec]; funext x; exact (code n).empActiveVec_eq_activeMass_div x0 s x
    have hB2_0 : s * BFunc W2 x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS,
        ∑ u : ContextOut Y2 Z (n + 1) i,
          (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u *
            divFunc W2 x0 (hybridPosterior (code n) W2 WZ x0 i t u) := by
      rw [hB2_eq, empiricalProfile_BFunc (code n) W2 WZ x0 hs_pos W2]; field_simp [hs_pos.ne']
    have hCZ_0 : s * BFunc WZ x0 π = ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS,
        ∑ u : ContextOut Y2 Z (n + 1) i,
          (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u *
            divFunc WZ x0 (hybridPosterior (code n) W2 WZ x0 i t u) := by
      rw [show BFunc WZ x0 π = CFunc WZ x0 π from rfl, hC_eq]
      change s * BFunc WZ x0 π0 = _
      rw [empiricalProfile_BFunc (code n) W2 WZ x0 hs_pos WZ]; field_simp [hs_pos.ne']
    have hF2_low := lemma3_F2_lower (code n) W2 x0 hstand.user2_absCont
    have hFZ_up : (code n).condDivF WZ x0 ≤ Real.log ((code n).M2 : ℝ) + entNats (code n).keyDist + δ :=
      (lemma3_FZ_upper (code n) WZ x0 hstand.warden_absCont).trans (by linarith [hcov n])
    have hF1_up : Real.log ((code n).M1 : ℝ) - ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + Real.log 2) ≤
        s * AFunc W1 x0 π - (code n).condDivF W1 x0 := by
      have h := lemma3_m1_F1_upper (code n) W1 x0 hstand.user1_absCont hs_pos
      have heq : (∑ x : Active X x0, (code n).empActiveVec x0 s x * dFunc W1 x0 x.1) = AFunc W1 x0 π := by
        unfold AFunc; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hb0, (code n).empActiveVec_eq_activeMass_div x0 s x]
      rwa [heq] at h
    have hdet : s * EFunc WZ x0 π ≤ Real.log ((code n).M1 : ℝ) + Real.log ((code n).M2 : ℝ) + entNats (code n).keyDist + δ := by
      have h := lemma3_det_total_bound (dcode n) WZ x0 hstand.warden_absCont hs_pos
      have heq : (∑ x : Active X x0, (dcode n).toStoch.empActiveVec x0 s x * dFunc WZ x0 x.1) = EFunc WZ x0 π := by
        unfold EFunc; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hb0, (code n).empActiveVec_eq_activeMass_div x0 s x]
      rw [heq] at h
      have hcov_n : klNats ((dcode n).toStoch.outputDist WZ) (iidDist (dmcRow WZ x0) (n + 1)) ≤ δ := hcov n
      exact h.trans (add_le_add le_rfl hcov_n)
    have htel := theorem1_hybrid_telescope (code n) W2 WZ x0 hstand.user2_absCont hstand.warden_absCont
    have hFc := hF1_ge_cF2 (code n)
    have hCZ_sub : s * BFunc WZ x0 π - s * BFunc W2 x0 π = (code n).condDivF WZ x0 - (code n).condDivF W2 x0 := by
      rw [hCZ_0, hB2_0]
      have hsub : (∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u * divFunc WZ x0 (hybridPosterior (code n) W2 WZ x0 i t u)) -
          (∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u * divFunc W2 x0 (hybridPosterior (code n) W2 WZ x0 i t u)) =
          -(∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (code n).tDist.pmf t * contextProb (code n) W2 WZ i t u *
              (divFunc W2 x0 (hybridPosterior (code n) W2 WZ x0 i t u) -
               divFunc WZ x0 (hybridPosterior (code n) W2 WZ x0 i t u))) := by
        simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; congr 1; ext i; congr 1; ext t; congr 1; ext u; ring
      rw [hsub, ← htel.1]; ring
    refine ⟨π, hlen, hb0, ?_, ?_, ?_, ?_⟩
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
      linarith [hF2_low, htel.2, hB2_0]
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_add, mul_div_cancel₀ _ hs_pos.ne']
      linarith [hF2_low, hFZ_up, hCZ_sub]
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
      nlinarith [hF1_up, hF2_low, hFc, hc]
    · rw [← mul_le_mul_iff_right₀ hs_pos, mul_add, mul_sub, mul_div_cancel₀ _ hs_pos.ne',
        show s * ((c - 1) * (Real.log ((code n).M2 : ℝ) / s)) = (c - 1) * Real.log ((code n).M2 : ℝ) by field_simp [hs_pos.ne']]
      nlinarith [hdet, hF1_up, hF2_low, hFc, hc]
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
  let m := Fintype.card X + 1
  have hex_θ : ∀ n : ℕ, ∃ θ : ProfileParam X x0 m Wmax,
      bVec (tupleToProfile θ) = bVec (π_seq (n + N0)) ∧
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
      have hle : (∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2 ≤ 3 / c2 := by rw [le_div_iff₀ hc2_pos]; linarith
      calc ∑ x : Active X x0, bVec (π_seq (n + N0)) x
          = Real.sqrt ((∑ x : Active X x0, bVec (π_seq (n + N0)) x) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg _ x)).symm
        _ ≤ Real.sqrt (3 / c2) := Real.sqrt_le_sqrt hle
    obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstand.active_nonempty hWmax_nn (π_seq (n + N0)) (hπ_seq (n + N0)).1 hsum_w
    exact ⟨θ, hθ_b,
      hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
      hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr])⟩
  choose θ hθ using hex_θ
  have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
  obtain ⟨θstar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := θ) (fun _ => Set.mem_univ _)
  have hψ_atTop : Tendsto (fun j => φ j + N0) atTop atTop := (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
  let πstar := tupleToProfile θstar
  have hlimG := (continuous_GForm_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
  have hlimA := (continuous_AFunc_tuple W1 x0).continuousAt.tendsto.comp hφ_lim
  have hlimE := (continuous_AFunc_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
  have hlimB2 := (continuous_BFunc_tuple W2 x0 hstand.user2_absCont).continuousAt.tendsto.comp hφ_lim
  have hlimBZ := (continuous_BFunc_tuple WZ x0 hstand.warden_absCont).continuousAt.tendsto.comp hφ_lim
  have herr1_0 : Tendsto (fun n => (code n).err1 W1) atTop (𝓝 0) :=
    squeeze_zero (fun n => (code n).err1_nonneg W1) (fun n => le_add_of_nonneg_right ((code n).err2_nonneg W2)) herr
  have herr2_0 : Tendsto (fun n => (code n).err2 W2) atTop (𝓝 0) :=
    squeeze_zero (fun n => (code n).err2_nonneg W2) (fun n => le_add_of_nonneg_left ((code n).err1_nonneg W1)) herr
  refine ⟨hL1_nn, hL2_nn, πstar, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, _, C3, _, hbd⟩ := lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstand.active_nonempty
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
  · unfold CFunc
    by_contra hlt; push Not at hlt
    set ε := BFunc WZ x0 πstar - (BFunc W2 x0 πstar + k)
    have hε : 0 < ε := sub_pos.mpr hlt
    have hkey_ev := hkey (ε / 2) (by linarith)
    have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimRHS : Tendsto (fun j => BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
        (δ + Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)))) atTop
        (𝓝 (BFunc W2 x0 πstar + (k + ε / 2))) := by
      have h2 := (hinv_s.comp hψ_atTop).const_mul (δ + Real.log 2)
      have h3 := (hinv_s.comp hψ_atTop).const_mul (Real.log 2)
      have h4 := ((herr2_0.comp hψ_atTop).const_mul 2).mul (hlimB2.add h3)
      simpa using ((hlimB2.add tendsto_const_nhds).add h2).add h4
    have hev : ∀ᶠ j in atTop, BFunc WZ x0 (tupleToProfile (θ (φ j))) ≤
        BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
        (δ + Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) := by
      filter_upwards [hψ_atTop.eventually hkey_ev, herr2_half] with j hkj herrj
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h2 := (hπ_seq (φ j + N0)).2.2.1; have h3 := (hπ_seq (φ j + N0)).2.2.2.1
      rw [← (hθ (φ j)).2.1] at h2 h3; rw [← (hθ (φ j)).2.2] at h3
      have hM2_nn : 0 ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (code (φ j + N0)).hM2)) hsj_pos.le
      have hM2_le : Real.log ((code (φ j + N0)).M2 : ℝ) / sj ≤
          2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
        have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
            ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
            (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
          field_simp [hsj_pos.ne']; ring
        nlinarith [h2, hrew, herrj, hM2_nn]
      have hmul := mul_le_mul_of_nonneg_left hM2_le ((code (φ j + N0)).err2_nonneg W2)
      have hkeyj : entNats (code (φ j + N0)).keyDist / sj ≤ k + ε / 2 := (div_le_iff₀ hsj_pos).mpr hkj
      have hrew3 : (entNats (code (φ j + N0)).keyDist + δ + (code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
          entNats (code (φ j + N0)).keyDist / sj + (δ + Real.log 2) * (1 / sj) +
            (code (φ j + N0)).err2 W2 * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) := by
        field_simp [hsj_pos.ne']; ring
      linarith [h3, hrew3, hkeyj, hmul]
    linarith [le_of_tendsto_of_tendsto hlimBZ hlimRHS hev]
  · by_contra hlt; push Not at hlt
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
      have h2 := (hπ_seq (φ j + N0)).2.2.1; rw [← (hθ (φ j)).2.1] at h2
      have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
          ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
          (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
        field_simp [hsj_pos.ne']; ring
      nlinarith [h1, h2, hrew, herrj]
    linarith [le_of_tendsto_of_tendsto hlimLHS hlimB2 hev]
  · by_contra hlt; push Not at hlt
    set ε := L1 + c * L2 - AFunc W1 x0 πstar; have hε : 0 < ε := sub_pos.mpr hlt
    have hM1_ev := hrate1 (ε / (4 * (1 + c))) (by positivity)
    have hM2_ev := hrate2 (ε / (4 * (1 + c))) (by positivity)
    have herr1_half : ∀ᶠ j in atTop, (code (φ j + N0)).err1 W1 ≤ 1 / 2 :=
      (herr1_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimLHS : Tendsto (fun j =>
        (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / (4 * (1 + c))) +
        c * ((1 - (code (φ j + N0)).err2 W2) * (L2 - ε / (4 * (1 + c)))) -
        (1 + c) * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop
        (𝓝 ((L1 - ε / (4 * (1 + c))) + c * (L2 - ε / (4 * (1 + c))))) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr1_0.comp hψ_atTop)).mul_const (L1 - ε / (4 * (1 + c)))
      have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (herr2_0.comp hψ_atTop)).mul_const (L2 - ε / (4 * (1 + c)))).const_mul c
      have h3 := (hinv_s.comp hψ_atTop).const_mul ((1 + c) * Real.log 2)
      simpa using (h1.add h2).sub h3
    have hev : ∀ᶠ j in atTop,
        (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / (4 * (1 + c))) +
        c * ((1 - (code (φ j + N0)).err2 W2) * (L2 - ε / (4 * (1 + c)))) -
        (1 + c) * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) ≤
        AFunc W1 x0 (tupleToProfile (θ (φ j))) := by
      filter_upwards [hψ_atTop.eventually hM1_ev, hψ_atTop.eventually hM2_ev, herr1_half, herr2_half] with j hM1j hM2j he1j he2j
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h1 : L1 - ε / (4 * (1 + c)) ≤ Real.log ((code (φ j + N0)).M1 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM1j
      have h2 : L2 - ε / (4 * (1 + c)) ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM2j
      have hsum := (hπ_seq (φ j + N0)).2.2.2.2.1
      have hAeq : AFunc W1 x0 (tupleToProfile (θ (φ j))) = AFunc W1 x0 (π_seq (φ j + N0)) := by
        simp only [AFunc, (hθ (φ j)).1]
      rw [← hAeq] at hsum
      have hrew : (Real.log ((code (φ j + N0)).M1 : ℝ) + c * Real.log ((code (φ j + N0)).M2 : ℝ)) / sj -
          ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
           c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj =
          (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) +
          c * ((1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) -
          (1 + c) * Real.log 2 * (1 / sj) := by
        field_simp [hsj_pos.ne']; ring
      have hsum' : (Real.log ((code (φ j + N0)).M1 : ℝ) + c * Real.log ((code (φ j + N0)).M2 : ℝ)) / sj -
          ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
           c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj ≤
          AFunc W1 x0 (tupleToProfile (θ (φ j))) := hsum
      rw [hrew] at hsum'
      have hm1 : (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / (4 * (1 + c))) ≤
          (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have hm2 : c * ((1 - (code (φ j + N0)).err2 W2) * (L2 - ε / (4 * (1 + c)))) ≤
          c * ((1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) (by linarith)
      linarith
    have hle := le_of_tendsto_of_tendsto hlimLHS hlimA hev
    have hsimp : (L1 - ε / (4 * (1 + c))) + c * (L2 - ε / (4 * (1 + c))) = L1 + c * L2 - ε / 4 := by
      have h1c : (1 + c) ≠ 0 := by linarith
      field_simp [h1c]; ring
    linarith
  · -- Deterministic total bound `E(πstar) ≤ A(πstar) - (c - 1) * L2 + k`
    by_contra hlt; push Not at hlt
    set ε := EFunc WZ x0 πstar - (AFunc W1 x0 πstar - (c - 1) * L2 + k)
    have hε : 0 < ε := sub_pos.mpr hlt
    have hkey_ev := hkey (ε / 4) (by linarith)
    have hM2_ev := hrate2 (ε / (4 * c)) (by positivity)
    have herr1_half : ∀ᶠ j in atTop, (code (φ j + N0)).err1 W1 ≤ 1 / 2 :=
      (herr1_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
      (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlimRHS : Tendsto (fun j =>
        AFunc W1 x0 (tupleToProfile (θ (φ j))) - (c - 1) * (L2 - ε / (4 * c)) + (k + ε / 4) +
        (δ + (1 + c) * Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * ((code (φ j + N0)).err1 W1 + (code (φ j + N0)).err2 W2) *
          (AFunc W1 x0 (tupleToProfile (θ (φ j))) + (1 + c) * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)))) atTop
        (𝓝 (AFunc W1 x0 πstar - (c - 1) * (L2 - ε / (4 * c)) + (k + ε / 4))) := by
      have h1 := (hlimA.sub (tendsto_const_nhds (x := (c - 1) * (L2 - ε / (4 * c))))).add (tendsto_const_nhds (x := k + ε / 4))
      have h2 := (hinv_s.comp hψ_atTop).const_mul (δ + (1 + c) * Real.log 2)
      have h3 := (hinv_s.comp hψ_atTop).const_mul ((1 + c) * Real.log 2)
      have h4 := (((herr1_0.comp hψ_atTop).add (herr2_0.comp hψ_atTop)).const_mul 2).mul (hlimA.add h3)
      simpa using (h1.add h2).add h4
    have hev : ∀ᶠ j in atTop,
        EFunc WZ x0 (tupleToProfile (θ (φ j))) ≤
        AFunc W1 x0 (tupleToProfile (θ (φ j))) - (c - 1) * (L2 - ε / (4 * c)) + (k + ε / 4) +
        (δ + (1 + c) * Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
        2 * ((code (φ j + N0)).err1 W1 + (code (φ j + N0)).err2 W2) *
          (AFunc W1 x0 (tupleToProfile (θ (φ j))) + (1 + c) * Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) := by
      filter_upwards [hψ_atTop.eventually hkey_ev, hψ_atTop.eventually hM2_ev, herr1_half, herr2_half] with j hkj hM2j he1j he2j
      set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
      have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have hsum := (hπ_seq (φ j + N0)).2.2.2.2.1
      have hE := (hπ_seq (φ j + N0)).2.2.2.2.2
      have hAeq : AFunc W1 x0 (tupleToProfile (θ (φ j))) = AFunc W1 x0 (π_seq (φ j + N0)) := by simp only [AFunc, (hθ (φ j)).1]
      have hEeq : EFunc WZ x0 (tupleToProfile (θ (φ j))) = EFunc WZ x0 (π_seq (φ j + N0)) := by simp only [EFunc, (hθ (φ j)).1]
      rw [← hAeq] at hsum hE; rw [← hEeq] at hE
      have hM1_nn : 0 ≤ Real.log ((code (φ j + N0)).M1 : ℝ) / sj :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (code (φ j + N0)).hM1)) hsj_pos.le
      have hM2_nn : 0 ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (code (φ j + N0)).hM2)) hsj_pos.le
      have hM12_le : Real.log ((code (φ j + N0)).M1 : ℝ) / sj + c * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) ≤
          2 * (AFunc W1 x0 (tupleToProfile (θ (φ j))) + (1 + c) * Real.log 2 * (1 / sj)) := by
        have hrew : (Real.log ((code (φ j + N0)).M1 : ℝ) + c * Real.log ((code (φ j + N0)).M2 : ℝ)) / sj -
            ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
             c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj =
            (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) +
            c * (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) -
            (1 + c) * Real.log 2 * (1 / sj) := by field_simp [hsj_pos.ne']; ring
        have hsum' : (Real.log ((code (φ j + N0)).M1 : ℝ) + c * Real.log ((code (φ j + N0)).M2 : ℝ)) / sj -
            ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
             c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj ≤
            AFunc W1 x0 (tupleToProfile (θ (φ j))) := hsum
        rw [hrew] at hsum'
        have hhalf1 : (1 / 2) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) ≤
            (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) :=
          mul_le_mul_of_nonneg_right (by linarith) hM1_nn
        have hhalf2 : (1 / 2) * (c * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) ≤
            c * (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) := by
          have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - (code (φ j + N0)).err2 W2) hM2_nn
          have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ c)
          linarith
        linarith
      have h2 : L2 - ε / (4 * c) ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM2j
      have hkeyj : entNats (code (φ j + N0)).keyDist / sj ≤ k + ε / 4 := (div_le_iff₀ hsj_pos).mpr hkj
      have hrewE : (entNats (code (φ j + N0)).keyDist + δ + (code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
            c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj =
          entNats (code (φ j + N0)).keyDist / sj + (δ + (1 + c) * Real.log 2) * (1 / sj) +
          (code (φ j + N0)).err1 W1 * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) +
          (code (φ j + N0)).err2 W2 * (c * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) := by
        field_simp [hsj_pos.ne']; ring
      have herr_bd : (code (φ j + N0)).err1 W1 * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) +
          (code (φ j + N0)).err2 W2 * (c * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) ≤
          ((code (φ j + N0)).err1 W1 + (code (φ j + N0)).err2 W2) *
            (Real.log ((code (φ j + N0)).M1 : ℝ) / sj + c * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) := by
        have ha : 0 ≤ (code (φ j + N0)).err1 W1 * (c * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj)) :=
          mul_nonneg ((code (φ j + N0)).err1_nonneg W1) (mul_nonneg (by linarith) hM2_nn)
        have hb : 0 ≤ (code (φ j + N0)).err2 W2 * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) :=
          mul_nonneg ((code (φ j + N0)).err2_nonneg W2) hM1_nn
        linarith
      have herr_sum_nn : 0 ≤ (code (φ j + N0)).err1 W1 + (code (φ j + N0)).err2 W2 :=
        add_nonneg ((code (φ j + N0)).err1_nonneg W1) ((code (φ j + N0)).err2_nonneg W2)
      have hc2 : (c - 1) * (L2 - ε / (4 * c)) ≤ (c - 1) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) :=
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc)
      have herr_mul := mul_le_mul_of_nonneg_left hM12_le herr_sum_nn
      have hE' : EFunc WZ x0 (tupleToProfile (θ (φ j))) ≤
          AFunc W1 x0 (tupleToProfile (θ (φ j))) - (c - 1) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) +
          (entNats (code (φ j + N0)).keyDist + δ + (code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) +
            c * ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ)) + (1 + c) * Real.log 2) / sj := hE
      rw [hrewE] at hE'
      linarith
    have hle : EFunc WZ x0 πstar ≤ AFunc W1 x0 πstar - (c - 1) * (L2 - ε / (4 * c)) + (k + ε / 4) :=
      le_of_tendsto_of_tendsto hlimE hlimRHS hev
    have hc_pos : 0 < c := by linarith
    have hsmall : (c - 1) * (ε / (4 * c)) ≤ ε / 4 := by
      have : (c - 1) / c ≤ 1 := (div_le_one hc_pos).mpr (by linarith)
      calc (c - 1) * (ε / (4 * c)) = ((c - 1) / c) * (ε / 4) := by ring
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right this (by linarith)
        _ = ε / 4 := one_mul _
    linarith

/-- **Theorem 6, Part 1 (Proportional Divergences with Arbitrary Warden, eq. (31)):**
    Suppose `D_1(p) = c * D_2(p)` for all `p` with `c ≥ 1`, and let `W_Z` be arbitrary.
    (a) Under a strict witness `π*`, `C_det(k) = R_prop(c, k)`.
    (b) If additionally `Y_1 ⪰_mc Z`, then `C_det(k) = C_stoch(k) = R*(k)`. -/
theorem theorem6_proportional
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    {c δ k : ℝ} (hc : 1 ≤ c) (hprop : ∀ p : ProbDist X, divFunc W1 x0 p = c * divFunc W2 x0 p)
    (hδ : 0 < δ) (hk : 0 ≤ k) :
    -- (a) Exact deterministic region under a strict witness
    ((∃ πstar : Profile X x0,
        GForm WZ x0 (bVec πstar) < 2 ∧
        CFunc WZ x0 πstar < BFunc W2 x0 πstar + k ∧
        EFunc WZ x0 πstar < AFunc W1 x0 πstar - (c - 1) * BFunc W2 x0 πstar + k) →
      Cdet W1 W2 WZ x0 δ k = Rprop W1 W2 WZ x0 c k) ∧
    -- (b) `MoreCapable W1 WZ` specialization: `Cdet = Cstoch = Rstar`
    (MoreCapable W1 WZ →
      (∃ πstar : Profile X x0,
        GForm WZ x0 (bVec πstar) < 2 ∧
        CFunc WZ x0 πstar < BFunc W2 x0 πstar + k) →
      Cdet W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k ∧
      Cstoch W1 W2 WZ x0 δ k = Rstar W1 W2 WZ x0 k) := by
  have hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p := fun p => by
    rw [hprop p]
    have hnn : 0 ≤ divFunc W2 x0 p := klNats_nonneg _ _ (outDist_absCont W2 x0 hstand.user2_absCont p)
    nlinarith
  have hB1_eq : ∀ π : Profile X x0, BFunc W1 x0 π = c * BFunc W2 x0 π := fun π => by
    unfold BFunc
    induction π with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hrat : divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r = c * divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r := by
        unfold divRatio; split_ifs with ht
        · ring
        · rw [hprop, mul_div_assoc]
      rw [hrat]; ring
  have hconv_stoch : ∀ {L1 L2 : ℝ}, AchievableStoch W1 W2 WZ x0 δ k L1 L2 →
      ∃ π : Profile X x0,
        GForm WZ x0 (bVec π) ≤ 2 ∧ CFunc WZ x0 π ≤ BFunc W2 x0 π + k ∧
        L2 ≤ BFunc W2 x0 π ∧ L1 + c * L2 ≤ AFunc W1 x0 π := fun hach =>
    prop_conv_stoch W1 W2 WZ x0 hstand hc hprop hδ hach
  constructor
  · -- Part (a): `Cdet = Rprop`
    rintro ⟨πstar, hG_s, hC_s, hE_s⟩
    apply Set.Subset.antisymm
    · exact prop_conv_det W1 W2 WZ x0 hstand hc hprop hδ
    · -- Achievability `Rprop ⊆ Cdet` via `thinProfile` + `strict_witness_achievable`
      rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, π, hG, hC, hL2, hsum, hE⟩
      have hE_s' : EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k := by
        rw [hB1_eq]; linarith
      by_cases hB20 : BFunc W2 x0 π = 0
      · dsimp only at hL1_nn hL2_nn hL2 hsum hE
        have hL2z : L2 = 0 := by linarith
        let π' := thinProfile 0 le_rfl zero_le_one π
        have hb' : bVec π' = bVec π := bVec_thinProfile 0 le_rfl zero_le_one π
        have hA' : AFunc W1 x0 π' = AFunc W1 x0 π := by simp only [AFunc, hb']
        have hE' : EFunc WZ x0 π' = EFunc WZ x0 π := by simp only [EFunc, hb']
        have hB1' : BFunc W1 x0 π' = 0 := by rw [BFunc_thinProfile]; ring
        have hB2' : BFunc W2 x0 π' = 0 := by rw [BFunc_thinProfile]; ring
        have hC' : CFunc WZ x0 π' = 0 := by unfold CFunc; rw [BFunc_thinProfile]; ring
        have hdom := strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk π' πstar
          (by rw [hb']; exact hG) (by rw [hC', hB2']; linarith)
          (by rw [hE', hA', hB1', hB2']; rw [hL2z] at hE; linarith) hG_s hC_s hE_s'
        exact Cdet_downwardClosed W1 W2 WZ x0 δ k hdom hL1_nn hL2_nn (by rw [hA', hB1']; rw [hL2z] at hsum; linarith) (by rw [hB2']; linarith)
      · have hB2_pos : 0 < BFunc W2 x0 π := lt_of_le_of_ne (by linarith) (Ne.symm hB20)
        set θr : ℝ := L2 / BFunc W2 x0 π
        have hθ0 : 0 ≤ θr := div_nonneg hL2_nn hB2_pos.le
        have hθ1 : θr ≤ 1 := (div_le_one hB2_pos).mpr hL2
        let π' := thinProfile θr hθ0 hθ1 π
        have hb' : bVec π' = bVec π := bVec_thinProfile θr hθ0 hθ1 π
        have hA' : AFunc W1 x0 π' = AFunc W1 x0 π := by simp only [AFunc, hb']
        have hE' : EFunc WZ x0 π' = EFunc WZ x0 π := by simp only [EFunc, hb']
        have hB2' : BFunc W2 x0 π' = L2 := by rw [BFunc_thinProfile]; exact div_mul_cancel₀ _ hB2_pos.ne'
        have hB1' : BFunc W1 x0 π' = c * L2 := by rw [hB1_eq, hB2']
        have hC' : CFunc WZ x0 π' = θr * CFunc WZ x0 π := BFunc_thinProfile WZ x0 θr hθ0 hθ1 π
        have hθB2 : θr * BFunc W2 x0 π = L2 := div_mul_cancel₀ _ hB2_pos.ne'
        have hdom := strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk π' πstar
          (by rw [hb']; exact hG) (by rw [hC', hB2']; nlinarith)
          (by rw [hE', hA', hB1', hB2']; linarith) hG_s hC_s hE_s'
        exact Cdet_downwardClosed W1 W2 WZ x0 δ k hdom hL1_nn hL2_nn (by rw [hA', hB1']; linarith) (by rw [hB2'])
  · -- Part (b): `MoreCapable W1 WZ` specialization
    intro hmc ⟨πstar, hG_s, hC_s⟩
    have hE_s : EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k := by
      have hmc_s := moreCapable_profile_ineq W1 WZ hstand.user1_absCont hstand.warden_absCont hmc πstar
      linarith
    have hsub_R : Rstar W1 W2 WZ x0 k ⊆ Cdet W1 W2 WZ x0 δ k := by
      rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, π, hG, hC, hL1, hL2⟩
      have hE : EFunc WZ x0 π ≤ AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k := by
        have hmc_π := moreCapable_profile_ineq W1 WZ hstand.user1_absCont hstand.warden_absCont hmc π
        linarith
      exact Cdet_downwardClosed W1 W2 WZ x0 δ k
        (strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk π πstar hG hC hE hG_s hC_s hE_s)
        hL1_nn hL2_nn hL1 hL2
    have hstoch_sub : Cstoch W1 W2 WZ x0 δ k ⊆ Rstar W1 W2 WZ x0 k := by
      refine closure_minimal ?_ (lemma2_Rstar_compact W1 W2 WZ x0 hstand k).isClosed
      rintro ⟨L1, L2⟩ hach
      have hL1_nn := hach.1; have hL2_nn := hach.2.1
      obtain ⟨π, hG, hC, hL2, hsum⟩ := hconv_stoch hach
      by_cases hB20 : BFunc W2 x0 π = 0
      · dsimp only at hL1_nn hL2_nn hL2 hsum
        have hL2z : L2 = 0 := by linarith
        let π' := thinProfile 0 le_rfl zero_le_one π
        have hb' : bVec π' = bVec π := bVec_thinProfile 0 le_rfl zero_le_one π
        have hA' : AFunc W1 x0 π' = AFunc W1 x0 π := by simp only [AFunc, hb']
        have hB1' : BFunc W1 x0 π' = 0 := by rw [BFunc_thinProfile]; ring
        have hB2' : BFunc W2 x0 π' = 0 := by rw [BFunc_thinProfile]; ring
        have hC' : CFunc WZ x0 π' = 0 := by unfold CFunc; rw [BFunc_thinProfile]; ring
        exact ⟨hL1_nn, hL2_nn, π', by rw [hb']; exact hG, by rw [hC', hB2']; linarith,
          by rw [hA', hB1']; rw [hL2z] at hsum; linarith, by rw [hB2']; linarith⟩
      · have hB2_pos : 0 < BFunc W2 x0 π := lt_of_le_of_ne (by linarith) (Ne.symm hB20)
        set θr : ℝ := L2 / BFunc W2 x0 π
        have hθ0 : 0 ≤ θr := div_nonneg hL2_nn hB2_pos.le
        have hθ1 : θr ≤ 1 := (div_le_one hB2_pos).mpr hL2
        let π' := thinProfile θr hθ0 hθ1 π
        have hb' : bVec π' = bVec π := bVec_thinProfile θr hθ0 hθ1 π
        have hA' : AFunc W1 x0 π' = AFunc W1 x0 π := by simp only [AFunc, hb']
        have hB2' : BFunc W2 x0 π' = L2 := by rw [BFunc_thinProfile]; exact div_mul_cancel₀ _ hB2_pos.ne'
        have hB1' : BFunc W1 x0 π' = c * L2 := by rw [hB1_eq, hB2']
        have hC' : CFunc WZ x0 π' = θr * CFunc WZ x0 π := BFunc_thinProfile WZ x0 θr hθ0 hθ1 π
        have hθB2 : θr * BFunc W2 x0 π = L2 := div_mul_cancel₀ _ hB2_pos.ne'
        exact ⟨hL1_nn, hL2_nn, π', by rw [hb']; exact hG, by rw [hC', hB2']; nlinarith,
          by rw [hA', hB1']; linarith, by rw [hB2']⟩
    have h1 := Cdet_subset_Cstoch W1 W2 WZ x0 δ k
    exact ⟨Set.Subset.antisymm (h1.trans hstoch_sub) hsub_R, Set.Subset.antisymm hstoch_sub (hsub_R.trans h1)⟩

end Theorem6Complementary

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
