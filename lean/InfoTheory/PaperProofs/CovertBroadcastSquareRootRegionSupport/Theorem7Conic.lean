import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ConicDuality

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section ConicTensorization

variable {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

private lemma condInputGivenT_marginal {n : ℕ} (c : StochBCCode X Y1 Y2 n) (w : Fin n → X) :
    ∑ t : Fin c.M2 × Fin c.KS, c.tDist.pmf t * (c.condInputGivenT t).pmf w = c.inputDist.pmf w := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ (m2 : Fin c.M2) (s : Fin c.KS),
      c.tDist.pmf (m2, s) * (c.condInputGivenT (m2, s)).pmf w =
      ∑ m1 : Fin c.M1, c.msgKeyDist.pmf (m1, m2, s) * c.enc.trans (m1, m2, s) w := by
    intro m2 s
    change ((1 / (Fintype.card (Fin c.M2) : ℝ)) * c.keyDist.pmf s) *
      ((1 / (c.M1 : ℝ)) * ∑ m1 : Fin c.M1, c.enc.trans (m1, m2, s) w) =
      ∑ m1 : Fin c.M1, ((1 / (Fintype.card (Fin c.M1) : ℝ)) *
        ((1 / (Fintype.card (Fin c.M2) : ℝ)) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) w
    simp only [Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m1 _ => by ring
  simp_rw [h1]
  rw [StochBCCode.inputDist, outDist_pmf, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc ∑ m2 : Fin c.M2, ∑ s : Fin c.KS, ∑ m1 : Fin c.M1,
        c.msgKeyDist.pmf (m1, m2, s) * c.enc.trans (m1, m2, s) w
      = ∑ m2 : Fin c.M2, ∑ m1 : Fin c.M1, ∑ s : Fin c.KS,
        c.msgKeyDist.pmf (m1, m2, s) * c.enc.trans (m1, m2, s) w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m1 : Fin c.M1, ∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
        c.msgKeyDist.pmf (m1, m2, s) * c.enc.trans (m1, m2, s) w :=
        Finset.sum_comm

private lemma theorem7_code_four_ineq
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    {δ : ℝ} (hδ : 0 < δ) {lam1 lam2 μ ν : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hlam12 : lam1 ≤ lam2)
    (hconic : ∀ (n : ℕ) (PXn : ProbDist (Fin (n + 1) → X)) (a b c : ℝ),
      0 ≤ a → 0 ≤ b → a + b ≤ c →
      conicPhi W1 W2 WZ x0 a b c
        (fun x : Active X x0 => ∑ i : Fin (n + 1), ∑ w : Fin (n + 1) → X, if w i = x.1 then PXn.pmf w else 0) ≤
        Phi_n W1 W2 WZ x0 a b c PXn)
    (n : ℕ) (dcode : DetBCCode X Y1 Y2 (n + 1))
    (hcov : klNats (dcode.toStoch.outputDist WZ) (iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) :
    let code := dcode.toStoch
    let s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
    let bn := code.empActiveVec x0 s
    (lam1 * Real.log (code.M1 : ℝ) + lam2 * Real.log (code.M2 : ℝ)) / s -
    ((lam1 + ν) * (code.err1 W1 * Real.log (code.M1 : ℝ) + Real.log 2) +
     (lam2 + μ + ν) * (code.err2 W2 * Real.log (code.M2 : ℝ) + Real.log 2)) / s ≤
    (μ + ν) * ((entNats code.keyDist + δ) / s) +
    (lam1 + ν) * (∑ x : Active X x0, bn x * dFunc W1 x0 x.1) -
    ν * (∑ x : Active X x0, bn x * dFunc WZ x0 x.1) -
    conicPhi W1 W2 WZ x0 (lam1 + ν) μ (lam2 + μ + ν) bn := by
  intro code s bn
  set a := lam1 + ν
  set b := μ
  set c := lam2 + μ + ν
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := hμ
  have habc : a + b ≤ c := by linarith
  have hc : 0 ≤ c := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
  have hbn_eq : ∀ x, bn x = code.activeMass x0 x.1 / s := fun x =>
    StochBCCode.empActiveVec_eq_activeMass_div code x0 s x
  have hbn_nn : ∀ x, 0 ≤ bn x := fun x => by
    rw [hbn_eq]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact code.inputDist.nonneg _; exact le_rfl]) hs_pos.le
  have hF1 := lemma3_m1_F1_upper code W1 x0 hstand.user1_absCont hs_pos
  have hF2 := lemma3_F2_lower code W2 x0 hstand.user2_absCont
  have hFZ : code.condDivF WZ x0 ≤ Real.log (code.M2 : ℝ) + entNats code.keyDist + δ :=
    (lemma3_FZ_upper code WZ x0 hstand.warden_absCont).trans (add_le_add le_rfl hcov)
  have hdet : s * (∑ x : Active X x0, bn x * dFunc WZ x0 x.1) ≤
      Real.log (code.M1 : ℝ) + Real.log (code.M2 : ℝ) + entNats code.keyDist + δ :=
    (lemma3_det_total_bound dcode WZ x0 hstand.warden_absCont hs_pos).trans (add_le_add le_rfl hcov)
  have hPhi_ge : s * conicPhi W1 W2 WZ x0 a b c bn ≤
      a * code.condDivF W1 x0 + b * code.condDivF WZ x0 - c * code.condDivF W2 x0 := by
    let v_t : Fin code.M2 × Fin code.KS → Active X x0 → ℝ := fun t x =>
      ∑ i : Fin (n + 1), ∑ w : Fin (n + 1) → X, if w i = x.1 then (code.condInputGivenT t).pmf w else 0
    have hv_t_nn : ∀ t x, 0 ≤ v_t t x := fun t x =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact (code.condInputGivenT t).nonneg _; exact le_rfl]
    have havg_eq : (fun x : Active X x0 => ∑ t, code.tDist.pmf t * v_t t x) = fun x => s * bn x := by
      funext x; rw [hbn_eq]
      dsimp only [v_t]
      rw [mul_div_cancel₀ _ hs_pos.ne']
      unfold StochBCCode.activeMass
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h1 : ∀ t, code.tDist.pmf t * (if w i = x.1 then (code.condInputGivenT t).pmf w else 0) =
          if w i = x.1 then code.tDist.pmf t * (code.condInputGivenT t).pmf w else 0 := fun t => by split_ifs <;> ring
      simp_rw [h1]
      split_ifs
      · exact condInputGivenT_marginal code w
      · simp
    have h1 : s * conicPhi W1 W2 WZ x0 a b c bn =
        conicPhi W1 W2 WZ x0 a b c (fun x => ∑ t, code.tDist.pmf t * v_t t x) := by
      rw [havg_eq, conicPhi_smul W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hstand.warden_absCont ha hb hc hs_pos.le bn hbn_nn]
    rw [h1]
    refine (conicPhi_jensen W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hstand.warden_absCont ha hb hc code.tDist v_t hv_t_nn).trans ?_
    have h2 : ∑ t, code.tDist.pmf t * conicPhi W1 W2 WZ x0 a b c (v_t t) ≤
        ∑ t, code.tDist.pmf t * Phi_n W1 W2 WZ x0 a b c (code.condInputGivenT t) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hconic n (code.condInputGivenT t) a b c ha hb habc) (code.tDist.nonneg t)
    refine h2.trans (le_of_eq ?_)
    unfold Phi_n StochBCCode.condDivF StochBCCode.condOutGivenT
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ a, mul_comm _ b, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
  rw [← mul_le_mul_iff_right₀ hs_pos]
  have hL : s * ((lam1 * Real.log (code.M1 : ℝ) + lam2 * Real.log (code.M2 : ℝ)) / s -
      ((lam1 + ν) * (code.err1 W1 * Real.log (code.M1 : ℝ) + Real.log 2) +
       (lam2 + μ + ν) * (code.err2 W2 * Real.log (code.M2 : ℝ) + Real.log 2)) / s) =
      lam1 * Real.log (code.M1 : ℝ) + lam2 * Real.log (code.M2 : ℝ) -
      (lam1 + ν) * (code.err1 W1 * Real.log (code.M1 : ℝ) + Real.log 2) -
      (lam2 + μ + ν) * (code.err2 W2 * Real.log (code.M2 : ℝ) + Real.log 2) := by
    field_simp [hs_pos.ne']; ring
  have hR : s * ((μ + ν) * ((entNats code.keyDist + δ) / s) +
      (lam1 + ν) * (∑ x : Active X x0, bn x * dFunc W1 x0 x.1) -
      ν * (∑ x : Active X x0, bn x * dFunc WZ x0 x.1) -
      conicPhi W1 W2 WZ x0 a b c bn) =
      (μ + ν) * (entNats code.keyDist + δ) +
      (lam1 + ν) * (s * ∑ x : Active X x0, bn x * dFunc W1 x0 x.1) -
      ν * (s * ∑ x : Active X x0, bn x * dFunc WZ x0 x.1) -
      s * conicPhi W1 W2 WZ x0 a b c bn := by
    field_simp [hs_pos.ne']
  rw [hL, hR]
  dsimp only [a, b, c] at hPhi_ge
  nlinarith [hF1, hF2, hFZ, hdet, hPhi_ge, hlam1, hlam2, hμ, hν]

theorem theorem7_conic_reduction
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hdeg : StochDegraded W1 W2)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (πstar : Profile X x0)
    (hG_s : GForm WZ x0 (bVec πstar) < 2)
    (hC_s : CFunc WZ x0 πstar < BFunc W2 x0 πstar + k)
    (hE_s : EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k)
    (hconic : ∀ (n : ℕ) (PXn : ProbDist (Fin (n + 1) → X)) (a b c : ℝ),
      0 ≤ a → 0 ≤ b → a + b ≤ c →
      conicPhi W1 W2 WZ x0 a b c
        (fun x : Active X x0 => ∑ i : Fin (n + 1), ∑ w : Fin (n + 1) → X, if w i = x.1 then PXn.pmf w else 0) ≤
        Phi_n W1 W2 WZ x0 a b c PXn) :
    Cdet W1 W2 WZ x0 δ k = Rdet W1 W2 WZ x0 k := by
  have hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p := fun p => by
    have h := lemma1_lessNoisy_nonneg W1 W2 x0 hstand.user1_absCont hstand.user2_absCont hdeg.lessNoisy p
    linarith
  apply Set.Subset.antisymm
  · -- Converse `Cdet ⊆ Rdet` via `Rdet_support_separation` and `slater_strong_duality`!
    refine closure_minimal ?_ (lemma2_Rdet_compact W1 W2 WZ x0 hstand k).isClosed
    rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, dcode, _, hkey, herr, hcov, hrate1, hrate2⟩
    let code := fun n => (dcode n).toStoch
    apply Rdet_support_separation W1 W2 WZ x0 hstand hD21 hk hL1_nn hL2_nn
    intro lam1 lam2 hlam1 hlam12
    have hlam2 : 0 ≤ lam2 := hlam1.trans hlam12
    set M := sSup ((fun p : ℝ × ℝ => lam1 * p.1 + lam2 * p.2) '' Rdet W1 W2 WZ x0 k)
    have hbdd : BddAbove ((fun p : ℝ × ℝ => lam1 * p.1 + lam2 * p.2) '' Rdet W1 W2 WZ x0 k) :=
      ((lemma2_Rdet_compact W1 W2 WZ x0 hstand k).image (by fun_prop)).bddAbove
    refine ⟨M, fun p hp => le_csSup hbdd ⟨p, hp, rfl⟩, fun _ _ => trivial, ?_⟩
    -- Prove `lam1 * L1 + lam2 * L2 ≤ M + ε` for every `ε > 0`!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨μ, ν, hμ, hν, hdual⟩ := slater_strong_duality W1 W2 WZ x0 hstand hk hlam1 hlam2 (by linarith : 0 < ε / 2)
      πstar hG_s hC_s hE_s
    set a := lam1 + ν
    set b := μ
    set c := lam2 + μ + ν
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ b := hμ
    have habc : a + b ≤ c := by linarith
    have hc : 0 ≤ c := by linarith
    -- For every profile `π` with `G(b(π)) ≤ 2`, rewrite `hdual` in terms of `conicPhi`:
    have hdual_v : ∀ v : Active X x0 → ℝ, (∀ x, 0 ≤ v x) → GForm WZ x0 v ≤ 2 →
        (μ + ν) * k + (lam1 + ν) * (∑ x : Active X x0, v x * dFunc W1 x0 x.1) -
        ν * (∑ x : Active X x0, v x * dFunc WZ x0 x.1) - conicPhi W1 W2 WZ x0 a b c v ≤ M + ε / 2 := by
      intro v hv hGv
      have hne := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hstand.warden_absCont ha hb hc v hv).1
      -- Show `(μ + ν) * k + ... - (M + ε / 2) ≤ conicPhi(v)` via `le_csInf`!
      have hle_inf : (μ + ν) * k + (lam1 + ν) * (∑ x : Active X x0, v x * dFunc W1 x0 x.1) -
          ν * (∑ x : Active X x0, v x * dFunc WZ x0 x.1) - (M + ε / 2) ≤ conicPhi W1 W2 WZ x0 a b c v := by
        refine le_csInf hne ?_
        rintro y ⟨π, hπb, rfl⟩
        have hd := hdual π (by rw [hπb]; exact hGv)
        have hA : AFunc W1 x0 π = ∑ x : Active X x0, v x * dFunc W1 x0 x.1 := by unfold AFunc dFunc; rw [hπb]
        have hE : EFunc WZ x0 π = ∑ x : Active X x0, v x * dFunc WZ x0 x.1 := by unfold EFunc dFunc; rw [hπb]
        rw [hA, hE] at hd
        dsimp only [a, b, c]; linarith
      linarith
    -- Define normalized active mass vector `b_seq n` for `code n`
    let b_seq : ℕ → Active X x0 → ℝ := fun n => (code n).empActiveVec x0 (Real.sqrt (((n + 1 : ℕ) : ℝ) * δ))
    have hb_eq : ∀ n x, b_seq n x = (code n).activeMass x0 x.1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := fun n x =>
      StochBCCode.empActiveVec_eq_activeMass_div (code n) x0 _ x
    have hb_nn : ∀ n x, 0 ≤ b_seq n x := fun n x => by
      rw [hb_eq]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact (code n).inputDist.nonneg _; exact le_rfl]) (Real.sqrt_nonneg _)
    -- Code-level four-inequality sum (eq. (38)) + `hconic` + `conicPhi_jensen` + `conicPhi_smul`!
    have hfour : ∀ n : ℕ,
        let s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
        (lam1 * Real.log ((code n).M1 : ℝ) + lam2 * Real.log ((code n).M2 : ℝ)) / s -
        ((lam1 + ν) * ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + Real.log 2) +
         (lam2 + μ + ν) * ((code n).err2 W2 * Real.log ((code n).M2 : ℝ) + Real.log 2)) / s ≤
        (μ + ν) * ((entNats (code n).keyDist + δ) / s) +
        (lam1 + ν) * (∑ x : Active X x0, b_seq n x * dFunc W1 x0 x.1) -
        ν * (∑ x : Active X x0, b_seq n x * dFunc WZ x0 x.1) -
        conicPhi W1 W2 WZ x0 a b c (b_seq n) := fun n =>
      theorem7_code_four_ineq W1 W2 WZ x0 hstand hδ hlam1 hlam2 hμ hν hlam12 hconic n (dcode n) (hcov n)
    -- Compactness of `b_seq n` (from `GForm WZ x0 (b_seq n) ≤ 3` eventually) and `conicPhi_seq_lsc`!
    obtain ⟨c2, hc2_pos, hcoerc⟩ :=
      lemma2_GForm_coercive WZ x0 hstand.active_nonempty hstand.warden_absCont hstand.warden_nonRedundant
    have hinv_s : Tendsto (fun n : ℕ => 1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const hδ))
    have hinv_n : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    obtain ⟨_, _, C3, _, hbd⟩ :=
      lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstand.active_nonempty hstand.warden_absCont hstand.warden_nonRedundant hδ
    have hbudget_ev : ∀ᶠ n in atTop, GForm WZ x0 (b_seq n) ≤ 3 := by
      have hsmall : ∀ᶠ n in atTop, C3 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
        (hinv_n.const_mul C3).eventually (Iic_mem_nhds (by linarith : C3 * 0 < 1))
      filter_upwards [hsmall] with n hn
      have h1 := (hbd (n + 1) (Nat.succ_pos n) (code n) (hcov n)).2
      simp only [div_eq_mul_inv] at h1 hn
      exact h1.trans (by linarith)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hbudget_ev
    let Wmax : ℝ := Real.sqrt (3 / c2)
    have hb_in_box : ∀ n : ℕ, b_seq (n + N0) ∈ Set.pi Set.univ (fun _ : Active X x0 => Set.Icc (0 : ℝ) Wmax) := by
      intro n x _
      refine ⟨hb_nn (n + N0) x, ?_⟩
      have hG3 := hN0 (n + N0) (Nat.le_add_left N0 n)
      have hsq := hcoerc (b_seq (n + N0)) (hb_nn (n + N0))
      have hle : (∑ y : Active X x0, b_seq (n + N0) y) ^ 2 ≤ 3 / c2 := by rw [le_div_iff₀ hc2_pos]; linarith
      have hsum_le : ∑ y : Active X x0, b_seq (n + N0) y ≤ Wmax := by
        calc ∑ y : Active X x0, b_seq (n + N0) y
            = Real.sqrt ((∑ y : Active X x0, b_seq (n + N0) y) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun y _ => hb_nn (n + N0) y)).symm
          _ ≤ Wmax := Real.sqrt_le_sqrt hle
      exact (Finset.single_le_sum (fun y _ => hb_nn (n + N0) y) (Finset.mem_univ x)).trans hsum_le
    have hbox_comp : IsCompact (Set.pi Set.univ (fun _ : Active X x0 => Set.Icc (0 : ℝ) Wmax)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨bstar, hbstar_mem, φ, hφ_mono, hφ_lim⟩ := hbox_comp.tendsto_subseq hb_in_box
    have hψ_atTop : Tendsto (fun j => φ j + N0) atTop atTop := (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
    have hbstar_nn : ∀ x, 0 ≤ bstar x := fun x => (hbstar_mem x (Set.mem_univ x)).1
    -- Also extract a further subsequence along which `conicPhi(b_seq(φ j + N0))` converges!
    -- `conicPhi` is bounded in `[-c * Wmax * max_d2, (a * max_d1 + b * max_dZ) * Wmax]`.
    set dmax : ℝ := ∑ x : Active X x0, (dFunc W1 x0 x.1 + dFunc W2 x0 x.1 + dFunc WZ x0 x.1)
    have hdmax_nn : 0 ≤ dmax := Finset.sum_nonneg fun x _ =>
      add_nonneg (add_nonneg (klNats_nonneg _ _ (hstand.user1_absCont x.1)) (klNats_nonneg _ _ (hstand.user2_absCont x.1)))
        (klNats_nonneg _ _ (hstand.warden_absCont x.1))
    set B_lo : ℝ := - c * (Wmax * dmax)
    set B_hi : ℝ := (a + b) * (Wmax * dmax)
    have hconic_in_Icc : ∀ j : ℕ, conicPhi W1 W2 WZ x0 a b c (b_seq (φ j + N0)) ∈ Set.Icc B_lo B_hi := by
      intro j
      have hbox := hb_in_box (φ j)
      constructor
      · have hne := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hstand.warden_absCont ha hb hc (b_seq (φ j + N0)) (hb_nn (φ j + N0))).1
        refine le_csInf hne ?_
        rintro y ⟨π, hπb, rfl⟩
        have h1 : 0 ≤ BFunc W1 x0 π := BFunc_nonneg W1 x0 hstand.user1_absCont π
        have hZ : 0 ≤ CFunc WZ x0 π := BFunc_nonneg WZ x0 hstand.warden_absCont π
        have h2 : BFunc W2 x0 π ≤ AFunc W2 x0 π := BFunc_le_AFunc W2 x0 hstand.user2_absCont π
        have hA2 : AFunc W2 x0 π ≤ Wmax * dmax := by
          unfold AFunc; rw [hπb]
          calc ∑ x : Active X x0, b_seq (φ j + N0) x * dFunc W2 x0 x.1
              ≤ ∑ x : Active X x0, Wmax * (dFunc W1 x0 x.1 + dFunc W2 x0 x.1 + dFunc WZ x0 x.1) :=
                Finset.sum_le_sum fun x _ => mul_le_mul (hbox x (Set.mem_univ x)).2
                  (by linarith [dFunc_nonneg W1 x0 hstand.user1_absCont x.1, dFunc_nonneg WZ x0 hstand.warden_absCont x.1])
                  (dFunc_nonneg W2 x0 hstand.user2_absCont x.1) (Real.sqrt_nonneg _)
            _ = Wmax * dmax := by rw [← Finset.mul_sum]
        nlinarith
      · obtain ⟨π, hπb⟩ := exists_zeroT_profile_with_bVec (b_seq (φ j + N0)) (hb_nn (φ j + N0))
        rw [← hπb]
        refine (conicPhi_le_profile W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hstand.warden_absCont ha hb hc π).trans ?_
        have h2 : 0 ≤ BFunc W2 x0 π := BFunc_nonneg W2 x0 hstand.user2_absCont π
        have h1 : BFunc W1 x0 π ≤ AFunc W1 x0 π := BFunc_le_AFunc W1 x0 hstand.user1_absCont π
        have hZ : CFunc WZ x0 π ≤ EFunc WZ x0 π := BFunc_le_AFunc WZ x0 hstand.warden_absCont π
        have hA1 : AFunc W1 x0 π ≤ Wmax * dmax := by
          unfold AFunc; rw [hπb]
          calc ∑ x : Active X x0, b_seq (φ j + N0) x * dFunc W1 x0 x.1
              ≤ ∑ x : Active X x0, Wmax * (dFunc W1 x0 x.1 + dFunc W2 x0 x.1 + dFunc WZ x0 x.1) :=
                Finset.sum_le_sum fun x _ => mul_le_mul (hbox x (Set.mem_univ x)).2
                  (by linarith [dFunc_nonneg W2 x0 hstand.user2_absCont x.1, dFunc_nonneg WZ x0 hstand.warden_absCont x.1])
                  (dFunc_nonneg W1 x0 hstand.user1_absCont x.1) (Real.sqrt_nonneg _)
            _ = Wmax * dmax := by rw [← Finset.mul_sum]
        have hEZ : EFunc WZ x0 π ≤ Wmax * dmax := by
          unfold EFunc; rw [hπb]
          calc ∑ x : Active X x0, b_seq (φ j + N0) x * dFunc WZ x0 x.1
              ≤ ∑ x : Active X x0, Wmax * (dFunc W1 x0 x.1 + dFunc W2 x0 x.1 + dFunc WZ x0 x.1) :=
                Finset.sum_le_sum fun x _ => mul_le_mul (hbox x (Set.mem_univ x)).2
                  (by linarith [dFunc_nonneg W1 x0 hstand.user1_absCont x.1, dFunc_nonneg W2 x0 hstand.user2_absCont x.1])
                  (dFunc_nonneg WZ x0 hstand.warden_absCont x.1) (Real.sqrt_nonneg _)
            _ = Wmax * dmax := by rw [← Finset.mul_sum]
        nlinarith
    obtain ⟨Lphi, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hconic_in_Icc
    let idx : ℕ → ℕ := fun m => φ (ψ m) + N0
    have hidx_atTop : Tendsto idx atTop atTop := hψ_atTop.comp hψ_mono.tendsto_atTop
    have hb_lim : Tendsto (fun m => b_seq (idx m)) atTop (𝓝 bstar) := hφ_lim.comp hψ_mono.tendsto_atTop
    have hG_star : GForm WZ x0 bstar ≤ 2 := by
      have hG_cont : Continuous (fun v : Active X x0 → ℝ => GForm WZ x0 v) := by
        unfold GForm
        have hterm : ∀ z : Z, Continuous fun v : Active X x0 → ℝ =>
            if WZ.trans x0 z ≤ 0 then 0 else (∑ x : Active X x0, v x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z := by
          intro z; split_ifs
          · exact continuous_const
          · fun_prop
        have hsum : ∀ s : Finset Z, Continuous fun v : Active X x0 → ℝ =>
            ∑ z ∈ s, if WZ.trans x0 z ≤ 0 then 0 else (∑ x : Active X x0, v x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z := by
          classical
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert z s hz ih =>
            convert (hterm z).add ih using 1
            ext v; exact Finset.sum_insert hz
        exact hsum Finset.univ
      have hG_lim := hG_cont.continuousAt.tendsto.comp hb_lim
      have hRHS : Tendsto (fun m => 2 + C3 * (1 / Real.sqrt ((idx m + 1 : ℕ) : ℝ))) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add ((hinv_n.comp hidx_atTop).const_mul C3)
      refine le_of_tendsto_of_tendsto hG_lim hRHS (Filter.Eventually.of_forall fun m => ?_)
      dsimp only [Function.comp_apply, b_seq]
      have h1 := (hbd (idx m + 1) (Nat.succ_pos _) (code (idx m)) (hcov (idx m))).2
      rw [div_eq_mul_inv] at h1
      simpa only [one_div] using h1
    have hLphi_ge : conicPhi W1 W2 WZ x0 a b c bstar ≤ Lphi :=
      conicPhi_seq_lsc W1 W2 WZ x0 hstand ha hb hc (fun m => hb_nn (idx m)) hb_lim hψ_lim
    -- Pass to the limit in `hfour (idx m)`!
    have herr1_0 : Tendsto (fun n => (code n).err1 W1) atTop (𝓝 0) :=
      squeeze_zero (fun n => (code n).err1_nonneg W1) (fun n => le_add_of_nonneg_right ((code n).err2_nonneg W2)) herr
    have herr2_0 : Tendsto (fun n => (code n).err2 W2) atTop (𝓝 0) :=
      squeeze_zero (fun n => (code n).err2_nonneg W2) (fun n => le_add_of_nonneg_left ((code n).err1_nonneg W1)) herr
    -- Also need `M1 / s` and `M2 / s` bounded by `O(1)` (from `lemma3_m1_F1_upper` and `lemma3_F2_lower` + `b_seq ≤ Wmax`)!
    set C_err : ℝ := 2 * (Wmax * dmax + Real.log 2 + 1)
    have hM1_le : ∀ᶠ m in atTop, Real.log ((code (idx m)).M1 : ℝ) / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ) ≤ C_err := by
      have herr1_half : ∀ᶠ m in atTop, (code (idx m)).err1 W1 ≤ 1 / 2 :=
        (herr1_0.comp hidx_atTop).eventually (Iic_mem_nhds (by norm_num))
      have hinv_le1 : ∀ᶠ m in atTop, 1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ) ≤ 1 :=
        (hinv_s.comp hidx_atTop).eventually (Iic_mem_nhds one_pos)
      filter_upwards [herr1_half, hinv_le1] with m he1 hinv1
      set sm := Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ)
      have hsm_pos : 0 < sm := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have hF1 := lemma3_m1_F1_upper (code (idx m)) W1 x0 hstand.user1_absCont hsm_pos
      have hF1_nn : 0 ≤ (code (idx m)).condDivF W1 x0 :=
        Finset.sum_nonneg fun t _ => mul_nonneg ((code (idx m)).tDist.nonneg t)
          (klNats_nonneg _ _ (fun y hy => by
            simp only [StochBCCode.condOutGivenT, outDist_pmf]
            refine Finset.sum_eq_zero fun w _ => ?_
            have h0 : (∏ i : Fin (idx m + 1), W1.trans x0 (y i)) = 0 := hy
            obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp h0
            have hp0 : ((W1.power (idx m + 1)).trans w y) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i0) (hstand.user1_absCont (w i0) (y i0) hi0)
            rw [hp0, mul_zero]))
      have hA_le : ∑ x : Active X x0, b_seq (idx m) x * dFunc W1 x0 x.1 ≤ Wmax * dmax := by
        have hbox := hb_in_box (φ (ψ m))
        calc ∑ x : Active X x0, b_seq (idx m) x * dFunc W1 x0 x.1
            ≤ ∑ x : Active X x0, Wmax * (dFunc W1 x0 x.1 + dFunc W2 x0 x.1 + dFunc WZ x0 x.1) :=
              Finset.sum_le_sum fun x _ => mul_le_mul (hbox x (Set.mem_univ x)).2
                (by linarith [dFunc_nonneg W2 x0 hstand.user2_absCont x.1, dFunc_nonneg WZ x0 hstand.warden_absCont x.1])
                (dFunc_nonneg W1 x0 hstand.user1_absCont x.1) (Real.sqrt_nonneg _)
          _ = Wmax * dmax := by rw [← Finset.mul_sum]
      have hM1_nn : 0 ≤ Real.log ((code (idx m)).M1 : ℝ) / sm :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (code (idx m)).hM1)) hsm_pos.le
      have h1 : (1 - (code (idx m)).err1 W1) * (Real.log ((code (idx m)).M1 : ℝ) / sm) ≤
          Wmax * dmax + Real.log 2 * (1 / sm) := by
        have hdiv := div_le_div_of_nonneg_right hF1 hsm_pos.le
        have hrew : (Real.log ((code (idx m)).M1 : ℝ) - ((code (idx m)).err1 W1 * Real.log ((code (idx m)).M1 : ℝ) + Real.log 2)) / sm =
            (1 - (code (idx m)).err1 W1) * (Real.log ((code (idx m)).M1 : ℝ) / sm) - Real.log 2 * (1 / sm) := by
          field_simp [hsm_pos.ne']; ring
        have hF1_div : 0 ≤ (code (idx m)).condDivF W1 x0 / sm := div_nonneg hF1_nn hsm_pos.le
        rw [hrew, sub_div, mul_div_cancel_left₀ _ hsm_pos.ne'] at hdiv; linarith
      dsimp only [C_err]; nlinarith [Real.log_nonneg one_le_two]
    have hM2_le : ∀ᶠ m in atTop, Real.log ((code (idx m)).M2 : ℝ) / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ) ≤ C_err := by
      have herr2_half : ∀ᶠ m in atTop, (code (idx m)).err2 W2 ≤ 1 / 2 :=
        (herr2_0.comp hidx_atTop).eventually (Iic_mem_nhds (by norm_num))
      have hinv_le1 : ∀ᶠ m in atTop, 1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ) ≤ 1 :=
        (hinv_s.comp hidx_atTop).eventually (Iic_mem_nhds one_pos)
      filter_upwards [herr2_half, hinv_le1] with m he2 hinv1
      set sm := Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ)
      have hsm_pos : 0 < sm := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have hF2 := lemma3_F2_lower (code (idx m)) W2 x0 hstand.user2_absCont
      have hF2_up : (code (idx m)).condDivF W2 x0 ≤ sm * ∑ x : Active X x0, b_seq (idx m) x * dFunc W2 x0 x.1 := by
        have htel := theorem1_hybrid_telescope (code (idx m)) W2 (trivialUnitDMC X) x0 hstand.user2_absCont
          (fun _ _ h => by simp [trivialUnitDMC, dmcRow] at h)
        have h2 := htel.2
        have hπ0 := empiricalProfile_BFunc (code (idx m)) W2 (trivialUnitDMC X) x0 hsm_pos W2
        have hle := BFunc_le_AFunc W2 x0 hstand.user2_absCont (empiricalProfile (code (idx m)) W2 (trivialUnitDMC X) x0 hsm_pos)
        have hA2 : AFunc W2 x0 (empiricalProfile (code (idx m)) W2 (trivialUnitDMC X) x0 hsm_pos) =
            ∑ x : Active X x0, b_seq (idx m) x * dFunc W2 x0 x.1 := by
          unfold AFunc dFunc; rw [empiricalProfile_bVec]
        have hmul := mul_le_mul_of_nonneg_left (hπ0.symm ▸ hle) hsm_pos.le
        rw [← mul_assoc, mul_one_div_cancel hsm_pos.ne', one_mul, hA2] at hmul
        exact h2.trans hmul
      have hA_le : ∑ x : Active X x0, b_seq (idx m) x * dFunc W2 x0 x.1 ≤ Wmax * dmax := by
        have hbox := hb_in_box (φ (ψ m))
        calc ∑ x : Active X x0, b_seq (idx m) x * dFunc W2 x0 x.1
            ≤ ∑ x : Active X x0, Wmax * (dFunc W1 x0 x.1 + dFunc W2 x0 x.1 + dFunc WZ x0 x.1) :=
              Finset.sum_le_sum fun x _ => mul_le_mul (hbox x (Set.mem_univ x)).2
                (by linarith [dFunc_nonneg W1 x0 hstand.user1_absCont x.1, dFunc_nonneg WZ x0 hstand.warden_absCont x.1])
                (dFunc_nonneg W2 x0 hstand.user2_absCont x.1) (Real.sqrt_nonneg _)
          _ = Wmax * dmax := by rw [← Finset.mul_sum]
      have hM2_nn : 0 ≤ Real.log ((code (idx m)).M2 : ℝ) / sm :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (code (idx m)).hM2)) hsm_pos.le
      have h1 : (1 - (code (idx m)).err2 W2) * (Real.log ((code (idx m)).M2 : ℝ) / sm) ≤
          Wmax * dmax + Real.log 2 * (1 / sm) := by
        have hdiv := div_le_div_of_nonneg_right (hF2.trans hF2_up) hsm_pos.le
        have hrew : (Real.log ((code (idx m)).M2 : ℝ) - ((code (idx m)).err2 W2 * Real.log ((code (idx m)).M2 : ℝ) + Real.log 2)) / sm =
            (1 - (code (idx m)).err2 W2) * (Real.log ((code (idx m)).M2 : ℝ) / sm) - Real.log 2 * (1 / sm) := by
          field_simp [hsm_pos.ne']; ring
        rw [hrew, mul_div_cancel_left₀ _ hsm_pos.ne'] at hdiv; linarith
      dsimp only [C_err]; nlinarith [Real.log_nonneg one_le_two]
    -- Now take `m → ∞` in `hfour (idx m)` with `η = ε / (8 * (lam1 + lam2 + μ + ν + 1))`!
    set η := ε / (8 * (lam1 + lam2 + μ + ν + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    have hM1_ev := hrate1 η hη
    have hM2_ev := hrate2 η hη
    have hkey_ev := hkey η hη
    have hlimLHS : Tendsto (fun m =>
        lam1 * (L1 - η) + lam2 * (L2 - η) -
        ((lam1 + ν) * ((code (idx m)).err1 W1 * C_err + Real.log 2 * (1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ))) +
         (lam2 + μ + ν) * ((code (idx m)).err2 W2 * C_err + Real.log 2 * (1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ))))) atTop
        (𝓝 (lam1 * (L1 - η) + lam2 * (L2 - η))) := by
      have h1 := ((herr1_0.comp hidx_atTop).mul_const C_err).add ((hinv_s.comp hidx_atTop).const_mul (Real.log 2))
      have h2 := ((herr2_0.comp hidx_atTop).mul_const C_err).add ((hinv_s.comp hidx_atTop).const_mul (Real.log 2))
      simpa using (tendsto_const_nhds (x := lam1 * (L1 - η) + lam2 * (L2 - η))).sub
        ((h1.const_mul (lam1 + ν)).add (h2.const_mul (lam2 + μ + ν)))
    have hlimRHS : Tendsto (fun m =>
        (μ + ν) * (k + η + δ * (1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ))) +
        (lam1 + ν) * (∑ x : Active X x0, b_seq (idx m) x * dFunc W1 x0 x.1) -
        ν * (∑ x : Active X x0, b_seq (idx m) x * dFunc WZ x0 x.1) -
        conicPhi W1 W2 WZ x0 a b c (b_seq (idx m))) atTop
        (𝓝 ((μ + ν) * (k + η) +
          (lam1 + ν) * (∑ x : Active X x0, bstar x * dFunc W1 x0 x.1) -
          ν * (∑ x : Active X x0, bstar x * dFunc WZ x0 x.1) - Lphi)) := by
      have h1 := ((tendsto_const_nhds (x := k + η)).add ((hinv_s.comp hidx_atTop).const_mul δ)).const_mul (μ + ν)
      have hA_lim : Tendsto (fun m => ∑ x : Active X x0, b_seq (idx m) x * dFunc W1 x0 x.1) atTop
          (𝓝 (∑ x : Active X x0, bstar x * dFunc W1 x0 x.1)) :=
        (by fun_prop : Continuous fun v : Active X x0 → ℝ => ∑ x : Active X x0, v x * dFunc W1 x0 x.1).continuousAt.tendsto.comp hb_lim
      have hE_lim : Tendsto (fun m => ∑ x : Active X x0, b_seq (idx m) x * dFunc WZ x0 x.1) atTop
          (𝓝 (∑ x : Active X x0, bstar x * dFunc WZ x0 x.1)) :=
        (by fun_prop : Continuous fun v : Active X x0 → ℝ => ∑ x : Active X x0, v x * dFunc WZ x0 x.1).continuousAt.tendsto.comp hb_lim
      simpa using ((h1.add (hA_lim.const_mul (lam1 + ν))).sub (hE_lim.const_mul ν)).sub hψ_lim
    have hev : ∀ᶠ m in atTop,
        lam1 * (L1 - η) + lam2 * (L2 - η) -
        ((lam1 + ν) * ((code (idx m)).err1 W1 * C_err + Real.log 2 * (1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ))) +
         (lam2 + μ + ν) * ((code (idx m)).err2 W2 * C_err + Real.log 2 * (1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ)))) ≤
        (μ + ν) * (k + η + δ * (1 / Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ))) +
        (lam1 + ν) * (∑ x : Active X x0, b_seq (idx m) x * dFunc W1 x0 x.1) -
        ν * (∑ x : Active X x0, b_seq (idx m) x * dFunc WZ x0 x.1) -
        conicPhi W1 W2 WZ x0 a b c (b_seq (idx m)) := by
      filter_upwards [hidx_atTop.eventually hM1_ev, hidx_atTop.eventually hM2_ev, hidx_atTop.eventually hkey_ev,
        hM1_le, hM2_le] with m hM1m hM2m hkm hM1u hM2u
      set sm := Real.sqrt (((idx m + 1 : ℕ) : ℝ) * δ)
      have hsm_pos : 0 < sm := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
      have h1 : L1 - η ≤ Real.log ((code (idx m)).M1 : ℝ) / sm := (le_div_iff₀ hsm_pos).mpr hM1m
      have h2 : L2 - η ≤ Real.log ((code (idx m)).M2 : ℝ) / sm := (le_div_iff₀ hsm_pos).mpr hM2m
      have hk_m : entNats (code (idx m)).keyDist / sm ≤ k + η := (div_le_iff₀ hsm_pos).mpr hkm
      have hf := hfour (idx m)
      have hrewL : (lam1 * Real.log ((code (idx m)).M1 : ℝ) + lam2 * Real.log ((code (idx m)).M2 : ℝ)) / sm -
          ((lam1 + ν) * ((code (idx m)).err1 W1 * Real.log ((code (idx m)).M1 : ℝ) + Real.log 2) +
           (lam2 + μ + ν) * ((code (idx m)).err2 W2 * Real.log ((code (idx m)).M2 : ℝ) + Real.log 2)) / sm =
          lam1 * (Real.log ((code (idx m)).M1 : ℝ) / sm) + lam2 * (Real.log ((code (idx m)).M2 : ℝ) / sm) -
          ((lam1 + ν) * ((code (idx m)).err1 W1 * (Real.log ((code (idx m)).M1 : ℝ) / sm) + Real.log 2 * (1 / sm)) +
           (lam2 + μ + ν) * ((code (idx m)).err2 W2 * (Real.log ((code (idx m)).M2 : ℝ) / sm) + Real.log 2 * (1 / sm))) := by
        field_simp [hsm_pos.ne']
      have hrewK : (entNats (code (idx m)).keyDist + δ) / sm = entNats (code (idx m)).keyDist / sm + δ * (1 / sm) := by
        field_simp [hsm_pos.ne']
      have he1_bd : (code (idx m)).err1 W1 * (Real.log ((code (idx m)).M1 : ℝ) / sm) ≤ (code (idx m)).err1 W1 * C_err :=
        mul_le_mul_of_nonneg_left hM1u ((code (idx m)).err1_nonneg W1)
      have he2_bd : (code (idx m)).err2 W2 * (Real.log ((code (idx m)).M2 : ℝ) / sm) ≤ (code (idx m)).err2 W2 * C_err :=
        mul_le_mul_of_nonneg_left hM2u ((code (idx m)).err2_nonneg W2)
      have hm1 : lam1 * (L1 - η) ≤ lam1 * (Real.log ((code (idx m)).M1 : ℝ) / sm) :=
        mul_le_mul_of_nonneg_left h1 hlam1
      have hm2 : lam2 * (L2 - η) ≤ lam2 * (Real.log ((code (idx m)).M2 : ℝ) / sm) :=
        mul_le_mul_of_nonneg_left h2 hlam2
      have hme1 : (lam1 + ν) * ((code (idx m)).err1 W1 * (Real.log ((code (idx m)).M1 : ℝ) / sm) + Real.log 2 * (1 / sm)) ≤
          (lam1 + ν) * ((code (idx m)).err1 W1 * C_err + Real.log 2 * (1 / sm)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hme2 : (lam2 + μ + ν) * ((code (idx m)).err2 W2 * (Real.log ((code (idx m)).M2 : ℝ) / sm) + Real.log 2 * (1 / sm)) ≤
          (lam2 + μ + ν) * ((code (idx m)).err2 W2 * C_err + Real.log 2 * (1 / sm)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hmk : (μ + ν) * ((entNats (code (idx m)).keyDist + δ) / sm) ≤
          (μ + ν) * (k + η + δ * (1 / sm)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      dsimp only [] at hf
      rw [hrewL] at hf
      linarith
    have hlim_le := le_of_tendsto_of_tendsto hlimLHS hlimRHS hev
    have hd_star := hdual_v bstar hbstar_nn hG_star
    have hη_sum : (lam1 + lam2 + μ + ν) * η ≤ ε / 2 := by
      have hden : 0 < lam1 + lam2 + μ + ν + 1 := by positivity
      calc (lam1 + lam2 + μ + ν) * η ≤ (lam1 + lam2 + μ + ν + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
        _ = ε / 8 := by dsimp only [η]; field_simp [hden.ne']
        _ ≤ ε / 2 := by linarith
    linarith
  · -- Achievability `Rdet ⊆ Cdet` via `strict_witness_achievable`!
    rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, π, hG, hC, hE, hL1, hL2⟩
    exact Cdet_downwardClosed W1 W2 WZ x0 δ k
      (strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk π πstar hG hC hE hG_s hC_s hE_s)
      hL1_nn hL2_nn hL1 hL2

end ConicTensorization


end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
