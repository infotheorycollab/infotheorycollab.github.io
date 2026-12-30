import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Theorem6Ord

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Theorem6Complementary

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Recast the dummy receiver-2 output alphabet of a `StochBCCode` (preserving `M1, M2, KS, keyDist, enc`,
    hence preserving `tDist, condInputGivenT, condDivF, inputDist, empActiveVec, activeMass` definitionally). -/
def StochBCCode.recastY2 {Y2' : Type*} [Fintype Y2'] {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    StochBCCode X Y1 Y2' n where
  M1 := c.M1
  M2 := c.M2
  KS := c.KS
  hM1 := c.hM1
  hM2 := c.hM2
  hKS := c.hKS
  keyDist := c.keyDist
  enc := c.enc
  dec1 := c.dec1
  dec2 := fun _ => ⟨0, c.hM2⟩

def trivialUnitDMC (X : Type*) [Fintype X] : DMC X Unit where
  trans _ _ := 1
  nonneg _ _ := zero_le_one
  sum_one _ := by simp

private lemma contextXiJoint_pmf_dd
    {X Y1 Y2 Yj : Type*} [Fintype X] [DecidableEq X] [Fintype Y1] [Fintype Y2] [Fintype Yj]
    {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W2 : DMC X Y2) (Wj : DMC X Yj)
    (i : Fin n) (t : Fin c.M2 × Fin c.KS) (u : ContextOut Y2 Yj n i) (xk : X) :
    (contextXiJoint c W2 Wj i t).pmf (u, xk) =
    ∑ x : Fin n → X, if x i = xk then (c.condInputGivenT t).pmf x * (contextDMC W2 Wj i).trans x u else 0 := by
  classical
  simp only [contextXiJoint, ProbDist.map, DMC.joint]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single u]
  · by_cases hx : x i = xk <;> simp [hx]
  · intro u' _ hu'; rw [if_neg]; intro h; exact hu' (Prod.mk.inj h).1
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Forward chain rule via `hybridPosterior` with `trivialUnitDMC`:
    `F_W = ∑_{i, t, u} P(t, u) D_W(P_{X_i | T=t, Y^{<i}=u})`. -/
lemma condDivF_eq_forward_posterior {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) :
    c.condDivF W x0 =
      ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y Unit n i,
        c.tDist.pmf t * contextProb (c.recastY2 (Y2' := Y)) W (trivialUnitDMC X) i t u *
          divFunc W x0 (hybridPosterior (c.recastY2 (Y2' := Y)) W (trivialUnitDMC X) x0 i t u) := by
  let c' := c.recastY2 (Y2' := Y)
  have hacU : ∀ x, AbsCont (dmcRow (trivialUnitDMC X) x) (dmcRow (trivialUnitDMC X) x0) := fun _ _ h => by
    simp [trivialUnitDMC, dmcRow] at h
  have htel := theorem1_hybrid_telescope c' W (trivialUnitDMC X) x0 hac hacU
  have hFU : c'.condDivF (trivialUnitDMC X) x0 = 0 := by
    unfold StochBCCode.condDivF
    refine Finset.sum_eq_zero fun t _ => ?_
    have heq : c'.condOutGivenT (trivialUnitDMC X) t = Bridge.iidDist (dmcRow (trivialUnitDMC X) x0) n := by
      apply probDist_ext; intro u
      simp only [StochBCCode.condOutGivenT, outDist_pmf, Bridge.iidDist, DMC.power, dmcRow, trivialUnitDMC,
        Finset.prod_const_one, mul_one, ProbDist.sum_one]
    rw [heq, klNats_self, mul_zero]
  have hDU : ∀ p : ProbDist X, divFunc (trivialUnitDMC X) x0 p = 0 := fun p => by
    unfold divFunc
    have heq : outDist (trivialUnitDMC X) p = dmcRow (trivialUnitDMC X) x0 := by
      apply probDist_ext; intro u
      simp [outDist_pmf, dmcRow, trivialUnitDMC, p.sum_one]
    rw [heq, klNats_self]
  have h1 := htel.1
  simp_rw [hFU, hDU, sub_zero] at h1
  exact h1

/-- Forward degradation Jensen inequality: if `StochDegraded W_a W_b`, then for every channel `W_target`,
    `∑ E[D_{W_target}(P_{X_i | T, Y_b^{<i}})] ≤ ∑ E[D_{W_target}(P_{X_i | T, Y_a^{<i}})]`. -/
lemma forward_posterior_degraded_le {Ya Yb Yt : Type*} [Fintype Ya] [Fintype Yb] [Fintype Yt]
    {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (Wa : DMC X Ya) (Wb : DMC X Yb) (Wt : DMC X Yt) (x0 : X)
    (hact : ∀ x, AbsCont (dmcRow Wt x) (dmcRow Wt x0))
    (hdeg : StochDegraded Wa Wb) :
    (∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ ub : ContextOut Yb Unit n i,
        c.tDist.pmf t * contextProb (c.recastY2 (Y2' := Yb)) Wb (trivialUnitDMC X) i t ub *
          divFunc Wt x0 (hybridPosterior (c.recastY2 (Y2' := Yb)) Wb (trivialUnitDMC X) x0 i t ub)) ≤
    (∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ ua : ContextOut Ya Unit n i,
        c.tDist.pmf t * contextProb (c.recastY2 (Y2' := Ya)) Wa (trivialUnitDMC X) i t ua *
          divFunc Wt x0 (hybridPosterior (c.recastY2 (Y2' := Ya)) Wa (trivialUnitDMC X) x0 i t ua)) := by
  let ca := c.recastY2 (Y2' := Ya)
  let cb := c.recastY2 (Y2' := Yb)
  rcases hdeg with ⟨M, rfl⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
  have hfactor : ∀ (ybp : PrefixOut Yb i.1) (s : SuffixOut Unit n (i.1 + 1)) (w : Fin n → X),
      (contextDMC (dmcComp Wa M) (trivialUnitDMC X) i).trans w (ybp, s) =
      ∑ yap : PrefixOut Ya i.1,
        (contextDMC Wa (trivialUnitDMC X) i).trans w (yap, s) * (M.power i.1).trans yap ybp := by
    intro ybp s w
    simp only [contextDMC, trivialUnitDMC, Finset.prod_const_one, mul_one, DMC.power, dmcComp]
    have h1 : ∀ yap : PrefixOut Ya i.1,
        (∏ j : Fin i.1, Wa.trans (w ⟨j.1, Nat.lt_trans j.2 i.2⟩) (yap j)) *
        (∏ j : Fin i.1, M.trans (yap j) (ybp j)) =
        ∏ j : Fin i.1, (Wa.trans (w ⟨j.1, Nat.lt_trans j.2 i.2⟩) (yap j) * M.trans (yap j) (ybp j)) :=
      fun yap => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    exact Fintype.prod_sum (fun (j : Fin i.1) (ya : Ya) =>
      Wa.trans (w ⟨j.1, Nat.lt_trans j.2 i.2⟩) ya * M.trans ya (ybp j))
  have hctx_rel : ∀ (ybp : PrefixOut Yb i.1) (s : SuffixOut Unit n (i.1 + 1)),
      contextProb cb (dmcComp Wa M) (trivialUnitDMC X) i t (ybp, s) =
      ∑ yap : PrefixOut Ya i.1,
        contextProb ca Wa (trivialUnitDMC X) i t (yap, s) * (M.power i.1).trans yap ybp := by
    intro ybp s
    let tb : Fin cb.M2 × Fin cb.KS := t
    let ta : Fin ca.M2 × Fin ca.KS := t
    change contextProb cb (dmcComp Wa M) (trivialUnitDMC X) i tb (ybp, s) =
      ∑ yap : PrefixOut Ya i.1, contextProb ca Wa (trivialUnitDMC X) i ta (yap, s) * (M.power i.1).trans yap ybp
    simp_rw [contextProb_eq_outDist, outDist_pmf, hfactor, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yap _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [show (cb.condInputGivenT tb).pmf w = (ca.condInputGivenT ta).pmf w from rfl]; ring
  have hconv : ∀ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p q : ProbDist X),
      divFunc Wt x0 (mixDist θ hθ0 hθ1 p q) ≤ (1 - θ) * divFunc Wt x0 p + θ * divFunc Wt x0 q := by
    intro θ hθ0 hθ1 p q
    have hacU : ∀ x, AbsCont (dmcRow (trivialUnitDMC X) x) (dmcRow (trivialUnitDMC X) x0) := fun _ _ h => by
      simp [trivialUnitDMC, dmcRow] at h
    have hdegU : StochDegraded Wt (trivialUnitDMC X) := ⟨trivialUnitDMC Yt, by
      cases Wt with | mk tr nn s1 =>
      simp only [dmcComp, trivialUnitDMC]; congr 1; funext x u
      simp only [mul_one]; exact (s1 x).symm⟩
    have hDU : ∀ r : ProbDist X, divFunc (trivialUnitDMC X) x0 r = 0 := fun r => by
      unfold divFunc
      have heq : outDist (trivialUnitDMC X) r = dmcRow (trivialUnitDMC X) x0 := by
        apply probDist_ext; intro u; simp [outDist_pmf, dmcRow, trivialUnitDMC, r.sum_one]
      rw [heq, klNats_self]
    have h := lemma1_lessNoisy_convex Wt (trivialUnitDMC X) x0 hact hacU hdegU.lessNoisy θ hθ0 hθ1 p q
    simp_rw [hDU, sub_zero] at h
    exact h
  have hterm : ∀ ub : ContextOut Yb Unit n i,
      c.tDist.pmf t * contextProb cb (dmcComp Wa M) (trivialUnitDMC X) i t ub *
        divFunc Wt x0 (hybridPosterior cb (dmcComp Wa M) (trivialUnitDMC X) x0 i t ub) ≤
      ∑ yap : PrefixOut Ya i.1,
        c.tDist.pmf t * contextProb ca Wa (trivialUnitDMC X) i t (yap, ub.2) * (M.power i.1).trans yap ub.1 *
          divFunc Wt x0 (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, ub.2)) := by
    rintro ⟨ybp, s⟩
    by_cases hpb : contextProb cb (dmcComp Wa M) (trivialUnitDMC X) i t (ybp, s) ≤ 0
    · have hpb0 : contextProb cb (dmcComp Wa M) (trivialUnitDMC X) i t (ybp, s) = 0 :=
        le_antisymm hpb ((contextXiJoint cb (dmcComp Wa M) (trivialUnitDMC X) i t).fst.nonneg _)
      rw [hpb0, mul_zero, zero_mul]
      refine Finset.sum_nonneg fun yap _ => mul_nonneg (mul_nonneg (mul_nonneg (c.tDist.nonneg t)
        ((contextXiJoint ca Wa (trivialUnitDMC X) i t).fst.nonneg _))
        ((M.power i.1).nonneg _ _)) (klNats_nonneg _ _ (outDist_absCont Wt x0 hact _))
    · push Not at hpb
      set Pb := contextProb cb (dmcComp Wa M) (trivialUnitDMC X) i t (ybp, s)
      let lam : ProbDist (PrefixOut Ya i.1) :=
        { pmf := fun yap => contextProb ca Wa (trivialUnitDMC X) i t (yap, s) * (M.power i.1).trans yap ybp / Pb
          nonneg := fun yap => div_nonneg (mul_nonneg
            ((contextXiJoint ca Wa (trivialUnitDMC X) i t).fst.nonneg _)
            ((M.power i.1).nonneg _ _)) hpb.le
          sum_one := by rw [← Finset.sum_div, ← hctx_rel ybp s, div_self hpb.ne'] }
      have hmix_eq : (⟨fun x => ∑ yap, lam.pmf yap * (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s)).pmf x,
          fun x => Finset.sum_nonneg fun yap _ => mul_nonneg (lam.nonneg yap) ((hybridPosterior _ _ _ _ _ _ _).nonneg x),
          by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ProbDist.sum_one, mul_one]; exact lam.sum_one⟩ : ProbDist X) =
          hybridPosterior cb (dmcComp Wa M) (trivialUnitDMC X) x0 i t (ybp, s) := by
        apply probDist_ext; intro xk; dsimp only
        have hrhs : (hybridPosterior cb (dmcComp Wa M) (trivialUnitDMC X) x0 i t (ybp, s)).pmf xk =
            (∑ w : Fin n → X, if w i = xk then (c.condInputGivenT t).pmf w * (contextDMC (dmcComp Wa M) (trivialUnitDMC X) i).trans w (ybp, s) else 0) / Pb := by
          have hpb' : 0 < (contextXiJoint cb (dmcComp Wa M) (trivialUnitDMC X) i t).fst.pmf (ybp, s) := hpb
          unfold hybridPosterior condDist; rw [dif_pos hpb']; dsimp only
          rw [contextXiJoint_pmf_dd cb (dmcComp Wa M) (trivialUnitDMC X) i t (ybp, s) xk]; rfl
        rw [hrhs]
        have ht_eq : ∀ yap : PrefixOut Ya i.1,
            lam.pmf yap * (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s)).pmf xk =
            ((∑ w : Fin n → X, if w i = xk then (c.condInputGivenT t).pmf w * (contextDMC Wa (trivialUnitDMC X) i).trans w (yap, s) else 0) *
              (M.power i.1).trans yap ybp) / Pb := fun yap => by
          by_cases hpa : 0 < contextProb ca Wa (trivialUnitDMC X) i t (yap, s)
          · have h1p : (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s)).pmf xk =
                (∑ w : Fin n → X, if w i = xk then (c.condInputGivenT t).pmf w * (contextDMC Wa (trivialUnitDMC X) i).trans w (yap, s) else 0) /
                  contextProb ca Wa (trivialUnitDMC X) i t (yap, s) := by
              have hpa' : 0 < (contextXiJoint ca Wa (trivialUnitDMC X) i t).fst.pmf (yap, s) := hpa
              unfold hybridPosterior condDist; rw [dif_pos hpa']; dsimp only
              rw [contextXiJoint_pmf_dd ca Wa (trivialUnitDMC X) i t (yap, s) xk]; rfl
            rw [h1p]; simp only [lam]; field_simp [hpb.ne', hpa.ne']
          · have hpa0 : contextProb ca Wa (trivialUnitDMC X) i t (yap, s) = 0 :=
              le_antisymm (not_lt.mp hpa) ((contextXiJoint ca Wa (trivialUnitDMC X) i t).fst.nonneg _)
            have hnum0 : (∑ w : Fin n → X, if w i = xk then (c.condInputGivenT t).pmf w * (contextDMC Wa (trivialUnitDMC X) i).trans w (yap, s) else 0) = 0 := by
              let ta : Fin ca.M2 × Fin ca.KS := t
              have hle : (∑ w : Fin n → X, if w i = xk then (ca.condInputGivenT ta).pmf w * (contextDMC Wa (trivialUnitDMC X) i).trans w (yap, s) else 0) ≤
                  contextProb ca Wa (trivialUnitDMC X) i ta (yap, s) := by
                rw [contextProb_eq_outDist, outDist_pmf]
                refine Finset.sum_le_sum fun w _ => ?_
                split_ifs
                · exact le_rfl
                · exact mul_nonneg ((ca.condInputGivenT ta).nonneg _) ((contextDMC _ _ _).nonneg _ _)
              exact le_antisymm (hle.trans hpa0.le) (Finset.sum_nonneg fun w _ => by split_ifs <;> [exact mul_nonneg ((c.condInputGivenT t).nonneg _) ((contextDMC _ _ _).nonneg _ _); exact le_rfl])
            simp [lam, hpa0, hnum0]
        simp_rw [ht_eq, ← Finset.sum_div]
        congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w i = xk
        · simp only [hw, ↓reduceIte, hfactor, Finset.mul_sum, mul_assoc]
        · simp [hw]
      have hj := finite_jensen_probDist (divFunc Wt x0) hconv lam (fun yap => hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s))
      rw [hmix_eq] at hj
      have hmul := mul_le_mul_of_nonneg_left hj (mul_nonneg (c.tDist.nonneg t) hpb.le)
      refine hmul.trans (le_of_eq ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun yap _ => ?_
      have hpb_ne : contextProb cb (dmcComp Wa M) (trivialUnitDMC X) i t (ybp, s) ≠ 0 := hpb.ne'
      dsimp only [lam, Pb]; field_simp [hpb_ne]
  refine (Finset.sum_le_sum fun ub _ => hterm ub).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hswap : ∀ s : SuffixOut Unit n (i.1 + 1),
      (∑ ybp : PrefixOut Yb i.1, ∑ yap : PrefixOut Ya i.1,
        c.tDist.pmf t * contextProb ca Wa (trivialUnitDMC X) i t (yap, s) * (M.power i.1).trans yap ybp *
          divFunc Wt x0 (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s))) =
      ∑ yap : PrefixOut Ya i.1,
        c.tDist.pmf t * contextProb ca Wa (trivialUnitDMC X) i t (yap, s) *
          divFunc Wt x0 (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s)) := fun s => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yap _ => ?_
    have h1 : ∀ ybp, c.tDist.pmf t * contextProb ca Wa (trivialUnitDMC X) i t (yap, s) * (M.power i.1).trans yap ybp *
        divFunc Wt x0 (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s)) =
        (c.tDist.pmf t * contextProb ca Wa (trivialUnitDMC X) i t (yap, s) *
          divFunc Wt x0 (hybridPosterior ca Wa (trivialUnitDMC X) x0 i t (yap, s))) * (M.power i.1).trans yap ybp := fun _ => by ring
    simp_rw [h1, ← Finset.mul_sum, (M.power i.1).sum_one, mul_one]
  simp_rw [hswap]
  exact Finset.sum_comm

/-- **Theorem 6, Part 3 (Doubly Degraded Broadcast Channel, eq. (33)):**
    Suppose `X → Z → Y_1 → Y_2` is stochastically degraded. Then for deterministic encoders
    and every `k > 0`, `C_det(k) = R_det(k)`. -/
theorem theorem6_doubly_degraded
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hdegZ1 : StochDegraded WZ W1) (hdeg12 : StochDegraded W1 W2)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    Cdet W1 W2 WZ x0 δ k = Rdet W1 W2 WZ x0 k := by
  have hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p := fun p => by
    have h := lemma1_lessNoisy_nonneg W1 W2 x0 hstand.user1_absCont hstand.user2_absCont hdeg12.lessNoisy p
    linarith
  apply Set.Subset.antisymm
  · -- Converse `Cdet ⊆ Rdet` via the sandwich posterior `q_i = P_{X_i | T, Y_1^{<i}}`!
    refine closure_minimal ?_ (lemma2_Rdet_compact W1 W2 WZ x0 hstand k).isClosed
    rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, dcode, _, hkey, herr, hcov, hrate1, hrate2⟩
    let code := fun n => (dcode n).toStoch
    have hseq : ∀ n : ℕ, ∃ π : Profile X x0,
        π.length ≤ Fintype.card X + 2 ∧
        bVec π = (fun x : Active X x0 => (code n).activeMass x0 x.1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
        Real.log ((code n).M1 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
          ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + Real.log 2) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
            AFunc W1 x0 π - BFunc W1 x0 π ∧
        Real.log ((code n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) -
          ((code n).err2 W2 * Real.log ((code n).M2 : ℝ) + Real.log 2) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤
            BFunc W2 x0 π ∧
        BFunc WZ x0 π ≤ Real.log ((code n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) +
          (entNats (code n).keyDist + δ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ∧
        EFunc WZ x0 π ≤ (Real.log ((code n).M1 : ℝ) + Real.log ((code n).M2 : ℝ)) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) +
          (entNats (code n).keyDist + δ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := by
      intro n
      set s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
      let c1 := (code n).recastY2 (Y2' := Y1)
      let π0 := empiricalProfile c1 W1 (trivialUnitDMC X) x0 hs_pos
      obtain ⟨π, hlen, hb_eq, hB1_eq, hB2_eq, hC_eq⟩ := lemma2_caratheodory_four W1 W2 WZ x0 π0
      have hb0 : bVec π = fun x => (code n).activeMass x0 x.1 / s := by
        rw [hb_eq, empiricalProfile_bVec]; funext x; exact c1.empActiveVec_eq_activeMass_div x0 s x
      have hB1_0 : s * BFunc W1 x0 π = (code n).condDivF W1 x0 := by
        rw [hB1_eq, empiricalProfile_BFunc c1 W1 (trivialUnitDMC X) x0 hs_pos W1]
        rw [condDivF_eq_forward_posterior (code n) W1 x0 hstand.user1_absCont]
        field_simp [hs_pos.ne']; rfl
      have hB2_0 : (code n).condDivF W2 x0 ≤ s * BFunc W2 x0 π := by
        rw [hB2_eq, empiricalProfile_BFunc c1 W1 (trivialUnitDMC X) x0 hs_pos W2]
        rw [condDivF_eq_forward_posterior (code n) W2 x0 hstand.user2_absCont]
        have hmul : s * ((1 / s) * ∑ i : Fin (n + 1), ∑ t : Fin c1.M2 × Fin c1.KS, ∑ u : ContextOut Y1 Unit (n + 1) i,
            c1.tDist.pmf t * contextProb c1 W1 (trivialUnitDMC X) i t u *
              divFunc W2 x0 (hybridPosterior c1 W1 (trivialUnitDMC X) x0 i t u)) =
            ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y1 Unit (n + 1) i,
              (code n).tDist.pmf t * contextProb ((code n).recastY2 (Y2' := Y1)) W1 (trivialUnitDMC X) i t u *
                divFunc W2 x0 (hybridPosterior ((code n).recastY2 (Y2' := Y1)) W1 (trivialUnitDMC X) x0 i t u) := by
          field_simp [hs_pos.ne']; rfl
        rw [hmul]
        exact forward_posterior_degraded_le (code n) W1 W2 W2 x0 hstand.user2_absCont hdeg12
      have hCZ_0 : s * BFunc WZ x0 π ≤ (code n).condDivF WZ x0 := by
        rw [show BFunc WZ x0 π = CFunc WZ x0 π from rfl, hC_eq]
        change s * BFunc WZ x0 π0 ≤ _
        rw [empiricalProfile_BFunc c1 W1 (trivialUnitDMC X) x0 hs_pos WZ,
          condDivF_eq_forward_posterior (code n) WZ x0 hstand.warden_absCont]
        have hmul : s * ((1 / s) * ∑ i : Fin (n + 1), ∑ t : Fin c1.M2 × Fin c1.KS, ∑ u : ContextOut Y1 Unit (n + 1) i,
            c1.tDist.pmf t * contextProb c1 W1 (trivialUnitDMC X) i t u *
              divFunc WZ x0 (hybridPosterior c1 W1 (trivialUnitDMC X) x0 i t u)) =
            ∑ i : Fin (n + 1), ∑ t : Fin (code n).M2 × Fin (code n).KS, ∑ u : ContextOut Y1 Unit (n + 1) i,
              (code n).tDist.pmf t * contextProb ((code n).recastY2 (Y2' := Y1)) W1 (trivialUnitDMC X) i t u *
                divFunc WZ x0 (hybridPosterior ((code n).recastY2 (Y2' := Y1)) W1 (trivialUnitDMC X) x0 i t u) := by
          field_simp [hs_pos.ne']; rfl
        rw [hmul]
        exact forward_posterior_degraded_le (code n) WZ W1 WZ x0 hstand.warden_absCont hdegZ1
      have hF1_up : Real.log ((code n).M1 : ℝ) - ((code n).err1 W1 * Real.log ((code n).M1 : ℝ) + Real.log 2) ≤
          s * AFunc W1 x0 π - (code n).condDivF W1 x0 := by
        have h := lemma3_m1_F1_upper (code n) W1 x0 hstand.user1_absCont hs_pos
        have heq : (∑ x : Active X x0, (code n).empActiveVec x0 s x * dFunc W1 x0 x.1) = AFunc W1 x0 π := by
          unfold AFunc; refine Finset.sum_congr rfl fun x _ => ?_
          rw [hb0, (code n).empActiveVec_eq_activeMass_div x0 s x]
        rwa [heq] at h
      have hF2_low := lemma3_F2_lower (code n) W2 x0 hstand.user2_absCont
      have hFZ_up : (code n).condDivF WZ x0 ≤ Real.log ((code n).M2 : ℝ) + entNats (code n).keyDist + δ :=
        (lemma3_FZ_upper (code n) WZ x0 hstand.warden_absCont).trans (by linarith [hcov n])
      have hdet : s * EFunc WZ x0 π ≤ Real.log ((code n).M1 : ℝ) + Real.log ((code n).M2 : ℝ) + entNats (code n).keyDist + δ := by
        have h := lemma3_det_total_bound (dcode n) WZ x0 hstand.warden_absCont hs_pos
        have heq : (∑ x : Active X x0, (dcode n).toStoch.empActiveVec x0 s x * dFunc WZ x0 x.1) = EFunc WZ x0 π := by
          unfold EFunc; refine Finset.sum_congr rfl fun x _ => ?_
          rw [hb0, (code n).empActiveVec_eq_activeMass_div x0 s x]
        rw [heq] at h
        have hcov_n : klNats ((dcode n).toStoch.outputDist WZ) (iidDist (dmcRow WZ x0) (n + 1)) ≤ δ := hcov n
        exact h.trans (add_le_add le_rfl hcov_n)
      refine ⟨π, hlen, hb0, ?_, ?_, ?_, ?_⟩
      · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne',
          mul_sub, hB1_0]
        linarith
      · rw [← mul_le_mul_iff_right₀ hs_pos, mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
        linarith
      · rw [← mul_le_mul_iff_right₀ hs_pos, mul_add, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
        linarith
      · rw [← mul_le_mul_iff_right₀ hs_pos, mul_add, mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
        linarith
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
        hθ_g (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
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
    have hlimB1 := (continuous_BFunc_tuple W1 x0 hstand.user1_absCont).continuousAt.tendsto.comp hφ_lim
    have hlimB2 := (continuous_BFunc_tuple W2 x0 hstand.user2_absCont).continuousAt.tendsto.comp hφ_lim
    have hlimBZ := (continuous_BFunc_tuple WZ x0 hstand.warden_absCont).continuousAt.tendsto.comp hφ_lim
    have herr1_0 : Tendsto (fun n => (code n).err1 W1) atTop (𝓝 0) :=
      squeeze_zero (fun n => (code n).err1_nonneg W1) (fun n => le_add_of_nonneg_right ((code n).err2_nonneg W2)) herr
    have herr2_0 : Tendsto (fun n => (code n).err2 W2) atTop (𝓝 0) :=
      squeeze_zero (fun n => (code n).err2_nonneg W2) (fun n => le_add_of_nonneg_left ((code n).err1_nonneg W1)) herr
    -- Extract the four inequalities directly from `(hπ_seq (φ j + N0))`!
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
    · -- `C(πstar) ≤ B2(πstar) + k`
      unfold CFunc
      by_contra hlt; push Not at hlt
      set ε := BFunc WZ x0 πstar - (BFunc W2 x0 πstar + k); have hε : 0 < ε := sub_pos.mpr hlt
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
        have h2 := (hπ_seq (φ j + N0)).2.2.2.1; have h3 := (hπ_seq (φ j + N0)).2.2.2.2.1
        rw [← (hθ (φ j)).2.2.1] at h2; rw [← (hθ (φ j)).2.2.2] at h3
        have hM2_nn : 0 ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (code (φ j + N0)).hM2)) hsj_pos.le
        have hM2_le : Real.log ((code (φ j + N0)).M2 : ℝ) / sj ≤
            2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
          have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
              ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
              (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
            field_simp [hsj_pos.ne']; ring
          nlinarith [h2, hrew, herrj, hM2_nn]
        have hM2_le2 : Real.log ((code (φ j + N0)).M2 : ℝ) / sj ≤
            BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj) +
            2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
          have hmul := mul_le_mul_of_nonneg_left hM2_le ((code (φ j + N0)).err2_nonneg W2)
          have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
              ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
              Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
              (code (φ j + N0)).err2 W2 * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
            field_simp [hsj_pos.ne']; ring
          linarith
        have hkeyj : entNats (code (φ j + N0)).keyDist / sj ≤ k + ε / 2 := (div_le_iff₀ hsj_pos).mpr hkj
        have hrew3 : (entNats (code (φ j + N0)).keyDist + δ) / sj = entNats (code (φ j + N0)).keyDist / sj + δ * (1 / sj) := by
          field_simp [hsj_pos.ne']
        linarith
      linarith [le_of_tendsto_of_tendsto hlimBZ hlimRHS hev]
    · -- `E(πstar) ≤ A(πstar) - B1(πstar) + B2(πstar) + k`
      by_contra hlt; push Not at hlt
      set ε := EFunc WZ x0 πstar - (AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k)
      have hε : 0 < ε := sub_pos.mpr hlt
      have hkey_ev := hkey (ε / 2) (by linarith)
      have herr1_half : ∀ᶠ j in atTop, (code (φ j + N0)).err1 W1 ≤ 1 / 2 :=
        (herr1_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
      have herr2_half : ∀ᶠ j in atTop, (code (φ j + N0)).err2 W2 ≤ 1 / 2 :=
        (herr2_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
      have hlimRHS : Tendsto (fun j =>
          (AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j)))) +
          BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
          (δ + 2 * Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
          2 * (code (φ j + N0)).err1 W1 * (AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) +
            Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) +
          2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
            Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)))) atTop
          (𝓝 (AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + (k + ε / 2))) := by
        have h1 := ((hlimA.sub hlimB1).add hlimB2).add (tendsto_const_nhds (x := k + ε / 2))
        have h2 := (hinv_s.comp hψ_atTop).const_mul (δ + 2 * Real.log 2)
        have h3 := (hinv_s.comp hψ_atTop).const_mul (Real.log 2)
        have h4 := ((herr1_0.comp hψ_atTop).const_mul 2).mul ((hlimA.sub hlimB1).add h3)
        have h5 := ((herr2_0.comp hψ_atTop).const_mul 2).mul (hlimB2.add h3)
        simpa using ((h1.add h2).add h4).add h5
      have hev : ∀ᶠ j in atTop,
          EFunc WZ x0 (tupleToProfile (θ (φ j))) ≤
          (AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j)))) +
          BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
          (δ + 2 * Real.log 2) * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) +
          2 * (code (φ j + N0)).err1 W1 * (AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) +
            Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) +
          2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) +
            Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) := by
        filter_upwards [hψ_atTop.eventually hkey_ev, herr1_half, herr2_half] with j hkj he1j he2j
        set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
        have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
        have h1 := (hπ_seq (φ j + N0)).2.2.1; have h2 := (hπ_seq (φ j + N0)).2.2.2.1
        have hE := (hπ_seq (φ j + N0)).2.2.2.2.2
        have hAeq : AFunc W1 x0 (tupleToProfile (θ (φ j))) = AFunc W1 x0 (π_seq (φ j + N0)) := by simp only [AFunc, (hθ (φ j)).1]
        have hEeq : EFunc WZ x0 (tupleToProfile (θ (φ j))) = EFunc WZ x0 (π_seq (φ j + N0)) := by simp only [EFunc, (hθ (φ j)).1]
        rw [← hAeq, ← (hθ (φ j)).2.1] at h1; rw [← (hθ (φ j)).2.2.1] at h2; rw [← hEeq] at hE
        have hM1_nn : 0 ≤ Real.log ((code (φ j + N0)).M1 : ℝ) / sj :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (code (φ j + N0)).hM1)) hsj_pos.le
        have hM2_nn : 0 ≤ Real.log ((code (φ j + N0)).M2 : ℝ) / sj :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (code (φ j + N0)).hM2)) hsj_pos.le
        have hM1_bd : Real.log ((code (φ j + N0)).M1 : ℝ) / sj ≤
            (AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j)))) + Real.log 2 * (1 / sj) +
            2 * (code (φ j + N0)).err1 W1 * (AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
          have hrew : Real.log ((code (φ j + N0)).M1 : ℝ) / sj -
              ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) + Real.log 2) / sj =
              (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
            field_simp [hsj_pos.ne']; ring
          have hle2 : Real.log ((code (φ j + N0)).M1 : ℝ) / sj ≤
              2 * (AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
            nlinarith [h1, hrew, he1j, hM1_nn]
          have hmul := mul_le_mul_of_nonneg_left hle2 ((code (φ j + N0)).err1_nonneg W1)
          linarith
        have hM2_bd : Real.log ((code (φ j + N0)).M2 : ℝ) / sj ≤
            BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj) +
            2 * (code (φ j + N0)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
          have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
              ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
              (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
            field_simp [hsj_pos.ne']; ring
          have hle2 : Real.log ((code (φ j + N0)).M2 : ℝ) / sj ≤
              2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * (1 / sj)) := by
            nlinarith [h2, hrew, he2j, hM2_nn]
          have hmul := mul_le_mul_of_nonneg_left hle2 ((code (φ j + N0)).err2_nonneg W2)
          linarith
        have hkeyj : entNats (code (φ j + N0)).keyDist / sj ≤ k + ε / 2 := (div_le_iff₀ hsj_pos).mpr hkj
        have hrewE : (Real.log ((code (φ j + N0)).M1 : ℝ) + Real.log ((code (φ j + N0)).M2 : ℝ)) / sj +
            (entNats (code (φ j + N0)).keyDist + δ) / sj =
            Real.log ((code (φ j + N0)).M1 : ℝ) / sj + Real.log ((code (φ j + N0)).M2 : ℝ) / sj +
            entNats (code (φ j + N0)).keyDist / sj + δ * (1 / sj) := by
          field_simp [hsj_pos.ne']; ring
        linarith
      have hle : EFunc WZ x0 πstar ≤ AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + (k + ε / 2) :=
        le_of_tendsto_of_tendsto hlimE hlimRHS hev
      linarith
    · -- `L1 ≤ A(πstar) - B1(πstar)`
      by_contra hlt; push Not at hlt
      set ε := L1 - (AFunc W1 x0 πstar - BFunc W1 x0 πstar); have hε : 0 < ε := sub_pos.mpr hlt
      have hM1_ev := hrate1 (ε / 4) (by linarith)
      have herr1_half : ∀ᶠ j in atTop, (code (φ j + N0)).err1 W1 ≤ 1 / 2 :=
        (herr1_0.comp hψ_atTop).eventually (Iic_mem_nhds (by norm_num))
      have hlimLHS : Tendsto (fun j => (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / 4) -
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ))) atTop (𝓝 (L1 - ε / 4)) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (herr1_0.comp hψ_atTop)).mul_const (L1 - ε / 4)).sub
          ((hinv_s.comp hψ_atTop).const_mul (Real.log 2))
      have hev : ∀ᶠ j in atTop, (1 - (code (φ j + N0)).err1 W1) * (L1 - ε / 4) -
          Real.log 2 * (1 / Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)) ≤
          AFunc W1 x0 (tupleToProfile (θ (φ j))) - BFunc W1 x0 (tupleToProfile (θ (φ j))) := by
        filter_upwards [hψ_atTop.eventually hM1_ev, herr1_half] with j hM1j herrj
        set sj := Real.sqrt (((φ j + N0 + 1 : ℕ) : ℝ) * δ)
        have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ)
        have h1 : L1 - ε / 4 ≤ Real.log ((code (φ j + N0)).M1 : ℝ) / sj := (le_div_iff₀ hsj_pos).mpr hM1j
        have h2 := (hπ_seq (φ j + N0)).2.2.1
        have hAeq : AFunc W1 x0 (tupleToProfile (θ (φ j))) = AFunc W1 x0 (π_seq (φ j + N0)) := by simp only [AFunc, (hθ (φ j)).1]
        rw [← hAeq, ← (hθ (φ j)).2.1] at h2
        have hrew : Real.log ((code (φ j + N0)).M1 : ℝ) / sj -
            ((code (φ j + N0)).err1 W1 * Real.log ((code (φ j + N0)).M1 : ℝ) + Real.log 2) / sj =
            (1 - (code (φ j + N0)).err1 W1) * (Real.log ((code (φ j + N0)).M1 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
          field_simp [hsj_pos.ne']; ring
        nlinarith [h1, h2, hrew, herrj]
      linarith [le_of_tendsto_of_tendsto hlimLHS (hlimA.sub hlimB1) hev]
    · -- `L2 ≤ B2(πstar)`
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
        have h2 := (hπ_seq (φ j + N0)).2.2.2.1; rw [← (hθ (φ j)).2.2.1] at h2
        have hrew : Real.log ((code (φ j + N0)).M2 : ℝ) / sj -
            ((code (φ j + N0)).err2 W2 * Real.log ((code (φ j + N0)).M2 : ℝ) + Real.log 2) / sj =
            (1 - (code (φ j + N0)).err2 W2) * (Real.log ((code (φ j + N0)).M2 : ℝ) / sj) - Real.log 2 * (1 / sj) := by
          field_simp [hsj_pos.ne']; ring
        nlinarith [h1, h2, hrew, herrj]
      linarith [le_of_tendsto_of_tendsto hlimLHS hlimB2 hev]
  · -- Achievability `Rdet ⊆ Cdet` via `[]` as strict witness (`k > 0`)!
    rintro ⟨L1, L2⟩ ⟨hL1_nn, hL2_nn, π, hG, hC, hE, hL1, hL2⟩
    have hdom := strict_witness_achievable W1 W2 WZ x0 hstand hD21 hδ hk.le π [] hG hC hE
      (by simp [GForm, bVec]) (by simp [CFunc, BFunc]; exact hk) (by simp [EFunc, AFunc, BFunc, bVec]; exact hk)
    exact Cdet_downwardClosed W1 W2 WZ x0 δ k hdom hL1_nn hL2_nn hL1 hL2

end Theorem6Complementary

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
