/-
  CovertBroadcastSquareRootRegionSupport/HybridConverse.lean
  ----------------------------------------------------------
  Theorem 1 of the covert broadcast channel paper:
    - KL chain rule and conditioning-increases-divergence for finite joint distributions.
    - Hybrid channel telescoping identity and inequality (eq. (14)):
        F_2 - F_j = ∑_i E[D_2(p_i^{(j)}) - D_j(p_i^{(j)})],
        F_2 ≤ ∑_i E[D_2(p_i^{(j)})].
    - Empirical profile construction from posterior distributions p_i^{(Z)}.
    - Universal weak-user converse (eq. (15)):
        every (L_1, L_2) ∈ C_stoch(k) admits a finite profile π with
        |π| ≤ |X| + 1, G(b(π)) ≤ 2, L_2 ≤ B_2(π), B_2(π) + k ≥ C(π).
-/
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.BudgetAndFano

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section KLChainRule

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Conditional distribution of `B` given `A = a` under `P : ProbDist (A × B)`,
    defaulting to a fallback `Q0 : ProbDist B` when `P.fst.pmf a = 0`. -/
noncomputable def condDist (P : ProbDist (A × B)) (Q0 : ProbDist B) (a : A) : ProbDist B :=
  if h : 0 < P.fst.pmf a then
    { pmf := fun b => P.pmf (a, b) / P.fst.pmf a
      nonneg := fun b => div_nonneg (P.nonneg (a, b)) h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else Q0

lemma condDist_mul_fst (P : ProbDist (A × B)) (Q0 : ProbDist B) (a : A) (b : B) :
    P.fst.pmf a * (condDist P Q0 a).pmf b = P.pmf (a, b) := by
  unfold condDist
  split_ifs with h
  · exact mul_div_cancel₀ _ h.ne'
  · have h0 : P.fst.pmf a = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg a)
    have hp0 : P.pmf (a, b) = 0 := by
      have hle : P.pmf (a, b) ≤ ∑ b' : B, P.pmf (a, b') :=
        Finset.single_le_sum (fun b' _ => P.nonneg (a, b')) (Finset.mem_univ b)
      exact le_antisymm (hle.trans (by simpa [ProbDist.fst] using h0.le)) (P.nonneg (a, b))
    rw [h0, zero_mul, hp0]

lemma absCont_prod_fst {P : ProbDist (A × B)} {QA : ProbDist A} {QB : ProbDist B}
    (hac : AbsCont P (QA.prod QB)) : AbsCont P.fst QA := by
  intro a ha
  simp only [ProbDist.fst]
  apply Finset.sum_eq_zero; intro b _
  apply hac (a, b)
  simp [ProbDist.prod, ha]

lemma absCont_condDist {P : ProbDist (A × B)} {QA : ProbDist A} {QB : ProbDist B}
    (hac : AbsCont P (QA.prod QB)) {a : A} (ha : 0 < P.fst.pmf a) :
    AbsCont (condDist P QB a) QB := by
  intro b hb
  unfold condDist
  rw [dif_pos ha]
  simp only
  have hp0 : P.pmf (a, b) = 0 := by
    apply hac (a, b)
    simp [ProbDist.prod, hb]
  rw [hp0, zero_div]

/-- Chain rule for KL divergence against a product reference `QA × QB`. -/
theorem klNats_prod_chain (P : ProbDist (A × B)) (QA : ProbDist A) (QB : ProbDist B)
    (hac : AbsCont P (QA.prod QB)) :
    klNats P (QA.prod QB) =
      klNats P.fst QA + ∑ a : A, P.fst.pmf a * klNats (condDist P QB a) QB := by
  have hacA := absCont_prod_fst hac
  rw [klNats_eq_sum, klNats_eq_sum]
  simp_rw [klNats_eq_sum]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P.fst.pmf a ≤ 0
  · have ha0 : P.fst.pmf a = 0 := le_antisymm ha (P.fst.nonneg a)
    have hLHS0 : (∑ b : B, if P.pmf (a, b) ≤ 0 then 0
        else P.pmf (a, b) * Real.log (P.pmf (a, b) / (QA.prod QB).pmf (a, b))) = 0 := by
      apply Finset.sum_eq_zero; intro b _
      have hp0 : P.pmf (a, b) ≤ 0 := by
        have hle : P.pmf (a, b) ≤ P.fst.pmf a :=
          Finset.single_le_sum (fun b' _ => P.nonneg (a, b')) (Finset.mem_univ b)
        linarith
      simp [hp0]
    rw [hLHS0, if_pos ha, ha0, zero_mul, add_zero]
  · push Not at ha
    rw [if_neg (not_le.mpr ha)]
    have hqa_pos : 0 < QA.pmf a := by
      by_contra h
      push Not at h
      have h0 : QA.pmf a = 0 := le_antisymm h (QA.nonneg a)
      linarith [hacA a h0]
    have hfst_sum : P.fst.pmf a * Real.log (P.fst.pmf a / QA.pmf a) =
        ∑ b : B, P.pmf (a, b) * Real.log (P.fst.pmf a / QA.pmf a) := by
      rw [← Finset.sum_mul]; rfl
    rw [hfst_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hpb : P.pmf (a, b) ≤ 0
    · have hpb0 : P.pmf (a, b) = 0 := le_antisymm hpb (P.nonneg (a, b))
      have hcb0 : (condDist P QB a).pmf b ≤ 0 := by
        unfold condDist; rw [dif_pos ha]; simp [hpb0]
      simp [hpb, hpb0, hcb0]
    · push Not at hpb
      have hcb_pos : 0 < (condDist P QB a).pmf b := by
        unfold condDist; rw [dif_pos ha]; exact div_pos hpb ha
      have hqb_pos : 0 < QB.pmf b := by
        by_contra h
        push Not at h
        have h0 : QB.pmf b = 0 := le_antisymm h (QB.nonneg b)
        have := hac (a, b) (by simp [ProbDist.prod, h0])
        linarith
      rw [if_neg (not_le.mpr hpb), if_neg (not_le.mpr hcb_pos)]
      have hprod_eq : P.fst.pmf a * (condDist P QB a).pmf b = P.pmf (a, b) :=
        condDist_mul_fst P QB a b
      have hdiv_eq : P.pmf (a, b) / (QA.prod QB).pmf (a, b) =
          (P.fst.pmf a / QA.pmf a) * ((condDist P QB a).pmf b / QB.pmf b) := by
        simp only [ProbDist.prod]
        rw [← hprod_eq]
        field_simp [hqa_pos.ne', hqb_pos.ne']
      rw [hdiv_eq, Real.log_mul (div_pos ha hqa_pos).ne' (div_pos hcb_pos hqb_pos).ne']
      rw [mul_add, ← mul_assoc, hprod_eq]

/-- Conditioning increases KL divergence: for any joint `P : ProbDist (A × B)` and reference `QB`,
    `D(P_B ‖ Q_B) ≤ ∑_a P_A(a) D(P_{B|A=a} ‖ Q_B)`. -/
theorem klNats_snd_le_cond (P : ProbDist (A × B)) (QB : ProbDist B)
    (hac : AbsCont P.snd QB) :
    klNats P.snd QB ≤ ∑ a : A, P.fst.pmf a * klNats (condDist P QB a) QB := by
  have hac_prod : AbsCont P (P.fst.prod QB) := by
    intro ab hab
    simp only [ProbDist.prod] at hab
    rcases mul_eq_zero.mp hab with ha0 | hb0
    · have hle : P.pmf ab ≤ P.fst.pmf ab.1 :=
        Finset.single_le_sum (fun b' _ => P.nonneg (ab.1, b')) (Finset.mem_univ ab.2)
      exact le_antisymm (hle.trans ha0.le) (P.nonneg ab)
    · have hle : P.pmf ab ≤ P.snd.pmf ab.2 :=
        Finset.single_le_sum (fun a' _ => P.nonneg (a', ab.2)) (Finset.mem_univ ab.1)
      exact le_antisymm (hle.trans (hac ab.2 hb0).le) (P.nonneg ab)
  have h1 := klNats_prod_chain P P.fst QB hac_prod
  have h0 : klNats P.fst P.fst = 0 := klNats_self P.fst
  rw [h0, zero_add] at h1
  rw [← h1]
  -- Swap `A × B` to `B × A` and apply the chain rule again!
  let Pswap : ProbDist (B × A) := P.map Prod.swap
  have hswap_pmf : ∀ b a, Pswap.pmf (b, a) = P.pmf (a, b) := by
    intro b a
    classical
    simp only [Pswap, ProbDist.map]
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · rintro ⟨a', b'⟩ _ hne
      have : ¬ (b', a') = (b, a) := by
        intro h; apply hne; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hswap_fst : Pswap.fst = P.snd := by
    apply probDist_ext; intro b
    simp only [ProbDist.fst, ProbDist.snd]
    exact Finset.sum_congr rfl fun a _ => hswap_pmf b a
  have hkl_eq : klNats P (P.fst.prod QB) = klNats Pswap (QB.prod P.fst) := by
    unfold klNats klDivergence
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hswap_pmf]
    simp [ProbDist.prod, mul_comm]
  have hac_swap : AbsCont Pswap (QB.prod P.fst) := by
    intro ba hba
    rw [hswap_pmf]
    apply hac_prod (ba.2, ba.1)
    simp only [ProbDist.prod] at hba ⊢
    linarith
  have h2 := klNats_prod_chain Pswap QB P.fst hac_swap
  rw [hkl_eq, h2, hswap_fst]
  have hnonneg : 0 ≤ ∑ b : B, P.snd.pmf b * klNats (condDist Pswap P.fst b) P.fst := by
    apply Finset.sum_nonneg; intro b _
    by_cases hb : P.snd.pmf b ≤ 0
    · have hb0 : P.snd.pmf b = 0 := le_antisymm hb (P.snd.nonneg b)
      rw [hb0, zero_mul]
    · push Not at hb
      have hb' : 0 < Pswap.fst.pmf b := by rwa [hswap_fst]
      exact mul_nonneg hb.le (klNats_nonneg _ _ (absCont_condDist hac_swap hb'))
  linarith

/-- KL divergence is invariant under bijective relabeling of the alphabet. -/
lemma klNats_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P Q : ProbDist α) :
    klNats (P.map e) (Q.map e) = klNats P Q := by
  have hpmf : ∀ (R : ProbDist α) (b : β), (R.map e).pmf b = R.pmf (e.symm b) := by
    intro R b
    classical
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a _ hne
      have : e a ≠ b := fun h => hne (by rw [← h, e.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold klNats klDivergence
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  rw [hpmf P b, hpmf Q b]

end KLChainRule

/-! ## Hybrid Channel Telescoping (Theorem 1, eq. (14)) -/

section HybridTelescope

variable {X Y1 Y2 Yj : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Yj]

/-- Prefix output vector `Y_2^i = (Y_{2,0}, ..., Y_{2,i-1})`. -/
abbrev PrefixOut (Y2 : Type*) (i : ℕ) := Fin i → Y2

/-- Suffix output vector `Y_{j,i}^n = (Y_{j,i}, ..., Y_{j,n-1})`. -/
abbrev SuffixOut (Yj : Type*) (n i : ℕ) := Fin (n - i) → Yj

/-- Hybrid product DMC `W_2^{⊗ i} ⊗ W_j^{⊗ (n - i)}` on input `x : Fin n → X`,
    for `i ≤ n`. -/
noncomputable def hybridDMC (W2 : DMC X Y2) (Wj : DMC X Yj) {n i : ℕ} (hi : i ≤ n) :
    DMC (Fin n → X) (PrefixOut Y2 i × SuffixOut Yj n i) where
  trans x y :=
    (∏ k : Fin i, W2.trans (x ⟨k.1, Nat.lt_of_lt_of_le k.2 hi⟩) (y.1 k)) *
    (∏ k : Fin (n - i), Wj.trans (x ⟨i + k.1, by omega⟩) (y.2 k))
  nonneg x y := mul_nonneg
    (Finset.prod_nonneg fun k _ => W2.nonneg _ _)
    (Finset.prod_nonneg fun k _ => Wj.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have h1 : (∑ y1 : PrefixOut Y2 i,
        ∏ k : Fin i, W2.trans (x ⟨k.1, Nat.lt_of_lt_of_le k.2 hi⟩) (y1 k)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun k _ => W2.sum_one _
    have h2 : (∑ y2 : SuffixOut Yj n i,
        ∏ k : Fin (n - i), Wj.trans (x ⟨i + k.1, by omega⟩) (y2 k)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun k _ => Wj.sum_one _
    rw [h1, h2, mul_one]

/-- Innocent reference distribution `W_{2,0}^{⊗ i} ⊗ W_{j,0}^{⊗ (n - i)}`. -/
noncomputable def hybridRef (W2 : DMC X Y2) (Wj : DMC X Yj) (x0 : X) (n i : ℕ) :
    ProbDist (PrefixOut Y2 i × SuffixOut Yj n i) :=
  (Bridge.iidDist (dmcRow W2 x0) i).prod (Bridge.iidDist (dmcRow Wj x0) (n - i))

/-- Hybrid conditional divergence `Γ_i := E_T[ D(P_{Y_2^i, Y_{j,i+1}^n | T} ‖ W_{2,0}^{⊗ i} ⊗ W_{j,0}^{⊗ (n-i)}) ]`. -/
noncomputable def hybridGamma {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (x0 : X) {i : ℕ} (hi : i ≤ n) : ℝ :=
  ∑ t : Fin c.M2 × Fin c.KS,
    c.tDist.pmf t * klNats (outDist (hybridDMC W2 Wj hi) (c.condInputGivenT t)) (hybridRef W2 Wj x0 n i)

/-- Context `(Y_2^{i-1}, Y_{j,i+1}^n)` surrounding coordinate `i : Fin n`. -/
abbrev ContextOut (Y2 Yj : Type*) (n : ℕ) (i : Fin n) :=
  PrefixOut Y2 i.1 × SuffixOut Yj n (i.1 + 1)

/-- Context channel `(X^n) → (Y_2^{i-1}, Y_{j,i+1}^n)` dropping coordinate `i`. -/
noncomputable def contextDMC (W2 : DMC X Y2) (Wj : DMC X Yj) {n : ℕ} (i : Fin n) :
    DMC (Fin n → X) (ContextOut Y2 Yj n i) where
  trans x u :=
    (∏ k : Fin i.1, W2.trans (x ⟨k.1, Nat.lt_trans k.2 i.2⟩) (u.1 k)) *
    (∏ k : Fin (n - (i.1 + 1)), Wj.trans (x ⟨i.1 + 1 + k.1, by omega⟩) (u.2 k))
  nonneg x u := mul_nonneg
    (Finset.prod_nonneg fun k _ => W2.nonneg _ _)
    (Finset.prod_nonneg fun k _ => Wj.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have h1 : (∑ y1 : PrefixOut Y2 i.1,
        ∏ k : Fin i.1, W2.trans (x ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1 k)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun k _ => W2.sum_one _
    have h2 : (∑ y2 : SuffixOut Yj n (i.1 + 1),
        ∏ k : Fin (n - (i.1 + 1)), Wj.trans (x ⟨i.1 + 1 + k.1, by omega⟩) (y2 k)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun k _ => Wj.sum_one _
    rw [h1, h2, mul_one]

/-- Innocent reference distribution on the context `(Y_2^{i-1}, Y_{j,i+1}^n)`. -/
noncomputable def contextRef (W2 : DMC X Y2) (Wj : DMC X Yj) (x0 : X) {n : ℕ} (i : Fin n) :
    ProbDist (ContextOut Y2 Yj n i) :=
  (Bridge.iidDist (dmcRow W2 x0) i.1).prod (Bridge.iidDist (dmcRow Wj x0) (n - (i.1 + 1)))

/-- Joint distribution of `(context U_i, X_i)` given `T = t`. -/
noncomputable def contextXiJoint {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (i : Fin n) (t : Fin c.M2 × Fin c.KS) :
    ProbDist (ContextOut Y2 Yj n i × X) :=
  ((contextDMC W2 Wj i).joint (c.condInputGivenT t)).map fun px => (px.2, px.1 i)

/-- Posterior distribution `p_i^{(j)}(t, u) = P_{X_i | T = t, Y_2^{i-1} = u.1, Y_{j,i+1}^n = u.2}`
    (defaulting to `pointMass x0` on zero-probability contexts). -/
noncomputable def hybridPosterior {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (x0 : X) (i : Fin n)
    (t : Fin c.M2 × Fin c.KS) (u : ContextOut Y2 Yj n i) : ProbDist X :=
  condDist (contextXiJoint c W2 Wj i t) (pointMass x0) u

/-- Context probability `P(U_i = u | T = t)`. -/
noncomputable def contextProb {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (i : Fin n)
    (t : Fin c.M2 × Fin c.KS) (u : ContextOut Y2 Yj n i) : ℝ :=
  (contextXiJoint c W2 Wj i t).fst.pmf u

lemma contextProb_eq_outDist {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (i : Fin n)
    (t : Fin c.M2 × Fin c.KS) (u : ContextOut Y2 Yj n i) :
    contextProb c W2 Wj i t u = (outDist (contextDMC W2 Wj i) (c.condInputGivenT t)).pmf u := by
  classical
  simp only [contextProb, ProbDist.fst, contextXiJoint, ProbDist.map, outDist, ProbDist.snd, DMC.joint]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single u]
  · simp [Finset.sum_ite_eq']
  · intro u' _ hu'
    apply Finset.sum_eq_zero; intro a _
    have : ¬ (u', x i) = (u, a) := fun h => hu' (Prod.mk.inj h).1
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal of the posterior `p_i^{(j)}` over `(T, U_i)` recovers the coordinate input marginal `P_{X_i}`. -/
lemma sum_hybridPosterior_eq_inputMarg {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (x0 : X) (i : Fin n) (x : X) :
    (∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Yj n i,
      c.tDist.pmf t * contextProb c W2 Wj i t u * (hybridPosterior c W2 Wj x0 i t u).pmf x) =
      (c.inputDist.map fun w => w i).pmf x := by
  classical
  have h1 : ∀ t, (∑ u : ContextOut Y2 Yj n i,
      contextProb c W2 Wj i t u * (hybridPosterior c W2 Wj x0 i t u).pmf x) =
      ((c.condInputGivenT t).map fun w => w i).pmf x := by
    intro t
    have hmul : ∀ u, contextProb c W2 Wj i t u * (hybridPosterior c W2 Wj x0 i t u).pmf x =
        (contextXiJoint c W2 Wj i t).pmf (u, x) :=
      fun u => condDist_mul_fst _ _ u x
    simp_rw [hmul, contextXiJoint, ProbDist.map, DMC.joint]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwi : w i = x
    · simp only [hwi, ↓reduceIte]
      have hinner : (∑ u' : ContextOut Y2 Yj n i, ∑ u : ContextOut Y2 Yj n i,
          if (u', x) = (u, x) then (c.condInputGivenT t).pmf w * (contextDMC W2 Wj i).trans w u' else 0) =
          ∑ u' : ContextOut Y2 Yj n i, (c.condInputGivenT t).pmf w * (contextDMC W2 Wj i).trans w u' := by
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_eq_single u']
        · simp
        · intro u _ hu; simp [hu.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, ← Finset.mul_sum, (contextDMC W2 Wj i).sum_one, mul_one]
    · simp only [hwi, ↓reduceIte]
      apply Finset.sum_eq_zero; intro u' _
      apply Finset.sum_eq_zero; intro u _
      have : ¬ (u', w i) = (u, x) := fun h => hwi (Prod.mk.inj h).2
      simp [this]
  have h2 : (∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Yj n i,
      c.tDist.pmf t * contextProb c W2 Wj i t u * (hybridPosterior c W2 Wj x0 i t u).pmf x) =
      ∑ t : Fin c.M2 × Fin c.KS, c.tDist.pmf t * ((c.condInputGivenT t).map fun w => w i).pmf x := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, h1 t]
  rw [h2]
  -- Mix `c.condInputGivenT t` over `tDist` to get `c.inputDist`.
  have hmix : ∀ w : Fin n → X,
      (∑ t : Fin c.M2 × Fin c.KS, c.tDist.pmf t * (c.condInputGivenT t).pmf w) = c.inputDist.pmf w := by
    intro w
    simp only [StochBCCode.tDist, StochBCCode.condInputGivenT, StochBCCode.inputDist,
      outDist_pmf, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hM1 : (Fintype.card (Fin c.M1) : ℝ) = (c.M1 : ℝ) := by simp
    have hM2 : (Fintype.card (Fin c.M2) : ℝ) = (c.M2 : ℝ) := by simp
    simp only [hM1, hM2]
    calc (∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
            1 / (c.M2 : ℝ) * c.keyDist.pmf s * (1 / (c.M1 : ℝ) * ∑ m1 : Fin c.M1, c.enc.trans (m1, m2, s) w))
        = ∑ m2 : Fin c.M2, ∑ s : Fin c.KS, ∑ m1 : Fin c.M1,
            (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) w := by
          refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m1 _ => by ring
      _ = ∑ m2 : Fin c.M2, ∑ m1 : Fin c.M1, ∑ s : Fin c.KS,
            (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) w :=
          Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
      _ = ∑ m1 : Fin c.M1, ∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
            (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) w :=
          Finset.sum_comm
      _ = ∑ m1 : Fin c.M1, ∑ a : Fin c.M2 × Fin c.KS,
            (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf a.2)) * c.enc.trans (m1, a) w :=
          Finset.sum_congr rfl fun m1 _ =>
            (Fintype.sum_prod_type (fun a : Fin c.M2 × Fin c.KS =>
              (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf a.2)) * c.enc.trans (m1, a) w)).symm
  simp only [ProbDist.map]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hwi : w i = x
  · simp only [hwi, ↓reduceIte, hmix w]
  · simp only [hwi, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Equivalence splitting `PrefixOut Y2 (i + 1) × SuffixOut Yj n (i + 1)` into `ContextOut i × Y2`. -/
def splitPrefixEquiv {n : ℕ} (i : Fin n) :
    (PrefixOut Y2 (i.1 + 1) × SuffixOut Yj n (i.1 + 1)) ≃ (ContextOut Y2 Yj n i × Y2) where
  toFun p := ((fun k => p.1 ⟨k.1, Nat.lt_succ_of_lt k.2⟩, p.2), p.1 ⟨i.1, Nat.lt_succ_self i.1⟩)
  invFun q := (fun k => if hk : k.1 < i.1 then q.1.1 ⟨k.1, hk⟩ else q.2, q.1.2)
  left_inv p := by
    ext k
    · dsimp only
      split_ifs with hk
      · rfl
      · have hki : k = ⟨i.1, Nat.lt_succ_self i.1⟩ :=
          Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hk) k.2)
        rw [hki]
    · rfl
  right_inv q := by
    ext k
    · simp [k.2]
    · rfl
    · simp

/-- Equivalence splitting `PrefixOut Y2 i × SuffixOut Yj n i` into `ContextOut i × Yj`. -/
def splitSuffixEquiv {n : ℕ} (i : Fin n) :
    (PrefixOut Y2 i.1 × SuffixOut Yj n i.1) ≃ (ContextOut Y2 Yj n i × Yj) where
  toFun p := ((p.1, fun k => p.2 ⟨k.1 + 1, by omega⟩), p.2 ⟨0, by omega⟩)
  invFun q := (q.1.1, fun k => if hk : k.1 = 0 then q.2 else q.1.2 ⟨k.1 - 1, by omega⟩)
  left_inv p := by
    ext k
    · rfl
    · dsimp only
      split_ifs with hk
      · have : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [this]
      · exact congrArg p.2 (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)))
  right_inv q := by
    rcases q with ⟨⟨q1, q2⟩, yj⟩
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext k; simp
    · simp

/-- Single-step telescoping identity:
    `Γ_{i+1} - Γ_i = ∑_{t, u} P(t, u) * (D_2(p_i^{(j)}(t, u)) - D_j(p_i^{(j)}(t, u)))`. -/
lemma hybridGamma_step {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (x0 : X)
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hacj : ∀ x, AbsCont (dmcRow Wj x) (dmcRow Wj x0))
    (i : Fin n) :
    hybridGamma c W2 Wj x0 (Nat.succ_le_of_lt i.2) - hybridGamma c W2 Wj x0 i.2.le =
      ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Yj n i,
        c.tDist.pmf t * contextProb c W2 Wj i t u *
          (divFunc W2 x0 (hybridPosterior c W2 Wj x0 i t u) -
           divFunc Wj x0 (hybridPosterior c W2 Wj x0 i t u)) := by
  unfold hybridGamma
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_sub]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  -- Map `outDist (hybridDMC ...) (condInputGivenT t)` through `splitPrefixEquiv` and `splitSuffixEquiv`.
  let P2 : ProbDist (ContextOut Y2 Yj n i × Y2) :=
    (outDist (hybridDMC W2 Wj (Nat.succ_le_of_lt i.2)) (c.condInputGivenT t)).map (splitPrefixEquiv i)
  let Pj : ProbDist (ContextOut Y2 Yj n i × Yj) :=
    (outDist (hybridDMC W2 Wj i.2.le) (c.condInputGivenT t)).map (splitSuffixEquiv i)
  -- Identify the mapped reference distributions
  have hRef2 : (hybridRef W2 Wj x0 n (i.1 + 1)).map (splitPrefixEquiv i) =
      (contextRef W2 Wj x0 i).prod (dmcRow W2 x0) := by
    apply probDist_ext; rintro ⟨⟨u1, u2⟩, y2⟩
    classical
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single ((splitPrefixEquiv i).symm ((u1, u2), y2))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, hybridRef, contextRef, ProbDist.prod, Bridge.iidDist]
      simp only [splitPrefixEquiv, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      ring
    · intro a _ hne
      have : splitPrefixEquiv i a ≠ ((u1, u2), y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRefj : (hybridRef W2 Wj x0 n i.1).map (splitSuffixEquiv i) =
      (contextRef W2 Wj x0 i).prod (dmcRow Wj x0) := by
    apply probDist_ext; rintro ⟨⟨u1, u2⟩, yj⟩
    classical
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single ((splitSuffixEquiv i).symm ((u1, u2), yj))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, hybridRef, contextRef, ProbDist.prod, Bridge.iidDist]
      simp only [splitSuffixEquiv, Equiv.coe_fn_symm_mk]
      have hsucc : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
      have hprod' : (∏ k : Fin (n - i.1),
          (dmcRow Wj x0).pmf (if hk : k.1 = 0 then yj else u2 ⟨k.1 - 1, by omega⟩)) =
          (dmcRow Wj x0).pmf yj * ∏ k : Fin (n - (i.1 + 1)), (dmcRow Wj x0).pmf (u2 k) := by
        let e : Fin (n - i.1) ≃ Fin ((n - (i.1 + 1)) + 1) := finCongr hsucc
        rw [Fintype.prod_equiv e _
          (fun k => (dmcRow Wj x0).pmf (if hk : k.1 = 0 then yj else u2 ⟨k.1 - 1, by omega⟩))
          (fun k => by simp [e])]
        rw [Fin.prod_univ_succ]
        simp
      rw [hprod']
      ring
    · intro a _ hne
      have : splitSuffixEquiv i a ≠ ((u1, u2), yj) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Identify `P2.pmf (u, y2)` and `Pj.pmf (u, yj)` via the Markov chain `(t, u) -> X_i -> (Y_{2,i}, Y_{j,i})`
  have hP2_pmf : ∀ u y2, P2.pmf (u, y2) =
      ∑ x : X, (contextXiJoint c W2 Wj i t).pmf (u, x) * W2.trans x y2 := by
    intro ⟨u1, u2⟩ y2
    classical
    simp only [P2, ProbDist.map]
    rw [Finset.sum_eq_single ((splitPrefixEquiv i).symm ((u1, u2), y2))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      simp only [outDist_pmf, hybridDMC, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
      have hLHS : (∑ w : Fin n → X, (c.condInputGivenT t).pmf w *
          ((∏ k : Fin (i.1 + 1), W2.trans (w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩)
              (if hk : k.1 < i.1 then u1 ⟨k.1, hk⟩ else y2)) *
           ∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k))) =
          ∑ w : Fin n → X, (c.condInputGivenT t).pmf w * (contextDMC W2 Wj i).trans w (u1, u2) * W2.trans (w i) y2 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.coe_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, contextDMC]
        have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (Nat.succ_le_of_lt i.2)⟩ : Fin n) = i := rfl
        rw [hi_eq]
        ring
      rw [hLHS]
      -- Match RHS
      symm
      simp only [contextXiJoint, ProbDist.map, DMC.joint]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single u1]
      · rw [Finset.sum_eq_single u2]
        · rw [Finset.sum_eq_single (w i)]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u2' _ hu2'
          apply Finset.sum_eq_zero; intro x _
          have : ¬ ((u1, u2'), w i) = ((u1, u2), x) := fun h => hu2' (Prod.mk.inj (Prod.mk.inj h).1).2
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u1' _ hu1'
        apply Finset.sum_eq_zero; intro u2' _
        apply Finset.sum_eq_zero; intro x _
        have : ¬ ((u1', u2'), w i) = ((u1, u2), x) := fun h => hu1' (Prod.mk.inj (Prod.mk.inj h).1).1
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hne
      have : splitPrefixEquiv i a ≠ ((u1, u2), y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPj_pmf : ∀ u yj, Pj.pmf (u, yj) =
      ∑ x : X, (contextXiJoint c W2 Wj i t).pmf (u, x) * Wj.trans x yj := by
    intro ⟨u1, u2⟩ yj
    classical
    simp only [Pj, ProbDist.map]
    rw [Finset.sum_eq_single ((splitSuffixEquiv i).symm ((u1, u2), yj))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      simp only [outDist_pmf, hybridDMC, splitSuffixEquiv, Equiv.coe_fn_symm_mk]
      have hsucc : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
      have hLHS : (∑ w : Fin n → X, (c.condInputGivenT t).pmf w *
          ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_of_lt_of_le k.2 i.2.le⟩) (u1 k)) *
           ∏ k : Fin (n - i.1), Wj.trans (w ⟨i.1 + k.1, by omega⟩)
              (if hk : k.1 = 0 then yj else u2 ⟨k.1 - 1, by omega⟩))) =
          ∑ w : Fin n → X, (c.condInputGivenT t).pmf w * (contextDMC W2 Wj i).trans w (u1, u2) * Wj.trans (w i) yj := by
        refine Finset.sum_congr rfl fun w _ => ?_
        let e : Fin (n - i.1) ≃ Fin ((n - (i.1 + 1)) + 1) := finCongr hsucc
        have hprod : (∏ k : Fin (n - i.1), Wj.trans (w ⟨i.1 + k.1, by omega⟩)
              (if hk : k.1 = 0 then yj else u2 ⟨k.1 - 1, by omega⟩)) =
            Wj.trans (w i) yj * ∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k) := by
          rw [Fintype.prod_equiv e _
            (fun k => Wj.trans (w ⟨i.1 + k.1, by omega⟩) (if hk : k.1 = 0 then yj else u2 ⟨k.1 - 1, by omega⟩))
            (fun k => by simp [e])]
          rw [Fin.prod_univ_succ]
          simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          congr 2; exact Fin.ext (by dsimp only; omega)
        rw [hprod]
        simp only [contextDMC]
        ring
      rw [hLHS]
      symm
      simp only [contextXiJoint, ProbDist.map, DMC.joint]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single u1]
      · rw [Finset.sum_eq_single u2]
        · rw [Finset.sum_eq_single (w i)]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u2' _ hu2'
          apply Finset.sum_eq_zero; intro x _
          have : ¬ ((u1, u2'), w i) = ((u1, u2), x) := fun h => hu2' (Prod.mk.inj (Prod.mk.inj h).1).2
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u1' _ hu1'
        apply Finset.sum_eq_zero; intro u2' _
        apply Finset.sum_eq_zero; intro x _
        have : ¬ ((u1', u2'), w i) = ((u1, u2), x) := fun h => hu1' (Prod.mk.inj (Prod.mk.inj h).1).1
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hne
      have : splitSuffixEquiv i a ≠ ((u1, u2), yj) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Both `P2.fst` and `Pj.fst` equal `(contextXiJoint c W2 Wj i t).fst`
  have hP2_fst : P2.fst = (contextXiJoint c W2 Wj i t).fst := by
    apply probDist_ext; intro u
    simp only [ProbDist.fst, hP2_pmf]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, W2.sum_one, mul_one]
  have hPj_fst : Pj.fst = (contextXiJoint c W2 Wj i t).fst := by
    apply probDist_ext; intro u
    simp only [ProbDist.fst, hPj_pmf]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Wj.sum_one, mul_one]
  -- Absolute continuity for `P2` and `Pj`
  have hac_ctx : AbsCont (contextXiJoint c W2 Wj i t).fst (contextRef W2 Wj x0 i) := by
    intro ⟨u1, u2⟩ hu
    change contextProb c W2 Wj i t (u1, u2) = 0
    rw [contextProb_eq_outDist]
    simp only [outDist_pmf, contextDMC]
    apply Finset.sum_eq_zero; intro w _
    simp only [contextRef, ProbDist.prod, Bridge.iidDist] at hu
    rcases mul_eq_zero.mp hu with h1 | h2
    · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h1
      have h0 : W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (u1 k) = 0 := hac2 _ _ hk
      have hp0 : (∏ k' : Fin i.1, W2.trans (w ⟨k'.1, Nat.lt_trans k'.2 i.2⟩) (u1 k')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      rw [hp0, zero_mul, mul_zero]
    · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h2
      have h0 : Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k) = 0 := hacj _ _ hk
      have hp0 : (∏ k' : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k'.1, by omega⟩) (u2 k')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      rw [hp0, mul_zero, mul_zero]
  have hac_P2 : AbsCont P2 ((contextRef W2 Wj x0 i).prod (dmcRow W2 x0)) := by
    rintro ⟨u, y2⟩ h0
    rw [hP2_pmf]
    simp only [ProbDist.prod] at h0
    rcases mul_eq_zero.mp h0 with hu | hy
    · have hctx0 := hac_ctx u hu
      apply Finset.sum_eq_zero; intro x _
      have hle : (contextXiJoint c W2 Wj i t).pmf (u, x) ≤ (contextXiJoint c W2 Wj i t).fst.pmf u :=
        Finset.single_le_sum (fun x' _ => (contextXiJoint c W2 Wj i t).nonneg (u, x')) (Finset.mem_univ x)
      have hx0 : (contextXiJoint c W2 Wj i t).pmf (u, x) = 0 :=
        le_antisymm (hle.trans hctx0.le) ((contextXiJoint c W2 Wj i t).nonneg _)
      rw [hx0, zero_mul]
    · apply Finset.sum_eq_zero; intro x _
      rw [show W2.trans x y2 = 0 from hac2 x y2 hy, mul_zero]
  have hac_Pj : AbsCont Pj ((contextRef W2 Wj x0 i).prod (dmcRow Wj x0)) := by
    rintro ⟨u, yj⟩ h0
    rw [hPj_pmf]
    simp only [ProbDist.prod] at h0
    rcases mul_eq_zero.mp h0 with hu | hy
    · have hctx0 := hac_ctx u hu
      apply Finset.sum_eq_zero; intro x _
      have hle : (contextXiJoint c W2 Wj i t).pmf (u, x) ≤ (contextXiJoint c W2 Wj i t).fst.pmf u :=
        Finset.single_le_sum (fun x' _ => (contextXiJoint c W2 Wj i t).nonneg (u, x')) (Finset.mem_univ x)
      have hx0 : (contextXiJoint c W2 Wj i t).pmf (u, x) = 0 :=
        le_antisymm (hle.trans hctx0.le) ((contextXiJoint c W2 Wj i t).nonneg _)
      rw [hx0, zero_mul]
    · apply Finset.sum_eq_zero; intro x _
      rw [show Wj.trans x yj = 0 from hacj x yj hy, mul_zero]
  -- Apply KL invariance + chain rule to both terms
  rw [← klNats_map_equiv (splitPrefixEquiv i), hRef2, ← klNats_map_equiv (splitSuffixEquiv i), hRefj]
  change klNats P2 ((contextRef W2 Wj x0 i).prod (dmcRow W2 x0)) -
         klNats Pj ((contextRef W2 Wj x0 i).prod (dmcRow Wj x0)) = _
  rw [klNats_prod_chain P2 _ _ hac_P2, klNats_prod_chain Pj _ _ hac_Pj, hP2_fst, hPj_fst]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (contextXiJoint c W2 Wj i t).fst.pmf u * klNats (condDist P2 (dmcRow W2 x0) u) (dmcRow W2 x0) -
         (contextXiJoint c W2 Wj i t).fst.pmf u * klNats (condDist Pj (dmcRow Wj x0) u) (dmcRow Wj x0) =
         contextProb c W2 Wj i t u *
           (divFunc W2 x0 (hybridPosterior c W2 Wj x0 i t u) - divFunc Wj x0 (hybridPosterior c W2 Wj x0 i t u))
  by_cases hu : 0 < contextProb c W2 Wj i t u
  · have hu2 : 0 < P2.fst.pmf u := by rwa [hP2_fst]
    have huj : 0 < Pj.fst.pmf u := by rwa [hPj_fst]
    have hcond2 : condDist P2 (dmcRow W2 x0) u = outDist W2 (hybridPosterior c W2 Wj x0 i t u) := by
      apply probDist_ext; intro y2
      have hu' : 0 < (contextXiJoint c W2 Wj i t).fst.pmf u := hu
      dsimp only [condDist, hybridPosterior]
      rw [dite_eq_left_of_eq_true (eq_true hu2), dite_eq_left_of_eq_true (eq_true hu')]
      simp only [outDist_pmf, hP2_pmf, hP2_fst, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hcondj : condDist Pj (dmcRow Wj x0) u = outDist Wj (hybridPosterior c W2 Wj x0 i t u) := by
      apply probDist_ext; intro yj
      have hu' : 0 < (contextXiJoint c W2 Wj i t).fst.pmf u := hu
      dsimp only [condDist, hybridPosterior]
      rw [dite_eq_left_of_eq_true (eq_true huj), dite_eq_left_of_eq_true (eq_true hu')]
      simp only [outDist_pmf, hPj_pmf, hPj_fst, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hcond2, hcondj]
    simp only [divFunc, contextProb]; ring
  · have hu0 : contextProb c W2 Wj i t u = 0 :=
      le_antisymm (not_lt.mp hu) ((contextXiJoint c W2 Wj i t).fst.nonneg u)
    change contextProb c W2 Wj i t u * _ - contextProb c W2 Wj i t u * _ = _
    rw [hu0]; ring

/-- **Theorem 1, Part 1 (Hybrid Telescoping Identity & Inequality, eq. (14)):**
    For any `n`-block stochastic code `c` and auxiliary channel `W_j`,
    (a) `F_2 - F_j = ∑_i E[D_2(p_i^{(j)}) - D_j(p_i^{(j)})]`,
    (b) `F_2 ≤ ∑_i E[D_2(p_i^{(j)})]`. -/
theorem theorem1_hybrid_telescope {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (Wj : DMC X Yj) (x0 : X)
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hacj : ∀ x, AbsCont (dmcRow Wj x) (dmcRow Wj x0)) :
    (c.condDivF W2 x0 - c.condDivF Wj x0 =
      ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Yj n i,
        c.tDist.pmf t * contextProb c W2 Wj i t u *
          (divFunc W2 x0 (hybridPosterior c W2 Wj x0 i t u) -
           divFunc Wj x0 (hybridPosterior c W2 Wj x0 i t u))) ∧
    (c.condDivF W2 x0 ≤
      ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Yj n i,
        c.tDist.pmf t * contextProb c W2 Wj i t u *
          divFunc W2 x0 (hybridPosterior c W2 Wj x0 i t u)) := by
  -- Boundary values `Γ_n = F_2` and `Γ_0 = F_j`
  have hGamma_n : hybridGamma c W2 Wj x0 le_rfl = c.condDivF W2 x0 := by
    unfold hybridGamma StochBCCode.condDivF StochBCCode.condOutGivenT
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    let e : (PrefixOut Y2 n × SuffixOut Yj n n) ≃ (Fin n → Y2) :=
      { toFun := Prod.fst
        invFun := fun y => (y, fun k => absurd k.2 (by omega))
        left_inv := fun ⟨y1, y2⟩ => Prod.ext rfl (funext fun k => absurd k.2 (by omega))
        right_inv := fun _ => rfl }
    rw [← klNats_map_equiv e]
    congr 1
    · apply probDist_ext; intro y
      classical
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e.symm y)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, outDist_pmf, hybridDMC, DMC.power, e]
        refine Finset.sum_congr rfl fun w _ => ?_
        trans ((c.condInputGivenT t).pmf w * ((∏ k : Fin n, W2.trans (w k) (y k)) * 1))
        · congr 2; exact Finset.prod_eq_one fun k _ => absurd k.2 (by omega)
        · rw [mul_one]
      · intro a _ hne
        have : e a ≠ y := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply probDist_ext; intro y
      classical
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e.symm y)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, hybridRef, ProbDist.prod, Bridge.iidDist, e]
        trans ((∏ k : Fin n, (dmcRow W2 x0).pmf (y k)) * 1)
        · congr 1; exact Finset.prod_eq_one fun k _ => absurd k.2 (by omega)
        · rw [mul_one]
      · intro a _ hne
        have : e a ≠ y := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hGamma_0 : hybridGamma c W2 Wj x0 (Nat.zero_le n) = c.condDivF Wj x0 := by
    unfold hybridGamma StochBCCode.condDivF StochBCCode.condOutGivenT
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    let e : (PrefixOut Y2 0 × SuffixOut Yj n 0) ≃ (Fin n → Yj) :=
      { toFun := fun p k => p.2 ⟨k.1, by omega⟩
        invFun := fun y => (fun k => absurd k.2 (by omega), fun k => y ⟨k.1, by omega⟩)
        left_inv := fun ⟨y1, y2⟩ => Prod.ext (funext fun k => absurd k.2 (by omega)) rfl
        right_inv := fun _ => rfl }
    rw [← klNats_map_equiv e]
    congr 1
    · apply probDist_ext; intro y
      classical
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e.symm y)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, outDist_pmf, hybridDMC, DMC.power, e]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.prod_eq_one (fun k _ => absurd k.2 (by omega)), one_mul]
        congr 1
        refine Fintype.prod_equiv (finCongr (Nat.sub_zero n)) _ _ fun k => ?_
        simp
      · intro a _ hne
        have : e a ≠ y := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply probDist_ext; intro y
      classical
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e.symm y)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, hybridRef, ProbDist.prod, Bridge.iidDist, e]
        rw [Finset.prod_eq_one (fun k _ => absurd k.2 (by omega)), one_mul]
        refine Fintype.prod_equiv (finCongr (Nat.sub_zero n)) _ _ fun k => ?_
        simp
      · intro a _ hne
        have : e a ≠ y := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · -- Part (a): telescope `Γ_n - Γ_0 = ∑_{i=0}^{n-1} (Γ_{i+1} - Γ_i)`
    rw [← hGamma_n, ← hGamma_0]
    have htelescope : ∀ (m : ℕ) (hm : m ≤ n),
        hybridGamma c W2 Wj x0 hm - hybridGamma c W2 Wj x0 (Nat.zero_le n) =
          ∑ i : Fin m, (hybridGamma c W2 Wj x0 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le i.2 hm)) -
                        hybridGamma c W2 Wj x0 (Nat.le_of_lt (Nat.lt_of_lt_of_le i.2 hm))) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc, ← ih (Nat.le_of_succ_le hm)]
        ring
    rw [htelescope n le_rfl]
    refine Finset.sum_congr rfl fun i _ => hybridGamma_step c W2 Wj x0 hac2 hacj i
  · -- Part (b): forward chain rule on `F_2` + conditioning-increases-divergence
    rw [← hGamma_n]
    -- Define prefix divergence `Δ_m := E_T[ D(P_{Y_2^m | T} ‖ W_{2,0}^{⊗ m}) ]`
    let prefDMC (m : ℕ) (hm : m ≤ n) : DMC (Fin n → X) (PrefixOut Y2 m) :=
      { trans := fun w y => ∏ k : Fin m, W2.trans (w ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩) (y k)
        nonneg := fun w y => Finset.prod_nonneg fun k _ => W2.nonneg _ _
        sum_one := fun w => by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun k _ => W2.sum_one _ }
    let Δ (m : ℕ) (hm : m ≤ n) : ℝ :=
      ∑ t : Fin c.M2 × Fin c.KS,
        c.tDist.pmf t * klNats (outDist (prefDMC m hm) (c.condInputGivenT t)) (Bridge.iidDist (dmcRow W2 x0) m)
    have hΔ_n : Δ n le_rfl = hybridGamma c W2 Wj x0 le_rfl := by
      -- Both equal `c.condDivF W2 x0`
      rw [hGamma_n]
      unfold StochBCCode.condDivF StochBCCode.condOutGivenT
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
    have hΔ_0 : Δ 0 (Nat.zero_le n) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      have heq : outDist (prefDMC 0 (Nat.zero_le n)) (c.condInputGivenT t) = Bridge.iidDist (dmcRow W2 x0) 0 := by
        apply probDist_ext; intro y
        simp only [outDist_pmf, prefDMC, Bridge.iidDist, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
          ProbDist.sum_one]
      rw [heq, klNats_self, mul_zero]
    rw [← hΔ_n]
    have htel : ∀ (m : ℕ) (hm : m ≤ n),
        Δ m hm = ∑ i : Fin m, (Δ (i.1 + 1) (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le i.2 hm)) -
                               Δ i.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le i.2 hm))) := by
      intro m
      induction m with
      | zero => intro _; simp [hΔ_0]
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.coe_castSucc, Fin.val_last]
        rw [← ih (Nat.le_of_succ_le hm)]
        ring
    rw [htel n le_rfl]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [Δ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_sub]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (c.tDist.nonneg t)
    -- Step `i`: `D(P_{Y_2^{i+1} | t} ‖ W_{2,0}^{⊗ i+1}) - D(P_{Y_2^i | t} ‖ W_{2,0}^{⊗ i})`
    -- = `E_{Y_2^i | t}[ D(P_{Y_{2,i} | t, Y_2^i} ‖ W_{2,0}) ] ≤ E_{Y_2^i, Y_{j,i+1}^n | t}[ D(P_{Y_{2,i} | t, U_i} ‖ W_{2,0}) ]`.
    let ePref : PrefixOut Y2 (i.1 + 1) ≃ (PrefixOut Y2 i.1 × Y2) :=
      { toFun := fun y => (fun k => y ⟨k.1, Nat.lt_succ_of_lt k.2⟩, y ⟨i.1, Nat.lt_succ_self i.1⟩)
        invFun := fun p k => if hk : k.1 < i.1 then p.1 ⟨k.1, hk⟩ else p.2
        left_inv := fun y => by
          ext k; dsimp only; split_ifs with hk
          · rfl
          · have : k = ⟨i.1, Nat.lt_succ_self i.1⟩ :=
              Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hk) k.2)
            rw [this]
        right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun k => by simp [k.2]) (by simp) }
    let Q_step : ProbDist (PrefixOut Y2 i.1 × Y2) :=
      (outDist (prefDMC (i.1 + 1) (Nat.succ_le_of_lt i.2)) (c.condInputGivenT t)).map ePref
    have hRef_step : (Bridge.iidDist (dmcRow W2 x0) (i.1 + 1)).map ePref =
        (Bridge.iidDist (dmcRow W2 x0) i.1).prod (dmcRow W2 x0) := by
      apply probDist_ext; rintro ⟨y1, y2⟩
      classical
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (ePref.symm (y1, y2))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        simp only [ProbDist.prod, Bridge.iidDist, ePref, Equiv.coe_fn_symm_mk]
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      · intro a _ hne
        have : ePref a ≠ (y1, y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Relate `Q_step` to `P2` (the joint of `(Y_2^i, Y_{j,i+1}^n)` and `Y_{2,i}`)
    let P2 : ProbDist (ContextOut Y2 Yj n i × Y2) :=
      (outDist (hybridDMC W2 Wj (Nat.succ_le_of_lt i.2)) (c.condInputGivenT t)).map (splitPrefixEquiv i)
    have hQ_eq_marg : ∀ (y1 : PrefixOut Y2 i.1) (y2 : Y2),
        Q_step.pmf (y1, y2) = ∑ u2 : SuffixOut Yj n (i.1 + 1), P2.pmf ((y1, u2), y2) := by
      intro y1 y2
      classical
      have hLHS : Q_step.pmf (y1, y2) =
          ∑ w : Fin n → X, (c.condInputGivenT t).pmf w *
            ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1 k)) * W2.trans (w i) y2) := by
        simp only [Q_step, ProbDist.map]
        rw [Finset.sum_eq_single (ePref.symm (y1, y2))]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte]
          simp only [outDist_pmf, prefDMC, ePref, Equiv.coe_fn_symm_mk]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        · intro a _ hne
          have : ePref a ≠ (y1, y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hRHS : ∀ u2 : SuffixOut Yj n (i.1 + 1), P2.pmf ((y1, u2), y2) =
          ∑ w : Fin n → X, (c.condInputGivenT t).pmf w *
            ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1 k)) * W2.trans (w i) y2) *
            (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k)) := by
        intro u2
        simp only [P2, ProbDist.map]
        rw [Finset.sum_eq_single ((splitPrefixEquiv i).symm ((y1, u2), y2))]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte]
          simp only [outDist_pmf, hybridDMC, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
          have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (Nat.succ_le_of_lt i.2)⟩ : Fin n) = i := rfl
          rw [hi_eq]; ring
        · intro a _ hne
          have : splitPrefixEquiv i a ≠ ((y1, u2), y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS]
      simp_rw [hRHS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : (∏ k : Fin (n - (i.1 + 1)), ∑ z : Yj, Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) z) = 1 :=
        Finset.prod_eq_one fun k _ => Wj.sum_one _
      rw [h1, mul_one]
    have hQ_fst : Q_step.fst = outDist (prefDMC i.1 i.2.le) (c.condInputGivenT t) := by
      apply probDist_ext; intro y1
      simp only [ProbDist.fst, hQ_eq_marg]
      rw [Finset.sum_comm]
      -- Sum `P2.pmf ((y1, u2), y2)` over `y2` and `u2`
      have hsum : ∀ y1, (∑ u2 : SuffixOut Yj n (i.1 + 1), ∑ y2 : Y2, P2.pmf ((y1, u2), y2)) =
          (outDist (prefDMC i.1 i.2.le) (c.condInputGivenT t)).pmf y1 := by
        intro y1'
        have hP2_sum : ∀ u2 y2, P2.pmf ((y1', u2), y2) =
            ∑ w : Fin n → X, (c.condInputGivenT t).pmf w *
              ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) * W2.trans (w i) y2) *
              (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k)) := by
          intro u2 y2
          classical
          simp only [P2, ProbDist.map]
          rw [Finset.sum_eq_single ((splitPrefixEquiv i).symm ((y1', u2), y2))]
          · simp only [Equiv.apply_symm_apply, ↓reduceIte]
            simp only [outDist_pmf, hybridDMC, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
            have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (Nat.succ_le_of_lt i.2)⟩ : Fin n) = i := rfl
            rw [hi_eq]; ring
          · intro a _ hne
            have : splitPrefixEquiv i a ≠ ((y1', u2), y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hP2_sum]
        trans (∑ w : Fin n → X, ∑ u2 : SuffixOut Yj n (i.1 + 1), ∑ y2 : Y2,
            (c.condInputGivenT t).pmf w *
              ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) * W2.trans (w i) y2) *
              (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k)))
        · calc (∑ u2 : SuffixOut Yj n (i.1 + 1), ∑ y2 : Y2, ∑ w : Fin n → X,
                  (c.condInputGivenT t).pmf w *
                    ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) * W2.trans (w i) y2) *
                    (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k)))
              = ∑ u2 : SuffixOut Yj n (i.1 + 1), ∑ w : Fin n → X, ∑ y2 : Y2,
                  (c.condInputGivenT t).pmf w *
                    ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) * W2.trans (w i) y2) *
                    (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k)) :=
                Finset.sum_congr rfl fun u2 _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        · simp only [outDist_pmf, prefDMC]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hinner : ∀ u2 : SuffixOut Yj n (i.1 + 1), (∑ y2 : Y2,
              (c.condInputGivenT t).pmf w *
                ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) * W2.trans (w i) y2) *
                (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k))) =
              ((c.condInputGivenT t).pmf w * ∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) *
                (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k)) := by
            intro u2
            have : (∑ y2 : Y2, (c.condInputGivenT t).pmf w *
                ((∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) * W2.trans (w i) y2) *
                (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k))) =
              ((c.condInputGivenT t).pmf w * (∏ k : Fin i.1, W2.trans (w ⟨k.1, Nat.lt_trans k.2 i.2⟩) (y1' k)) *
                (∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k))) *
                ∑ y2 : Y2, W2.trans (w i) y2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => by ring
            rw [this, W2.sum_one, mul_one]
          simp_rw [hinner, ← Finset.mul_sum, ← Fintype.prod_sum]
          have h1 : (∏ k : Fin (n - (i.1 + 1)), ∑ z : Yj, Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) z) = 1 :=
            Finset.prod_eq_one fun k _ => Wj.sum_one _
          rw [h1, mul_one]
      exact hsum y1
    -- Absolute continuity of `Q_step`
    have hac_Q : AbsCont Q_step ((Bridge.iidDist (dmcRow W2 x0) i.1).prod (dmcRow W2 x0)) := by
      rintro ⟨y1, y2⟩ h0
      classical
      simp only [Q_step, ProbDist.map]
      rw [Finset.sum_eq_single (ePref.symm (y1, y2))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        simp only [outDist_pmf, prefDMC, ePref, Equiv.coe_fn_symm_mk]
        apply Finset.sum_eq_zero; intro w _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        simp only [ProbDist.prod, Bridge.iidDist] at h0
        rcases mul_eq_zero.mp h0 with h1 | h2
        · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h1
          have hp0 : (∏ k' : Fin i.1, W2.trans (w ⟨k'.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt k'.2) (Nat.succ_le_of_lt i.2)⟩) (y1 k')) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (hac2 _ _ hk)
          rw [hp0, zero_mul, mul_zero]
        · rw [show W2.trans _ y2 = 0 from hac2 _ _ h2, mul_zero, mul_zero]
      · intro a _ hne
        have : ePref a ≠ (y1, y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Chain rule on `Q_step`
    rw [← klNats_map_equiv ePref, hRef_step]
    change klNats Q_step ((Bridge.iidDist (dmcRow W2 x0) i.1).prod (dmcRow W2 x0)) -
           klNats (outDist (prefDMC i.1 i.2.le) (c.condInputGivenT t)) (Bridge.iidDist (dmcRow W2 x0) i.1) ≤ _
    rw [klNats_prod_chain Q_step _ _ hac_Q, hQ_fst, add_sub_cancel_left]
    -- Apply conditioning-increases-divergence for each `y1 : PrefixOut Y2 i.1`
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun y1 _ => ?_
    by_cases hy1 : 0 < Q_step.fst.pmf y1
    · -- Construct the conditional joint `R : ProbDist (SuffixOut Yj n (i.1 + 1) × Y2)` given `Y_2^i = y1`
      let R : ProbDist (SuffixOut Yj n (i.1 + 1) × Y2) :=
        { pmf := fun p => P2.pmf ((y1, p.1), p.2) / Q_step.fst.pmf y1
          nonneg := fun p => div_nonneg (P2.nonneg _) hy1.le
          sum_one := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            have hsum : (∑ y2 : Y2, ∑ u2 : SuffixOut Yj n (i.1 + 1), P2.pmf ((y1, u2), y2) / Q_step.fst.pmf y1) =
                (∑ y2 : Y2, ∑ u2 : SuffixOut Yj n (i.1 + 1), P2.pmf ((y1, u2), y2)) / Q_step.fst.pmf y1 := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y2 _ => (Finset.sum_div ..).symm
            rw [hsum]
            have hnum : (∑ y2 : Y2, ∑ u2 : SuffixOut Yj n (i.1 + 1), P2.pmf ((y1, u2), y2)) = Q_step.fst.pmf y1 := by
              simp only [ProbDist.fst, hQ_eq_marg]
            rw [hnum, div_self hy1.ne'] }
      have hR_snd : R.snd = condDist Q_step (dmcRow W2 x0) y1 := by
        apply probDist_ext; intro y2
        unfold condDist
        rw [dif_pos hy1]
        simp only [ProbDist.snd, R, ← Finset.sum_div, hQ_eq_marg]
      have hac_R_snd : AbsCont R.snd (dmcRow W2 x0) := by
        rw [hR_snd]
        exact absCont_condDist hac_Q hy1
      have hcond_inc := klNats_snd_le_cond R (dmcRow W2 x0) hac_R_snd
      rw [hR_snd] at hcond_inc
      have hmul := mul_le_mul_of_nonneg_left hcond_inc hy1.le
      rw [Finset.mul_sum] at hmul
      rw [← hQ_fst]
      refine hmul.trans_eq (Finset.sum_congr rfl fun u2 _ => ?_)
      have hR_fst : Q_step.fst.pmf y1 * R.fst.pmf u2 = P2.fst.pmf (y1, u2) := by
        simp only [ProbDist.fst, R, ← Finset.sum_div]
        exact mul_div_cancel₀ _ hy1.ne'
      have hP2_fst_eq : P2.fst.pmf (y1, u2) = contextProb c W2 Wj i t (y1, u2) := by
        rw [contextProb_eq_outDist]
        simp only [ProbDist.fst, outDist_pmf]
        have hP2_pmf_u : ∀ y2, P2.pmf ((y1, u2), y2) =
            ∑ w : Fin n → X, (c.condInputGivenT t).pmf w * (contextDMC W2 Wj i).trans w (y1, u2) * W2.trans (w i) y2 := by
          intro y2
          classical
          simp only [P2, ProbDist.map]
          rw [Finset.sum_eq_single ((splitPrefixEquiv i).symm ((y1, u2), y2))]
          · simp only [Equiv.apply_symm_apply, ↓reduceIte]
            simp only [outDist_pmf, hybridDMC, contextDMC, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
            have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (Nat.succ_le_of_lt i.2)⟩ : Fin n) = i := rfl
            rw [hi_eq]; ring
          · intro a _ hne
            have : splitPrefixEquiv i a ≠ ((y1, u2), y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hP2_pmf_u]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, W2.sum_one, mul_one]
      rw [← mul_assoc, hR_fst, hP2_fst_eq]
      by_cases hu2 : 0 < contextProb c W2 Wj i t (y1, u2)
      · have hRf_pos : 0 < R.fst.pmf u2 := by
          by_contra h
          push Not at h
          have h0 : R.fst.pmf u2 = 0 := le_antisymm h (R.fst.nonneg u2)
          rw [h0, mul_zero] at hR_fst
          linarith [hR_fst, hP2_fst_eq]
        have hcond_eq : condDist R (dmcRow W2 x0) u2 = outDist W2 (hybridPosterior c W2 Wj x0 i t (y1, u2)) := by
          apply probDist_ext; intro y2
          have hu2' : 0 < (contextXiJoint c W2 Wj i t).fst.pmf (y1, u2) := hu2
          dsimp only [condDist, hybridPosterior]
          rw [dite_eq_left_of_eq_true (eq_true hRf_pos), dite_eq_left_of_eq_true (eq_true hu2')]
          simp only [R, outDist_pmf]
          have hnum : P2.pmf ((y1, u2), y2) =
              ∑ x : X, (contextXiJoint c W2 Wj i t).pmf ((y1, u2), x) * W2.trans x y2 := by
            classical
            simp only [P2, ProbDist.map]
            rw [Finset.sum_eq_single ((splitPrefixEquiv i).symm ((y1, u2), y2))]
            · simp only [Equiv.apply_symm_apply, ↓reduceIte]
              simp only [outDist_pmf, hybridDMC, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
              have hLHS : (∑ w : Fin n → X, (c.condInputGivenT t).pmf w *
                  ((∏ k : Fin (i.1 + 1), W2.trans (w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩)
                      (if hk : k.1 < i.1 then y1 ⟨k.1, hk⟩ else y2)) *
                   ∏ k : Fin (n - (i.1 + 1)), Wj.trans (w ⟨i.1 + 1 + k.1, by omega⟩) (u2 k))) =
                  ∑ w : Fin n → X, (c.condInputGivenT t).pmf w * (contextDMC W2 Wj i).trans w (y1, u2) * W2.trans (w i) y2 := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Fin.prod_univ_castSucc]
                simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, contextDMC]
                have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (Nat.succ_le_of_lt i.2)⟩ : Fin n) = i := rfl
                rw [hi_eq]; ring
              rw [hLHS]
              symm
              simp only [contextXiJoint, ProbDist.map, DMC.joint]
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              simp only [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_eq_single y1]
              · rw [Finset.sum_eq_single u2]
                · rw [Finset.sum_eq_single (w i)]
                  · simp
                  · intro x _ hx; simp [hx.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro u2' _ hu2'
                  apply Finset.sum_eq_zero; intro x _
                  have : ¬ ((y1, u2'), w i) = ((y1, u2), x) := fun h => hu2' (Prod.mk.inj (Prod.mk.inj h).1).2
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y1' _ hy1'
                apply Finset.sum_eq_zero; intro u2' _
                apply Finset.sum_eq_zero; intro x _
                have : ¬ ((y1', u2'), w i) = ((y1, u2), x) := fun h => hy1' (Prod.mk.inj (Prod.mk.inj h).1).1
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ hne
              have : splitPrefixEquiv i a ≠ ((y1, u2), y2) := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [div_div, hR_fst, hP2_fst_eq, hnum, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [div_mul_eq_mul_div]; rfl
        rw [hcond_eq]; rfl
      · have hu2_0 : contextProb c W2 Wj i t (y1, u2) = 0 :=
          le_antisymm (not_lt.mp hu2) ((contextXiJoint c W2 Wj i t).fst.nonneg _)
        rw [hu2_0, zero_mul, zero_mul]
    · have hy1_0 : Q_step.fst.pmf y1 = 0 := le_antisymm (not_lt.mp hy1) (Q_step.fst.nonneg y1)
      rw [← hQ_fst, hy1_0, zero_mul]
      apply Finset.sum_nonneg; intro u2 _
      apply mul_nonneg ((contextXiJoint c W2 Wj i t).fst.nonneg _)
      exact klNats_nonneg _ _ (fun y hy => by
        simp only [outDist_pmf]
        exact Finset.sum_eq_zero fun x _ => by rw [show W2.trans x y = 0 from hac2 x y hy, mul_zero])

end HybridTelescope

/-! ## Empirical Profile Construction & Universal Weak-User Converse (Theorem 1, eq. (15)) -/

section UniversalWeakConverse

variable {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Extract the active-symbol vector `r ∈ Δ(X_+)` from a distribution `p : ProbDist X`
    with `t := 1 - p(x0) > 0`. -/
noncomputable def activeCondDist (x0 : X) (p : ProbDist X) (ht : 0 < 1 - p.pmf x0) :
    ProbDist (Active X x0) where
  pmf x := p.pmf x.1 / (1 - p.pmf x0)
  nonneg x := div_nonneg (p.nonneg x.1) ht.le
  sum_one := by
    rw [← Finset.sum_div]
    have hsum : (∑ x : Active X x0, p.pmf x.1) = 1 - p.pmf x0 := by
      have htot := p.sum_one
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)] at htot
      have hbij : (∑ x : Active X x0, p.pmf x.1) = ∑ x ∈ Finset.univ.erase x0, p.pmf x :=
        Finset.sum_bij (fun x _ => x.1)
          (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun x1 _ x2 _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      linarith
    rw [hsum, div_self ht.ne']

lemma activeMix_activeCondDist (x0 : X) (p : ProbDist X) (ht : 0 < 1 - p.pmf x0) :
    activeMix x0 (1 - p.pmf x0) ht.le (by linarith [p.nonneg x0]) (activeCondDist x0 p ht) = p := by
  apply probDist_ext; intro x
  simp only [activeMix, mixDist, pointMass, embedActive, activeCondDist]
  by_cases hx : x = x0
  · subst hx; simp
  · simp only [hx, ↓reduceIte, mul_zero, zero_add]
    exact mul_div_cancel₀ _ ht.ne'

/-- Construct the empirical profile `π_n` from all `(i, t, u)` with `q_{i,t,u} > 0` and
    `t(p_i^{(Z)}(t, u)) > 0`. -/
noncomputable def empiricalProfile {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) {s : ℝ} (hs : 0 < s) : Profile X x0 :=
  let idxList : List (Σ i : Fin n, (Fin c.M2 × Fin c.KS) × ContextOut Y2 Z n i) :=
    (Finset.univ : Finset (Σ i : Fin n, (Fin c.M2 × Fin c.KS) × ContextOut Y2 Z n i)).toList
  idxList.filterMap fun ⟨i, t, u⟩ =>
    let q := c.tDist.pmf t * contextProb c W2 WZ i t u
    let p := hybridPosterior c W2 WZ x0 i t u
    let tp := 1 - p.pmf x0
    if h : 0 < q ∧ 0 < tp then
      some
        { w := q * tp / s
          w_nonneg := div_nonneg (mul_nonneg h.1.le h.2.le) hs.le
          t := tp
          t_nonneg := h.2.le
          t_le_one := by linarith [p.nonneg x0]
          r := activeCondDist x0 p h.2 }
    else none

/-- The empirical profile reproduces `b_n`. -/
lemma empiricalProfile_bVec {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) {s : ℝ} (hs : 0 < s) :
    bVec (empiricalProfile c W2 WZ x0 hs) = c.empActiveVec x0 s := by
  let I := Σ i : Fin n, (Fin c.M2 × Fin c.KS) × ContextOut Y2 Z n i
  let fEntry : I → Option (ProfileEntry X x0) := fun ⟨i, t, u⟩ =>
    let q := c.tDist.pmf t * contextProb c W2 WZ i t u
    let p := hybridPosterior c W2 WZ x0 i t u
    let tp := 1 - p.pmf x0
    if h : 0 < q ∧ 0 < tp then
      some
        { w := q * tp / s
          w_nonneg := div_nonneg (mul_nonneg h.1.le h.2.le) hs.le
          t := tp
          t_nonneg := h.2.le
          t_le_one := by linarith [p.nonneg x0]
          r := activeCondDist x0 p h.2 }
    else none
  have hsum_filterMap : ∀ (g : ProfileEntry X x0 → ℝ) (F : I → ℝ),
      (∀ idx : I, (match fEntry idx with | some e => g e | none => 0) = F idx) →
      ((empiricalProfile c W2 WZ x0 hs).map g).sum = ∑ idx : I, F idx := by
    intro g F hF
    change (((Finset.univ : Finset I).toList.filterMap fEntry).map g).sum = ∑ idx : I, F idx
    have hlist : ∀ (l : List I), ((l.filterMap fEntry).map g).sum =
        (l.map fun idx => match fEntry idx with | some e => g e | none => 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        cases fEntry a with
        | none => simp [ih]
        | some e => simp [ih]
    rw [hlist]
    simp_rw [hF]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  funext x
  unfold bVec
  rw [hsum_filterMap (fun e => e.w * e.r.pmf x)
    (fun ⟨i, t, u⟩ => (1 / s) * (c.tDist.pmf t * contextProb c W2 WZ i t u *
      (hybridPosterior c W2 WZ x0 i t u).pmf x.1))]
  · rw [← Finset.mul_sum]
    rw [Fintype.sum_sigma]
    have h1 : ∀ i : Fin n,
        (∑ p : (Fin c.M2 × Fin c.KS) × ContextOut Y2 Z n i,
          c.tDist.pmf p.1 * contextProb c W2 WZ i p.1 p.2 *
            (hybridPosterior c W2 WZ x0 i p.1 p.2).pmf x.1) =
        (c.inputDist.map fun w => w i).pmf x.1 := fun i => by
      rw [Fintype.sum_prod_type]
      exact sum_hybridPosterior_eq_inputMarg c W2 WZ x0 i x.1
    simp_rw [h1]
    rfl
  · rintro ⟨i, t, u⟩
    dsimp only [fEntry]
    split_ifs with h
    · simp only [activeCondDist]
      field_simp [hs.ne', h.2.ne']
    · rw [not_and_or] at h
      rcases h with hq | htp
      · have hq0 : c.tDist.pmf t * contextProb c W2 WZ i t u = 0 :=
          le_antisymm (not_lt.mp hq) (mul_nonneg (c.tDist.nonneg t) ((contextXiJoint c W2 WZ i t).fst.nonneg u))
        rw [hq0]; ring
      · have hp1 : (hybridPosterior c W2 WZ x0 i t u).pmf x0 = 1 := by
          have hle : (hybridPosterior c W2 WZ x0 i t u).pmf x0 ≤ 1 := by
            have := Finset.single_le_sum (fun y _ => (hybridPosterior c W2 WZ x0 i t u).nonneg y) (Finset.mem_univ x0)
            linarith [(hybridPosterior c W2 WZ x0 i t u).sum_one]
          linarith
        have hpx0 : (hybridPosterior c W2 WZ x0 i t u).pmf x.1 = 0 := by
          have htot := (hybridPosterior c W2 WZ x0 i t u).sum_one
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0), hp1] at htot
          have hsum0 : (∑ y ∈ Finset.univ.erase x0, (hybridPosterior c W2 WZ x0 i t u).pmf y) = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (hybridPosterior c W2 WZ x0 i t u).nonneg y)).mp
            hsum0 x.1 (Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        rw [hpx0]; ring

/-- The empirical profile reproduces `(1/s) ∑ E[D_W(p_i^{(Z)})]` for any channel `W`. -/
lemma empiricalProfile_BFunc {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) {s : ℝ} (hs : 0 < s)
    {Y : Type*} [Fintype Y] (W : DMC X Y) :
    BFunc W x0 (empiricalProfile c W2 WZ x0 hs) =
      (1 / s) * ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Z n i,
        c.tDist.pmf t * contextProb c W2 WZ i t u *
          divFunc W x0 (hybridPosterior c W2 WZ x0 i t u) := by
  let I := Σ i : Fin n, (Fin c.M2 × Fin c.KS) × ContextOut Y2 Z n i
  let fEntry : I → Option (ProfileEntry X x0) := fun ⟨i, t, u⟩ =>
    let q := c.tDist.pmf t * contextProb c W2 WZ i t u
    let p := hybridPosterior c W2 WZ x0 i t u
    let tp := 1 - p.pmf x0
    if h : 0 < q ∧ 0 < tp then
      some
        { w := q * tp / s
          w_nonneg := div_nonneg (mul_nonneg h.1.le h.2.le) hs.le
          t := tp
          t_nonneg := h.2.le
          t_le_one := by linarith [p.nonneg x0]
          r := activeCondDist x0 p h.2 }
    else none
  have hsum_filterMap : ∀ (g : ProfileEntry X x0 → ℝ) (F : I → ℝ),
      (∀ idx : I, (match fEntry idx with | some e => g e | none => 0) = F idx) →
      ((empiricalProfile c W2 WZ x0 hs).map g).sum = ∑ idx : I, F idx := by
    intro g F hF
    change (((Finset.univ : Finset I).toList.filterMap fEntry).map g).sum = ∑ idx : I, F idx
    have hlist : ∀ (l : List I), ((l.filterMap fEntry).map g).sum =
        (l.map fun idx => match fEntry idx with | some e => g e | none => 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        cases fEntry a with
        | none => simp [ih]
        | some e => simp [ih]
    rw [hlist]
    simp_rw [hF]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  unfold BFunc
  rw [hsum_filterMap (fun e => e.w * divRatio W x0 e.t e.t_nonneg e.t_le_one e.r)
    (fun ⟨i, t, u⟩ => (1 / s) * (c.tDist.pmf t * contextProb c W2 WZ i t u *
      divFunc W x0 (hybridPosterior c W2 WZ x0 i t u)))]
  · rw [← Finset.mul_sum, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
  · rintro ⟨i, t, u⟩
    dsimp only [fEntry]
    split_ifs with h
    · simp only [divRatio, h.2.ne', ↓reduceIte, activeMix_activeCondDist]
      field_simp [hs.ne', h.2.ne']
    · rw [not_and_or] at h
      rcases h with hq | htp
      · have hq0 : c.tDist.pmf t * contextProb c W2 WZ i t u = 0 :=
          le_antisymm (not_lt.mp hq) (mul_nonneg (c.tDist.nonneg t) ((contextXiJoint c W2 WZ i t).fst.nonneg u))
        rw [hq0]; ring
      · have hp1 : (hybridPosterior c W2 WZ x0 i t u).pmf x0 = 1 := by
          have hle : (hybridPosterior c W2 WZ x0 i t u).pmf x0 ≤ 1 := by
            have := Finset.single_le_sum (fun y _ => (hybridPosterior c W2 WZ x0 i t u).nonneg y) (Finset.mem_univ x0)
            linarith [(hybridPosterior c W2 WZ x0 i t u).sum_one]
          linarith
        have hp_eq : hybridPosterior c W2 WZ x0 i t u = pointMass x0 := by
          apply probDist_ext; intro y
          by_cases hy : y = x0
          · subst hy; simp [pointMass, hp1]
          · simp only [pointMass, hy, ↓reduceIte]
            have htot := (hybridPosterior c W2 WZ x0 i t u).sum_one
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0), hp1] at htot
            have hsum0 : (∑ y' ∈ Finset.univ.erase x0, (hybridPosterior c W2 WZ x0 i t u).pmf y') = 0 := by linarith
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => (hybridPosterior c W2 WZ x0 i t u).nonneg y')).mp
              hsum0 y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩)
        have hdiv0 : divFunc W x0 (pointMass x0) = 0 := by
          unfold divFunc
          have hout : outDist W (pointMass x0) = dmcRow W x0 := by
            apply probDist_ext; intro y
            simp [outDist_pmf, pointMass, dmcRow]
          rw [hout, klNats_self]
        rw [hp_eq, hdiv0]; ring

/-- Helper for Theorem 1(2): universal weak-user converse for directly achievable pairs. -/
theorem theorem1_universal_weak_converse_achievable
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstd : StandingAssumptions W1 W2 WZ x0) {δ k L1 L2 : ℝ} (hδ : 0 < δ)
    (hmem : AchievableStoch W1 W2 WZ x0 δ k L1 L2) :
    ∃ π : Profile X x0,
      π.length ≤ Fintype.card X + 1 ∧
      GForm WZ x0 (bVec π) ≤ 2 ∧
      L2 ≤ BFunc W2 x0 π ∧
      BFunc WZ x0 π ≤ BFunc W2 x0 π + k := by
  -- Extract the witnessing code sequence `c_n : StochBCCode X Y1 Y2 (n + 1)`
  obtain ⟨hL1_nn, hL2_nn, c, hk0, hkey, herr, hkl, hL1, hL2⟩ := hmem
  -- Obtain uniform budget constants from Lemma 3(1)
  obtain ⟨B_norm, hB_pos, C_G, hCG_pos, hbudg⟩ :=
    lemma3_budget (Y1 := Y1) (Y2 := Y2) WZ x0 hstd.active_nonempty hstd.warden_absCont hstd.warden_nonRedundant hδ
  -- For each `n`, construct the Carathéodory-reduced profile `π_n` of length `≤ |X| + 1`
  let m := Fintype.card X + 1
  have hsum_bVec : ∀ (l : Profile X x0), (l.map fun e => e.w).sum = ∑ x : Active X x0, bVec l x := by
    intro l
    induction l with
    | nil => simp [bVec]
    | cons e l ih =>
      simp only [bVec, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
        ProbDist.sum_one, mul_one] at ih ⊢
      linarith
  have hprof : ∀ n : ℕ, ∃ θ : ProfileParam X x0 m B_norm,
      let π := tupleToProfile θ
      let s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
      GForm WZ x0 (bVec π) ≤ 2 + C_G / Real.sqrt ((n + 1 : ℕ) : ℝ) ∧
      Real.log ((c n).M2 : ℝ) / s - ((c n).err2 W2 * Real.log ((c n).M2 : ℝ) + Real.log 2) / s ≤ BFunc W2 x0 π ∧
      BFunc WZ x0 π ≤ BFunc W2 x0 π +
        (entNats (c n).keyDist + δ + (c n).err2 W2 * Real.log ((c n).M2 : ℝ) + Real.log 2) / s := by
    intro n
    have hn : 0 < n + 1 := Nat.succ_pos n
    have hs_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) :=
      Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hδ)
    set s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
    set π0 := empiricalProfile (c n) W2 WZ x0 hs_pos
    have hb0 := empiricalProfile_bVec (c n) W2 WZ x0 hs_pos
    -- Reduce `π0` to length `≤ |X| + 1` via Lemma 2(2)
    obtain ⟨π1, hlen1, hb1, hB2_1, hBZ_1⟩ :=
      lemma2_caratheodory_three W2 WZ x0 π0
    have hbudg_n := hbudg (n + 1) hn (c n) (hkl n)
    have hsum1 : (π1.map fun e => e.w).sum ≤ B_norm := by
      rw [hsum_bVec, hb1, hb0]
      exact hbudg_n.1
    obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstd.active_nonempty hB_pos.le π1 hlen1 hsum1
    refine ⟨θ, ?_⟩
    -- Assemble the 3 inequalities from Lemma 3 and Theorem 1(1)
    have htel := theorem1_hybrid_telescope (c n) W2 WZ x0 hstd.user2_absCont hstd.warden_absCont
    have hF2 := lemma3_F2_lower (c n) W2 x0 hstd.user2_absCont
    have hFZ := lemma3_FZ_upper (c n) WZ x0 hstd.warden_absCont
    have hB2_eq : BFunc W2 x0 (tupleToProfile θ) =
        (1 / s) * ∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
          (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
            divFunc W2 x0 (hybridPosterior (c n) W2 WZ x0 i t u) := by
      have h1 : BFunc W2 x0 (tupleToProfile θ) = BFunc W2 x0 π1 :=
        hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by simp only [divRatio, ht, hr])
      rw [h1, hB2_1]
      exact empiricalProfile_BFunc (c n) W2 WZ x0 hs_pos W2
    have hBZ_eq : BFunc WZ x0 (tupleToProfile θ) =
        (1 / s) * ∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
          (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
            divFunc WZ x0 (hybridPosterior (c n) W2 WZ x0 i t u) := by
      have h1 : BFunc WZ x0 (tupleToProfile θ) = BFunc WZ x0 π1 :=
        hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by simp only [divRatio, ht, hr])
      have hBZ_1' : BFunc WZ x0 π1 = BFunc WZ x0 π0 := hBZ_1
      rw [h1, hBZ_1']
      exact empiricalProfile_BFunc (c n) W2 WZ x0 hs_pos WZ
    refine ⟨?_, ?_, ?_⟩
    · rw [hθ_b, hb1, hb0]; exact hbudg_n.2
    · rw [hB2_eq]
      have h1 : Real.log ((c n).M2 : ℝ) - ((c n).err2 W2 * Real.log ((c n).M2 : ℝ) + Real.log 2) ≤
          ∑ i : Fin (n + 1), ∑ t : Fin (c n).M2 × Fin (c n).KS, ∑ u : ContextOut Y2 Z (n + 1) i,
            (c n).tDist.pmf t * contextProb (c n) W2 WZ i t u *
              divFunc W2 x0 (hybridPosterior (c n) W2 WZ x0 i t u) := hF2.trans htel.2
      have := div_le_div_of_nonneg_right h1 hs_pos.le
      rw [sub_div] at this
      rw [one_div_mul_eq_div]
      exact this
    · have hdiff : BFunc W2 x0 (tupleToProfile θ) - BFunc WZ x0 (tupleToProfile θ) =
          ((c n).condDivF W2 x0 - (c n).condDivF WZ x0) / s := by
        rw [hB2_eq, hBZ_eq, htel.1, one_div_mul_eq_div, one_div_mul_eq_div, ← sub_div]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hdiff_le : (c n).condDivF WZ x0 - (c n).condDivF W2 x0 ≤
          entNats (c n).keyDist + δ + (c n).err2 W2 * Real.log ((c n).M2 : ℝ) + Real.log 2 := by
        linarith [hFZ, hF2, hkl n]
      have hle := div_le_div_of_nonneg_right hdiff_le hs_pos.le
      have hneg : BFunc WZ x0 (tupleToProfile θ) - BFunc W2 x0 (tupleToProfile θ) =
          ((c n).condDivF WZ x0 - (c n).condDivF W2 x0) / s := by
        rw [← neg_sub (BFunc W2 x0 (tupleToProfile θ)), hdiff, ← neg_div, neg_sub]
      linarith
  choose θ hθineq using hprof
  -- Compactness of `ProfileParam X x0 m B_norm` gives a convergent subsequence `θ (φ j) → θstar`.
  have hcomp : IsCompact (Set.univ : Set (ProfileParam X x0 m B_norm)) := by
    have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
    exact isCompact_univ
  obtain ⟨θstar, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n => Set.mem_univ (θ n))
  have hφ_atTop : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
  have hsucc_atTop : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hinv_sqrt : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hsucc_atTop)
  have hinv_s : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (hsucc_atTop.atTop_mul_const hδ))
  refine ⟨tupleToProfile θstar, ?_, ?_, ?_, ?_⟩
  · -- Length `≤ m = |X| + 1`
    simp [tupleToProfile, m]
  · -- `G(b(π*)) ≤ 2`
    have hlimG : Filter.Tendsto (fun j => GForm WZ x0 (bVec (tupleToProfile (θ (φ j)))))
        Filter.atTop (nhds (GForm WZ x0 (bVec (tupleToProfile θstar)))) :=
      (continuous_GForm_tuple WZ x0).continuousAt.tendsto.comp hφ_lim
    have hlimR : Filter.Tendsto (fun j => 2 + C_G / Real.sqrt (((φ j + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 2) := by
      have h0 : Filter.Tendsto (fun j => C_G * ((1 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ)))) Filter.atTop (nhds 0) := by
        simpa using (hinv_sqrt.comp hφ_atTop).const_mul C_G
      have h1 : Filter.Tendsto (fun j => 2 + C_G * ((1 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ)))) Filter.atTop (nhds (2 + 0)) :=
        tendsto_const_nhds.add h0
      simpa [div_eq_mul_inv] using h1
    exact le_of_tendsto_of_tendsto hlimG hlimR (Filter.Eventually.of_forall fun j => (hθineq (φ j)).1)
  · -- `L2 ≤ B2(π*)`
    have hlimB2 : Filter.Tendsto (fun j => BFunc W2 x0 (tupleToProfile (θ (φ j))))
        Filter.atTop (nhds (BFunc W2 x0 (tupleToProfile θstar))) :=
      (continuous_BFunc_tuple W2 x0 hstd.user2_absCont).continuousAt.tendsto.comp hφ_lim
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hM2_ev : ∀ᶠ n in Filter.atTop,
        L2 - ε / 3 ≤ Real.log ((c n).M2 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := by
      filter_upwards [hL2 (ε / 3) (by linarith)] with n hn
      have hs : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
      exact (le_div_iff₀ hs).mpr hn
    have herr2_0 : Filter.Tendsto (fun n => (c n).err2 W2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun n => (c n).err2_nonneg W2)
        (fun n => le_add_of_nonneg_left ((c n).err1_nonneg W1)) herr
    have hlimLHS : Filter.Tendsto
        (fun j => (1 - (c (φ j)).err2 W2) * (L2 - ε / 3) - Real.log 2 / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ))
        Filter.atTop (nhds (L2 - ε / 3)) := by
      have h1 : Filter.Tendsto (fun j => (1 - (c (φ j)).err2 W2) * (L2 - ε / 3))
          Filter.atTop (nhds ((1 - 0) * (L2 - ε / 3))) :=
        (tendsto_const_nhds.sub (herr2_0.comp hφ_atTop)).mul_const _
      have h2 : Filter.Tendsto (fun j => Real.log 2 * ((1 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ)))
          Filter.atTop (nhds (Real.log 2 * 0)) :=
        (hinv_s.comp hφ_atTop).const_mul (Real.log 2)
      simpa [div_eq_mul_inv] using h1.sub h2
    have hev_le : ∀ᶠ j in Filter.atTop,
        (1 - (c (φ j)).err2 W2) * (L2 - ε / 3) - Real.log 2 / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ) ≤
          BFunc W2 x0 (tupleToProfile (θ (φ j))) := by
      have herr_lt1 : ∀ᶠ j in Filter.atTop, (c (φ j)).err2 W2 ≤ 1 :=
        (herr2_0.comp hφ_atTop).eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hφ_atTop.eventually hM2_ev, herr_lt1] with j hM2j herrj
      have h2 := (hθineq (φ j)).2.1
      have h1_nn : 0 ≤ 1 - (c (φ j)).err2 W2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hM2j h1_nn
      have hrew : Real.log ((c (φ j)).M2 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ) -
          ((c (φ j)).err2 W2 * Real.log ((c (φ j)).M2 : ℝ) + Real.log 2) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ) =
          (1 - (c (φ j)).err2 W2) * (Real.log ((c (φ j)).M2 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ)) -
          Real.log 2 / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ) := by ring
      linarith
    have hge := le_of_tendsto_of_tendsto hlimLHS hlimB2 hev_le
    linarith
  · -- `C(π*) ≤ B2(π*) + k`
    have hlimBZ : Filter.Tendsto (fun j => BFunc WZ x0 (tupleToProfile (θ (φ j))))
        Filter.atTop (nhds (BFunc WZ x0 (tupleToProfile θstar))) :=
      (continuous_BFunc_tuple WZ x0 hstd.warden_absCont).continuousAt.tendsto.comp hφ_lim
    have hlimB2 : Filter.Tendsto (fun j => BFunc W2 x0 (tupleToProfile (θ (φ j))))
        Filter.atTop (nhds (BFunc W2 x0 (tupleToProfile θstar))) :=
      (continuous_BFunc_tuple W2 x0 hstd.user2_absCont).continuousAt.tendsto.comp hφ_lim
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hkey_ev : ∀ᶠ n in Filter.atTop,
        entNats (c n).keyDist / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ k + ε / 2 := by
      filter_upwards [hkey (ε / 2) (by linarith)] with n hn
      have hs : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
      exact (div_le_iff₀ hs).mpr hn
    have herr2_0 : Filter.Tendsto (fun n => (c n).err2 W2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun n => (c n).err2_nonneg W2)
        (fun n => le_add_of_nonneg_left ((c n).err1_nonneg W1)) herr
    have hlimRHS : Filter.Tendsto
        (fun j => BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
          (δ + Real.log 2) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ) +
          2 * (c (φ j)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ)))
        Filter.atTop (nhds (BFunc W2 x0 (tupleToProfile θstar) + (k + ε / 2))) := by
      have h2 : Filter.Tendsto (fun j => (δ + Real.log 2) * ((1 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ)))
          Filter.atTop (nhds ((δ + Real.log 2) * 0)) :=
        (hinv_s.comp hφ_atTop).const_mul (δ + Real.log 2)
      have h3 : Filter.Tendsto (fun j => Real.log 2 * ((1 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ)))
          Filter.atTop (nhds (Real.log 2 * 0)) :=
        (hinv_s.comp hφ_atTop).const_mul (Real.log 2)
      have h4 : Filter.Tendsto
          (fun j => (2 * (c (φ j)).err2 W2) *
            (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 * ((1 : ℝ) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ))))
          Filter.atTop (nhds ((2 * 0) * (BFunc W2 x0 (tupleToProfile θstar) + Real.log 2 * 0))) :=
        ((herr2_0.comp hφ_atTop).const_mul 2).mul (hlimB2.add h3)
      simpa [div_eq_mul_inv] using ((hlimB2.add tendsto_const_nhds).add h2).add h4
    have hev_le : ∀ᶠ j in Filter.atTop,
        BFunc WZ x0 (tupleToProfile (θ (φ j))) ≤
          BFunc W2 x0 (tupleToProfile (θ (φ j))) + (k + ε / 2) +
            (δ + Real.log 2) / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ) +
            2 * (c (φ j)).err2 W2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 / Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ)) := by
      have herr_half : ∀ᶠ j in Filter.atTop, (c (φ j)).err2 W2 ≤ 1 / 2 :=
        (herr2_0.comp hφ_atTop).eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hφ_atTop.eventually hkey_ev, herr_half] with j hkj herrj
      set sj := Real.sqrt (((φ j + 1 : ℕ) : ℝ) * δ)
      have h2 := (hθineq (φ j)).2.1
      have h3 := (hθineq (φ j)).2.2
      have hM2_nn : 0 ≤ Real.log ((c (φ j)).M2 : ℝ) / sj :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (c (φ j)).hM2)) (Real.sqrt_nonneg _)
      have hM2_le : Real.log ((c (φ j)).M2 : ℝ) / sj ≤
          2 * (BFunc W2 x0 (tupleToProfile (θ (φ j))) + Real.log 2 / sj) := by
        have hrew : Real.log ((c (φ j)).M2 : ℝ) / sj -
            ((c (φ j)).err2 W2 * Real.log ((c (φ j)).M2 : ℝ) + Real.log 2) / sj =
            (1 - (c (φ j)).err2 W2) * (Real.log ((c (φ j)).M2 : ℝ) / sj) - Real.log 2 / sj := by ring
        nlinarith [h2, hrew, herrj, hM2_nn]
      have hmul := mul_le_mul_of_nonneg_left hM2_le ((c (φ j)).err2_nonneg W2)
      have hrew3 : (entNats (c (φ j)).keyDist + δ + (c (φ j)).err2 W2 * Real.log ((c (φ j)).M2 : ℝ) + Real.log 2) / sj =
          entNats (c (φ j)).keyDist / sj + (δ + Real.log 2) / sj +
            (c (φ j)).err2 W2 * (Real.log ((c (φ j)).M2 : ℝ) / sj) := by ring
      linarith [h3, hrew3, hkj, hmul]
    have hle := le_of_tendsto_of_tendsto hlimBZ hlimRHS hev_le
    linarith

/-- **Theorem 1, Part 2 (Universal Weak-User Converse, eq. (15)):**
    Under the standing assumptions, every `(L_1, L_2) ∈ C_stoch(k)` admits a finite profile `π`
    with `|π| ≤ |X| + 1`, `G(b(π)) ≤ 2`, `L_2 ≤ B_2(π)`, and `B_2(π) + k ≥ C(π)`. -/
theorem theorem1_universal_weak_converse
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstd : StandingAssumptions W1 W2 WZ x0) {δ k L1 L2 : ℝ} (hδ : 0 < δ)
    (hmem : (L1, L2) ∈ Cstoch W1 W2 WZ x0 δ k) :
    ∃ π : Profile X x0,
      π.length ≤ Fintype.card X + 1 ∧
      GForm WZ x0 (bVec π) ≤ 2 ∧
      L2 ≤ BFunc W2 x0 π ∧
      BFunc WZ x0 π ≤ BFunc W2 x0 π + k := by
  let S : Set (ℝ × ℝ) := { p | ∃ π : Profile X x0,
    π.length ≤ Fintype.card X + 1 ∧ GForm WZ x0 (bVec π) ≤ 2 ∧
    p.2 ≤ BFunc W2 x0 π ∧ BFunc WZ x0 π ≤ BFunc W2 x0 π + k }
  have hsub : { p : ℝ × ℝ | AchievableStoch W1 W2 WZ x0 δ k p.1 p.2 } ⊆ S := by
    rintro ⟨a, b⟩ hab
    exact theorem1_universal_weak_converse_achievable W1 W2 WZ x0 hstd hδ hab
  have hS_closed : IsClosed S := by
    obtain ⟨c2, hc2_pos, hcoerc⟩ :=
      lemma2_GForm_coercive WZ x0 hstd.active_nonempty hstd.warden_absCont hstd.warden_nonRedundant
    let Wmax : ℝ := Real.sqrt (2 / c2)
    have hWmax_nn : 0 ≤ Wmax := Real.sqrt_nonneg _
    let m := Fintype.card X + 1
    let Feas : Set (ProfileParam X x0 m Wmax) :=
      { θ | GForm WZ x0 (bVec (tupleToProfile θ)) ≤ 2 ∧
            BFunc WZ x0 (tupleToProfile θ) ≤ BFunc W2 x0 (tupleToProfile θ) + k }
    have hFeas_closed : IsClosed Feas :=
      (isClosed_le (continuous_GForm_tuple WZ x0) continuous_const).inter
        (isClosed_le (continuous_BFunc_tuple WZ x0 hstd.warden_absCont)
          ((continuous_BFunc_tuple W2 x0 hstd.user2_absCont).add continuous_const))
    have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
    have hFeas_compact : IsCompact Feas := hFeas_closed.isCompact
    -- `S` is `Set.univ ×ˢ (-∞, Bmax]` where `Bmax = max_{θ ∈ Feas} B2(θ)` (or empty if `Feas` is empty)
    by_cases hne : Feas.Nonempty
    · obtain ⟨θ0, hθ0_mem, hθ0_max⟩ :=
        hFeas_compact.exists_isMaxOn hne (continuous_BFunc_tuple W2 x0 hstd.user2_absCont).continuousOn
      have hS_eq : S = { p : ℝ × ℝ | p.2 ≤ BFunc W2 x0 (tupleToProfile θ0) } := by
        ext ⟨a, b⟩
        constructor
        · rintro ⟨π, hlen, hG, hb, hC⟩
          have hsum_w : (π.map fun e => e.w).sum ≤ Wmax := by
            have hsum_eq : (π.map fun e => e.w).sum = ∑ x : Active X x0, bVec π x := by
              clear hlen hG hb hC
              induction π with
              | nil => simp [bVec]
              | cons e l ih =>
                simp only [bVec, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
                  ProbDist.sum_one, mul_one] at ih ⊢
                linarith
            rw [hsum_eq]
            have hsq := hcoerc (bVec π) (fun x => bVec_nonneg π x)
            have hle : (∑ x : Active X x0, bVec π x) ^ 2 ≤ 2 / c2 := by
              rw [le_div_iff₀ hc2_pos]; linarith
            calc ∑ x : Active X x0, bVec π x
                = Real.sqrt ((∑ x : Active X x0, bVec π x) ^ 2) :=
                  (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg π x)).symm
              _ ≤ Real.sqrt (2 / c2) := Real.sqrt_le_sqrt hle
          obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstd.active_nonempty hWmax_nn π hlen hsum_w
          have hB2_eq : BFunc W2 x0 (tupleToProfile θ) = BFunc W2 x0 π :=
            hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
              (fun e1 e2 ht hr => by simp only [divRatio, ht, hr])
          have hBZ_eq : BFunc WZ x0 (tupleToProfile θ) = BFunc WZ x0 π :=
            hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r)
              (fun e1 e2 ht hr => by simp only [divRatio, ht, hr])
          have hθ_mem : θ ∈ Feas := ⟨by rwa [hθ_b], by rwa [hB2_eq, hBZ_eq]⟩
          exact hb.trans (hB2_eq ▸ hθ0_max hθ_mem)
        · intro hb
          exact ⟨tupleToProfile θ0, by simp [tupleToProfile, m], hθ0_mem.1, hb, hθ0_mem.2⟩
      rw [hS_eq]
      exact isClosed_le continuous_snd continuous_const
    · have hS_eq : S = ∅ := by
        ext ⟨a, b⟩; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hlen, hG, hb, hC⟩
        have hsum_w : (π.map fun e => e.w).sum ≤ Wmax := by
          have hsum_eq : (π.map fun e => e.w).sum = ∑ x : Active X x0, bVec π x := by
            clear hlen hG hb hC
            induction π with
            | nil => simp [bVec]
            | cons e l ih =>
              simp only [bVec, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
                ProbDist.sum_one, mul_one] at ih ⊢
              linarith
          rw [hsum_eq]
          have hsq := hcoerc (bVec π) (fun x => bVec_nonneg π x)
          have hle : (∑ x : Active X x0, bVec π x) ^ 2 ≤ 2 / c2 := by
            rw [le_div_iff₀ hc2_pos]; linarith
          calc ∑ x : Active X x0, bVec π x
              = Real.sqrt ((∑ x : Active X x0, bVec π x) ^ 2) :=
                (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg π x)).symm
            _ ≤ Real.sqrt (2 / c2) := Real.sqrt_le_sqrt hle
        obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstd.active_nonempty hWmax_nn π hlen hsum_w
        have hB2_eq : BFunc W2 x0 (tupleToProfile θ) = BFunc W2 x0 π :=
          hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
            (fun e1 e2 ht hr => by simp only [divRatio, ht, hr])
        have hBZ_eq : BFunc WZ x0 (tupleToProfile θ) = BFunc WZ x0 π :=
          hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r)
            (fun e1 e2 ht hr => by simp only [divRatio, ht, hr])
        exact hne ⟨θ, by rwa [hθ_b], by rwa [hB2_eq, hBZ_eq]⟩
      rw [hS_eq]; exact isClosed_empty
  exact closure_minimal hsub hS_closed hmem

end UniversalWeakConverse

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
