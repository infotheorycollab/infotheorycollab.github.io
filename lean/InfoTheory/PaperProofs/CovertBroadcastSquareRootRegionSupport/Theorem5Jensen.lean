import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4Main

open scoped BigOperators Topology
open InfoTheory Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Theorem 5 (Jensen Hybrid Inequality, eq. (22)) -/

section Theorem5Jensen

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Finite Jensen's inequality for a convex function `φ : ProbDist X → ℝ`:
    if `φ` is midpoint/binary-convex on `ProbDist X`, then for any finite probability distribution
    `w : ProbDist I` and family `p : I → ProbDist X`, `φ(∑_i w_i p_i) ≤ ∑_i w_i φ(p_i)`. -/
lemma finite_jensen_probDist {I : Type*} [Fintype I]
    (φ : ProbDist X → ℝ)
    (hconv : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ProbDist X),
      φ (mixDist t ht0 ht1 p q) ≤ (1 - t) * φ p + t * φ q)
    (w : ProbDist I) (p : I → ProbDist X) :
    let pbar : ProbDist X :=
      { pmf := fun x => ∑ i : I, w.pmf i * (p i).pmf x
        nonneg := fun x => Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)
        sum_one := by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]; exact w.sum_one }
    φ pbar ≤ ∑ i : I, w.pmf i * φ (p i) := by
  intro pbar
  -- Induct on `s : Finset I` with positive weight `W = ∑ i ∈ s, w.pmf i > 0`
  have hind : ∀ (s : Finset I) (hW : 0 < ∑ i ∈ s, w.pmf i),
      let W := ∑ i ∈ s, w.pmf i
      let ps : ProbDist X :=
        { pmf := fun x => (∑ i ∈ s, w.pmf i * (p i).pmf x) / W
          nonneg := fun x => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)) hW.le
          sum_one := by
            rw [← Finset.sum_div, Finset.sum_comm]
            simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]
            exact div_self hW.ne' }
      φ ps ≤ (∑ i ∈ s, w.pmf i * φ (p i)) / W := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro hW; simp at hW
    | @insert a s ha ih =>
      intro hW
      dsimp only
      set W := ∑ i ∈ insert a s, w.pmf i
      set Ws := ∑ i ∈ s, w.pmf i
      have hW_eq : W = w.pmf a + Ws := Finset.sum_insert ha
      have hWs_nn : 0 ≤ Ws := Finset.sum_nonneg fun i _ => w.nonneg i
      by_cases hWs : Ws ≤ 0
      · have hWs0 : Ws = 0 := le_antisymm hWs hWs_nn
        have hwa_pos : 0 < w.pmf a := by linarith
        have hwi0 : ∀ i ∈ s, w.pmf i = 0 := fun i hi =>
          le_antisymm (by have := Finset.single_le_sum (fun j _ => w.nonneg j) hi; linarith) (w.nonneg i)
        have hps_eq : (⟨fun x => (∑ i ∈ insert a s, w.pmf i * (p i).pmf x) / W,
            fun x => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)) hW.le,
            by rw [← Finset.sum_div, Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]; exact div_self hW.ne'⟩ : ProbDist X) = p a := by
          apply probDist_ext; intro x; dsimp only
          rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by rw [hwi0 i hi, zero_mul]), add_zero, hW_eq, hWs0, add_zero]
          field_simp [hwa_pos.ne']
        rw [hps_eq, Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by rw [hwi0 i hi, zero_mul]), add_zero]
        have hWeq : ∑ i ∈ insert a s, w.pmf i = w.pmf a := by rw [Finset.sum_insert ha, Finset.sum_eq_zero hwi0, add_zero]
        rw [hWeq, mul_div_cancel_left₀ _ hwa_pos.ne']
      · push Not at hWs
        by_cases hwa : w.pmf a ≤ 0
        · have hwa0 : w.pmf a = 0 := le_antisymm hwa (w.nonneg a)
          have hps_eq : (⟨fun x => (∑ i ∈ insert a s, w.pmf i * (p i).pmf x) / W,
              fun x => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)) hW.le,
              by rw [← Finset.sum_div, Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]; exact div_self hW.ne'⟩ : ProbDist X) =
              ⟨fun x => (∑ i ∈ s, w.pmf i * (p i).pmf x) / Ws,
                fun x => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)) hWs.le,
                by rw [← Finset.sum_div, Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]; exact div_self hWs.ne'⟩ := by
            apply probDist_ext; intro x; dsimp only
            rw [Finset.sum_insert ha, hwa0, zero_mul, zero_add, hW_eq, hwa0, zero_add]
          rw [hps_eq, Finset.sum_insert ha, hwa0, zero_mul, zero_add]
          have hWeq : ∑ i ∈ insert a s, w.pmf i = Ws := by rw [Finset.sum_insert ha, hwa0, zero_add]
          rw [hWeq]
          exact ih hWs
        · push Not at hwa
          set t := w.pmf a / W
          have ht0 : 0 ≤ t := div_nonneg hwa.le hW.le
          have ht1 : t ≤ 1 := (div_le_one hW).mpr (by linarith)
          have h1mt : 1 - t = Ws / W := by dsimp only [t]; field_simp [hW.ne']; linarith
          let ps_sub : ProbDist X :=
            { pmf := fun x => (∑ i ∈ s, w.pmf i * (p i).pmf x) / Ws
              nonneg := fun x => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)) hWs.le
              sum_one := by rw [← Finset.sum_div, Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]; exact div_self hWs.ne' }
          have hmix : (⟨fun x => (∑ i ∈ insert a s, w.pmf i * (p i).pmf x) / W,
              fun x => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)) hW.le,
              by rw [← Finset.sum_div, Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]; exact div_self hW.ne'⟩ : ProbDist X) =
              mixDist t ht0 ht1 ps_sub (p a) := by
            apply probDist_ext; intro x
            simp only [mixDist, ps_sub, h1mt, t]
            rw [Finset.sum_insert ha]
            field_simp [hW.ne', hWs.ne']
            ring
          rw [hmix]
          have h1 := hconv t ht0 ht1 ps_sub (p a)
          have h2 := ih hWs
          have h3 : (1 - t) * φ ps_sub + t * φ (p a) ≤ (∑ i ∈ insert a s, w.pmf i * φ (p i)) / W := by
            rw [h1mt, Finset.sum_insert ha]
            have hmul : (Ws / W) * φ ps_sub ≤ (Ws / W) * ((∑ i ∈ s, w.pmf i * φ (p i)) / Ws) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hWs.le hW.le)
            have hsimp : (Ws / W) * ((∑ i ∈ s, w.pmf i * φ (p i)) / Ws) + t * φ (p a) =
                (w.pmf a * φ (p a) + ∑ i ∈ s, w.pmf i * φ (p i)) / W := by
              simp only [t]; field_simp [hW.ne', hWs.ne']; ring
            linarith
          exact h1.trans h3
  have hfull := hind Finset.univ (by rw [w.sum_one]; norm_num)
  have hW1 : (∑ i ∈ (Finset.univ : Finset I), w.pmf i) = 1 := w.sum_one
  dsimp only at hfull
  have hpeq : (⟨fun x => (∑ i ∈ (Finset.univ : Finset I), w.pmf i * (p i).pmf x) / (∑ i ∈ (Finset.univ : Finset I), w.pmf i),
      fun x => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg x)) (by rw [hW1]; norm_num),
      by rw [← Finset.sum_div, Finset.sum_comm]; simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one, hW1, div_one]⟩ : ProbDist X) = pbar := by
    apply probDist_ext; intro x; simp [pbar, hW1]
  rw [hpeq, hW1, div_one] at hfull
  exact hfull

private lemma contextXiJoint_pmf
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

/-- **Theorem 5 (Jensen Hybrid Inequality, eq. (22) under `Y_1 ⪰_ln Y_2` and `X → Y_1 → Z`):**
    For any `c : StochBCCode X Y1 Y2 n`, if `LessNoisy W1 W2` and `StochDegraded W1 WZ`,
    then `∑ i, E[D_1(p_i) - D_2(p_i)] ≤ F_1 - F_2` where `p_i = P_{X_i | T, Y_2^{<i}, Z_{>i}}`. -/
theorem theorem5_jensen_hybrid_code
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hln : LessNoisy W1 W2) (hdegZ : StochDegraded W1 WZ)
    {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Z n i,
      c.tDist.pmf t * contextProb c W2 WZ i t u *
        (divFunc W1 x0 (hybridPosterior c W2 WZ x0 i t u) -
         divFunc W2 x0 (hybridPosterior c W2 WZ x0 i t u)) ≤
      c.condDivF W1 x0 - c.condDivF W2 x0 := by
  rcases hdegZ with ⟨N, rfl⟩
  -- Apply Theorem 1's exact hybrid telescope at `j = 1` (swapping sign: `F_1 - F_2 = -(F_2 - F_1)`)
  have htel := (theorem1_hybrid_telescope c W2 W1 x0 hac2 hac1).1
  have hF12 : c.condDivF W1 x0 - c.condDivF W2 x0 =
      ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u1 : ContextOut Y2 Y1 n i,
        c.tDist.pmf t * contextProb c W2 W1 i t u1 *
          (divFunc W1 x0 (hybridPosterior c W2 W1 x0 i t u1) -
           divFunc W2 x0 (hybridPosterior c W2 W1 x0 i t u1)) := by
    have hneg : ∀ (i : Fin n) (t : Fin c.M2 × Fin c.KS) (u1 : ContextOut Y2 Y1 n i),
        -(c.tDist.pmf t * contextProb c W2 W1 i t u1 *
          (divFunc W2 x0 (hybridPosterior c W2 W1 x0 i t u1) -
           divFunc W1 x0 (hybridPosterior c W2 W1 x0 i t u1))) =
        c.tDist.pmf t * contextProb c W2 W1 i t u1 *
          (divFunc W1 x0 (hybridPosterior c W2 W1 x0 i t u1) -
           divFunc W2 x0 (hybridPosterior c W2 W1 x0 i t u1)) := fun _ _ _ => by ring
    calc c.condDivF W1 x0 - c.condDivF W2 x0 = -(c.condDivF W2 x0 - c.condDivF W1 x0) := by ring
      _ = -(∑ i, ∑ t, ∑ u1, _) := by rw [htel]
      _ = ∑ i, ∑ t, ∑ u1, _ := by simp_rw [← Finset.sum_neg_distrib, hneg]
  rw [hF12]
  -- Pointwise in `(i, t)`: `Z_{>i}` is generated from `Y_{1,>i}` via `N^{⊗ (n-i-1)}`,
  -- so for every `u = (y2p, zs)` with positive probability, `p_{t, u} = ∑_{y1s} w(y1s) p_{t, (y2p, y1s)}`!
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
  have hfactor : ∀ (y2p : PrefixOut Y2 i.1) (zs : SuffixOut Z n (i.1 + 1)) (x : Fin n → X),
      (contextDMC W2 (dmcComp W1 N) i).trans x (y2p, zs) =
      ∑ y1s : SuffixOut Y1 n (i.1 + 1),
        (contextDMC W2 W1 i).trans x (y2p, y1s) * (N.power (n - (i.1 + 1))).trans y1s zs := by
    intro y2p zs x
    simp only [contextDMC, DMC.power, dmcComp]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have h1 : ∀ y1s : SuffixOut Y1 n (i.1 + 1),
        (∏ j : Fin (n - (i.1 + 1)), W1.trans (x ⟨i.1 + 1 + j.1, by omega⟩) (y1s j)) *
        (∏ j : Fin (n - (i.1 + 1)), N.trans (y1s j) (zs j)) =
        ∏ j : Fin (n - (i.1 + 1)), (W1.trans (x ⟨i.1 + 1 + j.1, by omega⟩) (y1s j) * N.trans (y1s j) (zs j)) :=
      fun y1s => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    exact Fintype.prod_sum (fun (j : Fin (n - (i.1 + 1))) (a : Y1) =>
      W1.trans (x ⟨i.1 + 1 + j.1, by omega⟩) a * N.trans a (zs j))
  have hctx_rel : ∀ (y2p : PrefixOut Y2 i.1) (zs : SuffixOut Z n (i.1 + 1)),
      contextProb c W2 (dmcComp W1 N) i t (y2p, zs) =
      ∑ y1s : SuffixOut Y1 n (i.1 + 1),
        contextProb c W2 W1 i t (y2p, y1s) * (N.power (n - (i.1 + 1))).trans y1s zs := by
    intro y2p zs
    simp_rw [contextProb_eq_outDist, outDist_pmf, hfactor, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1s _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
  let φ : ProbDist X → ℝ := fun p => divFunc W1 x0 p - divFunc W2 x0 p
  have hφ_conv : ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p q : ProbDist X),
      φ (mixDist s hs0 hs1 p q) ≤ (1 - s) * φ p + s * φ q :=
    fun s hs0 hs1 p q => lemma1_lessNoisy_convex W1 W2 x0 hac1 hac2 hln s hs0 hs1 p q
  -- Apply `finite_jensen_probDist` at each `(y2p, zs)` and sum over `zs`!
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun y2p _ => ?_
  have hpt : ∀ zs : SuffixOut Z n (i.1 + 1),
      c.tDist.pmf t * contextProb c W2 (dmcComp W1 N) i t (y2p, zs) *
        φ (hybridPosterior c W2 (dmcComp W1 N) x0 i t (y2p, zs)) ≤
      ∑ y1s : SuffixOut Y1 n (i.1 + 1),
        c.tDist.pmf t * contextProb c W2 W1 i t (y2p, y1s) *
          (N.power (n - (i.1 + 1))).trans y1s zs *
          φ (hybridPosterior c W2 W1 x0 i t (y2p, y1s)) := by
    intro zs
    by_cases hp : contextProb c W2 (dmcComp W1 N) i t (y2p, zs) ≤ 0
    · have hp0 : contextProb c W2 (dmcComp W1 N) i t (y2p, zs) = 0 :=
        le_antisymm hp ((contextXiJoint c W2 (dmcComp W1 N) i t).fst.nonneg _)
      have hall0 : ∀ y1s : SuffixOut Y1 n (i.1 + 1),
          contextProb c W2 W1 i t (y2p, y1s) * (N.power (n - (i.1 + 1))).trans y1s zs = 0 := fun y1s => by
        have hnn : ∀ y1s', 0 ≤ contextProb c W2 W1 i t (y2p, y1s') * (N.power (n - (i.1 + 1))).trans y1s' zs := fun _ =>
          mul_nonneg ((contextXiJoint c W2 W1 i t).fst.nonneg _) ((N.power _).nonneg _ _)
        have hle := Finset.single_le_sum (fun y1s' _ => hnn y1s') (Finset.mem_univ y1s)
        rw [← hctx_rel y2p zs, hp0] at hle
        exact le_antisymm hle (hnn y1s)
      simp only [hp0, mul_zero, zero_mul]
      refine (Finset.sum_eq_zero fun y1s _ => ?_).ge
      rw [mul_assoc (c.tDist.pmf t), hall0 y1s, mul_zero, zero_mul]
    · push Not at hp
      set Pz := contextProb c W2 (dmcComp W1 N) i t (y2p, zs)
      let w : ProbDist (SuffixOut Y1 n (i.1 + 1)) :=
        { pmf := fun y1s => contextProb c W2 W1 i t (y2p, y1s) * (N.power (n - (i.1 + 1))).trans y1s zs / Pz
          nonneg := fun y1s => div_nonneg (mul_nonneg ((contextXiJoint c W2 W1 i t).fst.nonneg _)
            ((N.power _).nonneg _ _)) hp.le
          sum_one := by rw [← Finset.sum_div, ← hctx_rel y2p zs, div_self hp.ne'] }
      have hbar : (⟨fun xk => ∑ y1s : SuffixOut Y1 n (i.1 + 1), w.pmf y1s * (hybridPosterior c W2 W1 x0 i t (y2p, y1s)).pmf xk,
          fun xk => Finset.sum_nonneg fun y1s _ => mul_nonneg (w.nonneg y1s) ((hybridPosterior _ _ _ _ _ _ _).nonneg xk),
          by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (hybridPosterior _ _ _ _ _ _ _).sum_one, mul_one]; exact w.sum_one⟩ : ProbDist X) =
          hybridPosterior c W2 (dmcComp W1 N) x0 i t (y2p, zs) := by
        apply probDist_ext; intro xk; dsimp only
        have hrhs_post : (hybridPosterior c W2 (dmcComp W1 N) x0 i t (y2p, zs)).pmf xk =
            (∑ x : Fin n → X, if x i = xk then (c.condInputGivenT t).pmf x * (contextDMC W2 (dmcComp W1 N) i).trans x (y2p, zs) else 0) / Pz := by
          have hp' : 0 < (contextXiJoint c W2 (dmcComp W1 N) i t).fst.pmf (y2p, zs) := hp
          unfold hybridPosterior condDist; rw [dif_pos hp']; dsimp only
          rw [contextXiJoint_pmf c W2 (dmcComp W1 N) i t (y2p, zs) xk]; rfl
        rw [hrhs_post]
        have hterm : ∀ y1s : SuffixOut Y1 n (i.1 + 1),
            w.pmf y1s * (hybridPosterior c W2 W1 x0 i t (y2p, y1s)).pmf xk =
            ((∑ x : Fin n → X, if x i = xk then (c.condInputGivenT t).pmf x * (contextDMC W2 W1 i).trans x (y2p, y1s) else 0) *
              (N.power (n - (i.1 + 1))).trans y1s zs) / Pz := fun y1s => by
          by_cases h1 : 0 < contextProb c W2 W1 i t (y2p, y1s)
          · have h1p : (hybridPosterior c W2 W1 x0 i t (y2p, y1s)).pmf xk =
                (∑ x : Fin n → X, if x i = xk then (c.condInputGivenT t).pmf x * (contextDMC W2 W1 i).trans x (y2p, y1s) else 0) /
                  contextProb c W2 W1 i t (y2p, y1s) := by
              have h1' : 0 < (contextXiJoint c W2 W1 i t).fst.pmf (y2p, y1s) := h1
              unfold hybridPosterior condDist; rw [dif_pos h1']; dsimp only
              rw [contextXiJoint_pmf c W2 W1 i t (y2p, y1s) xk]; rfl
            rw [h1p]; simp only [w]; field_simp [hp.ne', h1.ne']
          · have h10 : contextProb c W2 W1 i t (y2p, y1s) = 0 :=
              le_antisymm (not_lt.mp h1) ((contextXiJoint c W2 W1 i t).fst.nonneg _)
            have hnum0 : (∑ x : Fin n → X, if x i = xk then (c.condInputGivenT t).pmf x * (contextDMC W2 W1 i).trans x (y2p, y1s) else 0) = 0 := by
              have hle : (∑ x : Fin n → X, if x i = xk then (c.condInputGivenT t).pmf x * (contextDMC W2 W1 i).trans x (y2p, y1s) else 0) ≤
                  contextProb c W2 W1 i t (y2p, y1s) := by
                rw [contextProb_eq_outDist, outDist_pmf]
                refine Finset.sum_le_sum fun x _ => ?_
                split_ifs
                · exact le_rfl
                · exact mul_nonneg ((c.condInputGivenT t).nonneg _) ((contextDMC _ _ _).nonneg _ _)
              exact le_antisymm (by linarith) (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact mul_nonneg ((c.condInputGivenT t).nonneg _) ((contextDMC _ _ _).nonneg _ _); exact le_rfl])
            simp [w, h10, hnum0]
        simp_rw [hterm, ← Finset.sum_div]
        congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x i = xk
        · simp only [hx, ↓reduceIte, hfactor, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y1s _ => by ring
        · simp [hx]
      have hj := finite_jensen_probDist φ hφ_conv w (fun y1s => hybridPosterior c W2 W1 x0 i t (y2p, y1s))
      dsimp only at hj
      rw [hbar] at hj
      calc c.tDist.pmf t * Pz * φ (hybridPosterior c W2 (dmcComp W1 N) x0 i t (y2p, zs))
          ≤ c.tDist.pmf t * Pz * ∑ y1s : SuffixOut Y1 n (i.1 + 1), w.pmf y1s * φ (hybridPosterior c W2 W1 x0 i t (y2p, y1s)) :=
            mul_le_mul_of_nonneg_left hj (mul_nonneg (c.tDist.nonneg t) hp.le)
        _ = ∑ y1s : SuffixOut Y1 n (i.1 + 1),
              c.tDist.pmf t * contextProb c W2 W1 i t (y2p, y1s) *
                (N.power (n - (i.1 + 1))).trans y1s zs *
                φ (hybridPosterior c W2 W1 x0 i t (y2p, y1s)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y1s _ => by simp only [w]; field_simp [hp.ne']
  calc (∑ zs : SuffixOut Z n (i.1 + 1), c.tDist.pmf t * contextProb c W2 (dmcComp W1 N) i t (y2p, zs) *
        φ (hybridPosterior c W2 (dmcComp W1 N) x0 i t (y2p, zs)))
      ≤ ∑ zs : SuffixOut Z n (i.1 + 1), ∑ y1s : SuffixOut Y1 n (i.1 + 1),
          c.tDist.pmf t * contextProb c W2 W1 i t (y2p, y1s) *
            (N.power (n - (i.1 + 1))).trans y1s zs *
            φ (hybridPosterior c W2 W1 x0 i t (y2p, y1s)) := Finset.sum_le_sum fun zs _ => hpt zs
    _ = ∑ y1s : SuffixOut Y1 n (i.1 + 1),
          c.tDist.pmf t * contextProb c W2 W1 i t (y2p, y1s) *
            φ (hybridPosterior c W2 W1 x0 i t (y2p, y1s)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1s _ => ?_
        have h1 : ∀ zs, c.tDist.pmf t * contextProb c W2 W1 i t (y2p, y1s) *
            (N.power (n - (i.1 + 1))).trans y1s zs * φ (hybridPosterior c W2 W1 x0 i t (y2p, y1s)) =
            (c.tDist.pmf t * contextProb c W2 W1 i t (y2p, y1s) * φ (hybridPosterior c W2 W1 x0 i t (y2p, y1s))) *
              (N.power (n - (i.1 + 1))).trans y1s zs := fun _ => by ring
        simp_rw [h1, ← Finset.mul_sum, (N.power _).sum_one, mul_one]

private lemma condDivF_eq_lemma4_form {X Y1 Y2 Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y1] [Fintype Y2] [Fintype Y]
    (x0 : X) (W : DMC X Y) {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    let P_TX : ProbDist ((Fin c.M2 × Fin c.KS) × (Fin n → X)) :=
      { pmf := fun p => c.tDist.pmf p.1 * (c.condInputGivenT p.1).pmf p.2
        nonneg := fun p => mul_nonneg (c.tDist.nonneg _) ((c.condInputGivenT _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (c.condInputGivenT _).sum_one, mul_one]; exact c.tDist.sum_one }
    let PY : ProbDist ((Fin c.M2 × Fin c.KS) × (Fin n → Y)) :=
      { pmf := fun ty => ∑ x, P_TX.pmf (ty.1, x) * (W.power n).trans x ty.2
        nonneg := fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (P_TX.nonneg _) ((W.power n).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ t', (∑ y, ∑ x, P_TX.pmf (t', x) * (W.power n).trans x y) = ∑ x, P_TX.pmf (t', x) := fun t' => by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one]
          simp_rw [h1]; rw [← Fintype.sum_prod_type]; exact P_TX.sum_one }
    (∑ t : Fin c.M2 × Fin c.KS,
      (PY.map Prod.fst).pmf t * klNats (condDistSnd PY t) (Bridge.iidDist (dmcRow W x0) n)) =
    c.condDivF W x0 := by
  intro P_TX PY
  unfold StochBCCode.condDivF
  refine Finset.sum_congr rfl fun t _ => ?_
  have hfst : (PY.map Prod.fst).pmf t = c.tDist.pmf t := by
    rw [← fst_pmf_eq_map]; simp only [ProbDist.fst, PY, P_TX]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one, ← Finset.mul_sum, (c.condInputGivenT t).sum_one, mul_one]
  rw [hfst]
  by_cases ht : c.tDist.pmf t ≤ 0
  · have ht0 := le_antisymm ht (c.tDist.nonneg t); simp [ht0]
  · push Not at ht
    congr 1; congr 1; apply probDist_ext; intro y
    have ht' : 0 < (PY.map Prod.fst).pmf t := by rwa [hfst]
    rw [condDistSnd_pmf PY t ht' y, hfst]
    simp only [PY, P_TX, StochBCCode.condOutGivenT, outDist_pmf]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    field_simp [ht.ne']

/-- Specialization of Lemma 4 to a `StochBCCode`, matching `theorem5_jensen_hybrid_code`'s exact signature! -/
theorem lemma4_backward_induction_code
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hdeg : StochDegraded W1 W2) (hln : LessNoisy W1 WZ)
    {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    ∑ i : Fin n, ∑ t : Fin c.M2 × Fin c.KS, ∑ u : ContextOut Y2 Z n i,
      c.tDist.pmf t * contextProb c W2 WZ i t u *
        (divFunc W1 x0 (hybridPosterior c W2 WZ x0 i t u) -
         divFunc W2 x0 (hybridPosterior c W2 WZ x0 i t u)) ≤
      c.condDivF W1 x0 - c.condDivF W2 x0 := by
  let P_TX : ProbDist ((Fin c.M2 × Fin c.KS) × (Fin n → X)) :=
    { pmf := fun p => c.tDist.pmf p.1 * (c.condInputGivenT p.1).pmf p.2
      nonneg := fun p => mul_nonneg (c.tDist.nonneg _) ((c.condInputGivenT _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (c.condInputGivenT _).sum_one, mul_one]; exact c.tDist.sum_one }
  have hmain := lemma4_backward_induction W1 W2 WZ x0 hac1 hac2 hdeg hln P_TX
  dsimp only at hmain
  rw [condDivF_eq_lemma4_form x0 W1 c, condDivF_eq_lemma4_form x0 W2 c] at hmain
  refine le_trans ?_ hmain
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  let Pctx : ProbDist (((Fin c.M2 × Fin c.KS) × ContextOut Y2 Z n i) × X) :=
    { pmf := fun p => ∑ x : Fin n → X, if x i = p.2 then P_TX.pmf (p.1.1, x) * (contextDMC W2 WZ i).trans x p.1.2 else 0
      nonneg := fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact mul_nonneg (P_TX.nonneg _) ((contextDMC W2 WZ i).nonneg _ _); exact le_rfl]
      sum_one := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have h1 : ∀ t' u', (∑ a : X, ∑ x : Fin n → X, if x i = a then P_TX.pmf (t', x) * (contextDMC W2 WZ i).trans x u' else 0) =
            ∑ x : Fin n → X, P_TX.pmf (t', x) * (contextDMC W2 WZ i).trans x u' := fun t' u' => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by simp
        simp_rw [h1]
        have h2 : ∀ t', (∑ u', ∑ x, P_TX.pmf (t', x) * (contextDMC W2 WZ i).trans x u') = ∑ x, P_TX.pmf (t', x) := fun t' => by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (contextDMC W2 WZ i).sum_one, mul_one]
        simp_rw [h2]; rw [← Fintype.sum_prod_type]; exact P_TX.sum_one }
  have hmarg : (Pctx.map Prod.fst).pmf (t, u) = c.tDist.pmf t * contextProb c W2 WZ i t u := by
    rw [← fst_pmf_eq_map, contextProb_eq_outDist, outDist_pmf]; simp only [ProbDist.fst, Pctx, P_TX]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hmarg]
  by_cases hp : c.tDist.pmf t * contextProb c W2 WZ i t u ≤ 0
  · have hp0 := le_antisymm hp (mul_nonneg (c.tDist.nonneg t) ((contextXiJoint c W2 WZ i t).fst.nonneg _))
    rw [hp0, zero_mul, zero_mul]
  · push Not at hp
    have ht_pos : 0 < c.tDist.pmf t := by
      by_contra h; push Not at h
      have h0 := le_antisymm h (c.tDist.nonneg t); rw [h0, zero_mul] at hp; linarith
    have hu_pos : 0 < contextProb c W2 WZ i t u := by
      by_contra h; push Not at h
      have h0 := le_antisymm h ((contextXiJoint c W2 WZ i t).fst.nonneg _)
      rw [h0, mul_zero] at hp; linarith
    have hp' : 0 < (Pctx.map Prod.fst).pmf (t, u) := by rwa [hmarg]
    have hpost : hybridPosterior c W2 WZ x0 i t u = condDistSnd Pctx (t, u) := by
      classical
      apply probDist_ext; intro xk
      have hu_pos' : 0 < (contextXiJoint c W2 WZ i t).fst.pmf u := hu_pos
      unfold hybridPosterior condDist; rw [dif_pos hu_pos']; dsimp only
      rw [condDistSnd_pmf Pctx (t, u) hp' xk, hmarg]
      rw [contextXiJoint_pmf c W2 WZ i t u xk]; simp only [Pctx, P_TX]
      have h1 : (∑ x : Fin n → X, if x i = xk then c.tDist.pmf t * (c.condInputGivenT t).pmf x * (contextDMC W2 WZ i).trans x u else 0) =
          c.tDist.pmf t * ∑ x : Fin n → X, if x i = xk then (c.condInputGivenT t).pmf x * (contextDMC W2 WZ i).trans x u else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [h1]; change _ / contextProb c W2 WZ i t u = _; field_simp [ht_pos.ne', hu_pos.ne']
    rw [hpost]

end Theorem5Jensen

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
