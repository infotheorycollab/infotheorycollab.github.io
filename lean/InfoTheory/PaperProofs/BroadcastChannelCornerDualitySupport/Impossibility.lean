import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Secrecy
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCornerTheorem
import InfoTheory.Bridge.MethodOfTypes

/-!
# Theorem 5 (`thm:impossibility`): Impossibility of $K$-Degraded Auxiliary-Receiver Corner Improvements

For any finite DMBC `W` and any finite-alphabet channel `WJ : DMC (RowClass W) J` fed by
`K = kappa W X` (so `J - K - X - (Y₁, Y₂)` is Markov), defines:
- `chJ W WJ := dmcPrecomp WJ (kappa W)`;
- `f2JFunc W WJ q := (marginalSnd W).mutualInfo q - (chJ W WJ).mutualInfo q`;
- `GJFunc W WJ q := f2JFunc W WJ q - convexEnv (f2JFunc W WJ) q`.

Proves:
- **Part (a)** (`k_degraded_outer_bound`):
  `cornerCap W ≤ sSup { v | ∃ p ∈ capAchievingSet W, v = concaveEnv (GJFunc W WJ) p }`.
- **Part (b)** (`k_degraded_impossibility`):
  For every `p : ProbDist X`, `gFunc W p = concaveEnv (GKFunc W) p ≤ concaveEnv (GJFunc W WJ) p`,
  and consequently intersecting with `cornerUV W` never yields a tighter bound:
  `sSup { v | ∃ p ∈ capAchievingSet W, v = min (min (gFunc W p) (DFunc W p)) (concaveEnv (GJFunc W WJ) p) } = cornerUV W`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- The composed channel `X → K → J` induced by feeding `K = kappa W X` into `WJ`. -/
noncomputable def chJ {X Y₁ Y₂ J : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) : DMC X J :=
  dmcPrecomp WJ (kappa W)

/-- `f_{2J}(q) = I(X; Y₂)_q - I(X; J)_q`. -/
noncomputable def f2JFunc {X Y₁ Y₂ J : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) (q : ProbDist X) : ℝ :=
  (marginalSnd W).mutualInfo q - (chJ W WJ).mutualInfo q

/-- `G_J(q) = f_{2J}(q) - Vex(f_{2J})(q)`. -/
noncomputable def GJFunc {X Y₁ Y₂ J : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) (q : ProbDist X) : ℝ :=
  f2JFunc W WJ q - convexEnv (f2JFunc W WJ) q

/-- Continuous vector extension of `f2JFunc` on `X → ℝ`. -/
noncomputable def f2JVec {X Y₁ Y₂ J : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) (p : X → ℝ) : ℝ :=
  dmcMIVec (marginalSnd W) p - dmcMIVec (chJ W WJ) p

lemma continuous_f2JVec {X Y₁ Y₂ J : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) :
    Continuous (f2JVec W WJ) :=
  (continuous_dmcMIVec _).sub (continuous_dmcMIVec _)

lemma f2JVec_toVec {X Y₁ Y₂ J : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) (q : ProbDist X) :
    f2JVec W WJ (toVec q) = f2JFunc W WJ q := by
  unfold f2JVec f2JFunc; rw [dmcMIVec_toVec, dmcMIVec_toVec]

/-- Variational upper bound for `GJFunc`: for any `V - X - (Y₂, J)`,
`I(V; Y₂) - I(V; J) ≤ GJFunc W WJ P.snd`. -/
lemma variational_f2J_le_GJFunc {V X Y₁ Y₂ J : Type*}
    [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) (P : ProbDist (V × X)) :
    mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint P).map fun z => (z.1.1, z.2)) -
    mutualInfo (((dmcPrecomp (chJ W WJ) Prod.snd).joint P).map fun z => (z.1.1, z.2)) ≤
      GJFunc W WJ P.snd := by
  classical
  rw [mi_aux_channel_eq_sub_sum (marginalSnd W) P, mi_aux_channel_eq_sub_sum (chJ W WJ) P]
  unfold GJFunc convexEnv
  have hf2J_snd : (marginalSnd W).mutualInfo P.snd - (chJ W WJ).mutualInfo P.snd = f2JFunc W WJ P.snd := rfl
  have hbdd : BddAbove (Set.range fun u => -f2JFunc W WJ u) :=
    (bddAbove_of_continuous_on_simplex (f := fun u => -f2JFunc W WJ u)
      (continuous_f2JVec W WJ).neg (fun u => by simp [f2JVec_toVec])).1
  let e := Fintype.equivFin V
  let w : Fin (Fintype.card V) → ℝ := fun i => P.fst.pmf (e.symm i)
  let q : Fin (Fintype.card V) → ProbDist X := fun i =>
    if h : 0 < P.fst.pmf (e.symm i) then condDist P (e.symm i) h else P.snd
  have hw0 : ∀ i, 0 ≤ w i := fun i => P.fst.nonneg _
  have hw1 : ∑ i, w i = 1 := by
    rw [← P.fst.sum_one]
    exact Finset.sum_nbij (fun i => e.symm i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.symm.injective h) (fun v _ => ⟨e v, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have hmean : ∀ x, ∑ i, w i * (q i).pmf x = P.snd.pmf x := fun x => by
    unfold ProbDist.snd
    refine Finset.sum_nbij (fun i => e.symm i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.symm.injective h) (fun v _ => ⟨e v, Finset.mem_univ _, by simp⟩) fun i _ => ?_
    by_cases hv : 0 < P.fst.pmf (e.symm i)
    · simp only [w, q, hv, ↓reduceDIte, condDist]; field_simp [ne_of_gt hv]
    · have hv0 : P.fst.pmf (e.symm i) = 0 := le_antisymm (not_lt.1 hv) (P.fst.nonneg _)
      have hpx0 : P.pmf (e.symm i, x) = 0 := by
        have hle : P.pmf (e.symm i, x) ≤ P.fst.pmf (e.symm i) := by
          unfold ProbDist.fst; exact Finset.single_le_sum (fun x' _ => P.nonneg _) (Finset.mem_univ x)
        linarith [P.nonneg (e.symm i, x)]
      simp [w, hv0, hpx0]
  have hle := convexComb_le_concaveEnv hbdd P.snd w q hw0 hw1 hmean
  have hsum_eq : ∑ i, w i * (-f2JFunc W WJ (q i)) =
      (∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (chJ W WJ).mutualInfo (condDist P v h) else 0) -
      (∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (marginalSnd W).mutualInfo (condDist P v h) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nbij (fun i => e.symm i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.symm.injective h) (fun v _ => ⟨e v, Finset.mem_univ _, by simp⟩) fun i _ => ?_
    by_cases hv : 0 < P.fst.pmf (e.symm i)
    · simp only [w, q, hv, ↓reduceDIte, f2JFunc]; ring
    · have hv0 : P.fst.pmf (e.symm i) = 0 := le_antisymm (not_lt.1 hv) (P.fst.nonneg _)
      simp [w, hv, hv0]
  linarith

open scoped Classical in
/-- Continuity of `GJFunc W WJ` on `simplex X`. -/
lemma continuousOn_GJFunc {X Y₁ Y₂ J : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) :
    ContinuousOn (fun v : X → ℝ => if hv : v ∈ simplex X then GJFunc W WJ (ofSimplex hv) else 0) (simplex X) := by
  have hc1 : ContinuousOn (f2JVec W WJ) (simplex X) := (continuous_f2JVec W WJ).continuousOn
  have hc2 := continuousOn_concaveEnv (f := fun u => -f2JFunc W WJ u)
    (continuous_f2JVec W WJ).neg (fun u => by simp [f2JVec_toVec])
  refine (hc1.add hc2).congr fun v hv => ?_
  simp only [Pi.add_apply, hv, ↓reduceDIte, GJFunc, convexEnv, ← f2JVec_toVec W WJ (ofSimplex hv), toVec_ofSimplex]
  ring

/-! ### Part (b): Dominance `g(p) = Cav(G_K)(p) ≤ Cav(G_J)(p)` -/

/-- Pointwise dominance `GKFunc W q ≤ GJFunc W WJ q` via data processing `V - K - J`. -/
lemma GKFunc_le_GJFunc {X Y₁ Y₂ J : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) (q : ProbDist X) :
    GKFunc W q ≤ GJFunc W WJ q := by
  classical
  -- Attain G_K(q) via Carathéodory on -f2KFunc W: q = ∑ α_v r_v
  obtain ⟨s, α, r, _, hα0, hα1, hmean, hconc⟩ :=
    caratheodory_concaveEnv_card (f := fun u => -f2KFunc W u)
      (continuous_f2KVec W).neg (fun u => by simp [f2KVec_toVec]) q
  let P : ProbDist (Fin s × X) :=
    { pmf := fun vx => α vx.1 * (r vx.1).pmf vx.2
      nonneg := fun vx => mul_nonneg (hα0 vx.1) ((r vx.1).nonneg vx.2)
      sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (r _).sum_one, mul_one]; exact hα1 }
  have hP_fst : P.fst.pmf = α := by
    funext v; simp only [ProbDist.fst, P, ← Finset.mul_sum, (r v).sum_one, mul_one]
  have hP_snd : P.snd = q := by
    refine probDist_eq_of_toVec ?_; funext x; simp only [toVec, ProbDist.snd, P]; exact hmean x
  have hP_cond : ∀ v, (hv : 0 < P.fst.pmf v) → condDist P v hv = r v := fun v hv => by
    refine probDist_eq_of_toVec ?_; funext x
    have hαv : 0 < α v := hP_fst ▸ hv
    simp only [toVec, condDist, P, hP_fst]; field_simp [ne_of_gt hαv]
  -- Evaluate I(V; Y₂) - I(V; K) = GKFunc W q
  have hIY2 : mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint P).map fun z => (z.1.1, z.2)) =
      (marginalSnd W).mutualInfo q - ∑ v, α v * (marginalSnd W).mutualInfo (r v) := by
    rw [mi_aux_channel_eq_sub_sum, hP_snd]
    congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 < P.fst.pmf v
    · rw [dite_eq_left hv, hP_cond v hv, hP_fst]
    · have hα0v : α v = 0 := le_antisymm (not_lt.1 (hP_fst ▸ hv)) (hα0 v)
      rw [dite_eq_right hv, hα0v, zero_mul]
  have hIK : mutualInfo (P.map fun t => (t.1, kappa W t.2)) =
      shannonEntropy (q.map (kappa W)) - ∑ v, α v * shannonEntropy ((r v).map (kappa W)) := by
    have hI : mutualInfo (P.map fun t => (t.1, kappa W t.2)) =
        shannonEntropy ((P.map fun t => (t.1, kappa W t.2)).snd) -
        condEntropy ((P.map fun t => (t.1, kappa W t.2)).map Prod.swap) := by
      unfold mutualInfo condEntropy; rw [shannonEntropy_swap, snd_map_swap]; ring
    rw [hI, condEntropy_eq_sum_condDist]
    have hsndK : (P.map fun t => (t.1, kappa W t.2)).snd = q.map (kappa W) := by
      rw [← hP_snd, probDist_snd_eq_map, probDist_snd_eq_map, map_comp_eq, map_comp_eq]; rfl
    have hfstK : (P.map fun t => (t.1, kappa W t.2)).fst = P.fst := by
      rw [probDist_fst_eq_map, probDist_fst_eq_map, map_comp_eq]; rfl
    rw [hsndK]; congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 < P.fst.pmf v
    · have hv' : 0 < (P.map fun t => (t.1, kappa W t.2)).fst.pmf v := hfstK ▸ hv
      rw [dite_eq_left hv', hfstK, hP_fst]; congr 2
      refine probDist_eq_of_toVec ?_; funext k
      simp only [toVec, condDist, hfstK, hP_fst]
      simp only [ProbDist.map, P]
      rw [Finset.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single v]
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hk : kappa W x = k
        · simp only [hk, ↓reduceIte]; have hαv : 0 < α v := hP_fst ▸ hv; field_simp [ne_of_gt hαv]
        · simp [hk]
      · intro v' _ hv''; refine Finset.sum_eq_zero fun x _ => by simp [hv'']
      · simp
    · have hv' : ¬ 0 < (P.map fun t => (t.1, kappa W t.2)).fst.pmf v := fun h => hv (hfstK ▸ h)
      have hα0v : α v = 0 := le_antisymm (not_lt.1 (hP_fst ▸ hv)) (hα0 v); simp [hv', hα0v]
  have hGK_eq : GKFunc W q =
      mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint P).map fun z => (z.1.1, z.2)) -
      mutualInfo (P.map fun t => (t.1, kappa W t.2)) := by
    rw [hIY2, hIK]; unfold GKFunc convexEnv; rw [hconc]
    have hneg : ∑ v, α v * (-f2KFunc W (r v)) = -∑ v, α v * f2KFunc W (r v) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    have hsplit : ∑ v, α v * f2KFunc W (r v) =
        (∑ v, α v * (marginalSnd W).mutualInfo (r v)) - (∑ v, α v * shannonEntropy ((r v).map (kappa W))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by unfold f2KFunc; ring
    rw [hneg, hsplit]; unfold f2KFunc; linarith
  -- Data processing: I(V; J) ≤ I(V; K) because V - K - J is Markov!
  have hdpi : mutualInfo (((dmcPrecomp (chJ W WJ) Prod.snd).joint P).map fun z => (z.1.1, z.2)) ≤
      mutualInfo (P.map fun t => (t.1, kappa W t.2)) := by
    let PK : ProbDist (Fin s × RowClass W) := P.map fun t => (t.1, kappa W t.2)
    have hmap : ((dmcPrecomp (chJ W WJ) Prod.snd).joint P).map (fun z => (z.1.1, z.2)) =
        ((dmcPrecomp WJ Prod.snd).joint PK).map fun z => (z.1.1, z.2) := by
      refine probDist_eq_of_toVec ?_; funext ⟨v, j⟩
      simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, chJ, PK]
      have hlhs : ∑ z : (Fin s × X) × J, (if (z.1.1, z.2) = (v, j) then P.pmf z.1 * WJ.trans (kappa W z.1.2) z.2 else 0) =
          ∑ x : X, P.pmf (v, x) * WJ.trans (kappa W x) j := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single j]; · simp
          · intro j' _ hj'; simp [hj']
          · simp
        · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j' _ => by simp [hv']
        · simp
      have hrhs : ∑ z : (Fin s × RowClass W) × J,
            (if (z.1.1, z.2) = (v, j) then
              (∑ vx : Fin s × X, if (vx.1, kappa W vx.2) = z.1 then P.pmf vx else 0) * WJ.trans z.1.2 z.2
            else 0) = ∑ x : X, P.pmf (v, x) * WJ.trans (kappa W x) j := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single v]
        · have hinner : ∀ k : RowClass W,
              ∑ j' : J, (if (v, j') = (v, j) then
                (∑ vx : Fin s × X, if (vx.1, kappa W vx.2) = (v, k) then P.pmf vx else 0) * WJ.trans k j'
              else 0) = (∑ x : X, if kappa W x = k then P.pmf (v, x) * WJ.trans (kappa W x) j else 0) := fun k => by
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, Finset.sum_mul, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single v]
              · refine Finset.sum_congr rfl fun x _ => by
                  by_cases hk : kappa W x = k <;> simp [hk]
              · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => by simp [hv']
              · simp
            · intro j' _ hj'; simp [hj']
            · simp
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (kappa W x)]; · simp
          · intro k _ hk; simp [hk.symm]
          · simp
        · intro v' _ hv'; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j' _ => by simp [hv']
        · simp
      convert hlhs.trans hrhs.symm
    rw [hmap]
    let JPK := (dmcPrecomp WJ Prod.snd).joint PK
    have hmarkov : condMutualInfo (JPK.map fun z => (z.1.1, z.2, z.1.2)) = 0 :=
      condMutualInfo_channel_markov WJ PK
    have hnn : 0 ≤ condMutualInfo (JPK.map fun z => (z.1.1, z.1.2, z.2)) := condMutualInfo_nonneg _
    have hPK_eq : PK = JPK.map fun z => (z.1.1, z.1.2) := by
      refine probDist_eq_of_toVec ?_; funext ⟨v, k⟩
      simp only [toVec, ProbDist.map, JPK, DMC.joint, dmcPrecomp]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (v, k)]
      · simp [← Finset.mul_sum, WJ.sum_one]
      · intro vk _ hvk; refine Finset.sum_eq_zero fun j _ => by simp [hvk]
      · simp
    change mutualInfo (JPK.map fun z => (z.1.1, z.2)) ≤ mutualInfo PK
    rw [hPK_eq]
    unfold mutualInfo
    unfold condMutualInfo at hmarkov hnn
    simp only [probDist_fst_eq_map, probDist_snd_eq_map, map_comp_eq, Function.comp_def] at hmarkov hnn ⊢
    have e1 : shannonEntropy (JPK.map fun z => (z.1.1, z.2, z.1.2)) =
        shannonEntropy (JPK.map fun z => (z.1.1, z.1.2, z.2)) := by
      let e : Fin s × J × RowClass W ≃ Fin s × RowClass W × J :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e2 : shannonEntropy (JPK.map fun z => (z.2, z.1.2)) =
        shannonEntropy (JPK.map fun z => (z.1.2, z.2)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    linarith
  have hvar := variational_f2J_le_GJFunc W WJ P
  rw [hP_snd] at hvar
  linarith

/-- **Theorem 5(b) (`thm:impossibility`)**: Dominance by the UV `g`-term:
for every `p : ProbDist X`, `gFunc W p = concaveEnv (GKFunc W) p ≤ concaveEnv (GJFunc W WJ) p`,
and intersecting with `cornerUV W` never yields a tighter bound. -/
theorem k_degraded_impossibility {X Y₁ Y₂ J : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) :
    (∀ p : ProbDist X, gFunc W p ≤ concaveEnv (GJFunc W WJ) p) ∧
    sSup { v : ℝ | ∃ p ∈ capAchievingSet W,
      v = min (min (gFunc W p) (DFunc W p)) (concaveEnv (GJFunc W WJ) p) } = cornerUV W := by
  have hdom : ∀ p : ProbDist X, gFunc W p ≤ concaveEnv (GJFunc W WJ) p := fun p => by
    rw [← ((corner_duality_part_a W).2.2.1 p).2]
    -- Monotonicity of concaveEnv from GKFunc_le_GJFunc
    have hbdd : BddAbove { v : ℝ | ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
        v = ∑ j, w j * GJFunc W WJ (q j) } := by
      have hcont := continuousOn_GJFunc W WJ
      obtain ⟨M, hM⟩ := ((isCompact_simplex X).image_of_continuousOn hcont).bddAbove
      refine ⟨M, ?_⟩
      rintro _ ⟨r, w, q, hw0, hw1, _, rfl⟩
      have h1 : ∑ j, w j * GJFunc W WJ (q j) ≤ ∑ j, w j * M :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (hM ⟨toVec (q j), toVec_mem_simplex (q j), by simp [toVec_mem_simplex, ofSimplex_toVec]⟩) (hw0 j)
      rw [← Finset.sum_mul, hw1, one_mul] at h1; exact h1
    unfold concaveEnv
    refine csSup_le ⟨GKFunc W p, 1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩ ?_
    rintro _ ⟨r, w, q, hw0, hw1, hmean, rfl⟩
    have h1 : ∑ j, w j * GKFunc W (q j) ≤ ∑ j, w j * GJFunc W WJ (q j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (GKFunc_le_GJFunc W WJ (q j)) (hw0 j)
    exact h1.trans (le_csSup hbdd ⟨r, w, q, hw0, hw1, hmean, rfl⟩)
  refine ⟨hdom, ?_⟩
  rw [corner_duality_part_b W]
  congr 1; ext v; simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    exact min_eq_left ((min_le_left _ _).trans (hdom p))
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    exact (min_eq_left ((min_le_left _ _).trans (hdom p))).symm


end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
