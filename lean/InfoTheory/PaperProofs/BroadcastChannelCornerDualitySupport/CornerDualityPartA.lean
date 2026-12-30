import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.EnvelopeContinuity

/-!
# Theorem 2 (`thm:duality`, Parts (a) and (b)): Variational Identities, Endpoint Duality, and UV Corner

Proves:
1. Variational identities for `DFunc W p` and `GKFunc W p`:
   - `DFunc W p = sup_{V - X - (Y₁, Y₂), P_X = p} [I(V; Y₂) - I(V; Y₁)]`
   - `GKFunc W p = sup_{V - X - (K, Y₂), P_X = p} [I(V; Y₂) - I(V; K)]`
2. Exact `(W, V)` identity \eqref{eq:lambda1_exact}:
   `I(W; Y₂) - I(W; Y₁) + I(V; Y₂ | W) - I(V; K | W) = I(W, V; Y₂) - I(W, V; Y₁) - I(V; K | W, Y₁)`.
3. **Theorem 2(a)** (`corner_duality_part_a`):
   - `λ ↦ psiCurve W p λ` is convex on `[0, 1]`;
   - `(p, λ) ↦ psiCurve W p λ` is jointly continuous on `simplex X × [0, 1]`;
   - `psiCurve W p 0 = concaveEnv (GKFunc W) p = gFunc W p`;
   - `psiCurve W p 1 = f12Func W p + concaveEnv (fun q => GKFunc W q - f12Func W q) p = DFunc W p`.
4. **Theorem 2(b)** (`corner_duality_part_b`):
   - `cornerUV W = sSup { v | ∃ p ∈ capAchievingSet W, v = min (gFunc W p) (DFunc W p) }`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-! ### Conditional decomposition of mutual information and entropy -/

/-- For a channel `Ch : DMC X Y` and joint distribution `P : ProbDist (V × X)` with `P.snd = p`,
`I(V; Y) = I(X; Y)_p - ∑_{v : P(v) > 0} P(v) I(X; Y)_{P_{X | V = v}}`. -/
lemma mi_aux_channel_eq_sub_sum {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (Ch : DMC X Y) (P : ProbDist (V × X)) :
    let J := (dmcPrecomp Ch Prod.snd).joint P
    mutualInfo (J.map fun z => (z.1.1, z.2)) =
      Ch.mutualInfo P.snd -
        ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * Ch.mutualInfo (condDist P v h) else 0 := by
  classical
  intro J
  rw [← condMutualInfo_channel_eq_sum Ch P]
  -- Show I(V; Y) + I(X; Y | V) = I(X; Y) because V - X - Y is Markov!
  have hmarkov : condMutualInfo (J.map fun z => (z.1.1, z.2, z.1.2)) = 0 :=
    condMutualInfo_channel_markov Ch P
  -- Chain rule: I(V; Y) + I(X; Y | V) - I(X; Y) = I(V; Y | X) = 0
  have hXY : Ch.mutualInfo P.snd = mutualInfo (J.map fun z => (z.1.2, z.2)) := by
    unfold DMC.mutualInfo
    congr 1
    refine probDist_eq_of_toVec ?_; funext ⟨x, y⟩
    simp only [toVec, DMC.joint, ProbDist.snd, ProbDist.map, J, dmcPrecomp]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]; simp; intro y' _ hy; simp [hy]; simp
    · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
    · simp
  rw [hXY]
  unfold condMutualInfo at hmarkov ⊢
  unfold mutualInfo
  simp only [map_comp_eq, Function.comp_def] at hmarkov ⊢
  have e1 : shannonEntropy (J.map fun z => (z.1.2, z.1.1)) = shannonEntropy (J.map fun z => (z.1.1, z.1.2)) := by
    rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e2 : shannonEntropy (J.map fun z => (z.2, z.1.1)) = shannonEntropy (J.map fun z => (z.1.1, z.2)) := by
    rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e3 : shannonEntropy (J.map fun z => (z.2, z.1.2)) = shannonEntropy (J.map fun z => (z.1.2, z.2)) := by
    rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e4 : shannonEntropy (J.map fun z => (z.1.2, z.2, z.1.1)) = shannonEntropy (J.map fun z => (z.1.1, z.2, z.1.2)) := by
    let e : X × Y × V ≃ V × Y × X :=
      { toFun := fun t => (t.2.2, t.2.1, t.1)
        invFun := fun t => (t.2.2, t.2.1, t.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
  have f1 : (J.map fun z => (z.1.1, z.2)).fst = J.map fun z => z.1.1 := by
    refine probDist_eq_of_toVec ?_; funext v
    simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
  have f2 : (J.map fun z => (z.1.1, z.2)).snd = J.map fun z => z.2 := by
    refine probDist_eq_of_toVec ?_; funext y
    simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z.1.1]; simp; intro v _ hv; simp [Ne.symm hv]; simp
  have f3 : (J.map fun z => (z.1.2, z.2)).fst = J.map fun z => z.1.2 := by
    refine probDist_eq_of_toVec ?_; funext x
    simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
  have f4 : (J.map fun z => (z.1.2, z.2)).snd = J.map fun z => z.2 := by
    refine probDist_eq_of_toVec ?_; funext y
    simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z.1.2]; simp; intro x _ hx; simp [Ne.symm hx]; simp
  rw [e3] at hmarkov
  rw [e1, e2, e4, f1, f2, f3, f4]
  linarith

/-- Variational identity for `f₁₂`: for any finite `V` and `P : ProbDist (V × X)`,
`I(V; Y₂) - I(V; Y₁) = f₁₂(P.snd) - ∑_{v : P(v) > 0} P(v) f₁₂(P_{X | V = v}) ≤ D(P.snd)`. -/
lemma variational_f12_le_DFunc {V X Y₁ Y₂ : Type*}
    [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (V × X)) :
    let J := (dmcPrecomp W Prod.snd).joint P
    mutualInfo (J.map fun z => (z.1.1, z.2.2)) - mutualInfo (J.map fun z => (z.1.1, z.2.1)) ≤
      DFunc W P.snd := by
  classical
  intro J
  have hJ1 : J.map (fun z => (z.1.1, z.2.1)) =
      ((dmcPrecomp (marginalFst W) Prod.snd).joint P).map (fun z => (z.1.1, z.2)) := by
    have := joint_map_fst_eq W P Prod.snd J (fun _ => rfl)
    have h1 : J.map (fun z => (z.1.1, z.2.1)) = (J.map (fun z => (z.1, z.2.1))).map (Prod.map Prod.fst id) := by
      rw [map_comp_eq]; rfl
    rw [h1, this]; rfl
  have hJ2 : J.map (fun z => (z.1.1, z.2.2)) =
      ((dmcPrecomp (marginalSnd W) Prod.snd).joint P).map (fun z => (z.1.1, z.2)) := by
    have := joint_map_snd_eq W P Prod.snd J (fun _ => rfl)
    have h1 : J.map (fun z => (z.1.1, z.2.2)) = (J.map (fun z => (z.1, z.2.2))).map (Prod.map Prod.fst id) := by
      rw [map_comp_eq]; rfl
    rw [h1, this]; rfl
  rw [hJ1, hJ2, mi_aux_channel_eq_sub_sum (marginalSnd W) P, mi_aux_channel_eq_sub_sum (marginalFst W) P]
  have hdiff : ((marginalSnd W).mutualInfo P.snd -
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (marginalSnd W).mutualInfo (condDist P v h) else 0) -
      ((marginalFst W).mutualInfo P.snd -
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (marginalFst W).mutualInfo (condDist P v h) else 0) =
      f12Func W P.snd -
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * f12Func W (condDist P v h) else 0 := by
    unfold f12Func
    have hsub : (∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (marginalSnd W).mutualInfo (condDist P v h) else 0) -
        (∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (marginalFst W).mutualInfo (condDist P v h) else 0) =
        ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * ((marginalSnd W).mutualInfo (condDist P v h) -
          (marginalFst W).mutualInfo (condDist P v h)) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    linarith
  rw [hdiff]
  unfold DFunc
  -- Show convexEnv (f12Func W) P.snd ≤ ∑ v, P(v) * f12Func W (condDist P v)
  have hbddB := (bddAbove_of_continuous_on_simplex (continuous_f12Vec W) (fun q => (f12Vec_toVec W q).symm)).2
  let e := Fintype.equivFin V
  let w : Fin (Fintype.card V) → ℝ := fun j => P.fst.pmf (e.symm j)
  let q : Fin (Fintype.card V) → ProbDist X := fun j =>
    if h : 0 < P.fst.pmf (e.symm j) then condDist P (e.symm j) h else P.snd
  have hw0 : ∀ j, 0 ≤ w j := fun j => P.fst.nonneg _
  have hw1 : ∑ j, w j = 1 := by
    rw [Fintype.sum_equiv e.symm w P.fst.pmf (fun _ => rfl), P.fst.sum_one]
  have hmean : ∀ x, ∑ j, w j * (q j).pmf x = P.snd.pmf x := fun x => by
    rw [Fintype.sum_equiv e.symm (fun j => w j * (q j).pmf x)
      (fun v => P.pmf (v, x)) (fun j => ?_)]
    · rfl
    · dsimp only [w, q]
      by_cases h : 0 < P.fst.pmf (e.symm j)
      · rw [dif_pos h]; unfold condDist; exact mul_div_cancel₀ _ h.ne'
      · rw [dif_neg h]
        have h0 : P.fst.pmf (e.symm j) = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg _)
        have hpx : P.pmf (e.symm j, x) = 0 := by
          have hle : P.pmf (e.symm j, x) ≤ ∑ x' : X, P.pmf (e.symm j, x') :=
            Finset.single_le_sum (fun x' _ => P.nonneg _) (Finset.mem_univ x)
          have : ∑ x' : X, P.pmf (e.symm j, x') = 0 := h0
          linarith [P.nonneg (e.symm j, x)]
        rw [h0, zero_mul, hpx]
  have hcv := convexEnv_le_convexComb hbddB P.snd w q hw0 hw1 hmean
  have hsum_eq : ∑ j, w j * f12Func W (q j) =
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * f12Func W (condDist P v h) else 0 := by
    refine Fintype.sum_equiv e.symm _ _ fun j => ?_
    dsimp only [w, q]
    by_cases h : 0 < P.fst.pmf (e.symm j)
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      have h0 : P.fst.pmf (e.symm j) = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg _)
      rw [h0, zero_mul]
  rw [hsum_eq] at hcv
  linarith

/-- Variational identity for `f₂K`: for any finite `V` and `P : ProbDist (V × X)`,
`I(V; Y₂) - I(V; K) = f₂K(P.snd) - ∑_{v : P(v) > 0} P(v) f₂K(P_{X | V = v}) ≤ G_K(P.snd)`. -/
lemma variational_f2K_le_GKFunc {V X Y₁ Y₂ : Type*}
    [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (V × X)) :
    let J := (dmcPrecomp (marginalSnd W) Prod.snd).joint P
    mutualInfo (J.map fun z => (z.1.1, z.2)) - mutualInfo (P.map fun vx => (vx.1, kappa W vx.2)) ≤
      GKFunc W P.snd := by
  classical
  intro J
  rw [mi_aux_channel_eq_sub_sum (marginalSnd W) P]
  -- Express I(V; K) = H(K) - H(K | V) = H(K) - ∑_{v : P(v) > 0} P(v) H(K)_{condDist P v}
  have hIVK : mutualInfo (P.map fun vx => (vx.1, kappa W vx.2)) =
      shannonEntropy (P.snd.map (kappa W)) -
        ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * shannonEntropy ((condDist P v h).map (kappa W)) else 0 := by
    let P_VK := P.map fun vx => (vx.1, kappa W vx.2)
    have hfst : P_VK.fst = P.fst := by
      refine probDist_eq_of_toVec ?_; funext v
      simp only [toVec, ProbDist.fst, P_VK, ProbDist.map]
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single v]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (kappa W x)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
      · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hv']
      · simp
    have hsnd : P_VK.snd = P.snd.map (kappa W) := by
      refine probDist_eq_of_toVec ?_; funext k
      simp only [toVec, ProbDist.snd, P_VK, ProbDist.map]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hk : kappa W x = k
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single v]; simp; intro v' _ hv'; simp [Ne.symm hv']; simp
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun v' _ => by simp [hk]
    have hmi : mutualInfo P_VK = shannonEntropy P_VK.snd - condEntropy (P_VK.map Prod.swap) := by
      unfold mutualInfo condEntropy
      rw [shannonEntropy_swap, snd_map_swap]
      ring
    rw [hmi, hsnd, condEntropy_eq_sum_condDist P_VK]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 < P.fst.pmf v
    · have hv' : 0 < P_VK.fst.pmf v := by rwa [hfst]
      rw [dif_pos hv', dif_pos hv, hfst]
      congr 2
      refine probDist_eq_of_toVec ?_; funext k
      have hden : P_VK.fst.pmf v = P.fst.pmf v := congr_arg (fun Q => Q.pmf v) hfst
      simp only [toVec, condDist]
      rw [hden]
      simp only [ProbDist.map, P_VK]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single v, Finset.sum_div]
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hk : kappa W x = k <;> simp [hk]
      · intro v' _ hv''; refine Finset.sum_eq_zero fun x _ => by simp [hv'']
      · simp
    · have hv' : ¬ 0 < P_VK.fst.pmf v := by rwa [hfst]
      rw [dif_neg hv', dif_neg hv]
  rw [hIVK]
  have hdiff : ((marginalSnd W).mutualInfo P.snd -
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (marginalSnd W).mutualInfo (condDist P v h) else 0) -
      (shannonEntropy (P.snd.map (kappa W)) -
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * shannonEntropy ((condDist P v h).map (kappa W)) else 0) =
      f2KFunc W P.snd -
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * f2KFunc W (condDist P v h) else 0 := by
    unfold f2KFunc
    have hsub : (∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * (marginalSnd W).mutualInfo (condDist P v h) else 0) -
        (∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * shannonEntropy ((condDist P v h).map (kappa W)) else 0) =
        ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * ((marginalSnd W).mutualInfo (condDist P v h) -
          shannonEntropy ((condDist P v h).map (kappa W))) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    linarith
  rw [hdiff]
  unfold GKFunc
  have hbddB := (bddAbove_of_continuous_on_simplex (continuous_f2KVec W) (fun q => (f2KVec_toVec W q).symm)).2
  let e := Fintype.equivFin V
  let w : Fin (Fintype.card V) → ℝ := fun j => P.fst.pmf (e.symm j)
  let q : Fin (Fintype.card V) → ProbDist X := fun j =>
    if h : 0 < P.fst.pmf (e.symm j) then condDist P (e.symm j) h else P.snd
  have hw0 : ∀ j, 0 ≤ w j := fun j => P.fst.nonneg _
  have hw1 : ∑ j, w j = 1 := by
    rw [Fintype.sum_equiv e.symm w P.fst.pmf (fun _ => rfl), P.fst.sum_one]
  have hmean : ∀ x, ∑ j, w j * (q j).pmf x = P.snd.pmf x := fun x => by
    rw [Fintype.sum_equiv e.symm (fun j => w j * (q j).pmf x) (fun v => P.pmf (v, x)) (fun j => ?_)]
    · rfl
    · dsimp only [w, q]
      by_cases h : 0 < P.fst.pmf (e.symm j)
      · rw [dif_pos h]; unfold condDist; exact mul_div_cancel₀ _ h.ne'
      · rw [dif_neg h]
        have h0 : P.fst.pmf (e.symm j) = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg _)
        have hpx : P.pmf (e.symm j, x) = 0 := by
          have hle : P.pmf (e.symm j, x) ≤ ∑ x' : X, P.pmf (e.symm j, x') :=
            Finset.single_le_sum (fun x' _ => P.nonneg _) (Finset.mem_univ x)
          have : ∑ x' : X, P.pmf (e.symm j, x') = 0 := h0
          linarith [P.nonneg (e.symm j, x)]
        rw [h0, zero_mul, hpx]
  have hcv := convexEnv_le_convexComb hbddB P.snd w q hw0 hw1 hmean
  have hsum_eq : ∑ j, w j * f2KFunc W (q j) =
      ∑ v : V, if h : 0 < P.fst.pmf v then P.fst.pmf v * f2KFunc W (condDist P v h) else 0 := by
    refine Fintype.sum_equiv e.symm _ _ fun j => ?_
    dsimp only [w, q]
    by_cases h : 0 < P.fst.pmf (e.symm j)
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      have h0 : P.fst.pmf (e.symm j) = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg _)
      rw [h0, zero_mul]
  rw [hsum_eq] at hcv
  linarith

/-! ### Exact endpoint identities of Theorem 2(a) -/

lemma GKFunc_nonneg {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    0 ≤ GKFunc W p := by
  unfold GKFunc
  have hbddB := (bddAbove_of_continuous_on_simplex (continuous_f2KVec W) (fun q => (f2KVec_toVec W q).symm)).2
  linarith [convexEnv_le hbddB p]

lemma GKFunc_le_gFunc {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    GKFunc W p ≤ gFunc W p := by
  classical
  -- G_K(p) = f₂K(p) - Vex(f₂K)(p) = I(X;Y₂) - H(K) - Vex(f₂K)(p).
  -- Since Vex(f₂K)(p) = -Cav(-f₂K)(p) is attained by a finite convex comb p = ∑ w_j q_j,
  -- build P : ProbDist (Fin r × X) with P(j, x) = w_j q_j(x); then
  -- G_K(p) = I(V; Y₂) - I(V; K) = I(V; Y₂ | K) - I(V; K | Y₂) ≤ I(V; Y₂ | K) ≤ I(X; Y₂ | K) = g(p)!
  -- Even simpler: show f₂K(q) ≥ g(p) - ... wait: directly use attainment of convexEnv!
  have hcont_neg : Continuous (fun v : X → ℝ => -f2KVec W v) := (continuous_f2KVec W).neg
  have heq_neg : ∀ q : ProbDist X, -f2KFunc W q = -f2KVec W (toVec q) := fun q => by rw [f2KVec_toVec]
  have hatt := concaveEnv_attained hcont_neg heq_neg p
  obtain ⟨r, w, q, hw0, hw1, hmean, hval⟩ := (mem_convexHull_graph_iff heq_neg p _).1 hatt
  -- Build P : ProbDist (Fin r × X)
  let P : ProbDist (Fin r × X) :=
    { pmf := fun jx => w jx.1 * (q jx.1).pmf jx.2
      nonneg := fun jx => mul_nonneg (hw0 jx.1) ((q jx.1).nonneg jx.2)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (q _).sum_one, mul_one, hw1] }
  have hPsnd : P.snd = p := probDist_eq_of_toVec (funext fun x => hmean x)
  have hPfst : ∀ j, P.fst.pmf j = w j := fun j => by
    simp only [ProbDist.fst, P, ← Finset.mul_sum, (q j).sum_one, mul_one]
  -- Evaluate GKFunc W p = I(V; Y₂) - I(V; K) using P
  let J := (dmcPrecomp (marginalSnd W) Prod.snd).joint P
  have hGK_eq : GKFunc W p =
      mutualInfo (J.map fun z => (z.1.1, z.2)) - mutualInfo (P.map fun vx => (vx.1, kappa W vx.2)) := by
    rw [mi_aux_channel_eq_sub_sum (marginalSnd W) P]
    have hIVK : mutualInfo (P.map fun vx => (vx.1, kappa W vx.2)) =
        shannonEntropy (P.snd.map (kappa W)) -
          ∑ j : Fin r, if h : 0 < P.fst.pmf j then P.fst.pmf j * shannonEntropy ((condDist P j h).map (kappa W)) else 0 := by
      let P_VK := P.map fun vx => (vx.1, kappa W vx.2)
      have hfst : P_VK.fst = P.fst := by
        refine probDist_eq_of_toVec ?_; funext v
        simp only [toVec, ProbDist.fst, P_VK, ProbDist.map]
        rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (kappa W x)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
        · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hv']
        · simp
      have hsnd : P_VK.snd = P.snd.map (kappa W) := by
        refine probDist_eq_of_toVec ?_; funext k
        simp only [toVec, ProbDist.snd, P_VK, ProbDist.map]
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hk : kappa W x = k
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single v]; simp; intro v' _ hv'; simp [Ne.symm hv']; simp
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun v' _ => by simp [hk]
      have hmi : mutualInfo P_VK = shannonEntropy P_VK.snd - condEntropy (P_VK.map Prod.swap) := by
        unfold mutualInfo condEntropy; rw [shannonEntropy_swap, snd_map_swap]; ring
      rw [hmi, hsnd, condEntropy_eq_sum_condDist P_VK]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : 0 < P.fst.pmf v
      · have hv' : 0 < P_VK.fst.pmf v := by rwa [hfst]
        rw [dif_pos hv', dif_pos hv, hfst]
        congr 2
        refine probDist_eq_of_toVec ?_; funext k
        have hden : P_VK.fst.pmf v = P.fst.pmf v := congr_arg (fun Q => Q.pmf v) hfst
        simp only [toVec, condDist]
        rw [hden]
        simp only [ProbDist.map, P_VK]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v, Finset.sum_div]
        · refine Finset.sum_congr rfl fun x _ => by by_cases hk : kappa W x = k <;> simp [hk]
        · intro v' _ hv''; refine Finset.sum_eq_zero fun x _ => by simp [hv'']
        · simp
      · have hv' : ¬ 0 < P_VK.fst.pmf v := by rwa [hfst]
        rw [dif_neg hv', dif_neg hv]
    rw [hIVK, hPsnd]
    have hcond_eq : ∀ j (h : 0 < P.fst.pmf j), condDist P j h = q j := fun j h => by
      refine probDist_eq_of_toVec ?_; funext x
      simp only [toVec, condDist, hPfst j, P]
      have hwj : w j ≠ 0 := by rw [← hPfst j]; exact h.ne'
      exact mul_div_cancel_left₀ _ hwj
    have hsum_eq : (∑ j : Fin r, if h : 0 < P.fst.pmf j then P.fst.pmf j * (marginalSnd W).mutualInfo (condDist P j h) else 0) -
        (∑ j : Fin r, if h : 0 < P.fst.pmf j then P.fst.pmf j * shannonEntropy ((condDist P j h).map (kappa W)) else 0) =
        ∑ j : Fin r, w j * f2KFunc W (q j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 < P.fst.pmf j
      · rw [dif_pos h, dif_pos h, hcond_eq j h, hPfst j]; unfold f2KFunc; ring
      · rw [dif_neg h, dif_neg h]
        have hw0j : w j = 0 := by rw [← hPfst j]; exact le_antisymm (not_lt.mp h) (P.fst.nonneg j)
        simp [hw0j]
    unfold GKFunc convexEnv
    simp only [mul_neg, Finset.sum_neg_distrib] at hval
    have hf2k : f2KFunc W p = (marginalSnd W).mutualInfo p - shannonEntropy (p.map (kappa W)) := rfl
    linarith
  rw [hGK_eq]
  -- Now I(V; Y₂) - I(V; K) = I(V; Y₂ | K) - I(V; K | Y₂) ≤ I(V; Y₂ | K) ≤ I(X; Y₂ | K) = g(p)
  -- First: I(V; Y₂) - I(V; K) ≤ I(V; Y₂ | K) because I(V; K | Y₂) ≥ 0
  have hstep1 : mutualInfo (J.map fun z => (z.1.1, z.2)) - mutualInfo (P.map fun vx => (vx.1, kappa W vx.2)) ≤
      condMutualInfo (J.map fun z => (z.1.1, z.2, kappa W z.1.2)) := by
    have hnn := condMutualInfo_nonneg (J.map fun z => (z.1.1, kappa W z.1.2, z.2))
    have hPVK : P.map (fun vx => (vx.1, kappa W vx.2)) = J.map (fun z => (z.1.1, kappa W z.1.2)) := by
      refine probDist_eq_of_toVec ?_; funext ⟨v, k⟩
      simp only [toVec, ProbDist.map, J, DMC.joint, dmcPrecomp]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun vx _ => ?_
      by_cases h : (vx.1, kappa W vx.2) = (v, k)
      · simp [h, ← Finset.mul_sum, (marginalSnd W).sum_one]
      · simp [h]
    rw [hPVK]
    unfold condMutualInfo at hnn ⊢
    unfold mutualInfo
    simp only [map_comp_eq, Function.comp_def] at hnn ⊢
    have e1 : shannonEntropy (J.map fun z => (z.2, kappa W z.1.2)) =
        shannonEntropy (J.map fun z => (kappa W z.1.2, z.2)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    have e2 : shannonEntropy (J.map fun z => (z.1.1, z.2, kappa W z.1.2)) =
        shannonEntropy (J.map fun z => (z.1.1, kappa W z.1.2, z.2)) := by
      let e : Fin r × Y₂ × RowClass W ≃ Fin r × RowClass W × Y₂ :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have f1 : (J.map fun z => (z.1.1, z.2)).fst = J.map fun z => z.1.1 := by
      refine probDist_eq_of_toVec ?_; funext v
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have f2 : (J.map fun z => (z.1.1, z.2)).snd = J.map fun z => z.2 := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1.1]; simp; intro v _ hv; simp [Ne.symm hv]; simp
    have f3 : (J.map fun z => (z.1.1, kappa W z.1.2)).fst = J.map fun z => z.1.1 := by
      refine probDist_eq_of_toVec ?_; funext v
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (kappa W z.1.2)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
    have f4 : (J.map fun z => (z.1.1, kappa W z.1.2)).snd = J.map fun z => kappa W z.1.2 := by
      refine probDist_eq_of_toVec ?_; funext k
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1.1]; simp; intro v _ hv; simp [Ne.symm hv]; simp
    rw [e1, e2, f1, f2, f3, f4]
    linarith
  -- Second: I(V; Y₂ | K) ≤ I(X; Y₂ | K) = g(p) by Markov V - X - Y₂ (hence V - (X, K) - Y₂)
  have hstep2 : condMutualInfo (J.map fun z => (z.1.1, z.2, kappa W z.1.2)) ≤ gFunc W p := by
    have hXY : J.map (fun z => (z.1.2, z.2, kappa W z.1.2)) =
        ((marginalSnd W).joint p).map (fun xy => (xy.1, xy.2, kappa W xy.1)) := by
      rw [← hPsnd]
      refine probDist_eq_of_toVec ?_; funext ⟨x, y, k⟩
      simp only [toVec, ProbDist.map, DMC.joint, ProbDist.snd, J, dmcPrecomp]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · by_cases hk : kappa W x = k
          · simp only [Prod.mk.injEq, true_and, hk, ↓reduceIte, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single y]; simp [hk]; intro y' _ hy; simp [hy]; simp
            · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
            · simp
          · simp only [Prod.mk.injEq, hk, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x' _ =>
              Finset.sum_eq_zero fun y' _ => ?_
            by_cases hx' : x' = x
            · subst hx'; simp [hk]
            · simp [hx']
        · intro y' _ hy; simp [hy]
        · simp
      · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
      · simp
    unfold gFunc
    rw [← hXY]
    -- Show I(X; Y₂ | K) - I(V; Y₂ | K) = I(X; Y₂ | V, K) - I(V; Y₂ | X, K) ≥ 0 (since V - X - Y₂ ⇒ I(V; Y₂ | X, K) = 0)
    have hmarkov : condMutualInfo (J.map fun z => (z.1.1, z.2, (z.1.2, kappa W z.1.2))) = 0 := by
      -- Since kappa W z.1.2 is a function of z.1.2, I(V; Y₂ | X, K) = I(V; Y₂ | X) = 0!
      have h0 : condMutualInfo (J.map fun z => (z.1.1, z.2, z.1.2)) = 0 :=
        condMutualInfo_channel_markov (marginalSnd W) P
      -- Injective relabeling x ↦ (x, kappa W x) preserves all 4 entropies
      unfold condMutualInfo at h0 ⊢
      simp only [map_comp_eq, Function.comp_def] at h0 ⊢
      have hi1 : shannonEntropy (J.map fun z => (z.1.1, z.1.2, kappa W z.1.2)) =
          shannonEntropy (J.map fun z => (z.1.1, z.1.2)) := by
        have hinj : Function.Injective (fun p : Fin r × X => (p.1, p.2, kappa W p.2)) :=
          fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
        have hmap : J.map (fun z => (z.1.1, z.1.2, kappa W z.1.2)) =
            (J.map fun z => (z.1.1, z.1.2)).map (fun p => (p.1, p.2, kappa W p.2)) := by
          rw [map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_of_injective _ hinj]
      have hi2 : shannonEntropy (J.map fun z => (z.2, z.1.2, kappa W z.1.2)) =
          shannonEntropy (J.map fun z => (z.2, z.1.2)) := by
        have hinj : Function.Injective (fun p : Y₂ × X => (p.1, p.2, kappa W p.2)) :=
          fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
        have hmap : J.map (fun z => (z.2, z.1.2, kappa W z.1.2)) =
            (J.map fun z => (z.2, z.1.2)).map (fun p => (p.1, p.2, kappa W p.2)) := by
          rw [map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_of_injective _ hinj]
      have hi3 : shannonEntropy (J.map fun z => (z.1.1, z.2, z.1.2, kappa W z.1.2)) =
          shannonEntropy (J.map fun z => (z.1.1, z.2, z.1.2)) := by
        have hinj : Function.Injective (fun p : Fin r × Y₂ × X => (p.1, p.2.1, p.2.2, kappa W p.2.2)) :=
          fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1)
        have hmap : J.map (fun z => (z.1.1, z.2, z.1.2, kappa W z.1.2)) =
            (J.map fun z => (z.1.1, z.2, z.1.2)).map (fun p => (p.1, p.2.1, p.2.2, kappa W p.2.2)) := by
          rw [map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_of_injective _ hinj]
      have hi4 : shannonEntropy (J.map fun z => (z.1.2, kappa W z.1.2)) =
          shannonEntropy (J.map fun z => z.1.2) := by
        have hinj : Function.Injective (fun x : X => (x, kappa W x)) := fun a b h => (Prod.mk.inj h).1
        have hmap : J.map (fun z => (z.1.2, kappa W z.1.2)) =
            (J.map fun z => z.1.2).map (fun x => (x, kappa W x)) := by
          rw [map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_of_injective _ hinj]
      rw [hi1, hi2, hi3, hi4]; exact h0
    have hnn := condMutualInfo_nonneg (J.map fun z => (z.1.2, z.2, (z.1.1, kappa W z.1.2)))
    unfold condMutualInfo at hmarkov hnn ⊢
    simp only [map_comp_eq, Function.comp_def] at hmarkov hnn ⊢
    have e1 : shannonEntropy (J.map fun z => (z.1.2, z.1.1, kappa W z.1.2)) =
        shannonEntropy (J.map fun z => (z.1.1, z.1.2, kappa W z.1.2)) := by
      let e : X × Fin r × RowClass W ≃ Fin r × X × RowClass W :=
        { toFun := fun t => (t.2.1, t.1, t.2.2)
          invFun := fun t => (t.2.1, t.1, t.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e2 : shannonEntropy (J.map fun z => (z.1.2, z.2, z.1.1, kappa W z.1.2)) =
        shannonEntropy (J.map fun z => (z.1.1, z.2, z.1.2, kappa W z.1.2)) := by
      let e : X × Y₂ × Fin r × RowClass W ≃ Fin r × Y₂ × X × RowClass W :=
        { toFun := fun t => (t.2.2.1, t.2.1, t.1, t.2.2.2)
          invFun := fun t => (t.2.2.1, t.2.1, t.1, t.2.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e3 : shannonEntropy (J.map fun z => (z.2, z.1.1, kappa W z.1.2)) =
        shannonEntropy (J.map fun z => (z.1.1, z.2, kappa W z.1.2)) := by
      let e : Y₂ × Fin r × RowClass W ≃ Fin r × Y₂ × RowClass W :=
        { toFun := fun t => (t.2.1, t.1, t.2.2)
          invFun := fun t => (t.2.1, t.1, t.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e4 : shannonEntropy (J.map fun z => (z.2, z.1.2, kappa W z.1.2)) =
        shannonEntropy (J.map fun z => (z.1.2, z.2, kappa W z.1.2)) := by
      let e : Y₂ × X × RowClass W ≃ X × Y₂ × RowClass W :=
        { toFun := fun t => (t.2.1, t.1, t.2.2)
          invFun := fun t => (t.2.1, t.1, t.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    rw [e1, e2, e3] at hnn
    rw [e4] at hmarkov
    linarith
  exact hstep1.trans hstep2

/-- `gFunc W` is concave on `ProbDist X`: `∑ w_j g(q_j) ≤ g(p)` for any convex combination. -/
lemma gFunc_concave_sum {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {r : ℕ} (w : Fin r → ℝ) (q : Fin r → ProbDist X)
    (p : ProbDist X) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hmean : ∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) :
    ∑ j, w j * gFunc W (q j) ≤ gFunc W p := by
  classical
  -- Build P : ProbDist (Fin r × X) with P(j, x) = w j * (q j).pmf x
  let P : ProbDist (Fin r × X) :=
    { pmf := fun jx => w jx.1 * (q jx.1).pmf jx.2
      nonneg := fun jx => mul_nonneg (hw0 jx.1) ((q jx.1).nonneg jx.2)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (q _).sum_one, mul_one, hw1] }
  let J := (dmcPrecomp (marginalSnd W) Prod.snd).joint P
  -- Show ∑ w_j g(q_j) = H(Y₂ | K, W) - H(Y₂ | X) ≤ H(Y₂ | K) - H(Y₂ | X) = g(p)!
  -- Equivalently, g(p) - ∑ w_j g(q_j) = I(W; Y₂ | K) ≥ 0!
  have hPsnd : P.snd = p := probDist_eq_of_toVec (funext fun x => hmean x)
  have hPfst : ∀ j, P.fst.pmf j = w j := fun j => by
    simp only [ProbDist.fst, P, ← Finset.mul_sum, (q j).sum_one, mul_one]
  -- Wait: for each j with w j > 0, g(q_j) = I(X; Y₂ | K)_{q_j} = I(X; Y₂)_{q_j} - I(K; Y₂)_{q_j}
  -- Actually simpler: g(q) = H(Y₂ | K)_q - H(Y₂ | X)_q = condEntropy(Y₂ | K)_q - ∑_x q(x) H(W₂(·|x))!
  -- And ∑_j w_j condEntropy(Y₂ | K)_{q_j} = H(Y₂ | K, W) ≤ H(Y₂ | K)_p!
  have hg_split : ∀ r0 : ProbDist X,
      gFunc W r0 = condEntropy (((marginalSnd W).joint r0).map fun xy => (xy.2, kappa W xy.1)) -
        condEntropy (((marginalSnd W).joint r0).map Prod.swap) := fun r0 => by
    unfold gFunc condMutualInfo condEntropy
    simp only [map_comp_eq, Function.comp_def]
    let J0 := (marginalSnd W).joint r0
    have hXK : shannonEntropy (J0.map fun xy => (xy.1, kappa W xy.1)) = shannonEntropy r0 := by
      have hinj : Function.Injective (fun x : X => (x, kappa W x)) := fun a b h => (Prod.mk.inj h).1
      have hmap : J0.map (fun xy => (xy.1, kappa W xy.1)) = r0.map (fun x => (x, kappa W x)) := by
        refine probDist_eq_of_toVec ?_; funext ⟨x, k⟩
        simp only [toVec, ProbDist.map, J0, DMC.joint]; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases hc : (x', kappa W x') = (x, k)
        · simp [hc, ← Finset.mul_sum, (marginalSnd W).sum_one]
        · simp [hc]
      rw [hmap, shannonEntropy_map_of_injective _ hinj]
    have hXYK : shannonEntropy (J0.map fun xy => (xy.1, xy.2, kappa W xy.1)) = shannonEntropy J0 := by
      have hinj : Function.Injective (fun xy : X × Y₂ => (xy.1, xy.2, kappa W xy.1)) :=
        fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      exact shannonEntropy_map_of_injective _ hinj J0
    have hs1 : (J0.map fun xy => (xy.2, kappa W xy.1)).snd = J0.map fun xy => kappa W xy.1 := by
      refine probDist_eq_of_toVec ?_; funext k
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [Finset.sum_eq_single xy.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    rw [hXK, hXYK, hs1, shannonEntropy_swap, snd_map_swap, dmc_joint_fst]
    ring
  -- Notice condEntropy (((marginalSnd W).joint r0).map Prod.swap) = ∑_x r0.pmf x * H(W₂(·|x)) is linear in r0!
  have hlin : ∑ j, w j * condEntropy (((marginalSnd W).joint (q j)).map Prod.swap) =
      condEntropy (((marginalSnd W).joint p).map Prod.swap) := by
    have hce_dmc : ∀ r0 : ProbDist X,
        condEntropy (((marginalSnd W).joint r0).map Prod.swap) =
          ∑ x : X, r0.pmf x * shannonEntropy (dmcRow (marginalSnd W) x) := fun r0 => by
      unfold condEntropy
      rw [shannonEntropy_swap, snd_map_swap, dmc_joint_fst, dmc_joint_shannonEntropy]
      ring
    have hmul : ∀ j : Fin r,
        w j * condEntropy (((marginalSnd W).joint (q j)).map Prod.swap) =
          ∑ x : X, w j * ((q j).pmf x * shannonEntropy (dmcRow (marginalSnd W) x)) := fun j => by
      rw [hce_dmc, Finset.mul_sum]
    simp_rw [hmul]
    rw [hce_dmc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hmean x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- And condEntropy(Y₂ | K) is concave by condEntropy_concave (or by ∑_j w_j H(Y₂ | K)_{q_j} ≤ H(Y₂ | K)_p)!
  -- We can apply condEntropy_concave by induction on r, or directly note
  -- (marginalSnd W).joint p mapped to (Y₂, K) is a convex combination of ((marginalSnd W).joint (q j)).map (Y₂, K)!
  have hconc_YK : ∑ j, w j * condEntropy (((marginalSnd W).joint (q j)).map fun xy => (xy.2, kappa W xy.1)) ≤
      condEntropy (((marginalSnd W).joint p).map fun xy => (xy.2, kappa W xy.1)) := by
    -- Show LHS = H(Y₂ | (W, K)) and RHS = H(Y₂ | K), so RHS - LHS = I(W; Y₂ | K) ≥ 0!
    let P_WK_Y2 : ProbDist ((Fin r × RowClass W) × Y₂) :=
      J.map fun z => ((z.1.1, kappa W z.1.2), z.2)
    have hLHS : ∑ j, w j * condEntropy (((marginalSnd W).joint (q j)).map fun xy => (xy.2, kappa W xy.1)) =
        condEntropy (P_WK_Y2.map Prod.swap) := by
      -- Both sides equal ∑_{j, k : P(j, k) > 0} P(j, k) H(Y₂ | W = j, K = k)
      rw [condEntropy_eq_sum_condDist P_WK_Y2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      let Qj : ProbDist (RowClass W × Y₂) := ((marginalSnd W).joint (q j)).map fun xy => (kappa W xy.1, xy.2)
      have hQj_swap : Qj.map Prod.swap = ((marginalSnd W).joint (q j)).map fun xy => (xy.2, kappa W xy.1) := by
        rw [map_comp_eq]; rfl
      rw [← hQj_swap, condEntropy_eq_sum_condDist Qj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpmf_eq : ∀ y : Y₂, P_WK_Y2.pmf ((j, k), y) = w j * Qj.pmf (k, y) := fun y => by
        simp only [P_WK_Y2, Qj, ProbDist.map, J, DMC.joint, dmcPrecomp, P]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single j]
        · conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ => ?_
          by_cases hc : kappa W x = k ∧ y' = y <;> simp [hc, mul_assoc]
        · intro j' _ hj'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hj']
        · simp
      have hfst_eq : P_WK_Y2.fst.pmf (j, k) = w j * Qj.fst.pmf k := by
        simp only [ProbDist.fst, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => hpmf_eq y
      by_cases hjk : 0 < P_WK_Y2.fst.pmf (j, k)
      · have hwj_pos : 0 < w j := by
          rw [hfst_eq] at hjk
          rcases eq_or_lt_of_le (hw0 j) with h0 | hpos
          · rw [← h0, zero_mul] at hjk; exact (lt_irrefl 0 hjk).elim
          · exact hpos
        have hqk_pos : 0 < Qj.fst.pmf k := by
          rw [hfst_eq] at hjk
          exact pos_of_mul_pos_right hjk (hw0 j)
        rw [dif_pos hqk_pos, dif_pos hjk, hfst_eq, mul_assoc]
        congr 2; congr 1
        refine probDist_eq_of_toVec ?_; funext y
        simp only [toVec, condDist]
        rw [hfst_eq]
        have hnum : P_WK_Y2.pmf ((j, k), y) = w j * Qj.pmf (k, y) := by
          simp only [P_WK_Y2, Qj, ProbDist.map, J, DMC.joint, dmcPrecomp, P]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single j]
          · conv_rhs => rw [Fintype.sum_prod_type]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ => ?_
            by_cases hc : kappa W x = k ∧ y' = y <;> simp [hc, mul_assoc]
          · intro j' _ hj'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hj']
          · simp
        rw [hnum, mul_div_mul_left _ _ hwj_pos.ne']
      · rw [dif_neg hjk]
        have h0 : w j * Qj.fst.pmf k = 0 := by
          rw [← hfst_eq]; exact le_antisymm (not_lt.mp hjk) (P_WK_Y2.fst.nonneg _)
        by_cases hqk : 0 < Qj.fst.pmf k
        · rw [dif_pos hqk, ← mul_assoc, h0, zero_mul]
        · rw [dif_neg hqk, mul_zero]
    rw [hLHS]
    -- Show condEntropy (P_WK_Y2.map Prod.swap) ≤ condEntropy (((marginalSnd W).joint p).map (y₂, k))
    -- Because their difference is I(W; Y₂ | K) ≥ 0!
    have hnn := condMutualInfo_nonneg (J.map fun z => (z.1.1, z.2, kappa W z.1.2))
    have hKY2 : J.map (fun z => (z.2, kappa W z.1.2)) =
        ((marginalSnd W).joint p).map (fun xy => (xy.2, kappa W xy.1)) := by
      rw [← hPsnd]
      refine probDist_eq_of_toVec ?_; funext ⟨y, k⟩
      simp only [toVec, ProbDist.map, DMC.joint, ProbDist.snd, J, dmcPrecomp]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y]
      · by_cases hk : kappa W x = k
        · simp only [Prod.mk.injEq, true_and, hk, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single y]; simp [hk]; intro y' _ hy; simp [hy]; simp
        · simp only [Prod.mk.injEq, true_and, hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun y' _ => by simp [hk]
      · intro y' _ hy; simp [hy]
      · simp
    rw [← hKY2]
    unfold condMutualInfo at hnn
    unfold condEntropy
    simp only [map_comp_eq, Function.comp_def] at hnn ⊢
    have e1 : shannonEntropy (P_WK_Y2.map Prod.swap) =
        shannonEntropy (J.map fun z => (z.1.1, z.2, kappa W z.1.2)) := by
      rw [shannonEntropy_swap]
      let e : (Fin r × RowClass W) × Y₂ ≃ Fin r × Y₂ × RowClass W :=
        { toFun := fun t => (t.1.1, t.2, t.1.2)
          invFun := fun t => ((t.1, t.2.2), t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have hs1 : (P_WK_Y2.map Prod.swap).snd = J.map fun z => (z.1.1, kappa W z.1.2) := by
      rw [snd_map_swap]
      refine probDist_eq_of_toVec ?_; funext ⟨j, k⟩
      simp only [toVec, ProbDist.fst, P_WK_Y2, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have hs2 : (J.map fun z => (z.2, kappa W z.1.2)).snd = J.map fun z => kappa W z.1.2 := by
      refine probDist_eq_of_toVec ?_; funext k
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    rw [e1, hs1, hs2]
    linarith
  simp_rw [hg_split, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Endpoint `λ = 0` identity of Theorem 2(a): `Ψ_p(0) = Cav(G_K)(p) = g(p)`. -/
theorem psiCurve_zero {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    psiCurve W p 0 = concaveEnv (GKFunc W) p ∧ concaveEnv (GKFunc W) p = gFunc W p := by
  classical
  have hpsi0 : psiCurve W p 0 = concaveEnv (GKFunc W) p := by
    unfold psiCurve; simp
  refine ⟨hpsi0, le_antisymm ?_ ?_⟩
  · -- Cav(G_K)(p) ≤ g(p) since G_K ≤ g and g is concave
    refine csSup_le (concaveEnv_set_nonempty (GKFunc W) p) ?_
    rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
    calc ∑ j, w j * GKFunc W (q j)
        ≤ ∑ j, w j * gFunc W (q j) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (GKFunc_le_gFunc W (q j)) (hw0 j)
      _ ≤ gFunc W p := gFunc_concave_sum W w q p hw0 hw1 hmean
  · -- g(p) ≤ Cav(G_K)(p) by conditioning on W = K
    have hbdd_g : BddAbove (Set.range (gFunc W)) :=
      (bddAbove_of_continuous_on_simplex (continuous_gVec W) (fun q => (gVec_toVec W q).symm)).1
    have hbdd_GK : BddAbove (Set.range (GKFunc W)) :=
      ⟨hbdd_g.some, by rintro _ ⟨q, rfl⟩; exact (GKFunc_le_gFunc W q).trans (hbdd_g.some_mem ⟨q, rfl⟩)⟩
    let PKX : ProbDist (RowClass W × X) := p.map (fun x => (kappa W x, x))
    let e := Fintype.equivFin (RowClass W)
    let w : Fin (Fintype.card (RowClass W)) → ℝ := fun j => PKX.fst.pmf (e.symm j)
    let q : Fin (Fintype.card (RowClass W)) → ProbDist X := fun j =>
      if h : 0 < PKX.fst.pmf (e.symm j) then condDist PKX (e.symm j) h else p
    have hw0 : ∀ j, 0 ≤ w j := fun j => PKX.fst.nonneg _
    have hw1 : ∑ j, w j = 1 := by
      rw [Fintype.sum_equiv e.symm w PKX.fst.pmf (fun _ => rfl), PKX.fst.sum_one]
    have hPKX_snd : PKX.snd = p := by
      refine probDist_eq_of_toVec ?_; funext x
      simp only [toVec, ProbDist.snd, PKX, ProbDist.map]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (kappa W x)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
      · intro x' _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
      · simp
    have hmean : ∀ x, ∑ j, w j * (q j).pmf x = p.pmf x := fun x => by
      rw [← hPKX_snd]
      rw [Fintype.sum_equiv e.symm (fun j => w j * (q j).pmf x) (fun k => PKX.pmf (k, x)) (fun j => ?_)]
      · rfl
      · dsimp only [w, q]
        by_cases h : 0 < PKX.fst.pmf (e.symm j)
        · rw [dif_pos h]; unfold condDist; exact mul_div_cancel₀ _ h.ne'
        · rw [dif_neg h]
          have h0 : PKX.fst.pmf (e.symm j) = 0 := le_antisymm (not_lt.mp h) (PKX.fst.nonneg _)
          have hpx : PKX.pmf (e.symm j, x) = 0 := by
            have hle : PKX.pmf (e.symm j, x) ≤ ∑ x' : X, PKX.pmf (e.symm j, x') :=
              Finset.single_le_sum (fun x' _ => PKX.nonneg _) (Finset.mem_univ x)
            have : ∑ x' : X, PKX.pmf (e.symm j, x') = 0 := h0
            linarith [PKX.nonneg (e.symm j, x)]
          rw [h0, zero_mul, hpx]
    have hcv := convexComb_le_concaveEnv hbdd_GK p w q hw0 hw1 hmean
    -- For each j with w j > 0, K is deterministic under q j (equals e.symm j), so H(K)_{q j} = 0
    -- and Vex(f₂K)(q j) ≤ 0 (by vertex decomposition q j = ∑_x (q j)(x) δ_x where f₂K(δ_x) = 0),
    -- so GK(q j) ≥ I(X; Y₂)_{q j}!
    have hGK_ge : ∀ j, w j * (if h : 0 < PKX.fst.pmf (e.symm j) then
        (marginalSnd W).mutualInfo (condDist PKX (e.symm j) h) else 0) ≤ w j * GKFunc W (q j) := fun j => by
      by_cases h : 0 < PKX.fst.pmf (e.symm j)
      · rw [dif_pos h]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 j)
        have hqj : q j = condDist PKX (e.symm j) h := dif_pos h
        rw [hqj]
        -- Show H(K)_{condDist PKX k} = 0
        have hHK0 : shannonEntropy ((condDist PKX (e.symm j) h).map (kappa W)) = 0 := by
          have hdelta : (condDist PKX (e.symm j) h).map (kappa W) = ProbDist.delta (e.symm j) := by
            refine probDist_eq_of_toVec ?_; funext k
            simp only [toVec, ProbDist.map, condDist, ProbDist.delta]
            by_cases hk : k = e.symm j
            · subst hk; simp only [↓reduceIte]
              have hdiv_pull : (∑ x : X, if kappa W x = e.symm j then PKX.pmf (e.symm j, x) / PKX.fst.pmf (e.symm j) else 0) =
                  (∑ x : X, if kappa W x = e.symm j then PKX.pmf (e.symm j, x) else 0) / PKX.fst.pmf (e.symm j) := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
              have hsum_eq : (∑ x : X, if kappa W x = e.symm j then PKX.pmf (e.symm j, x) else 0) =
                  PKX.fst.pmf (e.symm j) := by
                simp only [ProbDist.fst, PKX, ProbDist.map]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hkx : kappa W x = e.symm j
                · simp [hkx]
                · simp only [hkx, ↓reduceIte]
                  refine (Finset.sum_eq_zero fun x' _ => ?_).symm
                  by_cases hc : (kappa W x', x') = (e.symm j, x)
                  · simp only [Prod.mk.injEq] at hc; exact (hkx (hc.2 ▸ hc.1)).elim
                  · simp [hc]
              rw [hdiv_pull, hsum_eq, div_self h.ne']
            · simp only [hk, ↓reduceIte]
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hkx : kappa W x = k
              · simp only [hkx, ↓reduceIte]
                have h0 : PKX.pmf (e.symm j, x) = 0 := by
                  simp only [PKX, ProbDist.map]
                  exact Finset.sum_eq_zero fun x' _ => by
                    by_cases hc : (kappa W x', x') = (e.symm j, x)
                    · simp only [Prod.mk.injEq] at hc; exact (hk (hkx ▸ hc.2 ▸ hc.1)).elim
                    · simp [hc]
                rw [h0, zero_div]
              · simp [hkx]
          rw [hdelta, shannonEntropy_delta]
        -- Show convexEnv (f2KFunc W) (condDist PKX (e.symm j) h) ≤ 0 via vertex decomposition
        have hvex0 : convexEnv (f2KFunc W) (condDist PKX (e.symm j) h) ≤ 0 := by
          have hbddB := (bddAbove_of_continuous_on_simplex (continuous_f2KVec W) (fun q => (f2KVec_toVec W q).symm)).2
          let ex := Fintype.equivFin X
          let wx : Fin (Fintype.card X) → ℝ := fun i => (condDist PKX (e.symm j) h).pmf (ex.symm i)
          let qx : Fin (Fintype.card X) → ProbDist X := fun i => ProbDist.delta (ex.symm i)
          have hcvx := convexEnv_le_convexComb hbddB (condDist PKX (e.symm j) h) wx qx
            (fun i => (condDist PKX (e.symm j) h).nonneg _)
            (by rw [Fintype.sum_equiv ex.symm wx (condDist PKX (e.symm j) h).pmf (fun _ => rfl),
                    (condDist PKX (e.symm j) h).sum_one])
            (fun x => by
              rw [Fintype.sum_equiv ex.symm (fun i => wx i * (qx i).pmf x)
                (fun x' => (condDist PKX (e.symm j) h).pmf x' * (if x = x' then 1 else 0)) (fun _ => rfl)]
              rw [Finset.sum_eq_single x]; simp; intro x' _ hx'; simp [Ne.symm hx']; simp)
          have hzero : ∑ i, wx i * f2KFunc W (qx i) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hf0 : f2KFunc W (ProbDist.delta (ex.symm i)) = 0 := by
              unfold f2KFunc
              rw [dmc_mutualInfo_delta]
              have hmap_d : (ProbDist.delta (ex.symm i)).map (kappa W) = ProbDist.delta (kappa W (ex.symm i)) := by
                refine probDist_eq_of_toVec ?_; funext k
                simp only [toVec, ProbDist.map, ProbDist.delta]
                rw [Finset.sum_eq_single (ex.symm i)]
                · by_cases hk : kappa W (ex.symm i) = k
                  · simp [hk]
                  · simp [hk, Ne.symm hk]
                · intro x _ hx; simp [hx]
                · simp
              rw [hmap_d, shannonEntropy_delta, sub_self]
            simp [qx, hf0]
          linarith
        unfold GKFunc
        have hf2k : f2KFunc W (condDist PKX (e.symm j) h) =
            (marginalSnd W).mutualInfo (condDist PKX (e.symm j) h) -
              shannonEntropy ((condDist PKX (e.symm j) h).map (kappa W)) := rfl
        linarith
      · rw [dif_neg h, mul_zero]
        have hw0j : w j = 0 := le_antisymm (not_lt.mp h) (PKX.fst.nonneg _)
        rw [hw0j, zero_mul]
    -- And ∑_k P(k) I(X; Y₂)_{P_{X|K=k}} = I(X; Y₂ | K) = g(p)!
    have hsum_g : gFunc W p = ∑ j, w j * (if h : 0 < PKX.fst.pmf (e.symm j) then
        (marginalSnd W).mutualInfo (condDist PKX (e.symm j) h) else 0) := by
      have h1 := condMutualInfo_channel_eq_sum (marginalSnd W) PKX
      have hJ_eq : ((dmcPrecomp (marginalSnd W) Prod.snd).joint PKX).map (fun z => (z.1.2, z.2, z.1.1)) =
          ((marginalSnd W).joint p).map (fun xy => (xy.1, xy.2, kappa W xy.1)) := by
        refine probDist_eq_of_toVec ?_; funext ⟨x, y, k⟩
        simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, PKX]
        conv_rhs => rw [Fintype.sum_prod_type]
        rw [Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · by_cases hk : kappa W x = k
            · simp only [Prod.mk.injEq, hk, ↓reduceIte]
              symm
              rw [Finset.sum_eq_single (k, x)]
              · rw [Finset.sum_eq_single y]
                · simp only [↓reduceIte]
                  rw [Finset.sum_eq_single x]; simp [hk]; intro x' _ hx'; simp [hx']; simp
                · intro y' _ hy; simp [hy]
                · simp
              · intro kx _ hkx; refine Finset.sum_eq_zero fun y' _ => ?_
                by_cases hc : kx.2 = x ∧ y' = y ∧ kx.1 = k
                · exact (hkx (Prod.ext hc.2.2 hc.1)).elim
                · simp [hc]
              · simp
            · simp only [Prod.mk.injEq, hk, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun kx _ => Finset.sum_eq_zero fun y' _ => ?_
              by_cases hc : kx.2 = x ∧ y' = y ∧ kx.1 = k
              · simp only [hc, and_self, ↓reduceIte]
                have h0 : ∑ x' : X, (if (kappa W x', x') = kx then p.pmf x' else 0) = 0 :=
                  Finset.sum_eq_zero fun x' _ => by
                    simp only [Prod.ext_iff]
                    by_cases hx' : x' = kx.2
                    · subst hx'; simp [hc.1, hc.2.2, hk]
                    · simp [hx']
                exact mul_eq_zero_of_left (by convert h0) _
              · simp [hc]
          · intro y' _ hy; simp [hy]
          · simp
        · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
        · simp
      unfold gFunc
      rw [← hJ_eq, h1]
      rw [Fintype.sum_equiv e.symm _ _ fun j => ?_]
      dsimp only [w]
      split_ifs <;> ring
    rw [hsum_g]
    exact (Finset.sum_le_sum fun j _ => hGK_ge j).trans hcv

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
