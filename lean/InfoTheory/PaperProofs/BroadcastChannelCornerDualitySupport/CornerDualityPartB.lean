import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CornerDualityPartA

/-!
# Theorem 2 (`thm:duality`, Parts (a) and (b) completion): Endpoint `λ = 1`, Convexity/Continuity, and UV Corner

Proves:
1. Exact `(W, V)` identity \eqref{eq:lambda1_exact}:
   `I(W; Y₂) - I(W; Y₁) + I(V; Y₂ | W) - I(V; K | W) = I(W, V; Y₂) - I(W, V; Y₁) - I(V; K | W, Y₁)`.
2. Endpoint `λ = 1` identity: `psiCurve W p 1 = DFunc W p`.
3. **Theorem 2(a)** (`corner_duality_part_a`): convexity of `λ ↦ psiCurve W p λ`, joint
   continuity on `simplex X × [0, 1]`, and exact endpoint identities `Ψ_p(0) = Cav(G_K)(p) = g(p)`
   and `Ψ_p(1) = f₁₂(p) + Cav(G_K - f₁₂)(p) = D(p)`.
4. **Theorem 2(b)** (`corner_duality_part_b`): exact characterization of `cornerUV W`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-! ### Exact `(W, V)` identity \eqref{eq:lambda1_exact} and endpoint `λ = 1` -/

/-- For any finite `(W₀, V)` with `(W₀, V) - X - (Y₁, Y₂)` Markov:
`I(W₀; Y₂) - I(W₀; Y₁) + I(V; Y₂ | W₀) - I(V; K | W₀) = I(W₀, V; Y₂) - I(W₀, V; Y₁) - I(V; K | W₀, Y₁)`. -/
lemma lambda1_exact_identity {W₀ V X Y₁ Y₂ : Type*}
    [Fintype W₀] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (W₀ × V × X)) :
    let J := (dmcPrecomp W (fun t : W₀ × V × X => t.2.2)).joint P
    let IW_Y2 := mutualInfo (J.map fun z => (z.1.1, z.2.2))
    let IW_Y1 := mutualInfo (J.map fun z => (z.1.1, z.2.1))
    let IV_Y2_W := condMutualInfo (J.map fun z => (z.1.2.1, z.2.2, z.1.1))
    let IV_K_W := condMutualInfo (P.map fun t => (t.2.1, kappa W t.2.2, t.1))
    let IWV_Y2 := mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.2))
    let IWV_Y1 := mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.1))
    let IV_K_WY1 := condMutualInfo (J.map fun z => (z.1.2.1, kappa W z.1.2.2, (z.1.1, z.2.1)))
    IW_Y2 - IW_Y1 + IV_Y2_W - IV_K_W = IWV_Y2 - IWV_Y1 - IV_K_WY1 := by
  classical
  intro J IW_Y2 IW_Y1 IV_Y2_W IV_K_W IWV_Y2 IWV_Y1 IV_K_WY1
  -- Chain rules: I(W, V; Y₂) = I(W; Y₂) + I(V; Y₂ | W) and I(W, V; Y₁) = I(W; Y₁) + I(V; Y₁ | W)
  have hcr2 : IWV_Y2 = IW_Y2 + IV_Y2_W := by
    unfold IWV_Y2 IW_Y2 IV_Y2_W mutualInfo condMutualInfo
    simp only [map_comp_eq, Function.comp_def]
    have f1 : (J.map fun z => ((z.1.1, z.1.2.1), z.2.2)).fst = J.map fun z => (z.1.1, z.1.2.1) := by
      refine probDist_eq_of_toVec ?_; funext wv
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have f2 : (J.map fun z => ((z.1.1, z.1.2.1), z.2.2)).snd = J.map fun z => z.2.2 := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (z.1.1, z.1.2.1)]; simp; intro p _ hp; simp [Ne.symm hp]; simp
    have f3 : (J.map fun z => (z.1.1, z.2.2)).fst = J.map fun z => z.1.1 := by
      refine probDist_eq_of_toVec ?_; funext w
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have f4 : (J.map fun z => (z.1.1, z.2.2)).snd = J.map fun z => z.2.2 := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1.1]; simp; intro w _ hw; simp [Ne.symm hw]; simp
    have e1 : shannonEntropy (J.map fun z => (z.1.2.1, z.1.1)) = shannonEntropy (J.map fun z => (z.1.1, z.1.2.1)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    have e2 : shannonEntropy (J.map fun z => (z.2.2, z.1.1)) = shannonEntropy (J.map fun z => (z.1.1, z.2.2)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    have e3 : shannonEntropy (J.map fun z => (z.1.2.1, z.2.2, z.1.1)) =
        shannonEntropy (J.map fun z => ((z.1.1, z.1.2.1), z.2.2)) := by
      let e : V × Y₂ × W₀ ≃ (W₀ × V) × Y₂ :=
        { toFun := fun t => ((t.2.2, t.1), t.2.1)
          invFun := fun t => (t.1.2, t.2, t.1.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    rw [f1, f2, f3, f4, e1, e2, e3]; ring
  let IV_Y1_W := condMutualInfo (J.map fun z => (z.1.2.1, z.2.1, z.1.1))
  have hcr1 : IWV_Y1 = IW_Y1 + IV_Y1_W := by
    unfold IWV_Y1 IW_Y1 IV_Y1_W mutualInfo condMutualInfo
    simp only [map_comp_eq, Function.comp_def]
    have f1 : (J.map fun z => ((z.1.1, z.1.2.1), z.2.1)).fst = J.map fun z => (z.1.1, z.1.2.1) := by
      refine probDist_eq_of_toVec ?_; funext wv
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2.1]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have f2 : (J.map fun z => ((z.1.1, z.1.2.1), z.2.1)).snd = J.map fun z => z.2.1 := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (z.1.1, z.1.2.1)]; simp; intro p _ hp; simp [Ne.symm hp]; simp
    have f3 : (J.map fun z => (z.1.1, z.2.1)).fst = J.map fun z => z.1.1 := by
      refine probDist_eq_of_toVec ?_; funext w
      simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.2.1]; simp; intro y _ hy; simp [Ne.symm hy]; simp
    have f4 : (J.map fun z => (z.1.1, z.2.1)).snd = J.map fun z => z.2.1 := by
      refine probDist_eq_of_toVec ?_; funext y
      simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z.1.1]; simp; intro w _ hw; simp [Ne.symm hw]; simp
    have e1 : shannonEntropy (J.map fun z => (z.1.2.1, z.1.1)) = shannonEntropy (J.map fun z => (z.1.1, z.1.2.1)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    have e2 : shannonEntropy (J.map fun z => (z.2.1, z.1.1)) = shannonEntropy (J.map fun z => (z.1.1, z.2.1)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    have e3 : shannonEntropy (J.map fun z => (z.1.2.1, z.2.1, z.1.1)) =
        shannonEntropy (J.map fun z => ((z.1.1, z.1.2.1), z.2.1)) := by
      let e : V × Y₁ × W₀ ≃ (W₀ × V) × Y₁ :=
        { toFun := fun t => ((t.2.2, t.1), t.2.1)
          invFun := fun t => (t.1.2, t.2, t.1.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    rw [f1, f2, f3, f4, e1, e2, e3]; ring
  -- Markov V - (W, K) - Y₁ gives I(V; Y₁ | W, K) = 0, so I(V; K | W) = I(V; Y₁ | W) + I(V; K | W, Y₁)!
  have hmarkov : condMutualInfo (J.map fun z => (z.1.2.1, z.2.1, (z.1.1, kappa W z.1.2.2))) = 0 := by
    refine condMutualInfo_eq_zero_of_mul_env _ fun v y1 wk => ?_
    rcases wk with ⟨w, k⟩
    rw [map_comp_eq, map_comp_eq, map_comp_eq]
    simp only [Function.comp_def, ProbDist.map, J, DMC.joint, dmcPrecomp]
    have hW1 : ∀ x : X, kappa W x = k →
        ∑ y : Y₁ × Y₂, (if y.1 = y1 then W.trans x y else 0) = (reducedCh W).trans k y1 := fun x hx => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
      · simp only [↓reduceIte]; rw [← hx, reducedCh_trans_kappa]; rfl
      · intro y' _ hy'; refine Finset.sum_eq_zero fun y2 _ => by simp [hy']
      · simp
    have h1 : ∑ z : (W₀ × V × X) × Y₁ × Y₂,
        (if (z.1.2.1, z.2.1, z.1.1, kappa W z.1.2.2) = (v, y1, w, k) then P.pmf z.1 * W.trans z.1.2.2 z.2 else 0) =
        (∑ x : X, if kappa W x = k then P.pmf (w, v, x) else 0) * (reducedCh W).trans k y1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hk : kappa W x = k
          · simp only [hk, ↓reduceIte, ← hW1 x hk, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by by_cases hy : y.1 = y1 <;> simp [hy]
          · simp only [hk, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun y _ => by simp [hk]
        · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hv']
        · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hw']
      · simp
    have h2 : ∑ z : (W₀ × V × X) × Y₁ × Y₂,
        (if (z.1.2.1, z.1.1, kappa W z.1.2.2) = (v, w, k) then P.pmf z.1 * W.trans z.1.2.2 z.2 else 0) =
        ∑ x : X, if kappa W x = k then P.pmf (w, v, x) else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hk : kappa W x = k
          · simp [hk, ← Finset.mul_sum, W.sum_one]
          · simp [hk]
        · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hv']
        · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hw']
      · simp
    have h3 : ∑ z : (W₀ × V × X) × Y₁ × Y₂,
        (if (z.2.1, z.1.1, kappa W z.1.2.2) = (y1, w, k) then P.pmf z.1 * W.trans z.1.2.2 z.2 else 0) =
        (∑ v' : V, ∑ x : X, if kappa W x = k then P.pmf (w, v', x) else 0) * (reducedCh W).trans k y1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hk : kappa W x = k
        · simp only [hk, ↓reduceIte, ← hW1 x hk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by by_cases hy : y.1 = y1 <;> simp [hy]
        · simp only [hk, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun y _ => by simp [hk]
      · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hw']
      · simp
    have h4 : ∑ z : (W₀ × V × X) × Y₁ × Y₂,
        (if (z.1.1, kappa W z.1.2.2) = (w, k) then P.pmf z.1 * W.trans z.1.2.2 z.2 else 0) =
        ∑ v' : V, ∑ x : X, if kappa W x = k then P.pmf (w, v', x) else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun x _ => ?_
        by_cases hk : kappa W x = k
        · simp [hk, ← Finset.mul_sum, W.sum_one]
        · simp [hk]
      · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hw']
      · simp
    rw [h1, h2, h3, h4]; ring
  have hIVK_eq : IV_K_W = condMutualInfo (J.map fun z => (z.1.2.1, kappa W z.1.2.2, z.1.1)) := by
    unfold IV_K_W
    congr 1
    refine probDist_eq_of_toVec ?_; funext ⟨v, k, w⟩
    simp only [toVec, ProbDist.map, J, DMC.joint, dmcPrecomp]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : (t.2.1, kappa W t.2.2, t.1) = (v, k, w)
    · simp [hc, ← Finset.mul_sum, W.sum_one]
    · simp [hc]
  -- Chain rule: I(V; K | W) - I(V; Y₁ | W) = I(V; K | W, Y₁) - I(V; Y₁ | W, K)
  have hcr_VK : IV_K_W - IV_Y1_W = IV_K_WY1 -
      condMutualInfo (J.map fun z => (z.1.2.1, z.2.1, (z.1.1, kappa W z.1.2.2))) := by
    rw [hIVK_eq]
    unfold IV_Y1_W IV_K_WY1 condMutualInfo
    simp only [map_comp_eq, Function.comp_def]
    have e1 : shannonEntropy (J.map fun z => (z.1.2.1, z.1.1, z.2.1)) =
        shannonEntropy (J.map fun z => (z.1.2.1, z.2.1, z.1.1)) := by
      let e : V × W₀ × Y₁ ≃ V × Y₁ × W₀ :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e2 : shannonEntropy (J.map fun z => (z.1.2.1, z.1.1, kappa W z.1.2.2)) =
        shannonEntropy (J.map fun z => (z.1.2.1, kappa W z.1.2.2, z.1.1)) := by
      let e : V × W₀ × RowClass W ≃ V × RowClass W × W₀ :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e3 : shannonEntropy (J.map fun z => (kappa W z.1.2.2, z.1.1, z.2.1)) =
        shannonEntropy (J.map fun z => (z.2.1, z.1.1, kappa W z.1.2.2)) := by
      let e : RowClass W × W₀ × Y₁ ≃ Y₁ × W₀ × RowClass W :=
        { toFun := fun t => (t.2.2, t.2.1, t.1)
          invFun := fun t => (t.2.2, t.2.1, t.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e4 : shannonEntropy (J.map fun z => (z.1.2.1, kappa W z.1.2.2, z.1.1, z.2.1)) =
        shannonEntropy (J.map fun z => (z.1.2.1, z.2.1, z.1.1, kappa W z.1.2.2)) := by
      let e : V × RowClass W × W₀ × Y₁ ≃ V × Y₁ × W₀ × RowClass W :=
        { toFun := fun t => (t.1, t.2.2.2, t.2.2.1, t.2.1)
          invFun := fun t => (t.1, t.2.2.2, t.2.2.1, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e5 : shannonEntropy (J.map fun z => (z.1.1, z.2.1)) =
        shannonEntropy (J.map fun z => (z.2.1, z.1.1)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    have e6 : shannonEntropy (J.map fun z => (z.1.1, kappa W z.1.2.2)) =
        shannonEntropy (J.map fun z => (kappa W z.1.2.2, z.1.1)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    rw [e1, e2, e3, e4, e5, e6]; ring
  linarith

set_option maxHeartbeats 600000 in
/-- Endpoint `λ = 1` identity of Theorem 2(a): `Ψ_p(1) = D(p)`. -/
theorem psiCurve_one {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    psiCurve W p 1 = DFunc W p := by
  classical
  unfold psiCurve
  rw [one_mul]
  have hbdd_f12 := bddAbove_of_continuous_on_simplex (continuous_f12Vec W) (fun q => (f12Vec_toVec W q).symm)
  have hbdd_neg_f12 : BddAbove (Set.range fun q => -f12Func W q) := by
    obtain ⟨m, hm⟩ := hbdd_f12.2
    exact ⟨-m, by rintro _ ⟨q, rfl⟩; exact neg_le_neg (hm ⟨q, rfl⟩)⟩
  have hbdd_g := (bddAbove_of_continuous_on_simplex (continuous_gVec W) (fun q => (gVec_toVec W q).symm)).1
  have hbdd_GK : BddAbove (Set.range (GKFunc W)) :=
    ⟨hbdd_g.some, by rintro _ ⟨q, rfl⟩; exact (GKFunc_le_gFunc W q).trans (hbdd_g.some_mem ⟨q, rfl⟩)⟩
  have hbdd_diff : BddAbove (Set.range fun q => GKFunc W q - f12Func W q) := by
    obtain ⟨M1, hM1⟩ := hbdd_GK
    obtain ⟨m2, hm2⟩ := hbdd_f12.2
    exact ⟨M1 - m2, by rintro _ ⟨q, rfl⟩; linarith [hM1 ⟨q, rfl⟩, hm2 ⟨q, rfl⟩]⟩
  apply le_antisymm
  · -- ≤ DFunc W p: for any convex comb p = ∑ w_j q_j, pick V_j attaining GK(q_j) and apply lambda1_exact_identity
    have hle : concaveEnv (fun q => GKFunc W q - f12Func W q) p ≤ DFunc W p - f12Func W p := by
      refine csSup_le (concaveEnv_set_nonempty (fun q => GKFunc W q - f12Func W q) p) ?_
      rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
      -- For each j : Fin r, attain Vex(f₂K)(q j) by a finite convex comb of size rV j
      have hcont_neg : Continuous (fun u : X → ℝ => -f2KVec W u) := (continuous_f2KVec W).neg
      have heq_neg : ∀ u : ProbDist X, -f2KFunc W u = -f2KVec W (toVec u) := fun u => by rw [f2KVec_toVec]
      have hatt : ∀ j : Fin r, ∃ (rV : ℕ) (wV : Fin rV → ℝ) (qV : Fin rV → ProbDist X),
          (∀ i, 0 ≤ wV i) ∧ (∑ i, wV i = 1) ∧
          (∀ x, ∑ i, wV i * (qV i).pmf x = (q j).pmf x) ∧
          -convexEnv (f2KFunc W) (q j) = ∑ i, wV i * (-f2KFunc W (qV i)) := fun j => by
        simpa [convexEnv] using
          (mem_convexHull_graph_iff heq_neg (q j) _).1 (concaveEnv_attained hcont_neg heq_neg (q j))
      choose rV wV qV hwV0 hwV1 hmeanV hvalV using hatt
      -- Use a uniform type V := Σ j : Fin r, Fin (rV j) (or Fin (∑ j, rV j))
      let V := Σ j : Fin r, Fin (rV j)
      let P : ProbDist (Fin r × V × X) :=
        { pmf := fun ⟨j, ⟨j', i⟩, x⟩ => if h : j = j' then w j * wV j' i * (qV j' i).pmf x else 0
          nonneg := fun ⟨j, ⟨j', i⟩, x⟩ => by
            dsimp only
            split_ifs
            · exact mul_nonneg (mul_nonneg (hw0 j) (hwV0 j' i)) ((qV j' i).nonneg x)
            · exact le_rfl
          sum_one := by
            rw [Fintype.sum_prod_type]
            have h1 : ∀ j : Fin r, ∑ vx : V × X,
                (if h : j = vx.1.1 then w j * wV vx.1.1 vx.1.2 * (qV vx.1.1 vx.1.2).pmf vx.2 else 0) = w j := fun j => by
              rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_eq_single j]
              · simp only [↓reduceDIte]
                have h2 : ∀ i : Fin (rV j), ∑ x : X, w j * wV j i * (qV j i).pmf x = w j * wV j i := fun i => by
                  rw [← Finset.mul_sum, (qV j i).sum_one, mul_one]
                simp_rw [h2, ← Finset.mul_sum, hwV1 j, mul_one]
              · intro j' _ hj'; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => by simp [Ne.symm hj']
              · simp
            exact (Finset.sum_congr rfl fun j _ => h1 j).trans hw1 }
      -- Apply lambda1_exact_identity to P and variational_f12_le_DFunc to (W, V)
      have hid := lambda1_exact_identity W P
      have hIVK_nn := condMutualInfo_nonneg (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map
        fun z => (z.1.2.1, kappa W z.1.2.2, (z.1.1, z.2.1)))
      -- Bound I(W, V; Y₂) - I(W, V; Y₁) ≤ D(p)
      let P_WVX : ProbDist ((Fin r × V) × X) := P.map fun t => ((t.1, t.2.1), t.2.2)
      have hP_WVX_snd : P_WVX.snd = p := by
        refine probDist_eq_of_toVec ?_; funext x
        simp only [toVec, ProbDist.snd, P_WVX, ProbDist.map, P]
        rw [← hmean x]
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_eq_single j]
        · simp only [↓reduceDIte]
          rw [← hmeanV j x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single x]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single (⟨j, i⟩ : V)]; simp [mul_assoc]
              intro v' _ hv'; simp [Ne.symm hv']
              simp
            · intro j' _ hj'; refine Finset.sum_eq_zero fun v' _ => by simp [Ne.symm hj']
            · simp
          · intro x' _ hx'; refine Finset.sum_eq_zero fun wv _ => by simp [hx']
          · simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x' _ =>
            Finset.sum_eq_zero fun wv _ => by simp [Ne.symm hj']
        · simp
      have hD_le := variational_f12_le_DFunc W P_WVX
      rw [hP_WVX_snd] at hD_le
      -- Also show I(W; Y₂) - I(W; Y₁) = f₁₂(p) - ∑ w_j f₁₂(q_j) and I(V; Y₂ | W) - I(V; K | W) = ∑ w_j G_K(q_j)
      -- Wait: let's match J_WVX with J directly!
      have hJ_WVX : (dmcPrecomp W Prod.snd).joint P_WVX =
          ((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map
            (fun z => (((z.1.1, z.1.2.1), z.1.2.2), z.2)) := by
        refine probDist_eq_of_toVec ?_; funext ⟨⟨⟨j, v⟩, x⟩, y⟩
        simp only [toVec, DMC.joint, dmcPrecomp, P_WVX, ProbDist.map]
        have h1 : (∑ t : Fin r × V × X, if ((t.1, t.2.1), t.2.2) = ((j, v), x) then P.pmf t else 0) = P.pmf (j, v, x) := by
          rw [Finset.sum_eq_single (j, v, x)]; simp
          · intro t _ ht
            by_cases hc : ((t.1, t.2.1), t.2.2) = ((j, v), x)
            · simp only [Prod.mk.injEq] at hc; exact (ht (Prod.ext hc.1.1 (Prod.ext hc.1.2 hc.2))).elim
            · simp [hc]
          · simp
        have h2 : (∑ z : (Fin r × V × X) × Y₁ × Y₂,
            if (((z.1.1, z.1.2.1), z.1.2.2), z.2) = (((j, v), x), y) then P.pmf z.1 * W.trans z.1.2.2 z.2 else 0) =
            P.pmf (j, v, x) * W.trans x y := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (j, v, x)]
          · rw [Finset.sum_eq_single y]; simp; intro y' _ hy'; simp [hy']; simp
          · intro t _ ht; refine Finset.sum_eq_zero fun y' _ => ?_
            by_cases hc : (((t.1, t.2.1), t.2.2), y') = (((j, v), x), y)
            · simp only [Prod.mk.injEq] at hc; exact (ht (Prod.ext hc.1.1.1 (Prod.ext hc.1.1.2 hc.1.2))).elim
            · simp [hc]
          · simp
        exact (congr_arg (· * W.trans x y) (by convert h1)).trans (by convert h2.symm)
      dsimp only at hD_le
      rw [hJ_WVX, map_comp_eq, map_comp_eq] at hD_le
      -- Compute I(W; Y₂) - I(W; Y₁) = f₁₂(p) - ∑ w_j f₁₂(q_j)
      let P_WX : ProbDist (Fin r × X) := P.map fun t => (t.1, t.2.2)
      have hP_WX_pmf : ∀ j x, P_WX.pmf (j, x) = w j * (q j).pmf x := fun j x => by
        simp only [P_WX, ProbDist.map, P]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_eq_single j]
          · simp only [↓reduceDIte]
            rw [← hmeanV j x, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single x]; simp [mul_assoc]; intro x' _ hx'; simp [hx']; simp
          · intro j' _ hj'; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hj']
          · simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => by simp [hj']
        · simp
      have hP_WX_fst : ∀ j, P_WX.fst.pmf j = w j := fun j => by
        simp only [ProbDist.fst, hP_WX_pmf, ← Finset.mul_sum, (q j).sum_one, mul_one]
      have hP_WX_snd : P_WX.snd = p := probDist_eq_of_toVec (funext fun x => by
        simp only [toVec, ProbDist.snd, hP_WX_pmf]; exact hmean x)
      have hIW_diff : mutualInfo (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map fun z => (z.1.1, z.2.2)) -
          mutualInfo (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map fun z => (z.1.1, z.2.1)) =
          f12Func W p - ∑ j : Fin r, w j * f12Func W (q j) := by
        have hJ1 : ((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map (fun z => (z.1.1, z.2.1)) =
            ((dmcPrecomp (marginalFst W) Prod.snd).joint P_WX).map (fun z => (z.1.1, z.2)) := by
          refine probDist_eq_of_toVec ?_; funext ⟨j, y1⟩
          simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, marginalFst]
          conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · symm
            rw [Finset.sum_eq_single j]
            · symm
              have hrhs : ∑ x : X, ∑ y' : Y₁, (if (j, y') = (j, y1) then P_WX.pmf (j, x) * ∑ y2 : Y₂, W.trans x (y', y2) else 0) =
                  ∑ x : X, w j * (q j).pmf x * ∑ y2 : Y₂, W.trans x (y1, y2) :=
                Finset.sum_congr rfl fun x _ => by rw [Finset.sum_eq_single y1]; simp [hP_WX_pmf]; intro y' _ hy; simp [hy]; simp
              refine (?_ : _ = ∑ x : X, w j * (q j).pmf x * ∑ y2 : Y₂, W.trans x (y1, y2)).trans (by convert hrhs.symm)
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              have hsum_v : ∑ v : V, P.pmf (j, v, x) = w j * (q j).pmf x := by
                have := hP_WX_pmf j x
                simp only [P_WX, ProbDist.map] at this
                rw [Fintype.sum_prod_type, Finset.sum_eq_single j] at this
                · rw [Fintype.sum_prod_type] at this
                  have hinner : ∀ v : V, ∑ x' : X, (if (j, x') = (j, x) then P.pmf (j, v, x') else 0) = P.pmf (j, v, x) :=
                    fun v => by rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
                  simpa [hinner] using this
                · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => by simp [hj']
                · simp
              rw [← hsum_v, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
              · simp [Finset.mul_sum]
              · intro y' _ hy; refine Finset.sum_eq_zero fun y2 _ => by simp [hy]
              · simp
            · intro j' _ hj'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hj']
            · simp
          · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hj']
          · simp
        have hJ2 : ((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map (fun z => (z.1.1, z.2.2)) =
            ((dmcPrecomp (marginalSnd W) Prod.snd).joint P_WX).map (fun z => (z.1.1, z.2)) := by
          refine probDist_eq_of_toVec ?_; funext ⟨j, y2⟩
          simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, marginalSnd]
          conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · symm
            rw [Finset.sum_eq_single j]
            · symm
              have hrhs : ∑ x : X, ∑ y' : Y₂, (if (j, y') = (j, y2) then P_WX.pmf (j, x) * ∑ y1 : Y₁, W.trans x (y1, y') else 0) =
                  ∑ x : X, w j * (q j).pmf x * ∑ y1 : Y₁, W.trans x (y1, y2) :=
                Finset.sum_congr rfl fun x _ => by rw [Finset.sum_eq_single y2]; simp [hP_WX_pmf]; intro y' _ hy; simp [hy]; simp
              refine (?_ : _ = ∑ x : X, w j * (q j).pmf x * ∑ y1 : Y₁, W.trans x (y1, y2)).trans (by convert hrhs.symm)
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              have hsum_v : ∑ v : V, P.pmf (j, v, x) = w j * (q j).pmf x := by
                have := hP_WX_pmf j x
                simp only [P_WX, ProbDist.map] at this
                rw [Fintype.sum_prod_type, Finset.sum_eq_single j] at this
                · rw [Fintype.sum_prod_type] at this
                  have hinner : ∀ v : V, ∑ x' : X, (if (j, x') = (j, x) then P.pmf (j, v, x') else 0) = P.pmf (j, v, x) :=
                    fun v => by rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
                  simpa [hinner] using this
                · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => by simp [hj']
                · simp
              rw [← hsum_v, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2]
              · simp [Finset.mul_sum]
              · intro y' _ hy; refine Finset.sum_eq_zero fun y1 _ => by simp [hy]
              · simp
            · intro j' _ hj'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hj']
            · simp
          · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hj']
          · simp
        rw [hJ1, hJ2, mi_aux_channel_eq_sub_sum (marginalSnd W) P_WX,
          mi_aux_channel_eq_sub_sum (marginalFst W) P_WX, hP_WX_snd]
        have hcond_eq : ∀ j (h : 0 < P_WX.fst.pmf j), condDist P_WX j h = q j := fun j h => by
          refine probDist_eq_of_toVec ?_; funext x
          simp only [toVec, condDist, hP_WX_pmf, hP_WX_fst]
          have hwj : w j ≠ 0 := by rw [← hP_WX_fst j]; exact h.ne'
          exact mul_div_cancel_left₀ _ hwj
        unfold f12Func
        have hsum_eq : (∑ j : Fin r, if h : 0 < P_WX.fst.pmf j then P_WX.fst.pmf j * (marginalSnd W).mutualInfo (condDist P_WX j h) else 0) -
            (∑ j : Fin r, if h : 0 < P_WX.fst.pmf j then P_WX.fst.pmf j * (marginalFst W).mutualInfo (condDist P_WX j h) else 0) =
            ∑ j : Fin r, w j * ((marginalSnd W).mutualInfo (q j) - (marginalFst W).mutualInfo (q j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : 0 < P_WX.fst.pmf j
          · rw [dif_pos h, dif_pos h, hcond_eq j h, hP_WX_fst j]; ring
          · rw [dif_neg h, dif_neg h]
            have hw0j : w j = 0 := by rw [← hP_WX_fst j]; exact le_antisymm (not_lt.mp h) (P_WX.fst.nonneg j)
            simp [hw0j]
        linarith
      -- Compute I(V; Y₂ | W) - I(V; K | W) = ∑ j, w j * GKFunc W (q j)
      have hIV_diff : condMutualInfo (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map
            fun z => (z.1.2.1, z.2.2, z.1.1)) -
          condMutualInfo (P.map fun t => (t.2.1, kappa W t.2.2, t.1)) =
          ∑ j : Fin r, w j * GKFunc W (q j) := by
        -- Expand both conditional mutual informations by conditioning on W = j (using condEntropy_eq_sum_condDist)
        -- Actually, let's note that I(V; Y₂ | W) = I(X; Y₂ | W) - I(X; Y₂ | W, V) and
        -- I(V; K | W) = H(K | W) - H(K | W, V), so
        -- I(V; Y₂ | W) - I(V; K | W) = [I(X; Y₂ | W) - H(K | W)] - [I(X; Y₂ | W, V) - H(K | W, V)]
        -- = ∑_j w_j f₂K(q_j) - ∑_{j, i} w_j wV_{j, i} f₂K(qV_{j, i}) = ∑_j w_j G_K(q_j)!
        -- Let's use `condMutualInfo_channel_eq_sum` on `P_WX` and `P_WVX`!
        -- Wait: `I(V; Y₂ | W) = I(W, V; Y₂) - I(W; Y₂) = [I(X; Y₂) - I(X; Y₂ | W, V)] - [I(X; Y₂) - I(X; Y₂ | W)]`
        -- `= I(X; Y₂ | W) - I(X; Y₂ | W, V)`!
        have hY2_eq : condMutualInfo (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map
              fun z => (z.1.2.1, z.2.2, z.1.1)) =
            (∑ j : Fin r, w j * (marginalSnd W).mutualInfo (q j)) -
            (∑ j : Fin r, w j * ∑ i : Fin (rV j), wV j i * (marginalSnd W).mutualInfo (qV j i)) := by
          -- Use I(V; Y₂ | W) = I(W, V; Y₂) - I(W; Y₂) + mi_aux_channel_eq_sub_sum on P_WVX and P_WX!
          have h1 : condMutualInfo (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map
              fun z => (z.1.2.1, z.2.2, z.1.1)) =
              mutualInfo (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map fun z => ((z.1.1, z.1.2.1), z.2.2)) -
              mutualInfo (((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map fun z => (z.1.1, z.2.2)) := by
            unfold condMutualInfo mutualInfo
            simp only [map_comp_eq, Function.comp_def]
            let J0 := (dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P
            have f1 : (J0.map fun z => ((z.1.1, z.1.2.1), z.2.2)).fst = J0.map fun z => (z.1.1, z.1.2.1) := by
              refine probDist_eq_of_toVec ?_; funext wv
              simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single z.2.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
            have f2 : (J0.map fun z => ((z.1.1, z.1.2.1), z.2.2)).snd = J0.map fun z => z.2.2 := by
              refine probDist_eq_of_toVec ?_; funext y
              simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single (z.1.1, z.1.2.1)]; simp; intro p' _ hp; simp [Ne.symm hp]; simp
            have f3 : (J0.map fun z => (z.1.1, z.2.2)).fst = J0.map fun z => z.1.1 := by
              refine probDist_eq_of_toVec ?_; funext w'
              simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single z.2.2]; simp; intro y _ hy; simp [Ne.symm hy]; simp
            have f4 : (J0.map fun z => (z.1.1, z.2.2)).snd = J0.map fun z => z.2.2 := by
              refine probDist_eq_of_toVec ?_; funext y
              simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single z.1.1]; simp; intro w' _ hw; simp [Ne.symm hw]; simp
            have e1 : shannonEntropy (J0.map fun z => (z.1.2.1, z.1.1)) = shannonEntropy (J0.map fun z => (z.1.1, z.1.2.1)) := by
              rw [← shannonEntropy_swap, map_comp_eq]; rfl
            have e2 : shannonEntropy (J0.map fun z => (z.2.2, z.1.1)) = shannonEntropy (J0.map fun z => (z.1.1, z.2.2)) := by
              rw [← shannonEntropy_swap, map_comp_eq]; rfl
            have e3 : shannonEntropy (J0.map fun z => (z.1.2.1, z.2.2, z.1.1)) =
                shannonEntropy (J0.map fun z => ((z.1.1, z.1.2.1), z.2.2)) := by
              let e : V × Y₂ × Fin r ≃ (Fin r × V) × Y₂ :=
                { toFun := fun t => ((t.2.2, t.1), t.2.1)
                  invFun := fun t => (t.1.2, t.2, t.1.1)
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
            rw [f1, f2, f3, f4, e1, e2, e3]; ring
          -- Substitute mi_aux_channel_eq_sub_sum for P_WVX and P_WX
          have hJ_WVX2 : ((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map (fun z => ((z.1.1, z.1.2.1), z.2.2)) =
              ((dmcPrecomp (marginalSnd W) Prod.snd).joint P_WVX).map (fun z => (z.1.1, z.2)) := by
            have h := joint_map_snd_eq W P_WVX Prod.snd ((dmcPrecomp W Prod.snd).joint P_WVX) (fun _ => rfl)
            have h1' : (((dmcPrecomp W Prod.snd).joint P_WVX).map (fun z => (z.1.1, z.2.2))) =
                (((dmcPrecomp W Prod.snd).joint P_WVX).map (fun z => (z.1, z.2.2))).map (Prod.map Prod.fst id) := by
              rw [map_comp_eq]; rfl
            rw [h] at h1'
            rw [hJ_WVX, map_comp_eq] at h1'
            exact h1'
          have hJ_WX2 : ((dmcPrecomp W (fun t : Fin r × V × X => t.2.2)).joint P).map (fun z => (z.1.1, z.2.2)) =
              ((dmcPrecomp (marginalSnd W) Prod.snd).joint P_WX).map (fun z => (z.1.1, z.2)) := by
            refine probDist_eq_of_toVec ?_; funext ⟨j, y2⟩
            simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, marginalSnd]
            conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single j]
            · symm
              rw [Finset.sum_eq_single j]
              · symm
                have hrhs : ∑ x : X, ∑ y' : Y₂, (if (j, y') = (j, y2) then P_WX.pmf (j, x) * ∑ y1 : Y₁, W.trans x (y1, y') else 0) =
                    ∑ x : X, w j * (q j).pmf x * ∑ y1 : Y₁, W.trans x (y1, y2) :=
                  Finset.sum_congr rfl fun x _ => by rw [Finset.sum_eq_single y2]; simp [hP_WX_pmf]; intro y' _ hy; simp [hy]; simp
                refine (?_ : _ = ∑ x : X, w j * (q j).pmf x * ∑ y1 : Y₁, W.trans x (y1, y2)).trans (by convert hrhs.symm)
                rw [Fintype.sum_prod_type, Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hsum_v : ∑ v : V, P.pmf (j, v, x) = w j * (q j).pmf x := by
                  have := hP_WX_pmf j x; simp only [P_WX, ProbDist.map] at this
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single j] at this
                  · rw [Fintype.sum_prod_type] at this
                    have hinner : ∀ v : V, ∑ x' : X, (if (j, x') = (j, x) then P.pmf (j, v, x') else 0) = P.pmf (j, v, x) :=
                      fun v => by rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
                    simpa [hinner] using this
                  · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => by simp [hj']
                  · simp
                rw [← hsum_v, Finset.sum_mul]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2]
                · simp [Finset.mul_sum]
                · intro y' _ hy; refine Finset.sum_eq_zero fun y1 _ => by simp [hy]
                · simp
              · intro j' _ hj'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hj']
              · simp
            · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hj']
            · simp
          rw [h1, hJ_WVX2, hJ_WX2, mi_aux_channel_eq_sub_sum (marginalSnd W) P_WVX,
            mi_aux_channel_eq_sub_sum (marginalSnd W) P_WX, hP_WVX_snd, hP_WX_snd]
          have hsum_WX : (∑ j : Fin r, if h : 0 < P_WX.fst.pmf j then P_WX.fst.pmf j * (marginalSnd W).mutualInfo (condDist P_WX j h) else 0) =
              ∑ j : Fin r, w j * (marginalSnd W).mutualInfo (q j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : 0 < P_WX.fst.pmf j
            · rw [dif_pos h, hP_WX_fst j]
              congr 2
              refine probDist_eq_of_toVec ?_; funext x
              simp only [toVec, condDist, hP_WX_pmf, hP_WX_fst]
              exact mul_div_cancel_left₀ _ (by rw [← hP_WX_fst j]; exact h.ne')
            · rw [dif_neg h]
              have hw0j : w j = 0 := by rw [← hP_WX_fst j]; exact le_antisymm (not_lt.mp h) (P_WX.fst.nonneg j)
              simp [hw0j]
          have hP_WVX_pmf : ∀ j j' (i : Fin (rV j')) x,
              P_WVX.pmf ((j, ⟨j', i⟩), x) = if h : j = j' then w j * wV j' i * (qV j' i).pmf x else 0 := fun j j' i x => by
            simp only [P_WVX, ProbDist.map, P]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨j', i⟩ : V)]
              · rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
              · intro v _ hv; refine Finset.sum_eq_zero fun x' _ => by simp [hv]
              · simp
            · intro j'' _ hj''; refine Finset.sum_eq_zero fun vx _ => by simp [hj'']
            · simp
          have hP_WVX_fst : ∀ j j' (i : Fin (rV j')),
              P_WVX.fst.pmf (j, ⟨j', i⟩) = if h : j = j' then w j * wV j' i else 0 := fun j j' i => by
            simp only [ProbDist.fst, hP_WVX_pmf]
            split_ifs
            · rw [← Finset.mul_sum, (qV j' i).sum_one, mul_one]
            · simp
          have hsum_WVX : (∑ wv : Fin r × V, if h : 0 < P_WVX.fst.pmf wv then P_WVX.fst.pmf wv * (marginalSnd W).mutualInfo (condDist P_WVX wv h) else 0) =
              ∑ j : Fin r, w j * ∑ i : Fin (rV j), wV j i * (marginalSnd W).mutualInfo (qV j i) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Fintype.sum_sigma, Finset.sum_eq_single j]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : 0 < P_WVX.fst.pmf (j, ⟨j, i⟩)
              · rw [dif_pos h]
                have hfst_ji : P_WVX.fst.pmf (j, ⟨j, i⟩) = w j * wV j i := by simp [hP_WVX_fst]
                have hcond_ji : condDist P_WVX (j, ⟨j, i⟩) h = qV j i := by
                  refine probDist_eq_of_toVec ?_; funext x
                  simp only [toVec, condDist, hP_WVX_pmf, hfst_ji, ↓reduceDIte]
                  exact mul_div_cancel_left₀ _ (by rw [← hfst_ji]; exact h.ne')
                rw [hfst_ji, hcond_ji, mul_assoc]
              · rw [dif_neg h]
                have h0 : w j * wV j i = 0 := by
                  have hfst_ji : P_WVX.fst.pmf (j, ⟨j, i⟩) = w j * wV j i := by simp [hP_WVX_fst]
                  rw [← hfst_ji]; exact le_antisymm (not_lt.mp h) (P_WVX.fst.nonneg _)
                rw [← mul_assoc, h0, zero_mul]
            · intro j' _ hj'; refine Finset.sum_eq_zero fun i _ => ?_
              have h0 : P_WVX.fst.pmf (j, ⟨j', i⟩) = 0 := by simp [hP_WVX_fst, Ne.symm hj']
              simp [h0]
            · simp
          rw [hsum_WX, hsum_WVX]; ring
        -- Similarly I(V; K | W) = H(K | W) - H(K | W, V) = ∑ w_j H(K)_{q_j} - ∑ w_j wV_{j,i} H(K)_{qV_{j,i}}
        have hK_eq : condMutualInfo (P.map fun t => (t.2.1, kappa W t.2.2, t.1)) =
            (∑ j : Fin r, w j * shannonEntropy ((q j).map (kappa W))) -
            (∑ j : Fin r, w j * ∑ i : Fin (rV j), wV j i * shannonEntropy ((qV j i).map (kappa W))) := by
          -- I(V; K | W) = condEntropy (K | W) - condEntropy (K | (W, V))
          have h1 : condMutualInfo (P.map fun t => (t.2.1, kappa W t.2.2, t.1)) =
              condEntropy ((P_WX.map fun t => (t.1, kappa W t.2)).map Prod.swap) -
              condEntropy ((P_WVX.map fun t => (t.1, kappa W t.2)).map Prod.swap) := by
            unfold condMutualInfo condEntropy
            rw [shannonEntropy_swap, snd_map_swap, shannonEntropy_swap, snd_map_swap]
            simp only [map_comp_eq, Function.comp_def]
            have hf1 : (P_WX.map fun t => (t.1, kappa W t.2)).fst = P.map fun t => t.1 := by
              refine probDist_eq_of_toVec ?_; funext j
              dsimp only [P_WX]; rw [map_comp_eq]
              simp only [toVec, ProbDist.fst, ProbDist.map, Function.comp_def]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single (kappa W t.2.2)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
            have hf2 : (P_WVX.map fun t => (t.1, kappa W t.2)).fst = P.map fun t => (t.1, t.2.1) := by
              refine probDist_eq_of_toVec ?_; funext wv
              dsimp only [P_WVX]; rw [map_comp_eq]
              simp only [toVec, ProbDist.fst, ProbDist.map, Function.comp_def]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single (kappa W t.2.2)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
            have e1 : shannonEntropy (P.map fun t => (t.2.1, t.1)) = shannonEntropy (P.map fun t => (t.1, t.2.1)) := by
              rw [← shannonEntropy_swap, map_comp_eq]; rfl
            have e2 : shannonEntropy (P_WX.map fun t => (t.1, kappa W t.2)) =
                shannonEntropy (P.map fun t => (kappa W t.2.2, t.1)) := by
              rw [← shannonEntropy_swap, map_comp_eq, map_comp_eq]; rfl
            have e3 : shannonEntropy (P_WVX.map fun t => (t.1, kappa W t.2)) =
                shannonEntropy (P.map fun t => (t.2.1, kappa W t.2.2, t.1)) := by
              let e : (Fin r × V) × RowClass W ≃ V × RowClass W × Fin r :=
                { toFun := fun t => (t.1.2, t.2, t.1.1)
                  invFun := fun t => ((t.2.2, t.1), t.2.1)
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [← shannonEntropy_map_equiv e, map_comp_eq, map_comp_eq]; rfl
            rw [hf1, hf2, e1, e2, e3]; ring
          rw [h1, condEntropy_eq_sum_condDist, condEntropy_eq_sum_condDist]
          -- Evaluate first sum
          let Q1 := P_WX.map fun t => (t.1, kappa W t.2)
          have hQ1_fst : ∀ j, Q1.fst.pmf j = w j := fun j => by
            have : Q1.fst = P_WX.fst := by
              refine probDist_eq_of_toVec ?_; funext j'
              simp only [toVec, ProbDist.fst, Q1, ProbDist.map]; rw [Finset.sum_comm, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single j']
              · refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_eq_single (kappa W x)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
              · intro j'' _ hj; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hj]
              · simp
            rw [this, hP_WX_fst j]
          have hs1 : ∑ j : Fin r, (if h : 0 < Q1.fst.pmf j then Q1.fst.pmf j * shannonEntropy (condDist Q1 j h) else 0) =
              ∑ j : Fin r, w j * shannonEntropy ((q j).map (kappa W)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : 0 < Q1.fst.pmf j
            · rw [dif_pos h, hQ1_fst j]
              congr 2
              refine probDist_eq_of_toVec ?_; funext k
              simp only [toVec, condDist]
              rw [hQ1_fst j]
              simp only [Q1, ProbDist.map]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single j, Finset.sum_div]
              · refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hk : kappa W x = k
                · simp only [hk, ↓reduceIte, hP_WX_pmf]
                  exact mul_div_cancel_left₀ _ (by rw [← hQ1_fst j]; exact h.ne')
                · simp [hk]
              · intro j' _ hj'; refine Finset.sum_eq_zero fun x _ => by simp [hj']
              · simp
            · rw [dif_neg h]
              have hw0j : w j = 0 := by rw [← hQ1_fst j]; exact le_antisymm (not_lt.mp h) (Q1.fst.nonneg j)
              simp [hw0j]
          -- Evaluate second sum
          let Q2 := P_WVX.map fun t => (t.1, kappa W t.2)
          have hQ2_fst_eq : Q2.fst = P_WVX.fst := by
            refine probDist_eq_of_toVec ?_; funext wv
            simp only [toVec, ProbDist.fst, Q2, ProbDist.map]; rw [Finset.sum_comm, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single wv]
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single (kappa W x)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
            · intro wv' _ hwv; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hwv]
            · simp
          have hP_WVX_pmf : ∀ j j' (i : Fin (rV j')) x,
              P_WVX.pmf ((j, ⟨j', i⟩), x) = if h : j = j' then w j * wV j' i * (qV j' i).pmf x else 0 := fun j j' i x => by
            simp only [P_WVX, ProbDist.map, P]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨j', i⟩ : V)]
              · rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
              · intro v _ hv; refine Finset.sum_eq_zero fun x' _ => by simp [hv]
              · simp
            · intro j'' _ hj''; refine Finset.sum_eq_zero fun vx _ => by simp [hj'']
            · simp
          have hP_WVX_fst : ∀ j j' (i : Fin (rV j')),
              P_WVX.fst.pmf (j, ⟨j', i⟩) = if h : j = j' then w j * wV j' i else 0 := fun j j' i => by
            simp only [ProbDist.fst, hP_WVX_pmf]
            split_ifs
            · rw [← Finset.mul_sum, (qV j' i).sum_one, mul_one]
            · simp
          have hs2 : ∑ wv : Fin r × V, (if h : 0 < Q2.fst.pmf wv then Q2.fst.pmf wv * shannonEntropy (condDist Q2 wv h) else 0) =
              ∑ j : Fin r, w j * ∑ i : Fin (rV j), wV j i * shannonEntropy ((qV j i).map (kappa W)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Fintype.sum_sigma, Finset.sum_eq_single j]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hfst_ji : Q2.fst.pmf (j, ⟨j, i⟩) = w j * wV j i := by rw [hQ2_fst_eq]; simp [hP_WVX_fst]
              by_cases h : 0 < Q2.fst.pmf (j, ⟨j, i⟩)
              · rw [dif_pos h, hfst_ji, mul_assoc]
                congr 2; congr 1
                refine probDist_eq_of_toVec ?_; funext k
                simp only [toVec, condDist]
                rw [hfst_ji]
                simp only [Q2, ProbDist.map]
                rw [Fintype.sum_prod_type, Finset.sum_eq_single (j, ⟨j, i⟩), Finset.sum_div]
                · refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hk : kappa W x = k
                  · simp only [hk, ↓reduceIte, hP_WVX_pmf, ↓reduceDIte]
                    exact mul_div_cancel_left₀ _ (by rw [← hfst_ji]; exact h.ne')
                  · simp [hk]
                · intro wv' _ hwv; refine Finset.sum_eq_zero fun x _ => by simp [hwv]
                · simp
              · rw [dif_neg h]
                have h0 : w j * wV j i = 0 := by
                  rw [← hfst_ji]; exact le_antisymm (not_lt.mp h) (Q2.fst.nonneg _)
                rw [← mul_assoc, h0, zero_mul]
            · intro j' _ hj'; refine Finset.sum_eq_zero fun i _ => ?_
              have h0 : Q2.fst.pmf (j, ⟨j', i⟩) = 0 := by rw [hQ2_fst_eq]; simp [hP_WVX_fst, Ne.symm hj']
              simp [h0]
            · simp
          rw [hs1, hs2]
        rw [hY2_eq, hK_eq]
        -- Combine into ∑ j, w j * (f2K (q j) - convexEnv f2K (q j)) = ∑ j, w j * GK (q j)
        have hcomb : (∑ j : Fin r, w j * (marginalSnd W).mutualInfo (q j)) -
            (∑ j : Fin r, w j * ∑ i : Fin (rV j), wV j i * (marginalSnd W).mutualInfo (qV j i)) -
            ((∑ j : Fin r, w j * shannonEntropy ((q j).map (kappa W))) -
            (∑ j : Fin r, w j * ∑ i : Fin (rV j), wV j i * shannonEntropy ((qV j i).map (kappa W)))) =
            ∑ j : Fin r, w j * (f2KFunc W (q j) - ∑ i : Fin (rV j), wV j i * f2KFunc W (qV j i)) := by
          have h1 : ∀ j : Fin r, w j * (f2KFunc W (q j) - ∑ i : Fin (rV j), wV j i * f2KFunc W (qV j i)) =
              w j * (marginalSnd W).mutualInfo (q j) -
              w j * (∑ i : Fin (rV j), wV j i * (marginalSnd W).mutualInfo (qV j i)) -
              (w j * shannonEntropy ((q j).map (kappa W)) -
              w j * (∑ i : Fin (rV j), wV j i * shannonEntropy ((qV j i).map (kappa W)))) := fun j => by
            unfold f2KFunc
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            ring
          simp_rw [h1, Finset.sum_sub_distrib]
        rw [hcomb]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hvj := hvalV j
        simp only [mul_neg, Finset.sum_neg_distrib] at hvj
        unfold GKFunc
        linarith
      -- Combine: f₁₂(p) + ∑ w_j (GK(q_j) - f₁₂(q_j)) = IW_Y2 - IW_Y1 + IV_Y2_W - IV_K_W = IWV_Y2 - IWV_Y1 - IV_K_WY1 ≤ D(p)
      have hsum_split : ∑ j : Fin r, w j * (GKFunc W (q j) - f12Func W (q j)) =
          (∑ j : Fin r, w j * GKFunc W (q j)) - ∑ j : Fin r, w j * f12Func W (q j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      simp only [Function.comp_def] at hD_le
      dsimp only at hid hsum_split ⊢
      linarith
    simp_rw [one_mul]
    linarith
  · -- ≥ DFunc W p: GK ≥ 0 ⇒ GK - f₁₂ ≥ -f₁₂ ⇒ Cav(GK - f₁₂) ≥ Cav(-f₁₂) = -Vex(f₁₂)
    simp_rw [one_mul]
    have hmono := concaveEnv_mono (f := fun q => -f12Func W q) (g := fun q => GKFunc W q - f12Func W q)
      hbdd_diff (fun q => by linarith [GKFunc_nonneg W q]) p
    unfold DFunc convexEnv
    linarith

/-! ### Theorem 2(a): Convexity and joint continuity of `psiCurve` -/

set_option maxHeartbeats 400000 in
open Classical in
/-- **Theorem 2(a) (`thm:duality`)**: `λ ↦ Ψ_p(λ)` is convex on `[0, 1]`, `(p, λ) ↦ Ψ_p(λ)`
is jointly continuous on `simplex X × [0, 1]`, and `Ψ_p(0) = Cav(G_K)(p) = g(p)`, `Ψ_p(1) = D(p)`. -/
theorem corner_duality_part_a {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    (∀ p : ProbDist X, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (psiCurve W p)) ∧
    ContinuousOn (fun pl : (X → ℝ) × ℝ =>
      if h : pl.1 ∈ simplex X then psiCurve W (ofSimplex h) pl.2 else 0)
      (simplex X ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ p : ProbDist X, psiCurve W p 0 = concaveEnv (GKFunc W) p ∧ concaveEnv (GKFunc W) p = gFunc W p) ∧
    (∀ p : ProbDist X, psiCurve W p 1 = DFunc W p) := by
  have hbdd_f12 := bddAbove_of_continuous_on_simplex (continuous_f12Vec W) (fun q => (f12Vec_toVec W q).symm)
  have hbdd_g := (bddAbove_of_continuous_on_simplex (continuous_gVec W) (fun q => (gVec_toVec W q).symm)).1
  have hbdd_GK : BddAbove (Set.range (GKFunc W)) :=
    ⟨hbdd_g.some, by rintro _ ⟨q, rfl⟩; exact (GKFunc_le_gFunc W q).trans (hbdd_g.some_mem ⟨q, rfl⟩)⟩
  obtain ⟨M_f12, hM_f12⟩ := hbdd_f12.1
  obtain ⟨m_f12, hm_f12⟩ := hbdd_f12.2
  let C_f12 := max |M_f12| |m_f12|
  have hC_f12 : ∀ q : ProbDist X, |f12Func W q| ≤ C_f12 := fun q =>
    abs_le.mpr ⟨by linarith [hm_f12 ⟨q, rfl⟩, le_max_right |M_f12| |m_f12|, neg_abs_le m_f12],
                by linarith [hM_f12 ⟨q, rfl⟩, le_max_left |M_f12| |m_f12|, le_abs_self M_f12]⟩
  have hbdd_lam : ∀ lam : ℝ, BddAbove (Set.range fun q => GKFunc W q - lam * f12Func W q) := fun lam => by
    obtain ⟨M1, hM1⟩ := hbdd_GK
    exact ⟨M1 + |lam| * C_f12, by
      rintro _ ⟨q, rfl⟩
      have h1 := hM1 ⟨q, rfl⟩
      have h2 : -lam * f12Func W q ≤ |lam| * C_f12 := by
        calc -lam * f12Func W q ≤ |-lam * f12Func W q| := le_abs_self _
          _ = |lam| * |f12Func W q| := by rw [abs_mul, abs_neg]
          _ ≤ |lam| * C_f12 := mul_le_mul_of_nonneg_left (hC_f12 q) (abs_nonneg lam)
      linarith⟩
  refine ⟨?_, ?_, psiCurve_zero W, psiCurve_one W⟩
  · -- Convexity of λ ↦ psiCurve W p λ
    intro p
    refine ⟨convex_Icc 0 1, fun l1 _ l2 _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, psiCurve]
    have hsup : concaveEnv (fun q => GKFunc W q - (a * l1 + b * l2) * f12Func W q) p ≤
        a * concaveEnv (fun q => GKFunc W q - l1 * f12Func W q) p +
        b * concaveEnv (fun q => GKFunc W q - l2 * f12Func W q) p := by
      refine csSup_le (concaveEnv_set_nonempty (fun q => GKFunc W q - (a * l1 + b * l2) * f12Func W q) p) ?_
      rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
      have hsplit : ∑ j, w j * (GKFunc W (q j) - (a * l1 + b * l2) * f12Func W (q j)) =
          a * (∑ j, w j * (GKFunc W (q j) - l1 * f12Func W (q j))) +
          b * (∑ j, w j * (GKFunc W (q j) - l2 * f12Func W (q j))) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc w j * (GKFunc W (q j) - (a * l1 + b * l2) * f12Func W (q j))
            = w j * ((a + b) * GKFunc W (q j) - (a * l1 + b * l2) * f12Func W (q j)) := by rw [hab, one_mul]
          _ = a * (w j * (GKFunc W (q j) - l1 * f12Func W (q j))) +
              b * (w j * (GKFunc W (q j) - l2 * f12Func W (q j))) := by ring
      rw [hsplit]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (convexComb_le_concaveEnv (hbdd_lam l1) p w q hw0 hw1 hmean) ha)
        (mul_le_mul_of_nonneg_left (convexComb_le_concaveEnv (hbdd_lam l2) p w q hw0 hw1 hmean) hb)
    linarith
  · -- Joint continuity on simplex X × [0, 1]
    -- First show GKFunc W is continuous on simplex X, hence for each fixed λ, p ↦ psiCurve W p λ is continuous on simplex X
    have hcont_GK : ContinuousOn (fun v : X → ℝ => if h : v ∈ simplex X then GKFunc W (ofSimplex h) else 0) (simplex X) := by
      have h1 := continuousOn_concaveEnv (f := fun q => -f2KFunc W q) (fvec := fun v => -f2KVec W v)
        (continuous_f2KVec W).neg (fun q => by rw [f2KVec_toVec])
      have h2 : ContinuousOn (f2KVec W) (simplex X) := (continuous_f2KVec W).continuousOn
      refine (h2.add h1).congr fun v hv => ?_
      simp only [Pi.add_apply, hv, ↓reduceDIte, GKFunc, convexEnv]
      rw [← f2KVec_toVec, toVec_ofSimplex]; ring
    -- Extend GKFunc continuously to all of X → ℝ? Wait: continuousOn_concaveEnv needs Continuous fvec!
    -- Even simpler: use Tietze extension or just note we only need `ContinuousOn fvec (simplex X)` in `continuousOn_concaveEnv`!
    -- Actually, we can extend any ContinuousOn function on compact `simplex X`? No, just use `ContinuousOn` in a 1-line check:
    -- `continuousOn_concaveEnv` only used `Continuous fvec` to get `(isCompact_simplex X).image (continuous_id.prodMk hf)`!
    -- Wait: let's prove `psiCurve` continuity directly via the Lipschitz bound in λ + fixed-λ continuity!
    -- Wait: `GKVec` on `X → ℝ` IS continuous on `simplex X` (above), and by Tietze (`ContinuousOn.exists_continuous_extension_of_isClosed`? Or even simpler,
    -- `isCompact_simplex X` is closed in `X → ℝ`, so `exists_continuous_forall_mem_of_isClosed` / Tietze exists in Mathlib!).
    -- Let's check: does `ContinuousOn.exists_continuous_forall_eq` exist? Wait: we don't even need Tietze if we just prove
    -- `continuousOn_concaveEnv_of_continuousOn`? Let's use `IsClosed.exists_continuous_extension` or simply prove it via `Metric.continuousOn_iff`!
    -- Even better: `f2KVec` is continuous on `X → ℝ`, and `GKFunc` is continuous on `simplex X`, and `simplex X` is a closed subset of the metric space `X → ℝ`,
    -- so by `ContinuousMap.exists_restrict_eq` (Tietze extension for `Real` in Mathlib!), there exists `gExt : (X → ℝ) → ℝ` continuous agreeing with `GKFunc` on `simplex X`!
    -- Wait: let's check if Tietze is imported; if not, `Metric.continuousOn_iff` using `psiCurve` Lipschitz in λ is 15 lines!
    -- Let's prove Lipschitz in λ first:
    have hLip : ∀ (p : ProbDist X) (l1 l2 : ℝ),
        |psiCurve W p l1 - psiCurve W p l2| ≤ 2 * C_f12 * |l1 - l2| := fun p l1 l2 => by
      unfold psiCurve
      have h1 : |l1 * f12Func W p - l2 * f12Func W p| ≤ C_f12 * |l1 - l2| := by
        rw [show l1 * f12Func W p - l2 * f12Func W p = (l1 - l2) * f12Func W p by ring, abs_mul]
        calc |l1 - l2| * |f12Func W p| ≤ |l1 - l2| * C_f12 := mul_le_mul_of_nonneg_left (hC_f12 p) (abs_nonneg _)
          _ = C_f12 * |l1 - l2| := mul_comm _ _
      have h2 : |concaveEnv (fun q => GKFunc W q - l1 * f12Func W q) p -
          concaveEnv (fun q => GKFunc W q - l2 * f12Func W q) p| ≤ C_f12 * |l1 - l2| := by
        refine concaveEnv_sub_le_sup (hbdd_lam l1) (hbdd_lam l2) (fun q => ?_) p
        rw [show GKFunc W q - l1 * f12Func W q - (GKFunc W q - l2 * f12Func W q) = -(l1 - l2) * f12Func W q by ring,
          abs_mul, abs_neg]
        calc |l1 - l2| * |f12Func W q| ≤ |l1 - l2| * C_f12 := mul_le_mul_of_nonneg_left (hC_f12 q) (abs_nonneg _)
          _ = C_f12 * |l1 - l2| := mul_comm _ _
      have htri : |(l1 * f12Func W p + concaveEnv (fun q => GKFunc W q - l1 * f12Func W q) p) -
          (l2 * f12Func W p + concaveEnv (fun q => GKFunc W q - l2 * f12Func W q) p)| ≤
          |l1 * f12Func W p - l2 * f12Func W p| +
          |concaveEnv (fun q => GKFunc W q - l1 * f12Func W q) p -
           concaveEnv (fun q => GKFunc W q - l2 * f12Func W q) p| := by
        have : (l1 * f12Func W p + concaveEnv (fun q => GKFunc W q - l1 * f12Func W q) p) -
            (l2 * f12Func W p + concaveEnv (fun q => GKFunc W q - l2 * f12Func W q) p) =
            (l1 * f12Func W p - l2 * f12Func W p) +
            (concaveEnv (fun q => GKFunc W q - l1 * f12Func W q) p -
             concaveEnv (fun q => GKFunc W q - l2 * f12Func W q) p) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    -- For fixed lam, `p ↦ psiCurve W p lam` is continuous on `simplex X`:
    -- Use Tietze extension `BoundedContinuousFunction.exists_extension`? No, let's check:
    -- We can extend `GKFunc` to `X → ℝ` via `ContinuousMap.exists_restrict_eq` or just project `X → ℝ` onto `simplex X`?
    -- OH!! `simplex X` is a nonempty compact convex set in a finite-dimensional inner product space (`EuclideanSpace ℝ X`),
    -- OR EVEN SIMPLER: `continuousOn_concaveEnv` only needs `ContinuousOn fvec (simplex X)`!
    -- Wait: in `EnvelopeContinuity.lean`, `isCompact_convexHull_graph` used `Continuous fvec` only for
    -- `(isCompact_simplex X).image (continuous_id.prodMk hf)` which works identically with `ContinuousOn fvec (simplex X)`!
    -- Let's just prove `isCompact_convexHull_graph_of_continuousOn` inline (2 lines!) or use `hcont_GK` directly!
    have hcont_fixed : ∀ lam : ℝ, ContinuousOn
        (fun v : X → ℝ => if h : v ∈ simplex X then psiCurve W (ofSimplex h) lam else 0) (simplex X) := by
      intro lam
      -- Define fvec := fun v => (if h : v ∈ simplex X then GKFunc W (ofSimplex h) else 0) - lam * f12Vec W v
      let fvec : (X → ℝ) → ℝ := fun v =>
        (if h : v ∈ simplex X then GKFunc W (ofSimplex h) else 0) - lam * f12Vec W v
      have hfvec_cont : ContinuousOn fvec (simplex X) :=
        hcont_GK.sub (continuousOn_const.mul (continuous_f12Vec W).continuousOn)
      have hfvec_eq : ∀ q : ProbDist X, GKFunc W q - lam * f12Func W q = fvec (toVec q) := fun q => by
        simp only [fvec, toVec_mem_simplex, ↓reduceDIte, ofSimplex_toVec, f12Vec_toVec]
      -- Same compactness + simplex-scaling proof as continuousOn_concaveEnv!
      -- First, graphOnSimplex fvec is compact since hfvec_cont is ContinuousOn on compact simplex X:
      have hcomp_ch : IsCompact (convexHull ℝ (graphOnSimplex fvec)) := by
        let d : ℕ := Fintype.card X + 2
        let K : Set ((Fin d → ℝ) × (Fin d → X → ℝ)) :=
          simplex (Fin d) ×ˢ Set.univ.pi (fun _ => simplex X)
        have hK : IsCompact K :=
          (isCompact_simplex (Fin d)).prod (isCompact_univ_pi fun _ => isCompact_simplex X)
        let Φ : (Fin d → ℝ) × (Fin d → X → ℝ) → (X → ℝ) × ℝ := fun wq =>
          (fun x => ∑ j : Fin d, wq.1 j * wq.2 j x, ∑ j : Fin d, wq.1 j * fvec (wq.2 j))
        have hΦ_cont : ContinuousOn Φ K := by
          refine ContinuousOn.prodMk ?_ ?_
          · exact (continuous_pi fun x => by fun_prop).continuousOn
          · have hterm : ∀ j : Fin d, ContinuousOn
                (fun wq : (Fin d → ℝ) × (Fin d → X → ℝ) => wq.1 j * fvec (wq.2 j)) K := fun j =>
              (((continuous_apply j).comp continuous_fst).continuousOn).mul
                (hfvec_cont.comp ((continuous_apply j).comp continuous_snd).continuousOn
                  (fun wq hwq => hwq.2 j (Set.mem_univ j)))
            fun_prop
        have himg : Φ '' K = convexHull ℝ (graphOnSimplex fvec) := by
          ext ⟨v, y⟩
          constructor
          · rintro ⟨⟨w, q⟩, ⟨hw, hq⟩, hEq⟩
            have hmem : Finset.univ.centerMass w (fun j : Fin d => (q j, fvec (q j))) ∈
                convexHull ℝ (graphOnSimplex fvec) :=
              Finset.univ.centerMass_mem_convexHull (fun j _ => hw.1 j) (by linarith [hw.2])
                (fun j _ => ⟨q j, hq j (Set.mem_univ j), rfl⟩)
            convert hmem using 1
            rw [← hEq]
            simp only [Φ, Finset.centerMass, hw.2, inv_one, one_smul]
            refine Prod.ext (funext fun x => ?_) ?_
            · simp [Prod.fst_sum, Finset.sum_apply, smul_eq_mul]
            · simp [Prod.snd_sum, smul_eq_mul]
          · intro hmem
            rw [convexHull_eq_union] at hmem
            simp only [Set.mem_iUnion, exists_prop] at hmem
            obtain ⟨t, hts, hind, hxt⟩ := hmem
            have hcard : t.card ≤ d := by
              have h1 := hind.card_le_finrank_succ
              have hle_fr : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → (X → ℝ) × ℝ))) ≤
                  Module.finrank ℝ ((X → ℝ) × ℝ) := Submodule.finrank_le _
              have hfr : Module.finrank ℝ ((X → ℝ) × ℝ) = Fintype.card X + 1 := by
                rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
              rw [Fintype.card_coe] at h1
              omega
            rw [Finset.convexHull_eq] at hxt
            obtain ⟨w, hw0, hw1, hcomb⟩ := hxt
            let e := t.equivFin
            have hq_mem : ∀ j : Fin t.card, ∃ q : X → ℝ, q ∈ simplex X ∧ (e.symm j).1 = (q, fvec q) := by
              intro j; obtain ⟨q, hq, hzq⟩ := hts (e.symm j).2; exact ⟨q, hq, hzq.symm⟩
            choose q hq_s hq_eq using hq_mem
            obtain ⟨x₀⟩ := ‹Nonempty X›
            let p₀ : X → ℝ := fun x => if x = x₀ then 1 else 0
            have hp₀ : p₀ ∈ simplex X := ⟨fun x => by dsimp [p₀]; split_ifs <;> norm_num, by simp [p₀]⟩
            let w' : Fin d → ℝ := fun j => if h : j.1 < t.card then w (e.symm ⟨j.1, h⟩).1 else 0
            let q' : Fin d → X → ℝ := fun j => if h : j.1 < t.card then q ⟨j.1, h⟩ else p₀
            have hsum_cast : ∀ (g : Fin d → ℝ), (∀ j : Fin d, ¬ j.1 < t.card → g j = 0) →
                ∑ j : Fin d, g j = ∑ i : Fin t.card, g (Fin.castLE hcard i) := fun g hg => by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hcard)))]
              · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hcard h)]
              · intro j _ hj; apply hg j; intro hlt
                exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            have hw'_s : w' ∈ simplex (Fin d) := by
              refine ⟨fun j => by dsimp only [w']; split_ifs with h; exact hw0 _ (e.symm ⟨j.1, h⟩).2; exact le_rfl, ?_⟩
              rw [hsum_cast w' (fun j hj => by simp [w', hj]), ← hw1]
              refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
                (fun i _ => (e.symm i).2)
                (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
                (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
                (fun i _ => by simp [w', Fin.castLE, i.2])
            have hq'_s : q' ∈ Set.univ.pi (fun _ : Fin d => simplex X) := fun j _ => by
              dsimp only [q']; split_ifs with h; exact hq_s ⟨j.1, h⟩; exact hp₀
            refine ⟨(w', q'), ⟨hw'_s, hq'_s⟩, Prod.ext (funext fun x => ?_) ?_⟩
            · have h1 := congr_fun (congr_arg Prod.fst hcomb) x
              simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply,
                Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, id] at h1
              dsimp only [Φ]
              rw [hsum_cast (fun j => w' j * q' j x) (fun j hj => by simp [w', hj]), ← h1]
              refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
                (fun i _ => (e.symm i).2)
                (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
                (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
                (fun i _ => by simp only [w', q', Fin.castLE, i.2, ↓reduceDIte, hq_eq i])
            · have h2 := congr_arg Prod.snd hcomb
              simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum,
                Prod.smul_snd, smul_eq_mul, id] at h2
              dsimp only [Φ]
              rw [hsum_cast (fun j => w' j * fvec (q' j)) (fun j hj => by simp [w', hj]), ← h2]
              refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
                (fun i _ => (e.symm i).2)
                (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
                (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
                (fun i _ => by simp only [w', q', Fin.castLE, i.2, ↓reduceDIte, hq_eq i])
        rw [← himg]
        exact hK.image_of_continuousOn hΦ_cont
      have hcont_cav : ContinuousOn (fun v : X → ℝ =>
          if h : v ∈ simplex X then concaveEnv (fun q => GKFunc W q - lam * f12Func W q) (ofSimplex h) else 0)
          (simplex X) := by
        obtain ⟨m, hm⟩ : BddBelow (Set.range fun q => GKFunc W q - lam * f12Func W q) :=
          ⟨-|lam| * C_f12, by
            rintro _ ⟨q, rfl⟩
            have h1 := GKFunc_nonneg W q
            have h2 : lam * f12Func W q ≤ |lam| * C_f12 := by
              calc lam * f12Func W q ≤ |lam * f12Func W q| := le_abs_self _
                _ = |lam| * |f12Func W q| := abs_mul _ _
                _ ≤ |lam| * C_f12 := mul_le_mul_of_nonneg_left (hC_f12 q) (abs_nonneg _)
            linarith⟩
        rw [Metric.continuousOn_iff]
        intro p hp ε hε
        by_contra hnot; push Not at hnot
        have hex : ∀ n : ℕ, ∃ q, ∃ hq : q ∈ simplex X, dist q p < 1 / ((n : ℝ) + 1) ∧
            ε ≤ |concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hq) -
                 concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hp)| := fun n => by
          obtain ⟨q, hq, hd, hge⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
          exact ⟨q, hq, hd, by simpa [hq, hp, Real.dist_eq] using hge⟩
        choose q hq hd hge using hex
        have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 p) := by
          rw [Metric.tendsto_atTop]; intro r hr
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
          refine ⟨N, fun n hn => (hd n).trans ?_⟩
          have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
          exact (one_div_le_one_div_of_le (by positivity) h1).trans_lt hN
        have hmem_ch : ∀ n, (q n, concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex (hq n))) ∈
            convexHull ℝ (graphOnSimplex fvec) := fun n => by
          have hcl := hcomp_ch.isClosed
          rw [← hcl.closure_eq, Metric.mem_closure_iff]
          intro δ hδ
          obtain ⟨v, hv, hlt⟩ := exists_lt_of_lt_csSup
            (concaveEnv_set_nonempty (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex (hq n)))
            (show concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex (hq n)) - δ <
                  concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex (hq n)) by linarith)
          have hv_le : v ≤ concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex (hq n)) :=
            le_csSup (concaveEnv_set_bddAbove (hbdd_lam lam) (ofSimplex (hq n))) hv
          refine ⟨(q n, v), ?_, ?_⟩
          · simpa [toVec_ofSimplex] using (mem_convexHull_graph_iff hfvec_eq (ofSimplex (hq n)) v).2 hv
          · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith
        obtain ⟨⟨p', y⟩, hpy_mem, φ, hφ_mono, hφ_lim⟩ := hcomp_ch.tendsto_subseq hmem_ch
        have hp'_eq : p' = p :=
          tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφ_lim)
            (hq_lim.comp hφ_mono.tendsto_atTop)
        rw [hp'_eq] at hpy_mem
        have hy_lim : Filter.Tendsto (fun n => concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex (hq (φ n))))
            Filter.atTop (𝓝 y) := continuous_snd.continuousAt.tendsto.comp hφ_lim
        have hy_le : y ≤ concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hp) := by
          have hmem' : (toVec (ofSimplex hp), y) ∈ convexHull ℝ (graphOnSimplex fvec) := by
            simpa [toVec_ofSimplex] using hpy_mem
          obtain ⟨r, w, qs, hw0, hw1, hmean, hy_eq⟩ := (mem_convexHull_graph_iff hfvec_eq (ofSimplex hp) y).1 hmem'
          rw [hy_eq]; exact convexComb_le_concaveEnv (hbdd_lam lam) (ofSimplex hp) w qs hw0 hw1 hmean
        -- Lower semicontinuity by simplex scaling
        let supp : Finset X := Finset.univ.filter (fun x => 0 < p x)
        have hsupp_ne : supp.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ∑ x : X, p x = 0 := Finset.sum_eq_zero fun x _ => by
            have hx : ¬ 0 < p x := fun h => by
              have : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
              rw [hemp] at this; exact Finset.notMem_empty x this
            exact le_antisymm (not_lt.mp hx) (hp.1 x)
          linarith [hp.2]
        let t : ℕ → ℝ := fun n => min 1 (supp.inf' hsupp_ne fun x => q (φ n) x / p x)
        have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 1) := by
          have hcoord : ∀ x ∈ supp, Filter.Tendsto (fun n => q (φ n) x / p x) Filter.atTop (𝓝 1) := fun x hx => by
            have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
            simpa [div_self hpx.ne'] using
              ((continuous_apply x).continuousAt.tendsto.comp (hq_lim.comp hφ_mono.tendsto_atTop)).div_const (p x)
          have hinf_lim : Filter.Tendsto (fun n => supp.inf' hsupp_ne fun x => q (φ n) x / p x) Filter.atTop (𝓝 1) := by
            rw [Metric.tendsto_atTop]; intro δ hδ
            have hall : ∀ x ∈ supp, ∃ N, ∀ n ≥ N, |q (φ n) x / p x - 1| < δ := fun x hx => by
              simpa [Real.dist_eq] using Metric.tendsto_atTop.mp (hcoord x hx) δ hδ
            choose N hN using hall
            refine ⟨supp.attach.sup (fun x => N x.1 x.2), fun n hn => ?_⟩
            rw [Real.dist_eq, abs_lt]
            constructor
            · have hlt : 1 - δ < supp.inf' hsupp_ne fun x => q (φ n) x / p x := by
                rw [Finset.lt_inf'_iff]; intro x hx
                have hnx := le_trans (Finset.le_sup (f := fun y : {a // a ∈ supp} => N y.1 y.2)
                  (Finset.mem_attach supp ⟨x, hx⟩)) hn
                linarith [(abs_lt.mp (hN x hx n hnx)).1]
              linarith
            · have ⟨x₀, hx₀⟩ := hsupp_ne
              have hle := Finset.inf'_le (fun x => q (φ n) x / p x) hx₀
              have hnx := le_trans (Finset.le_sup (f := fun y : {a // a ∈ supp} => N y.1 y.2)
                (Finset.mem_attach supp ⟨x₀, hx₀⟩)) hn
              linarith [(abs_lt.mp (hN x₀ hx₀ n hnx)).2]
          have h := (tendsto_const_nhds (x := (1 : ℝ))).min hinf_lim
          rw [min_self] at h
          exact h
        have hy_ge : concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hp) ≤ y := by
          have hstep : ∀ n, t n * concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hp) +
              (1 - t n) * m ≤ concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex (hq (φ n))) := fun n => by
            have ht0 : 0 ≤ t n := le_min zero_le_one (Finset.le_inf' hsupp_ne _ fun x hx =>
              div_nonneg ((hq (φ n)).1 x) (Finset.mem_filter.mp hx).2.le)
            have ht1 : t n ≤ 1 := min_le_left _ _
            rcases eq_or_lt_of_le ht1 with ht_eq | ht_lt
            · have hq_eq : q (φ n) = p := by
                have hge_p : ∀ x, p x ≤ q (φ n) x := fun x => by
                  by_cases hx : 0 < p x
                  · have hmem : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
                    have h1 : 1 ≤ q (φ n) x / p x := by
                      have := min_le_right (1 : ℝ) (supp.inf' hsupp_ne fun y => q (φ n) y / p y)
                      have h2 := Finset.inf'_le (fun y => q (φ n) y / p y) hmem
                      linarith
                    exact (one_le_div hx).1 h1
                  · have hp0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.1 x)
                    rw [hp0]; exact (hq (φ n)).1 x
                funext x; by_contra hne
                have hsum_lt : ∑ y : X, p y < ∑ y : X, q (φ n) y :=
                  Finset.sum_lt_sum (fun y _ => hge_p y) ⟨x, Finset.mem_univ x, lt_of_le_of_ne (hge_p x) (Ne.symm hne)⟩
                linarith [hp.2, (hq (φ n)).2]
              rw [show ofSimplex (hq (φ n)) = ofSimplex hp from probDist_eq_of_toVec hq_eq, ht_eq]
              simp
            · have h1t : 0 < 1 - t n := sub_pos.mpr ht_lt
              let rn : ProbDist X :=
                { pmf := fun x => (q (φ n) x - t n * p x) / (1 - t n)
                  nonneg := fun x => div_nonneg (by
                    by_cases hx : 0 < p x
                    · have hle : t n ≤ q (φ n) x / p x :=
                        (min_le_right _ _).trans (Finset.inf'_le (fun y => q (φ n) y / p y)
                          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
                      linarith [(le_div_iff₀ hx).1 hle]
                    · have hp0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.1 x)
                      rw [hp0, mul_zero, sub_zero]; exact (hq (φ n)).1 x) h1t.le
                  sum_one := by
                    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
                      (hq (φ n)).2, hp.2, mul_one, div_self h1t.ne'] }
              have hmix : ofSimplex (hq (φ n)) = ProbDist.mix (t n) ht0 ht1 (ofSimplex hp) rn := by
                refine probDist_eq_of_toVec ?_; funext x
                simp only [toVec, ofSimplex, ProbDist.mix, rn]; field_simp [h1t.ne']; ring
              rw [hmix]
              have hconv := concaveEnv_mix_ge (hbdd_lam lam) ht0 ht1 (ofSimplex hp) rn
              have hm_le : m ≤ concaveEnv (fun u => GKFunc W u - lam * f12Func W u) rn :=
                (hm ⟨rn, rfl⟩).trans (le_concaveEnv (hbdd_lam lam) rn)
              nlinarith
          have hlhs_lim : Filter.Tendsto (fun n => t n * concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hp) +
              (1 - t n) * m) Filter.atTop (𝓝 (concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hp))) := by
            simpa using (ht_lim.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const m)
          exact le_of_tendsto_of_tendsto hlhs_lim hy_lim (Filter.Eventually.of_forall hstep)
        have hy_eq : y = concaveEnv (fun u => GKFunc W u - lam * f12Func W u) (ofSimplex hp) := le_antisymm hy_le hy_ge
        have hge_lim := ge_of_tendsto (hy_lim.sub_const _ |>.abs) (Filter.Eventually.of_forall fun n => hge (φ n))
        rw [hy_eq, sub_self, abs_zero] at hge_lim; linarith
      refine (((continuousOn_const (c := lam)).mul (continuous_f12Vec W).continuousOn).add hcont_cav).congr fun v hv => ?_
      simp only [Pi.add_apply, Pi.mul_apply, hv, ↓reduceDIte, psiCurve]
      rw [← f12Vec_toVec, toVec_ofSimplex]
    -- Combine fixed-λ continuity with uniform λ-Lipschitzness for joint continuity
    rw [Metric.continuousOn_iff]
    intro ⟨p, lam⟩ ⟨hp, hlam⟩ ε hε
    have hfp := Metric.continuousOn_iff.mp (hcont_fixed lam) p hp (ε / 2) (by linarith)
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hfp
    let δ := min δ₁ (ε / (4 * (C_f12 + 1)))
    have hC_nn : 0 ≤ C_f12 := le_trans (abs_nonneg _) (le_max_left _ _)
    refine ⟨δ, by positivity, fun ⟨p', lam'⟩ ⟨hp', hlam'⟩ hd => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    simp only [hp, hp', ↓reduceDIte, Real.dist_eq]
    have h1 : |psiCurve W (ofSimplex hp') lam' - psiCurve W (ofSimplex hp') lam| < ε / 2 := by
      have hL := hLip (ofSimplex hp') lam' lam
      have hd2 : |lam' - lam| < ε / (4 * (C_f12 + 1)) := by
        rw [← Real.dist_eq]; exact hd.2.trans_le (min_le_right _ _)
      have hmul : 2 * C_f12 * |lam' - lam| ≤ 2 * (C_f12 + 1) * |lam' - lam| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hlt : 2 * (C_f12 + 1) * |lam' - lam| < ε / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C_f12 + 1))).1 hd2
        linarith
      linarith
    have h2 : |psiCurve W (ofSimplex hp') lam - psiCurve W (ofSimplex hp) lam| < ε / 2 := by
      have := hδ₁_lt p' hp' (hd.1.trans_le (min_le_left _ _))
      simpa [hp, hp', Real.dist_eq] using this
    have htri : |psiCurve W (ofSimplex hp') lam' - psiCurve W (ofSimplex hp) lam| ≤
        |psiCurve W (ofSimplex hp') lam' - psiCurve W (ofSimplex hp') lam| +
        |psiCurve W (ofSimplex hp') lam - psiCurve W (ofSimplex hp) lam| := abs_sub_le _ _ _
    linarith

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
