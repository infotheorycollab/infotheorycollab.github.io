import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CitedInputs
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope

/-! # The BSSC row and column merge identities -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private lemma map_pair_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : ProbDist α) (f : α → β) (g : α → γ) :
    (Q.map (fun a => (f a, g a))).fst = Q.map f := by
  classical
  refine probDist_eq_of_pmf_eq fun b => ?_
  simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · rw [if_pos h, Finset.sum_eq_single (g a)]
    · simp [h]
    · intro c _ hc; simp [hc.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]; refine Finset.sum_eq_zero fun c _ => by simp [h]

private lemma map_pair_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : ProbDist α) (f : α → β) (g : α → γ) :
    (Q.map (fun a => (f a, g a))).snd = Q.map g := by
  classical
  refine probDist_eq_of_pmf_eq fun c => ?_
  simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = c
  · rw [if_pos h, Finset.sum_eq_single (f a)]
    · simp [h]
    · intro b _ hb; simp [hb.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]; refine Finset.sum_eq_zero fun b _ => by simp [h]

/-- **Theorem 4(b), Column Merge Lemma (`eq:col_merge`):**
For any finite DMBC `T`, any deterministic encoder `X = f(U, V) = f'(U, φ(V))` factoring through
a column merge `φ : V → V'`, and any `Puv : ProbDist (U × V)`, letting `P` and `P'` be the
induced `(U, V, X)` and `(U, V', X)` distributions,
`G_T(α, b; P') - G_T(α, b; P) = I(V; U | V') - I(V; Z | V') ≥ 0`. -/
theorem column_merge_lemma {X Y Z U V V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype V']
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ)
    (f : U → V → X) (f' : U → V' → X) (φ : V → V')
    (hfactor : ∀ u v, f u v = f' u (φ v))
    (Puv : ProbDist (U × V)) :
    let P : ProbDist (U × V × X) := Puv.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))
    let P' : ProbDist (U × V' × X) := Puv.map (fun uv => (uv.1, φ uv.2, f' uv.1 (φ uv.2)))
    let Jfull : ProbDist ((U × V) × (Y × Z)) :=
      { pmf := fun uv_yz => Puv.pmf uv_yz.1 * T.trans (f uv_yz.1.1 uv_yz.1.2) uv_yz.2
        nonneg := fun uv_yz => mul_nonneg (Puv.nonneg _) (T.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, T.sum_one, mul_one, Puv.sum_one] }
    let IV_U_V' := condMutualInfo (Puv.map (fun uv => (uv.2, uv.1, φ uv.2)))
    let IV_Z_V' := condMutualInfo (Jfull.map (fun t => (t.1.2, t.2.2, φ t.1.2)))
    dualFuncG T α b P' - dualFuncG T α b P = IV_U_V' - IV_Z_V' ∧
    0 ≤ dualFuncG T α b P' - dualFuncG T α b P := by
  intro P P' Jfull IV_U_V' IV_Z_V'
  -- Step 1: Identify bcDualJoint T P and bcDualJoint T P' as pushforwards of Jfull
  have hJP : bcDualJoint T P = Jfull.map (fun t => ((t.1.1, t.1.2, f t.1.1 t.1.2), t.2)) := by
    classical
    refine probDist_eq_of_pmf_eq fun z => ?_
    rcases z with ⟨⟨u, v, x⟩, ⟨y, z0⟩⟩
    simp only [bcDualJoint, ProbDist.map, P, Jfull, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v' _ => ?_
    by_cases huv : (u', v', f u' v') = (u, v, x)
    · rcases Prod.mk.inj huv with ⟨rfl, huv2⟩
      rcases Prod.mk.inj huv2 with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      symm
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single z0]
        · simp
        · intro z' _ hz'; simp [hz']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => by simp [hy']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [huv, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ => by simp [huv]
  have hJP' : bcDualJoint T P' = Jfull.map (fun t => ((t.1.1, φ t.1.2, f' t.1.1 (φ t.1.2)), t.2)) := by
    classical
    refine probDist_eq_of_pmf_eq fun z => ?_
    rcases z with ⟨⟨u, v', x⟩, ⟨y, z0⟩⟩
    simp only [bcDualJoint, ProbDist.map, P', Jfull, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : (u', φ v, f' u' (φ v)) = (u, v', x)
    · rcases Prod.mk.inj huv with ⟨rfl, huv2⟩
      rcases Prod.mk.inj huv2 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, hfactor]
      symm
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single z0]
        · simp
        · intro z' _ hz'; simp [hz']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => by simp [hy']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [huv, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ => by simp [huv]
  -- Step 2: Unchanged marginals (Y, Z, (U, Y), E[b(X)])
  have hY : (bcDualJoint T P').map (fun z => z.2.1) = (bcDualJoint T P).map (fun z => z.2.1) := by
    rw [hJP', hJP, Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have hZ : (bcDualJoint T P').map (fun z => z.2.2) = (bcDualJoint T P).map (fun z => z.2.2) := by
    rw [hJP', hJP, Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have hUY : (bcDualJoint T P').map (fun z => (z.1.1, z.2.1)) =
      (bcDualJoint T P).map (fun z => (z.1.1, z.2.1)) := by
    rw [hJP', hJP, Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have hEb : (∑ t : U × V' × X, P'.pmf t * b t.2.2) = ∑ t : U × V × X, P.pmf t * b t.2.2 := by
    classical
    simp only [P', P, ProbDist.map, Finset.sum_mul]
    rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [Finset.sum_eq_single (uv.1, φ uv.2, f' uv.1 (φ uv.2)),
        Finset.sum_eq_single (uv.1, uv.2, f uv.1 uv.2)]
    · simp [hfactor]
    · intro t _ ht; simp [ht.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro t _ ht; simp [ht.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hPuv_fst : Puv = Jfull.map Prod.fst := by
    classical
    refine probDist_eq_of_pmf_eq fun uv => ?_
    rcases uv with ⟨u, v⟩
    simp only [ProbDist.map, Jfull, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type, T.sum_one, mul_one]
      · intro v0 _ hv0; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by simp [hv0]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro u0 _ hu0; refine Finset.sum_eq_zero fun v0 _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => by simp [hu0]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Step 3: Exact entropy difference G(P') - G(P) = I(V; U | V') - I(V; Z | V')
  have hdiff_eq : dualFuncG T α b P' - dualFuncG T α b P = IV_U_V' - IV_Z_V' := by
    unfold dualFuncG
    dsimp only
    rw [hY, hZ, hUY, hEb, hJP', hJP]
    simp only [Bridge.map_comp_eq, P, P', IV_U_V', IV_Z_V', Function.comp_def]
    -- Entropy invariance when adding deterministic φ(V) alongside V
    have hH_VU : shannonEntropy (Puv.map (fun uv => (uv.2, uv.1, φ uv.2))) =
        shannonEntropy (Puv.map (fun uv => (uv.1, uv.2))) := by
      have h1 : Puv.map (fun uv => (uv.2, uv.1, φ uv.2)) =
          (Puv.map (fun uv => (uv.1, uv.2))).map (fun p => (p.2, p.1, φ p.2)) := by
        rw [Bridge.map_comp_eq]; rfl
      have h2 : Puv.map (fun uv => (uv.1, uv.2)) =
          (Puv.map (fun uv => (uv.2, uv.1, φ uv.2))).map (fun p => (p.2.1, p.1)) := by
        rw [Bridge.map_comp_eq]; rfl
      exact le_antisymm
        (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
        (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
    have hH_VZ : shannonEntropy (Jfull.map (fun t => (t.1.2, t.2.2, φ t.1.2))) =
        shannonEntropy (Jfull.map (fun t => (t.1.2, t.2.2))) := by
      have h1 : Jfull.map (fun t => (t.1.2, t.2.2, φ t.1.2)) =
          (Jfull.map (fun t => (t.1.2, t.2.2))).map (fun p => (p.1, p.2, φ p.1)) := by
        rw [Bridge.map_comp_eq]; rfl
      have h2 : Jfull.map (fun t => (t.1.2, t.2.2)) =
          (Jfull.map (fun t => (t.1.2, t.2.2, φ t.1.2))).map (fun p => (p.1, p.2.1)) := by
        rw [Bridge.map_comp_eq]; rfl
      exact le_antisymm
        (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
        (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
    have hH_VV' : shannonEntropy (Puv.map (fun uv => (uv.2, φ uv.2))) =
        shannonEntropy (Jfull.map (fun t => (t.1.2, φ t.1.2))) := by
      rw [hPuv_fst, Bridge.map_comp_eq]; rfl
    have hH_V' : shannonEntropy (Puv.map (fun uv => φ uv.2)) =
        shannonEntropy (Jfull.map (fun t => φ t.1.2)) := by
      rw [hPuv_fst, Bridge.map_comp_eq]; rfl
    have hH_V : shannonEntropy (Jfull.map (fun t => t.1.2)) =
        shannonEntropy (Puv.map (fun uv => uv.2)) := by
      rw [hPuv_fst, Bridge.map_comp_eq]; rfl
    have hsw_ZV' : shannonEntropy (Jfull.map (fun t => (φ t.1.2, t.2.2))) =
        shannonEntropy (Jfull.map (fun t => (t.2.2, φ t.1.2))) := by
      have : Jfull.map (fun t => (t.2.2, φ t.1.2)) =
          (Jfull.map (fun t => (φ t.1.2, t.2.2))).map (Equiv.prodComm V' Z) := by
        rw [Bridge.map_comp_eq]; rfl
      rw [this, Bridge.shannonEntropy_map_equiv (Equiv.prodComm V' Z)]
    have h1 : mutualInfo (Jfull.map (fun t => (φ t.1.2, t.2.2))) =
        shannonEntropy (Jfull.map (fun t => φ t.1.2)) + shannonEntropy (Jfull.map (fun t => t.2.2)) -
        shannonEntropy (Jfull.map (fun t => (t.2.2, φ t.1.2))) := by
      unfold mutualInfo; rw [map_pair_fst, map_pair_snd, hsw_ZV']
    have h2 : mutualInfo (Jfull.map (fun t => (t.1.2, t.2.2))) =
        shannonEntropy (Puv.map (fun uv => uv.2)) + shannonEntropy (Jfull.map (fun t => t.2.2)) -
        shannonEntropy (Jfull.map (fun t => (t.1.2, t.2.2))) := by
      unfold mutualInfo; rw [map_pair_fst, map_pair_snd, hH_V]
    have h3 : mutualInfo (Puv.map (fun uv => (uv.1, φ uv.2))) =
        shannonEntropy (Puv.map (fun uv => uv.1)) + shannonEntropy (Puv.map (fun uv => φ uv.2)) -
        shannonEntropy (Puv.map (fun uv => (uv.1, φ uv.2))) := by
      unfold mutualInfo; rw [map_pair_fst, map_pair_snd]
    have h4 : mutualInfo (Puv.map (fun uv => (uv.1, uv.2))) =
        shannonEntropy (Puv.map (fun uv => uv.1)) + shannonEntropy (Puv.map (fun uv => uv.2)) -
        shannonEntropy (Puv.map (fun uv => (uv.1, uv.2))) := by
      unfold mutualInfo; rw [map_pair_fst, map_pair_snd]
    have h5 : condMutualInfo (Puv.map (fun uv => (uv.2, uv.1, φ uv.2))) =
        shannonEntropy (Puv.map (fun uv => (uv.2, φ uv.2))) +
        shannonEntropy (Puv.map (fun uv => (uv.1, φ uv.2))) -
        shannonEntropy (Puv.map (fun uv => (uv.1, uv.2))) -
        shannonEntropy (Puv.map (fun uv => φ uv.2)) := by
      unfold condMutualInfo; simp only [Bridge.map_comp_eq, Function.comp_def]; rw [hH_VU]
    have h6 : condMutualInfo (Jfull.map (fun t => (t.1.2, t.2.2, φ t.1.2))) =
        shannonEntropy (Jfull.map (fun t => (t.1.2, φ t.1.2))) +
        shannonEntropy (Jfull.map (fun t => (t.2.2, φ t.1.2))) -
        shannonEntropy (Jfull.map (fun t => (t.1.2, t.2.2))) -
        shannonEntropy (Jfull.map (fun t => φ t.1.2)) := by
      unfold condMutualInfo; simp only [Bridge.map_comp_eq, Function.comp_def]; rw [hH_VZ]
    rw [h1, h2, h3, h4, h5, h6, hH_VV', hH_V']
    ring
  refine ⟨hdiff_eq, ?_⟩
  rw [hdiff_eq]
  -- Step 4: I(V; U | V') - I(V; Z | V') = I(V; U | Z, V') - I(V; Z | U, V') = I(V; U | Z, V') ≥ 0
  have hchain : IV_U_V' - IV_Z_V' =
      condMutualInfo (Jfull.map (fun t => (t.1.2, t.1.1, (t.2.2, φ t.1.2)))) -
      condMutualInfo (Jfull.map (fun t => (t.1.2, t.2.2, (t.1.1, φ t.1.2)))) := by
    unfold IV_U_V' IV_Z_V' condMutualInfo
    simp only [Bridge.map_comp_eq]
    rw [hPuv_fst]
    simp only [Bridge.map_comp_eq, Function.comp_def]
    let e_uzv : (U × Z × V') ≃ (Z × U × V') :=
      { toFun := fun t => (t.2.1, t.1, t.2.2)
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    let e_vuzv : (V × U × Z × V') ≃ (V × Z × U × V') :=
      { toFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
        invFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have h1 : Jfull.map (fun t => (t.2.2, (t.1.1, φ t.1.2))) =
        (Jfull.map (fun t => (t.1.1, (t.2.2, φ t.1.2)))).map e_uzv := by rw [Bridge.map_comp_eq]; rfl
    have h2 : Jfull.map (fun t => (t.1.2, t.2.2, (t.1.1, φ t.1.2))) =
        (Jfull.map (fun t => (t.1.2, t.1.1, (t.2.2, φ t.1.2)))).map e_vuzv := by
      rw [Bridge.map_comp_eq]; rfl
    let e_vzv : (V × Z × V') ≃ (V × Z × V') := Equiv.refl _
    have h3 : shannonEntropy (Jfull.map (fun t => (t.1.2, (t.2.2, φ t.1.2)))) =
        shannonEntropy (Jfull.map (fun t => (t.1.2, t.2.2, φ t.1.2))) := rfl
    have h4 : shannonEntropy (Jfull.map (fun t => (t.1.2, (t.1.1, φ t.1.2)))) =
        shannonEntropy (Jfull.map (fun t => (t.1.2, t.1.1, φ t.1.2))) := rfl
    change (shannonEntropy (Jfull.map (fun t => (t.1.2, φ t.1.2))) +
            shannonEntropy (Jfull.map (fun t => (t.1.1, φ t.1.2))) -
            shannonEntropy (Jfull.map (fun t => (t.1.2, t.1.1, φ t.1.2))) -
            shannonEntropy (Jfull.map (fun t => φ t.1.2))) -
           (shannonEntropy (Jfull.map (fun t => (t.1.2, φ t.1.2))) +
            shannonEntropy (Jfull.map (fun t => (t.2.2, φ t.1.2))) -
            shannonEntropy (Jfull.map (fun t => (t.1.2, t.2.2, φ t.1.2))) -
            shannonEntropy (Jfull.map (fun t => φ t.1.2))) =
           (shannonEntropy (Jfull.map (fun t => (t.1.2, (t.2.2, φ t.1.2)))) +
            shannonEntropy (Jfull.map (fun t => (t.1.1, (t.2.2, φ t.1.2)))) -
            shannonEntropy (Jfull.map (fun t => (t.1.2, t.1.1, (t.2.2, φ t.1.2)))) -
            shannonEntropy (Jfull.map (fun t => (t.2.2, φ t.1.2)))) -
           (shannonEntropy (Jfull.map (fun t => (t.1.2, (t.1.1, φ t.1.2)))) +
            shannonEntropy (Jfull.map (fun t => (t.2.2, (t.1.1, φ t.1.2)))) -
            shannonEntropy (Jfull.map (fun t => (t.1.2, t.2.2, (t.1.1, φ t.1.2)))) -
            shannonEntropy (Jfull.map (fun t => (t.1.1, φ t.1.2))))
    rw [h1, h2, h3, h4, Bridge.shannonEntropy_map_equiv e_uzv,
      Bridge.shannonEntropy_map_equiv e_vuzv]
    ring
  have hmarkov : condMutualInfo (Jfull.map (fun t => (t.1.2, t.2.2, (t.1.1, φ t.1.2)))) = 0 := by
    rw [Bridge.condMutualInfo_eq_zero_iff]
    classical
    set Q := Jfull.map (fun t => (t.1.2, t.2.2, (t.1.1, φ t.1.2)))
    refine probDist_eq_of_pmf_eq fun t => ?_
    rcases t with ⟨v, z, ⟨u, v'⟩⟩
    have hQ_pmf : ∀ (v : V) (z : Z) (u : U) (v' : V'), Q.pmf (v, z, (u, v')) =
        if φ v = v' then Puv.pmf (u, v) * (Known.Operational.marginalSnd T).trans (f' u v') z else 0 := by
      intro v z u v'
      simp only [Q, ProbDist.map, Jfull, Known.Operational.marginalSnd, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · by_cases hφ : φ v = v'
          · rw [if_pos hφ, ← hφ, ← hfactor u v, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single z]
            · simp
            · intro z' _ hz'; simp [hz']
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · rw [if_neg hφ]
            refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z' _ => by simp [hφ]
        · intro v0 _ hv0
          refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z' _ => by simp [hv0]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro u0 _ hu0
        refine Finset.sum_eq_zero fun v0 _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun z' _ => by simp [hu0]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hQxz : (Q.map (fun t => (t.1, t.2.2))).pmf (v, (u, v')) =
        if φ v = v' then Puv.pmf (u, v) else 0 := by
      simp only [ProbDist.map, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · trans (∑ z' : Z, Q.pmf (v, z', (u, v')))
        · refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v']
            · simp
            · intro v1 _ hv1; simp [hv1]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro u0 _ hu0; refine Finset.sum_eq_zero fun v0 _ => by simp [hu0]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · simp_rw [hQ_pmf]
          by_cases hφ : φ v = v'
          · simp only [hφ, ↓reduceIte, ← Finset.mul_sum, (Known.Operational.marginalSnd T).sum_one, mul_one]
          · simp [hφ]
      · intro v0 _ hv0; refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun u0 _ =>
          Finset.sum_eq_zero fun v0' _ => by simp [hv0]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hQz : (Q.map (fun t => t.2.2)).pmf (u, v') =
        ∑ v0 : V, if φ v0 = v' then Puv.pmf (u, v0) else 0 := by
      simp only [ProbDist.map, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v0 _ => ?_
      trans (∑ z' : Z, Q.pmf (v0, z', (u, v')))
      · refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v']
          · simp
          · intro v1 _ hv1; simp [hv1]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro u0 _ hu0; refine Finset.sum_eq_zero fun v1 _ => by simp [hu0]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp_rw [hQ_pmf]
        by_cases hφ : φ v0 = v'
        · simp only [hφ, ↓reduceIte, ← Finset.mul_sum, (Known.Operational.marginalSnd T).sum_one, mul_one]
        · simp [hφ]
    have hQyz : (Q.map (fun t => (t.2.1, t.2.2))).pmf (z, (u, v')) =
        (Q.map (fun t => t.2.2)).pmf (u, v') * (Known.Operational.marginalSnd T).trans (f' u v') z := by
      rw [hQz, Finset.sum_mul]
      simp only [ProbDist.map, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v0 _ => ?_
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v']
          · simp [hQ_pmf]
          · intro v1 _ hv1; simp [hv1]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro u0 _ hu0; refine Finset.sum_eq_zero fun v1 _ => by simp [hu0]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro z' _ hz'; refine Finset.sum_eq_zero fun u0 _ => Finset.sum_eq_zero fun v1 _ => by simp [hz']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp only [Bridge.condIndepDist]
    by_cases hz0 : (Q.map (fun t => t.2.2)).pmf (u, v') = 0
    · rw [if_pos hz0, hQ_pmf]
      by_cases hφ : φ v = v'
      · rw [if_pos hφ]
        rw [hQz] at hz0
        have hle : Puv.pmf (u, v) ≤ ∑ v0 : V, if φ v0 = v' then Puv.pmf (u, v0) else 0 := by
          have := Finset.single_le_sum
            (f := fun v0 => if φ v0 = v' then Puv.pmf (u, v0) else 0)
            (fun v0 _ => by split_ifs; exact Puv.nonneg _; exact le_rfl) (Finset.mem_univ v)
          simpa [hφ] using this
        have hp0 : Puv.pmf (u, v) = 0 := le_antisymm (by linarith) (Puv.nonneg _)
        rw [hp0, zero_mul]
      · rw [if_neg hφ]
    · rw [if_neg hz0, hQxz, hQyz, hQ_pmf]
      by_cases hφ : φ v = v'
      · rw [if_pos hφ, if_pos hφ]; field_simp [hz0]
      · simp [hφ]
  rw [hchain, hmarkov, sub_zero]
  exact Bridge.condMutualInfo_nonneg _

/-- Swapping the two receivers of a broadcast channel `T`. -/
def bcSwap {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) : BroadcastChannel X Z Y where
  trans x zy := T.trans x (zy.2, zy.1)
  nonneg x zy := T.nonneg x (zy.2, zy.1)
  sum_one x := by
    rw [Fintype.sum_equiv (Equiv.prodComm Z Y) (fun zy => T.trans x (zy.2, zy.1))
      (fun yz => T.trans x yz) (fun _ => rfl)]
    exact T.sum_one x

private lemma merge_map_equiv_pmf {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (y : B) :
    (P.map e).pmf y = P.pmf (e.symm y) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    have hxy : e x ≠ y := fun h => hx (e.injective (h.trans (e.apply_symm_apply y).symm))
    simp [hxy]
  · simp

/-- Swapping both receiver and auxiliary labels changes the weight from `α` to `1 - α`. -/
theorem dualFuncG_swap {X Y Z A B : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (Q : ProbDist (A × B × X)) :
    dualFuncG (bcSwap T) (1 - α) b (Q.map (fun t => (t.2.1, t.1, t.2.2))) = dualFuncG T α b Q := by
  let eQ : (A × B × X) ≃ (B × A × X) :=
    { toFun := fun t => (t.2.1, t.1, t.2.2)
      invFun := fun t => (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let eJ := Equiv.prodCongr eQ (Equiv.prodComm Y Z)
  have hJ : bcDualJoint (bcSwap T) (Q.map eQ) = (bcDualJoint T Q).map eJ := by
    refine probDist_eq_of_pmf_eq fun z => ?_
    rw [merge_map_equiv_pmf]
    change (Q.map eQ).pmf z.1 * (bcSwap T).trans z.1.2.2 z.2 = (bcDualJoint T Q).pmf (eJ.symm z)
    rw [merge_map_equiv_pmf]
    rfl
  have hUV : (Q.map eQ).map (fun t => (t.1, t.2.1)) = (Q.map (fun t => (t.1, t.2.1))).map Prod.swap := by
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hTilt : ∑ t : B × A × X, (Q.map eQ).pmf t * b t.2.2 = ∑ t : A × B × X, Q.pmf t * b t.2.2 := by
    rw [Fintype.sum_equiv eQ.symm (fun t => (Q.map eQ).pmf t * b t.2.2) (fun t => Q.pmf t * b t.2.2)]
    intro t
    rw [merge_map_equiv_pmf]
    rfl
  change dualFuncG (bcSwap T) (1 - α) b (Q.map eQ) = dualFuncG T α b Q
  unfold dualFuncG
  dsimp only
  rw [hTilt, hUV, Bridge.mutualInfo_swap, hJ]
  simp only [Bridge.map_comp_eq, Function.comp_def]
  change (-(1 - α)) * shannonEntropy ((bcDualJoint T Q).map (fun t => t.2.2)) -
      (1 - (1 - α)) * shannonEntropy ((bcDualJoint T Q).map (fun t => t.2.1)) +
      mutualInfo ((bcDualJoint T Q).map (fun t => (t.1.2.1, t.2.2))) +
      mutualInfo ((bcDualJoint T Q).map (fun t => (t.1.1, t.2.1))) -
      mutualInfo (Q.map (fun t => (t.1, t.2.1))) + (∑ t, Q.pmf t * b t.2.2) = _
  ring

/-- **Theorem 4(b), Row Merge Lemma (symmetric to `column_merge_lemma`):**
For any finite DMBC `T`, deterministic encoder `X = f(U, V) = f'(ψ(U), V)` factoring through a
row merge `ψ : U → U'`, and any `Puv : ProbDist (U × V)`,
`G_T(α, b; P') - G_T(α, b; P) = I(U; V | U') - I(U; Y | U') ≥ 0`. -/
theorem row_merge_lemma {X Y Z U U' V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype U'] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ)
    (f : U → V → X) (f' : U' → V → X) (ψ : U → U')
    (hfactor : ∀ u v, f u v = f' (ψ u) v)
    (Puv : ProbDist (U × V)) :
    let P : ProbDist (U × V × X) := Puv.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))
    let P' : ProbDist (U' × V × X) := Puv.map (fun uv => (ψ uv.1, uv.2, f' (ψ uv.1) uv.2))
    let Jfull : ProbDist ((U × V) × (Y × Z)) :=
      { pmf := fun uv_yz => Puv.pmf uv_yz.1 * T.trans (f uv_yz.1.1 uv_yz.1.2) uv_yz.2
        nonneg := fun uv_yz => mul_nonneg (Puv.nonneg _) (T.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, T.sum_one, mul_one, Puv.sum_one] }
    let IU_V_U' := condMutualInfo (Puv.map (fun uv => (uv.1, uv.2, ψ uv.1)))
    let IU_Y_U' := condMutualInfo (Jfull.map (fun t => (t.1.1, t.2.1, ψ t.1.1)))
    dualFuncG T α b P' - dualFuncG T α b P = IU_V_U' - IU_Y_U' ∧
    0 ≤ dualFuncG T α b P' - dualFuncG T α b P := by
  intro P P' Jfull IU_V_U' IU_Y_U'
  let Pvu : ProbDist (V × U) := Puv.map Prod.swap
  have hcol := column_merge_lemma (bcSwap T) (1 - α) b
    (fun v u => f u v) (fun v u' => f' u' v) ψ (fun v u => hfactor u v) Pvu
  dsimp only at hcol
  have hP_eq : Pvu.map (fun vu => (vu.1, vu.2, f vu.2 vu.1)) =
      P.map (fun t => (t.2.1, t.1, t.2.2)) := by
    simp only [Pvu, P, Bridge.map_comp_eq]; rfl
  have hP'_eq : Pvu.map (fun vu => (vu.1, ψ vu.2, f' (ψ vu.2) vu.1)) =
      P'.map (fun t => (t.2.1, t.1, t.2.2)) := by
    simp only [Pvu, P', Bridge.map_comp_eq]; rfl
  have hIV_eq : Pvu.map (fun vu => (vu.2, vu.1, ψ vu.2)) =
      Puv.map (fun uv => (uv.1, uv.2, ψ uv.1)) := by
    simp only [Pvu, Bridge.map_comp_eq]; rfl
  have hIZ_eq :
      ({ pmf := fun vu_zy : (V × U) × (Z × Y) =>
           Pvu.pmf vu_zy.1 * (bcSwap T).trans (f vu_zy.1.2 vu_zy.1.1) vu_zy.2
         nonneg := fun vu_zy => mul_nonneg (Pvu.nonneg _) ((bcSwap T).nonneg _ _)
         sum_one := by
           rw [Fintype.sum_prod_type]
           simp_rw [← Finset.mul_sum, (bcSwap T).sum_one, mul_one, Pvu.sum_one] } :
        ProbDist ((V × U) × (Z × Y))).map (fun t => (t.1.2, t.2.2, ψ t.1.2)) =
      Jfull.map (fun t => (t.1.1, t.2.1, ψ t.1.1)) := by
    let e : ((U × V) × (Y × Z)) ≃ ((V × U) × (Z × Y)) :=
      Equiv.prodCongr (Equiv.prodComm U V) (Equiv.prodComm Y Z)
    let swapped : ProbDist ((V × U) × (Z × Y)) :=
      { pmf := fun t => Pvu.pmf t.1 * (bcSwap T).trans (f t.1.2 t.1.1) t.2
        nonneg := fun t => mul_nonneg (Pvu.nonneg _) ((bcSwap T).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (bcSwap T).sum_one, mul_one, Pvu.sum_one] }
    have hJ : swapped = Jfull.map e := by
      refine probDist_eq_of_pmf_eq fun t => ?_
      rw [merge_map_equiv_pmf]
      change (Puv.map (Equiv.prodComm U V)).pmf t.1 *
          (bcSwap T).trans (f t.1.2 t.1.1) t.2 = Jfull.pmf (e.symm t)
      rw [merge_map_equiv_pmf]
      rfl
    change swapped.map (fun t => (t.1.2, t.2.2, ψ t.1.2)) = _
    rw [hJ, Bridge.map_comp_eq]
    rfl
  rw [hP_eq, hP'_eq, dualFuncG_swap T α b P, dualFuncG_swap T α b P', hIV_eq, hIZ_eq] at hcol
  exact hcol

private lemma merge_mutualInfo_le_snd {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) : mutualInfo P ≤ shannonEntropy P.snd := by
  have h := Known.shannonEntropy_fst_le P
  unfold mutualInfo
  linarith

/-- Upper bound on `dualFuncG` independent of the auxiliary alphabets `U, V` and distribution `P`. -/
lemma dualFuncG_le_bound {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (W : BroadcastChannel X Y Z) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (b : X → ℝ) (P : ProbDist (U × V × X)) :
    dualFuncG W α b P ≤
      log2 (Fintype.card Y) + log2 (Fintype.card Z) +
      Finset.univ.sup' Finset.univ_nonempty b := by
  unfold dualFuncG
  dsimp only
  have hHY : 0 ≤ shannonEntropy ((bcDualJoint W P).map (fun z => z.2.1)) :=
    Bridge.shannonEntropy_nonneg _
  have hHZ : 0 ≤ shannonEntropy ((bcDualJoint W P).map (fun z => z.2.2)) :=
    Bridge.shannonEntropy_nonneg _
  have hIUY : mutualInfo ((bcDualJoint W P).map (fun z => (z.1.1, z.2.1))) ≤
      log2 (Fintype.card Y) := by
    calc mutualInfo ((bcDualJoint W P).map (fun z => (z.1.1, z.2.1)))
        ≤ shannonEntropy (((bcDualJoint W P).map (fun z => (z.1.1, z.2.1))).snd) :=
          merge_mutualInfo_le_snd _
      _ ≤ log2 (Fintype.card Y) := Bridge.shannonEntropy_le_log2_card _
  have hIVZ : mutualInfo ((bcDualJoint W P).map (fun z => (z.1.2.1, z.2.2))) ≤
      log2 (Fintype.card Z) := by
    calc mutualInfo ((bcDualJoint W P).map (fun z => (z.1.2.1, z.2.2)))
        ≤ shannonEntropy (((bcDualJoint W P).map (fun z => (z.1.2.1, z.2.2))).snd) :=
          merge_mutualInfo_le_snd _
      _ ≤ log2 (Fintype.card Z) := Bridge.shannonEntropy_le_log2_card _
  have hIUV : 0 ≤ mutualInfo (P.map (fun t => (t.1, t.2.1))) := Bridge.mutualInfo_nonneg _
  have hEb : ∑ t : U × V × X, P.pmf t * b t.2.2 ≤
      Finset.univ.sup' Finset.univ_nonempty b := by
    calc ∑ t : U × V × X, P.pmf t * b t.2.2
        ≤ ∑ t : U × V × X, P.pmf t * Finset.univ.sup' Finset.univ_nonempty b :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' b (Finset.mem_univ t.2.2)) (P.nonneg t)
      _ = (∑ t : U × V × X, P.pmf t) * Finset.univ.sup' Finset.univ_nonempty b :=
          (Finset.sum_mul _ _ _).symm
      _ = Finset.univ.sup' Finset.univ_nonempty b := by rw [P.sum_one, one_mul]
  have h1 : (-α) * shannonEntropy ((bcDualJoint W P).map (fun z => z.2.1)) ≤ 0 := by nlinarith
  have h2 : 0 ≤ (1 - α) * shannonEntropy ((bcDualJoint W P).map (fun z => z.2.2)) := by nlinarith
  linarith

/-- The set defining `dualFuncB W α b` is bounded above for `α ∈ [0, 1]`. -/
lemma dualFuncB_bddAbove {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (W : BroadcastChannel X Y Z) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (b : X → ℝ) :
    BddAbove { v : ℝ | ∃ (kU kV : ℕ) (P : ProbDist (Fin kU × Fin kV × X)),
      v = dualFuncG W α b P } := by
  refine ⟨log2 (Fintype.card Y) + log2 (Fintype.card Z) +
    Finset.univ.sup' Finset.univ_nonempty b, ?_⟩
  rintro v ⟨kU, kV, P, rfl⟩
  exact dualFuncG_le_bound W hα0 hα1 b P

private lemma merge_one_duplicate {B C : Type*} {n : ℕ}
    (f : Fin n → B → C) (a b : Fin n) (hne : a ≠ b) (h : ∀ j, f a j = f b j) :
    ∃ (g : Fin n → Fin (n - 1)) (f' : Fin (n - 1) → B → C), ∀ i j, f i j = f' (g i) j := by
  classical
  let toSingle : {i : Fin n // i = b} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨b, rfl⟩
      left_inv := fun i => Subtype.ext i.property.symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  have hSingle : Fintype.card {i : Fin n // i = b} = 1 := by
    simpa using Fintype.card_congr toSingle
  have hCard : Fintype.card {i : Fin n // i ≠ b} = n - 1 := by
    rw [Fintype.card_subtype_compl (p := fun i : Fin n => i = b), hSingle, Fintype.card_fin]
  let e : {i : Fin n // i ≠ b} ≃ Fin (n - 1) := (Fintype.equivFin _).trans (finCongr hCard)
  let g (i : Fin n) := if hi : i = b then e ⟨a, hne⟩ else e ⟨i, hi⟩
  let f' (i : Fin (n - 1)) (j : B) := f (e.symm i).val j
  refine ⟨g, f', fun i j => ?_⟩
  simp only [g, f']
  split_ifs with he
  · simpa [he] using (h j).symm
  · simp

/-- The cited finite deterministic maximizer can be chosen with neither duplicate rows nor duplicate columns. -/
theorem agn_det_nonduplicate_reduction {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : BroadcastChannel X Y Z) (hAGN : AnantharamGohariNair19Thm3 T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (b : X → ℝ) :
    ∃ (kU kV : ℕ) (f : Fin kU → Fin kV → X) (Puv : ProbDist (Fin kU × Fin kV)),
      kU + kV ≤ Fintype.card X + 1 ∧
      (∀ u₁ u₂ : Fin kU, (∀ v : Fin kV, f u₁ v = f u₂ v) → u₁ = u₂) ∧
      (∀ v₁ v₂ : Fin kV, (∀ u : Fin kU, f u v₁ = f u v₂) → v₁ = v₂) ∧
      dualFuncB T α b = dualFuncG T α b (Puv.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))) := by
  classical
  let good (s : ℕ) := ∃ (kU kV : ℕ) (f : Fin kU → Fin kV → X) (Puv : ProbDist (Fin kU × Fin kV)),
    kU + kV = s ∧ s ≤ Fintype.card X + 1 ∧
    dualFuncB T α b = dualFuncG T α b (Puv.map (fun uv => (uv.1, uv.2, f uv.1 uv.2)))
  have hEx : ∃ s, good s := by
    obtain ⟨kU, kV, f, P, hs, hOpt⟩ := hAGN.det_reduction α ⟨hα0, hα1⟩ b
    exact ⟨kU + kV, kU, kV, f, P, rfl, hs, hOpt⟩
  obtain ⟨kU, kV, f, P, hS, hBd, hOpt⟩ := Nat.find_spec hEx
  have hMax (u v : ℕ) (Q : ProbDist (Fin u × Fin v × X)) : dualFuncG T α b Q ≤ dualFuncB T α b :=
    le_csSup (dualFuncB_bddAbove T hα0 hα1 b) ⟨u, v, Q, rfl⟩
  refine ⟨kU, kV, f, P, hS.le.trans hBd, ?_, ?_, hOpt⟩
  · intro a d hf
    by_contra had
    obtain ⟨g, f', hg⟩ := merge_one_duplicate f a d had hf
    have hMer := (row_merge_lemma T α b f f' g hg P).2
    let P' := P.map (fun uv => (g uv.1, uv.2))
    have hP' : P'.map (fun uv => (uv.1, uv.2, f' uv.1 uv.2)) =
        P.map (fun uv => (g uv.1, uv.2, f' (g uv.1) uv.2)) := by rw [Bridge.map_comp_eq]; rfl
    rw [← hP', ← hOpt] at hMer
    have ha := a.isLt
    have hGood : good (kU - 1 + kV) :=
      ⟨kU - 1, kV, f', P', rfl, by omega, le_antisymm (sub_nonneg.mp hMer) (hMax _ _ _)⟩
    have hMin := Nat.find_min' hEx hGood
    omega
  · intro a d hf
    by_contra had
    obtain ⟨g, g', hg⟩ := merge_one_duplicate (fun v u => f u v) a d had hf
    let f' (u : Fin kU) (v : Fin (kV - 1)) := g' v u
    have hFac (u v) : f u v = f' u (g v) := hg v u
    have hMer := (column_merge_lemma T α b f f' g hFac P).2
    let P' := P.map (fun uv => (uv.1, g uv.2))
    have hP' : P'.map (fun uv => (uv.1, uv.2, f' uv.1 uv.2)) =
        P.map (fun uv => (uv.1, g uv.2, f' uv.1 (g uv.2))) := by rw [Bridge.map_comp_eq]; rfl
    rw [← hP', ← hOpt] at hMer
    have ha := a.isLt
    have hGood : good (kU + (kV - 1)) :=
      ⟨kU, kV - 1, f', P', rfl, by omega, le_antisymm (sub_nonneg.mp hMer) (hMax _ _ _)⟩
    have hMin := Nat.find_min' hEx hGood
    omega

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.column_merge_lemma,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_swap,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.row_merge_lemma,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.agn_det_nonduplicate_reduction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
