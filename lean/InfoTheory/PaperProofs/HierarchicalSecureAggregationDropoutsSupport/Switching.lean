import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.UnimodularXY

/-!
# Lemma 3 & Theorem 4: Nonlinear Colluder-Switching Unimodular Converse

Formalizes:
1. **Lemma 3 (`lem:det`, Three-Line Exact Round-2 Determinism, Eq. 23)**:
   `H_q(Y_1^{(2)}(A) | Y(A), S_A, W_T, Z_T) ≤ ε(x, y) * L`, where
   `ε(x, y) = ((h - 1) * y_eff + u_eff - 1)_+`.
2. **Theorem 4 (`thm:switching`, Nonlinear Colluder-Switching Converse for `a ≥ 1`, Eqs. 24–28)**:
   - Part 1: `R_Z ≥ B_r^{sw}(x, y)` and `R_Σ ≥ U + τ_r^{sw} B_r^{sw} + (τ_r - τ_r^{sw}) B_r^{xy} + (T - τ_r)`
     on `R_star`, plus the `R_{X_1} = 1` upgrade and `V₀ = 1` upgrade.
   - Part 2: Pareto segment `(h - 1) y + (V₀ - r) x = 1` gives `R_Z ≥ 1 / (V₀ - r) + U * x`.
   - Part 3: For `V₀ = 1, T ≥ 1` at `y = 1 / k`, `R_Z ≥ 1 + U / k` and
     `R_Σ ≥ U + T * (1 + U / k)` (and `max(U, V + 1/k) + T * (1 + U / k)` on `R_{X_1} = 1`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

section Lemma3ExactDet

variable {U U₀ V V₀ T : ℕ}

/-- **Lemma 3 (Three-Line Exact Round-2 Determinism, Eq. 23)**:
    For any admissible pattern `P` (`|P.D| = U₀`, `|P.C_u u| = V₀` for `u ∈ P.D`),
    anchor `u₁ ∈ P.D`, `Q ⊆ P.D` (`|Q| = a`, `u₁ ∉ Q`), and `R₁ ⊆ P.C_u u₁` (`|R₁| = r`),
    putting `Tset := R₁.image (u₁, ·) ∪ Q.biUnion (fun u => (P.C_u u).image (u, ·))`:
    `H(Y_{u₁}^{(2)}(A) | Y1_all P, S_A, K_T) ≤ ε(x, y) * L * log₂ q`. -/
theorem lem_det (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (P : AdmissiblePattern U U₀ V V₀) (hPD_card : P.D.card = U₀)
    (hPC_card : ∀ u ∈ P.D, (P.C_u u).card = V₀)
    (u₁ : Fin U) (hu₁D : u₁ ∈ P.D)
    (Q : Finset (Fin U)) (hQ_sub : Q ⊆ P.D) (hQ_card : Q.card = aParam V₀ T) (hu₁Q : u₁ ∉ Q)
    (R₁ : Finset (Fin V)) (hR₁_sub : R₁ ⊆ P.C_u u₁) (hR₁_card : R₁.card = rParam V₀ T) :
    let Tset : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Q.biUnion (fun u => (P.C_u u).image (fun v => (u, v)))
    rvHc S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set)
        (fun ω => (S.Y1_all P ω, S.sumSet P.A_set ω, S.K_T Tset ω)) ≤
      epsCut U₀ V₀ T S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, _, _, _⟩ := admissible_facts hadm
  intro Tset
  have hLpos := S.L_log2_pos
  -- |Tset| = T
  have hTcard : Tset.card = T := by
    have hdisj : Disjoint (R₁.image (fun v => (u₁, v))) (Q.biUnion (fun u => (P.C_u u).image (fun v => (u, v)))) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨u, huQ, hu2⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
      exact hu₁Q ((Prod.mk.inj heq).1 ▸ huQ)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hR₁_card,
      Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have hsum : ∑ u ∈ Q, (P.C_u u).card = aParam V₀ T * V₀ := by
        calc _ = ∑ _u ∈ Q, V₀ := Finset.sum_congr rfl fun u hu => hPC_card u (hQ_sub hu)
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, hQ_card]
      rw [hsum]; omega
    · intro u _ u' _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- D_nc := P.D \ Q (size h ≥ 2, containing u₁)
  let D_nc : Finset (Fin U) := P.D \ Q
  have hDnc_card : D_nc.card = hParam U₀ V₀ T := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ_sub, hPD_card, hQ_card]; rfl
  have hu₁_nc : u₁ ∈ D_nc := Finset.mem_sdiff.mpr ⟨hu₁D, hu₁Q⟩
  -- Step 1: H(S_A | Y1_all P, K_T) = L * log₂ q!
  -- Pick uStar ∈ D_nc \ {u₁} (exists since h ≥ 2), form P' with same A_u and B' ⊆ univ.erase uStar of size U₀!
  have hSA_ent : rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) =
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    have hDnc_er_ne : (D_nc.erase u₁).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hu₁_nc, hDnc_card]; omega)
    obtain ⟨uStar, huStar_er⟩ := hDnc_er_ne
    have huStar_ne : uStar ≠ u₁ := (Finset.mem_erase.mp huStar_er).1
    have huStar_nc : uStar ∈ D_nc := (Finset.mem_erase.mp huStar_er).2
    have huStar_D : uStar ∈ P.D := (Finset.mem_sdiff.mp huStar_nc).1
    have huStar_notQ : uStar ∉ Q := (Finset.mem_sdiff.mp huStar_nc).2
    have hU0_le : U₀ ≤ (Finset.univ.erase uStar : Finset (Fin U)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq hU0_le
    have huStar_notB' : uStar ∉ B' := fun h => (Finset.mem_erase.mp (hB'_sub h)).1 rfl
    let P' : AdmissiblePattern U U₀ V V₀ :=
      { A_u := P.A_u, hA := P.hA, B := B', hB := by omega
        C_u := P.A_u, hC_sub := fun _ _ => Finset.Subset.refl _, hC_card := fun u _ => P.hA u
        D := B', hD_sub := Finset.Subset.refl _, hD_card := by omega }
    have hsrv := hval.srv_priv P' Tset (by omega)
    -- Data processing: I(S_A; Y1_all P | S_{A'}, K_T) = 0 (since Y1_all P = Y1_all P')
    have hY_eq : S.Y1_all P' = S.Y1_all P := rfl
    have hdp1 := rvIc_zero_of_comp_left S.dist S.W_all (fun w l => ∑ i ∈ P.A_set, w i l)
      (fun ω => (S.Y1_all P' ω, S.Y2_B P' ω)) (fun ω => (S.sumSet P'.A_set ω, S.K_T Tset ω)) hsrv
    have hdp2 := rvIc_zero_of_comp_right S.dist (S.sumSet P.A_set)
      (fun ω => (S.Y1_all P' ω, S.Y2_B P' ω)) Prod.fst (fun ω => (S.sumSet P'.A_set ω, S.K_T Tset ω)) hdp1
    rw [hY_eq] at hdp2
    have heq := rvHc_eq_of_rvIc_zero S.dist (S.sumSet P.A_set) (S.Y1_all P)
      (fun ω => (S.sumSet P'.A_set ω, S.K_T Tset ω)) hdp2
    have hcond_le : rvHc S.dist (S.sumSet P.A_set)
        (fun ω => (S.Y1_all P ω, (S.sumSet P'.A_set ω, S.K_T Tset ω))) ≤
        rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) :=
      rvHc_cond_comp_le S.dist _ (fun ω => (S.Y1_all P ω, (S.sumSet P'.A_set ω, S.K_T Tset ω)))
        (fun t => (t.1, t.2.2))
    -- Pick a noncolluder i₀ = (uStar, v₀) ∈ P.A_set \ (P'.A_set ∪ Tset)!
    have hCu_ne : (P.C_u uStar).Nonempty := Finset.card_pos.mp (by rw [hPC_card uStar huStar_D]; omega)
    obtain ⟨v₀, hv₀⟩ := hCu_ne
    let i₀ : User U V := (uStar, v₀)
    have hi₀_A : i₀ ∈ P.A_set := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, P.hD_sub huStar_D, P.hC_sub uStar (P.hD_sub huStar_D) hv₀⟩
    have hi₀_notA' : i₀ ∉ P'.A_set := fun h => huStar_notB' (Finset.mem_filter.mp h).2.1
    have hi₀_notT : i₀ ∉ Tset := by
      rw [Finset.mem_union]; rintro (h1 | h2)
      · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact huStar_ne (Prod.mk.inj heq).1.symm
      · rcases Finset.mem_biUnion.mp h2 with ⟨u, huQ, hu2⟩
        rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩; exact huStar_notQ ((Prod.mk.inj heq).1 ▸ huQ)
    -- H(S_A | S_{A'}, K_T) ≥ H(S_A | W_{M \ {i₀}}, Z_Σ) = H(W_{i₀} | W_{M \ {i₀}}, Z_Σ) = L * log₂ q!
    have hlb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
        rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.sumSet P'.A_set ω, S.K_T Tset ω)) := by
      let Rest : Finset (User U V) := Finset.univ.erase i₀
      have hcond2 : rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.sumSet P'.A_set ω, S.K_T Tset ω)) := by
        let proj : ((∀ _ : Rest, Fin S.L → S.Fq) × S.ZSigmaType) →
            ((Fin S.L → S.Fq) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) := fun t =>
          (fun l => ∑ i ∈ P'.A_set.attach, t.1 ⟨i.1, Finset.mem_erase.mpr ⟨fun h => hi₀_notA' (h ▸ i.2), Finset.mem_univ _⟩⟩ l,
           (fun i => t.1 ⟨i.1, Finset.mem_erase.mpr ⟨fun h => hi₀_notT (h ▸ i.2), Finset.mem_univ _⟩⟩,
            fun i => S.keyAssign i.1 t.2))
        have h := rvHc_cond_comp_le S.dist (S.sumSet P.A_set)
          (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω)) proj
        have hfn : (fun ω => proj (S.W_sub Rest ω, S.ZSigma_rv ω)) =
            (fun ω => (S.sumSet P'.A_set ω, S.K_T Tset ω)) := by
          funext ω; refine Prod.ext (funext fun l => ?_) rfl
          simp only [proj, Scheme.sumSet, Scheme.W_sub]
          exact Finset.sum_attach P'.A_set (fun i => ω.1 i l)
        rw [hfn] at h; exact h
      have hW_ent := S.rvHc_W_sub_given_W_ZSigma {i₀} Rest
      have hs : ({i₀} : Finset (User U V)) \ Rest = {i₀} := by
        ext x; simp only [Rest, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
        exact ⟨fun h => h.1, fun hx => ⟨hx, fun h => h.1 hx⟩⟩
      rw [hs, Finset.card_singleton, Nat.cast_one, one_mul] at hW_ent
      have hdet : rvHc S.dist (S.W_sub {i₀})
          (fun ω => (S.sumSet P.A_set ω, (S.W_sub Rest ω, S.ZSigma_rv ω))) = 0 := by
        let φ : (Fin S.L → S.Fq) × ((∀ _ : Rest, Fin S.L → S.Fq) × S.ZSigmaType) →
            (∀ _ : ({i₀} : Finset (User U V)), Fin S.L → S.Fq) := fun t _ l =>
          t.1 l - ∑ j ∈ (P.A_set.erase i₀).attach, t.2.1 ⟨j.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp j.2).1, Finset.mem_univ _⟩⟩ l
        refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
        funext ⟨x, hx⟩ l
        simp only [φ, Scheme.sumSet, Scheme.W_sub]
        have hatt : ∑ j ∈ (P.A_set.erase i₀).attach, ω.1 j.1 l = ∑ j ∈ P.A_set.erase i₀, ω.1 j l :=
          Finset.sum_attach (P.A_set.erase i₀) (fun j => ω.1 j l)
        rw [Finset.mem_singleton.mp hx, hatt, ← Finset.add_sum_erase P.A_set (fun j => ω.1 j l) hi₀_A]; ring
      have hc1 := rvHc_chain_rule S.dist (S.sumSet P.A_set) (S.W_sub {i₀}) (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω))
      have hc2 := rvHc_chain_rule S.dist (S.W_sub {i₀}) (S.sumSet P.A_set) (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (S.sumSet P.A_set ω, S.W_sub {i₀} ω))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist (S.sumSet P.A_set) (fun ω => (S.W_sub {i₀} ω, (S.W_sub Rest ω, S.ZSigma_rv ω)))
      linarith
    have hub := rvHc_le_log2_card S.dist (S.sumSet P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
    rw [S.log2_card_vec] at hub
    linarith
  -- Step 2: V_nc = Y2_rv on D_nc determines S_A given (Y1_all P, K_T)!
  let V_nc : S.Ω → (∀ _ : D_nc, S.Y2Type) := fun ω u => S.Y2_rv u.1 (P.C_u u.1) P.A_set ω
  have hdet_SA : rvHc S.dist (S.sumSet P.A_set) (fun ω => (V_nc ω, (S.Y1_all P ω, S.K_T Tset ω))) = 0 := by
    have hdec := hval.dec P
    let φ : (∀ _ : D_nc, S.Y2Type) × ((Fin U → S.Y1Type) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        ((∀ _ : P.B, S.Y1Type) × (∀ _ : P.D, S.Y2Type)) := fun t =>
      (fun u => t.2.1 u.1,
       fun u => if huQ : u.1 ∈ Q then
         S.g2 u.1 (P.C_u u.1) P.A_set (fun v =>
           have hvT : (u.1, v.1) ∈ Tset :=
             Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u.1, huQ, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩)
           S.f2 (u.1, v.1) (t.2.2.1 ⟨(u.1, v.1), hvT⟩) (t.2.2.2 ⟨(u.1, v.1), hvT⟩) P.A_set)
       else t.1 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huQ⟩⟩)
    have hle := rvHc_cond_comp_le S.dist (S.sumSet P.A_set)
      (fun ω => (V_nc ω, (S.Y1_all P ω, S.K_T Tset ω))) φ
    have hfn : (fun ω => φ (V_nc ω, (S.Y1_all P ω, S.K_T Tset ω))) = (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) := by
      funext ω; refine Prod.ext rfl (funext fun ⟨u, hu⟩ => ?_)
      simp only [φ, Scheme.Y2_D, V_nc]; split_ifs <;> rfl
    rw [hfn] at hle
    linarith [rvHc_nonneg S.dist (S.sumSet P.A_set) (fun ω => (V_nc ω, (S.Y1_all P ω, S.K_T Tset ω)))]
  -- Step 3: H(Y2_{u₁} | Y1_all P, S_A, K_T) ≤ H(V_nc | Y1_all P, S_A, K_T)
  --   = H(V_nc | Y1_all P, K_T) - L * log₂ q ≤ ((h - 1) * yEff + uEff - 1)_+ * L * log₂ q!
  have hY1_le_V : rvHc S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set)
      (fun ω => (S.Y1_all P ω, S.sumSet P.A_set ω, S.K_T Tset ω)) ≤
      rvHc S.dist V_nc (fun ω => (S.sumSet P.A_set ω, (S.Y1_all P ω, S.K_T Tset ω))) := by
    have h1 := rvHc_comp_le S.dist V_nc (fun t => t ⟨u₁, hu₁_nc⟩)
      (fun ω => (S.sumSet P.A_set ω, (S.Y1_all P ω, S.K_T Tset ω)))
    let eC : ((Fin U → S.Y1Type) × (Fin S.L → S.Fq) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) ≃
        ((Fin S.L → S.Fq) × ((Fin U → S.Y1Type) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) :=
      { toFun := fun t => (t.2.1, (t.1, t.2.2))
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h2 := rvHc_cond_equiv S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set)
      (fun ω => (S.Y1_all P ω, S.sumSet P.A_set ω, S.K_T Tset ω)) eC
    have hfn : (fun ω => eC (S.Y1_all P ω, S.sumSet P.A_set ω, S.K_T Tset ω)) =
        (fun ω => (S.sumSet P.A_set ω, (S.Y1_all P ω, S.K_T Tset ω))) := rfl
    rw [hfn] at h2
    linarith
  have hc1 := rvHc_chain_rule S.dist V_nc (S.sumSet P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
  have hc2 := rvHc_chain_rule S.dist (S.sumSet P.A_set) V_nc (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
  have hsw := rvHc_equiv_left S.dist (fun ω => (V_nc ω, S.sumSet P.A_set ω))
    (Equiv.prodComm _ _) (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  -- Upper bound H(V_nc | Y1_all P, K_T) ≤ uEff * L * log₂ q + (h - 1) * yEff * L * log₂ q!
  have hsub := rvHc_restrict_subadd S.dist (fun u => S.Y2_rv u (P.C_u u) P.A_set) D_nc
    (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
  have heqV : rvHc S.dist V_nc (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) =
      rvHc S.dist (restrictRV (fun u => S.Y2_rv u (P.C_u u) P.A_set) D_nc)
        (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) := rfl
  have hsplit : ∑ u ∈ D_nc, rvHc S.dist (S.Y2_rv u (P.C_u u) P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) =
      rvHc S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) +
      ∑ u ∈ D_nc.erase u₁, rvHc S.dist (S.Y2_rv u (P.C_u u) P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) :=
    (Finset.add_sum_erase _ _ hu₁_nc).symm
  -- Bound u₁ term by uEff * L * log₂ q
  have hu₁_ub : rvHc S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) ≤
      uEff V₀ T S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    unfold uEff; rw [min_mul_of_nonneg _ _ (le_of_lt hLpos)]
    refine le_min ?_ ?_
    · have h1 := rvHc_le_log2_card S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
      have h2 : log2 (Fintype.card S.Y2Type : ℝ) = S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        unfold Scheme.yRate; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
      linarith
    · let C1' : Finset (Fin V) := P.C_u u₁ \ R₁
      have hC1'_card : C1'.card = V₀ - rParam V₀ T := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR₁_sub, hPC_card u₁ hu₁D, hR₁_card]
      let X2_nc : S.Ω → (∀ _ : C1', S.X2Type) := fun ω v => S.X2_rv (u₁, v.1) P.A_set ω
      have hdet : rvHc S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set)
          (fun ω => (X2_nc ω, (S.Y1_all P ω, S.K_T Tset ω))) = 0 := by
        let φ : (∀ _ : C1', S.X2Type) × ((Fin U → S.Y1Type) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) → S.Y2Type := fun t =>
          S.g2 u₁ (P.C_u u₁) P.A_set (fun v =>
            if hvR : v.1 ∈ R₁ then
              have hvT : (u₁, v.1) ∈ Tset := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v.1, hvR, rfl⟩)
              S.f2 (u₁, v.1) (t.2.2.1 ⟨(u₁, v.1), hvT⟩) (t.2.2.2 ⟨(u₁, v.1), hvT⟩) P.A_set
            else t.1 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvR⟩⟩)
        refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
        simp only [φ, Scheme.Y2_rv, Scheme.X2_rv, X2_nc, Scheme.K_T, Scheme.Z_rv]
        congr 1; funext v; split_ifs <;> rfl
      have hcr1 := rvHc_chain_rule S.dist X2_nc (S.Y2_rv u₁ (P.C_u u₁) P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
      have hcr2 := rvHc_chain_rule S.dist (S.Y2_rv u₁ (P.C_u u₁) P.A_set) X2_nc (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
      have hsw' := rvHc_equiv_left S.dist (fun ω => (X2_nc ω, S.Y2_rv u₁ (P.C_u u₁) P.A_set ω))
        (Equiv.prodComm _ _) (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw'
      have hnn := rvHc_nonneg S.dist X2_nc (fun ω => (S.Y2_rv u₁ (P.C_u u₁) P.A_set ω, (S.Y1_all P ω, S.K_T Tset ω)))
      have hub := rvHc_le_log2_card S.dist X2_nc (fun ω => (S.Y1_all P ω, S.K_T Tset ω))
      have hcard : log2 (Fintype.card (∀ _ : C1', S.X2Type) : ℝ) =
          ((V₀ - rParam V₀ T : ℕ) : ℝ) * S.xRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        rw [Fintype.card_fun, Fintype.card_coe, hC1'_card]
        unfold log2 Scheme.xRate; push_cast; rw [Real.log_pow, mul_div_assoc, mul_assoc]
        congr 1; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
      linarith
  -- Bound the h - 1 other relays by (h - 1) * yEff * L * log₂ q
  have hother_ub : ∑ u ∈ D_nc.erase u₁, rvHc S.dist (S.Y2_rv u (P.C_u u) P.A_set) (fun ω => (S.Y1_all P ω, S.K_T Tset ω)) ≤
      ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    calc _ ≤ ∑ _u ∈ D_nc.erase u₁, yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
          Finset.sum_le_sum fun u hu =>
            lem_Y2_ub_yEff S u (P.C_u u) (hPC_card u (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2).1) P.A_set _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu₁_nc, hDnc_card, mul_assoc]
  unfold epsCut posPart
  rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), zero_mul]
  exact le_trans (by linarith) (le_max_right _ _)

end Lemma3ExactDet

section SwitchingStep1

variable {U U₀ V V₀ T : ℕ}

set_option maxHeartbeats 2400000 in
/-- **Theorem 4, Step 1 (Colluder-Switching cluster-subset bound for `a ≥ 1`)**:
    For `a ≥ 1`, any anchor relay `u₁`, `(a - 1)`-subset `Q⁻` (`u₁ ∉ Q⁻`), `V₀`-subsets `C_u`,
    and `r`-subset `R₁ ⊆ C_u u₁`, putting
    `T₀ := R₁.image (u₁, ·) ∪ Q⁻.biUnion (fun u => (C_u u).image (u, ·))` and
    `C'₁ := (C_u u₁).image (u₁, ·) \ T₀`:
    `H(Z_{C'₁} | Z_{T₀}) ≥ (1 + (U * Δ - ε)_+) * L * log₂ q`,
    where `Δ = (1 - (h - 1) * y_eff)_+` and `ε = epsCut U₀ V₀ T x y`. -/
theorem lem_switching_cluster_bound (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) (ha1 : 1 ≤ aParam V₀ T)
    (u₁ : Fin U) (Qminus : Finset (Fin U)) (hQm_card : Qminus.card = aParam V₀ T - 1) (hu₁Qm : u₁ ∉ Qminus)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u, (C_u u).card = V₀)
    (R₁ : Finset (Fin V)) (hR₁_sub : R₁ ⊆ C_u u₁) (hR₁_card : R₁.card = rParam V₀ T) :
    let T₀ : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Qminus.biUnion (fun u => (C_u u).image (fun v => (u, v)))
    let C1' : Finset (User U V) := (C_u u₁).image (fun v => (u₁, v)) \ T₀
    (1 + posPart ((U : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate) -
        epsCut U₀ V₀ T S.xRate S.yRate)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.Z_sub C1') (S.Z_sub T₀) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, hhU, _, _, _, _⟩ := admissible_facts hadm
  intro T₀ C1'
  set a := aParam V₀ T
  set r := rParam V₀ T
  set h := hParam U₀ V₀ T
  set n := U - a - 1
  have hn2 : 2 ≤ n := by omega
  have hLpos := S.L_log2_pos
  -- Pick one outside user j_u ∉ C_u u for each relay u
  have hex_j : ∀ u : Fin U, ∃ v : Fin V, v ∉ C_u u := fun u => by
    have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu u]; simp; omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v, hv⟩
  choose j_u hj_u using hex_j
  -- Partition Fin U \ ({u₁} ∪ Qminus) (size n + 1 ≥ 3) into u_U and Rem (size n ≥ 2)!
  let Free : Finset (Fin U) := Finset.univ \ insert u₁ Qminus
  have hFree_card : Free.card = n + 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_insert_of_notMem hu₁Qm, hQm_card, Finset.card_univ, Fintype.card_fin]; omega
  have hFree_ne : Free.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u_U, huU_free⟩ := hFree_ne
  let Rem : Finset (Fin U) := Free.erase u_U
  have hRem_card : Rem.card = n := by rw [Finset.card_erase_of_mem huU_free, hFree_card]; omega
  let eRem : Fin n ≃ Rem := (Rem.equivFinOfCardEq hRem_card).symm
  -- Q := insert u_U Qminus (size a), indexed by eQ : Fin a ≃ Q with eQ ⟨a - 1, _⟩ = u_U!
  have huU_notQm : u_U ∉ Qminus := fun h => (Finset.mem_sdiff.mp huU_free).2 (Finset.mem_insert_of_mem h)
  have huU_ne1 : u_U ≠ u₁ := fun h => (Finset.mem_sdiff.mp huU_free).2 (h ▸ Finset.mem_insert_self _ _)
  let Q : Finset (Fin U) := insert u_U Qminus
  have hQ_card : Q.card = a := by rw [Finset.card_insert_of_notMem huU_notQm, hQm_card]; omega
  have hu₁Q : u₁ ∉ Q := by rw [Finset.mem_insert]; rintro (h | h); exact huU_ne1 h.symm; exact hu₁Qm h
  let eQ : Fin a ≃ Q := (Q.equivFinOfCardEq hQ_card).symm
  -- Designated relay u₂ := eRem ⟨0, _⟩ ∈ Rem!
  let u₂ : Fin U := (eRem ⟨0, by omega⟩).1
  have hu₂_rem : u₂ ∈ Rem := (eRem ⟨0, by omega⟩).2
  have hu₂_ne1 : u₂ ≠ u₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu₂_rem).2).2 (h ▸ Finset.mem_insert_self _ _)
  have hu₂_notQ : u₂ ∉ Q := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact (Finset.mem_erase.mp hu₂_rem).1 h
    · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu₂_rem).2).2 (Finset.mem_insert_of_mem h)
  -- Two overlapping T-colluder sets T' = T₀ ∪ C_{u₂} and T_set = T₀ ∪ C_{u_U}!
  let T' : Finset (User U V) := T₀ ∪ (C_u u₂).image (fun v => (u₂, v))
  let T_set : Finset (User U V) := T₀ ∪ (C_u u_U).image (fun v => (u_U, v))
  have hT0_card : T₀.card = a * V₀ - V₀ + r := by
    have hdisj : Disjoint (R₁.image (fun v => (u₁, v))) (Qminus.biUnion (fun u => (C_u u).image (fun v => (u, v)))) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨u, huQ, hu2⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
      exact hu₁Qm ((Prod.mk.inj heq).1 ▸ huQ)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      hR₁_card, Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu]
      rw [Finset.sum_const, smul_eq_mul, hQm_card, Nat.sub_mul, one_mul]; omega
    · intro u _ u' _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hT'_card : T'.card = T := by
    have hdisj : Disjoint T₀ ((C_u u₂).image (fun v => (u₂, v))) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with ha' | hb'
      · rcases Finset.mem_image.mp ha' with ⟨_, _, heq⟩; exact hu₂_ne1 (Prod.mk.inj heq).1.symm
      · rcases Finset.mem_biUnion.mp hb' with ⟨u, huQ, hu2⟩
        rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
        exact hu₂_notQ (Finset.mem_insert_of_mem ((Prod.mk.inj heq).1 ▸ huQ))
    rw [Finset.card_union_of_disjoint hdisj, hT0_card,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu u₂]
    have : V₀ ≤ a * V₀ := Nat.le_mul_of_pos_left V₀ (by omega)
    omega
  have hTset_card : T_set.card = T := by
    have hdisj : Disjoint T₀ ((C_u u_U).image (fun v => (u_U, v))) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with ha' | hb'
      · rcases Finset.mem_image.mp ha' with ⟨_, _, heq⟩; exact huU_ne1 (Prod.mk.inj heq).1.symm
      · rcases Finset.mem_biUnion.mp hb' with ⟨u, huQ, hu2⟩
        rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
        exact huU_notQm ((Prod.mk.inj heq).1 ▸ huQ)
    rw [Finset.card_union_of_disjoint hdisj, hT0_card,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu u_U]
    have : V₀ ≤ a * V₀ := Nat.le_mul_of_pos_left V₀ (by omega)
    omega
  -- Unimodular family on Fin n = {0, ..., n - 1} with base set s := {0, ..., h - 2} (size h - 1) and p := h - 1 ∉ s!
  -- Wait: let s := Finset.univ.filter (fun j : Fin n => j.1 < h - 1) (size h - 1, containing 0!), p := ⟨h - 1, by omega⟩ ∉ s!
  -- Then unimodRows s p has:
  --   row p (index h - 1) = insert p s = {0, ..., h - 1} (size h!) -> this is A_omit's untouched set!
  --   row 0 (index 0 ∈ s) = (insert p s).erase 0 = {1, ..., h - 1} (size h - 1, avoiding 0 = u₂!) -> base row r₀ = 0 for Group 3!
  --   rows j ∈ s \ {0} (h - 2 rows) = (insert p s).erase j (size h - 1, Group 1!)
  --   rows j ∉ insert p s (n - h rows) = insert j (s.erase 0) (size h - 1, Group 2!)
  -- Total non-p rows = n - 1, plus a Group 3 rows = n - 1 + a = U - 2!
  -- And row p + (n - 1) non-p rows + a Group 3 rows = n + a = U - 1, whose matrix is LITERALLY switchingMatrix (incidence (unimodRows s p)) 0 ...!
  let s_un : Finset (Fin n) := Finset.univ.filter fun j : Fin n => 0 ≤ j.1 ∧ j.1 < h - 1
  have hs_card : s_un.card = h - 1 := by rw [card_fin_range_filter 0 (h - 1) (by omega) (by omega)]; omega
  let p_un : Fin n := ⟨h - 1, by omega⟩
  have hp_not : p_un ∉ s_un := by simp [s_un, p_un]
  let r0_un : Fin n := ⟨0, by omega⟩
  have hr0_mem : r0_un ∈ s_un := by simp [s_un, r0_un]; omega
  -- Helper: set of relays in Rem corresponding to a subset of Fin n
  let toRem : Finset (Fin n) → Finset (Fin U) := fun S => S.image (fun j => (eRem j).1)
  have htoRem_inj : Function.Injective (fun j : Fin n => (eRem j).1) := Subtype.val_injective.comp eRem.injective
  have htoRem_card : ∀ S : Finset (Fin n), (toRem S).card = S.card := fun S => Finset.card_image_of_injective S htoRem_inj
  -- Define A_omit: B = D = {u₁} ∪ toRem (insert p_un s_un) ∪ Qminus (size 1 + h + (a - 1) = U₀!)
  -- Round-1 arrivals: C_u u for u ∉ Q, insert (j_u u) (C_u u) for u ∈ Q (exact full transcript Y!)
  let A_r1 : Fin U → Finset (Fin V) := fun u => if u ∈ Q then insert (j_u u) (C_u u) else C_u u
  have hAr1_card : ∀ u, V₀ ≤ (A_r1 u).card := fun u => by
    dsimp [A_r1]; split_ifs
    · rw [Finset.card_insert_of_notMem (hj_u u), hCu u]; omega
    · rw [hCu u]
  let P_omit : AdmissiblePattern U U₀ V V₀ :=
    { A_u := A_r1, hA := hAr1_card
      B := insert u₁ (Qminus ∪ toRem (insert p_un s_un))
      hB := by
        have hd : Disjoint Qminus (toRem (insert p_un s_un)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (Finset.mem_insert_of_mem h1)
        have hu1n : u₁ ∉ Qminus ∪ toRem (insert p_un s_un) := by
          rw [Finset.mem_union]; rintro (h1 | h2)
          · exact hu₁Qm h1
          · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (hj ▸ Finset.mem_insert_self _ _)
        rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQm_card,
          htoRem_card, Finset.card_insert_of_notMem hp_not, hs_card]
        dsimp [a, h] at *; unfold hParam at *; omega
      C_u := C_u
      hC_sub := fun u _ => by dsimp [A_r1]; split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
      hC_card := fun u _ => by rw [hCu u]
      D := insert u₁ (Qminus ∪ toRem (insert p_un s_un))
      hD_sub := Finset.Subset.refl _
      hD_card := by
        have hd : Disjoint Qminus (toRem (insert p_un s_un)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (Finset.mem_insert_of_mem h1)
        have hu1n : u₁ ∉ Qminus ∪ toRem (insert p_un s_un) := by
          rw [Finset.mem_union]; rintro (h1 | h2)
          · exact hu₁Qm h1
          · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (hj ▸ Finset.mem_insert_self _ _)
        rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQm_card,
          htoRem_card, Finset.card_insert_of_notMem hp_not, hs_card]
        dsimp [a, h] at *; unfold hParam at *; omega }
  -- Define A_0: B = insert u_U P_omit.B (size U₀ + 1), D = insert u₁ (Q ∪ toRem s_un) (size U₀),
  -- Round-1 arrivals: C_u u for u ∉ Qminus, insert (j_u u) (C_u u) for u ∈ Qminus!
  -- Notice: S_{A_0} = S_{A_omit} + S_{C_{u_U}}!
  let A_r1_0 : Fin U → Finset (Fin V) := fun u => if u ∈ Qminus then insert (j_u u) (C_u u) else C_u u
  let P_0 : AdmissiblePattern U U₀ V V₀ :=
    { A_u := A_r1_0
      hA := fun u => by
        dsimp [A_r1_0]; split_ifs
        · rw [Finset.card_insert_of_notMem (hj_u u), hCu u]; omega
        · rw [hCu u]
      B := insert u_U P_omit.B
      hB := by
        have h1 : P_omit.B.card = U₀ := by
          have hd : Disjoint Qminus (toRem (insert p_un s_un)) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (Finset.mem_insert_of_mem h1)
          have hu1n : u₁ ∉ Qminus ∪ toRem (insert p_un s_un) := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact hu₁Qm h1
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (hj ▸ Finset.mem_insert_self _ _)
          dsimp [P_omit]
          rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQm_card,
            htoRem_card, Finset.card_insert_of_notMem hp_not, hs_card]
          dsimp [a, h] at *; unfold hParam at *; omega
        have := Finset.card_le_card (Finset.subset_insert u_U P_omit.B); omega
      C_u := C_u
      hC_sub := fun u _ => by dsimp [A_r1_0]; split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
      hC_card := fun u _ => by rw [hCu u]
      D := insert u₁ (Q ∪ toRem s_un)
      hD_sub := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_union, P_omit, Q] at hu ⊢
        rcases hu with rfl | (rfl | huQm) | huS
        · right; left; rfl
        · left; rfl
        · right; right; left; exact huQm
        · right; right; right
          rcases Finset.mem_image.mp huS with ⟨j, hj, rfl⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_insert_of_mem hj, rfl⟩
      hD_card := by
        have hd : Disjoint Q (toRem s_un) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
          rcases Finset.mem_insert.mp h1 with hU | hQm
          · exact (Finset.mem_erase.mp (eRem j).2).1 hU
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (Finset.mem_insert_of_mem hQm)
        have hu1n : u₁ ∉ Q ∪ toRem s_un := by
          rw [Finset.mem_union]; rintro (h1 | h2)
          · exact hu₁Q h1
          · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (hj ▸ Finset.mem_insert_self _ _)
        rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQ_card, htoRem_card, hs_card]
        dsimp [a, h] at *; unfold hParam at *; omega }
  -- Define the (n - 1) + a = U - 2 announcements B_idx indexed by ι_B := {j : Fin n // j ≠ p_un} ⊕ Fin a!
  let ι_all := Fin n ⊕ Fin a
  let P_all : ι_all → AdmissiblePattern U U₀ V V₀ := fun idx =>
    match idx with
    | Sum.inl j =>
      if hj : j = p_un then P_omit
      else
        let B_j : Finset (Fin U) := insert u₁ (Q ∪ toRem (unimodRows s_un p_un j))
        let D_j : Finset (Fin U) :=
          insert u₁ (Q ∪ toRem (if j ∈ s_un then insert p_un (s_un.erase j) else s_un))
        { A_u := C_u, hA := fun u => by rw [hCu u]
          B := B_j
          hB := by
            have hd : Disjoint Q (toRem (unimodRows s_un p_un j)) := by
              rw [Finset.disjoint_left]; intro u h1 h2
              rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
              rcases Finset.mem_insert.mp h1 with hU | hQm
              · exact (Finset.mem_erase.mp (eRem k).2).1 hU
              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (Finset.mem_insert_of_mem hQm)
            have hu1n : u₁ ∉ Q ∪ toRem (unimodRows s_un p_un j) := by
              rw [Finset.mem_union]; rintro (h1 | h2)
              · exact hu₁Q h1
              · rcases Finset.mem_image.mp h2 with ⟨k, _, hk⟩
                exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (hk ▸ Finset.mem_insert_self _ _)
            have huc := unimodRows_card s_un hp_not j
            rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQ_card, htoRem_card]
            rcases huc with h1 | h2 <;> rw [hs_card] at * <;> dsimp [a, h] at * <;> unfold hParam at * <;> omega
          C_u := C_u, hC_sub := fun _ _ => Finset.Subset.refl _, hC_card := fun u _ => by rw [hCu u]
          D := D_j
          hD_sub := fun u hu => by
            simp only [D_j, B_j, unimodRows, Finset.mem_insert, Finset.mem_union, toRem, Finset.mem_image] at hu ⊢
            rcases hu with rfl | huQ | ⟨k, hk, rfl⟩
            · left; rfl
            · right; left; exact huQ
            · right; right; refine ⟨k, ?_, rfl⟩
              split_ifs at hk ⊢ with hjs
              · exact hk
              · exact Finset.mem_insert_of_mem hk
          hD_card := by
            let S_dj : Finset (Fin n) := if j ∈ s_un then insert p_un (s_un.erase j) else s_un
            have hSdj_card : S_dj.card = h - 1 := by
              dsimp [S_dj]; split_ifs with hjs
              · have hp_not_er : p_un ∉ s_un.erase j := fun h => hp_not (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hp_not_er, Finset.card_erase_of_mem hjs, hs_card]; omega
              · exact hs_card
            have hd : Disjoint Q (toRem S_dj) := by
              rw [Finset.disjoint_left]; intro u h1 h2
              rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
              rcases Finset.mem_insert.mp h1 with hU | hQm
              · exact (Finset.mem_erase.mp (eRem k).2).1 hU
              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (Finset.mem_insert_of_mem hQm)
            have hu1n : u₁ ∉ Q ∪ toRem S_dj := by
              rw [Finset.mem_union]; rintro (h1 | h2)
              · exact hu₁Q h1
              · rcases Finset.mem_image.mp h2 with ⟨k, _, hk⟩
                exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (hk ▸ Finset.mem_insert_self _ _)
            change (insert u₁ (Q ∪ toRem S_dj)).card ≥ U₀
            rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQ_card, htoRem_card, hSdj_card]
            dsimp [a, h] at *; unfold hParam at *; omega }
    | Sum.inr q =>
      -- Group 3: untouched subset unimodRows s_un p_un r0_un (size h - 1), arrival insert (j_u (eQ q)) at eQ q!
      let B_q : Finset (Fin U) := insert u₁ (Q ∪ toRem (unimodRows s_un p_un r0_un))
      { A_u := fun u => if u = (eQ q).1 then insert (j_u u) (C_u u) else C_u u
        hA := fun u => by
          split_ifs
          · rw [Finset.card_insert_of_notMem (hj_u u), hCu u]; omega
          · rw [hCu u]
        B := B_q
        hB := by
          have hd : Disjoint Q (toRem (unimodRows s_un p_un r0_un)) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
            rcases Finset.mem_insert.mp h1 with hU | hQm
            · exact (Finset.mem_erase.mp (eRem k).2).1 hU
            · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (Finset.mem_insert_of_mem hQm)
          have hu1n : u₁ ∉ Q ∪ toRem (unimodRows s_un p_un r0_un) := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact hu₁Q h1
            · rcases Finset.mem_image.mp h2 with ⟨k, _, hk⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (hk ▸ Finset.mem_insert_self _ _)
          have huc := unimodRows_card s_un hp_not r0_un
          rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQ_card, htoRem_card]
          rcases huc with h1 | h2 <;> rw [hs_card] at * <;> dsimp [a, h] at * <;> unfold hParam at * <;> omega
        C_u := C_u, hC_sub := fun u _ => by split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
        hC_card := fun u _ => by rw [hCu u]
        D := B_q, hD_sub := Finset.Subset.refl _
        hD_card := by
          have hd : Disjoint Q (toRem (unimodRows s_un p_un r0_un)) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
            rcases Finset.mem_insert.mp h1 with hU | hQm
            · exact (Finset.mem_erase.mp (eRem k).2).1 hU
            · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (Finset.mem_insert_of_mem hQm)
          have hu1n : u₁ ∉ Q ∪ toRem (unimodRows s_un p_un r0_un) := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact hu₁Q h1
            · rcases Finset.mem_image.mp h2 with ⟨k, _, hk⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (hk ▸ Finset.mem_insert_self _ _)
          have huc := unimodRows_card s_un hp_not r0_un
          rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQ_card, htoRem_card]
          rcases huc with h1 | h2 <;> rw [hs_card] at * <;> dsimp [a, h] at * <;> unfold hParam at * <;> omega }
  -- Key variables at Relay u₁:
  let Y1_u1 : S.Ω → S.Y1Type := S.Y1_rv u₁ (C_u u₁)
  let U_omit : S.Ω → S.Y2Type := S.Y2_rv u₁ (C_u u₁) P_omit.A_set
  let U_0 : S.Ω → S.Y2Type := S.Y2_rv u₁ (C_u u₁) P_0.A_set
  let ι_B := {idx : ι_all // idx ≠ Sum.inl p_un}
  have hcard_B : Fintype.card ι_B = U - 2 := by
    have hall : Fintype.card ι_all = U - 1 := by simp [ι_all, n, a]; omega
    rw [Fintype.card_subtype_compl, hall, Fintype.card_subtype_eq]; omega
  let eB : Fin (U - 2) ≃ ι_B := (Fintype.equivFinOfCardEq hcard_B).symm
  let U_B : Fin (U - 2) → S.Ω → S.Y2Type := fun k => S.Y2_rv u₁ (C_u u₁) (P_all (eB k).1).A_set
  let U_Bvec : S.Ω → (∀ _ : (Finset.univ : Finset (Fin (U - 2))), S.Y2Type) := restrictRV U_B Finset.univ
  set Δ : ℝ := posPart (1 - ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate)
  set eps : ℝ := epsCut U₀ V₀ T S.xRate S.yRate
  -- PHASE A (using T' = T₀ ∪ C_{u₂}):
  -- H(Y1_u1, U_omit, U_0 | W_{C1'}, K_{T₀}) ≥ (1 + 2 * Δ) * L * log₂ q!
  have hPhaseA : (1 + 2 * Δ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (Y1_u1 ω, U_omit ω, U_0 ω)) (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω)) := by
    -- Round-1 transcript Y' with arrival C_{u₂} ∪ {j_{u₂}} at u₂, C_u ∪ {j_u} at Qminus, C_u elsewhere
    let A_r1' : Fin U → Finset (Fin V) := fun u =>
      if u = u₂ ∨ u ∈ Qminus then insert (j_u u) (C_u u) else C_u u
    have hAr1'_card : ∀ u, V₀ ≤ (A_r1' u).card := fun u => by
      dsimp [A_r1']; split_ifs
      · rw [Finset.card_insert_of_notMem (hj_u u), hCu u]; omega
      · rw [hCu u]
    let Y' : S.Ω → (Fin U → S.Y1Type) := fun ω u => S.Y1_rv u (A_r1' u) ω
    have hpriv' := S.lem_round1_server_privacy hadm hval A_r1' hAr1'_card T' (by omega)
    -- Two disjoint noncolluder blocks outside (C1' ∪ T'):
    --   B_0 = S_{A_omit} \ (C1' ∪ T') (contains (eRem p_un, v) since p_un ≠ r0_un!)
    --   B_1 = C_{u_U} (disjoint from B_0 since u_U ∉ P_omit.B!)
    -- Incidence matrix M2 = [[1, 0], [1, 1]] (det = 1)!
    let B2 : Fin 2 → Finset (User U V) := fun k =>
      if k = 0 then P_omit.A_set \ (C1' ∪ T') else (C_u u_U).image (fun v => (u_U, v))
    let M2 : Matrix (Fin 2) (Fin 2) S.Fq := ![![1, 0], ![1, 1]]
    have hM2_unit : IsUnit M2.det := by rw [Matrix.det_fin_two]; simp [M2]
    have hind2 := rvHc_sum_blocks_indep S T' C1' Y' hpriv' B2
      (fun k => by
        fin_cases k
        · -- (eRem p_un, v₀) ∈ P_omit.A_set \ (C1' ∪ T')
          have hCne : (C_u (eRem p_un).1).Nonempty := Finset.card_pos.mp (by rw [hCu]; omega)
          obtain ⟨v, hv⟩ := hCne
          refine ⟨((eRem p_un).1, v), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
          · simp only [AdmissiblePattern.A_set, P_omit, A_r1, Finset.mem_filter, Finset.mem_univ, true_and]
            have hnotQ : (eRem p_un).1 ∉ Q := by
              rw [Finset.mem_insert]; rintro (h1 | h2)
              · exact (Finset.mem_erase.mp (eRem p_un).2).1 h1
              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem p_un).2).2).2 (Finset.mem_insert_of_mem h2)
            rw [if_neg hnotQ]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p_un, Finset.mem_insert_self _ _, rfl⟩)), hv⟩
          · rw [Finset.mem_union]; rintro (hC | hT')
            · rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hC).1 with ⟨_, _, heq⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem p_un).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.mp hT' with hT0 | hC2
              · rcases Finset.mem_union.mp hT0 with hR | hQm
                · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩
                  exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem p_un).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_self _ _)
                · rcases Finset.mem_biUnion.mp hQm with ⟨u, huQ, hu2⟩
                  rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
                  exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem p_un).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_of_mem huQ)
              · rcases Finset.mem_image.mp hC2 with ⟨_, _, heq⟩
                have := eRem.injective (Subtype.ext (Prod.mk.inj heq).1)
                exact hp_not (this ▸ hr0_mem)
        · exact Finset.Nonempty.image (Finset.card_pos.mp (by rw [hCu]; omega)) _)
      (fun k => by
        dsimp only [B2]
        by_cases hk : k = 0
        · rw [ite_eq_left hk]; exact disjoint_sdiff_self_left.mono_right Finset.subset_union_right
        · rw [ite_eq_right hk]; rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_union.mp h2 with hT0 | hC2
          · rcases Finset.mem_union.mp hT0 with hR | hQm
            · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩; exact huU_ne1 (Prod.mk.inj heq).1.symm
            · rcases Finset.mem_biUnion.mp hQm with ⟨u, huQ, hu2⟩
              rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩; exact huU_notQm ((Prod.mk.inj heq).1 ▸ huQ)
          · rcases Finset.mem_image.mp hC2 with ⟨_, _, heq⟩
            exact hu₂_notQ (Finset.mem_insert_self _ _ |> fun h => (Prod.mk.inj heq).1.symm ▸ h))
      (fun k => by
        dsimp only [B2]
        by_cases hk : k = 0
        · rw [ite_eq_left hk]; exact disjoint_sdiff_self_left.mono_right Finset.subset_union_left
        · rw [ite_eq_right hk]; rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h2).1 with ⟨_, _, heq⟩
          exact huU_ne1 (Prod.mk.inj heq).1.symm)
      (fun k₁ k₂ hne => by
        fin_cases k₁ <;> fin_cases k₂
        · exact absurd rfl hne
        · rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
          have hA := (Finset.mem_sdiff.mp h1).1
          rw [← hv] at hA
          simp only [AdmissiblePattern.A_set, P_omit, toRem, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hA
          rcases hA.1 with h1' | h2' | ⟨j, _, hj⟩
          · exact huU_ne1 h1'
          · exact huU_notQm h2'
          · exact (Finset.mem_erase.mp (eRem j).2).1 hj
        · rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩
          have hA := (Finset.mem_sdiff.mp h2).1
          rw [← hv] at hA
          simp only [AdmissiblePattern.A_set, P_omit, toRem, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hA
          rcases hA.1 with h1' | h2' | ⟨j, _, hj⟩
          · exact huU_ne1 h1'
          · exact huU_notQm h2'
          · exact (Finset.mem_erase.mp (eRem j).2).1 hj
        · exact absurd rfl hne)
      M2 hM2_unit (fun k => if k = 0 then P_omit.A_set else P_0.A_set)
      (fun k ω l => by
        -- Verify P_0.A_set = P_omit.A_set ∪ (C_u u_U).image (u_U, ·) (disjoint!)
        have hP0_eq : P_0.A_set = P_omit.A_set ∪ (C_u u_U).image (fun v => (u_U, v)) := by
          ext ⟨u, v⟩
          simp only [AdmissiblePattern.A_set, P_0, P_omit, A_r1_0, A_r1, Q, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨huU | huB, hv⟩
            · right; rw [huU] at hv; rw [ite_eq_right huU_notQm] at hv; exact ⟨v, hv, huU.symm, rfl⟩
            · left; refine ⟨huB, ?_⟩
              have hu_neU : u ≠ u_U := fun h => by
                subst h; rcases huB with h1 | h2 | h3
                · exact huU_ne1 h1
                · exact huU_notQm h2
                · rcases Finset.mem_image.mp h3 with ⟨j, _, hj⟩; exact (Finset.mem_erase.mp (eRem j).2).1 hj
              by_cases huQm : u ∈ Qminus
              · simp [huQm] at hv ⊢; exact hv
              · simp [huQm, hu_neU] at hv ⊢; exact hv
          · rintro (⟨huB, hv⟩ | ⟨v', hv', huU, hv'eq⟩)
            · refine ⟨Or.inr huB, ?_⟩
              have hu_neU : u ≠ u_U := fun h => by
                subst h; rcases huB with h1 | h2 | h3
                · exact huU_ne1 h1
                · exact huU_notQm h2
                · rcases Finset.mem_image.mp h3 with ⟨j, _, hj⟩; exact (Finset.mem_erase.mp (eRem j).2).1 hj
              by_cases huQm : u ∈ Qminus
              · simp [huQm] at hv ⊢; exact hv
              · simp [huQm, hu_neU] at hv ⊢; exact hv
            · subst hv'eq; rw [← huU]; exact ⟨Or.inl rfl, by rw [ite_eq_right huU_notQm]; exact hv'⟩
        have hP0_disj : Disjoint P_omit.A_set ((C_u u_U).image (fun v => (u_U, v))) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
          rw [← hv] at h1
          simp only [AdmissiblePattern.A_set, P_omit, toRem, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h1
          rcases h1.1 with h1' | h2' | ⟨j, _, hj⟩
          · exact huU_ne1 h1'
          · exact huU_notQm h2'
          · exact (Finset.mem_erase.mp (eRem j).2).1 hj
        have hdisj_si : Disjoint (P_omit.A_set \ (C1' ∪ T')) (P_omit.A_set ∩ (C1' ∪ T')) :=
          disjoint_sdiff_self_left.mono_right Finset.inter_subset_right
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Fin.isValue, ↓reduceIte, Fin.sum_univ_two, M2, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, B2, Scheme.sumSet]
          rw [← Finset.sum_union hdisj_si, Finset.sdiff_union_inter]
        · have hk1 : k = 1 := by fin_cases k; exact absurd rfl hk0; rfl
          subst hk1
          simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_two, M2, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, B2, Scheme.sumSet]
          have hdisj_uU_CT : Disjoint ((C_u u_U).image (fun v => (u_U, v))) (C1' ∪ T') := by
            rw [Finset.disjoint_left]; intro i h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_union.mp h2 with hC | hT'
            · rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hC).1 with ⟨_, _, heq⟩; exact huU_ne1 (Prod.mk.inj heq).1.symm
            · rcases Finset.mem_union.mp hT' with hT0 | hC2
              · rcases Finset.mem_union.mp hT0 with hR | hQm
                · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩; exact huU_ne1 (Prod.mk.inj heq).1.symm
                · rcases Finset.mem_biUnion.mp hQm with ⟨u, huQ, hu2⟩
                  rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩; exact huU_notQm ((Prod.mk.inj heq).1 ▸ huQ)
              · rcases Finset.mem_image.mp hC2 with ⟨_, _, heq⟩
                exact hu₂_notQ ((Prod.mk.inj heq).1.symm ▸ Finset.mem_insert_self _ _)
          have hinter_eq : P_0.A_set ∩ (C1' ∪ T') = P_omit.A_set ∩ (C1' ∪ T') := by
            rw [hP0_eq, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_uU_CT, Finset.union_empty]
          rw [hinter_eq, hP0_eq, Finset.sum_union hP0_disj, add_right_comm, ← Finset.sum_union hdisj_si, Finset.sdiff_union_inter]
          )
    -- Apply rvHc_indep_targets_lb to (S_{A_omit}, S_{A_0}) and (U_omit, U_0) given Cond' = (Y', W_{C1'}, K_{T'})!
    let Cond' := fun ω => (Y' ω, S.W_sub C1' ω, S.K_T T' ω)
    have hU2_lb : 2 * Δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (fun ω => (U_omit ω, U_0 ω)) Cond' := by
      let S2 : Fin 2 → S.Ω → (Fin S.L → S.Fq) := fun k => S.sumSet (if k = 0 then P_omit.A_set else P_0.A_set)
      let U2 : Fin 2 → S.Ω → S.Y2Type := fun k => if k = 0 then U_omit else U_0
      have hind_f : rvHc S.dist (restrictRV S2 Finset.univ) Cond' = ∑ k : Fin 2, rvHc S.dist (S2 k) Cond' := by
        let e2 : (∀ _ : (Finset.univ : Finset (Fin 2)), Fin S.L → S.Fq) ≃ (Fin 2 → Fin S.L → S.Fq) :=
          { toFun := fun f k => f ⟨k, Finset.mem_univ k⟩, invFun := fun f k => f k.1
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have he := rvHc_equiv_left S.dist (restrictRV S2 Finset.univ) e2 Cond'
        have hfn : (fun ω => e2 (restrictRV S2 Finset.univ ω)) = (fun ω k => S2 k ω) := rfl
        rw [hfn] at he
        have h2a : rvHc S.dist (fun ω k => S2 k ω) Cond' = (2 : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
          have := hind2.2; rw [Fintype.card_fin] at this; exact this
        have h2b : ∀ k : Fin 2, rvHc S.dist (S2 k) Cond' = (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := fun k =>
          hind2.1 k
        rw [← he, h2a, Fin.sum_univ_two, h2b 0, h2b 1]; ring
      have hlb := rvHc_indep_targets_lb S.dist S2 U2 Cond' hind_f
      -- Bound each k ∈ {0, 1} by Δ * L * log₂ q via the h - 1 untouched relays in D!
      have hper2 : ∀ k : Fin 2, Δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (S2 k) Cond' - rvHc S.dist (S2 k) (fun ω => (U2 k ω, Cond' ω)) := by
        intro k
        dsimp only [Δ]; unfold posPart; rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), zero_mul]
        refine max_le (by have := rvHc_conditioning_reduces S.dist (S2 k) (U2 k) Cond'; linarith) ?_
        -- Pick D_un of size h - 1 outside ({u₁, u₂} ∪ Qminus):
        -- For k = 0 (P_omit): D_un = toRem ((insert p_un s_un).erase r0_un) (size h - 1)
        -- For k = 1 (P_0): D_un = insert u_U (toRem (s_un.erase r0_un)) (size h - 1)
        let Pk : AdmissiblePattern U U₀ V V₀ := if k = 0 then P_omit else P_0
        let D_un : Finset (Fin U) := Pk.D \ insert u₁ (insert u₂ Qminus)
        have hDun_card : D_un.card = h - 1 := by
          by_cases hk0 : k = 0
          · have h1 : D_un = toRem ((insert p_un s_un).erase r0_un) := by
              ext u; simp only [D_un, Pk, hk0, ↓reduceIte, P_omit, toRem, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_union, Finset.mem_image, Finset.mem_erase, not_or]
              constructor
              · rintro ⟨hu1 | hQm | ⟨j, hj, rfl⟩, hne1, hne2, hnQm⟩
                · exact absurd hu1 hne1
                · exact absurd hQm hnQm
                · exact ⟨j, ⟨fun h => hne2 (h ▸ rfl), hj⟩, rfl⟩
              · rintro ⟨j, ⟨hjne, hj⟩, rfl⟩
                refine ⟨Or.inr (Or.inr ⟨j, hj, rfl⟩),
                  fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (h ▸ Finset.mem_insert_self _ _),
                  fun h => hjne (eRem.injective (Subtype.ext h)),
                  fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (Finset.mem_insert_of_mem h)⟩
            rw [h1, htoRem_card, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hr0_mem),
              Finset.card_insert_of_notMem hp_not, hs_card]; omega
          · have h1 : D_un = insert u_U (toRem (s_un.erase r0_un)) := by
              ext u; simp only [D_un, Pk, hk0, ↓reduceIte, P_0, Q, toRem, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase, not_or]
              constructor
              · rintro ⟨hu1 | (huU | hQm) | ⟨j, hj, rfl⟩, hne1, hne2, hnQm⟩
                · exact absurd hu1 hne1
                · left; exact huU
                · exact absurd hQm hnQm
                · right; exact ⟨j, ⟨fun h => hne2 (h ▸ rfl), hj⟩, rfl⟩
              · rintro (huU | ⟨j, ⟨hjne, hj⟩, rfl⟩)
                · rw [huU]; exact ⟨Or.inr (Or.inl (Or.inl rfl)), huU_ne1,
                    fun h => hu₂_notQ (h.symm ▸ Finset.mem_insert_self _ _), huU_notQm⟩
                · refine ⟨Or.inr (Or.inr ⟨j, hj, rfl⟩),
                    fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (h ▸ Finset.mem_insert_self _ _),
                    fun h => hjne (eRem.injective (Subtype.ext h)),
                    fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (Finset.mem_insert_of_mem h)⟩
            have huU_notS : u_U ∉ toRem (s_un.erase r0_un) := fun h => by
              rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact (Finset.mem_erase.mp (eRem j).2).1 hj
            rw [h1, Finset.card_insert_of_notMem huU_notS, htoRem_card,
              Finset.card_erase_of_mem hr0_mem, hs_card]; omega
        let V_nc : S.Ω → (∀ _ : D_un, S.Y2Type) := fun ω u => S.Y2_rv u.1 (C_u u.1) Pk.A_set ω
        have hdet : rvHc S.dist (S2 k) (fun ω => (V_nc ω, (U2 k ω, Cond' ω))) = 0 := by
          have hdec := hval.dec Pk
          have hS2_eq : S2 k = S.sumSet Pk.A_set := by by_cases hk0 : k = 0 <;> simp [S2, Pk, hk0]
          rw [hS2_eq]
          let φ : (∀ _ : D_un, S.Y2Type) × (S.Y2Type ×
              ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
                ((∀ _ : T', Fin S.L → S.Fq) × (∀ i : T', S.ZType i.1)))) →
              ((∀ _ : Pk.B, S.Y1Type) × (∀ _ : Pk.D, S.Y2Type)) := fun t =>
            (fun ⟨u, hu⟩ =>
              if hEq : Pk.A_u u = A_r1' u then t.2.2.1 u
              else S.g1 u (C_u u) (fun v =>
                have hvT' : (u, v.1) ∈ T' := by
                  -- Only u = u₂ can have Pk.A_u u ≠ A_r1' u (since for u ∈ Qminus both have insert j_u, for u = u_U both have C_u for P_0, and u_U ∉ P_omit.B)!
                  have hu2 : u = u₂ := by
                    by_contra hne2
                    apply hEq
                    by_cases hk0 : k = 0
                    · have hu_neU : u ≠ u_U := fun h => by
                        subst h
                        simp only [Pk, hk0, ↓reduceIte, P_omit, Finset.mem_insert, Finset.mem_union, toRem, Finset.mem_image] at hu
                        rcases hu with h1 | h2 | ⟨j, _, hj⟩
                        · exact huU_ne1 h1
                        · exact huU_notQm h2
                        · exact (Finset.mem_erase.mp (eRem j).2).1 hj
                      simp only [Pk, hk0, ↓reduceIte, P_omit, A_r1, A_r1', Q, Finset.mem_insert, hu_neU, false_or, hne2]
                    · simp only [Pk, hk0, ↓reduceIte, P_0, A_r1_0, A_r1', hne2, false_or]
                  subst hu2; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)
                S.f1 (u, v.1) (t.2.2.2.2.1 ⟨(u, v.1), hvT'⟩) (t.2.2.2.2.2 ⟨(u, v.1), hvT'⟩)),
             fun ⟨u, hu⟩ =>
              if hu1 : u = u₁ then t.2.1
              else if hu2 : u = u₂ ∨ u ∈ Qminus then
                S.g2 u (C_u u) Pk.A_set (fun v =>
                  have hvT' : (u, v.1) ∈ T' := by
                    rcases hu2 with rfl | huQm
                    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_biUnion.mpr ⟨u, huQm, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩))
                  S.f2 (u, v.1) (t.2.2.2.2.1 ⟨(u, v.1), hvT'⟩) (t.2.2.2.2.2 ⟨(u, v.1), hvT'⟩) Pk.A_set)
              else t.1 ⟨u, Finset.mem_sdiff.mpr ⟨hu, by rw [Finset.mem_insert, Finset.mem_insert]; tauto⟩⟩)
          have hle := rvHc_cond_comp_le S.dist (S.sumSet Pk.A_set) (fun ω => (V_nc ω, (U2 k ω, Cond' ω))) φ
          have hfn : (fun ω => φ (V_nc ω, (U2 k ω, Cond' ω))) = (fun ω => (S.Y1_B Pk ω, S.Y2_D Pk ω)) := by
            funext ω; refine Prod.ext (funext fun ⟨u, hu⟩ => ?_) (funext fun ⟨u, hu⟩ => ?_)
            · simp only [φ, Scheme.Y1_B, Cond', Y']
              by_cases hEq : Pk.A_u u = A_r1' u
              · simp only [hEq, ↓reduceDIte]
              · simp only [hEq, ↓reduceDIte]
                have hu2 : u = u₂ := by
                  by_contra hne2; apply hEq
                  by_cases hk0 : k = 0
                  · have hu_neU : u ≠ u_U := fun h => by
                      rw [h] at hu
                      simp only [Pk, hk0, ↓reduceIte, P_omit, Finset.mem_insert, Finset.mem_union, toRem, Finset.mem_image] at hu
                      rcases hu with h1 | h2 | ⟨j, _, hj⟩
                      · exact huU_ne1 h1
                      · exact huU_notQm h2
                      · exact (Finset.mem_erase.mp (eRem j).2).1 hj
                    simp only [Pk, hk0, ↓reduceIte, P_omit, A_r1, A_r1', Q, Finset.mem_insert, hu_neU, false_or, hne2]
                  · simp only [Pk, hk0, ↓reduceIte, P_0, A_r1_0, A_r1', hne2, false_or]
                subst hu2
                by_cases hk0 : k = 0
                · simp only [Pk, hk0, ↓reduceIte, P_omit, A_r1, hu₂_notQ, ↓reduceIte]; rfl
                · have hnotQm : u₂ ∉ Qminus := fun h => hu₂_notQ (Finset.mem_insert_of_mem h)
                  simp only [Pk, hk0, ↓reduceIte, P_0, A_r1_0, hnotQm, ↓reduceIte]; rfl
            · have hPkC : Pk.C_u = C_u := by by_cases hk0 : k = 0 <;> simp [Pk, hk0, P_omit, P_0]
              simp only [φ, Scheme.Y2_D, V_nc, U2, U_omit, U_0, Cond', hPkC]
              by_cases hu1 : u = u₁
              · subst hu1; by_cases hk0 : k = 0 <;> simp [Pk, hk0, P_omit, P_0]
              · by_cases hu2 : u = u₂ ∨ u ∈ Qminus
                · simp only [hu1, hu2, ↓reduceDIte, ↓reduceIte]; rfl
                · simp only [hu1, hu2, ↓reduceDIte, ↓reduceIte]
          rw [hfn] at hle
          linarith [rvHc_nonneg S.dist (S.sumSet Pk.A_set) (fun ω => (V_nc ω, (U2 k ω, Cond' ω)))]
        have hc1 := rvHc_chain_rule S.dist V_nc (S2 k) (fun ω => (U2 k ω, Cond' ω))
        have hc2 := rvHc_chain_rule S.dist (S2 k) V_nc (fun ω => (U2 k ω, Cond' ω))
        have hsw := rvHc_equiv_left S.dist (fun ω => (V_nc ω, S2 k ω)) (Equiv.prodComm _ _) (fun ω => (U2 k ω, Cond' ω))
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        have hnn := rvHc_nonneg S.dist V_nc (fun ω => (S2 k ω, (U2 k ω, Cond' ω)))
        have hsub := rvHc_restrict_subadd S.dist (fun u => S.Y2_rv u (C_u u) Pk.A_set) D_un (fun ω => (U2 k ω, Cond' ω))
        have heqV : rvHc S.dist V_nc (fun ω => (U2 k ω, Cond' ω)) =
            rvHc S.dist (restrictRV (fun u => S.Y2_rv u (C_u u) Pk.A_set) D_un) (fun ω => (U2 k ω, Cond' ω)) := rfl
        have hV_ub : ∑ u ∈ D_un, rvHc S.dist (S.Y2_rv u (C_u u) Pk.A_set) (fun ω => (U2 k ω, Cond' ω)) ≤
            ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
          calc _ ≤ ∑ _u ∈ D_un, yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
                Finset.sum_le_sum fun u _ => lem_Y2_ub_yEff S u (C_u u) (hCu u) Pk.A_set _
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hDun_card, mul_assoc]
        have hSA_eq : rvHc S.dist (S2 k) Cond' = (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
          fin_cases k <;> exact hind2.1 _
        linarith
      have hsum2 : 2 * Δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          ∑ k : Fin 2, (rvHc S.dist (S2 k) Cond' - rvHc S.dist (S2 k) (fun ω => (U2 k ω, Cond' ω))) := by
        rw [Fin.sum_univ_two]; linarith [hper2 0, hper2 1]
      -- Identify restrictRV U2 univ with (U_omit, U_0)
      let eU2 : (∀ _ : (Finset.univ : Finset (Fin 2)), S.Y2Type) ≃ (S.Y2Type × S.Y2Type) :=
        { toFun := fun f => (f ⟨0, Finset.mem_univ _⟩, f ⟨1, Finset.mem_univ _⟩)
          invFun := fun p ⟨k, _⟩ => if k = 0 then p.1 else p.2
          left_inv := fun f => by funext ⟨k, _⟩; fin_cases k <;> rfl
          right_inv := fun _ => rfl }
      have heU := rvHc_equiv_left S.dist (restrictRV U2 Finset.univ) eU2 Cond'
      have hfnU : (fun ω => eU2 (restrictRV U2 Finset.univ ω)) = (fun ω => (U_omit ω, U_0 ω)) := rfl
      rw [hfnU] at heU
      linarith
    -- Add H(Y1_u1 | W_{C1'}, K_{T'}) ≥ L * log₂ q and drop conditioning from T' to T₀!
    have hY1_lb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
        rvHc S.dist Y1_u1 (fun ω => (S.W_sub C1' ω, S.K_T T' ω)) := by
      -- Same relay-u1 privacy + local-sum injectivity as in UnimodularXY!
      let P0 : AdmissiblePattern U U₀ V V₀ :=
        { A_u := C_u, hA := fun u => by rw [hCu u]
          B := Finset.univ, hB := by simp; omega
          C_u := C_u, hC_sub := fun _ _ => Finset.Subset.refl _, hC_card := fun u _ => by rw [hCu u]
          D := Finset.univ, hD_sub := Finset.Subset.refl _, hD_card := by simp; omega }
      have hrel := hval.rel_priv P0 u₁ T' (by omega)
      let φY1 : ((Fin V → S.X1Type) ×
          (∀ _ : (Finset.univ.filter fun v : Fin V => (u₁, v) ∈ P0.A_set), S.X2Type)) → S.Y1Type :=
        fun t => S.g1 u₁ (C_u u₁) (fun v => t.1 v.1)
      have hdp := rvIc_zero_of_comp_right S.dist S.W_all
        (fun ω => (S.X1_cluster u₁ ω, S.X2_cluster u₁ P0.A_set ω)) φY1 (S.K_T T') hrel
      have hfn : (fun ω => φY1 (S.X1_cluster u₁ ω, S.X2_cluster u₁ P0.A_set ω)) = Y1_u1 := rfl
      rw [hfn, rvIc_symm] at hdp
      have heq := rvHc_eq_of_rvIc_zero S.dist Y1_u1 S.W_all (S.K_T T') hdp
      have hle1 : rvHc S.dist Y1_u1 (fun ω => (S.W_all ω, S.K_T T' ω)) ≤
          rvHc S.dist Y1_u1 (fun ω => (S.W_sub C1' ω, S.K_T T' ω)) :=
        rvHc_cond_comp_le S.dist Y1_u1 (fun ω => (S.W_all ω, S.K_T T' ω))
          (fun t => (fun i : C1' => t.1 i.1, t.2))
      have hle2 : rvHc S.dist Y1_u1 (fun ω => (S.W_sub T' ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist Y1_u1 (S.K_T T') :=
        rvHc_cond_comp_le S.dist Y1_u1 (fun ω => (S.W_sub T' ω, S.ZSigma_rv ω))
          (fun t => (t.1, fun i : T' => S.keyAssign i.1 t.2))
      have hinj := S.lem_round1_local_sum_inj hadm hval u₁ (C_u u₁) (by rw [hCu u₁])
      have hC1'_ne : C1'.Nonempty := by
        have hlt : R₁.card < (C_u u₁).card := by rw [hR₁_card, hCu u₁]; omega
        obtain ⟨v, hvC, hvR⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨(u₁, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, hvC, rfl⟩, ?_⟩⟩
        rw [Finset.mem_union]; rintro (h1 | h2)
        · rcases Finset.mem_image.mp h1 with ⟨v', hv', heq⟩; exact hvR ((Prod.mk.inj heq).2 ▸ hv')
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, huQ, hu2⟩
          rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩; exact hu₁Qm ((Prod.mk.inj heq).1 ▸ huQ)
      obtain ⟨i₀, hi₀⟩ := hC1'_ne
      let Cu_set := (C_u u₁).image (fun v => (u₁, v))
      have hi₀C : i₀ ∈ Cu_set := (Finset.mem_sdiff.mp hi₀).1
      have hi₀T' : i₀ ∉ T' := by
        rw [Finset.mem_union]; rintro (h1 | h2)
        · exact (Finset.mem_sdiff.mp hi₀).2 h1
        · rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
          rcases Finset.mem_image.mp hi₀C with ⟨_, _, heq1⟩
          exact hu₂_ne1 ((Prod.mk.inj (heq2.trans heq1.symm)).1)
      have h1 := S.rvHc_W_sub_given_W_ZSigma {i₀} (T' ∪ Cu_set.erase i₀)
      have hs : ({i₀} : Finset (User U V)) \ (T' ∪ Cu_set.erase i₀) = {i₀} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
        exact ⟨fun h => h.1, fun hx => ⟨hx, by subst hx; rintro (h | ⟨h, _⟩); exact hi₀T' h; exact h rfl⟩⟩
      rw [hs, Finset.card_singleton, Nat.cast_one, one_mul] at h1
      have hle_c : rvHc S.dist (S.sumSet Cu_set)
          (fun ω => (S.W_sub (T' ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (S.sumSet Cu_set) (fun ω => (S.W_sub T' ω, S.ZSigma_rv ω)) :=
        rvHc_cond_comp_le S.dist (S.sumSet Cu_set)
          (fun ω => (S.W_sub (T' ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
          (fun t => (fun i : T' => t.1 ⟨i.1, Finset.mem_union_left _ i.2⟩, t.2))
      have hdet_S : rvHc S.dist (S.W_sub {i₀})
          (fun ω => (S.sumSet Cu_set ω, (S.W_sub (T' ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))) = 0 := by
        let φ' : (Fin S.L → S.Fq) × ((∀ _ : (T' ∪ Cu_set.erase i₀ : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType) →
            (∀ _ : ({i₀} : Finset (User U V)), Fin S.L → S.Fq) := fun t _ l =>
          t.1 l - ∑ j ∈ (Cu_set.erase i₀).attach, t.2.1 ⟨j.1, Finset.mem_union_right _ j.2⟩ l
        refine rvHc_eq_zero_of_det S.dist _ _ φ' fun ω => ?_
        funext ⟨x, hx⟩ l
        simp only [φ', Scheme.sumSet, Scheme.W_sub]
        rw [Finset.mem_singleton.mp hx, Finset.sum_attach (Cu_set.erase i₀) (fun j => ω.1 j l),
          ← Finset.add_sum_erase Cu_set (fun j => ω.1 j l) hi₀C]; ring
      have hc1 := rvHc_chain_rule S.dist (S.sumSet Cu_set) (S.W_sub {i₀})
        (fun ω => (S.W_sub (T' ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
      have hc2 := rvHc_chain_rule S.dist (S.W_sub {i₀}) (S.sumSet Cu_set)
        (fun ω => (S.W_sub (T' ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (S.sumSet Cu_set ω, S.W_sub {i₀} ω))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub (T' ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist (S.sumSet Cu_set)
        (fun ω => (S.W_sub {i₀} ω, (S.W_sub (T' ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω)))
      have hdetS : rvHc S.dist (S.sumSet Cu_set) (fun ω => (Y1_u1 ω, (S.W_sub T' ω, S.ZSigma_rv ω))) = 0 := by
        let p3 : S.Y1Type × ((∀ _ : T', Fin S.L → S.Fq) × S.ZSigmaType) → (S.ZSigmaType × S.Y1Type) :=
          fun t => (t.2.2, t.1)
        have hle := rvHc_cond_comp_le S.dist (S.sumSet Cu_set)
          (fun ω => (Y1_u1 ω, (S.W_sub T' ω, S.ZSigma_rv ω))) p3
        have hfn3 : (fun ω => p3 (Y1_u1 ω, (S.W_sub T' ω, S.ZSigma_rv ω))) =
            (fun ω => (S.ZSigma_rv ω, S.Y1_rv u₁ (C_u u₁) ω)) := rfl
        rw [hfn3] at hle
        linarith [rvHc_nonneg S.dist (S.sumSet Cu_set) (fun ω => (Y1_u1 ω, (S.W_sub T' ω, S.ZSigma_rv ω)))]
      have hc3 := rvHc_chain_rule S.dist Y1_u1 (S.sumSet Cu_set) (fun ω => (S.W_sub T' ω, S.ZSigma_rv ω))
      have hc4 := rvHc_chain_rule S.dist (S.sumSet Cu_set) Y1_u1 (fun ω => (S.W_sub T' ω, S.ZSigma_rv ω))
      have hsw2 := rvHc_equiv_left S.dist (fun ω => (Y1_u1 ω, S.sumSet Cu_set ω))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub T' ω, S.ZSigma_rv ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw2
      have hnn2 := rvHc_nonneg S.dist Y1_u1 (fun ω => (S.sumSet Cu_set ω, (S.W_sub T' ω, S.ZSigma_rv ω)))
      linarith
    -- Chain rule + drop Y' to Y1_u1 and T' to T₀!
    have hcr := rvHc_chain_rule S.dist Y1_u1 (fun ω => (U_omit ω, U_0 ω)) (fun ω => (S.W_sub C1' ω, S.K_T T' ω))
    have hY'_le : rvHc S.dist (fun ω => (U_omit ω, U_0 ω)) Cond' ≤
        rvHc S.dist (fun ω => (U_omit ω, U_0 ω)) (fun ω => (Y1_u1 ω, (S.W_sub C1' ω, S.K_T T' ω))) := by
      let pY : ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
          ((∀ _ : T', Fin S.L → S.Fq) × (∀ i : T', S.ZType i.1))) →
          (S.Y1Type × ((∀ _ : C1', Fin S.L → S.Fq) ×
            ((∀ _ : T', Fin S.L → S.Fq) × (∀ i : T', S.ZType i.1)))) :=
        fun t => (t.1 u₁, t.2)
      have h := rvHc_cond_comp_le S.dist (fun ω => (U_omit ω, U_0 ω)) Cond' pY
      have hfn : (fun ω => pY (Cond' ω)) = (fun ω => (Y1_u1 ω, (S.W_sub C1' ω, S.K_T T' ω))) := by
        funext ω; refine Prod.ext ?_ rfl
        have : ¬ (u₁ = u₂ ∨ u₁ ∈ Qminus) := by rintro (h1 | h2); exact hu₂_ne1 h1.symm; exact hu₁Qm h2
        simp [pY, Cond', Y', A_r1', this, Y1_u1]
      rw [hfn] at h; exact h
    have hT0_le : rvHc S.dist (fun ω => (Y1_u1 ω, U_omit ω, U_0 ω)) (fun ω => (S.W_sub C1' ω, S.K_T T' ω)) ≤
        rvHc S.dist (fun ω => (Y1_u1 ω, U_omit ω, U_0 ω)) (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω)) := by
      let pT0 : ((∀ _ : C1', Fin S.L → S.Fq) × ((∀ _ : T', Fin S.L → S.Fq) × (∀ i : T', S.ZType i.1))) →
          ((∀ _ : C1', Fin S.L → S.Fq) × ((∀ _ : T₀, Fin S.L → S.Fq) × (∀ i : T₀, S.ZType i.1))) :=
        fun t => (t.1, (fun i : T₀ => t.2.1 ⟨i.1, Finset.mem_union_left _ i.2⟩,
                         fun i : T₀ => t.2.2 ⟨i.1, Finset.mem_union_left _ i.2⟩))
      have h := rvHc_cond_comp_le S.dist (fun ω => (Y1_u1 ω, U_omit ω, U_0 ω)) (fun ω => (S.W_sub C1' ω, S.K_T T' ω)) pT0
      have hfn : (fun ω => pT0 (S.W_sub C1' ω, S.K_T T' ω)) = (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω)) := rfl
      rwa [hfn] at h
    linarith
  -- PHASE B (using T_set = T₀ ∪ C_{u_U}):
  -- H(U_Bvec | Y1_u1, U_omit, U_0, W_{C1'}, K_{T₀}) ≥ ((U - 2) * Δ - eps)_+ * L * log₂ q!
  have hPhaseB : posPart (((U - 2 : ℕ) : ℝ) * Δ - eps) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist U_Bvec (fun ω => ((Y1_u1 ω, U_omit ω, U_0 ω), (S.W_sub C1' ω, S.K_T T₀ ω))) := by
    unfold posPart; rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), zero_mul]
    refine max_le (rvHc_nonneg _ _ _) ?_
    let E0 := fun ω => (S.Y1_all P_omit ω, S.W_sub C1' ω, S.K_T T_set ω, S.sumSet P_omit.A_set ω, U_omit ω)
    -- Step B1: Drop conditioning from (E0, U_0) to ((Y1_u1, U_omit, U_0), W_{C1'}, K_{T₀}):
    have hdrop1 : rvHc S.dist U_Bvec (fun ω => (U_0 ω, E0 ω)) ≤
        rvHc S.dist U_Bvec (fun ω => ((Y1_u1 ω, U_omit ω, U_0 ω), (S.W_sub C1' ω, S.K_T T₀ ω))) := by
      let proj : (S.Y2Type × ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
          ((∀ _ : T_set, Fin S.L → S.Fq) × (∀ i : T_set, S.ZType i.1)) × (Fin S.L → S.Fq) × S.Y2Type)) →
          ((S.Y1Type × S.Y2Type × S.Y2Type) × ((∀ _ : C1', Fin S.L → S.Fq) ×
            ((∀ _ : T₀, Fin S.L → S.Fq) × (∀ i : T₀, S.ZType i.1)))) :=
        fun t => ((t.2.1 u₁, t.2.2.2.2.2, t.1),
          (t.2.2.1, (fun i => t.2.2.2.1.1 ⟨i.1, Finset.mem_union_left _ i.2⟩,
                     fun i => t.2.2.2.1.2 ⟨i.1, Finset.mem_union_left _ i.2⟩)))
      have h := rvHc_cond_comp_le S.dist U_Bvec (fun ω => (U_0 ω, E0 ω)) proj
      have hfn : (fun ω => proj (U_0 ω, E0 ω)) =
          (fun ω => ((Y1_u1 ω, U_omit ω, U_0 ω), (S.W_sub C1' ω, S.K_T T₀ ω))) := by
        funext ω; refine Prod.ext (Prod.ext ?_ rfl) rfl
        simp [proj, E0, Scheme.Y1_all, P_omit, A_r1, hu₁Q, Y1_u1]
      rw [hfn] at h; exact h
    -- Step B2: H(U_Bvec | U_0, E0) ≥ H(U_Bvec | E0) - H(U_0 | E0), and H(U_0 | E0) ≤ eps * L * log₂ q by lem_det!
    have hcr_U0 : rvHc S.dist U_Bvec E0 - rvHc S.dist U_0 E0 ≤ rvHc S.dist U_Bvec (fun ω => (U_0 ω, E0 ω)) := by
      have hc1 := rvHc_chain_rule S.dist U_0 U_Bvec E0
      have hc2 := rvHc_chain_rule S.dist U_Bvec U_0 E0
      have hsw := rvHc_equiv_left S.dist (fun ω => (U_0 ω, U_Bvec ω)) (Equiv.prodComm _ _) E0
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist U_0 (fun ω => (U_Bvec ω, E0 ω))
      linarith
    have hU0_ub : rvHc S.dist U_0 E0 ≤ eps * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      have hP0_Dcard : P_0.D.card = U₀ := by
        have hd : Disjoint Q (toRem s_un) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
          rcases Finset.mem_insert.mp h1 with hU | hQm
          · exact (Finset.mem_erase.mp (eRem j).2).1 hU
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (Finset.mem_insert_of_mem hQm)
        have hu1n : u₁ ∉ Q ∪ toRem s_un := by
          rw [Finset.mem_union]; rintro (h1 | h2)
          · exact hu₁Q h1
          · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 (hj ▸ Finset.mem_insert_self _ _)
        dsimp [P_0]
        rw [Finset.card_insert_of_notMem hu1n, Finset.card_union_of_disjoint hd, hQ_card, htoRem_card, hs_card]
        dsimp [a, h] at *; unfold hParam at *; omega
      have hdet0 := lem_det S hadm hval P_0 hP0_Dcard (fun u _ => hCu u) u₁
        (Finset.mem_insert_self _ _) Q (fun u hu => Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
        hQ_card hu₁Q R₁ hR₁_sub hR₁_card
      let T_set_rhs := R₁.image (fun v => (u₁, v)) ∪ Q.biUnion (fun u => (C_u u).image (fun v => (u, v)))
      have hTset_sub : T_set_rhs ⊆ T_set := fun i hi => by
        simp only [T_set, T₀, Q, T_set_rhs, Finset.biUnion_insert, Finset.mem_union] at hi ⊢; tauto
      -- And (Y1_all P_0, S_{A_0}, K_{T_set_rhs}) is deterministic given E0!
      have hle_det : rvHc S.dist U_0 E0 ≤
          rvHc S.dist U_0 (fun ω => (S.Y1_all P_0 ω, S.sumSet P_0.A_set ω, S.K_T T_set_rhs ω)) := by
        let proj0 : ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
            ((∀ _ : T_set, Fin S.L → S.Fq) × (∀ i : T_set, S.ZType i.1)) × (Fin S.L → S.Fq) × S.Y2Type) →
            ((Fin U → S.Y1Type) × (Fin S.L → S.Fq) ×
              ((∀ _ : T_set_rhs, Fin S.L → S.Fq) × (∀ i : T_set_rhs, S.ZType i.1))) := fun t =>
          (fun u => if hu : u = u_U then
             S.g1 u (C_u u) (fun v =>
               have hvT : (u, v.1) ∈ T_set := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, hu ▸ v.2, Prod.ext hu.symm rfl⟩)
               S.f1 (u, v.1) (t.2.2.1.1 ⟨(u, v.1), hvT⟩) (t.2.2.1.2 ⟨(u, v.1), hvT⟩))
           else t.1 u,
           fun l => t.2.2.2.1 l + ∑ v ∈ (C_u u_U).attach,
             t.2.2.1.1 ⟨(u_U, v.1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)⟩ l,
           (fun i => t.2.2.1.1 ⟨i.1, hTset_sub i.2⟩, fun i => t.2.2.1.2 ⟨i.1, hTset_sub i.2⟩))
        have h := rvHc_cond_comp_le S.dist U_0 E0 proj0
        have hfn : (fun ω => proj0 (E0 ω)) = (fun ω => (S.Y1_all P_0 ω, S.sumSet P_0.A_set ω, S.K_T T_set_rhs ω)) := by
          funext ω; refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun l => ?_) rfl)
          · simp only [proj0, E0, Scheme.Y1_all, P_0, P_omit, A_r1_0, A_r1, Q, Finset.mem_insert]
            by_cases hu : u = u_U
            · subst hu; simp only [↓reduceDIte, huU_notQm, ↓reduceIte]; rfl
            · simp only [hu, ↓reduceDIte, false_or]
          · simp only [proj0, E0, Scheme.sumSet, Scheme.K_T]
            have hatt : ∑ v ∈ (C_u u_U).attach, ω.1 (u_U, v.1) l =
                ∑ i ∈ (C_u u_U).image (fun v => (u_U, v)), ω.1 i l := by
              rw [Finset.sum_attach (C_u u_U) (fun v => ω.1 (u_U, v) l),
                Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
            have hP0_eq : P_0.A_set = P_omit.A_set ∪ (C_u u_U).image (fun v => (u_U, v)) := by
              ext ⟨u, v⟩
              simp only [AdmissiblePattern.A_set, P_0, P_omit, A_r1_0, A_r1, Q, toRem, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl | huB, hv⟩
                · right; rw [ite_eq_right huU_notQm] at hv; exact ⟨v, hv, rfl, rfl⟩
                · left; refine ⟨huB, ?_⟩
                  have hu_neU : u ≠ u_U := fun h => by
                    rw [h] at huB; rcases huB with h1 | h2 | ⟨j, _, hj⟩
                    · exact huU_ne1 h1
                    · exact huU_notQm h2
                    · exact (Finset.mem_erase.mp (eRem j).2).1 hj
                  by_cases huQm : u ∈ Qminus <;> simp [huQm, hu_neU] at hv ⊢ <;> exact hv
              · rintro (⟨huB, hv⟩ | ⟨v', hv', rfl, rfl⟩)
                · refine ⟨Or.inr huB, ?_⟩
                  have hu_neU : u ≠ u_U := fun h => by
                    rw [h] at huB; rcases huB with h1 | h2 | ⟨j, _, hj⟩
                    · exact huU_ne1 h1
                    · exact huU_notQm h2
                    · exact (Finset.mem_erase.mp (eRem j).2).1 hj
                  by_cases huQm : u ∈ Qminus <;> simp [huQm, hu_neU] at hv ⊢ <;> exact hv
                · exact ⟨Or.inl rfl, by rw [ite_eq_right huU_notQm]; exact hv'⟩
            have hP0_disj : Disjoint P_omit.A_set ((C_u u_U).image (fun v => (u_U, v))) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
              simp only [AdmissiblePattern.A_set, P_omit, toRem, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h1
              rcases h1.1 with h1' | h2' | ⟨j, _, hj⟩
              · exact huU_ne1 h1'
              · exact huU_notQm h2'
              · exact (Finset.mem_erase.mp (eRem j).2).1 hj
            rw [hatt, hP0_eq, Finset.sum_union hP0_disj]
        rw [hfn] at h; exact h
      exact hle_det.trans hdet0
    -- Step B3: H(U_Bvec | E0) ≥ (U - 2) * Δ * L * log₂ q!
    -- Delayed-packet server privacy for (P_omit, T_set): I(W_all; (Y1_all P_omit, U_omit) | S_{A_omit}, K_{T_set}) = 0!
    -- And switchingMatrix (incidence (unimodRows s_un p_un)) r0_un ... has unit determinant over S.Fq!
    have hUB_lb : ((U - 2 : ℕ) : ℝ) * Δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist U_Bvec E0 := by
      have hsrv := hval.srv_priv P_omit T_set (by omega)
      -- Data processing: (Y1_all P_omit, U_omit) is a function of (Y1_all P_omit, Y2_B P_omit)
      let φ_s : ((Fin U → S.Y1Type) × (∀ _ : P_omit.B, S.Y2Type)) → ((Fin U → S.Y1Type) × S.Y2Type) :=
        fun t => (t.1, t.2 ⟨u₁, Finset.mem_insert_self _ _⟩)
      have hdp := rvIc_zero_of_comp_right S.dist S.W_all
        (fun ω => (S.Y1_all P_omit ω, S.Y2_B P_omit ω)) φ_s
        (fun ω => (S.sumSet P_omit.A_set ω, S.K_T T_set ω)) hsrv
      -- Build the (U - 1) × (U - 1) switching matrix M_sw over S.Fq!
      let w_vec : Fin a → S.Fq := fun q => if (eQ q).1 ∈ Qminus then 1 else 0
      let M_sw : Matrix (Fin n ⊕ Fin a) (Fin n ⊕ Fin a) S.Fq :=
        switchingMatrix (incidence (R := S.Fq) (unimodRows s_un p_un)) r0_un (fun j q => if j = p_un then w_vec q else 0)
      have hM11 : ∀ i j, M_sw (Sum.inl i) (Sum.inl j) = if j ∈ unimodRows s_un p_un i then 1 else 0 :=
        fun _ _ => rfl
      have hM12 : ∀ i q, M_sw (Sum.inl i) (Sum.inr q) = if i = p_un then w_vec q else 0 :=
        fun _ _ => rfl
      have hM21 : ∀ q j, M_sw (Sum.inr q) (Sum.inl j) = if j ∈ unimodRows s_un p_un r0_un then 1 else 0 :=
        fun _ _ => rfl
      have hM22 : ∀ q₁ q₂, M_sw (Sum.inr q₁) (Sum.inr q₂) = if q₁ = q₂ then 1 else 0 :=
        fun _ _ => rfl
      have hM_unit : IsUnit M_sw.det :=
        switchingMatrix_isUnit_det (unimodBack_mul_incidence (R := S.Fq) s_un hp_not) r0_un _
          (fun q => by simp [show r0_un ≠ p_un from fun h => hp_not (h ▸ hr0_mem)])
      -- Disjoint noncolluder blocks B_sw : ι_all → Finset (User U V)
      let B_sw : ι_all → Finset (User U V) := fun idx =>
        match idx with
        | Sum.inl j => (C_u (eRem j).1).image (fun v => ((eRem j).1, v))
        | Sum.inr q => {((eQ q).1, j_u (eQ q).1)}
      -- Using M_sw invertibility + hdp (server privacy for P_omit), prove:
      -- H((S_{P_all (eB k)}) | E0) = (U - 2) * L * log₂ q, and each coordinate = L * log₂ q!
      -- Wait: condition on (W_{C1'}, K_{T_set}, S_{A_omit}) first (dropping (Y1_all P_omit, U_omit) by hdp!),
      -- and observe H((S_{P_all idx})_{idx : ι_all} | W_{C1'}, K_{T_set}) = (U - 1) * L * log₂ q by M_sw invertibility,
      -- so conditioning on S_{A_omit} (= coordinate Sum.inl p_un) leaves (U - 2) * L * log₂ q!!
      let SA_B : S.Ω → (Fin (U - 2) → Fin S.L → S.Fq) := fun ω k => S.sumSet (P_all (eB k).1).A_set ω
      have hSA_B_ent : (∀ k : Fin (U - 2), rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) E0 =
          (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ∧
          rvHc S.dist SA_B E0 = ((U - 2 : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        -- Drop (Y1_all P_omit, U_omit) from E0 using hdp!
        have hdropYU : rvHc S.dist SA_B E0 =
            rvHc S.dist SA_B (fun ω => (S.W_sub C1' ω, S.sumSet P_omit.A_set ω, S.K_T T_set ω)) := by
          have hI0 := rvIc_zero_of_comp_left S.dist S.W_all
            (fun w => ((fun k l => ∑ i ∈ (P_all (eB k).1).A_set, w i l), fun i : C1' => w i.1))
            (fun ω => (S.Y1_all P_omit ω, U_omit ω))
            (fun ω => (S.sumSet P_omit.A_set ω, S.K_T T_set ω)) hdp
          have hcr := rvIc_chain_rule S.dist (fun ω => (S.Y1_all P_omit ω, U_omit ω)) (S.W_sub C1') SA_B
            (fun ω => (S.sumSet P_omit.A_set ω, S.K_T T_set ω))
          have hsw : rvIc S.dist (fun ω => (S.Y1_all P_omit ω, U_omit ω)) (fun ω => (S.W_sub C1' ω, SA_B ω))
              (fun ω => (S.sumSet P_omit.A_set ω, S.K_T T_set ω)) = 0 := by
            rw [rvIc_symm]
            have hI0' : rvIc S.dist (fun ω => (SA_B ω, S.W_sub C1' ω))
                (fun ω => (S.Y1_all P_omit ω, U_omit ω)) (fun ω => (S.sumSet P_omit.A_set ω, S.K_T T_set ω)) = 0 := hI0
            rw [← hI0', rvIc_eq_sub, rvIc_eq_sub]
            have e1 := rvHc_equiv_left S.dist (fun ω => (S.W_sub C1' ω, SA_B ω)) (Equiv.prodComm _ _)
              (fun ω => (S.sumSet P_omit.A_set ω, S.K_T T_set ω))
            have e2 := rvHc_equiv_left S.dist (fun ω => (S.W_sub C1' ω, SA_B ω)) (Equiv.prodComm _ _)
              (fun ω => ((S.Y1_all P_omit ω, U_omit ω), (S.sumSet P_omit.A_set ω, S.K_T T_set ω)))
            dsimp only [Equiv.prodComm_apply, Prod.swap] at e1 e2; linarith
          have hI_SA : rvIc S.dist SA_B (fun ω => (S.Y1_all P_omit ω, U_omit ω))
              (fun ω => (S.W_sub C1' ω, (S.sumSet P_omit.A_set ω, S.K_T T_set ω))) = 0 := by
            rw [rvIc_symm]
            have h1 := rvIc_nonneg S.dist (fun ω => (S.Y1_all P_omit ω, U_omit ω)) (S.W_sub C1')
              (fun ω => (S.sumSet P_omit.A_set ω, S.K_T T_set ω))
            have h2 := rvIc_nonneg S.dist (fun ω => (S.Y1_all P_omit ω, U_omit ω)) SA_B
              (fun ω => (S.W_sub C1' ω, (S.sumSet P_omit.A_set ω, S.K_T T_set ω)))
            rw [hsw] at hcr; linarith
          have heq := rvHc_eq_of_rvIc_zero S.dist SA_B (fun ω => (S.Y1_all P_omit ω, U_omit ω))
            (fun ω => (S.W_sub C1' ω, (S.sumSet P_omit.A_set ω, S.K_T T_set ω))) hI_SA
          -- Equivalence of conditioning tuples with E0
          let eE : (((Fin U → S.Y1Type) × S.Y2Type) × ((∀ _ : C1', Fin S.L → S.Fq) ×
              ((Fin S.L → S.Fq) × ((∀ _ : T_set, Fin S.L → S.Fq) × (∀ i : T_set, S.ZType i.1))))) ≃
              ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
                ((∀ _ : T_set, Fin S.L → S.Fq) × (∀ i : T_set, S.ZType i.1)) × (Fin S.L → S.Fq) × S.Y2Type) :=
            { toFun := fun t => (t.1.1, t.2.1, t.2.2.2, t.2.2.1, t.1.2)
              invFun := fun t => ((t.1, t.2.2.2.2), (t.2.1, (t.2.2.2.1, t.2.2.1)))
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have hE := rvHc_cond_equiv S.dist SA_B
            (fun ω => ((S.Y1_all P_omit ω, U_omit ω), (S.W_sub C1' ω, (S.sumSet P_omit.A_set ω, S.K_T T_set ω)))) eE
          have hfnE : (fun ω => eE ((S.Y1_all P_omit ω, U_omit ω), (S.W_sub C1' ω, (S.sumSet P_omit.A_set ω, S.K_T T_set ω)))) = E0 := rfl
          rw [hfnE] at hE; linarith
        -- Compute H((S_{P_all idx})_{idx} | W_{C1'}, K_{T_set}) = (U - 1) * L * log₂ q via rvHc_sum_blocks_indep with Y = const ()!
        have hpriv0 : rvIc S.dist (S.W_sub (Finset.univ \ T_set)) (fun _ : S.Ω => ()) (S.K_T T_set) = 0 := by
          rw [rvIc_symm, rvIc_eq_sub]
          have h1 : rvHc S.dist (fun _ : S.Ω => ()) (S.K_T T_set) = 0 := rvHc_eq_zero_of_det S.dist _ _ (fun _ => ()) (fun _ => rfl)
          have h2 : rvHc S.dist (fun _ : S.Ω => ()) (fun ω => (S.W_sub (Finset.univ \ T_set) ω, S.K_T T_set ω)) = 0 :=
            rvHc_eq_zero_of_det S.dist _ _ (fun _ => ()) (fun _ => rfl)
          linarith
        have hind_all := rvHc_sum_blocks_indep S T_set C1' (fun _ => ()) hpriv0 B_sw
          (fun idx => match idx with
            | Sum.inl j => Finset.Nonempty.image (Finset.card_pos.mp (by rw [hCu]; omega)) _
            | Sum.inr q => Finset.singleton_nonempty _)
          (fun idx => match idx with
            | Sum.inl j => by
              rw [Finset.disjoint_left]; intro i h1 h2
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_union.mp h2 with hT0 | hCU
              · rcases Finset.mem_union.mp hT0 with hR | hQm
                · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩
                  exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_self _ _)
                · rcases Finset.mem_biUnion.mp hQm with ⟨u, huQ, hu2⟩
                  rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
                  exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_of_mem huQ)
              · rcases Finset.mem_image.mp hCU with ⟨_, _, heq⟩
                exact (Finset.mem_erase.mp (eRem j).2).1 (Prod.mk.inj heq).1.symm
            | Sum.inr q => by
              rw [Finset.disjoint_left]; intro i h1 h2
              rw [Finset.mem_singleton] at h1; subst h1
              rcases Finset.mem_union.mp h2 with hT0 | hCU
              · rcases Finset.mem_union.mp hT0 with hR | hQm
                · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩; exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2)
                · rcases Finset.mem_biUnion.mp hQm with ⟨u, _, hu2⟩
                  rcases Finset.mem_image.mp hu2 with ⟨v, hvC, heq⟩
                  rcases Prod.mk.inj heq with ⟨h1', h2'⟩
                  rw [h1', h2'] at hvC; exact hj_u (eQ q).1 hvC
              · rcases Finset.mem_image.mp hCU with ⟨v, hvC, heq⟩
                rcases Prod.mk.inj heq with ⟨h1', h2'⟩
                rw [h1', h2'] at hvC; exact hj_u (eQ q).1 hvC)
          (fun idx => match idx with
            | Sum.inl j => by
              rw [Finset.disjoint_left]; intro i h1 h2
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h2).1 with ⟨_, _, heq⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_self _ _)
            | Sum.inr q => by
              rw [Finset.disjoint_left]; intro i h1 h2
              rw [Finset.mem_singleton] at h1; subst h1
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h2).1 with ⟨_, _, heq⟩
              exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2))
          (fun idx₁ idx₂ hne => by
            cases idx₁ with
            | inl j₁ => cases idx₂ with
              | inl j₂ =>
                rw [Finset.disjoint_left]; intro i h1 h2
                rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
                exact hne (congrArg Sum.inl (eRem.injective (Subtype.ext (Prod.mk.inj heq).1.symm)))
              | inr q₂ =>
                rw [Finset.disjoint_left]; intro i h1 h2
                rw [Finset.mem_singleton] at h2; subst h2
                rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
                rcases Finset.mem_insert.mp (eQ q₂).2 with hU | hQm
                · exact (Finset.mem_erase.mp (eRem j₁).2).1 ((Prod.mk.inj heq).1.trans hU)
                · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j₁).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_of_mem hQm)
            | inr q₁ => cases idx₂ with
              | inl j₂ =>
                rw [Finset.disjoint_left]; intro i h1 h2
                rw [Finset.mem_singleton] at h1; subst h1
                rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
                rcases Finset.mem_insert.mp (eQ q₁).2 with hU | hQm
                · exact (Finset.mem_erase.mp (eRem j₂).2).1 ((Prod.mk.inj heq).1.trans hU)
                · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j₂).2).2).2 ((Prod.mk.inj heq).1.symm ▸ Finset.mem_insert_of_mem hQm)
              | inr q₂ =>
                rw [Finset.disjoint_left]; intro i h1 h2
                rw [Finset.mem_singleton] at h1 h2
                exact hne (congrArg Sum.inr (eQ.injective (Subtype.ext (Prod.mk.inj (h1.symm.trans h2)).1))))
          M_sw hM_unit (fun idx => (P_all idx).A_set)
          (fun idx ω l => by
            -- Exact block decomposition for each idx ∈ Fin n ⊕ Fin a!
            let active : Finset ι_all := Finset.univ.filter fun k => M_sw idx k ≠ 0
            have hM01 : ∀ k : ι_all, M_sw idx k = 0 ∨ M_sw idx k = 1 := fun k => by
              cases idx with
              | inl i => cases k with
                | inl j => rw [hM11]; split_ifs <;> simp
                | inr q => rw [hM12]; dsimp [w_vec]; split_ifs <;> simp
              | inr q₁ => cases k with
                | inl j => rw [hM21]; split_ifs <;> simp
                | inr q₂ => rw [hM22]; split_ifs <;> simp
            have hpart : (P_all idx).A_set = active.biUnion B_sw ∪ ((P_all idx).A_set ∩ (C1' ∪ T_set)) := by
              ext ⟨u, v⟩; constructor
              · intro hi
                by_cases hCT : (u, v) ∈ C1' ∪ T_set
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi, hCT⟩)
                · apply Finset.mem_union_left
                  cases idx with
                  | inl j =>
                    by_cases hjp : j = p_un
                    · subst hjp
                      simp only [P_all, ↓reduceDIte, AdmissiblePattern.A_set, P_omit, A_r1, Finset.mem_filter,
                        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, toRem, Finset.mem_image] at hi
                      rcases hi with ⟨rfl | huQm | ⟨k, hk, rfl⟩, hv⟩
                      · rw [if_neg hu₁Q] at hv
                        exfalso; apply hCT; by_cases hT0 : (u, v) ∈ T₀
                        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hT0)
                        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hT0⟩)
                      · rw [if_pos (Finset.mem_insert_of_mem huQm), Finset.mem_insert] at hv
                        rcases hv with rfl | hvC
                        · let q := eQ.symm ⟨u, Finset.mem_insert_of_mem huQm⟩
                          refine Finset.mem_biUnion.mpr ⟨Sum.inr q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                          · rw [hM12]; simp [w_vec, q, huQm]
                          · simp [B_sw, q]
                        · exfalso; exact hCT (Finset.mem_union_right _ (Finset.mem_union_left _
                            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huQm, Finset.mem_image.mpr ⟨v, hvC, rfl⟩⟩))))
                      · have hk_notQ : (eRem k).1 ∉ Q := by
                          rw [Finset.mem_insert]; rintro (h1 | h2)
                          · exact (Finset.mem_erase.mp (eRem k).2).1 h1
                          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (Finset.mem_insert_of_mem h2)
                        rw [if_neg hk_notQ] at hv
                        refine Finset.mem_biUnion.mpr ⟨Sum.inl k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                          Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
                        rw [hM11]; simp [unimodRows, hp_not, hk]
                    · simp only [P_all, hjp, ↓reduceDIte, AdmissiblePattern.A_set, Finset.mem_filter,
                        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, toRem, Finset.mem_image] at hi
                      rcases hi with ⟨rfl | huQ | ⟨k, hk, rfl⟩, hvC⟩
                      · exfalso; apply hCT; by_cases hT0 : (u, v) ∈ T₀
                        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hT0)
                        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, hvC, rfl⟩, hT0⟩)
                      · exfalso; apply hCT; apply Finset.mem_union_right
                        rcases Finset.mem_insert.mp huQ with rfl | huQm
                        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvC, rfl⟩)
                        · exact Finset.mem_union_left _ (Finset.mem_union_right _
                            (Finset.mem_biUnion.mpr ⟨u, huQm, Finset.mem_image.mpr ⟨v, hvC, rfl⟩⟩))
                      · refine Finset.mem_biUnion.mpr ⟨Sum.inl k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                          Finset.mem_image.mpr ⟨v, hvC, rfl⟩⟩
                        rw [hM11]; simp [hk]
                  | inr q =>
                    simp only [P_all, AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Finset.mem_union, toRem, Finset.mem_image] at hi
                    rcases hi with ⟨rfl | huQ | ⟨k, hk, rfl⟩, hv⟩
                    · have hne' : u ≠ (eQ q).1 := fun h => hu₁Q (h ▸ (eQ q).2)
                      rw [if_neg hne'] at hv
                      exfalso; apply hCT; by_cases hT0 : (u, v) ∈ T₀
                      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hT0)
                      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hT0⟩)
                    · by_cases heq : u = (eQ q).1
                      · rw [if_pos heq, Finset.mem_insert] at hv
                        rcases hv with rfl | hvC
                        · refine Finset.mem_biUnion.mpr ⟨Sum.inr q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                          · rw [hM22]; simp
                          · subst heq; exact Finset.mem_singleton_self _
                        · exfalso; apply hCT; apply Finset.mem_union_right
                          rcases Finset.mem_insert.mp huQ with rfl | huQm
                          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvC, rfl⟩)
                          · exact Finset.mem_union_left _ (Finset.mem_union_right _
                              (Finset.mem_biUnion.mpr ⟨u, huQm, Finset.mem_image.mpr ⟨v, hvC, rfl⟩⟩))
                      · rw [if_neg heq] at hv
                        exfalso; apply hCT; apply Finset.mem_union_right
                        rcases Finset.mem_insert.mp huQ with rfl | huQm
                        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
                        · exact Finset.mem_union_left _ (Finset.mem_union_right _
                            (Finset.mem_biUnion.mpr ⟨u, huQm, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩))
                    · have hne' : (eRem k).1 ≠ (eQ q).1 := fun h => by
                        rcases Finset.mem_insert.mp (eQ q).2 with hU | hQm
                        · exact (Finset.mem_erase.mp (eRem k).2).1 (h.trans hU)
                        · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k).2).2).2 (h ▸ Finset.mem_insert_of_mem hQm)
                      rw [if_neg hne'] at hv
                      refine Finset.mem_biUnion.mpr ⟨Sum.inl k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                        Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
                      rw [hM21]; simp [hk]
              · intro hu; rcases Finset.mem_union.mp hu with hB | hCT
                · rcases Finset.mem_biUnion.mp hB with ⟨k, hk, hBk⟩
                  have hMk : M_sw idx k ≠ 0 := (Finset.mem_filter.mp hk).2
                  cases idx with
                  | inl j =>
                    by_cases hjp : j = p_un
                    · subst hjp
                      cases k with
                      | inl k' =>
                        have hkS : k' ∈ insert p_un s_un := by
                          by_contra hnot; exact hMk (by rw [hM11]; simp [unimodRows, hp_not, hnot])
                        rcases Finset.mem_image.mp hBk with ⟨v', hv', heq⟩; cases heq
                        have hk_notQ : (eRem k').1 ∉ Q := by
                          rw [Finset.mem_insert]; rintro (h1 | h2)
                          · exact (Finset.mem_erase.mp (eRem k').2).1 h1
                          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k').2).2).2 (Finset.mem_insert_of_mem h2)
                        simp only [P_all, ↓reduceDIte, AdmissiblePattern.A_set, P_omit, A_r1,
                          Finset.mem_filter, Finset.mem_univ, true_and, if_neg hk_notQ]
                        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k', hkS, rfl⟩)), hv'⟩
                      | inr q =>
                        have hqQm : (eQ q).1 ∈ Qminus := by
                          by_contra hnot; exact hMk (by rw [hM12]; simp [w_vec, hnot])
                        rw [Finset.mem_singleton] at hBk; cases hBk
                        simp only [P_all, ↓reduceDIte, AdmissiblePattern.A_set, P_omit, A_r1,
                          Finset.mem_filter, Finset.mem_univ, true_and, if_pos (eQ q).2]
                        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hqQm), Finset.mem_insert_self _ _⟩
                    · cases k with
                      | inl k' =>
                        have hkS : k' ∈ unimodRows s_un p_un j := by
                          by_contra hnot; exact hMk (by rw [hM11]; simp [hnot])
                        rcases Finset.mem_image.mp hBk with ⟨v', hv', heq⟩; cases heq
                        simp only [P_all, hjp, ↓reduceDIte, AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and]
                        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k', hkS, rfl⟩)), hv'⟩
                      | inr q => rw [hM12] at hMk; simp [hjp] at hMk
                  | inr q => cases k with
                    | inl k' =>
                      have hkS : k' ∈ unimodRows s_un p_un r0_un := by
                        by_contra hnot; exact hMk (by rw [hM21]; simp [hnot])
                      rcases Finset.mem_image.mp hBk with ⟨v', hv', heq⟩; cases heq
                      have hne' : (eRem k').1 ≠ (eQ q).1 := fun h => by
                        rcases Finset.mem_insert.mp (eQ q).2 with hU | hQm
                        · exact (Finset.mem_erase.mp (eRem k').2).1 (h.trans hU)
                        · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem k').2).2).2 (h ▸ Finset.mem_insert_of_mem hQm)
                      simp only [P_all, AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and, if_neg hne']
                      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k', hkS, rfl⟩)), hv'⟩
                    | inr q' =>
                      have hqq : q = q' := by by_contra hne; exact hMk (by rw [hM22]; simp [hne])
                      subst hqq; rw [Finset.mem_singleton] at hBk; cases hBk
                      simp only [P_all, AdmissiblePattern.A_set, Finset.mem_filter, Finset.mem_univ, true_and, if_pos rfl]
                      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (eQ q).2), Finset.mem_insert_self _ _⟩
                · exact (Finset.mem_inter.mp hCT).1
            have hdisj_part : Disjoint (active.biUnion B_sw) ((P_all idx).A_set ∩ (C1' ∪ T_set)) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              rcases Finset.mem_biUnion.mp h1 with ⟨k, _, hBk⟩
              rcases Finset.mem_union.mp (Finset.mem_inter.mp h2).2 with hC | hT'
              · cases k with
                | inl j =>
                  rcases Finset.mem_image.mp hBk with ⟨_, _, rfl⟩
                  rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hC).1 with ⟨_, _, heq⟩
                  exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_self _ _)
                | inr q =>
                  rw [Finset.mem_singleton] at hBk; subst hBk
                  rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hC).1 with ⟨_, _, heq⟩
                  exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2)
              · cases k with
                | inl j =>
                  rcases Finset.mem_image.mp hBk with ⟨_, _, rfl⟩
                  rcases Finset.mem_union.mp hT' with hT0 | hCU
                  · rcases Finset.mem_union.mp hT0 with hR | hQm
                    · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩
                      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_self _ _)
                    · rcases Finset.mem_biUnion.mp hQm with ⟨u, huQ, hu2⟩
                      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
                      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_of_mem huQ)
                  · rcases Finset.mem_image.mp hCU with ⟨_, _, heq⟩
                    exact (Finset.mem_erase.mp (eRem j).2).1 (Prod.mk.inj heq).1.symm
                | inr q =>
                  rw [Finset.mem_singleton] at hBk; subst hBk
                  rcases Finset.mem_union.mp hT' with hT0 | hCU
                  · rcases Finset.mem_union.mp hT0 with hR | hQm
                    · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩; exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2)
                    · rcases Finset.mem_biUnion.mp hQm with ⟨u, _, hu2⟩
                      rcases Finset.mem_image.mp hu2 with ⟨v, hvC, heq⟩
                      rcases Prod.mk.inj heq with ⟨h1', h2'⟩
                      rw [h1', h2'] at hvC; exact hj_u (eQ q).1 hvC
                  · rcases Finset.mem_image.mp hCU with ⟨v, hvC, heq⟩
                    rcases Prod.mk.inj heq with ⟨h1', h2'⟩
                    rw [h1', h2'] at hvC; exact hj_u (eQ q).1 hvC
            have hpair_B : (active : Set ι_all).PairwiseDisjoint B_sw := fun k₁ _ k₂ _ hne => by
              cases k₁ with
              | inl j₁ => cases k₂ with
                | inl j₂ =>
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
                  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                  rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
                  exact hne (congrArg Sum.inl (eRem.injective (Subtype.ext (Prod.mk.inj heq).1.symm)))
                | inr q₂ =>
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
                  rw [Finset.mem_singleton] at h2; subst h2
                  rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
                  rcases Finset.mem_insert.mp (eQ q₂).2 with hU | hQm
                  · exact (Finset.mem_erase.mp (eRem j₁).2).1 ((Prod.mk.inj heq).1.trans hU)
                  · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j₁).2).2).2 ((Prod.mk.inj heq).1 ▸ Finset.mem_insert_of_mem hQm)
              | inr q₁ => cases k₂ with
                | inl j₂ =>
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
                  rw [Finset.mem_singleton] at h1; subst h1
                  rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
                  rcases Finset.mem_insert.mp (eQ q₁).2 with hU | hQm
                  · exact (Finset.mem_erase.mp (eRem j₂).2).1 ((Prod.mk.inj heq).1.trans hU)
                  · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem j₂).2).2).2 ((Prod.mk.inj heq).1.symm ▸ Finset.mem_insert_of_mem hQm)
                | inr q₂ =>
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
                  rw [Finset.mem_singleton] at h1 h2
                  exact hne (congrArg Sum.inr (eQ.injective (Subtype.ext (Prod.mk.inj (h1.symm.trans h2)).1)))
            simp only [Scheme.sumSet]
            conv_lhs => rw [hpart]
            rw [Finset.sum_union hdisj_part, Finset.sum_biUnion hpair_B]
            congr 1
            rw [← Finset.sum_subset (Finset.subset_univ active) (fun k _ hnot => by
              simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              rw [hnot, zero_mul])]
            symm
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne0 : M_sw idx k ≠ 0 := (Finset.mem_filter.mp hk).2
            rcases hM01 k with h0 | h1
            · exact absurd h0 hne0
            · rw [h1, one_mul])
        -- Chain rule splitting Sum.inl p_un (= S_{A_omit}) from ι_B (= SA_B):
        let eSplit : (ι_all → Fin S.L → S.Fq) ≃ ((Fin S.L → S.Fq) × (Fin (U - 2) → Fin S.L → S.Fq)) :=
          { toFun := fun f => (f (Sum.inl p_un), fun k => f (eB k).1)
            invFun := fun p idx => if h : idx = Sum.inl p_un then p.1 else p.2 (eB.symm ⟨idx, h⟩)
            left_inv := fun f => by
              funext idx; dsimp only; split_ifs with h
              · rw [h]
              · simp only [Equiv.apply_symm_apply]
            right_inv := fun ⟨v, g⟩ => by refine Prod.ext (by simp) (funext fun k => by simp [(eB k).2]) }
        have hsp := rvHc_equiv_left S.dist (fun ω idx => S.sumSet (P_all idx).A_set ω) eSplit
          (fun ω => ((), S.W_sub C1' ω, S.K_T T_set ω))
        have hfn_sp : (fun ω => eSplit (fun idx => S.sumSet (P_all idx).A_set ω)) =
            (fun ω => (S.sumSet P_omit.A_set ω, SA_B ω)) := by
          funext ω; refine Prod.ext ?_ rfl; simp [eSplit, P_all]
        rw [hfn_sp] at hsp
        have hcr_sp := rvHc_chain_rule S.dist (S.sumSet P_omit.A_set) SA_B (fun ω => ((), S.W_sub C1' ω, S.K_T T_set ω))
        have hcard_all : Fintype.card ι_all = U - 1 := by simp [ι_all, n, a]; omega
        have hSA_omit_eq : rvHc S.dist (S.sumSet P_omit.A_set) (fun ω => ((), S.W_sub C1' ω, S.K_T T_set ω)) =
            (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
          have := hind_all.1 (Sum.inl p_un); simpa [P_all] using this
        have hSA_B_0 : rvHc S.dist SA_B (fun ω => (S.sumSet P_omit.A_set ω, ((), S.W_sub C1' ω, S.K_T T_set ω))) =
            ((U - 2 : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
          have h1 := hind_all.2; rw [hcard_all] at h1
          have hsub_cast : ((U - 1 : ℕ) : ℝ) - 1 = ((U - 2 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have h2 : rvHc S.dist SA_B (fun ω => (S.sumSet P_omit.A_set ω, ((), S.W_sub C1' ω, S.K_T T_set ω))) =
              ((U - 1 : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) -
                (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by linarith
          rw [h2]; nlinarith
        -- Drop the dummy Unit `()` in conditioning
        let eU : ((Fin S.L → S.Fq) × (Unit × (∀ _ : C1', Fin S.L → S.Fq) ×
            ((∀ _ : T_set, Fin S.L → S.Fq) × (∀ i : T_set, S.ZType i.1)))) ≃
            ((∀ _ : C1', Fin S.L → S.Fq) × (Fin S.L → S.Fq) ×
              ((∀ _ : T_set, Fin S.L → S.Fq) × (∀ i : T_set, S.ZType i.1))) :=
          { toFun := fun t => (t.2.2.1, t.1, t.2.2.2)
            invFun := fun t => (t.2.1, ((), t.1, t.2.2))
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hdropU := rvHc_cond_equiv S.dist SA_B
          (fun ω => (S.sumSet P_omit.A_set ω, ((), S.W_sub C1' ω, S.K_T T_set ω))) eU
        have hfnU : (fun ω => eU (S.sumSet P_omit.A_set ω, ((), S.W_sub C1' ω, S.K_T T_set ω))) =
            (fun ω => (S.W_sub C1' ω, S.sumSet P_omit.A_set ω, S.K_T T_set ω)) := rfl
        rw [hfnU] at hdropU
        have hvec_eq : rvHc S.dist SA_B E0 = ((U - 2 : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by linarith
        -- Each coordinate equals L * log₂ q by subadditivity + log2_card!
        have hsub := rvHc_restrict_subadd S.dist (fun k : Fin (U - 2) => S.sumSet (P_all (eB k).1).A_set) Finset.univ E0
        let eRes : (∀ _ : (Finset.univ : Finset (Fin (U - 2))), Fin S.L → S.Fq) ≃ (Fin (U - 2) → Fin S.L → S.Fq) :=
          { toFun := fun f k => f ⟨k, Finset.mem_univ k⟩, invFun := fun f k => f k.1
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have heR := rvHc_equiv_left S.dist (restrictRV (fun k : Fin (U - 2) => S.sumSet (P_all (eB k).1).A_set) Finset.univ) eRes E0
        have hfnR : (fun ω => eRes (restrictRV (fun k : Fin (U - 2) => S.sumSet (P_all (eB k).1).A_set) Finset.univ ω)) = SA_B := rfl
        rw [hfnR] at heR
        have hub : ∀ k : Fin (U - 2), rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) E0 ≤
            (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := fun k => by
          have h := rvHc_le_log2_card S.dist (S.sumSet (P_all (eB k).1).A_set) E0
          rw [S.log2_card_vec] at h; exact h
        have hcoord : ∀ k : Fin (U - 2), rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) E0 =
            (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := fun k => by
          by_contra hne
          have hlt := Finset.sum_lt_sum (fun j _ => hub j) ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hub k) hne⟩
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
          linarith
        exact ⟨hcoord, hvec_eq⟩
      -- Apply rvHc_indep_targets_lb to SA_B and U_B given E0!
      have hind_f : rvHc S.dist (restrictRV (fun k : Fin (U - 2) => S.sumSet (P_all (eB k).1).A_set) Finset.univ) E0 =
          ∑ k : Fin (U - 2), rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) E0 := by
        let eRes : (∀ _ : (Finset.univ : Finset (Fin (U - 2))), Fin S.L → S.Fq) ≃ (Fin (U - 2) → Fin S.L → S.Fq) :=
          { toFun := fun f k => f ⟨k, Finset.mem_univ k⟩, invFun := fun f k => f k.1
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have heR := rvHc_equiv_left S.dist (restrictRV (fun k : Fin (U - 2) => S.sumSet (P_all (eB k).1).A_set) Finset.univ) eRes E0
        have hfnR : (fun ω => eRes (restrictRV (fun k : Fin (U - 2) => S.sumSet (P_all (eB k).1).A_set) Finset.univ ω)) = SA_B := rfl
        rw [hfnR] at heR
        rw [← heR, hSA_B_ent.2]
        simp_rw [hSA_B_ent.1]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlb := rvHc_indep_targets_lb S.dist (fun k : Fin (U - 2) => S.sumSet (P_all (eB k).1).A_set) U_B E0 hind_f
      have hperB : ∀ k : Fin (U - 2), Δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) E0 -
            rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) (fun ω => (U_B k ω, E0 ω)) := by
        intro k
        dsimp only [Δ]; unfold posPart; rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), zero_mul]
        refine max_le (by have := rvHc_conditioning_reduces S.dist (S.sumSet (P_all (eB k).1).A_set) (U_B k) E0; linarith) ?_
        let Pk := P_all (eB k).1
        let D_un : Finset (Fin U) := Pk.D \ insert u₁ Q
        have hDun_card : D_un.card = h - 1 := by
          rcases hidx : (eB k).1 with j | q
          · have hjp : j ≠ p_un := fun h => (eB k).2 (hidx.trans (congrArg Sum.inl h))
            have h1 : D_un = toRem (if j ∈ s_un then insert p_un (s_un.erase j) else s_un) := by
              ext u; simp only [D_un, Pk, hidx, P_all, hjp, ↓reduceDIte, toRem, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or]
              constructor
              · rintro ⟨hu1 | (huQ | ⟨m, hm, rfl⟩), hne1, hnQ⟩
                · exact absurd hu1 hne1
                · exact absurd huQ hnQ
                · exact ⟨m, hm, rfl⟩
              · rintro ⟨m, hm, rfl⟩
                refine ⟨Or.inr (Or.inr ⟨m, hm, rfl⟩),
                  fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem m).2).2).2 (h ▸ Finset.mem_insert_self _ _),
                  fun h => by rcases Finset.mem_insert.mp h with hU | hQm
                              · exact (Finset.mem_erase.mp (eRem m).2).1 hU
                              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem m).2).2).2 (Finset.mem_insert_of_mem hQm)⟩
            have hcard_j : (if j ∈ s_un then insert p_un (s_un.erase j) else s_un).card = h - 1 := by
              split_ifs with hjs
              · have hp_not_er : p_un ∉ s_un.erase j := fun h => hp_not (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hp_not_er, Finset.card_erase_of_mem hjs, hs_card]; omega
              · exact hs_card
            rw [h1, htoRem_card, hcard_j]
          · have h1 : D_un = toRem (unimodRows s_un p_un r0_un) := by
              ext u; simp only [D_un, Pk, hidx, P_all, toRem, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or]
              constructor
              · rintro ⟨hu1 | (huQ | ⟨m, hm, rfl⟩), hne1, hnQ⟩
                · exact absurd hu1 hne1
                · exact absurd huQ hnQ
                · exact ⟨m, hm, rfl⟩
              · rintro ⟨m, hm, rfl⟩
                refine ⟨Or.inr (Or.inr ⟨m, hm, rfl⟩),
                  fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem m).2).2).2 (h ▸ Finset.mem_insert_self _ _),
                  fun h => by rcases Finset.mem_insert.mp h with hU | hQm
                              · exact (Finset.mem_erase.mp (eRem m).2).1 hU
                              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (eRem m).2).2).2 (Finset.mem_insert_of_mem hQm)⟩
            have hcard_r0 : (unimodRows s_un p_un r0_un).card = h - 1 := by
              unfold unimodRows
              have hp_not_er : p_un ∉ s_un.erase r0_un := fun h => hp_not (Finset.mem_of_mem_erase h)
              rw [ite_eq_left hr0_mem, Finset.card_insert_of_notMem hp_not_er,
                Finset.card_erase_of_mem hr0_mem, hs_card]; omega
            rw [h1, htoRem_card, hcard_r0]
        let V_nc : S.Ω → (∀ _ : D_un, S.Y2Type) := fun ω u => S.Y2_rv u.1 (C_u u.1) Pk.A_set ω
        have hdet : rvHc S.dist (S.sumSet Pk.A_set) (fun ω => (V_nc ω, (U_B k ω, E0 ω))) = 0 := by
          have hdec := hval.dec Pk
          let φ : (∀ _ : D_un, S.Y2Type) × (S.Y2Type ×
              ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
                ((∀ _ : T_set, Fin S.L → S.Fq) × (∀ i : T_set, S.ZType i.1)) × (Fin S.L → S.Fq) × S.Y2Type)) →
              ((∀ _ : Pk.B, S.Y1Type) × (∀ _ : Pk.D, S.Y2Type)) := fun t =>
            (fun ⟨u, hu⟩ =>
              if huQ : u ∈ Q then
                if hEq : Pk.A_u u = A_r1 u then t.2.2.1 u
                else S.g1 u (C_u u) (fun v =>
                  have hvT : (u, v.1) ∈ T_set := by
                    rcases Finset.mem_insert.mp huQ with rfl | huQm
                    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_biUnion.mpr ⟨u, huQm, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩))
                  S.f1 (u, v.1) (t.2.2.2.2.1.1 ⟨(u, v.1), hvT⟩) (t.2.2.2.2.1.2 ⟨(u, v.1), hvT⟩))
              else t.2.2.1 u,
             fun ⟨u, hu⟩ =>
              if hu1 : u = u₁ then t.2.1
              else if huQ : u ∈ Q then
                S.g2 u (C_u u) Pk.A_set (fun v =>
                  have hvT : (u, v.1) ∈ T_set := by
                    rcases Finset.mem_insert.mp huQ with rfl | huQm
                    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_biUnion.mpr ⟨u, huQm, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩))
                  S.f2 (u, v.1) (t.2.2.2.2.1.1 ⟨(u, v.1), hvT⟩) (t.2.2.2.2.1.2 ⟨(u, v.1), hvT⟩) Pk.A_set)
              else t.1 ⟨u, Finset.mem_sdiff.mpr ⟨hu, by rw [Finset.mem_insert]; tauto⟩⟩)
          have hle := rvHc_cond_comp_le S.dist (S.sumSet Pk.A_set) (fun ω => (V_nc ω, (U_B k ω, E0 ω))) φ
          have hfn : (fun ω => φ (V_nc ω, (U_B k ω, E0 ω))) = (fun ω => (S.Y1_B Pk ω, S.Y2_D Pk ω)) := by
            funext ω; refine Prod.ext (funext fun ⟨u, hu⟩ => ?_) (funext fun ⟨u, hu⟩ => ?_)
            · simp only [φ, Scheme.Y1_B, E0, Scheme.Y1_all, P_omit]
              split_ifs with huQ hEq
              · rw [hEq]
              · have hAu : Pk.A_u u = C_u u := by
                  rcases hidx : (eB k).1 with j | q
                  · have hjp : j ≠ p_un := fun h => (eB k).2 (hidx.trans (congrArg Sum.inl h))
                    simp [Pk, hidx, P_all, hjp]
                  · have hne' : u ≠ (eQ q).1 := fun h => hEq (by simp [Pk, hidx, P_all, A_r1, huQ, h])
                    simp [Pk, hidx, P_all, hne']
                rw [hAu]; rfl
              · rcases hidx : (eB k).1 with j | q
                · have hjp : j ≠ p_un := fun h => (eB k).2 (hidx.trans (congrArg Sum.inl h))
                  simp [Pk, hidx, P_all, hjp, A_r1, huQ]
                · have hne' : u ≠ (eQ q).1 := fun h => huQ (h ▸ (eQ q).2)
                  simp [Pk, hidx, P_all, A_r1, huQ, hne']
            · have hPkC : Pk.C_u = C_u := by
                rcases hidx : (eB k).1 with j | q
                · have hjp : j ≠ p_un := fun h => (eB k).2 (hidx.trans (congrArg Sum.inl h))
                  simp [Pk, hidx, P_all, hjp]
                · simp [Pk, hidx, P_all]
              simp only [φ, Scheme.Y2_D, V_nc, U_B, E0, hPkC]
              split_ifs with hu1 huQ
              · subst hu1; rfl
              · rfl
              · rfl
          rw [hfn] at hle
          linarith [rvHc_nonneg S.dist (S.sumSet Pk.A_set) (fun ω => (V_nc ω, (U_B k ω, E0 ω)))]
        have hc1 := rvHc_chain_rule S.dist V_nc (S.sumSet Pk.A_set) (fun ω => (U_B k ω, E0 ω))
        have hc2 := rvHc_chain_rule S.dist (S.sumSet Pk.A_set) V_nc (fun ω => (U_B k ω, E0 ω))
        have hsw := rvHc_equiv_left S.dist (fun ω => (V_nc ω, S.sumSet Pk.A_set ω)) (Equiv.prodComm _ _) (fun ω => (U_B k ω, E0 ω))
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        have hnn := rvHc_nonneg S.dist V_nc (fun ω => (S.sumSet Pk.A_set ω, (U_B k ω, E0 ω)))
        have hsub := rvHc_restrict_subadd S.dist (fun u => S.Y2_rv u (C_u u) Pk.A_set) D_un (fun ω => (U_B k ω, E0 ω))
        have heqV : rvHc S.dist V_nc (fun ω => (U_B k ω, E0 ω)) =
            rvHc S.dist (restrictRV (fun u => S.Y2_rv u (C_u u) Pk.A_set) D_un) (fun ω => (U_B k ω, E0 ω)) := rfl
        have hV_ub : ∑ u ∈ D_un, rvHc S.dist (S.Y2_rv u (C_u u) Pk.A_set) (fun ω => (U_B k ω, E0 ω)) ≤
            ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
          calc _ ≤ ∑ _u ∈ D_un, yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
                Finset.sum_le_sum fun u _ => lem_Y2_ub_yEff S u (C_u u) (hCu u) Pk.A_set _
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hDun_card, mul_assoc]
        have hSA_eq := hSA_B_ent.1 k
        linarith
      have hsum_ge : ((U - 2 : ℕ) : ℝ) * Δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          ∑ k : Fin (U - 2), (rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) E0 -
            rvHc S.dist (S.sumSet (P_all (eB k).1).A_set) (fun ω => (U_B k ω, E0 ω))) := by
        calc _ = ∑ _k : Fin (U - 2), Δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          _ ≤ _ := Finset.sum_le_sum fun k _ => hperB k
      linarith
    linarith
  -- Combine Phase A and Phase B:
  -- H(Z_{C1'} | Z_{T₀}) ≥ H((Y1_u1, U_omit, U_0), U_Bvec | W_{C1'}, K_{T₀})
  --   ≥ (1 + 2*Δ + posPart((U - 2)*Δ - eps)) * L * log₂ q ≥ (1 + posPart(U * Δ - eps)) * L * log₂ q!
  have hdet_all : rvHc S.dist (fun ω => ((Y1_u1 ω, U_omit ω, U_0 ω), U_Bvec ω))
      (fun ω => (S.Z_sub C1' ω, (S.W_sub C1' ω, S.K_T T₀ ω))) = 0 := by
    let φ : (∀ i : C1', S.ZType i.1) × ((∀ _ : C1', Fin S.L → S.Fq) ×
        ((∀ _ : T₀, Fin S.L → S.Fq) × (∀ i : T₀, S.ZType i.1))) →
        ((S.Y1Type × S.Y2Type × S.Y2Type) × (∀ _ : (Finset.univ : Finset (Fin (U - 2))), S.Y2Type)) := fun t =>
      let wOf : ∀ v : C_u u₁, Fin S.L → S.Fq := fun v =>
        if hT' : (u₁, v.1) ∈ T₀ then t.2.2.1 ⟨(u₁, v.1), hT'⟩
        else t.2.1 ⟨(u₁, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩
      let zOf : ∀ v : C_u u₁, S.ZType (u₁, v.1) := fun v =>
        if hT' : (u₁, v.1) ∈ T₀ then t.2.2.2 ⟨(u₁, v.1), hT'⟩
        else t.1 ⟨(u₁, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩
      ((S.g1 u₁ (C_u u₁) (fun v => S.f1 (u₁, v.1) (wOf v) (zOf v)),
        S.g2 u₁ (C_u u₁) P_omit.A_set (fun v => S.f2 (u₁, v.1) (wOf v) (zOf v) P_omit.A_set),
        S.g2 u₁ (C_u u₁) P_0.A_set (fun v => S.f2 (u₁, v.1) (wOf v) (zOf v) P_0.A_set)),
       fun k => S.g2 u₁ (C_u u₁) (P_all (eB k.1).1).A_set
         (fun v => S.f2 (u₁, v.1) (wOf v) (zOf v) (P_all (eB k.1).1).A_set))
    refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (funext fun ⟨k, _⟩ => ?_)
    · simp only [φ, Y1_u1, Scheme.Y1_rv, Scheme.X1_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.K_T, Scheme.Z_rv]; congr 1; funext v; split_ifs <;> rfl
    · simp only [φ, U_omit, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.K_T, Scheme.Z_rv]; congr 1; funext v; split_ifs <;> rfl
    · simp only [φ, U_0, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.K_T, Scheme.Z_rv]; congr 1; funext v; split_ifs <;> rfl
    · simp only [φ, U_Bvec, restrictRV, U_B, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.K_T, Scheme.Z_rv]; congr 1; funext v; split_ifs <;> rfl
  have hc1 := rvHc_chain_rule S.dist (S.Z_sub C1') (fun ω => ((Y1_u1 ω, U_omit ω, U_0 ω), U_Bvec ω))
    (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω))
  have hc2 := rvHc_chain_rule S.dist (fun ω => ((Y1_u1 ω, U_omit ω, U_0 ω), U_Bvec ω)) (S.Z_sub C1')
    (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω))
  have hsw := rvHc_equiv_left S.dist (fun ω => (S.Z_sub C1' ω, ((Y1_u1 ω, U_omit ω, U_0 ω), U_Bvec ω)))
    (Equiv.prodComm _ _) (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω))
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  have hnn := rvHc_nonneg S.dist (S.Z_sub C1')
    (fun ω => (((Y1_u1 ω, U_omit ω, U_0 ω), U_Bvec ω), (S.W_sub C1' ω, S.K_T T₀ ω)))
  have hcr_AB := rvHc_chain_rule S.dist (fun ω => (Y1_u1 ω, U_omit ω, U_0 ω)) U_Bvec
    (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω))
  have hZ_drop : rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω)) =
      rvHc S.dist (S.Z_sub C1') (S.Z_sub T₀) := by
    have h1 : rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω)) ≤
        rvHc S.dist (S.Z_sub C1') (S.Z_sub T₀) :=
      rvHc_cond_comp_le S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω)) (fun t => t.2.2)
    have h2 : rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_all ω, S.Z_sub T₀ ω)) ≤
        rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T T₀ ω)) :=
      rvHc_cond_comp_le S.dist (S.Z_sub C1') (fun ω => (S.W_all ω, S.Z_sub T₀ ω))
        (fun t => (fun i : C1' => t.1 i.1, (fun i : T₀ => t.1 i.1, t.2)))
    have h3 := rvHc_Z_sub_drop_W S C1' T₀
    linarith
  have hpos_ineq : posPart ((U : ℝ) * Δ - eps) ≤ 2 * Δ + posPart (((U - 2 : ℕ) : ℝ) * Δ - eps) := by
    have hΔ_nn : 0 ≤ Δ := le_max_left 0 _
    have hU2 : ((U - 2 : ℕ) : ℝ) + 2 = (U : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    unfold posPart
    refine max_le (by linarith [le_max_left (0 : ℝ) (((U - 2 : ℕ) : ℝ) * Δ - eps)]) ?_
    have := le_max_right (0 : ℝ) (((U - 2 : ℕ) : ℝ) * Δ - eps)
    nlinarith
  have hmul_ineq : (1 + posPart ((U : ℝ) * Δ - eps)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      (1 + 2 * Δ + posPart (((U - 2 : ℕ) : ℝ) * Δ - eps)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hLpos)
  linarith

/-- Corollary of Colluder-Switching Step 1: averaging over `C'₁` picks `t ∈ C'₁` with
    `H(Z_t | Z_{T₀}) ≥ B_r^{sw}(x, y) * L * log₂ q`. -/
lemma lem_switching_single_user_lb (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) (ha1 : 1 ≤ aParam V₀ T)
    (u₁ : Fin U) (Qminus : Finset (Fin U)) (hQm_card : Qminus.card = aParam V₀ T - 1) (hu₁Qm : u₁ ∉ Qminus)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u, (C_u u).card = V₀)
    (R₁ : Finset (Fin V)) (hR₁_sub : R₁ ⊆ C_u u₁) (hR₁_card : R₁.card = rParam V₀ T) :
    let T₀ : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Qminus.biUnion (fun u => (C_u u).image (fun v => (u, v)))
    let C1' : Finset (User U V) := (C_u u₁).image (fun v => (u₁, v)) \ T₀
    ∃ t ∈ C1', B_r_sw U U₀ V₀ T S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.Z_rv t) (S.Z_sub T₀) := by
  have ⟨_, hr, _, _, _, _, _, _, _⟩ := admissible_facts hadm
  intro T₀ C1'
  have hcb := lem_switching_cluster_bound S hadm hval ha1 u₁ Qminus hQm_card hu₁Qm C_u hCu R₁ hR₁_sub hR₁_card
  have hsub := rvHc_restrict_subadd S.dist S.Z_rv C1' (S.Z_sub T₀)
  have hC1'_card : C1'.card = V₀ - rParam V₀ T := by
    have h1 : C1' = (C_u u₁ \ R₁).image (fun v => (u₁, v)) := by
      ext ⟨u, v⟩; simp only [C1', T₀, Finset.mem_sdiff, Finset.mem_image, Finset.mem_union,
        Finset.mem_biUnion, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨v', hv', rfl, rfl⟩, hnot⟩
        exact ⟨v', ⟨hv', fun hvR => hnot (Or.inl ⟨v', hvR, rfl, rfl⟩)⟩, rfl, rfl⟩
      · rintro ⟨v', ⟨hvC, hvR⟩, rfl, rfl⟩
        refine ⟨⟨v', hvC, rfl, rfl⟩, ?_⟩
        rintro (⟨v'', hv'', _, rfl⟩ | ⟨u', hu'Q, _, _, heq, _⟩)
        · exact hvR hv''
        · exact hu₁Qm (heq ▸ hu'Q)
    rw [h1, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hR₁_sub, hCu u₁, hR₁_card]
  have hC1'_ne : C1'.Nonempty := Finset.card_pos.mp (by rw [hC1'_card]; omega)
  have hVr_pos : (0 : ℝ) < ((V₀ - rParam V₀ T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra hno; push Not at hno
  have hlt := Finset.sum_lt_sum_of_nonempty hC1'_ne hno
  rw [Finset.sum_const, nsmul_eq_mul, hC1'_card] at hlt
  unfold B_r_sw at hlt
  have hcancel : ((V₀ - rParam V₀ T : ℕ) : ℝ) *
      (((1 + posPart ((U : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate) -
        epsCut U₀ V₀ T S.xRate S.yRate)) / ((V₀ - rParam V₀ T : ℕ) : ℝ)) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
      (1 + posPart ((U : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate) -
        epsCut U₀ V₀ T S.xRate S.yRate)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    field_simp [ne_of_gt hVr_pos]
  have heq_sub : rvHc S.dist (S.Z_sub C1') (S.Z_sub T₀) = rvHc S.dist (restrictRV S.Z_rv C1') (S.Z_sub T₀) := rfl
  linarith

end SwitchingStep1

section Theorem4Full

variable {U U₀ V V₀ T : ℕ}

set_option maxHeartbeats 800000 in
/-- **Theorem 4, Part 1 (Finite-scheme Colluder-Switching bounds for `a ≥ 1`)**. -/
theorem scheme_switching_bounds (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) (ha1 : 1 ≤ aParam V₀ T) :
    let eps_x : ℝ := ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1)
    let δ : ℝ := posPart (1 - eps_x)
    let k : ℝ := (kParam U₀ V₀ T : ℝ)
    let d_eff : ℝ := if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δ / k) else (U : ℝ)
    B_r_sw U U₀ V₀ T S.xRate S.yRate ≤ S.R_Z ∧
    (U : ℝ) + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T S.xRate S.yRate +
        ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
        ((T - tauR V₀ T : ℕ) : ℝ) ≤ S.R_Sigma ∧
    d_eff + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T S.xRate S.yRate +
        ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
        ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + δ / k) (((dParam U V : ℝ) + 1 - eps_x) / k) ≤ S.R_Sigma := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, hhU, hL0, _, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  intro eps_x δ k d_eff
  set a := aParam V₀ T
  set r := rParam V₀ T
  have hLpos := S.L_log2_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by rw [← hL0]; omega)
  -- 1. R_Z ≥ B_r^{sw}(x, y)
  have hRZ_lb : B_r_sw U U₀ V₀ T S.xRate S.yRate ≤ S.R_Z := by
    let u₁ : Fin U := ⟨0, by omega⟩
    let Qm : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 1 ≤ u.1 ∧ u.1 < a
    have hQm_card : Qm.card = a - 1 := by rw [card_fin_range_filter 1 a (by omega) (by omega)]
    have hu₁Qm : u₁ ∉ Qm := by simp [Qm, u₁]
    let Av : Finset (Fin V) := Finset.univ.filter fun v : Fin V => 0 ≤ v.1 ∧ v.1 < V₀
    have hAv_card : Av.card = V₀ := by rw [card_fin_range_filter 0 V₀ (by omega) (by omega)]; omega
    let R₁ : Finset (Fin V) := Finset.univ.filter fun v : Fin V => 0 ≤ v.1 ∧ v.1 < r
    have hR₁_card : R₁.card = r := by rw [card_fin_range_filter 0 r (by omega) (by omega)]; omega
    have hR₁_sub : R₁ ⊆ Av := fun v hv => by simp only [R₁, Av, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
    obtain ⟨tStar, _, ht_lb⟩ := lem_switching_single_user_lb S hadm hval ha1 u₁ Qm hQm_card hu₁Qm
      (fun _ => Av) (fun _ => hAv_card) R₁ hR₁_sub hR₁_card
    let T0 : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Qm.biUnion (fun u => Av.image (fun v => (u, v)))
    have hub := S.rvHc_Z_le_R_Z tStar (S.Z_sub T0)
    nlinarith
  -- Phase 1a + 1b: Build J of size m ≤ tauR V₀ T in relays < a + 1!
  -- For m < tauRSw (so q = m / (r + 1) < a), use B_r_sw; for tauRSw ≤ m < tauR (q = a), use B_r_xy!
  have hphase1 : ∀ m ≤ tauR V₀ T,
      ∃ J : Finset (User U V),
        J.card = m ∧
        (∀ i ∈ J, i.1.1 < a + 1) ∧
        (∀ u : Fin U, (Finset.univ.filter fun v : Fin V => (u, v) ∈ J).card =
          if u.1 < m / (r + 1) then r + 1
          else if u.1 = m / (r + 1) then m % (r + 1)
          else 0) ∧
        (((min m (tauRSw V₀ T) : ℕ) : ℝ) * B_r_sw U U₀ V₀ T S.xRate S.yRate +
          ((m - min m (tauRSw V₀ T) : ℕ) : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate) *
          ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvH S.dist (S.Z_sub J) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _), fun u => by simp, ?_⟩
      simp only [Nat.min_eq_left (Nat.zero_le _), Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      exact rvH_nonneg S.dist _
    | succ m ih =>
      obtain ⟨J, hJcard, hJrel, hJcnt, hJH⟩ := ih (by omega)
      set q := m / (r + 1)
      set s := m % (r + 1)
      have hq_lt : q < a + 1 := by
        have hm_lt : m < (a + 1) * (r + 1) := by unfold tauR at hm; dsimp [a, r] at *; omega
        have hcomm : (a + 1) * (r + 1) = (r + 1) * (a + 1) := mul_comm _ _
        exact Nat.div_lt_of_lt_mul (by omega)
      have hs_le : s ≤ r := by
        have := Nat.mod_lt m (Nat.succ_pos r); change m % (r + 1) < r + 1 at this; dsimp [s]; omega
      let u₁ : Fin U := ⟨q, by dsimp [a] at *; omega⟩
      let J_u : Fin U → Finset (Fin V) := fun u => Finset.univ.filter fun v : Fin V => (u, v) ∈ J
      have hJu_le_V0 : ∀ u, (J_u u).card ≤ V₀ := fun u => by
        have hcnt := hJcnt u; change (J_u u).card = _ at hcnt; split_ifs at hcnt <;> dsimp [r] at * <;> omega
      have hex_Cu : ∀ u : Fin U, ∃ Cu : Finset (Fin V), J_u u ⊆ Cu ∧ Cu.card = V₀ := fun u => by
        have hrem : V₀ - (J_u u).card ≤ (Finset.univ \ J_u u : Finset (Fin V)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := hJu_le_V0 u; omega
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
        exact ⟨J_u u ∪ E, Finset.subset_union_left,
          by rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hEsub), hEcard]
             have := hJu_le_V0 u; omega⟩
      choose C_u hJu_sub hCu using hex_Cu
      have hJu1_card : (J_u u₁).card = s := by
        have := hJcnt u₁; simp only [u₁, lt_irrefl, ↓reduceIte] at this; exact this
      have hR1_rem : r - s ≤ (C_u u₁ \ J_u u₁).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hJu_sub u₁), hCu u₁, hJu1_card]; omega
      obtain ⟨E1, hE1sub, hE1card⟩ := Finset.exists_subset_card_eq hR1_rem
      let R₁ := J_u u₁ ∪ E1
      have hR1_sub : R₁ ⊆ C_u u₁ := Finset.union_subset (hJu_sub u₁) (hE1sub.trans Finset.sdiff_subset)
      have hR1_card : R₁.card = r := by
        rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hE1sub), hJu1_card, hE1card]; omega
      -- Choose next user tStar in (C_u u₁ \ R₁) at relay u₁ with either B_r_sw (if m < tauRSw) or B_r_xy (otherwise)!
      have hstep_ex : ∃ tStar : User U V, tStar.1 = u₁ ∧ tStar ∉ J ∧
          (if m < tauRSw V₀ T then B_r_sw U U₀ V₀ T S.xRate S.yRate else B_r_xy U U₀ V₀ T S.xRate S.yRate) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
        by_cases hmsw : m < tauRSw V₀ T
        · -- q ≤ a - 1! Pick Qminus of size a - 1 containing all relays < q and avoiding u₁!
          have hq_le : q ≤ a - 1 := by
            have hm_lt : m < a * (r + 1) := by unfold tauRSw at hmsw; dsimp [a, r] at *; omega
            have hcomm : a * (r + 1) = (r + 1) * a := mul_comm _ _
            have : q < a := Nat.div_lt_of_lt_mul (by omega)
            omega
          let Q_prev : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < q
          have hq_leU : q ≤ U := by dsimp [a] at ha hq_lt; omega
          have hQp_card : Q_prev.card = q := by rw [card_fin_range_filter 0 q (Nat.zero_le q) hq_leU]; exact Nat.sub_zero q
          let Q_pool : Finset (Fin U) := Finset.univ.filter fun u : Fin U => q + 1 ≤ u.1 ∧ u.1 < U
          have hQpool_card : Q_pool.card = U - (q + 1) := card_fin_range_filter (q + 1) U (by dsimp [a] at ha hq_lt; omega) le_rfl
          have hneed : a - 1 - q ≤ Q_pool.card := by
            rw [hQpool_card, Nat.sub_add_eq]
            have haU : a ≤ U := Nat.le_trans ha (Nat.le_trans (Nat.sub_le U₀ 2) (le_of_lt hUU0))
            have h1 : a - 1 - q = a - q - 1 := Nat.sub_right_comm a 1 q
            rw [h1]
            exact Nat.sub_le_sub_right (Nat.sub_le_sub_right haU q) 1
          obtain ⟨Q_ex, hQex_sub, hQex_card⟩ := Finset.exists_subset_card_eq hneed
          let Qm := Q_prev ∪ Q_ex
          have hQdisj : Disjoint Q_prev Q_ex := by
            rw [Finset.disjoint_left]; intro u h1 h2
            have := (Finset.mem_filter.mp h1).2.2
            have := (Finset.mem_filter.mp (hQex_sub h2)).2.1; omega
          have hQm_card : Qm.card = a - 1 := by rw [Finset.card_union_of_disjoint hQdisj, hQp_card, hQex_card]; omega
          have hu₁Qm : u₁ ∉ Qm := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · have := (Finset.mem_filter.mp h1).2.2; simp [u₁] at this
            · have := (Finset.mem_filter.mp (hQex_sub h2)).2.1; simp [u₁] at this
          let T₀ : Finset (User U V) := R₁.image (fun v => (u₁, v)) ∪ Qm.biUnion (fun u => (C_u u).image (fun v => (u, v)))
          have hJ_sub_T0 : J ⊆ T₀ := fun ⟨u, v⟩ huv => by
            have hcnt := hJcnt u
            have hv_in : v ∈ J_u u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
            have hpos : 0 < (J_u u).card := Finset.card_pos.mpr ⟨v, hv_in⟩
            by_cases hlt : u.1 < q
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨u, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hlt⟩),
                 Finset.mem_image.mpr ⟨v, hJu_sub u hv_in, rfl⟩⟩)
            · by_cases heq : u.1 = q
              · have hu_eq : u = u₁ := Fin.ext heq; subst hu_eq
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv_in, rfl⟩)
              · change (J_u u).card = _ at hcnt; simp only [hlt, heq, ↓reduceIte] at hcnt; omega
          obtain ⟨tStar, htStar, ht_lb⟩ :=
            lem_switching_single_user_lb S hadm hval ha1 u₁ Qm hQm_card hu₁Qm C_u hCu R₁ hR1_sub hR1_card
          have ht_notJ : tStar ∉ J := fun h => (Finset.mem_sdiff.mp htStar).2 (hJ_sub_T0 h)
          have ht_rel : tStar.1 = u₁ := by
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp htStar).1 with ⟨_, _, hv⟩; exact (Prod.mk.inj hv.symm).1
          have hcond := rvHc_Z_sub_mono_cond S (S.Z_rv tStar) hJ_sub_T0
          exact ⟨tStar, ht_rel, ht_notJ, by rw [ite_eq_left hmsw]; exact ht_lb.trans hcond⟩
        · -- q ≤ a: pick Q of size a containing all relays < q and avoiding u₁, apply lem_unimodular_single_user_lb!
          let Q_prev : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < q
          have hq_leU : q ≤ U := by dsimp [a] at ha hq_lt; omega
          have hQp_card : Q_prev.card = q := by rw [card_fin_range_filter 0 q (Nat.zero_le q) hq_leU]; exact Nat.sub_zero q
          let Q_pool : Finset (Fin U) := Finset.univ.filter fun u : Fin U => q + 1 ≤ u.1 ∧ u.1 < U
          have hQpool_card : Q_pool.card = U - (q + 1) := card_fin_range_filter (q + 1) U (by dsimp [a] at ha hq_lt; omega) le_rfl
          have hneed : a - q ≤ Q_pool.card := by
            rw [hQpool_card, Nat.sub_add_eq, Nat.sub_right_comm]
            have haU : a ≤ U - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt ha (Nat.lt_of_le_of_lt (Nat.sub_le U₀ 2) hUU0))
            exact Nat.sub_le_sub_right haU q
          obtain ⟨Q_ex, hQex_sub, hQex_card⟩ := Finset.exists_subset_card_eq hneed
          let Q := Q_prev ∪ Q_ex
          have hQdisj : Disjoint Q_prev Q_ex := by
            rw [Finset.disjoint_left]; intro u h1 h2
            have := (Finset.mem_filter.mp h1).2.2
            have := (Finset.mem_filter.mp (hQex_sub h2)).2.1; omega
          have hQ_card : Q.card = a := by rw [Finset.card_union_of_disjoint hQdisj, hQp_card, hQex_card]; omega
          have hu₁Q : u₁ ∉ Q := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · have := (Finset.mem_filter.mp h1).2.2; simp [u₁] at this
            · have := (Finset.mem_filter.mp (hQex_sub h2)).2.1; simp [u₁] at this
          let Tset : Finset (User U V) := R₁.image (fun v => (u₁, v)) ∪ Q.biUnion (fun u => (C_u u).image (fun v => (u, v)))
          have hJ_sub_T : J ⊆ Tset := fun ⟨u, v⟩ huv => by
            have hcnt := hJcnt u
            have hv_in : v ∈ J_u u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
            have hpos : 0 < (J_u u).card := Finset.card_pos.mpr ⟨v, hv_in⟩
            by_cases hlt : u.1 < q
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨u, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hlt⟩),
                 Finset.mem_image.mpr ⟨v, hJu_sub u hv_in, rfl⟩⟩)
            · by_cases heq : u.1 = q
              · have hu_eq : u = u₁ := Fin.ext heq; subst hu_eq
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv_in, rfl⟩)
              · change (J_u u).card = _ at hcnt; simp only [hlt, heq, ↓reduceIte] at hcnt; omega
          obtain ⟨tStar, htStar, ht_lb⟩ :=
            lem_unimodular_single_user_lb S hadm hval u₁ Q hQ_card hu₁Q C_u hCu R₁ hR1_sub hR1_card
          have ht_notJ : tStar ∉ J := fun h => (Finset.mem_sdiff.mp htStar).2 (hJ_sub_T h)
          have ht_rel : tStar.1 = u₁ := by
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp htStar).1 with ⟨_, _, hv⟩; exact (Prod.mk.inj hv.symm).1
          have hcond := rvHc_Z_sub_mono_cond S (S.Z_rv tStar) hJ_sub_T
          exact ⟨tStar, ht_rel, ht_notJ, by rw [ite_eq_right hmsw]; exact ht_lb.trans hcond⟩
      obtain ⟨tStar, ht_rel, ht_notJ, ht_lb⟩ := hstep_ex
      have hcr : rvH S.dist (S.Z_sub (insert tStar J)) =
          rvH S.dist (S.Z_sub J) + rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
        let e : (∀ j : (insert tStar J : Finset (User U V)), S.ZType j.1) ≃
            (S.ZType tStar × (∀ j : J, S.ZType j.1)) :=
          { toFun := fun f => (f ⟨tStar, Finset.mem_insert_self tStar J⟩, fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
            invFun := fun p ⟨j, hj⟩ => if h : tStar = j then h ▸ p.1 else p.2 ⟨j, (Finset.mem_insert.mp hj).resolve_left (Ne.symm h)⟩
            left_inv := fun f => by
              funext ⟨j, hj⟩; dsimp only; split_ifs with h
              · subst h; rfl
              · rfl
            right_inv := fun ⟨_, _⟩ => by
              refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
              have hne : tStar ≠ j := fun h => ht_notJ (h ▸ hj); simp [hne] }
        have he := rvH_equiv S.dist (S.Z_sub (insert tStar J)) e
        have hfn_e : (fun ω => e (S.Z_sub (insert tStar J) ω)) = (fun ω => (S.Z_rv tStar ω, S.Z_sub J ω)) := rfl
        rw [hfn_e] at he; unfold rvHc; linarith
      refine ⟨insert tStar J, by rw [Finset.card_insert_of_notMem ht_notJ, hJcard], ?_, ?_, ?_⟩
      · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hJ'
        · rw [ht_rel]; exact hq_lt
        · exact hJrel i hJ'
      · intro u
        have hdiv_step : ((m + 1) / (r + 1) = if s = r then q + 1 else q) ∧
            ((m + 1) % (r + 1) = if s = r then 0 else s + 1) := by
          have hdm := Nat.div_add_mod m (r + 1)
          by_cases hsr : s = r
          · rw [ite_eq_left hsr, ite_eq_left hsr]
            have hm1 : m + 1 = (q + 1) * (r + 1) := by
              have hdm' : (r + 1) * q + s = m := hdm
              rw [hsr] at hdm'; ring_nf at hdm' ⊢; omega
            exact ⟨by rw [hm1, Nat.mul_div_cancel _ (Nat.succ_pos r)], by rw [hm1, Nat.mul_mod_left]⟩
          · rw [ite_eq_right hsr, ite_eq_right hsr]
            have hm1 : m + 1 = (r + 1) * q + (s + 1) := by
              have hdm' : (r + 1) * q + s = m := hdm; omega
            have hs1 : s + 1 < r + 1 := by omega
            exact ⟨by rw [hm1, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt hs1, add_zero],
                   by rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1]⟩
        by_cases hu : u = u₁
        · subst hu
          have hfilt : (Finset.univ.filter fun v : Fin V => (u₁, v) ∈ insert tStar J) = insert tStar.2 (J_u u₁) := by
            ext v; simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro (h | h)
              · left; exact (Prod.mk.inj h).2
              · right; exact h
            · rintro (rfl | h)
              · left; exact Prod.ext ht_rel.symm rfl
              · right; exact h
          have hv_not : tStar.2 ∉ J_u u₁ := fun h => ht_notJ (by
            have := (Finset.mem_filter.mp h).2; rwa [← ht_rel, Prod.mk.eta] at this)
          rw [hfilt, Finset.card_insert_of_notMem hv_not, hJu1_card, hdiv_step.1, hdiv_step.2]
          by_cases hsr : s = r <;> simp [u₁, hsr]
        · have hfilt : (Finset.univ.filter fun v : Fin V => (u, v) ∈ insert tStar J) = J_u u := by
            ext v; simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h => h.resolve_left (fun heq => hu ((Prod.mk.inj heq).1.trans ht_rel)), Or.inr⟩
          rw [hfilt, hJcnt u, hdiv_step.1, hdiv_step.2]
          have hu_ne : u.1 ≠ q := fun h => hu (Fin.ext h)
          by_cases hsr : s = r
          · simp only [hsr, ↓reduceIte]
            by_cases hlt : u.1 < q
            · have h1 : u.1 < q + 1 := by omega
              simp [hlt, h1]
            · have h1 : ¬ u.1 < q + 1 := by omega
              by_cases h2 : u.1 = q + 1 <;> simp [hlt, hu_ne, h1, h2]
          · simp only [hsr, hu_ne, ↓reduceIte]
      · by_cases hmsw : m < tauRSw V₀ T
        · rw [if_pos hmsw] at ht_lb
          have h1 : min (m + 1) (tauRSw V₀ T) = m + 1 := Nat.min_eq_left (by omega)
          have h2 : min m (tauRSw V₀ T) = m := Nat.min_eq_left (by omega)
          rw [h1, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
          rw [h2, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hJH
          push_cast; linarith
        · rw [if_neg hmsw] at ht_lb
          have h1 : min (m + 1) (tauRSw V₀ T) = tauRSw V₀ T := Nat.min_eq_right (by omega)
          have h2 : min m (tauRSw V₀ T) = tauRSw V₀ T := Nat.min_eq_right (by omega)
          rw [h1]; rw [h2] at hJH
          have hsub_eq : m + 1 - tauRSw V₀ T = (m - tauRSw V₀ T) + 1 := by omega
          rw [hsub_eq]; push_cast; linarith
  obtain ⟨J₀, hJ0_card, hJ0_rel, hJ0_cnt, hJ0_H⟩ := hphase1 (tauR V₀ T) le_rfl
  have htau_le : tauRSw V₀ T ≤ tauR V₀ T := min_le_min le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [Nat.min_eq_right htau_le] at hJ0_H
  -- Embed J₀ into U₀-cluster decoding set F = B₀ × C_u!
  let B₀ : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < U₀
  have hB₀_card : B₀.card = U₀ := by rw [card_fin_range_filter 0 U₀ (by omega) (by omega)]; omega
  let J0_u : Fin U → Finset (Fin V) := fun u => Finset.univ.filter fun v : Fin V => (u, v) ∈ J₀
  have hJ0u_le : ∀ u, (J0_u u).card ≤ V₀ := fun u => by
    have hcnt := hJ0_cnt u; change (J0_u u).card = _ at hcnt
    have hmod : tauR V₀ T % (r + 1) < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
    split_ifs at hcnt <;> dsimp [r] at * <;> omega
  have hex_Cu : ∀ u : Fin U, ∃ Cu : Finset (Fin V), J0_u u ⊆ Cu ∧ Cu.card = V₀ := fun u => by
    have hrem : V₀ - (J0_u u).card ≤ (Finset.univ \ J0_u u : Finset (Fin V)).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := hJ0u_le u; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
    exact ⟨J0_u u ∪ E, Finset.subset_union_left,
      by rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hEsub), hEcard]
         have := hJ0u_le u; omega⟩
  choose C_u hJ0u_sub hCu using hex_Cu
  let F := decodingSet B₀ C_u
  have hJ0_F : J₀ ⊆ F := fun ⟨u, v⟩ huv => by
    have hu := hJ0_rel (u, v) huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩,
      hJ0u_sub u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)⟩
  have hFcard : F.card = U₀ * V₀ := by
    have hbi : F = B₀.biUnion (fun u => (C_u u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp only [F, decodingSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hu, hv⟩ => ⟨u, hu, v, hv, rfl, rfl⟩, fun ⟨_, hu, _, hv, rfl, rfl⟩ => ⟨hu, hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu]
      rw [Finset.sum_const, smul_eq_mul, hB₀_card]
    · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hZ_split : ∀ (JT : Finset (User U V)),
      rvH S.dist S.ZSigma_rv = rvH S.dist (S.Z_sub JT) + rvHc S.dist S.ZSigma_rv (S.Z_sub JT) := fun JT => by
    have hdet : rvHc S.dist (S.Z_sub JT) S.ZSigma_rv = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ (fun z i => S.keyAssign i.1 z) fun _ => rfl
    unfold rvHc at hdet ⊢
    have hsw := rvH_pair_comm S.dist S.ZSigma_rv (S.Z_sub JT)
    linarith
  have hRS_eq : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
  have hfinal_U : ∀ (JT : Finset (User U V)), JT ⊆ F → JT.card = T →
      (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvHc S.dist S.ZSigma_rv (S.Z_sub JT) := fun JT hJTF hJTcard => by
    have hne : ∀ u : Fin U, (cluster u \ JT).Nonempty := fun u => by
      have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu u]; simp; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨(u, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩⟩
      intro hmem; exact hv (Finset.mem_filter.mp (hJTF hmem)).2.2
    exact (S.lem_round1_UL_bounds hadm hval (fun _ => Finset.univ) (fun _ => by simp; omega)
      JT (by omega) hne).2.2
  -- Final V₀ = 1 upgrade: H(Z_Σ | Z_{JT}) ≥ d_eff * L * log₂ q!
  have hfinal_deff : ∀ (JT : Finset (User U V)), JT ⊆ F → JT.card = T →
      d_eff * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvHc S.dist S.ZSigma_rv (S.Z_sub JT) := fun JT hJTF hJTcard => by
    dsimp only [d_eff]; split_ifs with hV1
    · rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]
      refine max_le (hfinal_U JT hJTF hJTcard) ?_
      -- Placement II on B_un = {u ∈ B₀ | ∀ v ∈ C_u u, (u, v) ∉ JT} (size k = h)!
      let B_un : Finset (Fin U) := B₀.filter fun u => ∀ v ∈ C_u u, (u, v) ∉ JT
      have hBun_card : B_un.card = hParam U₀ V₀ T := by
        have hbi : F \ JT = B_un.biUnion (fun u => (C_u u).image (fun v => (u, v))) := by
          ext ⟨u, v⟩; simp only [Finset.mem_sdiff, F, decodingSet, B_un, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hu, hv⟩, hnot⟩
            refine ⟨u, ⟨hu, fun v' hv' => ?_⟩, v, hv, rfl, rfl⟩
            have : v' = v := (Finset.card_le_one (s := C_u u)).mp (by rw [hCu u, hV1]) v' hv' v hv
            rwa [this]
          · rintro ⟨_, ⟨hu, hall⟩, _, hv, rfl, rfl⟩; exact ⟨⟨hu, hv⟩, hall _ hv⟩
        have hcard1 : (F \ JT).card = B_un.card := by
          rw [hbi, Finset.card_biUnion]
          · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu, hV1]
            simp
          · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJTF, hFcard, hJTcard] at hcard1
        have hh_eq : hParam U₀ V₀ T = U₀ * V₀ - T := by unfold hParam aParam; rw [hV1]; simp
        omega
      have hk_eq_h : (kParam U₀ V₀ T : ℝ) = (hParam U₀ V₀ T : ℝ) := by
        have : kParam U₀ V₀ T = hParam U₀ V₀ T := by unfold kParam hParam aParam; rw [hV1]; simp
        exact_mod_cast this
      rw [show k = (hParam U₀ V₀ T : ℝ) from hk_eq_h]
      have hne : ∀ u : Fin U, (cluster u \ JT).Nonempty := fun u => by
        have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu u]; simp; omega
        obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨(u, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩⟩
        intro hmem; exact hv (Finset.mem_filter.mp (hJTF hmem)).2.2
      exact lem_ZSigma_lb_placementII S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u) JT hJTcard hne
        B_un (Finset.filter_subset _ _) hBun_card
        (fun u hu => by
          rw [Finset.disjoint_left]; intro i hi hT'
          rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
          exact (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp (hJTF hT')).2.2 hT')
        (fun u hu v hv => by
          simp only [Finset.mem_sdiff, B_un, Finset.mem_filter, not_and, not_forall, Classical.not_not] at hu
          obtain ⟨v', hv', hmem⟩ := hu.2 hu.1
          have : v = v' := (Finset.card_le_one (s := C_u u)).mp (by rw [hCu u, hV1]) v hv v' hv'
          rwa [this])
    · exact hfinal_U JT hJTF hJTcard
  -- Phase 2a (unconditional): extend J₀ to JT of size T, each step adds ≥ L * log₂ q!
  have hRS_uncond : (U : ℝ) + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T S.xRate S.yRate +
      ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
      ((T - tauR V₀ T : ℕ) : ℝ) ≤ S.R_Sigma := by
    have hphase2 : ∀ m ≤ T - tauR V₀ T,
        ∃ J : Finset (User U V), J ⊆ F ∧ J.card = tauR V₀ T + m ∧
          ((tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T S.xRate S.yRate +
            ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate + (m : ℝ)) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvH S.dist (S.Z_sub J) := by
      intro m hm
      induction m with
      | zero => exact ⟨J₀, hJ0_F, by rw [hJ0_card, add_zero], by simpa using hJ0_H⟩
      | succ m ih =>
        obtain ⟨J, hJF, hJcard, hJH⟩ := ih (by omega)
        have hlt : J.card < F.card := by
          rw [hJcard, hFcard]
          have : tauR V₀ T ≤ T := Nat.min_le_left _ _
          have : T < U₀ * V₀ := Nat.lt_of_lt_of_le hT (Nat.mul_le_mul_right V₀ (Nat.sub_le U₀ 1))
          omega
        obtain ⟨tStar, htF, ht_notJ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hstep := lem_Zi_given_ZJ_ge_L S hadm hval J (by omega) tStar ht_notJ
        have hcr : rvH S.dist (S.Z_sub (insert tStar J)) =
            rvH S.dist (S.Z_sub J) + rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
          let e : (∀ j : (insert tStar J : Finset (User U V)), S.ZType j.1) ≃
              (S.ZType tStar × (∀ j : J, S.ZType j.1)) :=
            { toFun := fun f => (f ⟨tStar, Finset.mem_insert_self tStar J⟩, fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
              invFun := fun p ⟨j, hj⟩ => if h : j = tStar then h ▸ p.1 else p.2 ⟨j, (Finset.mem_insert.mp hj).resolve_left h⟩
              left_inv := fun f => by
                funext ⟨j, hj⟩; dsimp only; split_ifs with h
                · subst h; rfl
                · rfl
              right_inv := fun ⟨_, _⟩ => by
                refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
                have hne : j ≠ tStar := fun h => ht_notJ (h ▸ hj); simp [hne] }
          have he := rvH_equiv S.dist (S.Z_sub (insert tStar J)) e
          have hfn_e : (fun ω => e (S.Z_sub (insert tStar J) ω)) = (fun ω => (S.Z_rv tStar ω, S.Z_sub J ω)) := rfl
          rw [hfn_e] at he; unfold rvHc; linarith
        refine ⟨insert tStar J, Finset.insert_subset htF hJF,
          by rw [Finset.card_insert_of_notMem ht_notJ, hJcard]; omega, ?_⟩
        push_cast; linarith
    obtain ⟨JT, hJTF, hJTcard, hJTH⟩ := hphase2 (T - tauR V₀ T) le_rfl
    have hT_eq : tauR V₀ T + (T - tauR V₀ T) = T := Nat.add_sub_of_le (Nat.min_le_left _ _)
    rw [hT_eq] at hJTcard
    have hU_ge := hfinal_U JT hJTF hJTcard
    have hsp := hZ_split JT
    nlinarith
  -- Phase 2b (R_{X_1} slack): each of the T - tauR steps adds ≥ max(1 + δ/k, (d + 1 - eps_x)/k) * L * log₂ q!
  have hRS_rx1 : d_eff + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T S.xRate S.yRate +
      ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
      ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + δ / k) (((dParam U V : ℝ) + 1 - eps_x) / k) ≤ S.R_Sigma := by
    have hphase2 : ∀ m ≤ T - tauR V₀ T,
        ∃ J : Finset (User U V), J ⊆ F ∧ J.card = tauR V₀ T + m ∧
          ((tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T S.xRate S.yRate +
            ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
            (m : ℝ) * max (1 + δ / k) (((dParam U V : ℝ) + 1 - eps_x) / k)) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvH S.dist (S.Z_sub J) := by
      intro m hm
      induction m with
      | zero => exact ⟨J₀, hJ0_F, by rw [hJ0_card, add_zero], by simpa using hJ0_H⟩
      | succ m ih =>
        obtain ⟨J, hJF, hJcard, hJH⟩ := ih (by omega)
        have hrem_ge : T - J.card ≤ (F \ J).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJF, hFcard, hJcard]
          have : tauR V₀ T ≤ T := Nat.min_le_left _ _
          have : T < U₀ * V₀ := Nat.lt_of_lt_of_le hT (Nat.mul_le_mul_right V₀ (Nat.sub_le U₀ 1))
          omega
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem_ge
        let Tset := J ∪ E
        have hTsub : Tset ⊆ F := Finset.union_subset hJF (hEsub.trans Finset.sdiff_subset)
        have hTcard : Tset.card = T := by
          rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hEsub), hEcard]; omega
        have hUV := lem_XZF_lb_U_V S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u) Tset hTsub (by omega)
        have hrec := lem_recon_strong S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u) Tset hTsub
        have hcmi := thm_cluster_mi_part1 S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u) Tset hTsub (by omega)
        rw [hTcard] at hrec
        have hsum_le_F : ∑ u ∈ B₀, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
            ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
          have h1 : ∀ u ∈ B₀, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
              ∑ i ∈ (C_u u).image (fun v => (u, v)) \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := fun u _ =>
            rvHc_restrict_subadd S.dist S.Z_rv _ (S.Z_sub Tset)
          have hbi : F \ Tset = B₀.biUnion (fun u => (C_u u).image (fun v => (u, v)) \ Tset) := by
            ext ⟨u, v⟩; simp only [Finset.mem_sdiff, F, decodingSet, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨⟨hu, hv⟩, hnot⟩ => ⟨u, hu, ⟨v, hv, rfl, rfl⟩, hnot⟩,
                   fun ⟨_, hu, ⟨_, hv, rfl, rfl⟩, hnot⟩ => ⟨⟨hu, hv⟩, hnot⟩⟩
          rw [hbi, Finset.sum_biUnion]
          · exact Finset.sum_le_sum h1
          · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
        have hd_lb : (dParam U V : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
          unfold dParam; push_cast; rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]; exact max_le hUV.1 hUV.2
        have hkd_lb : (k + δ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
          let B_rem : Finset (Fin U) := B₀.filter fun u => ∃ v ∈ C_u u, (u, v) ∉ Tset
          have hfull : ∀ u ∈ B₀ \ B_rem, ∀ v ∈ C_u u, (u, v) ∈ Tset := fun u hu v hv => by
            simp only [Finset.mem_sdiff, B_rem, Finset.mem_filter, not_and, not_exists, Classical.not_not] at hu
            exact hu.2 hu.1 v hv
          have hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty := fun u => by
            have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu u]; simp; omega
            obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            refine ⟨(u, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩⟩
            intro hmem; exact hv (Finset.mem_filter.mp (hTsub hmem)).2.2
          let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B₀
          have hsum := lem_round2_residual_sum S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u)
            Tset hTcard hne B_rem (Finset.filter_subset _ _) hfull
          let P : AdmissiblePattern U U₀ V V₀ :=
            { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
              B := B₀, hB := by omega
              C_u := C_u, hC_sub := fun _ _ => Finset.subset_univ _, hC_card := fun u _ => by rw [hCu u]
              D := B₀, hD_sub := Finset.Subset.refl _, hD_card := by omega }
          have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
          have hterm : ∀ u ∈ B_rem,
              (((C_u u).image (fun v => (u, v)) \ Tset).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
                rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => ((fun i => S.X1_rv i ω), S.K_T Tset ω)) ≤
              rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := fun u hu => by
            have h := lem_cluster_key_given_ZT_ge S hadm hval P u (Finset.mem_filter.mp hu).1 Tset (by omega)
            rwa [hPA] at h
          have hsum_ge := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_ge
          have hnat : ∑ u ∈ B_rem, ((C_u u).image (fun v => (u, v)) \ Tset).card = kParam U₀ V₀ T := by
            have hbi : F \ Tset = B_rem.biUnion (fun u => (C_u u).image (fun v => (u, v)) \ Tset) := by
              ext ⟨u, v⟩; simp only [Finset.mem_sdiff, F, decodingSet, B_rem, Finset.mem_biUnion,
                Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
              exact ⟨fun ⟨⟨hu, hv⟩, hnot⟩ => ⟨u, ⟨hu, ⟨v, hv, hnot⟩⟩, ⟨v, hv, rfl, rfl⟩, hnot⟩,
                     fun ⟨_, ⟨hu, _⟩, ⟨_, hv, rfl, rfl⟩, hnot⟩ => ⟨⟨hu, hv⟩, hnot⟩⟩
            rw [← Finset.card_biUnion]
            · rw [← hbi, Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hFcard, hTcard]; rfl
            · intro u₁ _ u₂ _ hne'; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro x hx1 hx2
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
              exact hne' (Prod.mk.inj heq).1.symm
          have hcard_sum : (∑ u ∈ B_rem, (((C_u u).image (fun v => (u, v)) \ Tset).card : ℝ)) = k := by
            rw [← Nat.cast_sum, hnat]
          rw [hcard_sum] at hsum_ge
          have hsub_sum : ∑ u ∈ B_rem, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
              ∑ u ∈ B₀, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => rvHc_nonneg _ _ _
          linarith
        have hsum_lb : max (k + δ) ((dParam U V : ℝ) + 1 - eps_x) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
          rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]; exact max_le hkd_lb (by linarith)
        have hFT_card : (F \ Tset).card = kParam U₀ V₀ T := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hFcard, hTcard]; rfl
        have hFT_ne : (F \ Tset).Nonempty := Finset.card_pos.mp (by rw [hFT_card, ← hL0]; omega)
        have hmax_eq : max (1 + δ / k) (((dParam U V : ℝ) + 1 - eps_x) / k) =
            max (k + δ) ((dParam U V : ℝ) + 1 - eps_x) / k := by
          rw [show 1 + δ / k = (k + δ) / k by field_simp [ne_of_gt hk_pos]]
          exact le_antisymm
            (max_le (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hk_pos))
              (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hk_pos)))
            ((div_le_iff₀ hk_pos).mpr (max_le
              ((div_le_iff₀ hk_pos).mp (le_max_left _ _)) ((div_le_iff₀ hk_pos).mp (le_max_right _ _))))
        have hex : ∃ t ∈ F \ Tset,
            max (1 + δ / k) (((dParam U V : ℝ) + 1 - eps_x) / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
              rvHc S.dist (S.Z_rv t) (S.Z_sub Tset) := by
          by_contra hno; push Not at hno
          have hlt := Finset.sum_lt_sum_of_nonempty hFT_ne hno
          rw [Finset.sum_const, nsmul_eq_mul, hFT_card, hmax_eq] at hlt
          have hcancel : k * ((max (k + δ) ((dParam U V : ℝ) + 1 - eps_x) / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
              max (k + δ) ((dParam U V : ℝ) + 1 - eps_x) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
            field_simp [ne_of_gt hk_pos]
          linarith
        obtain ⟨tStar, htStar, ht_lb⟩ := hex
        have htF : tStar ∈ F := (Finset.mem_sdiff.mp htStar).1
        have ht_notJ : tStar ∉ J := fun h => (Finset.mem_sdiff.mp htStar).2 (Finset.mem_union_left E h)
        have hcond := rvHc_Z_sub_mono_cond S (S.Z_rv tStar) (Finset.subset_union_left : J ⊆ Tset)
        have hcr : rvH S.dist (S.Z_sub (insert tStar J)) =
            rvH S.dist (S.Z_sub J) + rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
          let e : (∀ j : (insert tStar J : Finset (User U V)), S.ZType j.1) ≃
              (S.ZType tStar × (∀ j : J, S.ZType j.1)) :=
            { toFun := fun f => (f ⟨tStar, Finset.mem_insert_self tStar J⟩, fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
              invFun := fun p ⟨j, hj⟩ => if h : tStar = j then h ▸ p.1 else p.2 ⟨j, (Finset.mem_insert.mp hj).resolve_left (Ne.symm h)⟩
              left_inv := fun f => by
                funext ⟨j, hj⟩; dsimp only; split_ifs with h
                · subst h; rfl
                · rfl
              right_inv := fun ⟨_, _⟩ => by
                refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
                have hne : tStar ≠ j := fun h => ht_notJ (h ▸ hj); simp [hne] }
          have he := rvH_equiv S.dist (S.Z_sub (insert tStar J)) e
          have hfn_e : (fun ω => e (S.Z_sub (insert tStar J) ω)) = (fun ω => (S.Z_rv tStar ω, S.Z_sub J ω)) := rfl
          rw [hfn_e] at he; unfold rvHc; linarith
        refine ⟨insert tStar J, Finset.insert_subset htF hJF,
          by rw [Finset.card_insert_of_notMem ht_notJ, hJcard]; omega, ?_⟩
        push_cast; linarith
    obtain ⟨JT, hJTF, hJTcard, hJTH⟩ := hphase2 (T - tauR V₀ T) le_rfl
    have hT_eq : tauR V₀ T + (T - tauR V₀ T) = T := Nat.add_sub_of_le (Nat.min_le_left _ _)
    rw [hT_eq] at hJTcard
    have hdeff := hfinal_deff JT hJTF hJTcard
    have hsp := hZ_split JT
    nlinarith
  exact ⟨hRZ_lb, hRS_uncond, hRS_rx1⟩

/-- **Theorem 4, Part 1 (Colluder-Switching converse on `R_star` for `a ≥ 1`, Eqs. 25–26)**. -/
theorem thm_switching_part1 (hadm : Admissible U U₀ V V₀ T) (ha1 : 1 ≤ aParam V₀ T)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ T) :
    let d_eff : ℝ := if V₀ = 1 then max (U : ℝ) ((V : ℝ) + 1 / (kParam U₀ V₀ T : ℝ)) else (U : ℝ)
    B_r_sw U U₀ V₀ T (p 2) (p 3) ≤ p 4 ∧
    (U : ℝ) + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T (p 2) (p 3) +
        ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T (p 2) (p 3) +
        ((T - tauR V₀ T : ℕ) : ℝ) ≤ p 5 ∧
    (p 0 = 1 →
      d_eff + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T (p 2) (p 3) +
        ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T (p 2) (p 3) +
        ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + 1 / (kParam U₀ V₀ T : ℝ))
          (((dParam U V : ℝ) + 1) / (kParam U₀ V₀ T : ℝ)) ≤ p 5) := by
  have ⟨_, _, _, _, _⟩ := hadm
  have ⟨_, hr, _, hh, _, hL0, _, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  intro d_eff
  have hVr_pos : (0 : ℝ) < ((V₀ - rParam V₀ T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (kParam U₀ V₀ T : ℝ) := Nat.cast_pos.mpr (by rw [← hL0]; omega)
  have hanti_Bxy : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) →
      B_r_xy U U₀ V₀ T (q 2) (q 3) ≤ B_r_xy U U₀ V₀ T (q' 2) (q' 3) := fun q' q h => by
    unfold B_r_xy posPart yEff
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max_left 0 ?_) (Nat.cast_nonneg _))) (le_of_lt hVr_pos)
    have hm := min_le_min (h 3) (mul_le_mul_of_nonneg_left (h 2) (Nat.cast_nonneg (α := ℝ) V₀))
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (hParam U₀ V₀ T - 1))
    linarith
  have hanti_Bsw : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) →
      B_r_sw U U₀ V₀ T (q 2) (q 3) ≤ B_r_sw U U₀ V₀ T (q' 2) (q' 3) := fun q' q h => by
    unfold B_r_sw epsCut posPart yEff uEff
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (max_le_max_left 0 ?_)) (le_of_lt hVr_pos)
    have hmy := min_le_min (h 3) (mul_le_mul_of_nonneg_left (h 2) (Nat.cast_nonneg (α := ℝ) V₀))
    have hmu := min_le_min (h 3) (mul_le_mul_of_nonneg_left (h 2) (Nat.cast_nonneg (α := ℝ) (V₀ - rParam V₀ T)))
    have h1 := mul_le_mul_of_nonneg_left hmy (Nat.cast_nonneg (α := ℝ) (hParam U₀ V₀ T - 1))
    have hΔ : max 0 (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * min (q 3) ((V₀ : ℝ) * q 2)) ≤
        max 0 (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * min (q' 3) ((V₀ : ℝ) * q' 2)) :=
      max_le_max_left 0 (by linarith)
    have hε : max 0 (((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * min (q' 3) ((V₀ : ℝ) * q' 2) +
          min (q' 3) (((V₀ - rParam V₀ T : ℕ) : ℝ) * q' 2) - 1) ≤
        max 0 (((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * min (q 3) ((V₀ : ℝ) * q 2) +
          min (q 3) (((V₀ - rParam V₀ T : ℕ) : ℝ) * q 2) - 1) :=
      max_le_max_left 0 (by linarith)
    have hU := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg (α := ℝ) U)
    linarith
  have hcont_yEff : Continuous (fun q : Fin 6 → ℝ => yEff V₀ (q 2) (q 3)) := by
    unfold yEff
    have hV2 : Continuous (fun q : Fin 6 → ℝ => (V₀ : ℝ) * q 2) := continuous_const.mul (continuous_apply 2)
    exact (continuous_apply 3).min hV2
  have hcont_uEff : Continuous (fun q : Fin 6 → ℝ => uEff V₀ T (q 2) (q 3)) := by
    unfold uEff
    have hVr2 : Continuous (fun q : Fin 6 → ℝ => ((V₀ - rParam V₀ T : ℕ) : ℝ) * q 2) := continuous_const.mul (continuous_apply 2)
    exact (continuous_apply 3).min hVr2
  have hcont_Bxy : Continuous (fun q : Fin 6 → ℝ => B_r_xy U U₀ V₀ T (q 2) (q 3)) := by
    unfold B_r_xy posPart
    exact (continuous_const.add (continuous_const.mul (continuous_const.max
      (continuous_const.sub (continuous_const.mul hcont_yEff))))).div_const _
  have hcont_Bsw : Continuous (fun q : Fin 6 → ℝ => B_r_sw U U₀ V₀ T (q 2) (q 3)) := by
    unfold B_r_sw epsCut posPart
    have h1 : Continuous (fun q : Fin 6 → ℝ => max (0 : ℝ) (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ (q 2) (q 3))) :=
      continuous_const.max (continuous_const.sub (continuous_const.mul hcont_yEff))
    have h2 : Continuous (fun q : Fin 6 → ℝ => max (0 : ℝ) (((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ (q 2) (q 3) + uEff V₀ T (q 2) (q 3) - 1)) :=
      continuous_const.max (((continuous_const.mul hcont_yEff).add hcont_uEff).sub continuous_const)
    exact (continuous_const.add (continuous_const.max ((continuous_const.mul h1).sub h2))).div_const _
  have h1 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 4 - B_r_sw U U₀ V₀ T (q 2) (q 3))
    ((continuous_apply 4).sub hcont_Bsw)
    (fun q' q h => by linarith [h 4, hanti_Bsw q' q h])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_switching_bounds S hadm hval ha1).1; dsimp [Scheme.rateTuple] at *; linarith) p hp
  have h2 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 5 - ((U : ℝ) + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T (q 2) (q 3) +
      ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T (q 2) (q 3) + ((T - tauR V₀ T : ℕ) : ℝ)))
    ((continuous_apply 5).sub (((continuous_const.add (continuous_const.mul hcont_Bsw)).add
      (continuous_const.mul hcont_Bxy)).add continuous_const))
    (fun q' q h => by
      have hm1 := mul_le_mul_of_nonneg_left (hanti_Bsw q' q h) (Nat.cast_nonneg (α := ℝ) (tauRSw V₀ T))
      have hm2 := mul_le_mul_of_nonneg_left (hanti_Bxy q' q h) (Nat.cast_nonneg (α := ℝ) (tauR V₀ T - tauRSw V₀ T))
      linarith [h 5])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_switching_bounds S hadm hval ha1).2.1; dsimp [Scheme.rateTuple] at *; linarith) p hp
  refine ⟨by linarith, by linarith, fun hRX => ?_⟩
  let epsFn : (Fin 6 → ℝ) → ℝ := fun q => ((U * V - T : ℕ) : ℝ) * (q 0 - 1)
  let δFn : (Fin 6 → ℝ) → ℝ := fun q => posPart (1 - epsFn q)
  let deffFn : (Fin 6 → ℝ) → ℝ := fun q => if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q / (kParam U₀ V₀ T : ℝ)) else (U : ℝ)
  have hcont_deff : Continuous deffFn := by
    change Continuous (fun q => if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q / (kParam U₀ V₀ T : ℝ)) else (U : ℝ))
    by_cases hV1 : V₀ = 1
    · simp_rw [ite_eq_left hV1]
      have hcont_eps : Continuous epsFn := continuous_const.mul ((continuous_apply 0).sub continuous_const)
      have hcont_δ : Continuous δFn := continuous_const.max (continuous_const.sub hcont_eps)
      exact continuous_const.max (continuous_const.add (hcont_δ.div_const _))
    · simp_rw [ite_eq_right hV1]; exact continuous_const
  have h3 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 5 - (deffFn q + (tauRSw V₀ T : ℝ) * B_r_sw U U₀ V₀ T (q 2) (q 3) +
      ((tauR V₀ T - tauRSw V₀ T : ℕ) : ℝ) * B_r_xy U U₀ V₀ T (q 2) (q 3) +
      ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + δFn q / (kParam U₀ V₀ T : ℝ))
        (((dParam U V : ℝ) + 1 - epsFn q) / (kParam U₀ V₀ T : ℝ))))
    (by
      have hcont_eps : Continuous epsFn := continuous_const.mul ((continuous_apply 0).sub continuous_const)
      have hcont_δ : Continuous δFn := continuous_const.max (continuous_const.sub hcont_eps)
      exact (continuous_apply 5).sub (((hcont_deff.add (continuous_const.mul hcont_Bsw)).add
        (continuous_const.mul hcont_Bxy)).add
        (continuous_const.mul ((continuous_const.add (hcont_δ.div_const _)).max
          ((continuous_const.sub hcont_eps).div_const _)))))
    (fun q' q h => by
      have hme : epsFn q' ≤ epsFn q := mul_le_mul_of_nonneg_left (by linarith [h 0]) (Nat.cast_nonneg _)
      have hmd : δFn q ≤ δFn q' := max_le_max_left 0 (by linarith)
      have hdeff : deffFn q ≤ deffFn q' := by
        change (if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q / (kParam U₀ V₀ T : ℝ)) else (U : ℝ)) ≤
          (if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q' / (kParam U₀ V₀ T : ℝ)) else (U : ℝ))
        by_cases hV1 : V₀ = 1
        · rw [ite_eq_left hV1, ite_eq_left hV1]
          exact max_le_max_left _ (add_le_add le_rfl (div_le_div_of_nonneg_right hmd (le_of_lt hk_pos)))
        · rw [ite_eq_right hV1, ite_eq_right hV1]
      have hm1 := mul_le_mul_of_nonneg_left (hanti_Bsw q' q h) (Nat.cast_nonneg (α := ℝ) (tauRSw V₀ T))
      have hm2 := mul_le_mul_of_nonneg_left (hanti_Bxy q' q h) (Nat.cast_nonneg (α := ℝ) (tauR V₀ T - tauRSw V₀ T))
      have hm3 : max (1 + δFn q / (kParam U₀ V₀ T : ℝ)) (((dParam U V : ℝ) + 1 - epsFn q) / (kParam U₀ V₀ T : ℝ)) ≤
          max (1 + δFn q' / (kParam U₀ V₀ T : ℝ)) (((dParam U V : ℝ) + 1 - epsFn q') / (kParam U₀ V₀ T : ℝ)) :=
        max_le_max (add_le_add le_rfl (div_le_div_of_nonneg_right hmd (le_of_lt hk_pos)))
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos))
      have hm4 := mul_le_mul_of_nonneg_left hm3 (Nat.cast_nonneg (α := ℝ) (T - tauR V₀ T))
      linarith [h 5])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_switching_bounds S hadm hval ha1).2.2; dsimp [Scheme.rateTuple, epsFn, δFn, deffFn] at *; linarith) p hp
  have heps0 : epsFn p = 0 := by simp [epsFn, hRX]
  have hδ1 : δFn p = 1 := by simp [δFn, heps0, posPart]
  have hdeff_eq : deffFn p = d_eff := by simp only [deffFn, d_eff, hδ1]
  rw [heps0, hδ1, hdeff_eq, sub_zero] at h3
  linarith

/-- **Theorem 4, Part 2 (Pareto segment, Eq. 27)**:
    Along `(h - 1) * y + (V₀ - r) * x = 1` with `k * x ≥ 1` and `h * y ≥ 1`,
    `ε(x, y) = 0` and `B_r^{sw}(x, y) = 1 / (V₀ - r) + U * x`. -/
theorem thm_switching_pareto (hadm : Admissible U U₀ V V₀ T) {x y : ℝ}
    (hkx : 1 ≤ (kParam U₀ V₀ T : ℝ) * x)
    (hhy : 1 ≤ (hParam U₀ V₀ T : ℝ) * y)
    (hseg : ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y + ((V₀ - rParam V₀ T : ℕ) : ℝ) * x = 1) :
    epsCut U₀ V₀ T x y = 0 ∧
    B_r_sw U U₀ V₀ T x y = 1 / ((V₀ - rParam V₀ T : ℕ) : ℝ) + (U : ℝ) * x := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, _, hLr_pos, _⟩ := admissible_facts hadm
  have hVr_pos : (0 : ℝ) < ((V₀ - rParam V₀ T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh1_pos : (0 : ℝ) < ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_split : (kParam U₀ V₀ T : ℝ) = ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * (V₀ : ℝ) + ((V₀ - rParam V₀ T : ℕ) : ℝ) := by
    have hnat : kParam U₀ V₀ T = (hParam U₀ V₀ T - 1) * V₀ + (V₀ - rParam V₀ T) := by
      unfold kParam hParam at *
      have : (U₀ - aParam V₀ T - 1) * V₀ + V₀ = (U₀ - aParam V₀ T) * V₀ := by
        calc (U₀ - aParam V₀ T - 1) * V₀ + V₀
            = (U₀ - aParam V₀ T - 1 + 1) * V₀ := (Nat.succ_mul _ _).symm
          _ = (U₀ - aParam V₀ T) * V₀ := by rw [Nat.sub_add_cancel (by omega)]
      have : (U₀ - aParam V₀ T) * V₀ + aParam V₀ T * V₀ = U₀ * V₀ := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    exact_mod_cast hnat
  have hy_le : y ≤ (V₀ : ℝ) * x := by
    have hkx' : 1 ≤ ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * ((V₀ : ℝ) * x) + ((V₀ - rParam V₀ T : ℕ) : ℝ) * x := by
      calc (1 : ℝ) ≤ (kParam U₀ V₀ T : ℝ) * x := hkx
        _ = ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * ((V₀ : ℝ) * x) + ((V₀ - rParam V₀ T : ℕ) : ℝ) * x := by rw [hk_split]; ring
    exact le_of_mul_le_mul_left (by linarith) hh1_pos
  have hu_le : ((V₀ - rParam V₀ T : ℕ) : ℝ) * x ≤ y := by
    have hh_sub : (hParam U₀ V₀ T : ℝ) = ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    nlinarith
  have hx_nn : 0 ≤ x := by
    have hk_pos : (0 : ℝ) < (kParam U₀ V₀ T : ℝ) := Nat.cast_pos.mpr (by rw [← hL0]; omega)
    nlinarith
  have heps0 : epsCut U₀ V₀ T x y = 0 := by
    unfold epsCut yEff uEff posPart
    rw [min_eq_left hy_le, min_eq_right hu_le, hseg, sub_self, max_self]
  refine ⟨heps0, ?_⟩
  unfold B_r_sw yEff posPart
  rw [heps0, sub_zero, min_eq_left hy_le]
  have h1sub : 1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y = ((V₀ - rParam V₀ T : ℕ) : ℝ) * x := by linarith
  rw [h1sub, max_eq_right (mul_nonneg (le_of_lt hVr_pos) hx_nn),
    max_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_of_lt hVr_pos) hx_nn))]
  field_simp [ne_of_gt hVr_pos]

/-- **Theorem 4, Part 3 (Corollaries for `V₀ = 1, T ≥ 1` at `y = 1 / k`, Eq. 28)**:
    For every admissible `(U, U₀, V, 1, T)` with `1 ≤ T ≤ U₀ - 2` (`k = U₀ - T ≥ 2`),
    every `p ∈ R_star` with `p 3 = 1 / k` satisfies:
    - `p 4 ≥ 1 + U / k` and `p 5 ≥ U + T * (1 + U / k)` (arbitrary `R_{X_1}, R_{Y_1} ≥ 1`),
    - `p 5 ≥ max(U, V + 1 / k) + T * (1 + U / k)` when `p 0 = 1`. -/
theorem thm_switching_v01 (hadm : Admissible U U₀ V 1 T) (hT1 : 1 ≤ T)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V 1 T) (hy : p 3 = 1 / ((U₀ - T : ℕ) : ℝ)) :
    let k : ℝ := ((U₀ - T : ℕ) : ℝ)
    1 + (U : ℝ) / k ≤ p 4 ∧
    (U : ℝ) + (T : ℝ) * (1 + (U : ℝ) / k) ≤ p 5 ∧
    (p 0 = 1 → max (U : ℝ) ((V : ℝ) + 1 / k) + (T : ℝ) * (1 + (U : ℝ) / k) ≤ p 5) := by
  have ⟨hU0, hUU0, _, hVV0, hT⟩ := hadm
  intro k
  have ha_eq : aParam 1 T = T := Nat.div_one T
  have hr_eq : rParam 1 T = 0 := Nat.mod_one T
  have hh_eq : hParam U₀ 1 T = U₀ - T := by unfold hParam; rw [ha_eq]
  have hk_eq : kParam U₀ 1 T = U₀ - T := by unfold kParam; simp
  have htau_sw : tauRSw 1 T = T := by unfold tauRSw; rw [ha_eq, hr_eq]; simp
  have htau : tauR 1 T = T := by unfold tauR; rw [ha_eq, hr_eq]; simp
  have hk_ge2 : 2 ≤ U₀ - T := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hcuts := thm_comm_achiev_part1 hadm p hp
  have hkx : 1 ≤ k * p 2 := by rw [hk_eq] at hcuts; exact hcuts.2.2.1
  have hx_ge : 1 / k ≤ p 2 := by rw [div_le_iff₀ hk_pos]; linarith
  have hyEff_eq : yEff 1 (p 2) (p 3) = 1 / k := by
    unfold yEff; rw [hy, Nat.cast_one, one_mul, min_eq_left hx_ge]
  have huEff_eq : uEff 1 T (p 2) (p 3) = 1 / k := by
    unfold uEff; rw [hy, hr_eq, Nat.sub_zero, Nat.cast_one, one_mul, min_eq_left hx_ge]
  have heps_eq : epsCut U₀ 1 T (p 2) (p 3) = 0 := by
    unfold epsCut posPart; rw [hyEff_eq, huEff_eq, hh_eq, Nat.cast_sub (by omega), Nat.cast_one]
    have : (k - 1) * (1 / k) + 1 / k - 1 = 0 := by field_simp [ne_of_gt hk_pos]; ring
    rw [this, max_self]
  have hBsw_eq : B_r_sw U U₀ 1 T (p 2) (p 3) = 1 + (U : ℝ) / k := by
    unfold B_r_sw posPart; rw [hyEff_eq, heps_eq, hh_eq, hr_eq, Nat.sub_zero, Nat.cast_one, div_one, sub_zero,
      Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : 1 - (k - 1) * (1 / k) = 1 / k := by field_simp [ne_of_gt hk_pos]; ring
    rw [h1, max_eq_right (div_nonneg zero_le_one (le_of_lt hk_pos)),
      max_eq_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (le_of_lt hk_pos)))]
    ring
  have hsw := thm_switching_part1 hadm (by rw [ha_eq]; exact hT1) p hp
  rw [hBsw_eq, htau_sw, htau, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, add_zero, hk_eq] at hsw
  refine ⟨hsw.1, hsw.2.1, fun hRX => ?_⟩
  have h3 := hsw.2.2 hRX
  simp only [↓reduceIte, zero_mul, add_zero] at h3
  exact h3

end Theorem4Full

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
