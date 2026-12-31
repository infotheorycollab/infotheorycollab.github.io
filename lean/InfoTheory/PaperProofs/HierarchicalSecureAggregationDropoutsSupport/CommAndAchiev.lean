import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Preliminaries

/-!
# Theorem 1 (Part 1) and Time-Sharing: Exact Communication Cuts and Extreme Points

Formalizes:
- **Theorem 1, Part 1 (`thm:comm-achiev`)**: The five communication cuts (Eq. 10) on `R_star`,
  and the exact extreme-point characterization of the `(x, y)` polyhedron (`b ∈ {0, r}`,
  coinciding iff `r = 0`).
- **Time-sharing**: Independent block concatenation `scheme_prod` / `scheme_pow` over a common
  finite field `Fq`, yielding convex combinations in `R_star` (and in `R_real_cl` when user
  key entropies are uniform across all users).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

section CommCuts

variable {U U₀ V V₀ T : ℕ}

set_option maxHeartbeats 400000 in
/-- **Theorem 1, Part 1 (Finite-scheme communication cuts, Eq. 10)**:
    Every valid scheme satisfies `R_{X_1} ≥ 1`, `R_{Y_1} ≥ 1`, `k x ≥ 1`, `h y ≥ 1`,
    and `(h - 1) y + (V₀ - r) x ≥ 1`. -/
theorem scheme_comm_cuts (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) :
    1 ≤ S.R_X1 ∧
    1 ≤ S.R_Y1 ∧
    1 ≤ (kParam U₀ V₀ T : ℝ) * S.xRate ∧
    1 ≤ (hParam U₀ V₀ T : ℝ) * S.yRate ∧
    1 ≤ ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate + ((V₀ - rParam V₀ T : ℕ) : ℝ) * S.xRate := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, _, _, _⟩ := admissible_facts hadm
  have ⟨hRX, hRY⟩ := S.lem_round1_rates_ge_one hadm hval
  -- Construct minimum admissible pattern: B = D = {u : Fin U | u.1 < U₀},
  -- A_u = C_u = {v : Fin V | v.1 < V₀} for all u.
  let B₀ : Finset (Fin U) := Finset.univ.filter fun u : Fin U => u.1 < U₀
  have hB₀_card : B₀.card = U₀ := by
    have hbij : B₀ = (Finset.univ : Finset (Fin U₀)).image (fun u : Fin U₀ => ⟨u.1, by omega⟩) := by
      ext ⟨u, hu⟩
      simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨u, h⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, h⟩; cases h; exact hk
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; ext; exact congrArg (fun z : Fin U => z.1) h
  let Av : Finset (Fin V) := Finset.univ.filter fun v : Fin V => v.1 < V₀
  have hAv_card : Av.card = V₀ := by
    have hbij : Av = (Finset.univ : Finset (Fin V₀)).image (fun v : Fin V₀ => ⟨v.1, by omega⟩) := by
      ext ⟨v, hv⟩
      simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨v, h⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, h⟩; cases h; exact hk
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; ext; exact congrArg (fun z : Fin V => z.1) h
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := fun _ => Av
      hA := fun _ => by omega
      B := B₀
      hB := by omega
      C_u := fun _ => Av
      hC_sub := fun _ _ => Finset.Subset.refl _
      hC_card := fun _ _ => by omega
      D := B₀
      hD_sub := Finset.Subset.refl _
      hD_card := by omega }
  -- Colluder set Tset = ⋃_{u < a} A_u ∪ R_{a} where R_a = {(a, v) | v < r}
  let a := aParam V₀ T
  let r := rParam V₀ T
  let Tset : Finset (User U V) :=
    Finset.univ.filter fun i : User U V => (i.1.1 < a ∧ i.2.1 < V₀) ∨ (i.1.1 = a ∧ i.2.1 < r)
  have hT_sub_A : Tset ⊆ P.A_set := by
    intro ⟨u, v⟩ h
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [AdmissiblePattern.A_set, P, B₀, Av, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨by omega, hv⟩
    · exact ⟨by omega, by omega⟩
  have hT_card : Tset.card = T := by
    let T1 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 < a ∧ i.2.1 < V₀
    let T2 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 = a ∧ i.2.1 < r
    have hTun : Tset = T1 ∪ T2 := by ext i; simp [Tset, T1, T2]
    have hTdisj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [T1, T2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hT1_card : T1.card = a * V₀ := by
      have hbij : T1 = ((Finset.univ : Finset (Fin a × Fin V₀))).image
          (fun p => (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)) := by
        ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨(⟨u, h1⟩, ⟨v, h2⟩), rfl⟩
        · rintro ⟨⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩, h⟩; cases h; exact ⟨hu', hv'⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro p q h; ext
        · exact congrArg (fun x : User U V => x.1.1) h
        · exact congrArg (fun x : User U V => x.2.1) h
    have hT2_card : T2.card = r := by
      have hbij : T2 = (Finset.univ : Finset (Fin r)).image
          (fun v => (⟨a, by omega⟩, ⟨v.1, by omega⟩)) := by
        ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨v, h2⟩, by ext; exact h1.symm; rfl⟩
        · rintro ⟨⟨v', hv'⟩, h⟩; cases h; exact ⟨rfl, hv'⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x y h; ext; exact congrArg (fun z : User U V => z.2.1) h
    rw [hTun, Finset.card_union_of_disjoint hTdisj, hT1_card, hT2_card, hdiv]
  -- Active noncolluding relays B_nc = {u ∈ B₀ | a ≤ u.1} (card h), and strictly untouched B_un = {u ∈ B₀ | a < u.1} (card h - 1)
  let B_nc : Finset (Fin U) := B₀.filter fun u => a ≤ u.1
  let B_un : Finset (Fin U) := B₀.filter fun u => a < u.1
  have hBnc_card : B_nc.card = hParam U₀ V₀ T := by
    have hbij : B_nc = (Finset.univ : Finset (Fin (hParam U₀ V₀ T))).image
        (fun j => ⟨a + j.1, by unfold hParam at *; omega⟩) := by
      ext ⟨u, hu⟩
      simp only [B_nc, B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨u - a, by unfold hParam; dsimp [a] at *; omega⟩, by ext; dsimp; omega⟩
      · rintro ⟨⟨j, hj⟩, h⟩; cases h; exact ⟨by unfold hParam at hj; dsimp [a]; omega, by omega⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; ext; have := congrArg (fun z : Fin U => z.1) h; dsimp at this; omega
  have hBun_card : B_un.card = hParam U₀ V₀ T - 1 := by
    have hbij : B_un = (Finset.univ : Finset (Fin (hParam U₀ V₀ T - 1))).image
        (fun j => ⟨a + 1 + j.1, by unfold hParam at *; omega⟩) := by
      ext ⟨u, hu⟩
      simp only [B_un, B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨u - (a + 1), by unfold hParam; dsimp [a] at *; omega⟩, by ext; dsimp; omega⟩
      · rintro ⟨⟨j, hj⟩, h⟩; cases h; exact ⟨by unfold hParam at hj; dsimp [a]; omega, by omega⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; ext; have := congrArg (fun z : Fin U => z.1) h; dsimp at this; omega
  -- Key lower bound: H(Y2_{B_nc} | Y1_B, K_T) ≥ L * log₂ q
  let Y2_nc : S.Ω → (∀ _ : B_nc, S.Y2Type) := fun ω u => S.Y2_rv u.1 Av P.A_set ω
  have hY2_nc_lb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
      rvHc S.dist Y2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) := by
    -- 1. H(S_A | Y1_B, K_T) = L * log₂ q by Lemma 1 Part 2
    have hpriv := S.lem_round1_server_privacy hadm hval (fun _ => Av) (fun _ => by omega) Tset (by omega)
    -- S_A = sumSet (A \ T) + sumSet (A ∩ T), and (A \ T) is nonempty (contains (a+1, 0))
    have hAne : (P.A_set \ Tset).Nonempty := by
      refine ⟨(⟨a + 1, by omega⟩, ⟨0, by omega⟩), ?_⟩
      simp only [Finset.mem_sdiff, AdmissiblePattern.A_set, P, B₀, Av, Tset,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨by omega, by omega⟩, ?_⟩; omega
    have hSA_ent : rvHc S.dist (S.sumSet P.A_set) (S.K_T Tset) =
        (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) :=
      S.rvHc_sumSet_given_K_T P.A_set Tset hAne
    -- I(S_A; Y1_B | K_T) = 0 from I(W_{M \ T}; Y1_all | K_T) = 0
    have hSA_ind : rvIc S.dist (S.sumSet P.A_set) (S.Y1_B P) (S.K_T Tset) = 0 := by
      let φS : (∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) → (Fin S.L → S.Fq) :=
        fun w l => ∑ i ∈ P.A_set \ Tset,
          if hi : i ∈ Finset.univ \ Tset then w ⟨i, hi⟩ l else 0
      let projB : (Fin U → S.Y1Type) → (∀ _ : B₀, S.Y1Type) := fun y u => y u.1
      have h1 := rvIc_zero_of_comp_left S.dist (S.W_sub (Finset.univ \ Tset)) φS
        (fun ω u => S.Y1_rv u Av ω) (S.K_T Tset) hpriv
      have h2 := rvIc_zero_of_comp_right S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
        (fun ω u => S.Y1_rv u Av ω) projB (S.K_T Tset) h1
      -- S_A = φS(W_{M \ T}) + ∑_{i ∈ Tset} W_i (since Tset ⊆ P.A_set)
      have hSA_eq : ∀ ω, S.sumSet P.A_set ω =
          (fun l => φS (S.W_sub (Finset.univ \ Tset) ω) l +
            ∑ i ∈ Tset, if hi : i ∈ Tset then (S.K_T Tset ω).1 ⟨i, hi⟩ l else 0) := by
        intro ω; funext l
        simp only [Scheme.sumSet, φS, Scheme.W_sub, Scheme.K_T]
        have hs1 : (∑ i ∈ P.A_set \ Tset, if hi : i ∈ Finset.univ \ Tset then ω.1 i l else 0) =
            ∑ i ∈ P.A_set \ Tset, ω.1 i l :=
          Finset.sum_congr rfl fun i hi =>
            dite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩)
        have hs2 : (∑ i ∈ Tset, if hi : i ∈ Tset then ω.1 i l else 0) = ∑ i ∈ Tset, ω.1 i l :=
          Finset.sum_congr rfl fun i hi => dite_eq_left hi
        rw [hs1, hs2, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hT_sub_A]
      have hH_eq : ∀ {β : Type} [Fintype β] (G : S.Ω → β),
          rvHc S.dist (S.sumSet P.A_set) (fun ω => (G ω, S.K_T Tset ω)) =
          rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
            (fun ω => (G ω, S.K_T Tset ω)) := by
        intro β _ G
        let addT : (Fin S.L → S.Fq) × (β × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
            (Fin S.L → S.Fq) := fun t l =>
          t.1 l + ∑ i ∈ Tset, if hi : i ∈ Tset then t.2.2.1 ⟨i, hi⟩ l else 0
        let subT : (Fin S.L → S.Fq) × (β × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
            (Fin S.L → S.Fq) := fun t l =>
          t.1 l - ∑ i ∈ Tset, if hi : i ∈ Tset then t.2.2.1 ⟨i, hi⟩ l else 0
        have hd1 : rvHc S.dist (S.sumSet P.A_set)
            (fun ω => (φS (S.W_sub (Finset.univ \ Tset) ω), (G ω, S.K_T Tset ω))) = 0 :=
          rvHc_eq_zero_of_det S.dist _ _ addT (fun ω => hSA_eq ω)
        have hd2 : rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
            (fun ω => (S.sumSet P.A_set ω, (G ω, S.K_T Tset ω))) = 0 :=
          rvHc_eq_zero_of_det S.dist _ _ subT (fun ω => by funext l; rw [hSA_eq ω]; simp [subT])
        have hcr1 := rvHc_chain_rule S.dist (S.sumSet P.A_set)
          (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (fun ω => (G ω, S.K_T Tset ω))
        have hcr2 := rvHc_chain_rule S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
          (S.sumSet P.A_set) (fun ω => (G ω, S.K_T Tset ω))
        have hsw := rvHc_equiv_left S.dist
          (fun ω => (S.sumSet P.A_set ω, φS (S.W_sub (Finset.univ \ Tset) ω)))
          (Equiv.prodComm _ _) (fun ω => (G ω, S.K_T Tset ω))
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        linarith
      have hA := hH_eq (β := Unit) (fun _ => ())
      have hA1 := rvHc_cond_equiv S.dist (S.sumSet P.A_set) (S.K_T Tset) (Equiv.punitProd _).symm
      have hA2 := rvHc_cond_equiv S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
        (S.K_T Tset) (Equiv.punitProd _).symm
      change rvHc S.dist (S.sumSet P.A_set) (fun ω => ((), S.K_T Tset ω)) =
        rvHc S.dist (S.sumSet P.A_set) (S.K_T Tset) at hA1
      change rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (fun ω => ((), S.K_T Tset ω)) =
        rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (S.K_T Tset) at hA2
      have hB := hH_eq (S.Y1_B P)
      rw [rvIc_eq_sub] at h2 ⊢
      change rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (S.K_T Tset) -
        rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) = 0 at h2
      linarith
    have hSA_given_Y1 : rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) =
        (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
      rw [rvIc_eq_sub] at hSA_ind; linarith
    -- 2. H(S_A | Y2_nc, Y1_B, K_T) = 0 because Y2_D is deterministic given (Y2_nc, K_T)
    have hdetY2D : rvHc S.dist (S.Y2_D P) (fun ω => (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω))) = 0 := by
      let φD : (∀ _ : B_nc, S.Y2Type) ×
          ((∀ _ : B₀, S.Y1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          (∀ _ : B₀, S.Y2Type) := fun t u =>
        if hu : a ≤ u.1.1 then
          t.1 ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu⟩⟩
        else
          S.g2 u.1 Av P.A_set (fun v =>
            have hvT : (u.1, v.1) ∈ Tset := by
              simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
              left; exact ⟨by omega, (Finset.mem_filter.mp v.2).2⟩
            S.f2 (u.1, v.1) (t.2.2.1 ⟨(u.1, v.1), hvT⟩) (t.2.2.2 ⟨(u.1, v.1), hvT⟩) P.A_set)
      refine rvHc_eq_zero_of_det S.dist _ _ φD fun ω => ?_
      funext ⟨u, hu⟩
      simp only [φD, Scheme.Y2_D, Scheme.Y2_rv, P]
      split_ifs with hua
      · rfl
      · rfl
    have hdec := hval.dec P
    have hdec' : rvHc S.dist (S.sumSet P.A_set)
        (fun ω => (S.Y2_D P ω, (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω)))) = 0 := by
      let proj : (∀ _ : B₀, S.Y2Type) × ((∀ _ : B_nc, S.Y2Type) ×
          ((∀ _ : B₀, S.Y1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) →
          ((∀ _ : B₀, S.Y1Type) × (∀ _ : B₀, S.Y2Type)) := fun t => (t.2.2.1, t.1)
      have hle := rvHc_cond_comp_le S.dist (S.sumSet P.A_set)
        (fun ω => (S.Y2_D P ω, (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω)))) proj
      linarith [rvHc_nonneg S.dist (S.sumSet P.A_set)
        (fun ω => (S.Y2_D P ω, (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω))))]
    have hSA_det : rvHc S.dist (S.sumSet P.A_set)
        (fun ω => (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω))) = 0 :=
      rvHc_zero_of_trans S.dist (S.sumSet P.A_set) (S.Y2_D P)
        (fun ω => (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω))) hdec' hdetY2D
    have hcr1 := rvHc_chain_rule S.dist Y2_nc (S.sumSet P.A_set) (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hcr2 := rvHc_chain_rule S.dist (S.sumSet P.A_set) Y2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (Y2_nc ω, S.sumSet P.A_set ω)) (Equiv.prodComm _ _)
      (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist Y2_nc (fun ω => (S.sumSet P.A_set ω, (S.Y1_B P ω, S.K_T Tset ω)))
    linarith
  -- Cut 1: h * y ≥ 1
  have hhy : 1 ≤ (hParam U₀ V₀ T : ℝ) * S.yRate := by
    have hub : rvHc S.dist Y2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) ≤
        (hParam U₀ V₀ T : ℝ) * (S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
      have h1 := rvHc_le_log2_card S.dist Y2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
      have hcard : log2 (Fintype.card (∀ _ : B_nc, S.Y2Type) : ℝ) =
          (hParam U₀ V₀ T : ℝ) * (S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
        rw [Fintype.card_fun, Fintype.card_coe, hBnc_card]
        unfold log2 Scheme.yRate
        push_cast; rw [Real.log_pow, mul_div_assoc]
        congr 1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
      linarith
    have hLpos := S.L_log2_pos
    nlinarith
  -- Cut 2: k * x ≥ 1
  have hkx : 1 ≤ (kParam U₀ V₀ T : ℝ) * S.xRate := by
    let Anc : Finset (User U V) := P.A_set \ Tset
    have hAnc_card : Anc.card = kParam U₀ V₀ T := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub_A, hT_card]
      have hAcard : P.A_set.card = U₀ * V₀ := by
        have hbij : P.A_set = (B₀ ×ˢ Av) := by
          ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P]
        rw [hbij, Finset.card_product, hB₀_card, hAv_card]
      rw [hAcard]; rfl
    let X2_nc : S.Ω → (∀ _ : Anc, S.X2Type) := fun ω i => S.X2_rv i.1 P.A_set ω
    have hdetY2 : rvHc S.dist Y2_nc (fun ω => (X2_nc ω, (S.Y1_B P ω, S.K_T Tset ω))) = 0 := by
      let φX : (∀ _ : Anc, S.X2Type) ×
          ((∀ _ : B₀, S.Y1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          (∀ _ : B_nc, S.Y2Type) := fun t u =>
        S.g2 u.1 Av P.A_set (fun v =>
          if hT' : (u.1, v.1) ∈ Tset then
            S.f2 (u.1, v.1) (t.2.2.1 ⟨(u.1, v.1), hT'⟩) (t.2.2.2 ⟨(u.1, v.1), hT'⟩) P.A_set
          else
            have hmem : (u.1, v.1) ∈ Anc := Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp u.2).1, v.2⟩, hT'⟩
            t.1 ⟨(u.1, v.1), hmem⟩)
      refine rvHc_eq_zero_of_det S.dist _ _ φX fun ω => ?_
      funext ⟨u, hu⟩
      simp only [φX, Y2_nc, Scheme.Y2_rv, X2_nc, Scheme.X2_rv, Scheme.K_T, Scheme.W_sub,
        Scheme.Z_sub, Scheme.Z_rv]
      congr 1; funext v; split_ifs <;> rfl
    have hcr1 := rvHc_chain_rule S.dist X2_nc Y2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hcr2 := rvHc_chain_rule S.dist Y2_nc X2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (X2_nc ω, Y2_nc ω)) (Equiv.prodComm _ _)
      (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist X2_nc (fun ω => (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω)))
    have hX2_ub : rvHc S.dist X2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) ≤
        (kParam U₀ V₀ T : ℝ) * (S.xRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
      have h1 := rvHc_le_log2_card S.dist X2_nc (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
      have hcard : log2 (Fintype.card (∀ _ : Anc, S.X2Type) : ℝ) =
          (kParam U₀ V₀ T : ℝ) * (S.xRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
        rw [Fintype.card_fun, Fintype.card_coe, hAnc_card]
        unfold log2 Scheme.xRate
        push_cast; rw [Real.log_pow, mul_div_assoc]
        congr 1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
      linarith
    have hLpos := S.L_log2_pos
    nlinarith
  -- Cut 3: (h - 1) * y + (V₀ - r) * x ≥ 1
  have hhyx : 1 ≤ ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate + ((V₀ - rParam V₀ T : ℕ) : ℝ) * S.xRate := by
    let u_a : Fin U := ⟨a, by omega⟩
    let Rem_a : Finset (Fin V) := Av.filter fun v => r ≤ v.1
    have hRema_card : Rem_a.card = V₀ - r := by
      have hbij : Rem_a = (Finset.univ : Finset (Fin (V₀ - r))).image
          (fun j => ⟨r + j.1, by omega⟩) := by
        ext ⟨v, hv⟩
        simp only [Rem_a, Av, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨v - r, by omega⟩, by ext; dsimp; omega⟩
        · rintro ⟨⟨j, hj⟩, h⟩; cases h; exact ⟨by omega, by omega⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x y h; ext; have := congrArg Fin.val h; dsimp at this; omega
    let Y2_un : S.Ω → (∀ _ : B_un, S.Y2Type) := fun ω u => S.Y2_rv u.1 Av P.A_set ω
    let X2_a : S.Ω → (∀ _ : Rem_a, S.X2Type) := fun ω v => S.X2_rv (u_a, v.1) P.A_set ω
    have hdet : rvHc S.dist Y2_nc
        (fun ω => ((Y2_un ω, X2_a ω), (S.Y1_B P ω, S.K_T Tset ω))) = 0 := by
      let φM : ((∀ _ : B_un, S.Y2Type) × (∀ _ : Rem_a, S.X2Type)) ×
          ((∀ _ : B₀, S.Y1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          (∀ _ : B_nc, S.Y2Type) := fun t u =>
        if hu : a < u.1.1 then
          t.1.1 ⟨u.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp u.2).1, hu⟩⟩
        else
          S.g2 u.1 Av P.A_set (fun v =>
            if hv : v.1.1 < r then
              have hmemT : (u.1, v.1) ∈ Tset := by
                have hua : u.1.1 = a := by have := (Finset.mem_filter.mp u.2).2; omega
                simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
                right; exact ⟨hua, hv⟩
              S.f2 (u.1, v.1) (t.2.2.1 ⟨(u.1, v.1), hmemT⟩) (t.2.2.2 ⟨(u.1, v.1), hmemT⟩) P.A_set
            else
              t.1.2 ⟨v.1, Finset.mem_filter.mpr ⟨v.2, by omega⟩⟩)
      refine rvHc_eq_zero_of_det S.dist _ _ φM fun ω => ?_
      funext ⟨u, hu⟩
      simp only [φM, Y2_nc, Y2_un, X2_a, Scheme.Y2_rv, Scheme.X2_rv, Scheme.K_T, Scheme.W_sub,
        Scheme.Z_sub, Scheme.Z_rv]
      split_ifs with hua
      · rfl
      · have hua_eq : u = u_a := by
          ext; have := (Finset.mem_filter.mp hu).2; dsimp [u_a]; omega
        congr 1; funext v; split_ifs with hv
        · rfl
        · rw [hua_eq]
    have hcr1 := rvHc_chain_rule S.dist (fun ω => (Y2_un ω, X2_a ω)) Y2_nc
      (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hcr2 := rvHc_chain_rule S.dist Y2_nc (fun ω => (Y2_un ω, X2_a ω))
      (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => ((Y2_un ω, X2_a ω), Y2_nc ω)) (Equiv.prodComm _ _)
      (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist (fun ω => (Y2_un ω, X2_a ω))
      (fun ω => (Y2_nc ω, (S.Y1_B P ω, S.K_T Tset ω)))
    have hsub1 := rvHc_chain_rule S.dist Y2_un X2_a (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hsub2 := rvHc_conditioning_reduces S.dist X2_a Y2_un (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
    have hsub : rvHc S.dist (fun ω => (Y2_un ω, X2_a ω)) (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) ≤
        rvHc S.dist Y2_un (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) +
        rvHc S.dist X2_a (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) := by linarith
    have hY_ub : rvHc S.dist Y2_un (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) ≤
        ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * (S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
      have h1 := rvHc_le_log2_card S.dist Y2_un (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
      have hcard : log2 (Fintype.card (∀ _ : B_un, S.Y2Type) : ℝ) =
          ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * (S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
        rw [Fintype.card_fun, Fintype.card_coe, hBun_card]
        unfold log2 Scheme.yRate
        push_cast; rw [Real.log_pow, mul_div_assoc]
        congr 1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
      linarith
    have hX_ub : rvHc S.dist X2_a (fun ω => (S.Y1_B P ω, S.K_T Tset ω)) ≤
        ((V₀ - rParam V₀ T : ℕ) : ℝ) * (S.xRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
      have h1 := rvHc_le_log2_card S.dist X2_a (fun ω => (S.Y1_B P ω, S.K_T Tset ω))
      have hcard : log2 (Fintype.card (∀ _ : Rem_a, S.X2Type) : ℝ) =
          ((V₀ - rParam V₀ T : ℕ) : ℝ) * (S.xRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
        rw [Fintype.card_fun, Fintype.card_coe, hRema_card]
        unfold log2 Scheme.xRate
        push_cast; rw [Real.log_pow, mul_div_assoc]
        congr 1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
      linarith
    have hLpos := S.L_log2_pos
    nlinarith
  exact ⟨hRX, hRY, hkx, hhy, hhyx⟩

/-- **Theorem 1, Part 1 (Communication cuts on `R_star`, Eq. 10)**:
    Every tuple `p ∈ R_star U U₀ V V₀ T` satisfies all five communication cuts. -/
theorem thm_comm_achiev_part1 (hadm : Admissible U U₀ V V₀ T)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ T) :
    1 ≤ p 0 ∧
    1 ≤ p 1 ∧
    1 ≤ (kParam U₀ V₀ T : ℝ) * p 2 ∧
    1 ≤ (hParam U₀ V₀ T : ℝ) * p 3 ∧
    1 ≤ ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * p 3 + ((V₀ - rParam V₀ T : ℕ) : ℝ) * p 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
      (fun q => q 0 - 1) ((continuous_apply 0).sub continuous_const)
      (fun _ _ h => by linarith [h 0])
      (by rintro _ ⟨S, hval, rfl⟩; dsimp [Scheme.rateTuple]; linarith [(scheme_comm_cuts S hadm hval).1]) p hp
    linarith
  · have h := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
      (fun q => q 1 - 1) ((continuous_apply 1).sub continuous_const)
      (fun _ _ h => by linarith [h 1])
      (by rintro _ ⟨S, hval, rfl⟩; dsimp [Scheme.rateTuple]; linarith [(scheme_comm_cuts S hadm hval).2.1]) p hp
    linarith
  · have h := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
      (fun q => (kParam U₀ V₀ T : ℝ) * q 2 - 1)
      ((continuous_const.mul (continuous_apply 2)).sub continuous_const)
      (fun _ _ h => by linarith [mul_le_mul_of_nonneg_left (h 2) (Nat.cast_nonneg (α := ℝ) (kParam U₀ V₀ T))])
      (by rintro _ ⟨S, hval, rfl⟩; dsimp [Scheme.rateTuple]; linarith [(scheme_comm_cuts S hadm hval).2.2.1]) p hp
    linarith
  · have h := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
      (fun q => (hParam U₀ V₀ T : ℝ) * q 3 - 1)
      ((continuous_const.mul (continuous_apply 3)).sub continuous_const)
      (fun _ _ h => by linarith [mul_le_mul_of_nonneg_left (h 3) (Nat.cast_nonneg (α := ℝ) (hParam U₀ V₀ T))])
      (by rintro _ ⟨S, hval, rfl⟩; dsimp [Scheme.rateTuple]; linarith [(scheme_comm_cuts S hadm hval).2.2.2.1]) p hp
    linarith
  · have h := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
      (fun q => ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q 3 + ((V₀ - rParam V₀ T : ℕ) : ℝ) * q 2 - 1)
      (((continuous_const.mul (continuous_apply 3)).add (continuous_const.mul (continuous_apply 2))).sub continuous_const)
      (fun _ _ h => by
        linarith [mul_le_mul_of_nonneg_left (h 3) (Nat.cast_nonneg (α := ℝ) (hParam U₀ V₀ T - 1)),
                  mul_le_mul_of_nonneg_left (h 2) (Nat.cast_nonneg (α := ℝ) (V₀ - rParam V₀ T))])
      (by rintro _ ⟨S, hval, rfl⟩; dsimp [Scheme.rateTuple]; linarith [(scheme_comm_cuts S hadm hval).2.2.2.2]) p hp
    linarith

set_option maxHeartbeats 400000 in
/-- **Theorem 1, Part 1 (Extreme points of the `(x, y)` polyhedron)**:
    The two vertices `(x_b, y_b) = (1 / L_b, m_b / L_b)` (`b ∈ {0, r}`) satisfy the `(x, y)` cuts,
    every `(x, y)` satisfying the cuts dominates a convex combination of `(x₀, y₀)` and `(x_r, y_r)`,
    and `(x₀, y₀) = (x_r, y_r) ↔ r = 0`. -/
theorem comm_polyhedron_extreme_points (hadm : Admissible U U₀ V V₀ T) :
    let r := rParam V₀ T
    let h := hParam U₀ V₀ T
    let k := kParam U₀ V₀ T
    let x₀ : ℝ := 1 / (LVertex U₀ V₀ T 0 : ℝ)
    let y₀ : ℝ := (mVertex V₀ 0 : ℝ) / (LVertex U₀ V₀ T 0 : ℝ)
    let xᵣ : ℝ := 1 / (LVertex U₀ V₀ T r : ℝ)
    let yᵣ : ℝ := (mVertex V₀ r : ℝ) / (LVertex U₀ V₀ T r : ℝ)
    (1 ≤ (k : ℝ) * x₀ ∧ 1 ≤ (h : ℝ) * y₀ ∧
      1 ≤ ((h - 1 : ℕ) : ℝ) * y₀ + ((V₀ - r : ℕ) : ℝ) * x₀) ∧
    (1 ≤ (k : ℝ) * xᵣ ∧ 1 ≤ (h : ℝ) * yᵣ ∧
      1 ≤ ((h - 1 : ℕ) : ℝ) * yᵣ + ((V₀ - r : ℕ) : ℝ) * xᵣ) ∧
    (∀ x y : ℝ, 1 ≤ (k : ℝ) * x → 1 ≤ (h : ℝ) * y →
      1 ≤ ((h - 1 : ℕ) : ℝ) * y + ((V₀ - r : ℕ) : ℝ) * x →
      ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
        (1 - lam) * x₀ + lam * xᵣ ≤ x ∧ (1 - lam) * y₀ + lam * yᵣ ≤ y) ∧
    ((x₀ = xᵣ ∧ y₀ = yᵣ) ↔ r = 0) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, hLr, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  dsimp only
  set r := rParam V₀ T
  set h := hParam U₀ V₀ T
  set k := kParam U₀ V₀ T
  set L0 := LVertex U₀ V₀ T 0
  set Lr := LVertex U₀ V₀ T r
  have hL0_pos : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLr_posR : (0 : ℝ) < (Lr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVr_pos : (0 : ℝ) < ((V₀ - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (mVertex V₀ 0 : ℝ) = (V₀ : ℝ) := by unfold mVertex; simp
  have hmr : (mVertex V₀ r : ℝ) = ((V₀ - r : ℕ) : ℝ) := by unfold mVertex; rfl
  have hk_eq : (k : ℝ) = (h : ℝ) * (V₀ : ℝ) - (r : ℝ) := by
    have hk_nat : k + T = U₀ * V₀ := Nat.sub_add_cancel (by
      have : T < U₀ * V₀ := by
        have : (U₀ - 1) * V₀ ≤ U₀ * V₀ := Nat.mul_le_mul_right V₀ (by omega)
        omega
      omega)
    have hh_nat : h + aParam V₀ T = U₀ := Nat.sub_add_cancel (by omega)
    have : (k : ℝ) + (T : ℝ) = (U₀ : ℝ) * (V₀ : ℝ) := by exact_mod_cast hk_nat
    have : (h : ℝ) + (aParam V₀ T : ℝ) = (U₀ : ℝ) := by exact_mod_cast hh_nat
    have : (aParam V₀ T : ℝ) * (V₀ : ℝ) + (r : ℝ) = (T : ℝ) := by exact_mod_cast hdiv
    nlinarith
  have hL0_eq : (L0 : ℝ) = (k : ℝ) := by exact_mod_cast hL0
  have hLr_eq : (Lr : ℝ) = (h : ℝ) * ((V₀ - r : ℕ) : ℝ) := by exact_mod_cast hLr
  have hVr_eq : ((V₀ - r : ℕ) : ℝ) = (V₀ : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hr)
  have hh1_eq : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := Nat.cast_sub (by omega)
  have hv0 : 1 ≤ (k : ℝ) * (1 / (L0 : ℝ)) ∧ 1 ≤ (h : ℝ) * ((mVertex V₀ 0 : ℝ) / (L0 : ℝ)) ∧
      1 ≤ ((h - 1 : ℕ) : ℝ) * ((mVertex V₀ 0 : ℝ) / (L0 : ℝ)) + ((V₀ - r : ℕ) : ℝ) * (1 / (L0 : ℝ)) := by
    rw [hm0, hL0_eq, hVr_eq, hh1_eq]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [ne_of_gt (hL0_eq ▸ hL0_pos)]; exact le_rfl
    · rw [← mul_div_assoc, one_le_div (hL0_eq ▸ hL0_pos)]; linarith [Nat.cast_nonneg (α := ℝ) r]
    · have hkpos : (0 : ℝ) < (k : ℝ) := hL0_eq ▸ hL0_pos
      have : ((h : ℝ) - 1) * ((V₀ : ℝ) / (k : ℝ)) + ((V₀ : ℝ) - (r : ℝ)) * (1 / (k : ℝ)) = 1 := by
        field_simp [ne_of_gt hkpos]; linarith
      linarith
  have hvr : 1 ≤ (k : ℝ) * (1 / (Lr : ℝ)) ∧ 1 ≤ (h : ℝ) * ((mVertex V₀ r : ℝ) / (Lr : ℝ)) ∧
      1 ≤ ((h - 1 : ℕ) : ℝ) * ((mVertex V₀ r : ℝ) / (Lr : ℝ)) + ((V₀ - r : ℕ) : ℝ) * (1 / (Lr : ℝ)) := by
    rw [hmr, hLr_eq, hh1_eq]
    refine ⟨?_, ?_, ?_⟩
    · have hle : (Lr : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hLr_le_L0
      rw [hL0_eq, hLr_eq] at hle
      rw [mul_one_div, one_le_div (by positivity)]; exact hle
    · have : (h : ℝ) * (((V₀ - r : ℕ) : ℝ) / ((h : ℝ) * ((V₀ - r : ℕ) : ℝ))) = 1 := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]
      linarith
    · have : ((h : ℝ) - 1) * (((V₀ - r : ℕ) : ℝ) / ((h : ℝ) * ((V₀ - r : ℕ) : ℝ))) +
          ((V₀ - r : ℕ) : ℝ) * (1 / ((h : ℝ) * ((V₀ - r : ℕ) : ℝ))) = 1 := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]; ring
      linarith
  have hdom : ∀ x y : ℝ, 1 ≤ (k : ℝ) * x → 1 ≤ (h : ℝ) * y →
      1 ≤ ((h - 1 : ℕ) : ℝ) * y + ((V₀ - r : ℕ) : ℝ) * x →
      ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
        (1 - lam) * (1 / (L0 : ℝ)) + lam * (1 / (Lr : ℝ)) ≤ x ∧
        (1 - lam) * ((mVertex V₀ 0 : ℝ) / (L0 : ℝ)) + lam * ((mVertex V₀ r : ℝ) / (Lr : ℝ)) ≤ y := by
    intro x y hkx hhy hhyx
    by_cases hr0 : r = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩
      · simp only [sub_zero, one_mul, zero_mul, add_zero, hL0_eq]
        rw [div_le_iff₀ (hL0_eq ▸ hL0_pos)]; linarith
      · simp only [sub_zero, one_mul, zero_mul, add_zero, hm0, hL0_eq]
        have hk0 : (k : ℝ) = (h : ℝ) * (V₀ : ℝ) := by rw [hk_eq, hr0]; simp
        rw [hk0, div_le_iff₀ (by positivity)]
        have hV0pos : (0 : ℝ) < (V₀ : ℝ) := by positivity
        nlinarith
    · -- r > 0: x_r > x_0, y_r < y_0; clamp x to [x_0, x_r] to pick lam ∈ [0, 1]
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hdiff_pos : (0 : ℝ) < 1 / (Lr : ℝ) - 1 / (L0 : ℝ) := by
        have hlt : (Lr : ℝ) < (L0 : ℝ) := by
          rw [hL0_eq, hLr_eq, hk_eq, hVr_eq]
          have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
          nlinarith
        exact sub_pos.mpr (one_div_lt_one_div_of_lt hLr_posR hlt)
      set lam : ℝ := min 1 ((x - 1 / (L0 : ℝ)) / (1 / (Lr : ℝ) - 1 / (L0 : ℝ)))
      have hx0 : 1 / (L0 : ℝ) ≤ x := by
        rw [hL0_eq, div_le_iff₀ (hL0_eq ▸ hL0_pos)]; linarith
      have hlam0 : 0 ≤ lam := le_min zero_le_one (div_nonneg (sub_nonneg.mpr hx0) (le_of_lt hdiff_pos))
      have hlam1 : lam ≤ 1 := min_le_left _ _
      refine ⟨lam, hlam0, hlam1, ?_, ?_⟩
      · have hle_frac : lam ≤ (x - 1 / (L0 : ℝ)) / (1 / (Lr : ℝ) - 1 / (L0 : ℝ)) := min_le_right _ _
        have hmul := (le_div_iff₀ hdiff_pos).mp hle_frac
        linarith
      · -- Both vertices lie on (h - 1)*y + (V₀ - r)*x = 1!
        have hline0 : ((h - 1 : ℕ) : ℝ) * ((mVertex V₀ 0 : ℝ) / (L0 : ℝ)) +
            ((V₀ - r : ℕ) : ℝ) * (1 / (L0 : ℝ)) = 1 := by
          rw [hm0, hL0_eq, hVr_eq, hh1_eq]
          have hkpos : (0 : ℝ) < (k : ℝ) := hL0_eq ▸ hL0_pos
          field_simp [ne_of_gt hkpos]; linarith
        have hliner : ((h - 1 : ℕ) : ℝ) * ((mVertex V₀ r : ℝ) / (Lr : ℝ)) +
            ((V₀ - r : ℕ) : ℝ) * (1 / (Lr : ℝ)) = 1 := by
          rw [hmr, hLr_eq, hh1_eq]
          field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]; ring
        have hline_lam : ((h - 1 : ℕ) : ℝ) *
            ((1 - lam) * ((mVertex V₀ 0 : ℝ) / (L0 : ℝ)) + lam * ((mVertex V₀ r : ℝ) / (Lr : ℝ))) +
            ((V₀ - r : ℕ) : ℝ) * ((1 - lam) * (1 / (L0 : ℝ)) + lam * (1 / (Lr : ℝ))) = 1 := by
          linarith [congrArg ((1 - lam) * ·) hline0, congrArg (lam * ·) hliner]
        by_cases hcase : (x - 1 / (L0 : ℝ)) / (1 / (Lr : ℝ) - 1 / (L0 : ℝ)) ≤ 1
        · have hlam_eq : lam = (x - 1 / (L0 : ℝ)) / (1 / (Lr : ℝ) - 1 / (L0 : ℝ)) := min_eq_right hcase
          have hx_eq : (1 - lam) * (1 / (L0 : ℝ)) + lam * (1 / (Lr : ℝ)) = x := by
            have h1 : (1 - lam) * (1 / (L0 : ℝ)) + lam * (1 / (Lr : ℝ)) =
                1 / (L0 : ℝ) + lam * (1 / (Lr : ℝ) - 1 / (L0 : ℝ)) := by ring
            rw [h1, hlam_eq, div_mul_cancel₀ _ (ne_of_gt hdiff_pos)]; ring
          rw [hx_eq] at hline_lam
          have hh1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          nlinarith
        · have hlam_eq : lam = 1 := min_eq_left (le_of_not_ge hcase)
          rw [hlam_eq]; simp only [sub_self, zero_mul, one_mul, zero_add, hmr, hLr_eq]
          have : ((V₀ - r : ℕ) : ℝ) / ((h : ℝ) * ((V₀ - r : ℕ) : ℝ)) = 1 / (h : ℝ) := by
            field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]
          rw [this, div_le_iff₀ hh_pos]; linarith
  have hcoinc : ((1 / (L0 : ℝ) = 1 / (Lr : ℝ) ∧
      (mVertex V₀ 0 : ℝ) / (L0 : ℝ) = (mVertex V₀ r : ℝ) / (Lr : ℝ)) ↔ r = 0) := by
    constructor
    · rintro ⟨hx, _⟩
      have hLeq : (L0 : ℝ) = (Lr : ℝ) := by
        have := congrArg Inv.inv hx; simpa using this
      rw [hL0_eq, hLr_eq, hk_eq, hVr_eq] at hLeq
      have h2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hr0R : (r : ℝ) = 0 := by nlinarith
      exact Nat.cast_eq_zero.mp hr0R
    · intro hr0
      have hLeq : L0 = Lr := by dsimp [L0, Lr]; rw [hr0]
      have hmeq : mVertex V₀ 0 = mVertex V₀ r := by rw [hr0]
      rw [hLeq, hmeq]; exact ⟨rfl, rfl⟩
  exact ⟨hv0, hvr, hdom, hcoinc⟩

end CommCuts

section TimeSharing

variable {U U₀ V V₀ T : ℕ}

/-- Independent concatenation (product) of two valid schemes `S₁, S₂` over isomorphic finite fields
    `eFq : S₁.Fq ≃+* S₂.Fq`. Blocklength is `S₁.L + S₂.L` and `Fq := S₁.Fq` definitionally! -/
noncomputable def schemeProd (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq) :
    Scheme U U₀ V V₀ T :=
  let splitW : (Fin (S₁.L + S₂.L) → S₁.Fq) → (Fin S₁.L → S₁.Fq) × (Fin S₂.L → S₂.Fq) :=
    fun w => (fun l => w (finSumFinEquiv (Sum.inl l)), fun l => eFq (w (finSumFinEquiv (Sum.inr l))))
  { Fq := S₁.Fq
    L := S₁.L + S₂.L
    hL := Nat.add_pos_left S₁.hL S₂.L
    ZSigmaType := S₁.ZSigmaType × S₂.ZSigmaType
    P_Z := S₁.P_Z.prod S₂.P_Z
    ZType := fun i => S₁.ZType i × S₂.ZType i
    X1Type := S₁.X1Type × S₂.X1Type
    Y1Type := S₁.Y1Type × S₂.Y1Type
    X2Type := S₁.X2Type × S₂.X2Type
    Y2Type := S₁.Y2Type × S₂.Y2Type
    keyAssign := fun i z => (S₁.keyAssign i z.1, S₂.keyAssign i z.2)
    f1 := fun i w z => (S₁.f1 i (splitW w).1 z.1, S₂.f1 i (splitW w).2 z.2)
    g1 := fun u Au xs => (S₁.g1 u Au (fun v => (xs v).1), S₂.g1 u Au (fun v => (xs v).2))
    f2 := fun i w z A => (S₁.f2 i (splitW w).1 z.1 A, S₂.f2 i (splitW w).2 z.2 A)
    g2 := fun u Cu A xs => (S₁.g2 u Cu A (fun v => (xs v).1), S₂.g2 u Cu A (fun v => (xs v).2)) }

/-- Helper: product of two independent `ProbDist`s splits `rvHc` of product random variables additively. -/
lemma rvHc_prod_split {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂)
    (X₁ : Ω₁ → α₁) (X₂ : Ω₂ → α₂) (Y₁ : Ω₁ → β₁) (Y₂ : Ω₂ → β₂) :
    rvHc (P₁.prod P₂) (fun ω => (X₁ ω.1, X₂ ω.2)) (fun ω => (Y₁ ω.1, Y₂ ω.2)) =
    rvHc P₁ X₁ Y₁ + rvHc P₂ X₂ Y₂ := by
  unfold rvHc
  have h1 : rvH (P₁.prod P₂) (fun ω => ((X₁ ω.1, X₂ ω.2), (Y₁ ω.1, Y₂ ω.2))) =
      rvH (P₁.prod P₂) (fun ω => ((X₁ ω.1, Y₁ ω.1), (X₂ ω.2, Y₂ ω.2))) := by
    let e : ((α₁ × α₂) × (β₁ × β₂)) ≃ ((α₁ × β₁) × (α₂ × β₂)) :=
      { toFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
        invFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (rvH_equiv (P₁.prod P₂) _ e).symm
  have h2 : rvH (P₁.prod P₂) (fun ω => ((X₁ ω.1, Y₁ ω.1), (X₂ ω.2, Y₂ ω.2))) =
      rvH P₁ (fun ω => (X₁ ω, Y₁ ω)) + rvH P₂ (fun ω => (X₂ ω, Y₂ ω)) := by
    unfold rvH
    rw [map_prod_pair P₁ P₂ (fun ω => (X₁ ω, Y₁ ω)) (fun ω => (X₂ ω, Y₂ ω))]
    exact shannonEntropy_prod _ _
  have h3 : rvH (P₁.prod P₂) (fun ω => (Y₁ ω.1, Y₂ ω.2)) = rvH P₁ Y₁ + rvH P₂ Y₂ := by
    unfold rvH
    rw [map_prod_pair P₁ P₂ Y₁ Y₂]
    exact shannonEntropy_prod _ _
  linarith

/-- Helper: product of two independent `ProbDist`s splits `rvIc` additively. -/
lemma rvIc_prod_split {Ω₁ Ω₂ α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂]
    (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂)
    (X₁ : Ω₁ → α₁) (X₂ : Ω₂ → α₂) (Y₁ : Ω₁ → β₁) (Y₂ : Ω₂ → β₂)
    (Z₁ : Ω₁ → γ₁) (Z₂ : Ω₂ → γ₂) :
    rvIc (P₁.prod P₂) (fun ω => (X₁ ω.1, X₂ ω.2)) (fun ω => (Y₁ ω.1, Y₂ ω.2))
      (fun ω => (Z₁ ω.1, Z₂ ω.2)) =
    rvIc P₁ X₁ Y₁ Z₁ + rvIc P₂ X₂ Y₂ Z₂ := by
  rw [rvIc_eq_sub, rvIc_eq_sub, rvIc_eq_sub]
  have h1 := rvHc_prod_split P₁ P₂ X₁ X₂ Z₁ Z₂
  have h2 := rvHc_prod_split P₁ P₂ X₁ X₂ (fun ω => (Y₁ ω, Z₁ ω)) (fun ω => (Y₂ ω, Z₂ ω))
  have h3 : rvHc (P₁.prod P₂) (fun ω => (X₁ ω.1, X₂ ω.2))
      (fun ω => ((Y₁ ω.1, Y₂ ω.2), (Z₁ ω.1, Z₂ ω.2))) =
      rvHc (P₁.prod P₂) (fun ω => (X₁ ω.1, X₂ ω.2))
        (fun ω => ((Y₁ ω.1, Z₁ ω.1), (Y₂ ω.2, Z₂ ω.2))) := by
    let e : ((β₁ × β₂) × (γ₁ × γ₂)) ≃ ((β₁ × γ₁) × (β₂ × γ₂)) :=
      { toFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
        invFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (rvHc_cond_equiv (P₁.prod P₂) _ _ e).symm
  linarith

/-- Sample-space equivalence `(schemeProd S₁ S₂ eFq).Ω ≃ S₁.Ω × S₂.Ω`. -/
noncomputable def schemeProdEquiv (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq) :
    (schemeProd S₁ S₂ eFq).Ω ≃ S₁.Ω × S₂.Ω :=
  { toFun := fun ω =>
      ((fun i l => ω.1 i (finSumFinEquiv (Sum.inl l)), ω.2.1),
       (fun i l => eFq (ω.1 i (finSumFinEquiv (Sum.inr l))), ω.2.2))
    invFun := fun p =>
      (fun i l => match finSumFinEquiv.symm l with
        | Sum.inl l1 => p.1.1 i l1
        | Sum.inr l2 => eFq.symm (p.2.1 i l2),
       (p.1.2, p.2.2))
    left_inv := fun ⟨w, z1, z2⟩ => by
      refine Prod.ext (funext fun i => funext fun l => ?_) rfl
      dsimp only
      cases h : finSumFinEquiv.symm l with
      | inl l1 =>
        dsimp only
        rw [show finSumFinEquiv (Sum.inl l1) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
      | inr l2 =>
        dsimp only
        rw [show finSumFinEquiv (Sum.inr l2) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
        exact eFq.symm_apply_apply _
    right_inv := fun ⟨⟨w1, z1⟩, ⟨w2, z2⟩⟩ => by
      refine Prod.ext (Prod.ext (funext fun i => funext fun l => ?_) rfl)
        (Prod.ext (funext fun i => funext fun l => ?_) rfl) <;> simp }

lemma schemeProd_dist (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq) :
    (schemeProd S₁ S₂ eFq).dist.map (schemeProdEquiv S₁ S₂ eFq) = S₁.dist.prod S₂.dist := by
  let S := schemeProd S₁ S₂ eFq
  let eΩ := schemeProdEquiv S₁ S₂ eFq
  let eW : (User U V → Fin (S₁.L + S₂.L) → S₁.Fq) ≃
      (User U V → Fin S₁.L → S₁.Fq) × (User U V → Fin S₂.L → S₂.Fq) :=
    { toFun := fun w =>
        (fun i l => w i (finSumFinEquiv (Sum.inl l)), fun i l => eFq (w i (finSumFinEquiv (Sum.inr l))))
      invFun := fun p i l =>
        match finSumFinEquiv.symm l with
        | Sum.inl l1 => p.1 i l1
        | Sum.inr l2 => eFq.symm (p.2 i l2)
      left_inv := fun w => by
        funext i l; dsimp only
        cases h : finSumFinEquiv.symm l with
        | inl l1 =>
          dsimp only; rw [show finSumFinEquiv (Sum.inl l1) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
        | inr l2 =>
          dsimp only; rw [show finSumFinEquiv (Sum.inr l2) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
          exact eFq.symm_apply_apply _
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext (funext fun i => funext fun l => ?_) (funext fun i => funext fun l => ?_) <;> simp }
  have hpmf : ∀ p : S₁.Ω × S₂.Ω, (S.dist.map eΩ).pmf p = (S₁.dist.prod S₂.dist).pmf p := by
    intro ⟨⟨w1, z1⟩, ⟨w2, z2⟩⟩
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (eΩ.symm ((w1, z1), (w2, z2)))]
    · rw [eΩ.apply_symm_apply, ite_eq_left rfl]
      have hpmfS : S.dist.pmf (eΩ.symm ((w1, z1), (w2, z2))) =
          (1 / (Fintype.card (User U V → Fin (S₁.L + S₂.L) → S₁.Fq) : ℝ)) *
            (S₁.P_Z.pmf z1 * S₂.P_Z.pmf z2) := rfl
      rw [hpmfS]
      simp only [Scheme.dist, ProbDist.prod, ProbDist.uniform]
      have hcard : (Fintype.card (User U V → Fin (S₁.L + S₂.L) → S₁.Fq) : ℝ) =
          (Fintype.card (User U V → Fin S₁.L → S₁.Fq) : ℝ) *
          (Fintype.card (User U V → Fin S₂.L → S₂.Fq) : ℝ) := by
        have := Fintype.card_congr eW
        rw [this, Fintype.card_prod]; push_cast; rfl
      rw [hcard]; ring
    · intro ω _ hne
      have : eΩ ω ≠ ((w1, z1), (w2, z2)) := fun h => hne (eΩ.injective (by rw [h, eΩ.apply_symm_apply]))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  cases h1' : S.dist.map eΩ with
  | mk pmf1 nn1 sum1 =>
    cases h2' : S₁.dist.prod S₂.dist with
    | mk pmf2 nn2 sum2 =>
      congr; funext p; have := hpmf p; rw [h1', h2'] at this; exact this

lemma schemeProd_rvH_push (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq)
    {α : Type} [Fintype α] (f : S₁.Ω × S₂.Ω → α) :
    rvH (schemeProd S₁ S₂ eFq).dist (f ∘ schemeProdEquiv S₁ S₂ eFq) =
    rvH (S₁.dist.prod S₂.dist) f := by
  unfold rvH; rw [← map_comp_eq (schemeProd S₁ S₂ eFq).dist (schemeProdEquiv S₁ S₂ eFq) f,
    schemeProd_dist S₁ S₂ eFq]

lemma schemeProd_rvHc_push (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq)
    {α β : Type} [Fintype α] [Fintype β] (f : S₁.Ω × S₂.Ω → α) (g : S₁.Ω × S₂.Ω → β) :
    rvHc (schemeProd S₁ S₂ eFq).dist (f ∘ schemeProdEquiv S₁ S₂ eFq) (g ∘ schemeProdEquiv S₁ S₂ eFq) =
    rvHc (S₁.dist.prod S₂.dist) f g := by
  unfold rvHc
  rw [← schemeProd_rvH_push S₁ S₂ eFq (fun p => (f p, g p)), ← schemeProd_rvH_push S₁ S₂ eFq g]; rfl

lemma schemeProd_rvIc_push (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq)
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : S₁.Ω × S₂.Ω → α) (g : S₁.Ω × S₂.Ω → β) (h : S₁.Ω × S₂.Ω → γ) :
    rvIc (schemeProd S₁ S₂ eFq).dist
      (f ∘ schemeProdEquiv S₁ S₂ eFq) (g ∘ schemeProdEquiv S₁ S₂ eFq) (h ∘ schemeProdEquiv S₁ S₂ eFq) =
    rvIc (S₁.dist.prod S₂.dist) f g h := by
  rw [rvIc_eq_sub, rvIc_eq_sub, ← schemeProd_rvHc_push S₁ S₂ eFq f h,
    ← schemeProd_rvHc_push S₁ S₂ eFq f (fun p => (g p, h p))]; rfl

lemma schemeProd_isValid (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq)
    (h1 : S₁.IsValid) (h2 : S₂.IsValid) : (schemeProd S₁ S₂ eFq).IsValid := by
  let S := schemeProd S₁ S₂ eFq
  let eΩ := schemeProdEquiv S₁ S₂ eFq
  let eW : (User U V → Fin (S₁.L + S₂.L) → S₁.Fq) ≃
      (User U V → Fin S₁.L → S₁.Fq) × (User U V → Fin S₂.L → S₂.Fq) :=
    { toFun := fun w =>
        (fun i l => w i (finSumFinEquiv (Sum.inl l)), fun i l => eFq (w i (finSumFinEquiv (Sum.inr l))))
      invFun := fun p i l =>
        match finSumFinEquiv.symm l with
        | Sum.inl l1 => p.1 i l1
        | Sum.inr l2 => eFq.symm (p.2 i l2)
      left_inv := fun w => by
        funext i l; dsimp only
        cases h : finSumFinEquiv.symm l with
        | inl l1 => dsimp only; rw [show finSumFinEquiv (Sum.inl l1) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
        | inr l2 =>
          dsimp only; rw [show finSumFinEquiv (Sum.inr l2) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
          exact eFq.symm_apply_apply _
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext (funext fun i => funext fun l => ?_) (funext fun i => funext fun l => ?_) <;> simp }
  let eSum : (Fin (S₁.L + S₂.L) → S₁.Fq) ≃ (Fin S₁.L → S₁.Fq) × (Fin S₂.L → S₂.Fq) :=
    { toFun := fun v =>
        (fun l => v (finSumFinEquiv (Sum.inl l)), fun l => eFq (v (finSumFinEquiv (Sum.inr l))))
      invFun := fun p l =>
        match finSumFinEquiv.symm l with
        | Sum.inl l1 => p.1 l1
        | Sum.inr l2 => eFq.symm (p.2 l2)
      left_inv := fun v => by
        funext l; dsimp only
        cases h : finSumFinEquiv.symm l with
        | inl l1 => dsimp only; rw [show finSumFinEquiv (Sum.inl l1) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
        | inr l2 =>
          dsimp only; rw [show finSumFinEquiv (Sum.inr l2) = l from by rw [← h]; exact finSumFinEquiv.apply_symm_apply l]
          exact eFq.symm_apply_apply _
      right_inv := fun ⟨p1, p2⟩ => by refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;> simp }
  have heSum_sumSet : ∀ (A : Finset (User U V)) (ω : S.Ω),
      eSum (S.sumSet A ω) = (S₁.sumSet A (eΩ ω).1, S₂.sumSet A (eΩ ω).2) := fun A ω => by
    refine Prod.ext (funext fun l => rfl) (funext fun l => ?_)
    simp only [eSum, Scheme.sumSet, eΩ, schemeProdEquiv, Equiv.coe_fn_mk]
    exact map_sum eFq (fun i => ω.1 i (finSumFinEquiv (Sum.inr l))) A
  refine ⟨?_, ?_, ?_⟩
  · -- Decodability
    intro P
    have hdec1 := h1.dec P
    have hdec2 := h2.dec P
    let eY : ((∀ _ : P.B, S₁.Y1Type × S₂.Y1Type) × (∀ _ : P.D, S₁.Y2Type × S₂.Y2Type)) ≃
        ((∀ _ : P.B, S₁.Y1Type) × (∀ _ : P.D, S₁.Y2Type)) ×
        ((∀ _ : P.B, S₂.Y1Type) × (∀ _ : P.D, S₂.Y2Type)) :=
      { toFun := fun t => ((fun u => (t.1 u).1, fun u => (t.2 u).1),
                           (fun u => (t.1 u).2, fun u => (t.2 u).2))
        invFun := fun t => (fun u => (t.1.1 u, t.2.1 u), fun u => (t.1.2 u, t.2.2 u))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hstep1 := (rvHc_equiv_left S.dist (S.sumSet P.A_set) eSum (fun ω => (S.Y1_B P ω, S.Y2_D P ω))).symm
    have hstep2 := (rvHc_cond_equiv S.dist (fun ω => eSum (S.sumSet P.A_set ω))
      (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) eY).symm
    have heq := schemeProd_rvHc_push S₁ S₂ eFq
      (fun p : S₁.Ω × S₂.Ω => (S₁.sumSet P.A_set p.1, S₂.sumSet P.A_set p.2))
      (fun p : S₁.Ω × S₂.Ω => ((S₁.Y1_B P p.1, S₁.Y2_D P p.1), (S₂.Y1_B P p.2, S₂.Y2_D P p.2)))
    have hfn1 : ((fun p : S₁.Ω × S₂.Ω => (S₁.sumSet P.A_set p.1, S₂.sumSet P.A_set p.2)) ∘ eΩ) =
        (fun ω => eSum (S.sumSet P.A_set ω)) := funext fun ω => (heSum_sumSet P.A_set ω).symm
    have hfn2 : ((fun p : S₁.Ω × S₂.Ω =>
          ((S₁.Y1_B P p.1, S₁.Y2_D P p.1), (S₂.Y1_B P p.2, S₂.Y2_D P p.2))) ∘ eΩ) =
        (fun ω => eY (S.Y1_B P ω, S.Y2_D P ω)) := rfl
    rw [hfn1, hfn2] at heq
    have hsplit := rvHc_prod_split S₁.dist S₂.dist (S₁.sumSet P.A_set) (S₂.sumSet P.A_set)
      (fun ω => (S₁.Y1_B P ω, S₁.Y2_D P ω)) (fun ω => (S₂.Y1_B P ω, S₂.Y2_D P ω))
    exact hstep1.trans (hstep2.trans (heq.trans (hsplit.trans (by rw [hdec1, hdec2, add_zero]))))
  · -- Server privacy
    intro P Tset hT
    have hs1 := h1.srv_priv P Tset hT
    have hs2 := h2.srv_priv P Tset hT
    let eY : ((Fin U → S₁.Y1Type × S₂.Y1Type) × (∀ _ : P.B, S₁.Y2Type × S₂.Y2Type)) ≃
        ((Fin U → S₁.Y1Type) × (∀ _ : P.B, S₁.Y2Type)) ×
        ((Fin U → S₂.Y1Type) × (∀ _ : P.B, S₂.Y2Type)) :=
      { toFun := fun t => ((fun u => (t.1 u).1, fun u => (t.2 u).1),
                           (fun u => (t.1 u).2, fun u => (t.2 u).2))
        invFun := fun t => (fun u => (t.1.1 u, t.2.1 u), fun u => (t.1.2 u, t.2.2 u))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eC : ((Fin (S₁.L + S₂.L) → S₁.Fq) ×
          ((∀ _ : Tset, Fin (S₁.L + S₂.L) → S₁.Fq) × (∀ i : Tset, S₁.ZType i.1 × S₂.ZType i.1))) ≃
        ((Fin S₁.L → S₁.Fq) × ((∀ _ : Tset, Fin S₁.L → S₁.Fq) × (∀ i : Tset, S₁.ZType i.1))) ×
        ((Fin S₂.L → S₂.Fq) × ((∀ _ : Tset, Fin S₂.L → S₂.Fq) × (∀ i : Tset, S₂.ZType i.1))) :=
      { toFun := fun t =>
          (((eSum t.1).1, (fun i => (eSum (t.2.1 i)).1, fun i => (t.2.2 i).1)),
           ((eSum t.1).2, (fun i => (eSum (t.2.1 i)).2, fun i => (t.2.2 i).2)))
        invFun := fun t =>
          (eSum.symm (t.1.1, t.2.1),
            (fun i => eSum.symm (t.1.2.1 i, t.2.2.1 i), fun i => (t.1.2.2 i, t.2.2.2 i)))
        left_inv := fun ⟨s, w, z⟩ => by simp
        right_inv := fun ⟨⟨s1, w1, z1⟩, ⟨s2, w2, z2⟩⟩ => by simp }
    have hle1 : rvIc S.dist S.W_all (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
        (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) =
        rvIc S.dist (fun ω => eW (S.W_all ω)) (fun ω => eY (S.Y1_all P ω, S.Y2_B P ω))
          (fun ω => eC (S.sumSet P.A_set ω, S.K_T Tset ω)) := by
      rw [rvIc_eq_sub, rvIc_eq_sub]
      have ha := rvHc_equiv_left S.dist S.W_all eW (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω))
      have hb := rvHc_cond_equiv S.dist (fun ω => eW (S.W_all ω))
        (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) eC
      have hc := rvHc_equiv_left S.dist S.W_all eW
        (fun ω => ((S.Y1_all P ω, S.Y2_B P ω), (S.sumSet P.A_set ω, S.K_T Tset ω)))
      have hd := rvHc_cond_equiv S.dist (fun ω => eW (S.W_all ω))
        (fun ω => ((S.Y1_all P ω, S.Y2_B P ω), (S.sumSet P.A_set ω, S.K_T Tset ω)))
        (Equiv.prodCongr eY eC)
      change rvHc S.dist (fun ω => eW (S.W_all ω))
        (fun ω => (eY (S.Y1_all P ω, S.Y2_B P ω), eC (S.sumSet P.A_set ω, S.K_T Tset ω))) =
        rvHc S.dist (fun ω => eW (S.W_all ω))
        (fun ω => ((S.Y1_all P ω, S.Y2_B P ω), (S.sumSet P.A_set ω, S.K_T Tset ω))) at hd
      exact congrArg₂ (· - ·) (ha.symm.trans hb.symm) (hc.symm.trans hd.symm)
    have heq := schemeProd_rvIc_push S₁ S₂ eFq
      (fun p : S₁.Ω × S₂.Ω => (S₁.W_all p.1, S₂.W_all p.2))
      (fun p : S₁.Ω × S₂.Ω => ((S₁.Y1_all P p.1, S₁.Y2_B P p.1), (S₂.Y1_all P p.2, S₂.Y2_B P p.2)))
      (fun p : S₁.Ω × S₂.Ω => ((S₁.sumSet P.A_set p.1, S₁.K_T Tset p.1),
                               (S₂.sumSet P.A_set p.2, S₂.K_T Tset p.2)))
    have hfn1 : ((fun p : S₁.Ω × S₂.Ω => (S₁.W_all p.1, S₂.W_all p.2)) ∘ eΩ) =
        (fun ω => eW (S.W_all ω)) := rfl
    have hfn2 : ((fun p : S₁.Ω × S₂.Ω =>
          ((S₁.Y1_all P p.1, S₁.Y2_B P p.1), (S₂.Y1_all P p.2, S₂.Y2_B P p.2))) ∘ eΩ) =
        (fun ω => eY (S.Y1_all P ω, S.Y2_B P ω)) := rfl
    have hfn3 : ((fun p : S₁.Ω × S₂.Ω =>
          ((S₁.sumSet P.A_set p.1, S₁.K_T Tset p.1), (S₂.sumSet P.A_set p.2, S₂.K_T Tset p.2))) ∘ eΩ) =
        (fun ω => eC (S.sumSet P.A_set ω, S.K_T Tset ω)) := funext fun ω => by
      dsimp only [Function.comp_apply, eC, Equiv.coe_fn_mk]
      have hs := heSum_sumSet P.A_set ω
      rw [hs]; rfl
    rw [hfn1, hfn2, hfn3] at heq
    have hsplit := rvIc_prod_split S₁.dist S₂.dist S₁.W_all S₂.W_all
      (fun ω => (S₁.Y1_all P ω, S₁.Y2_B P ω)) (fun ω => (S₂.Y1_all P ω, S₂.Y2_B P ω))
      (fun ω => (S₁.sumSet P.A_set ω, S₁.K_T Tset ω)) (fun ω => (S₂.sumSet P.A_set ω, S₂.K_T Tset ω))
    exact hle1.trans (heq.trans (hsplit.trans (by rw [hs1, hs2, add_zero])))
  · -- Relay privacy
    intro P u Tset hT
    have hr1 := h1.rel_priv P u Tset hT
    have hr2 := h2.rel_priv P u Tset hT
    let eX : ((Fin V → S₁.X1Type × S₂.X1Type) ×
          (∀ _ : (Finset.univ.filter fun v : Fin V => (u, v) ∈ P.A_set), S₁.X2Type × S₂.X2Type)) ≃
        ((Fin V → S₁.X1Type) × (∀ _ : (Finset.univ.filter fun v : Fin V => (u, v) ∈ P.A_set), S₁.X2Type)) ×
        ((Fin V → S₂.X1Type) × (∀ _ : (Finset.univ.filter fun v : Fin V => (u, v) ∈ P.A_set), S₂.X2Type)) :=
      { toFun := fun t => ((fun v => (t.1 v).1, fun i => (t.2 i).1),
                           (fun v => (t.1 v).2, fun i => (t.2 i).2))
        invFun := fun t => (fun v => (t.1.1 v, t.2.1 v), fun i => (t.1.2 i, t.2.2 i))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eKT : ((∀ _ : Tset, Fin (S₁.L + S₂.L) → S₁.Fq) × (∀ i : Tset, S₁.ZType i.1 × S₂.ZType i.1)) ≃
        ((∀ _ : Tset, Fin S₁.L → S₁.Fq) × (∀ i : Tset, S₁.ZType i.1)) ×
        ((∀ _ : Tset, Fin S₂.L → S₂.Fq) × (∀ i : Tset, S₂.ZType i.1)) :=
      { toFun := fun t => ((fun i => (eSum (t.1 i)).1, fun i => (t.2 i).1),
                           (fun i => (eSum (t.1 i)).2, fun i => (t.2 i).2))
        invFun := fun t => (fun i => eSum.symm (t.1.1 i, t.2.1 i), fun i => (t.1.2 i, t.2.2 i))
        left_inv := fun ⟨w, z⟩ => by simp
        right_inv := fun ⟨⟨w1, z1⟩, ⟨w2, z2⟩⟩ => by simp }
    have hle1 : rvIc S.dist S.W_all (fun ω => (S.X1_cluster u ω, S.X2_cluster u P.A_set ω))
        (S.K_T Tset) =
        rvIc S.dist (fun ω => eW (S.W_all ω))
          (fun ω => eX (S.X1_cluster u ω, S.X2_cluster u P.A_set ω))
          (fun ω => eKT (S.K_T Tset ω)) := by
      rw [rvIc_eq_sub, rvIc_eq_sub]
      have ha := rvHc_equiv_left S.dist S.W_all eW (S.K_T Tset)
      have hb := rvHc_cond_equiv S.dist (fun ω => eW (S.W_all ω)) (S.K_T Tset) eKT
      have hc := rvHc_equiv_left S.dist S.W_all eW
        (fun ω => ((S.X1_cluster u ω, S.X2_cluster u P.A_set ω), S.K_T Tset ω))
      have hd := rvHc_cond_equiv S.dist (fun ω => eW (S.W_all ω))
        (fun ω => ((S.X1_cluster u ω, S.X2_cluster u P.A_set ω), S.K_T Tset ω))
        (Equiv.prodCongr eX eKT)
      change rvHc S.dist (fun ω => eW (S.W_all ω))
        (fun ω => (eX (S.X1_cluster u ω, S.X2_cluster u P.A_set ω), eKT (S.K_T Tset ω))) =
        rvHc S.dist (fun ω => eW (S.W_all ω))
        (fun ω => ((S.X1_cluster u ω, S.X2_cluster u P.A_set ω), S.K_T Tset ω)) at hd
      exact congrArg₂ (· - ·) (ha.symm.trans hb.symm) (hc.symm.trans hd.symm)
    have heq := schemeProd_rvIc_push S₁ S₂ eFq
      (fun p : S₁.Ω × S₂.Ω => (S₁.W_all p.1, S₂.W_all p.2))
      (fun p : S₁.Ω × S₂.Ω =>
        ((S₁.X1_cluster u p.1, S₁.X2_cluster u P.A_set p.1),
         (S₂.X1_cluster u p.2, S₂.X2_cluster u P.A_set p.2)))
      (fun p : S₁.Ω × S₂.Ω => (S₁.K_T Tset p.1, S₂.K_T Tset p.2))
    have hfn1 : ((fun p : S₁.Ω × S₂.Ω => (S₁.W_all p.1, S₂.W_all p.2)) ∘ eΩ) =
        (fun ω => eW (S.W_all ω)) := rfl
    have hfn2 : ((fun p : S₁.Ω × S₂.Ω =>
        ((S₁.X1_cluster u p.1, S₁.X2_cluster u P.A_set p.1),
         (S₂.X1_cluster u p.2, S₂.X2_cluster u P.A_set p.2))) ∘ eΩ) =
        (fun ω => eX (S.X1_cluster u ω, S.X2_cluster u P.A_set ω)) := rfl
    have hfn3 : ((fun p : S₁.Ω × S₂.Ω => (S₁.K_T Tset p.1, S₂.K_T Tset p.2)) ∘ eΩ) =
        (fun ω => eKT (S.K_T Tset ω)) := rfl
    rw [hfn1, hfn2, hfn3] at heq
    have hsplit := rvIc_prod_split S₁.dist S₂.dist S₁.W_all S₂.W_all
      (fun ω => (S₁.X1_cluster u ω, S₁.X2_cluster u P.A_set ω))
      (fun ω => (S₂.X1_cluster u ω, S₂.X2_cluster u P.A_set ω))
      (S₁.K_T Tset) (S₂.K_T Tset)
    exact hle1.trans (heq.trans (hsplit.trans (by rw [hr1, hr2, add_zero])))

lemma schemeProd_Zi_add (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq) (i : User U V) :
    rvH (schemeProd S₁ S₂ eFq).dist ((schemeProd S₁ S₂ eFq).Z_rv i) =
    rvH S₁.dist (S₁.Z_rv i) + rvH S₂.dist (S₂.Z_rv i) := by
  have heq := schemeProd_rvH_push S₁ S₂ eFq (fun p : S₁.Ω × S₂.Ω => (S₁.Z_rv i p.1, S₂.Z_rv i p.2))
  have h2' : rvH (S₁.dist.prod S₂.dist) (fun p => (S₁.Z_rv i p.1, S₂.Z_rv i p.2)) =
      rvH S₁.dist (S₁.Z_rv i) + rvH S₂.dist (S₂.Z_rv i) := by
    unfold rvH; rw [map_prod_pair S₁.dist S₂.dist (S₁.Z_rv i) (S₂.Z_rv i)]; exact shannonEntropy_prod _ _
  exact heq.trans h2'

lemma schemeProd_R_Z_le (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq) :
    (schemeProd S₁ S₂ eFq).R_Z ≤
    ((S₁.L : ℝ) * S₁.R_Z + (S₂.L : ℝ) * S₂.R_Z) / ((S₁.L + S₂.L : ℕ) : ℝ) := by
  have hcardFq : Fintype.card S₂.Fq = Fintype.card S₁.Fq := Fintype.card_congr eFq.symm.toEquiv
  have hlog_pos : (0 : ℝ) < log2 (Fintype.card S₁.Fq : ℝ) := S₁.log2_card_Fq_pos
  have hL1_pos : (0 : ℝ) < (S₁.L : ℝ) := Nat.cast_pos.mpr S₁.hL
  have hL2_pos : (0 : ℝ) < (S₂.L : ℝ) := Nat.cast_pos.mpr S₂.hL
  have hL12_pos : (0 : ℝ) < ((S₁.L + S₂.L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left S₁.hL S₂.L)
  by_cases hne : (Finset.univ : Finset (User U V)).Nonempty
  · have hS : (schemeProd S₁ S₂ eFq).R_Z =
        (Finset.univ.sup' hne fun i => rvH (schemeProd S₁ S₂ eFq).dist ((schemeProd S₁ S₂ eFq).Z_rv i)) /
        (((S₁.L + S₂.L : ℕ) : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)) := by
      unfold Scheme.R_Z; rw [dite_eq_left hne]; rfl
    have hS1 : S₁.R_Z = (Finset.univ.sup' hne fun i => rvH S₁.dist (S₁.Z_rv i)) /
        ((S₁.L : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)) := by
      unfold Scheme.R_Z; rw [dite_eq_left hne]
    have hS2 : S₂.R_Z = (Finset.univ.sup' hne fun i => rvH S₂.dist (S₂.Z_rv i)) /
        ((S₂.L : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)) := by
      unfold Scheme.R_Z; rw [dite_eq_left hne, hcardFq]
    rw [hS, hS1, hS2]
    set a1 := Finset.univ.sup' hne fun i => rvH S₁.dist (S₁.Z_rv i)
    set a2 := Finset.univ.sup' hne fun i => rvH S₂.dist (S₂.Z_rv i)
    have hsup : Finset.univ.sup' hne
        (fun i => rvH (schemeProd S₁ S₂ eFq).dist ((schemeProd S₁ S₂ eFq).Z_rv i)) ≤ a1 + a2 := by
      rw [Finset.sup'_le_iff]; intro i hi
      rw [schemeProd_Zi_add S₁ S₂ eFq i]
      exact add_le_add (Finset.le_sup' (fun j => rvH S₁.dist (S₁.Z_rv j)) hi)
        (Finset.le_sup' (fun j => rvH S₂.dist (S₂.Z_rv j)) hi)
    have hrhs : ((S₁.L : ℝ) * (a1 / ((S₁.L : ℝ) * log2 (Fintype.card S₁.Fq : ℝ))) +
        (S₂.L : ℝ) * (a2 / ((S₂.L : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)))) /
        ((S₁.L + S₂.L : ℕ) : ℝ) =
        (a1 + a2) / (((S₁.L + S₂.L : ℕ) : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)) := by
      field_simp [ne_of_gt hlog_pos, ne_of_gt hL1_pos, ne_of_gt hL2_pos, ne_of_gt hL12_pos]
    rw [hrhs]
    exact div_le_div_of_nonneg_right hsup (by positivity)
  · have hS : (schemeProd S₁ S₂ eFq).R_Z = 0 := by unfold Scheme.R_Z; rw [dite_eq_right hne]
    have hS1 : S₁.R_Z = 0 := by unfold Scheme.R_Z; rw [dite_eq_right hne]
    have hS2 : S₂.R_Z = 0 := by unfold Scheme.R_Z; rw [dite_eq_right hne]
    rw [hS, hS1, hS2]; simp

lemma schemeProd_R_Sigma (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq) :
    (schemeProd S₁ S₂ eFq).R_Sigma =
    ((S₁.L : ℝ) * S₁.R_Sigma + (S₂.L : ℝ) * S₂.R_Sigma) / ((S₁.L + S₂.L : ℕ) : ℝ) := by
  have hcardFq : Fintype.card S₂.Fq = Fintype.card S₁.Fq := Fintype.card_congr eFq.symm.toEquiv
  have hlog_pos : (0 : ℝ) < log2 (Fintype.card S₁.Fq : ℝ) := S₁.log2_card_Fq_pos
  have hL1_pos : (0 : ℝ) < (S₁.L : ℝ) := Nat.cast_pos.mpr S₁.hL
  have hL2_pos : (0 : ℝ) < (S₂.L : ℝ) := Nat.cast_pos.mpr S₂.hL
  have hL12_pos : (0 : ℝ) < ((S₁.L + S₂.L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left S₁.hL S₂.L)
  have hZ_add : rvH (schemeProd S₁ S₂ eFq).dist (schemeProd S₁ S₂ eFq).ZSigma_rv =
      rvH S₁.dist S₁.ZSigma_rv + rvH S₂.dist S₂.ZSigma_rv := by
    have heq := schemeProd_rvH_push S₁ S₂ eFq (fun p : S₁.Ω × S₂.Ω => (S₁.ZSigma_rv p.1, S₂.ZSigma_rv p.2))
    have h2' : rvH (S₁.dist.prod S₂.dist) (fun p => (S₁.ZSigma_rv p.1, S₂.ZSigma_rv p.2)) =
        rvH S₁.dist S₁.ZSigma_rv + rvH S₂.dist S₂.ZSigma_rv := by
      unfold rvH; rw [map_prod_pair S₁.dist S₂.dist S₁.ZSigma_rv S₂.ZSigma_rv]; exact shannonEntropy_prod _ _
    exact heq.trans h2'
  unfold Scheme.R_Sigma
  change rvH (schemeProd S₁ S₂ eFq).dist (schemeProd S₁ S₂ eFq).ZSigma_rv /
      (((S₁.L + S₂.L : ℕ) : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)) = _
  rw [hZ_add, hcardFq]
  field_simp [ne_of_gt hlog_pos, ne_of_gt hL1_pos, ne_of_gt hL2_pos, ne_of_gt hL12_pos]

/-- The product of two valid schemes over isomorphic finite fields is valid, and its rates are the
    blocklength-weighted averages (exact for all rates when user key entropies are uniform). -/
theorem schemeProd_valid_and_rates (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq)
    (h1 : S₁.IsValid) (h2 : S₂.IsValid) :
    let S := schemeProd S₁ S₂ eFq
    S.IsValid ∧
    S.R_X1 = ((S₁.L : ℝ) * S₁.R_X1 + (S₂.L : ℝ) * S₂.R_X1) / ((S₁.L + S₂.L : ℕ) : ℝ) ∧
    S.R_Y1 = ((S₁.L : ℝ) * S₁.R_Y1 + (S₂.L : ℝ) * S₂.R_Y1) / ((S₁.L + S₂.L : ℕ) : ℝ) ∧
    S.xRate = ((S₁.L : ℝ) * S₁.xRate + (S₂.L : ℝ) * S₂.xRate) / ((S₁.L + S₂.L : ℕ) : ℝ) ∧
    S.yRate = ((S₁.L : ℝ) * S₁.yRate + (S₂.L : ℝ) * S₂.yRate) / ((S₁.L + S₂.L : ℕ) : ℝ) ∧
    (∀ i : User U V, rvH S.dist (S.Z_rv i) = rvH S₁.dist (S₁.Z_rv i) + rvH S₂.dist (S₂.Z_rv i)) ∧
    S.R_Z ≤ ((S₁.L : ℝ) * S₁.R_Z + (S₂.L : ℝ) * S₂.R_Z) / ((S₁.L + S₂.L : ℕ) : ℝ) ∧
    S.R_Sigma = ((S₁.L : ℝ) * S₁.R_Sigma + (S₂.L : ℝ) * S₂.R_Sigma) / ((S₁.L + S₂.L : ℕ) : ℝ) := by
  have hcardFq : Fintype.card S₂.Fq = Fintype.card S₁.Fq := Fintype.card_congr eFq.symm.toEquiv
  have hlog_pos : (0 : ℝ) < log2 (Fintype.card S₁.Fq : ℝ) := S₁.log2_card_Fq_pos
  have hL1_pos : (0 : ℝ) < (S₁.L : ℝ) := Nat.cast_pos.mpr S₁.hL
  have hL2_pos : (0 : ℝ) < (S₂.L : ℝ) := Nat.cast_pos.mpr S₂.hL
  have hL12_pos : (0 : ℝ) < ((S₁.L + S₂.L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left S₁.hL S₂.L)
  have hcomm_avg : ∀ {A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂],
      log2 (Fintype.card (A₁ × A₂) : ℝ) / (((S₁.L + S₂.L : ℕ) : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)) =
      ((S₁.L : ℝ) * (log2 (Fintype.card A₁ : ℝ) / ((S₁.L : ℝ) * log2 (Fintype.card S₁.Fq : ℝ))) +
       (S₂.L : ℝ) * (log2 (Fintype.card A₂ : ℝ) / ((S₂.L : ℝ) * log2 (Fintype.card S₂.Fq : ℝ)))) /
      ((S₁.L + S₂.L : ℕ) : ℝ) := by
    intro A₁ A₂ _ _ _ _
    have hc1 : (0 : ℝ) < (Fintype.card A₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hc2 : (0 : ℝ) < (Fintype.card A₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hcardFq, Fintype.card_prod, Nat.cast_mul]
    unfold log2
    rw [Real.log_mul (ne_of_gt hc1) (ne_of_gt hc2), add_div]
    field_simp [ne_of_gt hlog_pos, ne_of_gt hL1_pos, ne_of_gt hL2_pos, ne_of_gt hL12_pos]
  exact ⟨schemeProd_isValid S₁ S₂ eFq h1 h2, hcomm_avg, hcomm_avg, hcomm_avg, hcomm_avg,
    schemeProd_Zi_add S₁ S₂ eFq, schemeProd_R_Z_le S₁ S₂ eFq, schemeProd_R_Sigma S₁ S₂ eFq⟩

/-- `n + 1`-fold independent repetition of a scheme `S` paired with `S.Fq ≃+* S'.Fq`. -/
noncomputable def schemePowAux (S : Scheme U U₀ V V₀ T) :
    (n : ℕ) → Σ' (S' : Scheme U U₀ V V₀ T), (S.Fq ≃+* S'.Fq)
  | 0 => ⟨S, RingEquiv.refl S.Fq⟩
  | n + 1 =>
    let p := schemePowAux S n
    ⟨schemeProd S p.1 p.2, RingEquiv.refl S.Fq⟩

noncomputable def schemePow (S : Scheme U U₀ V V₀ T) (n : ℕ) : Scheme U U₀ V V₀ T :=
  (schemePowAux S n).1

noncomputable def schemePowEquiv (S : Scheme U U₀ V V₀ T) (n : ℕ) : S.Fq ≃+* (schemePow S n).Fq :=
  (schemePowAux S n).2

lemma schemePow_L (S : Scheme U U₀ V V₀ T) (n : ℕ) : (schemePow S n).L = (n + 1) * S.L := by
  induction n with
  | zero => simp [schemePow, schemePowAux]
  | succ k ih =>
    change S.L + (schemePow S k).L = (k + 1 + 1) * S.L
    rw [ih]; ring

lemma schemePow_valid_and_rates (S : Scheme U U₀ V V₀ T) (hS : S.IsValid) (n : ℕ) :
    (schemePow S n).IsValid ∧
    (schemePow S n).R_X1 = S.R_X1 ∧
    (schemePow S n).R_Y1 = S.R_Y1 ∧
    (schemePow S n).xRate = S.xRate ∧
    (schemePow S n).yRate = S.yRate ∧
    (∀ i : User U V, rvH (schemePow S n).dist ((schemePow S n).Z_rv i) =
      ((n + 1 : ℕ) : ℝ) * rvH S.dist (S.Z_rv i)) ∧
    (schemePow S n).R_Z = S.R_Z ∧
    (schemePow S n).R_Sigma = S.R_Sigma := by
  induction n with
  | zero =>
    refine ⟨hS, rfl, rfl, rfl, rfl, fun i => by simp only [Nat.zero_add, Nat.cast_one, one_mul]; rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hv, hRX, hRY, hx, hy, hZi, hRZ, hRS⟩
    have hprod := schemeProd_valid_and_rates S (schemePow S k) (schemePowEquiv S k) hS hv
    rcases hprod with ⟨hv', hRX', hRY', hx', hy', hZi', _, hRS'⟩
    have hLk : ((schemePow S k).L : ℝ) = ((k + 1 : ℕ) : ℝ) * (S.L : ℝ) := by
      exact_mod_cast schemePow_L S k
    have hLpos : (0 : ℝ) < (S.L : ℝ) := Nat.cast_pos.mpr S.hL
    have hLsum_pos : (0 : ℝ) < ((S.L + (schemePow S k).L : ℕ) : ℝ) := by
      push_cast; rw [hLk]; positivity
    have hdiv_eq : ∀ r : ℝ,
        ((S.L : ℝ) * r + ((schemePow S k).L : ℝ) * r) / ((S.L + (schemePow S k).L : ℕ) : ℝ) = r :=
      fun r => by
        rw [show (S.L : ℝ) * r + ((schemePow S k).L : ℝ) * r =
            ((S.L + (schemePow S k).L : ℕ) : ℝ) * r by push_cast; ring]
        exact mul_div_cancel_left₀ _ (ne_of_gt hLsum_pos)
    have hZi_new : ∀ i : User U V, rvH (schemePow S (k + 1)).dist ((schemePow S (k + 1)).Z_rv i) =
        ((k + 1 + 1 : ℕ) : ℝ) * rvH S.dist (S.Z_rv i) := fun i => by
      change rvH (schemeProd S (schemePow S k) (schemePowEquiv S k)).dist
        ((schemeProd S (schemePow S k) (schemePowEquiv S k)).Z_rv i) = _
      rw [hZi' i, hZi i]; push_cast; ring
    have hRZ_new : (schemePow S (k + 1)).R_Z = S.R_Z := by
      change (if h : (Finset.univ : Finset (User U V)).Nonempty then
          (Finset.univ.sup' h fun i => rvH (schemePow S (k + 1)).dist ((schemePow S (k + 1)).Z_rv i)) /
            (((schemePow S (k + 1)).L : ℝ) * log2 (Fintype.card S.Fq : ℝ))
        else 0) = S.R_Z
      unfold Scheme.R_Z
      split_ifs with hne
      · have hsup : Finset.univ.sup' hne (fun i => rvH (schemePow S (k + 1)).dist ((schemePow S (k + 1)).Z_rv i)) =
            ((k + 1 + 1 : ℕ) : ℝ) * Finset.univ.sup' hne (fun i => rvH S.dist (S.Z_rv i)) := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]; intro i hi
            rw [hZi_new i]
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => rvH S.dist (S.Z_rv j)) hi)
              (Nat.cast_nonneg _)
          · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun i => rvH S.dist (S.Z_rv i))
            rw [hmax, ← hZi_new i₀]
            exact Finset.le_sup' (fun i => rvH (schemePow S (k + 1)).dist ((schemePow S (k + 1)).Z_rv i)) hi₀
        rw [hsup]
        have hL' : ((schemePow S (k + 1)).L : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) * (S.L : ℝ) := by
          exact_mod_cast schemePow_L S (k + 1)
        rw [hL']
        have hlog : (0 : ℝ) < log2 (Fintype.card S.Fq : ℝ) := S.log2_card_Fq_pos
        have hk2 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
        field_simp [ne_of_gt hlog, ne_of_gt hLpos, ne_of_gt hk2]
      · rfl
    refine ⟨hv', ?_, ?_, ?_, ?_, hZi_new, hRZ_new, ?_⟩
    · change (schemeProd S (schemePow S k) (schemePowEquiv S k)).R_X1 = S.R_X1; rw [hRX', hRX]; exact hdiv_eq _
    · change (schemeProd S (schemePow S k) (schemePowEquiv S k)).R_Y1 = S.R_Y1; rw [hRY', hRY]; exact hdiv_eq _
    · change (schemeProd S (schemePow S k) (schemePowEquiv S k)).xRate = S.xRate; rw [hx', hx]; exact hdiv_eq _
    · change (schemeProd S (schemePow S k) (schemePowEquiv S k)).yRate = S.yRate; rw [hy', hy]; exact hdiv_eq _
    · change (schemeProd S (schemePow S k) (schemePowEquiv S k)).R_Sigma = S.R_Sigma; rw [hRS', hRS]; exact hdiv_eq _

/-- Helper: given positive blocklengths `L1, L2`, `lam ∈ (0, 1)`, and `δ > 0`, there exist positive
    integers `n1, n2 ≥ 1` with `|n2 * L2 / (n1 * L1 + n2 * L2) - lam| < δ`. -/
lemma exists_block_weights (L1 L2 : ℕ) (hL1 : 0 < L1) (hL2 : 0 < L2)
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n1 n2 : ℕ, 1 ≤ n1 ∧ 1 ≤ n2 ∧
      |((n2 : ℝ) * (L2 : ℝ)) / ((n1 : ℝ) * (L1 : ℝ) + (n2 : ℝ) * (L2 : ℝ)) - lam| < δ := by
  have hL1R : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.mpr hL1
  have hL2R : (0 : ℝ) < (L2 : ℝ) := Nat.cast_pos.mpr hL2
  have h1m : 0 < 1 - lam := sub_pos.mpr h1
  have hmin_pos : 0 < min (lam * (L1 : ℝ)) ((1 - lam) * (L2 : ℝ)) :=
    lt_min (mul_pos h0 hL1R) (mul_pos h1m hL2R)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ((L1 : ℝ) + (L2 : ℝ))) / (δ * ((L1 : ℝ) * (L2 : ℝ))) +
    2 / min (lam * (L1 : ℝ)) ((1 - lam) * (L2 : ℝ)))
  have hN_gt1 : 2 / min (lam * (L1 : ℝ)) ((1 - lam) * (L2 : ℝ)) < (N : ℝ) := by
    have : 0 < (2 * ((L1 : ℝ) + (L2 : ℝ))) / (δ * ((L1 : ℝ) * (L2 : ℝ))) := by positivity
    linarith
  have hN_gt2 : (2 * ((L1 : ℝ) + (L2 : ℝ))) / (δ * ((L1 : ℝ) * (L2 : ℝ))) < (N : ℝ) := by
    have : 0 < 2 / min (lam * (L1 : ℝ)) ((1 - lam) * (L2 : ℝ)) := by positivity
    linarith
  set n1 : ℕ := Nat.floor ((N : ℝ) * (1 - lam) * (L2 : ℝ))
  set n2 : ℕ := Nat.floor ((N : ℝ) * lam * (L1 : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt1
  have hN1_gt : (2 : ℝ) < (N : ℝ) * (1 - lam) * (L2 : ℝ) := by
    have h1' := (div_lt_iff₀ hmin_pos).mp hN_gt1
    have hle := min_le_right (lam * (L1 : ℝ)) ((1 - lam) * (L2 : ℝ))
    nlinarith
  have hN2_gt : (2 : ℝ) < (N : ℝ) * lam * (L1 : ℝ) := by
    have h1' := (div_lt_iff₀ hmin_pos).mp hN_gt1
    have hle := min_le_left (lam * (L1 : ℝ)) ((1 - lam) * (L2 : ℝ))
    nlinarith
  have hn1 : 1 ≤ n1 := Nat.le_floor (by norm_num; linarith)
  have hn2 : 1 ≤ n2 := Nat.le_floor (by norm_num; linarith)
  refine ⟨n1, n2, hn1, hn2, ?_⟩
  set denom : ℝ := (n1 : ℝ) * (L1 : ℝ) + (n2 : ℝ) * (L2 : ℝ)
  have hdenom_pos : 0 < denom := by
    have : (0 : ℝ) < (n1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (n2 : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hfl1_le : (n1 : ℝ) ≤ (N : ℝ) * (1 - lam) * (L2 : ℝ) := Nat.floor_le (by positivity)
  have hfl1_gt : (N : ℝ) * (1 - lam) * (L2 : ℝ) - 1 < (n1 : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) * (1 - lam) * (L2 : ℝ)); linarith
  have hfl2_le : (n2 : ℝ) ≤ (N : ℝ) * lam * (L1 : ℝ) := Nat.floor_le (by positivity)
  have hfl2_gt : (N : ℝ) * lam * (L1 : ℝ) - 1 < (n2 : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) * lam * (L1 : ℝ)); linarith
  have hnum_abs : |(n2 : ℝ) * (L2 : ℝ) - lam * denom| ≤ (L1 : ℝ) + (L2 : ℝ) := by
    have heq : (n2 : ℝ) * (L2 : ℝ) - lam * denom =
        (1 - lam) * ((n2 : ℝ) - (N : ℝ) * lam * (L1 : ℝ)) * (L2 : ℝ) -
        lam * ((n1 : ℝ) - (N : ℝ) * (1 - lam) * (L2 : ℝ)) * (L1 : ℝ) := by
      dsimp [denom]; ring
    rw [heq]
    have h1a : |(n2 : ℝ) - (N : ℝ) * lam * (L1 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2a : |(n1 : ℝ) - (N : ℝ) * (1 - lam) * (L2 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |(1 - lam) * ((n2 : ℝ) - (N : ℝ) * lam * (L1 : ℝ)) * (L2 : ℝ) -
        lam * ((n1 : ℝ) - (N : ℝ) * (1 - lam) * (L2 : ℝ)) * (L1 : ℝ)|
        ≤ |(1 - lam) * ((n2 : ℝ) - (N : ℝ) * lam * (L1 : ℝ)) * (L2 : ℝ)| +
          |lam * ((n1 : ℝ) - (N : ℝ) * (1 - lam) * (L2 : ℝ)) * (L1 : ℝ)| := abs_sub _ _
      _ = (1 - lam) * (L2 : ℝ) * |(n2 : ℝ) - (N : ℝ) * lam * (L1 : ℝ)| +
          lam * (L1 : ℝ) * |(n1 : ℝ) - (N : ℝ) * (1 - lam) * (L2 : ℝ)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos h1m,
              abs_of_pos h0, abs_of_pos hL1R, abs_of_pos hL2R]; ring
      _ ≤ (1 - lam) * (L2 : ℝ) * 1 + lam * (L1 : ℝ) * 1 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left h1a (by positivity))
              (mul_le_mul_of_nonneg_left h2a (by positivity))
      _ ≤ (L1 : ℝ) + (L2 : ℝ) := by nlinarith
  have hdenom_lb : (N : ℝ) * ((L1 : ℝ) * (L2 : ℝ)) / 2 < denom := by
    have h1' : (N : ℝ) * (1 - lam) * (L2 : ℝ) / 2 < (n1 : ℝ) := by linarith
    have h2' : (N : ℝ) * lam * (L1 : ℝ) / 2 < (n2 : ℝ) := by linarith
    dsimp [denom]; nlinarith
  have hratio : |((n2 : ℝ) * (L2 : ℝ)) / denom - lam| = |(n2 : ℝ) * (L2 : ℝ) - lam * denom| / denom := by
    rw [show ((n2 : ℝ) * (L2 : ℝ)) / denom - lam = ((n2 : ℝ) * (L2 : ℝ) - lam * denom) / denom by
      field_simp [ne_of_gt hdenom_pos], abs_div, abs_of_pos hdenom_pos]
  rw [hratio, div_lt_iff₀ hdenom_pos]
  have h2' : 2 * ((L1 : ℝ) + (L2 : ℝ)) < (N : ℝ) * (δ * ((L1 : ℝ) * (L2 : ℝ))) :=
    (div_lt_iff₀ (by positivity : 0 < δ * ((L1 : ℝ) * (L2 : ℝ)))).mp hN_gt2
  nlinarith

/-- **Time-sharing in `R_star`**: For any two valid schemes `S₁, S₂` over isomorphic finite fields
    and any `lam ∈ [0, 1]`, the convex combination `(1 - lam) • S₁.rateTuple + lam • S₂.rateTuple`
    belongs to `R_star`. -/
theorem time_sharing_R_star (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq)
    (h1 : S₁.IsValid) (h2 : S₂.IsValid) (lam : ℝ) (h0 : 0 ≤ lam) (h1' : lam ≤ 1) :
    (fun j : Fin 6 => (1 - lam) * S₁.rateTuple j + lam * S₂.rateTuple j) ∈ R_star U U₀ V V₀ T := by
  rcases eq_or_lt_of_le h0 with rfl | h0pos
  · have heq : (fun j : Fin 6 => (1 - (0 : ℝ)) * S₁.rateTuple j + 0 * S₂.rateTuple j) = S₁.rateTuple := by
      funext j; simp
    rw [heq]
    exact subset_closure ⟨S₁.rateTuple, ⟨S₁, h1, rfl⟩, fun _ => le_rfl⟩
  rcases eq_or_lt_of_le h1' with rfl | h1lt
  · have heq : (fun j : Fin 6 => (1 - (1 : ℝ)) * S₁.rateTuple j + 1 * S₂.rateTuple j) = S₂.rateTuple := by
      funext j; simp
    rw [heq]
    exact subset_closure ⟨S₂.rateTuple, ⟨S₂, h2, rfl⟩, fun _ => le_rfl⟩
  rw [R_star, Metric.mem_closure_iff]
  intro ε hε
  set M : ℝ := 1 + ∑ j : Fin 6, |S₂.rateTuple j - S₁.rateTuple j|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ j : Fin 6, |S₂.rateTuple j - S₁.rateTuple j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨n1, n2, hn1, hn2, hlam_diff⟩ :=
    exists_block_weights S₁.L S₂.L S₁.hL S₂.hL lam h0pos h1lt (ε / M) (div_pos hε hMpos)
  let P1 := schemePow S₁ (n1 - 1)
  let P2 := schemePow S₂ (n2 - 1)
  have hP1 := schemePow_valid_and_rates S₁ h1 (n1 - 1)
  have hP2 := schemePow_valid_and_rates S₂ h2 (n2 - 1)
  let e12 : P1.Fq ≃+* P2.Fq :=
    (schemePowEquiv S₁ (n1 - 1)).symm.trans (eFq.trans (schemePowEquiv S₂ (n2 - 1)))
  let S := schemeProd P1 P2 e12
  have hS := schemeProd_valid_and_rates P1 P2 e12 hP1.1 hP2.1
  have hLP1 : (P1.L : ℝ) = (n1 : ℝ) * (S₁.L : ℝ) := by
    have : P1.L = n1 * S₁.L := by
      have := schemePow_L S₁ (n1 - 1); rwa [Nat.sub_add_cancel hn1] at this
    exact_mod_cast this
  have hLP2 : (P2.L : ℝ) = (n2 : ℝ) * (S₂.L : ℝ) := by
    have : P2.L = n2 * S₂.L := by
      have := schemePow_L S₂ (n2 - 1); rwa [Nat.sub_add_cancel hn2] at this
    exact_mod_cast this
  set denom : ℝ := (n1 : ℝ) * (S₁.L : ℝ) + (n2 : ℝ) * (S₂.L : ℝ)
  have hdenom_pos : 0 < denom := by
    have : (0 : ℝ) < (n1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (n2 : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (S₁.L : ℝ) := Nat.cast_pos.mpr S₁.hL
    have : (0 : ℝ) < (S₂.L : ℝ) := Nat.cast_pos.mpr S₂.hL
    positivity
  set lam' : ℝ := ((n2 : ℝ) * (S₂.L : ℝ)) / denom
  have h1lam' : 1 - lam' = ((n1 : ℝ) * (S₁.L : ℝ)) / denom := by
    have hd : (n1 : ℝ) * (S₁.L : ℝ) + (n2 : ℝ) * (S₂.L : ℝ) ≠ 0 := ne_of_gt hdenom_pos
    dsimp [lam', denom]; field_simp [hd]; ring
  let q : Fin 6 → ℝ := fun j => (1 - lam') * S₁.rateTuple j + lam' * S₂.rateTuple j
  refine ⟨q, ⟨S.rateTuple, ⟨S, hS.1, rfl⟩, fun j => ?_⟩, ?_⟩
  · have hP12_L : ((P1.L + P2.L : ℕ) : ℝ) = denom := by push_cast; rw [hLP1, hLP2]
    have hrew : ∀ a b : ℝ, ((P1.L : ℝ) * a + (P2.L : ℝ) * b) / ((P1.L + P2.L : ℕ) : ℝ) =
        (1 - lam') * a + lam' * b := fun a b => by
      rw [hLP1, hLP2, hP12_L, h1lam']; dsimp [lam']; ring
    fin_cases j
    · simp only [Scheme.rateTuple, q]; rw [hS.2.1, hP1.2.1, hP2.2.1, hrew]
    · simp only [Scheme.rateTuple, q]; rw [hS.2.2.1, hP1.2.2.1, hP2.2.2.1, hrew]
    · simp only [Scheme.rateTuple, q]; rw [hS.2.2.2.1, hP1.2.2.2.1, hP2.2.2.2.1, hrew]
    · simp only [Scheme.rateTuple, q]; rw [hS.2.2.2.2.1, hP1.2.2.2.2.1, hP2.2.2.2.2.1, hrew]
    · simp only [Scheme.rateTuple, q]
      calc S.R_Z ≤ ((P1.L : ℝ) * P1.R_Z + (P2.L : ℝ) * P2.R_Z) / ((P1.L + P2.L : ℕ) : ℝ) := hS.2.2.2.2.2.2.1
        _ = (1 - lam') * S₁.R_Z + lam' * S₂.R_Z := by rw [hP1.2.2.2.2.2.2.1, hP2.2.2.2.2.2.2.1, hrew]
    · simp only [Scheme.rateTuple, q]; rw [hS.2.2.2.2.2.2.2, hP1.2.2.2.2.2.2.2, hP2.2.2.2.2.2.2.2, hrew]
  · rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, abs_sub_comm]
    have hdiff_j : q j - ((1 - lam) * S₁.rateTuple j + lam * S₂.rateTuple j) =
        (lam' - lam) * (S₂.rateTuple j - S₁.rateTuple j) := by dsimp [q]; ring
    rw [hdiff_j, abs_mul]
    have hle_M : |S₂.rateTuple j - S₁.rateTuple j| < M := by
      have h1'' : |S₂.rateTuple j - S₁.rateTuple j| ≤ ∑ k : Fin 6, |S₂.rateTuple k - S₁.rateTuple k| :=
        Finset.single_le_sum (f := fun k => |S₂.rateTuple k - S₁.rateTuple k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    calc |lam' - lam| * |S₂.rateTuple j - S₁.rateTuple j|
        ≤ (ε / M) * |S₂.rateTuple j - S₁.rateTuple j| :=
            mul_le_mul_of_nonneg_right (le_of_lt hlam_diff) (abs_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_left hle_M (div_pos hε hMpos)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hMpos)

/-- **Uniform-key time-sharing in `R_real_cl`** (used for Theorem 2 Part 3):
    If both `S₁` and `S₂` have uniform per-user key entropy (`∀ i, H(Z_i) = R_Z * L * log₂ q`),
    then every convex combination `(1 - lam) • S₁.rateTuple + lam • S₂.rateTuple` lies in
    the realized closure `R_real_cl` (with exact equality on `R_Z`!). -/
theorem time_sharing_R_real_cl_uniform (S₁ S₂ : Scheme U U₀ V V₀ T) (eFq : S₁.Fq ≃+* S₂.Fq)
    (h1 : S₁.IsValid) (h2 : S₂.IsValid)
    (hunif1 : ∀ i : User U V, rvH S₁.dist (S₁.Z_rv i) = S₁.R_Z * ((S₁.L : ℝ) * log2 (Fintype.card S₁.Fq : ℝ)))
    (hunif2 : ∀ i : User U V, rvH S₂.dist (S₂.Z_rv i) = S₂.R_Z * ((S₂.L : ℝ) * log2 (Fintype.card S₂.Fq : ℝ)))
    (hneU : (Finset.univ : Finset (User U V)).Nonempty)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1' : lam ≤ 1) :
    (fun j : Fin 6 => (1 - lam) * S₁.rateTuple j + lam * S₂.rateTuple j) ∈ R_real_cl U U₀ V V₀ T := by
  rcases eq_or_lt_of_le h0 with rfl | h0pos
  · have heq : (fun j : Fin 6 => (1 - (0 : ℝ)) * S₁.rateTuple j + 0 * S₂.rateTuple j) = S₁.rateTuple := by
      funext j; simp
    rw [heq]; exact subset_closure ⟨S₁, h1, rfl⟩
  rcases eq_or_lt_of_le h1' with rfl | h1lt
  · have heq : (fun j : Fin 6 => (1 - (1 : ℝ)) * S₁.rateTuple j + 1 * S₂.rateTuple j) = S₂.rateTuple := by
      funext j; simp
    rw [heq]; exact subset_closure ⟨S₂, h2, rfl⟩
  rw [R_real_cl, Metric.mem_closure_iff]
  intro ε hε
  set M : ℝ := 1 + ∑ j : Fin 6, |S₂.rateTuple j - S₁.rateTuple j|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ j : Fin 6, |S₂.rateTuple j - S₁.rateTuple j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨n1, n2, hn1, hn2, hlam_diff⟩ :=
    exists_block_weights S₁.L S₂.L S₁.hL S₂.hL lam h0pos h1lt (ε / M) (div_pos hε hMpos)
  let P1 := schemePow S₁ (n1 - 1)
  let P2 := schemePow S₂ (n2 - 1)
  have hP1 := schemePow_valid_and_rates S₁ h1 (n1 - 1)
  have hP2 := schemePow_valid_and_rates S₂ h2 (n2 - 1)
  let e12 : P1.Fq ≃+* P2.Fq :=
    (schemePowEquiv S₁ (n1 - 1)).symm.trans (eFq.trans (schemePowEquiv S₂ (n2 - 1)))
  let S := schemeProd P1 P2 e12
  have hS := schemeProd_valid_and_rates P1 P2 e12 hP1.1 hP2.1
  have hLP1 : (P1.L : ℝ) = (n1 : ℝ) * (S₁.L : ℝ) := by
    have : P1.L = n1 * S₁.L := by
      have := schemePow_L S₁ (n1 - 1); rwa [Nat.sub_add_cancel hn1] at this
    exact_mod_cast this
  have hLP2 : (P2.L : ℝ) = (n2 : ℝ) * (S₂.L : ℝ) := by
    have : P2.L = n2 * S₂.L := by
      have := schemePow_L S₂ (n2 - 1); rwa [Nat.sub_add_cancel hn2] at this
    exact_mod_cast this
  set denom : ℝ := (n1 : ℝ) * (S₁.L : ℝ) + (n2 : ℝ) * (S₂.L : ℝ)
  have hdenom_pos : 0 < denom := by
    have : (0 : ℝ) < (n1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (n2 : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (S₁.L : ℝ) := Nat.cast_pos.mpr S₁.hL
    have : (0 : ℝ) < (S₂.L : ℝ) := Nat.cast_pos.mpr S₂.hL
    positivity
  set lam' : ℝ := ((n2 : ℝ) * (S₂.L : ℝ)) / denom
  have h1lam' : 1 - lam' = ((n1 : ℝ) * (S₁.L : ℝ)) / denom := by
    have hd : (n1 : ℝ) * (S₁.L : ℝ) + (n2 : ℝ) * (S₂.L : ℝ) ≠ 0 := ne_of_gt hdenom_pos
    dsimp [lam', denom]; field_simp [hd]; ring
  have hcardFq : Fintype.card S₂.Fq = Fintype.card S₁.Fq := Fintype.card_congr eFq.symm.toEquiv
  have hSRZ_eq : S.R_Z = (1 - lam') * S₁.R_Z + lam' * S₂.R_Z := by
    have hconst : ∀ i : User U V, rvH S.dist (S.Z_rv i) =
        ((n1 : ℝ) * (S₁.L : ℝ) * S₁.R_Z + (n2 : ℝ) * (S₂.L : ℝ) * S₂.R_Z) *
          log2 (Fintype.card S₁.Fq : ℝ) := fun i => by
      rw [hS.2.2.2.2.2.1 i, hP1.2.2.2.2.2.1 i, hP2.2.2.2.2.2.1 i, hunif1 i, hunif2 i, hcardFq]
      have hn1' : ((n1 - 1 + 1 : ℕ) : ℝ) = (n1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
      have hn2' : ((n2 - 1 + 1 : ℕ) : ℝ) = (n2 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn2
      rw [hn1', hn2']; ring
    have hsup : Finset.univ.sup' hneU (fun i => rvH S.dist (S.Z_rv i)) =
        ((n1 : ℝ) * (S₁.L : ℝ) * S₁.R_Z + (n2 : ℝ) * (S₂.L : ℝ) * S₂.R_Z) *
          log2 (Fintype.card S₁.Fq : ℝ) := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro i _; rw [hconst i]
      · obtain ⟨i₀, hi₀⟩ := hneU
        rw [← hconst i₀]; exact Finset.le_sup' (fun i => rvH S.dist (S.Z_rv i)) hi₀
    have hSRZ_def : S.R_Z = (Finset.univ.sup' hneU (fun i => rvH S.dist (S.Z_rv i))) /
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.R_Z; rw [dite_eq_left hneU]
    rw [hSRZ_def, hsup]
    have hSL : (S.L : ℝ) = denom := by change ((P1.L + P2.L : ℕ) : ℝ) = denom; push_cast; rw [hLP1, hLP2]
    have hSFq : Fintype.card S.Fq = Fintype.card S₁.Fq :=
      Fintype.card_congr (schemePowEquiv S₁ (n1 - 1)).symm.toEquiv
    rw [hSL, hSFq, h1lam']
    have hlog : (0 : ℝ) < log2 (Fintype.card S₁.Fq : ℝ) := S₁.log2_card_Fq_pos
    have hd : (n1 : ℝ) * (S₁.L : ℝ) + (n2 : ℝ) * (S₂.L : ℝ) ≠ 0 := ne_of_gt hdenom_pos
    dsimp [lam', denom]; field_simp [ne_of_gt hlog, hd]
  have hSrate : S.rateTuple = fun j => (1 - lam') * S₁.rateTuple j + lam' * S₂.rateTuple j := by
    have hP12_L : ((P1.L + P2.L : ℕ) : ℝ) = denom := by push_cast; rw [hLP1, hLP2]
    have hrew : ∀ a b : ℝ, ((P1.L : ℝ) * a + (P2.L : ℝ) * b) / ((P1.L + P2.L : ℕ) : ℝ) =
        (1 - lam') * a + lam' * b := fun a b => by
      rw [hLP1, hLP2, hP12_L, h1lam']; dsimp [lam']; ring
    funext j; fin_cases j
    · simp only [Scheme.rateTuple]; rw [hS.2.1, hP1.2.1, hP2.2.1, hrew]
    · simp only [Scheme.rateTuple]; rw [hS.2.2.1, hP1.2.2.1, hP2.2.2.1, hrew]
    · simp only [Scheme.rateTuple]; rw [hS.2.2.2.1, hP1.2.2.2.1, hP2.2.2.2.1, hrew]
    · simp only [Scheme.rateTuple]; rw [hS.2.2.2.2.1, hP1.2.2.2.2.1, hP2.2.2.2.2.1, hrew]
    · simp only [Scheme.rateTuple]; exact hSRZ_eq
    · simp only [Scheme.rateTuple]; rw [hS.2.2.2.2.2.2.2, hP1.2.2.2.2.2.2.2, hP2.2.2.2.2.2.2.2, hrew]
  refine ⟨S.rateTuple, ⟨S, hS.1, rfl⟩, ?_⟩
  rw [hSrate, dist_pi_lt_iff hε]
  intro j
  rw [Real.dist_eq, abs_sub_comm]
  have hdiff_j : ((1 - lam') * S₁.rateTuple j + lam' * S₂.rateTuple j) -
      ((1 - lam) * S₁.rateTuple j + lam * S₂.rateTuple j) =
      (lam' - lam) * (S₂.rateTuple j - S₁.rateTuple j) := by ring
  rw [hdiff_j, abs_mul]
  have hle_M : |S₂.rateTuple j - S₁.rateTuple j| < M := by
    have h1'' : |S₂.rateTuple j - S₁.rateTuple j| ≤ ∑ k : Fin 6, |S₂.rateTuple k - S₁.rateTuple k| :=
      Finset.single_le_sum (f := fun k => |S₂.rateTuple k - S₁.rateTuple k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  calc |lam' - lam| * |S₂.rateTuple j - S₁.rateTuple j|
      ≤ (ε / M) * |S₂.rateTuple j - S₁.rateTuple j| :=
          mul_le_mul_of_nonneg_right (le_of_lt hlam_diff) (abs_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_left hle_M (div_pos hε hMpos)
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hMpos)

end TimeSharing

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

