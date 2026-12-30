import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.BasicTools
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.CorollaryC7Barrier

/-!
# Theorem 3: Lower Bound `s* ≥ 12`, Six-Vertex Exclusion, and `s* = 12` Characterization

Formalizes Theorem 3 (`thm:lower`(a)–(d)) of
*Tighter Bounds on the Smallest Superadditive Pair for the Shannon Capacity of Graphs*:
* Part (a): Complete classification of all graphs on at most 6 vertices into
  `α(G) = χ̄(G)`, `G ≡_co C₅`, or `G ≃g C₅ ⊔ K₁`, yielding `Θ(G) = ϑ(G)` and `n_ϑ ≥ 7`.
* Part (b): `s* ≥ 12` and exclusion of 6-vertex factors from minimum-order superadditive pairs.
* Part (c): Exact `C₅`-free 7-vertex classification (`C₇` and `C̄₇`), combined with the certified
  `2¹¹ = 2048` two-vertex `C₅`-extension census to characterize `s* = 12` via the 8 explicit
  7-vertex graphs `{C₇, C̄₇, F₁, …, F₆}`.
* Part (d): Deduction of `α(C₅ ⊠ F) < Θ(C₅) Θ(F)` from `α(C₅ ⊠ F)² < 5 α(F^{⊠2})`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonUnionProductAntiflag

/-! ## Helper: `Θ(C₅) = ϑ(C₅) = √5` and `Θ(C₅ ⊔ K₁) = ϑ(C₅ ⊔ K₁) = √5 + 1` -/

theorem shannonCapacity_cycle5_eq : shannonCapacity (cycleGraph 5) = Real.sqrt 5 :=
  le_antisymm ((shannonCapacity_le_lovaszTheta _).trans lovaszTheta_cycle5_le)
    sqrt5_le_shannonCapacity_cycle5

theorem lovaszTheta_cycle5_eq : lovaszTheta (cycleGraph 5) = Real.sqrt 5 :=
  le_antisymm lovaszTheta_cycle5_le
    (sqrt5_le_shannonCapacity_cycle5.trans (shannonCapacity_le_lovaszTheta _))

theorem capacity_eq_theta_cycle5_union_K1 :
    shannonCapacity (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) =
      lovaszTheta (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) := by
  have hK1_ind : indepNumber (⊤ : SimpleGraph Unit) = 1 :=
    le_antisymm (by simpa using indepNumber_le_card (⊤ : SimpleGraph Unit)) (one_le_indepNumber _)
  have hK1_cc : HasCliqueCover (⊤ : SimpleGraph Unit) (indepNumber (⊤ : SimpleGraph Unit)) := by
    rw [hK1_ind]
    exact ⟨fun _ => 0, fun u v _ hne => absurd (Subsingleton.elim u v) hne⟩
  have hK1_θ : lovaszTheta (⊤ : SimpleGraph Unit) = 1 := by
    have h := indep_eq_capacity_eq_theta_of_cliqueCover hK1_cc
    rw [← h.2, ← h.1, hK1_ind]; simp
  have hswap : disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit) ≃g
      disjointUnionGraph (⊤ : SimpleGraph Unit) (cycleGraph 5) :=
    ⟨Equiv.sumComm _ _, fun {x y} => by cases x <;> cases y <;> simp [disjointUnionGraph]⟩
  have hΘ_eq : shannonCapacity (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) =
      Real.sqrt 5 + 1 := by
    rw [capacity_relabel hswap, shannonCapacity_disjointUnion_of_cliqueCover _ _ hK1_cc,
      shannonCapacity_cycle5_eq]
    have hK1_Θ : shannonCapacity (⊤ : SimpleGraph Unit) = 1 := by
      have h := indep_eq_capacity_eq_theta_of_cliqueCover hK1_cc
      rw [← h.1, hK1_ind]; simp
    rw [hK1_Θ]; ring
  have hθ_le : lovaszTheta (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) ≤
      Real.sqrt 5 + 1 := by
    have h := lovaszTheta_disjointUnion_le (cycleGraph 5) (⊤ : SimpleGraph Unit)
    rw [lovaszTheta_cycle5_eq, hK1_θ] at h
    exact h
  exact le_antisymm (shannonCapacity_le_lovaszTheta _) (hθ_le.trans hΘ_eq.symm.le)

theorem capacity_eq_theta_cycle5_union_Kbar2 :
    shannonCapacity (disjointUnionGraph (cycleGraph 5) (⊥ : SimpleGraph (Fin 2))) =
      lovaszTheta (disjointUnionGraph (cycleGraph 5) (⊥ : SimpleGraph (Fin 2))) := by
  have hK2_ind : indepNumber (⊥ : SimpleGraph (Fin 2)) = 2 := by
    refine le_antisymm (by simpa using indepNumber_le_card (⊥ : SimpleGraph (Fin 2))) ?_
    exact le_indepNumber_iff.2 ⟨Finset.univ, fun _ _ _ _ h => h, by simp⟩
  have hK2_cc : HasCliqueCover (⊥ : SimpleGraph (Fin 2)) (indepNumber (⊥ : SimpleGraph (Fin 2))) := by
    rw [hK2_ind]
    exact ⟨id, fun u v heq hne => absurd heq hne⟩
  have hK2_θ : lovaszTheta (⊥ : SimpleGraph (Fin 2)) = 2 := by
    have h := indep_eq_capacity_eq_theta_of_cliqueCover hK2_cc
    rw [← h.2, ← h.1, hK2_ind]; simp
  have hswap : disjointUnionGraph (cycleGraph 5) (⊥ : SimpleGraph (Fin 2)) ≃g
      disjointUnionGraph (⊥ : SimpleGraph (Fin 2)) (cycleGraph 5) :=
    ⟨Equiv.sumComm _ _, fun {x y} => by cases x <;> cases y <;> simp [disjointUnionGraph]⟩
  have hΘ_eq : shannonCapacity (disjointUnionGraph (cycleGraph 5) (⊥ : SimpleGraph (Fin 2))) =
      Real.sqrt 5 + 2 := by
    rw [capacity_relabel hswap, shannonCapacity_disjointUnion_of_cliqueCover _ _ hK2_cc,
      shannonCapacity_cycle5_eq]
    have hK2_Θ : shannonCapacity (⊥ : SimpleGraph (Fin 2)) = 2 := by
      have h := indep_eq_capacity_eq_theta_of_cliqueCover hK2_cc
      rw [← h.1, hK2_ind]; simp
    rw [hK2_Θ]; ring
  have hθ_le : lovaszTheta (disjointUnionGraph (cycleGraph 5) (⊥ : SimpleGraph (Fin 2))) ≤
      Real.sqrt 5 + 2 := by
    have h := lovaszTheta_disjointUnion_le (cycleGraph 5) (⊥ : SimpleGraph (Fin 2))
    rw [lovaszTheta_cycle5_eq, hK2_θ] at h
    exact h
  exact le_antisymm (shannonCapacity_le_lovaszTheta _) (hθ_le.trans hΘ_eq.symm.le)

/-! ## Five-vertex characterization: `α(G) = ω(G) = 2 ⇒ G ≃g C₅` -/

private theorem not_adj_of_indep2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hω : indepNumber Gᶜ ≤ 2) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj a c) : ¬ G.Adj b c := by
  classical
  intro h3
  have hI : IsIndepSet Gᶜ ({a, b, c} : Finset V) := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy.1 rfl
    · exact hxy.2 h1
    · exact hxy.2 h2
    · exact hxy.2 h1.symm
    · exact hxy.1 rfl
    · exact hxy.2 h3
    · exact hxy.2 h2.symm
    · exact hxy.2 h3.symm
    · exact hxy.1 rfl
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have := card_le_indepNumber hI
  omega

private theorem adj_of_alpha2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hα : indepNumber G ≤ 2) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ G.Adj a b) (h2 : ¬ G.Adj a c) : G.Adj b c := by
  classical
  by_contra h3
  have hI : IsIndepSet G ({a, b, c} : Finset V) := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact G.irrefl hxy
    · exact h1 hxy
    · exact h2 hxy
    · exact h1 hxy.symm
    · exact G.irrefl hxy
    · exact h3 hxy
    · exact h2 hxy.symm
    · exact h3 hxy.symm
    · exact G.irrefl hxy
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have := card_le_indepNumber hI
  omega

private theorem cycleGraph5_adj_iff : ∀ a b : Fin 5,
    (cycleGraph 5).Adj a b ↔
      (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 0) ∨
      (a.1 = 1 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 1) ∨ (a.1 = 2 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 2) ∨
      (a.1 = 4 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 4) := by
  intro a b
  change ((a : ZMod 5) ≠ (b : ZMod 5) ∧ ((a : ZMod 5) - (b : ZMod 5) = 1 ∨ (b : ZMod 5) - (a : ZMod 5) = 1)) ↔ _
  revert a b
  decide

/-- Every 5-vertex graph with `α(G) = 2` and `ω(G) = 2` is isomorphic to `C₅`. -/
theorem five_vertex_alpha2_omega2_iso_C5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 5)
    (hα : indepNumber G ≤ 2) (hω : indepNumber Gᶜ ≤ 2) :
    Nonempty (G ≃g cycleGraph 5) := by
  classical
  -- Step 1: Every vertex has degree exactly 2
  have hdeg2 : ∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card = 2 := by
    intro v
    set N := Finset.univ.filter (fun u => G.Adj v u)
    set M := (Finset.univ.erase v).filter (fun u => ¬ G.Adj v u)
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]
      intro u hu hm
      exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hu).2
    have hunion : N ∪ M = Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, N, M]
      by_cases huv : u = v
      · subst huv; simp [G.irrefl]
      · simp [huv, em]
    have hsum : N.card + M.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hcard]
    have hNle : N.card ≤ 2 := by
      have hI : IsIndepSet G N := by
        intro a ha b hb hab
        have hva : G.Adj v a := (Finset.mem_filter.mp ha).2
        have hvb : G.Adj v b := (Finset.mem_filter.mp hb).2
        exact not_adj_of_indep2 hω hva.ne hvb.ne hab.ne hva hvb hab
      exact (card_le_indepNumber hI).trans hα
    have hMle : M.card ≤ 2 := by
      have hI : IsIndepSet Gᶜ M := by
        intro a ha b hb hab
        have hma := Finset.mem_filter.mp ha
        have hmb := Finset.mem_filter.mp hb
        have hva : v ≠ a := (Finset.mem_erase.mp hma.1).1.symm
        have hvb : v ≠ b := (Finset.mem_erase.mp hmb.1).1.symm
        exact hab.2 (adj_of_alpha2 hα hva hvb hab.1 hma.2 hmb.2)
      exact (card_le_indepNumber hI).trans hω
    omega
  -- Step 2: Construct explicit 5-cycle ordering v0 - v1 - v2 - v3 - v4 - v0
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hne
  have hN0 : (Finset.univ.filter (fun u => G.Adj v0 u)).card = 2 := hdeg2 v0
  obtain ⟨v1, v4, hv14, hN0eq⟩ := Finset.card_eq_two.mp hN0
  have h01 : G.Adj v0 v1 := (Finset.mem_filter.mp (hN0eq ▸ Finset.mem_insert_self v1 {v4})).2
  have h04 : G.Adj v0 v4 := (Finset.mem_filter.mp (hN0eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v4))).2
  have h14_na : ¬ G.Adj v1 v4 := not_adj_of_indep2 hω h01.ne h04.ne hv14 h01 h04
  -- v1 has 2 neighbors, one is v0; let the other be v2
  have hN1 : (Finset.univ.filter (fun u => G.Adj v1 u)).card = 2 := hdeg2 v1
  have hv0_mem_N1 : v0 ∈ Finset.univ.filter (fun u => G.Adj v1 u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01.symm⟩
  have hN1_er : ((Finset.univ.filter (fun u => G.Adj v1 u)).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_mem_N1, hN1]
  obtain ⟨v2, hv2eq⟩ := Finset.card_eq_one.mp hN1_er
  have hv2_mem := hv2eq ▸ Finset.mem_singleton_self v2
  have h20_ne : v2 ≠ v0 := (Finset.mem_erase.mp hv2_mem).1
  have h12 : G.Adj v1 v2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv2_mem).2).2
  have h21_ne : v2 ≠ v1 := h12.ne.symm
  have h24_ne : v2 ≠ v4 := fun h => h14_na (h ▸ h12)
  have h02_na : ¬ G.Adj v0 v2 := not_adj_of_indep2 hω h01.ne.symm h12.ne h20_ne.symm h01.symm h12
  -- v4 has 2 neighbors, one is v0; let the other be v3
  have hN4 : (Finset.univ.filter (fun u => G.Adj v4 u)).card = 2 := hdeg2 v4
  have hv0_mem_N4 : v0 ∈ Finset.univ.filter (fun u => G.Adj v4 u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h04.symm⟩
  have hN4_er : ((Finset.univ.filter (fun u => G.Adj v4 u)).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_mem_N4, hN4]
  obtain ⟨v3, hv3eq⟩ := Finset.card_eq_one.mp hN4_er
  have hv3_mem := hv3eq ▸ Finset.mem_singleton_self v3
  have h30_ne : v3 ≠ v0 := (Finset.mem_erase.mp hv3_mem).1
  have h43 : G.Adj v4 v3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv3_mem).2).2
  have h34_ne : v3 ≠ v4 := h43.ne.symm
  have h31_ne : v3 ≠ v1 := fun h => h14_na (h ▸ h43).symm
  have h03_na : ¬ G.Adj v0 v3 := fun h => not_adj_of_indep2 hω h04.ne h30_ne.symm h34_ne.symm h04 h h43
  -- v3 ≠ v2 because otherwise {v0, v1, v2, v4} has size 4, leaving a 5th vertex w nonadjacent to v0, v1, v4?
  -- Even simpler: if v3 = v2, then v2 is adjacent to v1 and v4, so v2 has degree 2 -> N(v2) = {v1, v4}.
  -- Since |V| = 5, there is a 5th vertex w ∉ {v0, v1, v2, v4}; then w is nonadjacent to v0, v1, v2, v4 -> deg w = 0 ≠ 2!
  have h32_ne : v3 ≠ v2 := by
    intro h32
    subst v3
    have h4card : ({v0, v1, v2, v4} : Finset V).card ≤ 4 := by
      calc ({v0, v1, v2, v4} : Finset V).card
          ≤ ({v1, v2, v4} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({v2, v4} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({v4} : Finset V).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hlt : ({v0, v1, v2, v4} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, hcard]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hw0 : ¬ G.Adj v0 w := by
      intro ha
      have hmem : w ∈ Finset.univ.filter (fun u => G.Adj v0 u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      rw [hN0eq] at hmem; simp [hw] at hmem
    have hw1 : ¬ G.Adj v1 w := by
      intro ha
      have hmem : w ∈ (Finset.univ.filter (fun u => G.Adj v1 u)).erase v0 :=
        Finset.mem_erase.mpr ⟨hw.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      rw [hv2eq] at hmem; simp [hw] at hmem
    have hw4 : ¬ G.Adj v4 w := by
      intro ha
      have hmem : w ∈ (Finset.univ.filter (fun u => G.Adj v4 u)).erase v0 :=
        Finset.mem_erase.mpr ⟨hw.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      rw [hv3eq] at hmem; simp [hw] at hmem
    -- Now w can only be adjacent to v2, so deg(w) ≤ 1 < 2
    have hsub : Finset.univ.filter (fun u => G.Adj w u) ⊆ {v2} := by
      intro u hu
      have hwu : G.Adj w u := (Finset.mem_filter.mp hu).2
      have huw : u ≠ w := hwu.ne.symm
      by_cases h1 : u = v2
      · simp [h1]
      · exfalso
        have hmem5 : u ∈ ({v0, v1, v2, v4, w} : Finset V) := by
          have h5 : ({v0, v1, v2, v4, w} : Finset V).card = 5 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hw.2.2.2]
            · simp [h24_ne, Ne.symm hw.2.2.1]
            · simp [h21_ne.symm, hv14, Ne.symm hw.2.1]
            · simp [h01.ne, h20_ne.symm, h04.ne, Ne.symm hw.1]
          have huniv : ({v0, v1, v2, v4, w} : Finset V) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [h5, hcard])
          rw [huniv]; exact Finset.mem_univ u
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5
        rcases hmem5 with rfl | rfl | rfl | rfl | rfl
        · exact hw0 hwu.symm
        · exact hw1 hwu.symm
        · exact h1 rfl
        · exact hw4 hwu.symm
        · exact huw rfl
    have hle1 := (Finset.card_le_card hsub).trans (by simp : ({v2} : Finset V).card ≤ 1)
    have := hdeg2 w
    omega
  -- Now v0, v1, v2, v3, v4 are all distinct!
  -- And v2 ~ v3 because v0 is nonadjacent to both v2 and v3, and α(G) ≤ 2!
  have h23 : G.Adj v2 v3 := adj_of_alpha2 hα h20_ne.symm h30_ne.symm h32_ne.symm h02_na h03_na
  have h13_na : ¬ G.Adj v1 v3 := not_adj_of_indep2 hω h12.ne.symm h23.ne h31_ne.symm h12.symm h23
  have h24_na : ¬ G.Adj v2 v4 := not_adj_of_indep2 hω h23.ne.symm h43.ne.symm h24_ne h23.symm h43.symm
  -- Build bijection f : ZMod 5 ≃ V
  let f : ZMod 5 → V := ![v0, v1, v2, v3, v4]
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals
      first
      | rfl
      | exact absurd hab h01.ne
      | exact absurd hab h20_ne.symm
      | exact absurd hab h30_ne.symm
      | exact absurd hab h04.ne
      | exact absurd hab h01.ne.symm
      | exact absurd hab h21_ne.symm
      | exact absurd hab h31_ne.symm
      | exact absurd hab hv14
      | exact absurd hab h20_ne
      | exact absurd hab h21_ne
      | exact absurd hab h32_ne.symm
      | exact absurd hab h24_ne
      | exact absurd hab h30_ne
      | exact absurd hab h31_ne
      | exact absurd hab h32_ne
      | exact absurd hab h34_ne
      | exact absurd hab h04.ne.symm
      | exact absurd hab hv14.symm
      | exact absurd hab h24_ne.symm
      | exact absurd hab h34_ne.symm
  let hfequiv : ZMod 5 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩)
  refine ⟨⟨hfequiv.symm, ?_⟩⟩
  intro x y
  obtain ⟨a, rfl⟩ := hfequiv.surjective x
  obtain ⟨b, rfl⟩ := hfequiv.surjective y
  simp only [Equiv.symm_apply_apply]
  change (cycleGraph 5).Adj (a : Fin 5) (b : Fin 5) ↔ G.Adj (f a) (f b)
  rw [cycleGraph5_adj_iff a b]
  fin_cases a <;> fin_cases b <;> simp [f]
  all_goals first
    | exact G.irrefl
    | exact h01
    | exact h01.symm
    | exact h04
    | exact h04.symm
    | exact h12
    | exact h12.symm
    | exact h23
    | exact h23.symm
    | exact h43
    | exact h43.symm
    | exact h02_na
    | exact fun h => h02_na h.symm
    | exact h03_na
    | exact fun h => h03_na h.symm
    | exact h13_na
    | exact fun h => h13_na h.symm
    | exact h14_na
    | exact fun h => h14_na h.symm
    | exact h24_na
    | exact fun h => h24_na h.symm

/-! ## All 32 one-vertex extensions of `C₅` (6-vertex imperfect graphs) -/

/-- The `mask`-th one-vertex extension of `C₅` on `Fin 6` (vertices `0..4` form `C₅`,
vertex `5` is adjacent to `i < 5` iff bit `i` of `mask` is `1`). -/
def adjExt6 (mask : Fin 32) (u v : Fin 6) : Bool :=
  if u == v then false
  else if u.val < 5 && v.val < 5 then
    let d := (u.val + 5 - v.val) % 5
    d == 1 || d == 4
  else if u.val == 5 then
    (mask.val >>> v.val) &&& 1 == 1
  else
    (mask.val >>> u.val) &&& 1 == 1

theorem adjExt6_symm : ∀ mask : Fin 32, ∀ u v : Fin 6, adjExt6 mask u v = adjExt6 mask v u := by
  decide

theorem adjExt6_irrefl : ∀ mask : Fin 32, ∀ u : Fin 6, adjExt6 mask u u = false := by
  decide

def ext6 (mask : Fin 32) : SimpleGraph (Fin 6) where
  Adj u v := adjExt6 mask u v = true
  symm := ⟨fun u v h => (adjExt6_symm mask v u).trans h⟩
  loopless := ⟨fun u h => by rw [adjExt6_irrefl mask u] at h; contradiction⟩

instance (mask : Fin 32) : DecidableRel (ext6 mask).Adj := fun u v =>
  inferInstanceAs (Decidable (adjExt6 mask u v = true))

private def ext6CohomTarget : Fin 32 → Fin 7 :=
  ![5, 6, 6, 6, 6, 6, 6, 1, 6, 6, 6, 6, 6, 6, 2, 1, 6, 6, 6, 0, 6, 6, 6, 0, 6, 4, 6, 0, 3, 3, 2, 0]

private def ext6Indep3 : Fin 32 → Fin 3 → Fin 6 :=
  ![![0, 2, 5], ![1, 3, 5], ![0, 2, 5], ![2, 4, 5], ![0, 3, 5], ![1, 3, 5], ![0, 3, 5], ![0, 2, 5],
    ![0, 2, 5], ![1, 4, 5], ![0, 2, 5], ![2, 4, 5], ![1, 4, 5], ![1, 4, 5], ![0, 2, 5], ![0, 2, 5],
    ![0, 2, 5], ![1, 3, 5], ![0, 2, 5], ![0, 2, 5], ![0, 3, 5], ![1, 3, 5], ![0, 3, 5], ![0, 2, 5],
    ![0, 2, 5], ![0, 2, 5], ![0, 2, 5], ![0, 2, 5], ![0, 2, 5], ![0, 2, 5], ![0, 2, 5], ![0, 2, 5]]

private def ext6Cover3 : Fin 32 → Fin 6 → Fin 3 :=
  ![![0, 0, 1, 1, 2, 2], ![0, 1, 1, 2, 2, 0], ![0, 1, 2, 2, 0, 1], ![0, 0, 1, 1, 2, 0],
    ![0, 0, 1, 2, 2, 1], ![0, 0, 1, 2, 2, 1], ![0, 0, 1, 2, 2, 1], ![0, 0, 1, 1, 2, 2],
    ![0, 1, 1, 2, 0, 2], ![0, 1, 1, 2, 0, 2], ![0, 1, 1, 2, 0, 2], ![0, 0, 1, 1, 2, 0],
    ![0, 0, 1, 1, 2, 1], ![0, 0, 1, 1, 2, 1], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2],
    ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2],
    ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2],
    ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2],
    ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2]]

private theorem ext6_cohom_check :
    ∀ mask : Fin 32, (ext6CohomTarget mask).val < 5 →
      let t : ZMod 5 := (ext6CohomTarget mask).val
      let f : Fin 6 → ZMod 5 := fun u => if u.val < 5 then (u.val : ZMod 5) else t
      ∀ u v : Fin 6, u ≠ v → ¬ (ext6 mask).Adj u v →
        f u ≠ f v ∧ ¬ (cycleGraph 5).Adj (f u) (f v) := by
  decide

private theorem ext6_indep3_check :
    ∀ mask : Fin 32, (ext6CohomTarget mask).val = 6 →
      (∀ i j : Fin 3, i ≠ j → ext6Indep3 mask i ≠ ext6Indep3 mask j) ∧
      (∀ i j : Fin 3, ¬ (ext6 mask).Adj (ext6Indep3 mask i) (ext6Indep3 mask j)) := by
  decide

private theorem ext6_cover3_check :
    ∀ mask : Fin 32, (ext6CohomTarget mask).val = 6 →
      ∀ u v : Fin 6, ext6Cover3 mask u = ext6Cover3 mask v → u ≠ v → (ext6 mask).Adj u v := by
  decide

private theorem ext6_zero_target : ∀ mask : Fin 32, (ext6CohomTarget mask).val = 5 → mask = 0 := by
  decide

private theorem ext6_incl_cohom (mask : Fin 32) :
    IsCohom (cycleGraph 5) (ext6 mask) (fun x : ZMod 5 => ⟨x.val, Nat.lt_trans (ZMod.val_lt x) (by decide)⟩) := by
  unfold IsCohom
  revert mask
  decide

theorem ext6_trichotomy (mask : Fin 32) :
    HasCliqueCover (ext6 mask) (indepNumber (ext6 mask)) ∨
    CohomEquiv (ext6 mask) (cycleGraph 5) ∨
    Nonempty (ext6 mask ≃g disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) := by
  by_cases h5 : (ext6CohomTarget mask).val < 5
  · right; left
    refine ⟨⟨fun u => if u.val < 5 then (u.val : ZMod 5) else ((ext6CohomTarget mask).val : ZMod 5),
      ext6_cohom_check mask h5⟩,
      ⟨fun x => ⟨x.val, Nat.lt_trans (ZMod.val_lt x) (by decide)⟩, ext6_incl_cohom mask⟩⟩
  · by_cases h6 : (ext6CohomTarget mask).val = 6
    · left
      have hind_check := ext6_indep3_check mask h6
      have hcov_check := ext6_cover3_check mask h6
      have hge3 : 3 ≤ indepNumber (ext6 mask) := by
        let S : Finset (Fin 6) := Finset.univ.image (ext6Indep3 mask)
        have hinj : Function.Injective (ext6Indep3 mask) := by
          intro i j hij; by_contra hne; exact hind_check.1 i j hne hij
        refine le_indepNumber_iff.2 ⟨S, ?_, ?_⟩
        · intro u hu v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact hind_check.2 i j
        · simp [S, Finset.card_image_of_injective _ hinj]
      have hle3 : indepNumber (ext6 mask) ≤ 3 := by
        have h := (indepNumber_le_lovaszTheta (ext6 mask)).trans
          (lovaszTheta_le_of_cliqueCover ⟨ext6Cover3 mask, hcov_check⟩)
        exact_mod_cast h
      have heq3 : indepNumber (ext6 mask) = 3 := le_antisymm hle3 hge3
      rw [heq3]
      exact ⟨ext6Cover3 mask, hcov_check⟩
    · right; right
      have hval5 : (ext6CohomTarget mask).val = 5 := by omega
      have hmask0 : mask = 0 := ext6_zero_target mask hval5
      subst hmask0
      let e : Fin 6 ≃ ZMod 5 ⊕ Unit :=
        { toFun := fun u => if u.val < 5 then Sum.inl (u.val : ZMod 5) else Sum.inr ()
          invFun := fun s => match s with
            | Sum.inl x => ⟨x.val, Nat.lt_trans (ZMod.val_lt x) (by decide)⟩
            | Sum.inr _ => 5
          left_inv := by decide
          right_inv := by decide }
      refine ⟨⟨e, ?_⟩⟩
      intro u v
      fin_cases u <;> fin_cases v <;> simp [e, ext6, adjExt6, disjointUnionGraph] <;> decide

/-! ## Theorem 3(a): `n ≤ 6` Trichotomy and `Θ(G) = ϑ(G)` -/

private theorem hasCliqueCover_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (hc : HasCliqueCover H k) : HasCliqueCover G k := by
  obtain ⟨c, hcc⟩ := hc
  exact ⟨fun v => c (e v), fun u v heq hne =>
    e.map_rel_iff.mp (hcc (e u) (e v) heq (e.injective.ne hne))⟩

private theorem cohomEquiv_of_iso {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (e : G ≃g H) (hc : CohomEquiv H K) : CohomEquiv G K := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := hc
  refine ⟨⟨fun v => f (e v), fun u v hne hna =>
      hf (e u) (e v) (e.injective.ne hne) (fun h => hna (e.map_rel_iff.mp h))⟩,
    ⟨fun k => e.symm (g k), fun u v hne hna =>
      let ⟨h1, h2⟩ := hg u v hne hna
      ⟨e.symm.injective.ne h1, fun h => h2 (e.symm.map_rel_iff.mp h)⟩⟩⟩

/-- Theorem 3(a): Every nonempty graph `G` on at most 6 vertices satisfies
`α(G) = χ̄(G)`, `G ≡_co C₅`, or `G ≃g C₅ ⊔ K₁`; consequently `Θ(G) = ϑ(G)`. -/
theorem theorem_lower_a (hPGT : LovaszPerfectGraphTheorem)
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 6) :
    (HasCliqueCover G (indepNumber G) ∨
     CohomEquiv G (cycleGraph 5) ∨
     Nonempty (G ≃g disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit))) ∧
    shannonCapacity G = lovaszTheta G := by
  classical
  have htrich : HasCliqueCover G (indepNumber G) ∨
      CohomEquiv G (cycleGraph 5) ∨
      Nonempty (G ≃g disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) := by
    by_cases hcc : HasCliqueCover G (indepNumber G)
    · exact Or.inl hcc
    · obtain ⟨S, hαM, hωM, hScard⟩ := hPGT.exists_minimally_imperfect G hcc
      have hSle : S.card ≤ 6 := (Finset.card_le_univ S).trans (by simpa using hcard)
      -- 2 ≤ α(M), 2 ≤ ω(M), and α(M)*ω(M) + 1 = S.card ≤ 6 forces α(M) = 2, ω(M) = 2, S.card = 5
      have hα2 : indepNumber (G.induce (S : Set V)) = 2 := by nlinarith
      have hω2 : indepNumber (G.induce (S : Set V))ᶜ = 2 := by nlinarith
      have hS5 : S.card = 5 := by rw [hScard, hα2, hω2]
      have hScard_coe : Fintype.card (S : Set V) = 5 := by simpa using hS5
      obtain ⟨e5⟩ := five_vertex_alpha2_omega2_iso_C5 (G.induce (S : Set V)) hScard_coe hα2.le hω2.le
      have hVge5 : 5 ≤ Fintype.card V := hS5 ▸ (Finset.card_le_univ S).trans (by simp)
      by_cases hV5 : Fintype.card V = 5
      · -- S = univ, so G ≃g C₅
        have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hS5, hV5])
        let eV : G ≃g G.induce (S : Set V) :=
          { toFun := fun v => ⟨v, by rw [hSuniv]; exact Finset.mem_univ v⟩
            invFun := fun x => x.1
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        let eG5 : G ≃g cycleGraph 5 := eV.trans e5
        right; left
        exact cohomEquiv_of_iso eG5 ⟨⟨id, fun _ _ h1 h2 => ⟨h1, h2⟩⟩, ⟨id, fun _ _ h1 h2 => ⟨h1, h2⟩⟩⟩
      · -- |V| = 6: S has 5 elements, so there is 1 extra vertex x ∉ S
        have hV6 : Fintype.card V = 6 := by omega
        have hlt : S.card < (Finset.univ : Finset V).card := by rw [Finset.card_univ, hV6, hS5]; omega
        obtain ⟨x, _, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        -- Build mask : Fin 32 encoding N(x) on S via e5
        let maskVal : ℕ := ∑ i : Fin 5, if G.Adj x (e5.symm (i.val : ZMod 5)).1 then 2 ^ i.val else 0
        have hmaskLt : maskVal < 32 := by
          calc maskVal ≤ ∑ i : Fin 5, 2 ^ i.val := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
            _ < 32 := by decide
        let mask : Fin 32 := ⟨maskVal, hmaskLt⟩
        -- Build graph isomorphism G ≃g ext6 mask
        let f6 : Fin 6 → V := fun u =>
          if h : u.val < 5 then (e5.symm (u.val : ZMod 5)).1 else x
        have hf6_inj : Function.Injective f6 := by
          intro a b hab
          by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
          · simp only [f6, ha, hb, dite_true] at hab
            have heq := e5.symm.injective (Subtype.ext hab)
            have hval : (a.val : ZMod 5).val = (b.val : ZMod 5).val := congrArg ZMod.val heq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
            exact Fin.ext hval
          · simp only [f6, ha, hb, dite_true, dite_false] at hab
            exact absurd (hab ▸ (e5.symm (a.val : ZMod 5)).2) hxS
          · simp only [f6, ha, hb, dite_true, dite_false] at hab
            exact absurd (hab.symm ▸ (e5.symm (b.val : ZMod 5)).2) hxS
          · exact Fin.ext (by omega)
        let e6 : Fin 6 ≃ V := Equiv.ofBijective f6
          ((Fintype.bijective_iff_injective_and_card f6).mpr ⟨hf6_inj, by simp [hV6]⟩)
        have hbit : ∀ i : Fin 5, ((maskVal >>> i.val) &&& 1 == 1) = decide (G.Adj x (e5.symm (i.val : ZMod 5)).1) := by
          intro i
          have hbit5 : ∀ (b0 b1 b2 b3 b4 : Bool) (j : Fin 5),
              Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                (if b3 then 8 else 0) + (if b4 then 16 else 0)) j.val = ![b0, b1, b2, b3, b4] j := by
            decide
          have htest : Nat.testBit maskVal i.val = decide (G.Adj x (e5.symm (i.val : ZMod 5)).1) := by
            let p : Fin 5 → Bool := fun j => decide (G.Adj x (e5.symm (j.val : ZMod 5)).1)
            have hm : maskVal = (if p 0 then 1 else 0) + (if p 1 then 2 else 0) +
                (if p 2 then 4 else 0) + (if p 3 then 8 else 0) + (if p 4 then 16 else 0) := by
              simp [maskVal, p, Fin.sum_univ_five]
            have hp : ![p 0, p 1, p 2, p 3, p 4] i = p i := by fin_cases i <;> rfl
            rw [hm, hbit5, hp]
          rw [← htest, Nat.testBit]
          have hlt2 : ((maskVal >>> i.val) &&& 1) < 2 := by
            rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
          have h01 : ((maskVal >>> i.val) &&& 1) = 0 ∨ ((maskVal >>> i.val) &&& 1) = 1 := by omega
          rcases h01 with h0 | h0 <;> simp [h0, ← Nat.and_one_is_mod]
        have hiso : ext6 mask ≃g G := by
          refine ⟨e6, ?_⟩
          intro u v
          change G.Adj (f6 u) (f6 v) ↔ adjExt6 mask u v = true
          by_cases huv : u = v
          · subst v; simp [G.irrefl, adjExt6_irrefl]
          · have hne_beq : (u == v) = false := beq_false_of_ne huv
            by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5
            · simp only [f6, hu, hv, dite_true]
              have h1 : G.Adj (e5.symm (u.val : ZMod 5)).1 (e5.symm (v.val : ZMod 5)).1 ↔
                  (cycleGraph 5).Adj (u.val : ZMod 5) (v.val : ZMod 5) :=
                (e5.symm.map_rel_iff (a := (u.val : ZMod 5)) (b := (v.val : ZMod 5)))
              rw [h1]
              have h2 : (cycleGraph 5).Adj (u.val : ZMod 5) (v.val : ZMod 5) ↔
                  adjExt6 mask u v = true := by
                have : ∀ a b : Fin 6, a ≠ b → a.val < 5 → b.val < 5 →
                    ((cycleGraph 5).Adj (a.val : ZMod 5) (b.val : ZMod 5) ↔
                      adjExt6 mask a b = true) := by
                  intro a b hab ha hb
                  simp only [adjExt6, beq_false_of_ne hab, ha, hb, decide_true, Bool.and_self,
                    ite_false, ite_true]
                  fin_cases a <;> fin_cases b <;> simp_all <;> decide
                exact this u v huv hu hv
              exact h2
            · have hv5 : v.val = 5 := by omega
              simp only [f6, hu, hv, dite_true, dite_false, adjExt6, hne_beq, hv5,
                show ¬ (5 < 5) by omega, decide_false, Bool.and_false,
                show (u.val == 5) = false by exact beq_false_of_ne (by omega), ite_false]
              rw [G.adj_comm]
              have hb := hbit ⟨u.val, hu⟩
              change G.Adj x (e5.symm (u.val : ZMod 5)).1 ↔ ((maskVal >>> u.val) &&& 1 == 1) = true
              rw [hb]; simp
            · have hu5 : u.val = 5 := by omega
              simp only [f6, hu, hv, dite_true, dite_false, adjExt6, hne_beq, hu5,
                show ¬ (5 < 5) by omega, decide_false, Bool.false_and, beq_self_eq_true,
                ite_false, ite_true]
              have hb := hbit ⟨v.val, hv⟩
              change G.Adj x (e5.symm (v.val : ZMod 5)).1 ↔ ((maskVal >>> v.val) &&& 1 == 1) = true
              rw [hb]; simp
            · omega
        rcases ext6_trichotomy mask with h1 | h2 | h3
        · left
          rw [family_indep_relabel hiso.symm]
          exact hasCliqueCover_of_iso hiso.symm h1
        · right; left
          exact cohomEquiv_of_iso hiso.symm h2
        · right; right
          obtain ⟨h3⟩ := h3
          exact ⟨hiso.symm.trans h3⟩
  refine ⟨htrich, ?_⟩
  rcases htrich with h1 | h2 | h3
  · exact (indep_eq_capacity_eq_theta_of_cliqueCover h1).2
  · rw [capacity_eq_of_cohomEquiv h2, lovaszTheta_eq_of_cohomEquiv h2,
      shannonCapacity_cycle5_eq, lovaszTheta_cycle5_eq]
  · obtain ⟨h3⟩ := h3
    rw [capacity_relabel h3]
    have hθ_rel : lovaszTheta G =
        lovaszTheta (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) :=
      lovaszTheta_eq_of_cohomEquiv
        ⟨⟨h3, fun u v hne hna => ⟨h3.injective.ne hne, fun h => hna (h3.map_rel_iff.mp h)⟩⟩,
         ⟨h3.symm, fun u v hne hna => ⟨h3.symm.injective.ne hne, fun h => hna (h3.symm.map_rel_iff.mp h)⟩⟩⟩
    rw [hθ_rel]
    exact capacity_eq_theta_cycle5_union_K1

/-! ## Theorem 3(b): `s* ≥ 12` and Six-Vertex Factor Exclusion -/

private theorem disjointUnion_cohomEquiv_left {V1 V2 W : Type*}
    {G1 : SimpleGraph V1} {G2 : SimpleGraph V2} (H : SimpleGraph W)
    (h : CohomEquiv G1 G2) :
    CohomEquiv (disjointUnionGraph G1 H) (disjointUnionGraph G2 H) := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  refine ⟨⟨Sum.map f id, fun x y hne hna => ?_⟩, ⟨Sum.map g id, fun x y hne hna => ?_⟩⟩
  · cases x <;> cases y
    · have h1 := hf _ _ (fun h => hne (congrArg Sum.inl h)) hna
      exact ⟨fun h => h1.1 (Sum.inl.inj h), h1.2⟩
    · exact ⟨Sum.inl_ne_inr, by simp [disjointUnionGraph]⟩
    · exact ⟨Sum.inr_ne_inl, by simp [disjointUnionGraph]⟩
    · exact ⟨fun h => hne (congrArg Sum.inr (Sum.inr.inj h)), hna⟩
  · cases x <;> cases y
    · have h1 := hg _ _ (fun h => hne (congrArg Sum.inl h)) hna
      exact ⟨fun h => h1.1 (Sum.inl.inj h), h1.2⟩
    · exact ⟨Sum.inl_ne_inr, by simp [disjointUnionGraph]⟩
    · exact ⟨Sum.inr_ne_inl, by simp [disjointUnionGraph]⟩
    · exact ⟨fun h => hne (congrArg Sum.inr (Sum.inr.inj h)), hna⟩

private def disjointUnion_comm_iso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    disjointUnionGraph G H ≃g disjointUnionGraph H G :=
  ⟨Equiv.sumComm V W, fun {x y} => by cases x <;> cases y <;> simp [disjointUnionGraph]⟩

/-- Theorem 3(b): Every strictly superadditive pair `(G, H)` has `|V(G)| + |V(H)| ≥ 12`,
and if either factor has 6 vertices, replacing it with `C₅` yields a strictly smaller
superadditive pair (so no minimum-order pair has a 6-vertex factor). -/
theorem theorem_lower_b (hPGT : LovaszPerfectGraphTheorem)
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hsup : shannonCapacity G + shannonCapacity H < shannonCapacity (disjointUnionGraph G H)) :
    12 ≤ Fintype.card V + Fintype.card W ∧
    (Fintype.card V = 6 →
      shannonCapacity (cycleGraph 5) + shannonCapacity H <
        shannonCapacity (disjointUnionGraph (cycleGraph 5) H)) ∧
    (Fintype.card W = 6 →
      shannonCapacity G + shannonCapacity (cycleGraph 5) <
        shannonCapacity (disjointUnionGraph G (cycleGraph 5))) := by
  have hno_cc_G : ¬ HasCliqueCover G (indepNumber G) := by
    intro hcc
    linarith [shannonCapacity_disjointUnion_of_cliqueCover G H hcc]
  have hno_cc_H : ¬ HasCliqueCover H (indepNumber H) := by
    intro hcc
    have hcomm := capacity_relabel (disjointUnion_comm_iso G H)
    linarith [shannonCapacity_disjointUnion_of_cliqueCover H G hcc]
  have hV5 : 5 ≤ Fintype.card V := by
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hαM, hωM, hScard⟩ := hPGT.exists_minimally_imperfect G hno_cc_G
    have hSle : S.card ≤ 4 := by have := Finset.card_le_univ S; omega
    nlinarith
  have hW5 : 5 ≤ Fintype.card W := by
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hαM, hωM, hScard⟩ := hPGT.exists_minimally_imperfect H hno_cc_H
    have hSle : S.card ≤ 4 := by have := Finset.card_le_univ S; omega
    nlinarith
  have h12 : 12 ≤ Fintype.card V + Fintype.card W := by
    by_contra hlt
    push_neg at hlt
    have hV6 : Fintype.card V ≤ 6 := by omega
    have hW6 : Fintype.card W ≤ 6 := by omega
    have hGeq := (theorem_lower_a hPGT G hV6).2
    have hHeq := (theorem_lower_a hPGT H hW6).2
    have hle := (shannonCapacity_le_lovaszTheta (disjointUnionGraph G H)).trans
      (lovaszTheta_disjointUnion_le G H)
    linarith
  have h6_left : Fintype.card V = 6 →
      shannonCapacity (cycleGraph 5) + shannonCapacity H <
        shannonCapacity (disjointUnionGraph (cycleGraph 5) H) := by
    intro hV6
    rcases (theorem_lower_a hPGT G (by omega)).1 with hcc | hco | hiso
    · exact absurd hcc hno_cc_G
    · rw [← capacity_eq_of_cohomEquiv hco,
        ← capacity_eq_of_cohomEquiv (disjointUnion_cohomEquiv_left H hco)]
      exact hsup
    · obtain ⟨hiso⟩ := hiso
      have hK1_ind : indepNumber (⊤ : SimpleGraph Unit) = 1 :=
        le_antisymm (by simpa using indepNumber_le_card (⊤ : SimpleGraph Unit)) (one_le_indepNumber _)
      have hK1_cc : HasCliqueCover (⊤ : SimpleGraph Unit) (indepNumber (⊤ : SimpleGraph Unit)) := by
        rw [hK1_ind]; exact ⟨fun _ => 0, fun u v _ hne => absurd (Subsingleton.elim u v) hne⟩
      have hK1_Θ : shannonCapacity (⊤ : SimpleGraph Unit) = 1 := by
        have h := indep_eq_capacity_eq_theta_of_cliqueCover hK1_cc
        rw [← h.1, hK1_ind]; simp
      have hG_eq : shannonCapacity G = 1 + shannonCapacity (cycleGraph 5) := by
        rw [capacity_relabel hiso, capacity_relabel (disjointUnion_comm_iso _ _),
          shannonCapacity_disjointUnion_of_cliqueCover _ _ hK1_cc, hK1_Θ]
      let eAssoc : disjointUnionGraph (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) H ≃g
          disjointUnionGraph (⊤ : SimpleGraph Unit) (disjointUnionGraph (cycleGraph 5) H) :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl a) => Sum.inr (Sum.inl a)
            | Sum.inl (Sum.inr u) => Sum.inl u
            | Sum.inr b => Sum.inr (Sum.inr b)
          invFun := fun x => match x with
            | Sum.inl u => Sum.inl (Sum.inr u)
            | Sum.inr (Sum.inl a) => Sum.inl (Sum.inl a)
            | Sum.inr (Sum.inr b) => Sum.inr b
          left_inv := by rintro ((a | u) | b) <;> rfl
          right_inv := by rintro (u | (a | b)) <;> rfl
          map_rel_iff' := by rintro ((a | u) | b) ((a' | u') | b') <;> simp [disjointUnionGraph] }
      let eGH : disjointUnionGraph G H ≃g
          disjointUnionGraph (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) H :=
        { toFun := Sum.map hiso id
          invFun := Sum.map hiso.symm id
          left_inv := by rintro (a | b) <;> simp
          right_inv := by rintro (a | b) <;> simp
          map_rel_iff' := by
            rintro (a | b) (a' | b')
            · exact hiso.map_rel_iff
            · simp [disjointUnionGraph]
            · simp [disjointUnionGraph]
            · simp [disjointUnionGraph] }
      have hGH_eq : shannonCapacity (disjointUnionGraph G H) =
          1 + shannonCapacity (disjointUnionGraph (cycleGraph 5) H) := by
        rw [capacity_relabel (eGH.trans eAssoc),
          shannonCapacity_disjointUnion_of_cliqueCover _ _ hK1_cc, hK1_Θ]
      linarith
  have h6_right : Fintype.card W = 6 →
      shannonCapacity G + shannonCapacity (cycleGraph 5) <
        shannonCapacity (disjointUnionGraph G (cycleGraph 5)) := by
    intro hW6
    have hsup' : shannonCapacity H + shannonCapacity G < shannonCapacity (disjointUnionGraph H G) := by
      rw [capacity_relabel (disjointUnion_comm_iso H G)]; linarith
    have hres := (theorem_lower_b_aux hPGT H G hsup' hW6)
    rw [capacity_relabel (disjointUnion_comm_iso G (cycleGraph 5))]
    linarith
  exact ⟨h12, h6_left, h6_right⟩
where
  theorem_lower_b_aux (hPGT : LovaszPerfectGraphTheorem)
      {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W)
      (hsup : shannonCapacity G + shannonCapacity H < shannonCapacity (disjointUnionGraph G H))
      (hV6 : Fintype.card V = 6) :
      shannonCapacity (cycleGraph 5) + shannonCapacity H <
        shannonCapacity (disjointUnionGraph (cycleGraph 5) H) := by
    have hno_cc_G : ¬ HasCliqueCover G (indepNumber G) := fun hcc => by
      linarith [shannonCapacity_disjointUnion_of_cliqueCover G H hcc]
    rcases (theorem_lower_a hPGT G (by omega)).1 with hcc | hco | hiso
    · exact absurd hcc hno_cc_G
    · rw [← capacity_eq_of_cohomEquiv hco,
        ← capacity_eq_of_cohomEquiv (disjointUnion_cohomEquiv_left H hco)]
      exact hsup
    · obtain ⟨hiso⟩ := hiso
      have hK1_ind : indepNumber (⊤ : SimpleGraph Unit) = 1 :=
        le_antisymm (by simpa using indepNumber_le_card (⊤ : SimpleGraph Unit)) (one_le_indepNumber _)
      have hK1_cc : HasCliqueCover (⊤ : SimpleGraph Unit) (indepNumber (⊤ : SimpleGraph Unit)) := by
        rw [hK1_ind]; exact ⟨fun _ => 0, fun u v _ hne => absurd (Subsingleton.elim u v) hne⟩
      have hK1_Θ : shannonCapacity (⊤ : SimpleGraph Unit) = 1 := by
        have h := indep_eq_capacity_eq_theta_of_cliqueCover hK1_cc
        rw [← h.1, hK1_ind]; simp
      have hG_eq : shannonCapacity G = 1 + shannonCapacity (cycleGraph 5) := by
        rw [capacity_relabel hiso, capacity_relabel (disjointUnion_comm_iso _ _),
          shannonCapacity_disjointUnion_of_cliqueCover _ _ hK1_cc, hK1_Θ]
      let eAssoc : disjointUnionGraph (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) H ≃g
          disjointUnionGraph (⊤ : SimpleGraph Unit) (disjointUnionGraph (cycleGraph 5) H) :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl a) => Sum.inr (Sum.inl a)
            | Sum.inl (Sum.inr u) => Sum.inl u
            | Sum.inr b => Sum.inr (Sum.inr b)
          invFun := fun x => match x with
            | Sum.inl u => Sum.inl (Sum.inr u)
            | Sum.inr (Sum.inl a) => Sum.inl (Sum.inl a)
            | Sum.inr (Sum.inr b) => Sum.inr b
          left_inv := by rintro ((a | u) | b) <;> rfl
          right_inv := by rintro (u | (a | b)) <;> rfl
          map_rel_iff' := by rintro ((a | u) | b) ((a' | u') | b') <;> simp [disjointUnionGraph] }
      let eGH : disjointUnionGraph G H ≃g
          disjointUnionGraph (disjointUnionGraph (cycleGraph 5) (⊤ : SimpleGraph Unit)) H :=
        { toFun := Sum.map hiso id
          invFun := Sum.map hiso.symm id
          left_inv := by rintro (a | b) <;> simp
          right_inv := by rintro (a | b) <;> simp
          map_rel_iff' := by
            rintro (a | b) (a' | b')
            · exact hiso.map_rel_iff
            · simp [disjointUnionGraph]
            · simp [disjointUnionGraph]
            · simp [disjointUnionGraph] }
      have hGH_eq : shannonCapacity (disjointUnionGraph G H) =
          1 + shannonCapacity (disjointUnionGraph (cycleGraph 5) H) := by
        rw [capacity_relabel (eGH.trans eAssoc),
          shannonCapacity_disjointUnion_of_cliqueCover _ _ hK1_cc, hK1_Θ]
      linarith

/-! ## Theorem 3(c)–(d): The Eight Exceptional 7-Vertex Graphs and One-Shot Obstruction -/

/-- Two-vertex extension of `C₅` on `Fin 7`: `0..4` form `C₅`, `5` and `6` are the added vertices. -/
def mkExt7 (xy : Bool) (nx ny : List ℕ) : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧ (
      (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 5 - v.val) % 5 = 1 ∨ (u.val + 5 - v.val) % 5 = 4)) ∨
      (u.val = 5 ∧ v.val < 5 ∧ v.val ∈ nx) ∨
      (v.val = 5 ∧ u.val < 5 ∧ u.val ∈ nx) ∨
      (u.val = 6 ∧ v.val < 5 ∧ v.val ∈ ny) ∨
      (v.val = 6 ∧ u.val < 5 ∧ u.val ∈ ny) ∨
      (((u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 5)) ∧ xy = true))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hv, hd⟩ | h | h | h | h | ⟨h, hxy⟩
    · left; refine ⟨hv, hu, ?_⟩; omega
    · right; right; left; exact h
    · right; left; exact h
    · right; right; right; right; left; exact h
    · right; right; right; left; exact h
    · right; right; right; right; right
      exact ⟨h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩), hxy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The six exceptional `C₅`-containing 7-vertex graphs `F₁, …, F₆` of Table 2. -/
def graphF1 : SimpleGraph (Fin 7) := mkExt7 true [0] [1]
def graphF2 : SimpleGraph (Fin 7) := mkExt7 true [0] [2]
def graphF3 : SimpleGraph (Fin 7) := mkExt7 false [0, 2] [1, 3]
def graphF4 : SimpleGraph (Fin 7) := mkExt7 true [0] [1, 4]
def graphF5 : SimpleGraph (Fin 7) := mkExt7 true [0] [2, 3]
def graphF6 : SimpleGraph (Fin 7) := mkExt7 true [0, 2] [1, 3]

/-- Predicate that a 7-vertex graph `F` is isomorphic to one of the 8 exceptional graphs
`{C₇, C̄₇, F₁, …, F₆}` of Table 2. -/
def IsExceptionalSevenGraph {W : Type} (F : SimpleGraph W) : Prop :=
  Nonempty (F ≃g cycleGraph 7) ∨
  Nonempty (F ≃g (cycleGraph 7)ᶜ) ∨
  Nonempty (F ≃g graphF1) ∨
  Nonempty (F ≃g graphF2) ∨
  Nonempty (F ≃g graphF3) ∨
  Nonempty (F ≃g graphF4) ∨
  Nonempty (F ≃g graphF5) ∨
  Nonempty (F ≃g graphF6)

/-- Interface for the certified finite 7-vertex census (`code/verify_certificates.py::verify_theorem_3`),
partitioning all 7-vertex graphs into `{Θ = ϑ}` and the 8 exceptional graphs `{C₇, C̄₇, F₁, …, F₆}`,
together with the exact strong-product independence numbers `α(C₅ ⊠ F)² < 5 α(F^{⊠2})`. -/
structure CertifiedSevenVertexCensus : Prop where
  /-- Every 7-vertex graph `F` with `Θ(F) < ϑ(F)` is isomorphic to one of the 8 graphs in Table 2. -/
  seven_vertex_theta_gap_classification :
    ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (F : SimpleGraph W),
      Fintype.card W = 7 →
      shannonCapacity F < lovaszTheta F →
      IsExceptionalSevenGraph F
  /-- Exact branch-and-bound one-shot product inequality `α(C₅ ⊠ F)² < 5 α(F^{⊠2})` for all 8 graphs. -/
  eight_graph_one_shot :
    ∀ {W : Type} [Fintype W] [Nonempty W] (F : SimpleGraph W),
      IsExceptionalSevenGraph F →
      indepNumber (strongProd (cycleGraph 5) F) ^ 2 < 5 * indepNumber (strongPower F 2)

/-- Theorem 3(c): `s* = 12` holds if and only if `(C₅, F)` is strictly superadditive for at least
one of the 8 exceptional 7-vertex graphs `F ∈ {C₇, C̄₇, F₁, …, F₆}`. -/
theorem theorem_lower_c (hPGT : LovaszPerfectGraphTheorem) (hCensus : CertifiedSevenVertexCensus) :
    (∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : DecidableEq V) (_ : DecidableEq W)
       (_ : Nonempty V) (_ : Nonempty W) (G : SimpleGraph V) (H : SimpleGraph W),
       Fintype.card V + Fintype.card W = 12 ∧
       shannonCapacity G + shannonCapacity H < shannonCapacity (disjointUnionGraph G H)) ↔
    (∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (F : SimpleGraph W),
       Fintype.card W = 7 ∧ IsExceptionalSevenGraph F ∧
       shannonCapacity (cycleGraph 5) + shannonCapacity F <
         shannonCapacity (disjointUnionGraph (cycleGraph 5) F)) := by
  constructor
  · rintro ⟨V, W, _, _, _, _, _, _, G, H, hsum12, hsup⟩
    have hno_cc_G : ¬ HasCliqueCover G (indepNumber G) := fun hcc => by
      linarith [shannonCapacity_disjointUnion_of_cliqueCover G H hcc]
    have hno_cc_H : ¬ HasCliqueCover H (indepNumber H) := fun hcc => by
      have hcomm := capacity_relabel (disjointUnion_comm_iso G H)
      linarith [shannonCapacity_disjointUnion_of_cliqueCover H G hcc]
    have hVge5 : 5 ≤ Fintype.card V := by
      by_contra hlt; push Not at hlt
      obtain ⟨S, hαM, hωM, hScard⟩ := hPGT.exists_minimally_imperfect G hno_cc_G
      have hSle : S.card ≤ 4 := by have := Finset.card_le_univ S; omega
      nlinarith
    have hWge5 : 5 ≤ Fintype.card W := by
      by_contra hlt; push Not at hlt
      obtain ⟨S, hαM, hωM, hScard⟩ := hPGT.exists_minimally_imperfect H hno_cc_H
      have hSle : S.card ≤ 4 := by have := Finset.card_le_univ S; omega
      nlinarith
    have hnot6 : Fintype.card V ≠ 6 := by
      intro hV6
      have h5 := (theorem_lower_b hPGT G H hsup).2.1 hV6
      have h12 := (theorem_lower_b hPGT (cycleGraph 5) H h5).1
      simp only [ZMod.card] at h12
      omega
    have hcases : (Fintype.card V = 5 ∧ Fintype.card W = 7) ∨
        (Fintype.card V = 7 ∧ Fintype.card W = 5) := by omega
    rcases hcases with ⟨hV5, hW7⟩ | ⟨hV7, hW5⟩
    · -- G has 5 vertices and ¬ HasCliqueCover, so G ≃g C₅ (and CohomEquiv G C₅)
      rcases (theorem_lower_a hPGT G (by omega)).1 with hcc | hco | hiso
      · exact absurd hcc hno_cc_G
      · have hsupC5 : shannonCapacity (cycleGraph 5) + shannonCapacity H <
            shannonCapacity (disjointUnionGraph (cycleGraph 5) H) := by
          rw [← capacity_eq_of_cohomEquiv hco,
            ← capacity_eq_of_cohomEquiv (disjointUnion_cohomEquiv_left H hco)]
          exact hsup
        have hHgap : shannonCapacity H < lovaszTheta H := by
          have hle := (shannonCapacity_le_lovaszTheta (disjointUnionGraph (cycleGraph 5) H)).trans
            (lovaszTheta_disjointUnion_le (cycleGraph 5) H)
          rw [shannonCapacity_cycle5_eq] at hsupC5
          rw [lovaszTheta_cycle5_eq] at hle
          linarith
        exact ⟨W, inferInstance, inferInstance, H, hW7,
          hCensus.seven_vertex_theta_gap_classification H hW7 hHgap, hsupC5⟩
      · exfalso
        obtain ⟨hiso⟩ := hiso
        have hcard6 := Fintype.card_congr hiso.toEquiv
        simp [hV5] at hcard6
    · -- Symmetric case: H has 5 vertices, G has 7 vertices
      have hsup' : shannonCapacity H + shannonCapacity G < shannonCapacity (disjointUnionGraph H G) := by
        rw [capacity_relabel (disjointUnion_comm_iso H G)]; linarith
      rcases (theorem_lower_a hPGT H (by omega)).1 with hcc | hco | hiso
      · exact absurd hcc hno_cc_H
      · have hsupC5 : shannonCapacity (cycleGraph 5) + shannonCapacity G <
            shannonCapacity (disjointUnionGraph (cycleGraph 5) G) := by
          rw [← capacity_eq_of_cohomEquiv hco,
            ← capacity_eq_of_cohomEquiv (disjointUnion_cohomEquiv_left G hco)]
          exact hsup'
        have hGgap : shannonCapacity G < lovaszTheta G := by
          have hle := (shannonCapacity_le_lovaszTheta (disjointUnionGraph (cycleGraph 5) G)).trans
            (lovaszTheta_disjointUnion_le (cycleGraph 5) G)
          rw [shannonCapacity_cycle5_eq] at hsupC5
          rw [lovaszTheta_cycle5_eq] at hle
          linarith
        exact ⟨V, inferInstance, inferInstance, G, hV7,
          hCensus.seven_vertex_theta_gap_classification G hV7 hGgap, hsupC5⟩
      · exfalso
        obtain ⟨hiso⟩ := hiso
        have hcard6 := Fintype.card_congr hiso.toEquiv
        simp [hW5] at hcard6
  · rintro ⟨W, hFinW, hNonW, F, hW7, _, hsup⟩
    classical
    exact ⟨ZMod 5, W, inferInstance, hFinW, inferInstance, inferInstance, inferInstance, hNonW,
      cycleGraph 5, F, by simp [hW7], hsup⟩

/-- Theorem 3(d): For every one of the 8 exceptional 7-vertex graphs `F`,
`α(C₅ ⊠ F)² < 5 α(F^{⊠2})` implies `α(C₅ ⊠ F) < Θ(C₅) Θ(F)` (no one-shot certification). -/
theorem theorem_lower_d (hCensus : CertifiedSevenVertexCensus)
    {W : Type} [Fintype W] [Nonempty W] (F : SimpleGraph W)
    (hF : IsExceptionalSevenGraph F) :
    (indepNumber (strongProd (cycleGraph 5) F) : ℝ) <
      shannonCapacity (cycleGraph 5) * shannonCapacity F := by
  have hlt_nat : indepNumber (strongProd (cycleGraph 5) F) ^ 2 < 5 * indepNumber (strongPower F 2) :=
    hCensus.eight_graph_one_shot F hF
  have hlt_real : (indepNumber (strongProd (cycleGraph 5) F) : ℝ) ^ 2 <
      5 * (indepNumber (strongPower F 2) : ℝ) := by
    exact_mod_cast hlt_nat
  have hFsq : (indepNumber (strongPower F 2) : ℝ) ≤ shannonCapacity F ^ 2 :=
    indep_power_le_capacity_pow F 2
  have hC5 : shannonCapacity (cycleGraph 5) = Real.sqrt 5 := shannonCapacity_cycle5_eq
  have hC5_sq : shannonCapacity (cycleGraph 5) ^ 2 = 5 := by
    rw [hC5, Real.sq_sqrt (by norm_num)]
  have hprod_nonneg : 0 ≤ shannonCapacity (cycleGraph 5) * shannonCapacity F :=
    mul_nonneg (shannonCapacity_nonneg _) (shannonCapacity_nonneg _)
  have hsq_lt : (indepNumber (strongProd (cycleGraph 5) F) : ℝ) ^ 2 <
      (shannonCapacity (cycleGraph 5) * shannonCapacity F) ^ 2 := by
    rw [mul_pow, hC5_sq]
    nlinarith
  nlinarith [Nat.cast_nonneg (α := ℝ) (indepNumber (strongProd (cycleGraph 5) F))]

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
