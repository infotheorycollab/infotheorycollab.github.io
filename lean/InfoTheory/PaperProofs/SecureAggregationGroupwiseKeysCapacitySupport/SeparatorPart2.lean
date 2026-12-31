import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorMachinery

/-!
# Vertex-Separator Communication & Key Theorems and Cycle/Bipartite Corollaries (Theorem 6, Parts 2 & 3)

Formalizes **Theorem 6, Parts 2 & 3** (`thm:separator-machinery`) of
`paper/secure-aggregation-groupwise-keys-capacity/main.tex`:
- **Part 2**:
  - `thm_separator_sm_comm`: $\mathcal{U}_2$-sharpened $(s, m)$-separator communication bound (Eq. (15)).
  - `thm_separator_smj_key`: $(s, m, j)$-separator key bound (Eq. (16)).
- **Part 3**:
  - `Hypergraph.cycleGraph` ($C_K$, $K \ge 4$) and `Hypergraph.completeBipartiteTwo` ($K_{2,m}$, $m \ge 2$).
  - `thm_separator_cycle_corollaries`: Eqs. (17)–(19) on every $C_K$ ($K \ge 4$).
  - `thm_separator_k2m_converse`: $(m - 1) R_1 + (2m - 1) R_2 \ge 2m - 1$ on $K_{2,m}$ ($m \ge 2$).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Reusable Conditional-Entropy Helpers -/

section EntropyHelpers

lemma H2Cond_eq_of_bij {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (f : β → γ) (g : γ → β) (h1 : f ∘ Y = Z) (h2 : g ∘ Z = Y) :
    H2Cond P X Y = H2Cond P X Z :=
  le_antisymm (h1 ▸ H2Cond_comp_right_le P X Y f) (h2 ▸ H2Cond_comp_right_le P X Z g)

lemma H2Cond_left_eq_of_bij {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (f : α → β) (g : β → α) (h1 : f ∘ X = Y) (h2 : g ∘ Y = X) :
    H2Cond P X Z = H2Cond P Y Z :=
  le_antisymm (h2 ▸ H2Cond_comp_left_le P Y g Z) (h1 ▸ H2Cond_comp_left_le P X f Z)

lemma H2Cond_comp_pair_le {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (f : α × β → γ) :
    H2Cond P (fun ω => f (X ω, Y ω)) Y ≤ H2Cond P X Y := by
  unfold H2Cond
  have h1 : H2 P (fun ω => (f (X ω, Y ω), Y ω)) ≤ H2 P (fun ω => (X ω, Y ω)) :=
    H2_comp_le P (fun ω => (X ω, Y ω)) (fun p => (f p, p.2))
  linarith

/-- Mutual independence subadditivity: if `Z_0, ..., Z_{m-1}` are mutually independent given `C`
    (i.e. `I(Z_r; Z_{< r} | C) = 0`) and `H(U | C, Z_{[m]}) = 0`, then
    `H(U | C) ≤ ∑ r, H(U | C, Z_{\ r})`. -/
lemma H2Cond_le_sum_drop_one {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ]
    {m : ℕ} {β : Fin m → Type} [∀ r, Fintype (β r)]
    (P : ProbDist Ω) (U : Ω → α) (C : Ω → γ) (Z : ∀ r : Fin m, Ω → β r)
    (hdet : H2Cond P U (fun ω => (C ω, fun r => Z r ω)) = 0)
    (hind : ∀ (r : Fin m) (S : Finset (Fin m)), r ∉ S →
      I2Cond P (Z r) (restrictTuple Z S) C = 0) :
    H2Cond P U C ≤ ∑ r : Fin m,
      H2Cond P U (fun ω => (C ω, restrictTuple Z (Finset.univ.erase r) ω)) := by
  -- Prove by induction on `k ≤ m`:
  -- `H(U | C) - H(U | C, Z_{< k}) ≤ ∑ r with r < k, H(U | C, Z_{\ r})`!
  have hstep : ∀ (k : ℕ) (hk : k ≤ m),
      let pref : Finset (Fin m) := Finset.univ.filter (fun r => r.1 < k)
      H2Cond P U C - H2Cond P U (fun ω => (C ω, restrictTuple Z pref ω)) ≤
        ∑ r ∈ pref, H2Cond P U (fun ω => (C ω, restrictTuple Z (Finset.univ.erase r) ω)) := by
    intro k
    induction k with
    | zero =>
      intro _
      dsimp only
      have hemp : Finset.univ.filter (fun r : Fin m => r.1 < 0) = ∅ := by ext r; simp
      rw [hemp, Finset.sum_empty]
      have heq : H2Cond P U (fun ω => (C ω, restrictTuple Z (∅ : Finset (Fin m)) ω)) = H2Cond P U C := by
        apply H2Cond_eq_of_bij P U _ C Prod.fst
          (fun c => (c, fun x => absurd x.2 (Finset.notMem_empty _))) rfl
        funext ω; exact Prod.ext rfl (funext fun x => absurd x.2 (Finset.notMem_empty _))
      linarith
    | succ k ih =>
      intro hk
      dsimp only
      let r0 : Fin m := ⟨k, by omega⟩
      let pref0 : Finset (Fin m) := Finset.univ.filter (fun r => r.1 < k)
      let pref1 : Finset (Fin m) := Finset.univ.filter (fun r => r.1 < k + 1)
      have hr0_not : r0 ∉ pref0 := by simp [pref0, r0]
      have hpref1 : pref1 = insert r0 pref0 := by
        ext r; simp only [pref1, pref0, r0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      change H2Cond P U C - H2Cond P U (fun ω => (C ω, restrictTuple Z pref1 ω)) ≤
        ∑ r ∈ pref1, H2Cond P U (fun ω => (C ω, restrictTuple Z (Finset.univ.erase r) ω))
      rw [hpref1, Finset.sum_insert hr0_not]
      have hih := ih (by omega)
      -- Need: `I(U; Z_{r0} | C, Z_{pref0}) ≤ H(U | C, Z_{\ r0})`!
      -- Step A: `H(U | C, Z_{pref0}) - H(U | C, Z_{insert r0 pref0}) = I(U; Z_{r0} | C, Z_{pref0})`
      have hpair_eq : H2Cond P U (fun ω => (C ω, restrictTuple Z (insert r0 pref0) ω)) =
          H2Cond P U (fun ω => (Z r0 ω, (C ω, restrictTuple Z pref0 ω))) := by
        apply H2Cond_eq_of_bij P U (fun ω => (C ω, restrictTuple Z (insert r0 pref0) ω))
          (fun ω => (Z r0 ω, (C ω, restrictTuple Z pref0 ω)))
          (fun p => (p.2 ⟨r0, Finset.mem_insert_self _ _⟩, (p.1, fun x => p.2 ⟨x.1, Finset.mem_insert_of_mem x.2⟩)))
          (fun p => (p.2.1, fun x => if h : x.1 = r0 then cast (congrArg β h.symm) p.1 else
            p.2.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩))
          rfl
        funext ω; refine Prod.ext rfl (funext fun x => ?_)
        rcases x with ⟨x, hx⟩
        dsimp only [Function.comp_apply, restrictTuple]
        split_ifs with h
        · subst h; rfl
        · rfl
      have hind1 := hind r0 pref0 hr0_not
      have hind2 := hind r0 (Finset.univ.erase r0) (Finset.notMem_erase _ _)
      rw [I2Cond_eq_sub] at hind1 hind2
      have hsub_er : pref0 ⊆ Finset.univ.erase r0 := fun r hr =>
        Finset.mem_erase.mpr ⟨fun h => hr0_not (h ▸ hr), Finset.mem_univ _⟩
      have hcond_le : H2Cond P (Z r0) (fun ω => (U ω, (C ω, restrictTuple Z (Finset.univ.erase r0) ω))) ≤
          H2Cond P (Z r0) (fun ω => (U ω, (C ω, restrictTuple Z pref0 ω))) := by
        let proj : (α × (γ × (∀ x : ↥(Finset.univ.erase r0), β x.1))) → (α × (γ × (∀ x : ↥pref0, β x.1))) :=
          fun p => (p.1, (p.2.1, fun x => p.2.2 ⟨x.1, hsub_er x.2⟩))
        have hcomp : proj ∘ (fun ω => (U ω, (C ω, restrictTuple Z (Finset.univ.erase r0) ω))) =
            fun ω => (U ω, (C ω, restrictTuple Z pref0 ω)) := rfl
        rw [← hcomp]
        exact H2Cond_comp_right_le P (Z r0) (fun ω => (U ω, (C ω, restrictTuple Z (Finset.univ.erase r0) ω))) proj
      have hI1 := I2Cond_comm P U (Z r0) (fun ω => (C ω, restrictTuple Z pref0 ω))
      have hI2 := I2Cond_comm P U (Z r0) (fun ω => (C ω, restrictTuple Z (Finset.univ.erase r0) ω))
      rw [I2Cond_eq_sub, I2Cond_eq_sub] at hI1 hI2
      have hnn := H2Cond_nonneg P U (fun ω => (Z r0 ω, (C ω, restrictTuple Z (Finset.univ.erase r0) ω)))
      have hre1 : H2Cond P (Z r0) (fun ω => (C ω, restrictTuple Z pref0 ω)) =
          H2Cond P (Z r0) (fun ω => (restrictTuple Z pref0 ω, C ω)) :=
        H2Cond_eq_of_bij P (Z r0) (fun ω => (C ω, restrictTuple Z pref0 ω))
          (fun ω => (restrictTuple Z pref0 ω, C ω)) Prod.swap Prod.swap rfl rfl
      have hre2 : H2Cond P (Z r0) (fun ω => (C ω, restrictTuple Z (Finset.univ.erase r0) ω)) =
          H2Cond P (Z r0) (fun ω => (restrictTuple Z (Finset.univ.erase r0) ω, C ω)) :=
        H2Cond_eq_of_bij P (Z r0) (fun ω => (C ω, restrictTuple Z (Finset.univ.erase r0) ω))
          (fun ω => (restrictTuple Z (Finset.univ.erase r0) ω, C ω)) Prod.swap Prod.swap rfl rfl
      linarith
  have hfull := hstep m le_rfl
  dsimp only at hfull
  have huniv : Finset.univ.filter (fun r : Fin m => r.1 < m) = Finset.univ := by ext r; simp [r.2]
  rw [huniv] at hfull
  have hdet' : H2Cond P U (fun ω => (C ω, restrictTuple Z Finset.univ ω)) = 0 := by
    have heq : H2Cond P U (fun ω => (C ω, restrictTuple Z Finset.univ ω)) =
        H2Cond P U (fun ω => (C ω, fun r => Z r ω)) :=
      H2Cond_eq_of_bij P U _ _ (fun p => (p.1, fun r => p.2 ⟨r, Finset.mem_univ _⟩))
        (fun p => (p.1, fun r => p.2 r.1)) rfl rfl
    rw [heq]; exact hdet
  linarith

end EntropyHelpers

/-! ### 2. Theorem 6, Part 2: $(s, m)$-Separator Communication and $(s, m, j)$-Key Theorems -/

section SeparatorPart2

set_option maxHeartbeats 1600000 in
/-- **Theorem 6, Part 2a (`thm:separator-machinery`, Eq. (15))**: $\mathcal{U}_2$-sharpened
    $(s, m)$-separator communication inequality. -/
theorem thm_separator_sm_comm {K U T : ℕ} {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (sch : SecAggScheme H U T) (hvalid : sch.IsValid)
    (A C S S' : Finset (Fin K)) (hA : U ≤ A.card) (hCT : C.card ≤ T)
    (hSsub : S ⊆ A \ C) (hSne : S.Nonempty) (hS'sub : S' ⊆ S)
    (hU2 : U ≤ (A \ (S \ S')).card)
    {m : ℕ} (hm : 2 ≤ m)
    (P : Fin m → Finset (Fin K))
    (hPne : ∀ r, (P r).Nonempty)
    (hPdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂))
    (hPunion : Finset.univ.biUnion P = (A \ C) \ S)
    (hnoCross : ∀ e ∈ H.edges, Disjoint e C → ∀ r₁ r₂, r₁ ≠ r₂ → ¬ Disjoint e (P r₁) → Disjoint e (P r₂))
    (E0part : Fin m → Finset ↥H.edges)
    (hE0disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (E0part r₁) (E0part r₂))
    (hE0union : Finset.univ.biUnion E0part =
      (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ ¬ Disjoint e.1 S ∧ ∀ r, Disjoint e.1 (P r))) :
    let Esc := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ ¬ Disjoint e.1 S)
    let Er : Fin m → Finset ↥H.edges := fun r => Esc.filter (fun e => ¬ Disjoint e.1 (P r))
    let Et : Fin m → Finset ↥H.edges := fun r => Er r ∪ E0part r
    have hPsubA : ∀ r, P r ⊆ A := fun r x hx =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1
    have hSsubA : S ⊆ A := fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1
    have hS'subA : S' ⊆ A := hS'sub.trans hSsubA
    let B : sch.Omega → _ := fun ω => (sch.D C ω, fun r : Fin m => (sch.XSet (P r) ω, sch.YSet A (P r) hA (hPsubA r) ω))
    let U' : sch.Omega → _ := fun ω => (sch.XSet S ω, sch.YSet A S' hA hS'subA ω)
    ((m * (S.card + 1) - 1 : ℕ) : ℝ) * (sch.L : ℝ) ≤
      ((m - 1 : ℕ) : ℝ) * HqCond sch.q sch.dist U' B +
      ∑ r : Fin m, HqCond sch.q sch.dist (sch.WSet S)
        (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω)) := by
  intro Esc Er Et hPsubA hSsubA hS'subA B U'
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hLpos : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hLqpos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  -- Useful set relations
  have hSC : Disjoint S C := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).2
  have hPC : ∀ r, Disjoint (P r) C := fun r => Finset.disjoint_left.mpr fun x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).2
  have hPS : ∀ r, Disjoint (P r) S := fun r => Finset.disjoint_left.mpr fun x hx =>
    (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).2
  -- `Et r` are pairwise disjoint and their union is `Esc`!
  have hEt_sub : ∀ r, Et r ⊆ Esc := by
    intro r e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · have hmem : e ∈ Finset.univ.biUnion E0part := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h2⟩
      rw [hE0union] at hmem
      have hm' := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.2.1, hm'.2.2.1⟩
  have hEt_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Et r₁) (Et r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_union.mp he1 with h1 | h1 <;> rcases Finset.mem_union.mp he2 with h2 | h2
    · have hf1 := Finset.mem_filter.mp h1
      have hf2 := Finset.mem_filter.mp h2
      have hC := (Finset.mem_filter.mp hf1.1).2.1
      exact hf2.2 (hnoCross e.1 e.2 hC r₁ r₂ hne hf1.2)
    · have hm2 : e ∈ Finset.univ.biUnion E0part := Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_univ _, h2⟩
      rw [hE0union] at hm2
      exact (Finset.mem_filter.mp h1).2 ((Finset.mem_filter.mp hm2).2.2.2 r₁)
    · have hm1 : e ∈ Finset.univ.biUnion E0part := Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_univ _, h1⟩
      rw [hE0union] at hm1
      exact (Finset.mem_filter.mp h2).2 ((Finset.mem_filter.mp hm1).2.2.2 r₂)
    · exact Finset.disjoint_left.mp (hE0disj r₁ r₂ hne) h1 h2
  have hEt_union : Finset.univ.biUnion Et = Esc := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩; exact hEt_sub r hr
    · intro he
      by_cases hex : ∃ r : Fin m, ¬ Disjoint e.1 (P r)
      · rcases hex with ⟨r, hr⟩; exact ⟨r, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hr⟩)⟩
      · push Not at hex
        have hf := Finset.mem_filter.mp he
        have hm0 : e ∈ Finset.univ.biUnion E0part := by
          rw [hE0union]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, hf.2.2, hex⟩
        rcases Finset.mem_biUnion.mp hm0 with ⟨r, _, hr⟩
        exact ⟨r, Finset.mem_union_right _ hr⟩
  -- Abbreviations for component observables
  let Br : ∀ r : Fin m, sch.Omega → _ := fun r ω => (sch.XSet (P r) ω, sch.YSet A (P r) hA (hPsubA r) ω)
  let Zr : ∀ r : Fin m, sch.Omega → _ := fun r ω => restrictTuple (fun e ω => sch.Z e ω) (Et r) ω
  let Sigr : ∀ r : Fin m, sch.Omega → (Fin sch.L → sch.F) := fun r ω => sch.Sigma (P r) ω
  -- Primitive index sets for each component `r : Fin m` (disjoint outside `DIdx H C`!)
  let eComp : Fin m → Finset ↥H.edges := fun r =>
    ((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ ¬ Disjoint e.1 (P r))) ∪ E0part r
  let idxComp : Fin m → Finset (PrimIdx H) := fun r =>
    (P r).image Sum.inl ∪ (eComp r).image Sum.inr
  have hidx_disj : ∀ r₁ r₂, r₁ ≠ r₂ → idxComp r₁ ∩ idxComp r₂ ⊆ SecAggScheme.DIdx H C := by
    intro r₁ r₂ hne x hx
    rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · rcases Finset.mem_image.mp h1 with ⟨u, hu1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v, hv2, heq⟩
      injection heq with huv; subst huv
      exact absurd hv2 (Finset.disjoint_left.mp (hPdisj r₁ r₂ hne) hu1)
    · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h1 with ⟨e1, he1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e2, he2, heq⟩
      injection heq with hee; subst hee
      rcases Finset.mem_union.mp he1 with ha | ha <;> rcases Finset.mem_union.mp he2 with hb | hb
      · exfalso
        have fa := Finset.mem_filter.mp ha
        have fb := Finset.mem_filter.mp hb
        exact fb.2.2 (hnoCross e2.1 e2.2 fa.2.1 r₁ r₂ hne fa.2.2)
      · exfalso
        have hm2 : e2 ∈ Finset.univ.biUnion E0part := Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_univ _, hb⟩
        rw [hE0union] at hm2
        exact (Finset.mem_filter.mp ha).2.2 ((Finset.mem_filter.mp hm2).2.2.2 r₁)
      · exfalso
        have hm1 : e2 ∈ Finset.univ.biUnion E0part := Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_univ _, ha⟩
        rw [hE0union] at hm1
        exact (Finset.mem_filter.mp hb).2.2 ((Finset.mem_filter.mp hm1).2.2.2 r₂)
      · exfalso; exact Finset.disjoint_left.mp (hE0disj r₁ r₂ hne) ha hb
  have hidx_S : ∀ r, idxComp r ∩ S.image Sum.inl ⊆ SecAggScheme.DIdx H C := by
    intro r x hx
    rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨u, huS, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨v, hvP, heq⟩
      injection heq with hvu; subst hvu
      exact absurd huS (Finset.disjoint_left.mp (hPS r) hvP)
    · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; cases heq
  -- Helper: `D C` ↔ `restrictTuple (DIdx H C)`
  let toD : ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) →
      ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) :=
    fun d => (fun k => d ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩)⟩,
              fun e => d ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩, rfl⟩)⟩)
  let fromD : ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) →
      ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) := fun d idx =>
    match idx with
    | ⟨Sum.inl k, hk⟩ => d.1 ⟨k, by
        rcases Finset.mem_union.mp hk with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨k', hk', heq⟩; injection heq with hkk; exact hkk ▸ hk'
        · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq⟩
    | ⟨Sum.inr e, he⟩ => d.2 ⟨e, by
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; cases heq
        · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; injection heq with hee; subst hee
          exact Finset.mem_filter.mpr ⟨e'.2, (Finset.mem_filter.mp he').2⟩⟩
  have hD1 : toD ∘ restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C) = sch.D C := by
    funext ω; exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  have hD2 : fromD ∘ sch.D C = restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C) := by
    funext ω idx; cases idx with | mk v hv => cases v <;> rfl
  -- Each component tuple `(Sigr r, Br r, Zr r)` is a function of `idxComp r ∪ DIdx H C`!
  let getComp : ∀ r : Fin m, ((idx : ↥(idxComp r ∪ SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) →
      (Fin sch.L → sch.F) × (((∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1)) ×
        (∀ e : ↥(Et r), sch.KeyType e.1)) := fun r p =>
    let getZ (k : ↥(P r)) (e : {e : ↥H.edges // k.1 ∈ e.1}) : sch.KeyType e.1 :=
      if hdC : Disjoint e.1.1 C then
        p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e.1, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC,
            Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩⟩), rfl⟩))⟩
      else
        p ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC⟩, rfl⟩))⟩
    (fun l => ∑ k ∈ (P r).attach, p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩ l,
     ((fun k => sch.enc1 k.1 (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩) (getZ k),
       fun k => sch.enc2 A hA k.1 (hPsubA r k.2) (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩) (getZ k)),
      fun e => p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.1, by
          rcases Finset.mem_union.mp e.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1, (Finset.mem_filter.mp h1).2⟩)
          · exact Finset.mem_union_right _ h2, rfl⟩))⟩))
  have hgetComp : ∀ r : Fin m,
      (fun ω => getComp r (restrictTuple (fun idx ω => ω idx) (idxComp r ∪ SecAggScheme.DIdx H C) ω)) =
      fun ω => (Sigr r ω, (Br r ω, Zr r ω)) := by
    intro r; funext ω
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
    · funext l; exact Finset.sum_attach (P r) (fun k => sch.W k ω l)
    · funext k; dsimp only [getComp, Br, SecAggScheme.XSet, SecAggScheme.X, restrictTuple]
      congr 1; funext e
      change (if hdC : Disjoint e.1.1 C then sch.Z e.1 ω else sch.Z e.1 ω) = sch.Z e.1 ω
      split_ifs <;> rfl
    · funext k; dsimp only [getComp, Br, SecAggScheme.YSet, SecAggScheme.Y, restrictTuple]
      congr 1; funext e
      change (if hdC : Disjoint e.1.1 C then sch.Z e.1 ω else sch.Z e.1 ω) = sch.Z e.1 ω
      split_ifs <;> rfl
    · funext e; rfl
  -- Step 1: Mutual independence of `{(Sigr r, Br r, Zr r)}_{r ∈ Fin m}` and `W_S` given `D C`!
  -- Specifically:
  -- (1a) `I(W_S; (fun r => (Sigr r, Br r, Zr r)) | D C) = 0`
  have hWS_ind_all : I2Cond sch.dist (sch.WSet S) (fun ω => fun r : Fin m => (Sigr r ω, (Br r ω, Zr r ω))) (sch.D C) = 0 := by
    let pIdx : Finset (PrimIdx H) := S.image Sum.inl
    let qIdx := Finset.univ.biUnion idxComp ∪ SecAggScheme.DIdx H C
    have hsep : pIdx ∩ qIdx ⊆ SecAggScheme.DIdx H C := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      rcases Finset.mem_union.mp h2 with h2 | h2
      · rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hr⟩
        exact hidx_S r (Finset.mem_inter.mpr ⟨hr, h1⟩)
      · exact h2
    let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) → (∀ _ : ↥S, Fin sch.L → sch.F) :=
      fun p k => p ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩
    let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
        (∀ r : Fin m, (Fin sch.L → sch.F) × (((∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1)) ×
          (∀ e : ↥(Et r), sch.KeyType e.1))) := fun q r =>
      getComp r (fun idx => q ⟨idx.1, by
        rcases Finset.mem_union.mp idx.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ h2⟩)
    have hind := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx (SecAggScheme.DIdx H C) hsep fP fQ
    have hfP : (fun ω => fP (restrictTuple (fun idx ω => ω idx) pIdx ω)) = sch.WSet S := rfl
    have hfQ : (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω)) =
        fun ω r => (Sigr r ω, (Br r ω, Zr r ω)) := by
      funext ω r; exact congrFun (hgetComp r) ω
    change I2Cond sch.dist (fun ω => fP (restrictTuple (fun idx ω => ω idx) pIdx ω))
      (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω))
      (restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C)) = 0 at hind
    rw [hfP, hfQ, I2Cond_eq_sub] at hind
    rw [I2Cond_eq_sub]
    have he1 := H2Cond_eq_of_bij sch.dist (sch.WSet S) (sch.D C) _ fromD toD hD2 hD1
    have he2 := H2Cond_eq_of_bij sch.dist (sch.WSet S)
      (fun ω => ((fun r => (Sigr r ω, (Br r ω, Zr r ω))), sch.D C ω))
      (fun ω => ((fun r => (Sigr r ω, (Br r ω, Zr r ω))), restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) ω))
      (fun p => (p.1, fromD p.2)) (fun p => (p.1, toD p.2))
      (by funext ω; exact Prod.ext rfl (congrFun hD2 ω))
      (by funext ω; exact Prod.ext rfl (congrFun hD1 ω))
    linarith
  -- (1b) For any `r : Fin m` and `Tset : Finset (Fin m)` with `r ∉ Tset`:
  -- `I((Sigr r, (Br r, Zr r)); (W_S, restrictTuple (fun j => (Sigr j, (Br j, Zr j))) Tset) | D C) = 0`!
  have hcomp_ind : ∀ (r : Fin m) (Tset : Finset (Fin m)), r ∉ Tset →
      I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
        (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) Tset ω))
        (sch.D C) = 0 := by
    intro r Tset hrT
    let pIdx := idxComp r ∪ SecAggScheme.DIdx H C
    let qIdx := S.image Sum.inl ∪ Tset.biUnion idxComp ∪ SecAggScheme.DIdx H C
    have hsep : pIdx ∩ qIdx ⊆ SecAggScheme.DIdx H C := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h2 with h2 | h2
        · rcases Finset.mem_union.mp h2 with h2S | h2T
          · exact hidx_S r (Finset.mem_inter.mpr ⟨h1, h2S⟩)
          · rcases Finset.mem_biUnion.mp h2T with ⟨j, hjT, hj⟩
            have hne : r ≠ j := fun h => hrT (h ▸ hjT)
            exact hidx_disj r j hne (Finset.mem_inter.mpr ⟨h1, hj⟩)
        · exact h2
      · exact h1
    let fP := getComp r
    let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
        ((∀ _ : ↥S, Fin sch.L → sch.F) ×
         (∀ j : ↥Tset, (Fin sch.L → sch.F) × (((∀ k : ↥(P j.1), sch.XType k.1) × (∀ k : ↥(P j.1), sch.YType A hA k.1)) ×
          (∀ e : ↥(Et j.1), sch.KeyType e.1)))) := fun q =>
      (fun k => q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩,
       fun j => getComp j.1 (fun idx => q ⟨idx.1, by
         rcases Finset.mem_union.mp idx.2 with h1 | h2
         · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j.1, j.2, h1⟩))
         · exact Finset.mem_union_right _ h2⟩))
    have hind := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx (SecAggScheme.DIdx H C) hsep fP fQ
    have hfQ : (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω)) =
        fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) Tset ω) := by
      funext ω; refine Prod.ext rfl (funext fun j => congrFun (hgetComp j.1) ω)
    change I2Cond sch.dist (fun ω => fP (restrictTuple (fun idx ω => ω idx) pIdx ω))
      (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω))
      (restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C)) = 0 at hind
    rw [hgetComp r, hfQ, I2Cond_eq_sub] at hind
    rw [I2Cond_eq_sub]
    have he1 := H2Cond_eq_of_bij sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω))) (sch.D C) _ fromD toD hD2 hD1
    have he2 := H2Cond_eq_of_bij sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
      (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) Tset ω), sch.D C ω))
      (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) Tset ω), restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) ω))
      (fun p => (p.1, fromD p.2)) (fun p => (p.1, toD p.2))
      (by funext ω; exact Prod.ext rfl (congrFun hD2 ω))
      (by funext ω; exact Prod.ext rfl (congrFun hD1 ω))
    linarith
  -- Step 2: `H(Sigr r | Br r, D C) = L log2 q` for every `r : Fin m` (from security + `m ≥ 2`)!
  have hSigr_B : ∀ r : Fin m, H2Cond sch.dist (Sigr r) (fun ω => (Br r ω, sch.D C ω)) = (sch.L : ℝ) * log2 sch.q := by
    intro r
    have h1 := sch.HqCond_Sigma_D C (P r) (hPne r) (hPC r)
    unfold HqCond at h1
    have hPr_D : H2Cond sch.dist (Sigr r) (sch.D C) = (sch.L : ℝ) * log2 sch.q :=
      (div_eq_iff (ne_of_gt hqpos)).mp h1
    -- Since `m ≥ 2`, pick `r' ≠ r`; then `Sigma (A \ C) = Sigr r + Sigma ((A \ C) \ P r)` with `(A \ C) \ P r` nonempty!
    have hex_r' : ∃ r' : Fin m, r' ≠ r := by
      by_cases hr0 : r = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hr0]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hr0⟩
    rcases hex_r' with ⟨r', hr'ne⟩
    let Qset := (A \ C) \ P r
    have hQne : Qset.Nonempty := by
      rcases hPne r' with ⟨v, hv⟩
      have hvAC : v ∈ A \ C := (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, hv⟩)).1
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hvAC, Finset.disjoint_right.mp (hPdisj r r' hr'ne.symm) hv⟩⟩
    have hQC : Disjoint Qset C := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
    have hPQ_disj : Disjoint (P r) Qset := Finset.disjoint_sdiff
    have hPQ_union : P r ∪ Qset = A \ C := by
      have hsub : P r ⊆ A \ C := fun x hx => (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1
      exact Finset.union_sdiff_of_subset hsub
    -- `H(Sigr r | Sigma (A \ C), D C) = L log2 q` (since `Sigr r ⊥ Sigma Qset | D C`)
    have hSigr_Sig : H2Cond sch.dist (Sigr r) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = (sch.L : ℝ) * log2 sch.q := by
      have hQ1 := sch.HqCond_Sigma_D C Qset hQne hQC
      have hAC1 := sch.HqCond_Sigma_D C (A \ C) (by rcases hPne r with ⟨v, hv⟩; exact ⟨v, (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hv⟩)).1⟩) disjoint_sdiff_self_left
      unfold HqCond at hQ1 hAC1
      have hQ2 : H2Cond sch.dist (sch.Sigma Qset) (sch.D C) = (sch.L : ℝ) * log2 sch.q := (div_eq_iff (ne_of_gt hqpos)).mp hQ1
      have hAC2 : H2Cond sch.dist (sch.Sigma (A \ C)) (sch.D C) = (sch.L : ℝ) * log2 sch.q := (div_eq_iff (ne_of_gt hqpos)).mp hAC1
      have hPQ_ind : I2Cond sch.dist (Sigr r) (sch.Sigma Qset) (sch.D C) = 0 := by
        have hsep' : (P r).image Sum.inl ∩ Qset.image Sum.inl ⊆ SecAggScheme.DIdx H C := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨v, hv, heq⟩; injection heq with huv; subst huv
          exact absurd hv (Finset.disjoint_left.mp hPQ_disj hu)
        have hind0 := I2Cond_piDist_eq_zero sch.primDist ((P r).image Sum.inl) (Qset.image Sum.inl) (SecAggScheme.DIdx H C) hsep'
          (fun p l => ∑ k ∈ (P r).attach, p ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩ l)
          (fun q l => ∑ k ∈ Qset.attach, q ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩ l)
        have h1 : (fun (ω : sch.Omega) l => ∑ k ∈ (P r).attach, restrictTuple (fun idx (ω : sch.Omega) => ω idx) ((P r).image Sum.inl) ω ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩ l) = Sigr r := by
          funext ω l; exact Finset.sum_attach (P r) (fun k => sch.W k ω l)
        have h2 : (fun (ω : sch.Omega) l => ∑ k ∈ Qset.attach, restrictTuple (fun idx (ω : sch.Omega) => ω idx) (Qset.image Sum.inl) ω ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩ l) = sch.Sigma Qset := by
          funext ω l; exact Finset.sum_attach Qset (fun k => sch.W k ω l)
        change I2Cond sch.dist _ _ (restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C)) = 0 at hind0
        rw [h1, h2, I2Cond_eq_sub] at hind0
        rw [I2Cond_eq_sub]
        have he1 := H2Cond_eq_of_bij sch.dist (Sigr r) (sch.D C) _ fromD toD hD2 hD1
        have he2 := H2Cond_eq_of_bij sch.dist (Sigr r) (fun ω => (sch.Sigma Qset ω, sch.D C ω))
          (fun ω => (sch.Sigma Qset ω, restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) ω))
          (fun p => (p.1, fromD p.2)) (fun p => (p.1, toD p.2))
          (by funext ω; exact Prod.ext rfl (congrFun hD2 ω))
          (by funext ω; exact Prod.ext rfl (congrFun hD1 ω))
        linarith
      rw [I2Cond_eq_sub] at hPQ_ind
      have hc1 := H2Cond_pair_left sch.dist (Sigr r) (sch.Sigma Qset) (sch.D C)
      have hc2 := H2Cond_pair_left sch.dist (Sigr r) (sch.Sigma (A \ C)) (sch.D C)
      have hbij : H2Cond sch.dist (fun ω => (Sigr r ω, sch.Sigma (A \ C) ω)) (sch.D C) =
          H2Cond sch.dist (fun ω => (Sigr r ω, sch.Sigma Qset ω)) (sch.D C) :=
        H2Cond_left_eq_of_bij sch.dist _ _ (sch.D C)
          (fun p => (p.1, fun l => p.2 l - p.1 l)) (fun p => (p.1, fun l => p.1 l + p.2 l))
          (by funext ω; refine Prod.ext rfl (funext fun l => ?_); dsimp [Sigr, SecAggScheme.Sigma]; rw [← hPQ_union, Finset.sum_union hPQ_disj]; ring)
          (by funext ω; refine Prod.ext rfl (funext fun l => ?_); dsimp [Sigr, SecAggScheme.Sigma]; rw [← hPQ_union, Finset.sum_union hPQ_disj])
      linarith
    -- Security: `I(W_{H_C}; (XAll, Y_A^A) | Sigma (A \ C), D C) = 0` ⇒ `H(Sigr r | Br r, Sigma (A \ C), D C) = L log2 q`!
    have hsec := hvalid.2 A C hA hCT
    unfold IqCond at hsec
    have hsec2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
        (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
        (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 :=
      (div_eq_zero_iff.mp hsec).resolve_right (ne_of_gt hqpos)
    have hPrHC : P r ⊆ Hypergraph.honestUsers C := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hPC r) hx⟩
    have hsec_Sr : I2Cond sch.dist (Sigr r) (Br r) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 := by
      have hge := I2Cond_nonneg sch.dist (Sigr r) (Br r) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω))
      have h1 : I2Cond sch.dist (Sigr r) (Br r) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (Br r) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet _), I2Cond_eq_sub, I2Cond_eq_sub]
        have hle := H2Cond_comp_right_le sch.dist (Br r)
          (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, (sch.Sigma (A \ C) ω, sch.D C ω)))
          (fun p => (fun l => ∑ k ∈ (P r).attach, p.1 ⟨k.1, hPrHC k.2⟩ l, p.2))
        have hc : ((fun p => (fun l => ∑ k ∈ (P r).attach, p.1 ⟨k.1, hPrHC k.2⟩ l, p.2)) ∘
            fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, (sch.Sigma (A \ C) ω, sch.D C ω))) =
            fun ω => (Sigr r ω, (sch.Sigma (A \ C) ω, sch.D C ω)) := by
          funext ω; exact Prod.ext (funext fun l => Finset.sum_attach (P r) (fun k => sch.W k ω l)) rfl
        rw [hc] at hle; linarith
      have h2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (Br r) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
            (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
            (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have hle := H2Cond_comp_right_le sch.dist (sch.WSet (Hypergraph.honestUsers C))
          (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω)))
          (fun p => ((fun k : ↥(P r) => p.1.1 k.1, fun k : ↥(P r) => p.1.2 ⟨k.1, hPsubA r k.2⟩), p.2))
        have hc : ((fun p => ((fun k : ↥(P r) => p.1.1 k.1, fun k : ↥(P r) => p.1.2 ⟨k.1, hPsubA r k.2⟩), p.2)) ∘
            fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω))) =
            fun ω => (Br r ω, (sch.Sigma (A \ C) ω, sch.D C ω)) := rfl
        rw [hc] at hle; linarith
      linarith
    rw [I2Cond_eq_sub] at hsec_Sr
    have hle1 : H2Cond sch.dist (Sigr r) (fun ω => (Br r ω, sch.D C ω)) ≤ H2Cond sch.dist (Sigr r) (sch.D C) :=
      H2Cond_comp_right_le sch.dist (Sigr r) (fun ω => (Br r ω, sch.D C ω)) Prod.snd
    have hle2 : H2Cond sch.dist (Sigr r) (fun ω => (Br r ω, (sch.Sigma (A \ C) ω, sch.D C ω))) ≤
        H2Cond sch.dist (Sigr r) (fun ω => (Br r ω, sch.D C ω)) :=
      H2Cond_comp_right_le sch.dist (Sigr r) (fun ω => (Br r ω, (sch.Sigma (A \ C) ω, sch.D C ω))) (fun p => (p.1, p.2.2))
    linarith
  -- Step 3: `H(W_S | D C) = |S| * L * log2 q` and `H(W_S | B) = |S| * L * log2 q`!
  have hWS_D : H2Cond sch.dist (sch.WSet S) (sch.D C) = (S.card : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
    -- By induction on `S` using `HqCond_Sigma_D` on singletons and mutual independence of `W_k` given `D C`!
    have hgen : ∀ (S0 : Finset (Fin K)), Disjoint S0 C →
        H2Cond sch.dist (sch.WSet S0) (sch.D C) = (S0.card : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
      intro S0
      induction S0 using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
        have hge := H2Cond_nonneg sch.dist (sch.WSet ∅) (sch.D C)
        have hle1 := H2Cond_le sch.dist (sch.WSet ∅) (sch.D C)
        have hle2 := H2_le_log2_card sch.dist (sch.WSet ∅)
        have hcard1 : Fintype.card (∀ _ : ↥(∅ : Finset (Fin K)), Fin sch.L → sch.F) = 1 := Fintype.card_unique
        rw [hcard1] at hle2; simp [log2] at hle2; linarith
      | @insert a s ha ih =>
        intro hdisj
        have haC : a ∉ C := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
        have hsC : Disjoint s C := hdisj.mono_left (Finset.subset_insert _ _)
        have hih := ih hsC
        have ha1 := sch.HqCond_Sigma_D C {a} (Finset.singleton_nonempty a) (Finset.disjoint_singleton_left.mpr haC)
        unfold HqCond at ha1
        have hWa : H2Cond sch.dist (sch.W a) (sch.D C) = (sch.L : ℝ) * log2 sch.q := by
          have hsig : sch.Sigma {a} = sch.W a := by funext ω l; simp [SecAggScheme.Sigma]
          rw [hsig] at ha1; exact (div_eq_iff (ne_of_gt hqpos)).mp ha1
        have hbij : H2Cond sch.dist (sch.WSet (insert a s)) (sch.D C) =
            H2Cond sch.dist (fun ω => (sch.W a ω, sch.WSet s ω)) (sch.D C) :=
          H2Cond_left_eq_of_bij sch.dist _ _ (sch.D C)
            (fun p => (p ⟨a, Finset.mem_insert_self _ _⟩, fun k => p ⟨k.1, Finset.mem_insert_of_mem k.2⟩))
            (fun p k => if h : k.1 = a then p.1 else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩)
            rfl (by funext ω k; dsimp [SecAggScheme.WSet]; by_cases h : k.1 = a <;> simp [h])
        have hind : I2Cond sch.dist (sch.W a) (sch.WSet s) (sch.D C) = 0 := by
          have hsep' : ({Sum.inl a} : Finset (PrimIdx H)) ∩ s.image Sum.inl ⊆ SecAggScheme.DIdx H C := by
            intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
            rw [Finset.mem_singleton.mp h1] at h2
            rcases Finset.mem_image.mp h2 with ⟨v, hv, heq⟩; injection heq with hva; exact absurd (hva ▸ hv) ha
          have hind0 := I2Cond_piDist_eq_zero sch.primDist {Sum.inl a} (s.image Sum.inl) (SecAggScheme.DIdx H C) hsep'
            (fun p => p ⟨Sum.inl a, Finset.mem_singleton_self _⟩)
            (fun q (k : ↥s) => q ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩)
          change I2Cond sch.dist (sch.W a) (sch.WSet s) (restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C)) = 0 at hind0
          rw [I2Cond_eq_sub] at hind0 ⊢
          have he1 := H2Cond_eq_of_bij sch.dist (sch.W a) (sch.D C) _ fromD toD hD2 hD1
          have he2 := H2Cond_eq_of_bij sch.dist (sch.W a) (fun ω => (sch.WSet s ω, sch.D C ω))
            (fun ω => (sch.WSet s ω, restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) ω))
            (fun p => (p.1, fromD p.2)) (fun p => (p.1, toD p.2))
            (by funext ω; exact Prod.ext rfl (congrFun hD2 ω))
            (by funext ω; exact Prod.ext rfl (congrFun hD1 ω))
          linarith
        rw [I2Cond_eq_sub] at hind
        have hc := H2Cond_pair_left sch.dist (sch.W a) (sch.WSet s) (sch.D C)
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        linarith
    exact hgen S hSC
  -- From `hWS_ind_all`, `(W_S, Sigr r)` and `Z_{\ r}` satisfy:
  -- (3a) `H(W_S, Sigr r | B) = (s + 1) L log2 q` and `I((W_S, Sigr r); Z_{\ r} | B) = 0`!
  have hWS_Sigr_B : ∀ r : Fin m,
      H2Cond sch.dist (fun ω => (sch.WSet S ω, Sigr r ω)) B =
        ((S.card + 1 : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
    intro r
    -- `W_S ⊥ (Sigr r, B) | D C` from `hWS_ind_all`!
    have hWS_ind_SB : I2Cond sch.dist (sch.WSet S) (fun ω => (Sigr r ω, B ω)) (sch.D C) = 0 := by
      have hge := I2Cond_nonneg sch.dist (sch.WSet S) (fun ω => (Sigr r ω, B ω)) (sch.D C)
      have hle : I2Cond sch.dist (sch.WSet S) (fun ω => (Sigr r ω, B ω)) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet S) (fun ω => fun j : Fin m => (Sigr j ω, (Br j ω, Zr j ω))) (sch.D C) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have h1 := H2Cond_comp_right_le sch.dist (sch.WSet S)
          (fun ω => ((fun j : Fin m => (Sigr j ω, (Br j ω, Zr j ω))), sch.D C ω))
          (fun p => ((p.1 r).1, (p.2, fun j => (p.1 j).2.1), p.2))
        have h2 := H2Cond_eq_of_bij sch.dist (sch.WSet S)
          (fun ω => ((Sigr r ω, B ω), sch.D C ω))
          (fun ω => ((Sigr r ω, B ω, sch.D C ω)))
          (fun p => (p.1.1, p.1.2, p.2)) (fun p => ((p.1, p.2.1), p.2.2)) rfl rfl
        have hc : ((fun p => ((p.1 r).1, (p.2, fun j => (p.1 j).2.1), p.2)) ∘
            fun ω => ((fun j : Fin m => (Sigr j ω, (Br j ω, Zr j ω))), sch.D C ω)) =
            fun ω => (Sigr r ω, B ω, sch.D C ω) := rfl
        rw [hc] at h1; linarith
      linarith
    -- Also `Sigr r ⊥ (fun j ≠ r => Br j) | (Br r, D C)` from `hcomp_ind r (univ.erase r)`!
    have hSr_B : H2Cond sch.dist (Sigr r) B = (sch.L : ℝ) * log2 sch.q := by
      have hind := hcomp_ind r (Finset.univ.erase r) (Finset.notMem_erase _ _)
      have hsub : I2Cond sch.dist (fun ω => (Sigr r ω, Br r ω))
          (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C) = 0 := by
        have hge := I2Cond_nonneg sch.dist (fun ω => (Sigr r ω, Br r ω))
          (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C)
        have h1 : I2Cond sch.dist (fun ω => (Sigr r ω, Br r ω))
            (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C) ≤
            I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω)) (sch.D C) := by
          have ha : I2Cond sch.dist (fun ω => (Sigr r ω, Br r ω))
              (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C) ≤
              I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
                (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C) := by
            rw [I2Cond_comm, I2Cond_comm sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω))), I2Cond_eq_sub, I2Cond_eq_sub]
            have hle := H2Cond_comp_right_le sch.dist (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω)
              (fun ω => ((Sigr r ω, (Br r ω, Zr r ω)), sch.D C ω)) (fun p => ((p.1.1, p.1.2.1), p.2))
            have hc : ((fun p => ((p.1.1, p.1.2.1), p.2)) ∘ fun ω => ((Sigr r ω, (Br r ω, Zr r ω)), sch.D C ω)) =
                fun ω => ((Sigr r ω, Br r ω), sch.D C ω) := rfl
            rw [hc] at hle; linarith
          have hb : I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C) ≤
              I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
                (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω)) (sch.D C) := by
            rw [I2Cond_eq_sub, I2Cond_eq_sub]
            have hle := H2Cond_comp_right_le sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), sch.D C ω))
              (fun p => (fun j => (p.1.2 j).2.1, p.2))
            have hc : ((fun p => (fun j => (p.1.2 j).2.1, p.2)) ∘ fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), sch.D C ω)) =
                fun ω => (restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω, sch.D C ω) := rfl
            rw [hc] at hle; linarith
          linarith
        linarith
      -- Chain rule on `hsub`: `I(Sigr r; B_{\ r} | Br r, D C) = 0`!
      have hnn1 := I2Cond_nonneg sch.dist (Sigr r) (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (fun ω => (Br r ω, sch.D C ω))
      have hnn2 := I2Cond_nonneg sch.dist (Br r) (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C)
      rw [I2Cond_eq_sub] at hsub hnn1 hnn2
      have hc1 := H2Cond_pair_left sch.dist (Sigr r) (Br r) (sch.D C)
      have hc2 := H2Cond_pair_left sch.dist (Sigr r) (Br r) (fun ω => (restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω, sch.D C ω))
      have hrb := H2Cond_reord_3b sch.dist (Sigr r) (Br r) (fun ω => restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω) (sch.D C)
      have hB_eq : H2Cond sch.dist (Sigr r) B =
          H2Cond sch.dist (Sigr r) (fun ω => (restrictTuple (fun j ω => Br j ω) (Finset.univ.erase r) ω, (Br r ω, sch.D C ω))) :=
        H2Cond_eq_of_bij sch.dist (Sigr r) B _
          (fun p => (fun j => p.2 j.1, (p.2 r, p.1)))
          (fun p => (p.2.2, fun j => if h : j = r then h ▸ p.2.1 else p.1 ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩))
          rfl (by
            funext ω; refine Prod.ext rfl (funext fun j => ?_)
            dsimp only [Function.comp_apply, B, Br, restrictTuple]
            split_ifs with h
            · subst h; rfl
            · rfl)
      have hSr_le : H2Cond sch.dist (Sigr r) B ≤ H2Cond sch.dist (Sigr r) (fun ω => (Br r ω, sch.D C ω)) :=
        H2Cond_comp_right_le sch.dist (Sigr r) B (fun p => (p.2 r, p.1))
      linarith [hSigr_B r]
    -- Now combine `H(W_S, Sigr r | B) = H(Sigr r | B) + H(W_S | Sigr r, B)` with `hWS_ind_SB`!
    have hWS_SB : H2Cond sch.dist (sch.WSet S) (fun ω => (Sigr r ω, B ω)) = (S.card : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
      rw [I2Cond_eq_sub] at hWS_ind_SB
      have hdup : H2Cond sch.dist (sch.WSet S) (fun ω => ((Sigr r ω, B ω), sch.D C ω)) =
          H2Cond sch.dist (sch.WSet S) (fun ω => (Sigr r ω, B ω)) :=
        H2Cond_eq_of_bij sch.dist (sch.WSet S) _ _ Prod.fst (fun p => (p, p.2.1)) rfl rfl
      linarith [hWS_D]
    have hc := H2Cond_pair_left sch.dist (sch.WSet S) (Sigr r) B
    push_cast; linarith
  -- Step 4: Decodability gives `H(Sigma (A \ C) | B, U') = 0` and component determinacy `H(Sigr j | B, U', W_S, Z_{\ r}) = 0` for `j ≠ r`!
  let U2 := A \ (S \ S')
  have hU2_sub : U2 ⊆ A := Finset.sdiff_subset
  have hdec0 := hvalid.1 A U2 hA hU2_sub hU2
  unfold HqCond at hdec0
  have hdec2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A U2 hA hU2_sub ω)) = 0 :=
    (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
  -- Helper: `(XSet A, YSet A U2)` is a deterministic function of `(B, U')`!
  have hBU'_to_dec : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (B ω, U' ω)) = 0 := by
    have hmem_part : ∀ k ∈ A, k ∈ C ∨ k ∈ S ∨ ∃ r : Fin m, k ∈ P r := by
      intro k hkA
      by_cases hkC : k ∈ C
      · exact Or.inl hkC
      · by_cases hkS : k ∈ S
        · exact Or.inr (Or.inl hkS)
        · have hkP : k ∈ (A \ C) \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hkA, hkC⟩, hkS⟩
          rw [← hPunion] at hkP
          rcases Finset.mem_biUnion.mp hkP with ⟨r, _, hr⟩
          exact Or.inr (Or.inr ⟨r, hr⟩)
    classical
    let toXY : ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
        (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
        ((∀ k : ↥S, sch.XType k.1) × (∀ k : ↥S', sch.YType A hA k.1))) →
        ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥U2, sch.YType A hA k.1)) := fun p =>
      (fun k =>
        if hkC : k.1 ∈ C then
          sch.enc1 k.1 (p.1.1.1 ⟨k.1, hkC⟩)
            (fun e => p.1.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, hkC⟩⟩⟩)
        else if hkS : k.1 ∈ S then p.2.1 ⟨k.1, hkS⟩
        else
          have hex : ∃ r : Fin m, k.1 ∈ P r := (hmem_part k.1 k.2).resolve_left hkC |>.resolve_left hkS
          (p.1.2 (Classical.choose hex)).1 ⟨k.1, Classical.choose_spec hex⟩,
       fun k =>
        if hkC : k.1 ∈ C then
          sch.enc2 A hA k.1 (hU2_sub k.2) (p.1.1.1 ⟨k.1, hkC⟩)
            (fun e => p.1.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, hkC⟩⟩⟩)
        else if hkS' : k.1 ∈ S' then p.2.2 ⟨k.1, hkS'⟩
        else
          have hkNotS : k.1 ∉ S := fun hkS => (Finset.mem_sdiff.mp k.2).2 (Finset.mem_sdiff.mpr ⟨hkS, hkS'⟩)
          have hex : ∃ r : Fin m, k.1 ∈ P r := (hmem_part k.1 (hU2_sub k.2)).resolve_left hkC |>.resolve_left hkNotS
          (p.1.2 (Classical.choose hex)).2 ⟨k.1, Classical.choose_spec hex⟩)
    have htoXY : toXY ∘ (fun ω => (B ω, U' ω)) = fun ω => (sch.XSet A ω, sch.YSet A U2 hA hU2_sub ω) := by
      funext ω; refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · dsimp [toXY, B, U', Br, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.D, SecAggScheme.WSet, SecAggScheme.ZEdges, SecAggScheme.ZUser]
        split_ifs <;> rfl
      · dsimp [toXY, B, U', Br, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.D, SecAggScheme.WSet, SecAggScheme.ZEdges, SecAggScheme.ZUser]
        split_ifs <;> rfl
    have hSigA0 : H2Cond sch.dist (sch.Sigma A) (fun ω => (B ω, U' ω)) = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.Sigma A) (fun ω => (B ω, U' ω))
      have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A) (fun ω => (B ω, U' ω)) toXY
      rw [htoXY] at hle; linarith
    -- Subtract `∑_{k ∈ A ∩ C} W_k` (known from `D C` in `B`) to get `Sigma (A \ C)`!
    let subC : (Fin sch.L → sch.F) ×
        ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
         ((∀ k : ↥S, sch.XType k.1) × (∀ k : ↥S', sch.YType A hA k.1))) → (Fin sch.L → sch.F) :=
      fun p l => p.1 l - ∑ k ∈ (A ∩ C).attach, p.2.1.1.1 ⟨k.1, (Finset.mem_inter.mp k.2).2⟩ l
    have hcomp : subC ∘ (fun ω => (sch.Sigma A ω, (B ω, U' ω))) = sch.Sigma (A \ C) := by
      funext ω l; dsimp [subC, B, SecAggScheme.Sigma, SecAggScheme.D, SecAggScheme.WSet]
      have h1 : (∑ k ∈ (A ∩ C).attach, sch.W k.1 ω l) = ∑ k ∈ A ∩ C, sch.W k ω l :=
        Finset.sum_attach (A ∩ C) (fun k => sch.W k ω l)
      have h2 : (∑ k ∈ A \ C, sch.W k ω l) + (∑ k ∈ A ∩ C, sch.W k ω l) = ∑ k ∈ A, sch.W k ω l := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2),
            Finset.sdiff_union_inter]
      rw [h1, ← h2]; ring
    have hle := H2Cond_comp_pair_le sch.dist (sch.Sigma A) (fun ω => (B ω, U' ω)) subC
    change H2Cond sch.dist (subC ∘ fun ω => (sch.Sigma A ω, (B ω, U' ω))) (fun ω => (B ω, U' ω)) ≤ _ at hle
    rw [hcomp] at hle
    have hge := H2Cond_nonneg sch.dist (sch.Sigma (A \ C)) (fun ω => (B ω, U' ω))
    linarith
  -- Component determinacy: `H(Sigr j | Br j, D C, Zr j) = 0` for every `j : Fin m`!
  have hcomp_det : ∀ j : Fin m, H2Cond sch.dist (Sigr j) (fun ω => (Br j ω, sch.D C ω, Zr j ω)) = 0 := by
    intro j
    -- `H(Sigma (A \ C) | B, U', W_S, Z_{[m]}, {W_{P_q}}_{q ≠ j}) = 0` (by `hBU'_to_dec`)
    -- Wait: `(W_S, {W_{P_q}}_{q ≠ j}, {Br q}_{q ≠ j}, Z_{[m]}, D C)` determines `U'` AND `Sigma ((A \ C) \ P j)`,
    -- so `H(Sigr j | Br j, D C, Zr j, (W_S, {W_{P_q}, Br q, Zr q}_{q ≠ j})) = 0`!
    -- And `(Sigr j, Br j, Zr j)` is independent of `(W_S, {W_{P_q}, Br q, Zr q}_{q ≠ j})` given `D C`!
    -- Let `Other j ω := (sch.WSet S ω, fun q : {q : Fin m // q ≠ j} => (sch.WSet (P q.1) ω, Br q.1 ω, Zr q.1 ω))`!
    let Other : sch.Omega → _ := fun ω =>
      (sch.WSet S ω, restrictTuple (fun q ω => (sch.WSet (P q) ω, (Br q ω, Zr q ω))) (Finset.univ.erase j) ω)
    -- Show `I((Sigr j, Br j, Zr j); Other | D C) = 0` (same disjoint-index argument as `hcomp_ind`)!
    have hO_ind : I2Cond sch.dist (fun ω => (Sigr j ω, (Br j ω, Zr j ω))) Other (sch.D C) = 0 := by
      let pIdx := idxComp j ∪ SecAggScheme.DIdx H C
      let qIdx := S.image Sum.inl ∪ (Finset.univ.erase j).biUnion idxComp ∪ SecAggScheme.DIdx H C
      have hsep : pIdx ∩ qIdx ⊆ SecAggScheme.DIdx H C := by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h2 with h2 | h2
          · rcases Finset.mem_union.mp h2 with h2S | h2T
            · exact hidx_S j (Finset.mem_inter.mpr ⟨h1, h2S⟩)
            · rcases Finset.mem_biUnion.mp h2T with ⟨q, hqT, hq⟩
              exact hidx_disj j q (Finset.mem_erase.mp hqT).1.symm (Finset.mem_inter.mpr ⟨h1, hq⟩)
          · exact h2
        · exact h1
      let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
          ((∀ _ : ↥S, Fin sch.L → sch.F) ×
           (∀ q : ↥(Finset.univ.erase j), (∀ _ : ↥(P q.1), Fin sch.L → sch.F) ×
             (((∀ k : ↥(P q.1), sch.XType k.1) × (∀ k : ↥(P q.1), sch.YType A hA k.1)) ×
              (∀ e : ↥(Et q.1), sch.KeyType e.1)))) := fun q =>
        (fun k : ↥S => q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩,
         fun r : ↥(Finset.univ.erase j) =>
           (fun k : ↥(P r.1) => q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r.1, r.2, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩)⟩))⟩,
            (getComp r.1 (fun idx => q ⟨idx.1, by
              rcases Finset.mem_union.mp idx.2 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r.1, r.2, h1⟩))
              · exact Finset.mem_union_right _ h2⟩)).2))
      have hind := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx (SecAggScheme.DIdx H C) hsep (getComp j) fQ
      have hfQ : (fun ω => fQ (restrictTuple (fun idx (ω : sch.Omega) => ω idx) qIdx ω)) = Other := by
        funext ω; refine Prod.ext rfl (funext fun r => Prod.ext rfl ?_)
        dsimp only [fQ, Other, restrictTuple]
        have hr := congrFun (hgetComp r.1) ω
        exact congrArg Prod.snd hr
      change I2Cond sch.dist (fun ω => getComp j (restrictTuple (fun idx ω => ω idx) pIdx ω))
        (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω))
        (restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C)) = 0 at hind
      rw [hgetComp j, hfQ, I2Cond_eq_sub] at hind
      rw [I2Cond_eq_sub]
      have he1 := H2Cond_eq_of_bij sch.dist (fun ω => (Sigr j ω, (Br j ω, Zr j ω))) (sch.D C) _ fromD toD hD2 hD1
      have he2 := H2Cond_eq_of_bij sch.dist (fun ω => (Sigr j ω, (Br j ω, Zr j ω)))
        (fun ω => (Other ω, sch.D C ω))
        (fun ω => (Other ω, restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) ω))
        (fun p => (p.1, fromD p.2)) (fun p => (p.1, toD p.2))
        (by funext ω; exact Prod.ext rfl (congrFun hD2 ω))
        (by funext ω; exact Prod.ext rfl (congrFun hD1 ω))
      linarith
    -- From `hO_ind`: `H(Sigr j | Br j, D C, Zr j) = H(Sigr j | Br j, D C, Zr j, Other)`!
    have hdropO : H2Cond sch.dist (Sigr j) (fun ω => (Br j ω, sch.D C ω, Zr j ω)) =
        H2Cond sch.dist (Sigr j) (fun ω => (Other ω, (Br j ω, sch.D C ω, Zr j ω))) := by
      have hnn1 := I2Cond_nonneg sch.dist (Sigr j) Other (fun ω => ((Br j ω, Zr j ω), sch.D C ω))
      have hnn2 := I2Cond_nonneg sch.dist (fun ω => (Br j ω, Zr j ω)) Other (sch.D C)
      rw [I2Cond_eq_sub] at hO_ind hnn1 hnn2
      have hc1 := H2Cond_pair_left sch.dist (Sigr j) (fun ω => (Br j ω, Zr j ω)) (sch.D C)
      have hc2 := H2Cond_pair_left sch.dist (Sigr j) (fun ω => (Br j ω, Zr j ω)) (fun ω => (Other ω, sch.D C ω))
      have hrb := H2Cond_reord_3b sch.dist (Sigr j) (fun ω => (Br j ω, Zr j ω)) Other (sch.D C)
      have he1 := H2Cond_eq_of_bij sch.dist (Sigr j) (fun ω => ((Br j ω, Zr j ω), sch.D C ω))
        (fun ω => (Br j ω, sch.D C ω, Zr j ω)) (fun p => (p.1.1, p.2, p.1.2)) (fun p => ((p.1, p.2.2), p.2.1)) rfl rfl
      have he2 := H2Cond_eq_of_bij sch.dist (Sigr j) (fun ω => (Other ω, ((Br j ω, Zr j ω), sch.D C ω)))
        (fun ω => (Other ω, (Br j ω, sch.D C ω, Zr j ω))) (fun p => (p.1, (p.2.1.1, p.2.2, p.2.1.2)))
        (fun p => (p.1, ((p.2.1, p.2.2.2), p.2.2.1))) rfl rfl
      linarith
    -- Now show `H(Sigr j | Other, (Br j, D C, Zr j)) = 0` because `(Other, Br j, D C, Zr j)` determines `(B, U')` and `Sigma ((A \ C) \ P j)`!
    rw [hdropO]
    -- `(Other, (Br j, D C, Zr j))` determines `(B, U')`!
    let toBU' : (((∀ _ : ↥S, Fin sch.L → sch.F) ×
        (∀ q : ↥(Finset.univ.erase j), (∀ _ : ↥(P q.1), Fin sch.L → sch.F) ×
          (((∀ k : ↥(P q.1), sch.XType k.1) × (∀ k : ↥(P q.1), sch.YType A hA k.1)) ×
           (∀ e : ↥(Et q.1), sch.KeyType e.1)))) ×
        (((∀ k : ↥(P j), sch.XType k.1) × (∀ k : ↥(P j), sch.YType A hA k.1)) ×
         ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
         (∀ e : ↥(Et j), sch.KeyType e.1))) →
        ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
         ((∀ k : ↥S, sch.XType k.1) × (∀ k : ↥S', sch.YType A hA k.1))) := fun p =>
      let dC := p.2.2.1
      let getB (r : Fin m) := if h : r = j then h ▸ p.2.1 else (p.1.2 ⟨r, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩).2.1
      let getZall (k : Fin K) (hkS : k ∈ S) (e : {e : ↥H.edges // k ∈ e.1}) : sch.KeyType e.1 :=
        if hdC : Disjoint e.1.1 C then
          have heEsc : e.1 ∈ Esc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, Finset.not_disjoint_iff.mpr ⟨k, e.2, hkS⟩⟩
          have hex : ∃ r : Fin m, e.1 ∈ Et r := by
            have := hEt_union ▸ heEsc; rcases Finset.mem_biUnion.mp this with ⟨r, _, hr⟩; exact ⟨r, hr⟩
          let r0 := Classical.choose hex
          have hr0 : e.1 ∈ Et r0 := Classical.choose_spec hex
          if hrj : r0 = j then p.2.2.2 ⟨e.1, hrj ▸ hr0⟩
          else (p.1.2 ⟨r0, Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ _⟩⟩).2.2 ⟨e.1, hr0⟩
        else dC.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, hdC⟩⟩
      ((dC, getB),
       (fun k : ↥S => sch.enc1 k.1 (p.1.1 k) (getZall k.1 k.2),
        fun k : ↥S' => sch.enc2 A hA k.1 (hS'subA k.2) (p.1.1 ⟨k.1, hS'sub k.2⟩) (getZall k.1 (hS'sub k.2))))
    have htoBU' : toBU' ∘ (fun ω => (Other ω, (Br j ω, sch.D C ω, Zr j ω))) = fun ω => (B ω, U' ω) := by
      funext ω; refine Prod.ext (Prod.ext rfl (funext fun r => ?_)) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
      · dsimp only [Function.comp_apply, toBU', B, Br, Other, restrictTuple]
        split_ifs with h
        · subst h; rfl
        · rfl
      · dsimp only [Function.comp_apply, toBU', U', SecAggScheme.XSet, SecAggScheme.X]
        congr 1; funext e
        by_cases hdC : Disjoint e.1.1 C
        · change (if hdC : Disjoint e.1.1 C then (if hrj : _ = j then sch.Z e.1 ω else sch.Z e.1 ω) else sch.Z e.1 ω) = sch.Z e.1 ω
          split_ifs <;> rfl
        · change (if hdC : Disjoint e.1.1 C then (if hrj : _ = j then sch.Z e.1 ω else sch.Z e.1 ω) else sch.Z e.1 ω) = sch.Z e.1 ω
          split_ifs <;> rfl
      · dsimp only [Function.comp_apply, toBU', U', SecAggScheme.YSet, SecAggScheme.Y]
        congr 1; funext e
        change (if hdC : Disjoint e.1.1 C then (if hrj : _ = j then sch.Z e.1 ω else sch.Z e.1 ω) else sch.Z e.1 ω) = sch.Z e.1 ω
        split_ifs <;> rfl
    have hSigAC0 : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (Other ω, (Br j ω, sch.D C ω, Zr j ω))) = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.Sigma (A \ C)) (fun ω => (Other ω, (Br j ω, sch.D C ω, Zr j ω)))
      have hle := H2Cond_comp_right_le sch.dist (sch.Sigma (A \ C)) (fun ω => (Other ω, (Br j ω, sch.D C ω, Zr j ω))) toBU'
      rw [htoBU'] at hle; linarith
    -- Subtract `∑_{k ∈ S} W_k + ∑_{q ≠ j} ∑_{k ∈ P q} W_k` (all in `Other`) from `Sigma (A \ C)` to get `Sigr j`!
    let obs (ω : sch.Omega) := (Other ω, (Br j ω, sch.D C ω, Zr j ω))
    let subRest : (Fin sch.L → sch.F) ×
        (((∀ _ : ↥S, Fin sch.L → sch.F) ×
          (∀ q : ↥(Finset.univ.erase j), (∀ _ : ↥(P q.1), Fin sch.L → sch.F) ×
            (((∀ k : ↥(P q.1), sch.XType k.1) × (∀ k : ↥(P q.1), sch.YType A hA k.1)) ×
             (∀ e : ↥(Et q.1), sch.KeyType e.1)))) ×
         (((∀ k : ↥(P j), sch.XType k.1) × (∀ k : ↥(P j), sch.YType A hA k.1)) ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ e : ↥(Et j), sch.KeyType e.1))) → (Fin sch.L → sch.F) := fun p l =>
      p.1 l - (∑ k ∈ S.attach, p.2.1.1 k l) -
        ∑ q ∈ (Finset.univ.erase j).attach, ∑ k ∈ (P q.1).attach, (p.2.1.2 q).1 k l
    have hsubRest : subRest ∘ (fun ω => (sch.Sigma (A \ C) ω, obs ω)) = Sigr j := by
      funext ω l; dsimp only [Function.comp_apply, subRest, obs, Other, Sigr, SecAggScheme.Sigma, SecAggScheme.WSet, restrictTuple]
      have h1 : (∑ k ∈ S.attach, sch.W k.1 ω l) = ∑ k ∈ S, sch.W k ω l :=
        Finset.sum_attach S (fun k => sch.W k ω l)
      have h2 : (∑ q ∈ (Finset.univ.erase j).attach, ∑ k ∈ (P q.1).attach, sch.W k.1 ω l) =
          ∑ q ∈ Finset.univ.erase j, ∑ k ∈ P q, sch.W k ω l := by
        rw [Finset.sum_congr rfl fun q _ => Finset.sum_attach (P q.1) (fun k => sch.W k ω l)]
        exact Finset.sum_attach (Finset.univ.erase j) (fun q => ∑ k ∈ P q, sch.W k ω l)
      have h3 : (∑ k ∈ A \ C, sch.W k ω l) = (∑ k ∈ S, sch.W k ω l) + ∑ q : Fin m, ∑ k ∈ P q, sch.W k ω l := by
        have hu : S ∪ (A \ C) \ S = A \ C := Finset.union_sdiff_of_subset hSsub
        rw [← hu, Finset.sum_union Finset.disjoint_sdiff, ← hPunion, Finset.sum_biUnion]
        intro r₁ _ r₂ _ hne; exact hPdisj r₁ r₂ hne
      rw [h1, h2, h3, ← Finset.add_sum_erase Finset.univ (fun q => ∑ k ∈ P q, sch.W k ω l) (Finset.mem_univ j)]
      ring
    have hle := H2Cond_comp_pair_le sch.dist (sch.Sigma (A \ C)) obs subRest
    rw [show (fun ω => subRest (sch.Sigma (A \ C) ω, obs ω)) = Sigr j from hsubRest] at hle
    have hge := H2Cond_nonneg sch.dist (Sigr j) obs
    linarith
  -- Step 5: Eq. `sep-sec`: `H(U' | B) = L log2 q + H(U' | B, W_S, Sigr_all)`!
  -- Wait: let `CalC ω := (B ω, sch.WSet S ω, fun r : Fin m => Sigr r ω)`.
  -- We only need `H(U' | B) ≥ L log2 q + H(U' | CalC)` (actually equality holds since `Sigma (A \ C) ⊥ B` and `U'` determines `Sigma (A \ C)` given `B`, while `Sigma (A \ C)` is a function of `(W_S, Sigr_all)` and `I(U'; (W_S, Sigr_all) | B, Sigma (A \ C)) = 0` by security)!
  let CalC : sch.Omega → _ := fun ω => (B ω, sch.WSet S ω, fun r : Fin m => Sigr r ω)
  have hsep_sec : H2Cond sch.dist U' B = (sch.L : ℝ) * log2 sch.q + H2Cond sch.dist U' CalC := by
    -- `H(U' | B) = H(U', Sigma (A \ C) | B)` (by `hBU'_to_dec`)
    -- `= H(Sigma (A \ C) | B) + H(U' | Sigma (A \ C), B)`
    -- By security, `H(Sigma (A \ C) | B) = L log2 q` and `H(U' | Sigma (A \ C), B) = H(U' | CalC)`!
    have hSigB : H2Cond sch.dist (sch.Sigma (A \ C)) B = (sch.L : ℝ) * log2 sch.q := by
      -- Since `Sigma (A \ C) = Sigma S + ∑ r, Sigr r`, and `W_S ⊥ (Sigr_all, B) | D C` with `H(Sigma S | D C) = L log2 q`!
      have h1 := sch.HqCond_Sigma_D C (A \ C) (by rcases hSne with ⟨u, hu⟩; exact ⟨u, hSsub hu⟩) disjoint_sdiff_self_left
      unfold HqCond at h1
      have hAC_D : H2Cond sch.dist (sch.Sigma (A \ C)) (sch.D C) = (sch.L : ℝ) * log2 sch.q :=
        (div_eq_iff (ne_of_gt hqpos)).mp h1
      have hle1 : H2Cond sch.dist (sch.Sigma (A \ C)) B ≤ H2Cond sch.dist (sch.Sigma (A \ C)) (sch.D C) :=
        H2Cond_comp_right_le sch.dist _ B Prod.fst
      -- Lower bound: `H(Sigma (A \ C) | B) ≥ H(Sigma (A \ C) | B, Sigr_all) = H(Sigma S | B, Sigr_all) = H(Sigma S | D C) = L log2 q`!
      have hle2 : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (B ω, fun r => Sigr r ω)) ≤
          H2Cond sch.dist (sch.Sigma (A \ C)) B :=
        H2Cond_comp_right_le sch.dist _ _ Prod.fst
      have hshift : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (B ω, fun r => Sigr r ω)) =
          H2Cond sch.dist (sch.Sigma S) (fun ω => (B ω, fun r => Sigr r ω)) := by
        -- `Sigma (A \ C) = Sigma S + ∑ r, Sigr r`!
        have hsum_eq : ∀ ω l, sch.Sigma (A \ C) ω l = sch.Sigma S ω l + ∑ r : Fin m, Sigr r ω l := by
          intro ω l; dsimp [Sigr, SecAggScheme.Sigma]
          have hu : S ∪ (A \ C) \ S = A \ C := Finset.union_sdiff_of_subset hSsub
          rw [← hu, Finset.sum_union Finset.disjoint_sdiff, ← hPunion, Finset.sum_biUnion]
          intro r₁ _ r₂ _ hne; exact hPdisj r₁ r₂ hne
        have hc1 := H2Cond_pair_left sch.dist (sch.Sigma (A \ C)) (fun ω => (B ω, fun r => Sigr r ω)) (fun ω => (B ω, fun r => Sigr r ω))
        -- Direct via `H2Cond_pair_left`? Even cleaner: use `H2Cond` definition directly!
        unfold H2Cond
        have hH1 : H2 sch.dist (fun ω => (sch.Sigma (A \ C) ω, (B ω, fun r => Sigr r ω))) =
            H2 sch.dist (fun ω => (sch.Sigma S ω, (B ω, fun r => Sigr r ω))) := by
          let addS : (Fin sch.L → sch.F) ×
              ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
                (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
               (Fin m → Fin sch.L → sch.F)) →
              (Fin sch.L → sch.F) ×
              ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
                (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
               (Fin m → Fin sch.L → sch.F)) :=
            fun p => (fun l => p.1 l + ∑ r : Fin m, p.2.2 r l, p.2)
          let subS : (Fin sch.L → sch.F) ×
              ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
                (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
               (Fin m → Fin sch.L → sch.F)) →
              (Fin sch.L → sch.F) ×
              ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
                (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
               (Fin m → Fin sch.L → sch.F)) :=
            fun p => (fun l => p.1 l - ∑ r : Fin m, p.2.2 r l, p.2)
          apply le_antisymm
          · have hcomp : addS ∘ (fun ω => (sch.Sigma S ω, (B ω, fun r => Sigr r ω))) =
                fun ω => (sch.Sigma (A \ C) ω, (B ω, fun r => Sigr r ω)) := by
              funext ω; exact Prod.ext (funext fun l => (hsum_eq ω l).symm) rfl
            rw [← hcomp]; exact H2_comp_le sch.dist (fun ω => (sch.Sigma S ω, (B ω, fun r => Sigr r ω))) addS
          · have hcomp : subS ∘ (fun ω => (sch.Sigma (A \ C) ω, (B ω, fun r => Sigr r ω))) =
                fun ω => (sch.Sigma S ω, (B ω, fun r => Sigr r ω)) := by
              funext ω; exact Prod.ext (funext fun l => by dsimp [subS]; rw [hsum_eq ω l]; ring) rfl
            rw [← hcomp]; exact H2_comp_le sch.dist (fun ω => (sch.Sigma (A \ C) ω, (B ω, fun r => Sigr r ω))) subS
        linarith
      have hSigS_ind : H2Cond sch.dist (sch.Sigma S) (fun ω => (B ω, fun r => Sigr r ω)) = (sch.L : ℝ) * log2 sch.q := by
        have hS1 := sch.HqCond_Sigma_D C S hSne hSC
        unfold HqCond at hS1
        have hS_D : H2Cond sch.dist (sch.Sigma S) (sch.D C) = (sch.L : ℝ) * log2 sch.q :=
          (div_eq_iff (ne_of_gt hqpos)).mp hS1
        have hleS1 : H2Cond sch.dist (sch.Sigma S) (fun ω => (B ω, fun r => Sigr r ω)) ≤ H2Cond sch.dist (sch.Sigma S) (sch.D C) :=
          H2Cond_comp_right_le sch.dist (sch.Sigma S) (fun ω => (B ω, fun r => Sigr r ω)) (fun p => p.1.1)
        have hInd0 : I2Cond sch.dist (sch.Sigma S) (fun ω => (B ω, fun r => Sigr r ω)) (sch.D C) = 0 := by
          have hge := I2Cond_nonneg sch.dist (sch.Sigma S) (fun ω => (B ω, fun r => Sigr r ω)) (sch.D C)
          have ha : I2Cond sch.dist (sch.Sigma S) (fun ω => (B ω, fun r => Sigr r ω)) (sch.D C) ≤
              I2Cond sch.dist (sch.WSet S) (fun ω => (B ω, fun r => Sigr r ω)) (sch.D C) := by
            rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet S), I2Cond_eq_sub, I2Cond_eq_sub]
            have hle := H2Cond_comp_right_le sch.dist (fun ω => (B ω, fun r => Sigr r ω))
              (fun ω => (sch.WSet S ω, sch.D C ω)) (fun p => (fun l => ∑ k ∈ S.attach, p.1 k l, p.2))
            have hc : ((fun p => (fun l => ∑ k ∈ S.attach, p.1 k l, p.2)) ∘ fun ω => (sch.WSet S ω, sch.D C ω)) =
                fun ω => (sch.Sigma S ω, sch.D C ω) := by
              funext ω; exact Prod.ext (funext fun l => Finset.sum_attach S (fun k => sch.W k ω l)) rfl
            rw [hc] at hle; linarith
          have hb : I2Cond sch.dist (sch.WSet S) (fun ω => (B ω, fun r => Sigr r ω)) (sch.D C) ≤
              I2Cond sch.dist (sch.WSet S) (fun ω => fun r : Fin m => (Sigr r ω, (Br r ω, Zr r ω))) (sch.D C) := by
            rw [I2Cond_eq_sub, I2Cond_eq_sub]
            have hle := H2Cond_comp_right_le sch.dist (sch.WSet S)
              (fun ω => ((fun r : Fin m => (Sigr r ω, (Br r ω, Zr r ω))), sch.D C ω))
              (fun p => (((p.2, fun r => (p.1 r).2.1), fun r => (p.1 r).1), p.2))
            dsimp only [Function.comp_def] at hle
            linarith
          linarith
        rw [I2Cond_eq_sub] at hInd0
        have hdup := H2Cond_eq_of_bij sch.dist (sch.Sigma S) (fun ω => ((B ω, fun r => Sigr r ω), sch.D C ω))
          (fun ω => (B ω, fun r => Sigr r ω)) Prod.fst (fun p => (p, p.1.1)) rfl rfl
        linarith
      linarith
    -- Security gives `H(U' | Sigma (A \ C), B) = H(U' | CalC)`!
    have hU'_sec : H2Cond sch.dist U' (fun ω => (sch.Sigma (A \ C) ω, B ω)) = H2Cond sch.dist U' CalC := by
      have hsec := hvalid.2 A C hA hCT
      unfold IqCond at hsec
      have hsec2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
          (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
          (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 :=
        (div_eq_zero_iff.mp hsec).resolve_right (ne_of_gt hqpos)
      -- Since `(W_S, Sigr_all)` is a function of `W_{H_C}` and `(U', B)` is a function of `(XAll, Y_A^A, D C)`:
      have hI0 : I2Cond sch.dist (fun ω => (sch.WSet S ω, fun r : Fin m => Sigr r ω)) (fun ω => (U' ω, B ω))
          (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 := by
        have hge := I2Cond_nonneg sch.dist (fun ω => (sch.WSet S ω, fun r : Fin m => Sigr r ω)) (fun ω => (U' ω, B ω))
          (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω))
        have hSHC : S ⊆ Hypergraph.honestUsers C := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hSC hx⟩
        have hPHC : ∀ r, P r ⊆ Hypergraph.honestUsers C := fun r x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hPC r) hx⟩
        have ha : I2Cond sch.dist (fun ω => (sch.WSet S ω, fun r : Fin m => Sigr r ω)) (fun ω => (U' ω, B ω))
            (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
            I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (fun ω => (U' ω, B ω))
            (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
          rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet _), I2Cond_eq_sub, I2Cond_eq_sub]
          have hle := H2Cond_comp_right_le sch.dist (fun ω => (U' ω, B ω))
            (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, (sch.Sigma (A \ C) ω, sch.D C ω)))
            (fun p => ((fun k : ↥S => p.1 ⟨k.1, hSHC k.2⟩, fun r l => ∑ k ∈ (P r).attach, p.1 ⟨k.1, hPHC r k.2⟩ l), p.2))
          have hc : ((fun p => ((fun k : ↥S => p.1 ⟨k.1, hSHC k.2⟩, fun r l => ∑ k ∈ (P r).attach, p.1 ⟨k.1, hPHC r k.2⟩ l), p.2)) ∘
              fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, (sch.Sigma (A \ C) ω, sch.D C ω))) =
              fun ω => ((sch.WSet S ω, fun r => Sigr r ω), (sch.Sigma (A \ C) ω, sch.D C ω)) := by
            funext ω; refine Prod.ext (Prod.ext rfl (funext fun r => funext fun l => Finset.sum_attach (P r) (fun k => sch.W k ω l))) rfl
          rw [hc] at hle; linarith
        have hb : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (fun ω => (U' ω, B ω))
            (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
            I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
              (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
              (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
          rw [I2Cond_eq_sub, I2Cond_eq_sub]
          have hle := H2Cond_comp_right_le sch.dist (sch.WSet (Hypergraph.honestUsers C))
            (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω)))
            (fun p => (((fun k : ↥S => p.1.1 k.1, fun k : ↥S' => p.1.2 ⟨k.1, hS'subA k.2⟩),
                        (p.2.2, fun r => (fun k : ↥(P r) => p.1.1 k.1, fun k : ↥(P r) => p.1.2 ⟨k.1, hPsubA r k.2⟩))), p.2))
          have hc : ((fun p => (((fun k : ↥S => p.1.1 k.1, fun k : ↥S' => p.1.2 ⟨k.1, hS'subA k.2⟩),
                        (p.2.2, fun r => (fun k : ↥(P r) => p.1.1 k.1, fun k : ↥(P r) => p.1.2 ⟨k.1, hPsubA r k.2⟩))), p.2)) ∘
              fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω))) =
              fun ω => ((U' ω, B ω), (sch.Sigma (A \ C) ω, sch.D C ω)) := rfl
          rw [hc] at hle; linarith
        linarith
      -- Chain rule on `hI0`: `I((W_S, Sigr_all); U' | B, Sigma (A \ C), D C) = 0`!
      rw [I2Cond_comm] at hI0
      have hnn1 := I2Cond_nonneg sch.dist U' (fun ω => (sch.WSet S ω, fun r : Fin m => Sigr r ω)) (fun ω => (B ω, (sch.Sigma (A \ C) ω, sch.D C ω)))
      have hnn2 := I2Cond_nonneg sch.dist B (fun ω => (sch.WSet S ω, fun r : Fin m => Sigr r ω)) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω))
      rw [I2Cond_eq_sub] at hI0 hnn1 hnn2
      have hc1 := H2Cond_pair_left sch.dist U' B (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω))
      have hc2 := H2Cond_pair_left sch.dist U' B (fun ω => ((sch.WSet S ω, fun r : Fin m => Sigr r ω), (sch.Sigma (A \ C) ω, sch.D C ω)))
      have hrb := H2Cond_reord_3b sch.dist U' B (fun ω => (sch.WSet S ω, fun r : Fin m => Sigr r ω)) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω))
      have he1 := H2Cond_eq_of_bij sch.dist U' (fun ω => (B ω, (sch.Sigma (A \ C) ω, sch.D C ω)))
        (fun ω => (sch.Sigma (A \ C) ω, B ω)) (fun p => (p.2.1, p.1)) (fun p => (p.2, (p.1, p.2.1))) rfl rfl
      have he2 : H2Cond sch.dist U' (fun ω => ((sch.WSet S ω, fun r : Fin m => Sigr r ω), (B ω, (sch.Sigma (A \ C) ω, sch.D C ω)))) =
          H2Cond sch.dist U' CalC := by
        have hsum_eq : ∀ ω l, sch.Sigma (A \ C) ω l = (∑ k ∈ S.attach, sch.WSet S ω k l) + ∑ r : Fin m, Sigr r ω l := by
          intro ω l; dsimp [Sigr, SecAggScheme.Sigma, SecAggScheme.WSet]
          rw [Finset.sum_attach S (fun k => sch.W k ω l)]
          have hu : S ∪ (A \ C) \ S = A \ C := Finset.union_sdiff_of_subset hSsub
          rw [← hu, Finset.sum_union Finset.disjoint_sdiff, ← hPunion, Finset.sum_biUnion]
          intro r₁ _ r₂ _ hne; exact hPdisj r₁ r₂ hne
        exact H2Cond_eq_of_bij sch.dist U' _ CalC
          (fun p => (p.2.1, p.1.1, p.1.2))
          (fun p => ((p.2.1, p.2.2), (p.1, (fun l => (∑ k ∈ S.attach, p.2.1 k l) + ∑ r : Fin m, p.2.2 r l, p.1.1))))
          rfl (by funext ω; refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun l => (hsum_eq ω l).symm) rfl)))
      linarith
    have hc1 := H2Cond_pair_left sch.dist (sch.Sigma (A \ C)) U' B
    have hc2 := H2Cond_pair_left sch.dist U' (sch.Sigma (A \ C)) B
    have hsw : H2Cond sch.dist (fun ω => (sch.Sigma (A \ C) ω, U' ω)) B = H2Cond sch.dist (fun ω => (U' ω, sch.Sigma (A \ C) ω)) B :=
      H2Cond_left_eq_of_bij sch.dist _ _ B Prod.swap Prod.swap rfl rfl
    have hbu_swap := H2Cond_eq_of_bij sch.dist (sch.Sigma (A \ C)) (fun ω => (U' ω, B ω)) (fun ω => (B ω, U' ω)) Prod.swap Prod.swap rfl rfl
    linarith
  -- Step 6: Eq. `sep-comp` for each `r : Fin m`!
  -- Let `Znot r ω := restrictTuple Zr (Finset.univ.erase r) ω` (bijective with `Z_{Esc \ Et r}`!).
  let Znot : ∀ r : Fin m, sch.Omega → _ := fun r ω => restrictTuple Zr (Finset.univ.erase r) ω
  have hsep_comp : ∀ r : Fin m,
      H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, Znot r ω)) =
        ((S.card + 1 : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) +
        H2Cond sch.dist U' (fun ω => (CalC ω, Znot r ω)) -
        H2Cond sch.dist U' (fun ω => (B ω, Znot r ω)) := by
    intro r
    -- (a) `H(W_S, Sigr r | B, Znot r) = (s + 1) L log2 q` (from `hcomp_ind` + `hWS_Sigr_B`)!
    have hWSr_BZ : H2Cond sch.dist (fun ω => (sch.WSet S ω, Sigr r ω)) (fun ω => (B ω, Znot r ω)) =
        ((S.card + 1 : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
      -- Since `W_S ⊥ (Sigr_all, B, Z_all) | D C` and `(Sigr r, Br r) ⊥ (B_{\ r}, Znot r) | D C`!
      have hSr_BZ : H2Cond sch.dist (Sigr r) (fun ω => (B ω, Znot r ω)) = (sch.L : ℝ) * log2 sch.q := by
        have hind := hcomp_ind r (Finset.univ.erase r) (Finset.notMem_erase _ _)
        have hsub : I2Cond sch.dist (fun ω => (Sigr r ω, Br r ω))
            (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C) = 0 := by
          have hge := I2Cond_nonneg sch.dist (fun ω => (Sigr r ω, Br r ω))
            (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C)
          have ha : I2Cond sch.dist (fun ω => (Sigr r ω, Br r ω))
              (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C) ≤
              I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
                (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C) := by
            rw [I2Cond_comm, I2Cond_comm sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω))), I2Cond_eq_sub, I2Cond_eq_sub]
            have hle := H2Cond_comp_right_le sch.dist
              (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω)
              (fun ω => ((Sigr r ω, (Br r ω, Zr r ω)), sch.D C ω))
              (fun p => ((p.1.1, p.1.2.1), p.2))
            dsimp only [Function.comp_def] at hle
            linarith
          have hb : I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C) ≤
              I2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
                (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω)) (sch.D C) := by
            rw [I2Cond_eq_sub, I2Cond_eq_sub]
            have hle := H2Cond_comp_right_le sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), sch.D C ω))
              (fun p => (fun j => (p.1.2 j).2, p.2))
            change H2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), sch.D C ω)) ≤
              H2Cond sch.dist (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
                (fun ω => (restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω, sch.D C ω)) at hle
            linarith
          have hge := I2Cond_nonneg sch.dist (fun ω => (Sigr r ω, Br r ω))
            (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C)
          linarith
        have hnn1 := I2Cond_nonneg sch.dist (Sigr r) (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (fun ω => (Br r ω, sch.D C ω))
        have hnn2 := I2Cond_nonneg sch.dist (Br r) (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C)
        rw [I2Cond_eq_sub] at hsub hnn1 hnn2
        have hc1 := H2Cond_pair_left sch.dist (Sigr r) (Br r) (sch.D C)
        have hc2 := H2Cond_pair_left sch.dist (Sigr r) (Br r) (fun ω => (restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω, sch.D C ω))
        have hrb := H2Cond_reord_3b sch.dist (Sigr r) (Br r) (fun ω => restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω) (sch.D C)
        have hBZ_eq : H2Cond sch.dist (Sigr r) (fun ω => (B ω, Znot r ω)) =
            H2Cond sch.dist (Sigr r) (fun ω => (restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω, (Br r ω, sch.D C ω))) :=
          H2Cond_eq_of_bij sch.dist (Sigr r) (fun ω => (B ω, Znot r ω))
            (fun ω => (restrictTuple (fun j ω => (Br j ω, Zr j ω)) (Finset.univ.erase r) ω, (Br r ω, sch.D C ω)))
            (fun p => (fun j => (p.1.2 j.1, p.2 j), (p.1.2 r, p.1.1)))
            (fun p => ((p.2.2, fun j => if h : j = r then h ▸ p.2.1 else (p.1 ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩).1),
                       fun j => (p.1 j).2))
            rfl (by
              funext ω; refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) (funext fun j => rfl)
              dsimp only [Function.comp_apply, B, Br, Znot, restrictTuple]
              split_ifs with h
              · subst h; rfl
              · rfl)
        have hSr_le : H2Cond sch.dist (Sigr r) (fun ω => (B ω, Znot r ω)) ≤ H2Cond sch.dist (Sigr r) (fun ω => (Br r ω, sch.D C ω)) :=
          H2Cond_comp_right_le sch.dist (Sigr r) (fun ω => (B ω, Znot r ω)) (fun p => (p.1.2 r, p.1.1))
        linarith [hSigr_B r]
      have hWS_SBZ : H2Cond sch.dist (sch.WSet S) (fun ω => (Sigr r ω, (B ω, Znot r ω))) = (S.card : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
        have hle1 : H2Cond sch.dist (sch.WSet S) (fun ω => (Sigr r ω, (B ω, Znot r ω))) ≤ H2Cond sch.dist (sch.WSet S) (sch.D C) := by
          have h := H2Cond_comp_right_le sch.dist (sch.WSet S) (fun ω => (Sigr r ω, (B ω, Znot r ω))) (fun p => p.2.1.1)
          exact h
        have hle2 : H2Cond sch.dist (sch.WSet S) (fun ω => ((fun j : Fin m => (Sigr j ω, (Br j ω, Zr j ω))), sch.D C ω)) ≤
            H2Cond sch.dist (sch.WSet S) (fun ω => (Sigr r ω, (B ω, Znot r ω))) := by
          let proj : ((∀ j : Fin m, (Fin sch.L → sch.F) ×
              (((∀ k : ↥(P j), sch.XType k.1) × (∀ k : ↥(P j), sch.YType A hA k.1)) ×
               (∀ e : ↥(Et j), sch.KeyType e.1))) ×
              ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1))) →
              ((Fin sch.L → sch.F) ×
               ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
                 (∀ j : Fin m, (∀ k : ↥(P j), sch.XType k.1) × (∀ k : ↥(P j), sch.YType A hA k.1))) ×
                (∀ j : ↥(Finset.univ.erase r), ∀ e : ↥(Et j.1), sch.KeyType e.1))) :=
            fun p => ((p.1 r).1, ((p.2, fun j => (p.1 j).2.1), fun j => (p.1 j.1).2.2))
          have hcomp : proj ∘ (fun ω => ((fun j : Fin m => (Sigr j ω, (Br j ω, Zr j ω))), sch.D C ω)) =
              fun ω => (Sigr r ω, (B ω, Znot r ω)) := rfl
          rw [← hcomp]
          exact H2Cond_comp_right_le sch.dist (sch.WSet S) (fun ω => ((fun j : Fin m => (Sigr j ω, (Br j ω, Zr j ω))), sch.D C ω)) proj
        rw [I2Cond_eq_sub] at hWS_ind_all
        linarith [hWS_D]
      have hc := H2Cond_pair_left sch.dist (sch.WSet S) (Sigr r) (fun ω => (B ω, Znot r ω))
      push_cast; linarith
    -- (b) `H(Sigr r | B, U', W_S, Znot r) = 0` AND `H(Sigr_all | B, W_S, Sigr r, Znot r) = 0`!
    have hSigr_det_all : ∀ j : Fin m, j ≠ r →
        H2Cond sch.dist (Sigr j) (fun ω => (B ω, Znot r ω)) = 0 := by
      intro j hjne
      have hge := H2Cond_nonneg sch.dist (Sigr j) (fun ω => (B ω, Znot r ω))
      have hle := H2Cond_comp_right_le sch.dist (Sigr j) (fun ω => (B ω, Znot r ω))
        (fun p => (p.1.2 j, p.1.1, p.2 ⟨j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩⟩))
      dsimp only [Function.comp_def, B, Znot, restrictTuple] at hle
      linarith [hcomp_det j]
    have hSigr_all_det : H2Cond sch.dist (fun ω => fun j : Fin m => Sigr j ω)
        (fun ω => ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω))) = 0 := by
      -- Prove `H(fun j => Sigr j | B, Sigr r, Znot r) = 0` by induction on a finset `s : Finset (Fin m)`!
      let cond (ω : sch.Omega) := ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω))
      have hgen : ∀ (s : Finset (Fin m)), H2Cond sch.dist (restrictTuple Sigr s) cond = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have hge := H2Cond_nonneg sch.dist (restrictTuple Sigr ∅) cond
          have hle1 := H2Cond_le sch.dist (restrictTuple Sigr ∅) cond
          have hle2 := H2_le_log2_card sch.dist (restrictTuple Sigr ∅)
          have hcard1 : Fintype.card (∀ _ : ↥(∅ : Finset (Fin m)), Fin sch.L → sch.F) = 1 := Fintype.card_unique
          rw [hcard1] at hle2; simp [log2] at hle2; linarith
        | @insert j s hj ih =>
          have hbij : H2Cond sch.dist (restrictTuple Sigr (insert j s)) cond =
              H2Cond sch.dist (fun ω => (Sigr j ω, restrictTuple Sigr s ω)) cond :=
            H2Cond_left_eq_of_bij sch.dist _ _ cond
              (fun p => (p ⟨j, Finset.mem_insert_self _ _⟩, fun x => p ⟨x.1, Finset.mem_insert_of_mem x.2⟩))
              (fun p x => if h : x.1 = j then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)
              rfl (by
                funext ω x; rcases x with ⟨x, hx⟩; dsimp only [Function.comp_apply, restrictTuple]
                split_ifs with h
                · subst h; rfl
                · rfl)
          have hc := H2Cond_pair_left sch.dist (Sigr j) (restrictTuple Sigr s) cond
          have hge := H2Cond_nonneg sch.dist (Sigr j) (fun ω => (restrictTuple Sigr s ω, cond ω))
          have hle1 : H2Cond sch.dist (Sigr j) (fun ω => (restrictTuple Sigr s ω, cond ω)) ≤ H2Cond sch.dist (Sigr j) cond :=
            H2Cond_comp_right_le sch.dist (Sigr j) _ Prod.snd
          have hSj0 : H2Cond sch.dist (Sigr j) cond = 0 := by
            by_cases hjr : j = r
            · subst hjr
              have hge0 := H2Cond_nonneg sch.dist (Sigr j) cond
              have hle0 := H2Cond_comp_right_le sch.dist (Sigr j) cond (fun p => p.1.2)
              dsimp only [Function.comp_def] at hle0
              have hself : H2Cond sch.dist (Sigr j) (Sigr j) = 0 := by
                unfold H2Cond
                have h1 : H2 sch.dist (fun ω => (Sigr j ω, Sigr j ω)) = H2 sch.dist (Sigr j) :=
                  le_antisymm (H2_comp_le sch.dist (Sigr j) (fun p => (p, p))) (H2_comp_le sch.dist (fun ω => (Sigr j ω, Sigr j ω)) Prod.fst)
                linarith
              linarith
            · have hge0 := H2Cond_nonneg sch.dist (Sigr j) cond
              have hle0 := H2Cond_comp_right_le sch.dist (Sigr j) cond Prod.snd
              dsimp only [Function.comp_def] at hle0
              linarith [hSigr_det_all j hjr]
          linarith
      have heq := H2Cond_left_eq_of_bij sch.dist (fun ω j => Sigr j ω) (restrictTuple Sigr Finset.univ) cond
        (fun f j => f j.1) (fun f j => f ⟨j, Finset.mem_univ _⟩) rfl rfl
      rw [heq]; exact hgen Finset.univ
    -- Also `H(Sigr r | B, U', W_S, Znot r) = 0` (since `U'` + `B` give `Sigma (A \ C)` and `Znot r` + `B` give `Sigr j` for `j ≠ r`)!
    have hSigr_det_U' : H2Cond sch.dist (Sigr r) (fun ω => (sch.WSet S ω, (B ω, U' ω, Znot r ω))) = 0 := by
      let obs (ω : sch.Omega) := (sch.WSet S ω, (B ω, U' ω, Znot r ω))
      have hAC0 : H2Cond sch.dist (sch.Sigma (A \ C)) obs = 0 := by
        have hge := H2Cond_nonneg sch.dist (sch.Sigma (A \ C)) obs
        have hle := H2Cond_comp_right_le sch.dist (sch.Sigma (A \ C)) obs (fun p => (p.2.1, p.2.2.1))
        dsimp only [Function.comp_def] at hle
        linarith
      have hRest0 : H2Cond sch.dist (restrictTuple Sigr (Finset.univ.erase r)) obs = 0 := by
        have hgen : ∀ (s : Finset (Fin m)), s ⊆ Finset.univ.erase r → H2Cond sch.dist (restrictTuple Sigr s) obs = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _
            have hge := H2Cond_nonneg sch.dist (restrictTuple Sigr ∅) obs
            have hle1 := H2Cond_le sch.dist (restrictTuple Sigr ∅) obs
            have hle2 := H2_le_log2_card sch.dist (restrictTuple Sigr ∅)
            have hcard1 : Fintype.card (∀ _ : ↥(∅ : Finset (Fin m)), Fin sch.L → sch.F) = 1 := Fintype.card_unique
            rw [hcard1] at hle2; simp [log2] at hle2; linarith
          | @insert j s hj ih =>
            intro hsub
            have hjne : j ≠ r := (Finset.mem_erase.mp (hsub (Finset.mem_insert_self _ _))).1
            have hih := ih ((Finset.subset_insert _ _).trans hsub)
            have hbij : H2Cond sch.dist (restrictTuple Sigr (insert j s)) obs =
                H2Cond sch.dist (fun ω => (Sigr j ω, restrictTuple Sigr s ω)) obs :=
              H2Cond_left_eq_of_bij sch.dist _ _ obs
                (fun p => (p ⟨j, Finset.mem_insert_self _ _⟩, fun x => p ⟨x.1, Finset.mem_insert_of_mem x.2⟩))
                (fun p x => if h : x.1 = j then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)
                rfl (by
                funext ω x; rcases x with ⟨x, hx⟩; dsimp only [Function.comp_apply, restrictTuple]
                split_ifs with h
                · subst h; rfl
                · rfl)
            have hc := H2Cond_pair_left sch.dist (Sigr j) (restrictTuple Sigr s) obs
            have hge := H2Cond_nonneg sch.dist (Sigr j) (fun ω => (restrictTuple Sigr s ω, obs ω))
            have hle1 := H2Cond_comp_right_le sch.dist (Sigr j) (fun ω => (restrictTuple Sigr s ω, obs ω)) Prod.snd
            have hle2 := H2Cond_comp_right_le sch.dist (Sigr j) obs (fun p => (p.2.1, p.2.2.2))
            dsimp only [Function.comp_def] at hle1 hle2
            linarith [hSigr_det_all j hjne]
        exact hgen _ Finset.Subset.rfl
      -- `Sigr r = Sigma (A \ C) - Sigma S - ∑_{j ≠ r} Sigr j`!
      let subF : ((Fin sch.L → sch.F) × (∀ _ : ↥(Finset.univ.erase r), Fin sch.L → sch.F)) ×
          ((∀ _ : ↥S, Fin sch.L → sch.F) ×
           ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
             (∀ q : Fin m, (∀ k : ↥(P q), sch.XType k.1) × (∀ k : ↥(P q), sch.YType A hA k.1))) ×
            (((∀ k : ↥S, sch.XType k.1) × (∀ k : ↥S', sch.YType A hA k.1)) ×
             (∀ j : ↥(Finset.univ.erase r), ∀ e : ↥(Et j.1), sch.KeyType e.1)))) → (Fin sch.L → sch.F) :=
        fun p l => p.1.1 l - (∑ k ∈ S.attach, p.2.1 k l) - ∑ j : ↥(Finset.univ.erase r), p.1.2 j l
      have hcomp : subF ∘ (fun ω => ((sch.Sigma (A \ C) ω, restrictTuple Sigr (Finset.univ.erase r) ω), obs ω)) = Sigr r := by
        funext ω l; dsimp only [Function.comp_apply, subF, obs, restrictTuple, Sigr, SecAggScheme.Sigma, SecAggScheme.WSet]
        rw [Finset.sum_attach S (fun k => sch.W k ω l)]
        have hu : S ∪ (A \ C) \ S = A \ C := Finset.union_sdiff_of_subset hSsub
        have hsum_all : (∑ k ∈ A \ C, sch.W k ω l) = (∑ k ∈ S, sch.W k ω l) + ∑ q : Fin m, ∑ k ∈ P q, sch.W k ω l := by
          rw [← hu, Finset.sum_union Finset.disjoint_sdiff, ← hPunion, Finset.sum_biUnion]
          intro r₁ _ r₂ _ hne; exact hPdisj r₁ r₂ hne
        have hcoe : (∑ j : ↥(Finset.univ.erase r), ∑ k ∈ P j.1, sch.W k ω l) =
            ∑ j ∈ Finset.univ.erase r, ∑ k ∈ P j, sch.W k ω l :=
          Finset.sum_coe_sort (Finset.univ.erase r) (fun j => ∑ k ∈ P j, sch.W k ω l)
        rw [hsum_all, hcoe, ← Finset.add_sum_erase Finset.univ (fun q => ∑ k ∈ P q, sch.W k ω l) (Finset.mem_univ r)]
        ring
      have hle := H2Cond_comp_pair_le sch.dist (fun ω => (sch.Sigma (A \ C) ω, restrictTuple Sigr (Finset.univ.erase r) ω)) obs subF
      rw [show (fun ω => subF ((sch.Sigma (A \ C) ω, restrictTuple Sigr (Finset.univ.erase r) ω), obs ω)) = Sigr r from hcomp] at hle
      have hpair : H2Cond sch.dist (fun ω => (sch.Sigma (A \ C) ω, restrictTuple Sigr (Finset.univ.erase r) ω)) obs = 0 := by
        have hc2 := H2Cond_pair_left sch.dist (sch.Sigma (A \ C)) (restrictTuple Sigr (Finset.univ.erase r)) obs
        have hge2 := H2Cond_nonneg sch.dist (sch.Sigma (A \ C)) (fun ω => (restrictTuple Sigr (Finset.univ.erase r) ω, obs ω))
        have hle2 := H2Cond_comp_right_le sch.dist (sch.Sigma (A \ C)) (fun ω => (restrictTuple Sigr (Finset.univ.erase r) ω, obs ω)) Prod.snd
        dsimp only [Function.comp_def] at hle2
        linarith
      have hge := H2Cond_nonneg sch.dist (Sigr r) obs
      linarith
    -- (c) Chain rule on `(U', (W_S, Sigr r)) | (B, Znot r)`:
    have hc1 := H2Cond_pair_left sch.dist (fun ω => (sch.WSet S ω, Sigr r ω)) U' (fun ω => (B ω, Znot r ω))
    have hc2 := H2Cond_pair_left sch.dist U' (fun ω => (sch.WSet S ω, Sigr r ω)) (fun ω => (B ω, Znot r ω))
    have hsw : H2Cond sch.dist (fun ω => ((sch.WSet S ω, Sigr r ω), U' ω)) (fun ω => (B ω, Znot r ω)) =
        H2Cond sch.dist (fun ω => (U' ω, (sch.WSet S ω, Sigr r ω))) (fun ω => (B ω, Znot r ω)) :=
      H2Cond_left_eq_of_bij sch.dist _ _ _ Prod.swap Prod.swap rfl rfl
    -- `H(W_S, Sigr r | U', B, Znot r) = H(W_S | B, U', Znot r)` (by `hSigr_det_U'`)!
    have hWS_eq : H2Cond sch.dist (fun ω => (sch.WSet S ω, Sigr r ω)) (fun ω => (U' ω, (B ω, Znot r ω))) =
        H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, Znot r ω)) := by
      have hc := H2Cond_pair_left sch.dist (Sigr r) (sch.WSet S) (fun ω => (B ω, U' ω, Znot r ω))
      have hsw2 := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.WSet S ω, Sigr r ω)) (fun ω => (Sigr r ω, sch.WSet S ω))
        (fun ω => (B ω, U' ω, Znot r ω)) Prod.swap Prod.swap rfl rfl
      have hre := H2Cond_eq_of_bij sch.dist (fun ω => (sch.WSet S ω, Sigr r ω))
        (fun ω => (U' ω, (B ω, Znot r ω))) (fun ω => (B ω, U' ω, Znot r ω))
        (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, (p.1, p.2.2))) rfl rfl
      linarith
    -- `H(U' | (W_S, Sigr r), (B, Znot r)) = H(U' | CalC, Znot r)` (by `hSigr_all_det`)!
    have hU'_eq : H2Cond sch.dist U' (fun ω => ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω))) =
        H2Cond sch.dist U' (fun ω => (CalC ω, Znot r ω)) := by
      have hle1 : H2Cond sch.dist U' (fun ω => (CalC ω, Znot r ω)) ≤
          H2Cond sch.dist U' (fun ω => ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω))) := by
        have h := H2Cond_comp_right_le sch.dist U' (fun ω => (CalC ω, Znot r ω))
          (fun p => ((p.1.2.1, p.1.2.2 r), (p.1.1, p.2)))
        exact h
      have hcond_eq := H2Cond_eq_of_bij sch.dist U' (fun ω => (CalC ω, Znot r ω))
        (fun ω => ((fun j : Fin m => Sigr j ω), ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω))))
        (fun p => (p.1.2.2, ((p.1.2.1, p.1.2.2 r), (p.1.1, p.2))))
        (fun p => ((p.2.2.1, p.2.1.1, p.1), p.2.2.2)) rfl rfl
      have hcA := H2Cond_pair_left sch.dist U' (fun ω => fun j : Fin m => Sigr j ω) (fun ω => ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω)))
      have hleA : H2Cond sch.dist U' (fun ω => ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω))) ≤
          H2Cond sch.dist (fun ω => (U' ω, fun j : Fin m => Sigr j ω)) (fun ω => ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω))) :=
        H2Cond_comp_left_le sch.dist (fun ω => (U' ω, fun j : Fin m => Sigr j ω)) Prod.fst (fun ω => ((sch.WSet S ω, Sigr r ω), (B ω, Znot r ω)))
      linarith [hSigr_all_det]
    linarith
  -- Step 7: Apply `H2Cond_le_sum_drop_one` to `U'` conditioned on `CalC` with `Zr : ∀ r : Fin m, sch.Omega → _`!
  have hsum_U' : H2Cond sch.dist U' CalC ≤ ∑ r : Fin m, H2Cond sch.dist U' (fun ω => (CalC ω, Znot r ω)) := by
    apply H2Cond_le_sum_drop_one sch.dist U' CalC Zr
    · -- `H(U' | CalC, fun r => Zr r) = 0` because `(D C, W_S, Z_{Esc})` determines `(X_S, Y_{S'}^A)`!
      let toU' : (((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ r : Fin m, (∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
          ((∀ _ : ↥S, Fin sch.L → sch.F) × (Fin m → Fin sch.L → sch.F))) ×
          (∀ r : Fin m, ∀ e : ↥(Et r), sch.KeyType e.1)) →
          ((∀ k : ↥S, sch.XType k.1) × (∀ k : ↥S', sch.YType A hA k.1)) := fun p =>
        let dC := p.1.1.1
        let wS := p.1.2.1
        let zAll := p.2
        let getZall (k : Fin K) (hkS : k ∈ S) (e : {e : ↥H.edges // k ∈ e.1}) : sch.KeyType e.1 :=
          if hdC : Disjoint e.1.1 C then
            have heEsc : e.1 ∈ Esc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, Finset.not_disjoint_iff.mpr ⟨k, e.2, hkS⟩⟩
            have hex : ∃ r : Fin m, e.1 ∈ Et r := by
              have := hEt_union ▸ heEsc; rcases Finset.mem_biUnion.mp this with ⟨r, _, hr⟩; exact ⟨r, hr⟩
            zAll (Classical.choose hex) ⟨e.1, Classical.choose_spec hex⟩
          else dC.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, hdC⟩⟩
        (fun k : ↥S => sch.enc1 k.1 (wS k) (getZall k.1 k.2),
         fun k : ↥S' => sch.enc2 A hA k.1 (hS'subA k.2) (wS ⟨k.1, hS'sub k.2⟩) (getZall k.1 (hS'sub k.2)))
      have htoU' : toU' ∘ (fun ω => (CalC ω, fun r => Zr r ω)) = U' := by
        funext ω; refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · dsimp only [Function.comp_apply, toU', U', SecAggScheme.XSet, SecAggScheme.X]
          congr 1; funext e
          change (if hdC : Disjoint e.1.1 C then sch.Z e.1 ω else sch.Z e.1 ω) = sch.Z e.1 ω
          split_ifs <;> rfl
        · dsimp only [Function.comp_apply, toU', U', SecAggScheme.YSet, SecAggScheme.Y]
          congr 1; funext e
          change (if hdC : Disjoint e.1.1 C then sch.Z e.1 ω else sch.Z e.1 ω) = sch.Z e.1 ω
          split_ifs <;> rfl
      have hge := H2Cond_nonneg sch.dist U' (fun ω => (CalC ω, fun r => Zr r ω))
      have hle := H2Cond_comp_right_le sch.dist U' (fun ω => (CalC ω, fun r => Zr r ω)) toU'
      rw [htoU'] at hle
      have hself : H2Cond sch.dist U' U' = 0 := by
        unfold H2Cond
        have h1 : H2 sch.dist (fun ω => (U' ω, U' ω)) = H2 sch.dist U' :=
          le_antisymm (H2_comp_le sch.dist U' (fun p => (p, p))) (H2_comp_le sch.dist (fun ω => (U' ω, U' ω)) Prod.fst)
        linarith
      linarith
    · -- `I(Zr r; restrictTuple Zr Tset | CalC) = 0` for `r ∉ Tset`!
      intro r Tset hrT
      -- From `hcomp_ind r (univ.erase r)` and `hWS_ind_all`:
      -- `(Sigr r, Br r, Zr r) ⊥ (W_S, {(Sigr j, Br j, Zr j)}_{j ≠ r}) | D C`!
      have hind := hcomp_ind r (Finset.univ.erase r) (Finset.notMem_erase _ _)
      have hTsub : Tset ⊆ Finset.univ.erase r := fun j hj => Finset.mem_erase.mpr ⟨fun h => hrT (h ▸ hj), Finset.mem_univ _⟩
      -- By chain rule on `hind`, `I(Zr r; (W_S, {(Sigr j, Br j, Zr j)}_{j ≠ r}) | (Sigr r, Br r), D C) = 0`!
      have hge := I2Cond_nonneg sch.dist (Zr r) (restrictTuple Zr Tset) CalC
      have h1 : I2Cond sch.dist (Zr r) (restrictTuple Zr Tset) CalC ≤ 0 := by
        -- Actually `CalC` determines `((Sigr r, Br r), D C)` and `(CalC, restrictTuple Zr Tset)` is a function of
        -- `((W_S, {(Sigr j, Br j, Zr j)}_{j ≠ r}), ((Sigr r, Br r), D C))`!
        -- Better: prove `I(Zr r; (W_S, {(Sigr j, Br j, Zr j)}_{j ≠ r}) | (Sigr r, Br r), D C) = 0` directly from `hind`!
        have hstep0 : I2Cond sch.dist (Zr r)
            (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω))
            (fun ω => ((Sigr r ω, Br r ω), sch.D C ω)) = 0 := by
          have hnn1 := I2Cond_nonneg sch.dist (Zr r) (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω))
            (fun ω => ((Sigr r ω, Br r ω), sch.D C ω))
          have hnn2 := I2Cond_nonneg sch.dist (fun ω => (Sigr r ω, Br r ω))
            (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω)) (sch.D C)
          have hre0 : I2Cond sch.dist (fun ω => (Zr r ω, (Sigr r ω, Br r ω)))
              (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω)) (sch.D C) = 0 := by
            rw [I2Cond_eq_sub] at hind ⊢
            have he1 := H2Cond_left_eq_of_bij sch.dist (fun ω => (Zr r ω, (Sigr r ω, Br r ω))) (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (sch.D C) (fun p => (p.2.1, (p.2.2, p.1))) (fun p => (p.2.2, (p.1, p.2.1))) rfl rfl
            have he2 := H2Cond_left_eq_of_bij sch.dist (fun ω => (Zr r ω, (Sigr r ω, Br r ω))) (fun ω => (Sigr r ω, (Br r ω, Zr r ω)))
              (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), sch.D C ω))
              (fun p => (p.2.1, (p.2.2, p.1))) (fun p => (p.2.2, (p.1, p.2.1))) rfl rfl
            linarith
          rw [I2Cond_eq_sub] at hre0 hnn1 hnn2 ⊢
          have hc1 := H2Cond_pair_left sch.dist (Zr r) (fun ω => (Sigr r ω, Br r ω)) (sch.D C)
          have hc2 := H2Cond_pair_left sch.dist (Zr r) (fun ω => (Sigr r ω, Br r ω))
            (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), sch.D C ω))
          have hrb := H2Cond_reord_3b sch.dist (Zr r) (fun ω => (Sigr r ω, Br r ω))
            (fun ω => (sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω)) (sch.D C)
          linarith
        rw [I2Cond_eq_sub] at hstep0 ⊢
        -- `H(Zr r | CalC) ≤ H(Zr r | (Sigr r, Br r), D C)` and `H(Zr r | restrictTuple Zr Tset, CalC) ≥ H(Zr r | full)`!
        have hleA : H2Cond sch.dist (Zr r) CalC ≤ H2Cond sch.dist (Zr r) (fun ω => ((Sigr r ω, Br r ω), sch.D C ω)) := by
          have h := H2Cond_comp_right_le sch.dist (Zr r) CalC (fun p => ((p.2.2 r, p.1.2 r), p.1.1))
          exact h
        have hleB : H2Cond sch.dist (Zr r) (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), ((Sigr r ω, Br r ω), sch.D C ω))) ≤
            H2Cond sch.dist (Zr r) (fun ω => (restrictTuple Zr Tset ω, CalC ω)) := by
          let projB : (((∀ _ : ↥S, Fin sch.L → sch.F) ×
              (∀ j : ↥(Finset.univ.erase r), (Fin sch.L → sch.F) ×
                (((∀ k : ↥(P j.1), sch.XType k.1) × (∀ k : ↥(P j.1), sch.YType A hA k.1)) ×
                 (∀ e : ↥(Et j.1), sch.KeyType e.1)))) ×
              (((Fin sch.L → sch.F) × ((∀ k : ↥(P r), sch.XType k.1) × (∀ k : ↥(P r), sch.YType A hA k.1))) ×
               ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) →
              ((∀ j : ↥Tset, ∀ e : ↥(Et j.1), sch.KeyType e.1) ×
               ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
                 (∀ j : Fin m, (∀ k : ↥(P j), sch.XType k.1) × (∀ k : ↥(P j), sch.YType A hA k.1))) ×
                ((∀ _ : ↥S, Fin sch.L → sch.F) × (Fin m → Fin sch.L → sch.F)))) :=
            fun p => (fun j => (p.1.2 ⟨j.1, hTsub j.2⟩).2.2,
                       ((p.2.2, fun j => if h : j = r then h ▸ p.2.1.2 else (p.1.2 ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩).2.1),
                        p.1.1,
                        fun j => if h : j = r then p.2.1.1 else (p.1.2 ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩).1))
          have hcB : projB ∘
              (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), ((Sigr r ω, Br r ω), sch.D C ω))) =
              fun ω => (restrictTuple Zr Tset ω, CalC ω) := by
            funext ω; refine Prod.ext (funext fun j => rfl) (Prod.ext (Prod.ext rfl (funext fun j => ?_)) (Prod.ext rfl (funext fun j => ?_)))
            · dsimp only [Function.comp_apply, projB, CalC, B, Br, restrictTuple]
              split_ifs with h
              · subst h; rfl
              · rfl
            · dsimp only [Function.comp_apply, projB, CalC, restrictTuple]
              split_ifs with h
              · subst h; rfl
              · rfl
          rw [← hcB]
          exact H2Cond_comp_right_le sch.dist (Zr r)
            (fun ω => ((sch.WSet S ω, restrictTuple (fun j ω => (Sigr j ω, (Br j ω, Zr j ω))) (Finset.univ.erase r) ω), ((Sigr r ω, Br r ω), sch.D C ω))) projB
        linarith
      linarith
  -- Step 8: Sum `hsep_comp` over `r : Fin m`, use `H(U' | B, Znot r) ≤ H(U' | B)`, `hsum_U'`, and `hsep_sec`!
  have hZnot_eq : ∀ r : Fin m,
      H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, Znot r ω)) =
      H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω)) := by
    intro r
    let toDiff : (∀ j : ↥(Finset.univ.erase r), ∀ e : ↥(Et j.1), sch.KeyType e.1) →
        (∀ e : ↥(Esc \ Et r), sch.KeyType e.1) := fun f e =>
      have hex : ∃ j : Fin m, e.1 ∈ Et j := by
        have hmem : e.1 ∈ Finset.univ.biUnion Et := by rw [hEt_union]; exact (Finset.mem_sdiff.mp e.2).1
        rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      have hjne : Classical.choose hex ≠ r := fun h => (Finset.mem_sdiff.mp e.2).2 (by have hc := Classical.choose_spec hex; rw [h] at hc; exact hc)
      f ⟨Classical.choose hex, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩⟩ ⟨e.1, Classical.choose_spec hex⟩
    let fromDiff : (∀ e : ↥(Esc \ Et r), sch.KeyType e.1) →
        (∀ j : ↥(Finset.univ.erase r), ∀ e : ↥(Et j.1), sch.KeyType e.1) := fun g j e =>
      have heEsc : e.1 ∈ Esc := hEt_sub j.1 e.2
      have heNot : e.1 ∉ Et r := Finset.disjoint_left.mp (hEt_disj j.1 r (Finset.mem_erase.mp j.2).1) e.2
      g ⟨e.1, Finset.mem_sdiff.mpr ⟨heEsc, heNot⟩⟩
    exact H2Cond_eq_of_bij sch.dist (sch.WSet S)
      (fun ω => (B ω, U' ω, Znot r ω))
      (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω))
      (fun p => (p.1, p.2.1, toDiff p.2.2)) (fun p => (p.1, p.2.1, fromDiff p.2.2)) rfl rfl
  have hsum_all : ∑ r : Fin m, H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω)) ≥
      (m : ℝ) * (((S.card + 1 : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q)) + H2Cond sch.dist U' CalC - (m : ℝ) * H2Cond sch.dist U' B := by
    have h1 : (∑ r : Fin m, H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω))) =
        ∑ r : Fin m, (((S.card + 1 : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) +
          H2Cond sch.dist U' (fun ω => (CalC ω, Znot r ω)) - H2Cond sch.dist U' (fun ω => (B ω, Znot r ω))) :=
      Finset.sum_congr rfl fun r _ => by rw [← hZnot_eq r, hsep_comp r]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hUB : (∑ r : Fin m, H2Cond sch.dist U' (fun ω => (B ω, Znot r ω))) ≤ (m : ℝ) * H2Cond sch.dist U' B := by
      have hle : ∀ r : Fin m, H2Cond sch.dist U' (fun ω => (B ω, Znot r ω)) ≤ H2Cond sch.dist U' B :=
        fun r => H2Cond_comp_right_le sch.dist U' _ Prod.fst
      calc (∑ r : Fin m, H2Cond sch.dist U' (fun ω => (B ω, Znot r ω)))
          ≤ ∑ _r : Fin m, H2Cond sch.dist U' B := Finset.sum_le_sum fun r _ => hle r
        _ = (m : ℝ) * H2Cond sch.dist U' B := by simp
    linarith
  -- Divide by `log2 sch.q > 0`!
  unfold HqCond
  have hcast : ((m * (S.card + 1) - 1 : ℕ) : ℝ) = (m : ℝ) * ((S.card + 1 : ℕ) : ℝ) - 1 := by
    have h1 : 1 ≤ m * (S.card + 1) := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, hmcast]
  have hsum_div : (∑ r : Fin m, H2Cond sch.dist (sch.WSet S)
        (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω)) / log2 sch.q) =
      (∑ r : Fin m, H2Cond sch.dist (sch.WSet S)
        (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω))) / log2 sch.q := by
    rw [Finset.sum_div]
  rw [hsum_div]
  have hfinal : ((m : ℝ) * ((S.card + 1 : ℕ) : ℝ) - 1) * ((sch.L : ℝ) * log2 sch.q) ≤
      ((m : ℝ) - 1) * H2Cond sch.dist U' B +
      ∑ r : Fin m, H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω)) := by
    linarith
  have hdiv : ((m : ℝ) * ((S.card + 1 : ℕ) : ℝ) - 1) * (sch.L : ℝ) ≤
      (((m : ℝ) - 1) * H2Cond sch.dist U' B +
        ∑ r : Fin m, H2Cond sch.dist (sch.WSet S) (fun ω => (B ω, U' ω, restrictTuple (fun e ω => sch.Z e ω) (Esc \ Et r) ω))) / log2 sch.q := by
    rw [le_div_iff₀ hqpos]
    calc (((m : ℝ) * ((S.card + 1 : ℕ) : ℝ) - 1) * (sch.L : ℝ)) * log2 sch.q
        = ((m : ℝ) * ((S.card + 1 : ℕ) : ℝ) - 1) * ((sch.L : ℝ) * log2 sch.q) := by ring
      _ ≤ _ := hfinal
  rw [add_div, mul_div_assoc] at hdiv
  exact hdiv

end SeparatorPart2

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
