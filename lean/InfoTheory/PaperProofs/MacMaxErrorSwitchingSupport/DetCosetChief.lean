import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.DetCoset

/-!
# Theorem 2(b) & Corollary 1: Chief-Series Normal-Subgroup Switching and Regular sd-MACs (`|X₁| ≤ 5`)

Formalizes Theorem 2(b) (`thm:det-coset`) and Corollary 1 (`cor:small-sdmac`) of
`mac-maximal-error-switching`:

* `ChiefSeries G` & `exists_chiefSeries`: every finite group `G` (possibly non-solvable, e.g. `S₅`)
  admits a chief series `G = G_0 ⊵ G_1 ⊵ ⋯ ⊵ G_ℓ = ⊥` where each `G_j ⊴ G` and each
  `G_{j+1}` is a maximal proper `G`-normal subgroup of `G_j`.
* `detCosetSwitching_chief_series_normal`: Theorem 2(b), for any finite group `G` and any family
  of normal subgroups `K : S → Subgroup G` (`∀ s, (K s).Normal`),
  `cl C_max(detCosetMAC K) = C_avg(detCosetMAC K) = R_sw(detCosetRates K)`.
* `det_mac_relabel_eq`: output-relabeling invariance of `macMaxErrorRegion` and
  `macOperationalRegion` for deterministic MACs with identical collision relations.
* `IsRegularSdMac` & `regularSdMac_card_le_five`: Corollary 1, every regular seminoisy
  deterministic MAC with `|X₁| ≤ 5` satisfies `cl C_max(W) = C_avg(W)`.
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. Chief Series Existence for Any Finite Group -/

section ChiefSeriesSection

/-- A chief series `G = G_0 ⊵ G_1 ⊵ ⋯ ⊵ G_ℓ = ⊥` of a group `G`:
    every `G_j` is normal in `G`, and there is no `G`-normal subgroup strictly between
    `G_{j+1}` and `G_j`. -/
structure ChiefSeries (G : Type*) [Group G] where
  len : ℕ
  sub : Fin (len + 1) → Subgroup G
  sub_zero : sub 0 = ⊤
  sub_last : sub (Fin.last len) = ⊥
  antitone : ∀ j : Fin len, sub j.succ ≤ sub j.castSucc
  normal : ∀ j : Fin (len + 1), (sub j).Normal
  maximal : ∀ j : Fin len, ∀ N : Subgroup G, N.Normal →
    sub j.succ ≤ N → N ≤ sub j.castSucc → N = sub j.succ ∨ N = sub j.castSucc

/-- Intermediate chief chain from a `G`-normal subgroup `K` down to `⊥`. -/
private structure ChiefChain {G : Type*} [Group G] (K : Subgroup G) where
  len : ℕ
  sub : Fin (len + 1) → Subgroup G
  sub_zero : sub 0 = K
  sub_last : sub (Fin.last len) = ⊥
  antitone : ∀ j : Fin len, sub j.succ ≤ sub j.castSucc
  normal : ∀ j : Fin (len + 1), (sub j).Normal
  maximal : ∀ j : Fin len, ∀ N : Subgroup G, N.Normal →
    sub j.succ ≤ N → N ≤ sub j.castSucc → N = sub j.succ ∨ N = sub j.castSucc

/-- Prepend a single maximal `G`-normal step `K ⊵ M` onto a chief chain from `M` to `⊥`. -/
private def ChiefChain.cons {G : Type*} [Group G] {K M : Subgroup G}
    [K.Normal] (hMK : M ≤ K)
    (hmax : ∀ N : Subgroup G, N.Normal → M ≤ N → N ≤ K → N = M ∨ N = K)
    (rest : ChiefChain M) : ChiefChain K where
  len := rest.len + 1
  sub := fun i => Fin.cases K rest.sub i
  sub_zero := rfl
  sub_last := by
    have hlast : (Fin.last (rest.len + 1) : Fin (rest.len + 2)) = (Fin.last rest.len).succ := rfl
    rw [hlast]
    exact rest.sub_last
  antitone := fun j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · change rest.sub 0 ≤ K
      rw [rest.sub_zero]; exact hMK
    · exact rest.antitone j'
  normal := fun i =>
    Fin.cases (motive := fun j => (Fin.cases (motive := fun _ => Subgroup G) K rest.sub j).Normal)
      ‹K.Normal› rest.normal i
  maximal := fun j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro N hN h1 h2
      change rest.sub 0 ≤ N at h1
      rw [rest.sub_zero] at h1
      rcases hmax N hN h1 h2 with rfl | rfl
      · left; exact rest.sub_zero.symm
      · right; rfl
    · exact rest.maximal j'

/-- Strict subgroup inclusion in a finite group implies strict inequality of cardinalities. -/
private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Fintype G]
    {A B : Subgroup G} (h : A < B) : Fintype.card A < Fintype.card B := by
  refine Fintype.card_lt_of_injective_not_surjective
    (fun x : A => (⟨x.1, h.le x.2⟩ : B))
    (fun a b hab => Subtype.ext (congrArg (Subtype.val : B → G) hab)) ?_
  intro hsurj
  apply h.ne
  refine le_antisymm h.le fun x hx => ?_
  obtain ⟨⟨y, hyA⟩, hyx⟩ := hsurj ⟨x, hx⟩
  have : y = x := congrArg (Subtype.val : B → G) hyx
  exact this ▸ hyA

/-- Every finite group `G` admits a chief series. -/
theorem exists_chiefSeries (G : Type*) [Group G] [Fintype G] : Nonempty (ChiefSeries G) := by
  classical
  suffices ∀ (n : ℕ) (K : Subgroup G) [K.Normal], Fintype.card K = n → Nonempty (ChiefChain K) by
    obtain ⟨c⟩ := this (Fintype.card (⊤ : Subgroup G)) ⊤ rfl
    exact ⟨{
      len := c.len
      sub := c.sub
      sub_zero := c.sub_zero
      sub_last := c.sub_last
      antitone := c.antitone
      normal := c.normal
      maximal := c.maximal
    }⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hKn hcard
    by_cases hbot : K = ⊥
    · subst hbot
      exact ⟨{
        len := 0
        sub := fun _ => ⊥
        sub_zero := rfl
        sub_last := rfl
        antitone := fun j => Fin.elim0 j
        normal := fun _ => inferInstance
        maximal := fun j => Fin.elim0 j
      }⟩
    · -- Pick a proper `G`-normal subgroup `M < K` of maximum cardinality.
      let cands : Finset (Subgroup G) :=
        Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ N < K)
      have hcands_ne : cands.Nonempty := by
        refine ⟨⊥, ?_⟩
        simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨inferInstance, lt_of_le_of_ne bot_le (Ne.symm hbot)⟩
      obtain ⟨M, hM_mem, hM_max⟩ := cands.exists_max_image (fun N => Fintype.card N) hcands_ne
      obtain ⟨hM_norm, hM_lt⟩ := (Finset.mem_filter.mp hM_mem).2
      have hM_card_lt : Fintype.card M < n := by
        rw [← hcard]; exact subgroup_card_lt_of_lt hM_lt
      haveI : M.Normal := hM_norm
      obtain ⟨rest⟩ := ih (Fintype.card M) hM_card_lt M rfl
      have hmax : ∀ N : Subgroup G, N.Normal → M ≤ N → N ≤ K → N = M ∨ N = K := by
        intro N hN hMN hNK
        by_cases hEq : N = K
        · exact Or.inr hEq
        · left
          have hN_lt : N < K := lt_of_le_of_ne hNK hEq
          have hN_mem : N ∈ cands := by simp [cands, hN, hN_lt]
          have hle : Fintype.card N ≤ Fintype.card M := hM_max N hN_mem
          by_contra hne
          have hM_lt_N : M < N := lt_of_le_of_ne hMN (Ne.symm hne)
          have hlt := subgroup_card_lt_of_lt hM_lt_N
          omega
      exact ⟨ChiefChain.cons hM_lt.le hmax rest⟩

/-- The `j`-th chief factor `F_j = G_j / G_{j+1}`. -/
abbrev ChiefSeries.layer {G : Type*} [Group G] (ser : ChiefSeries G) (j : Fin ser.len) : Type _ :=
  (ser.sub j.castSucc) ⧸ ((ser.sub j.succ).subgroupOf (ser.sub j.castSucc))

instance ChiefSeries.layerNormal {G : Type*} [Group G] (ser : ChiefSeries G) (j : Fin ser.len) :
    ((ser.sub j.succ).subgroupOf (ser.sub j.castSucc)).Normal := by
  haveI := ser.normal j.succ
  exact Subgroup.normal_subgroupOf

/-- Chief-factor dichotomy: for any normal subgroup `K ⊴ G` and any layer `j`,
    either `K ⊓ G_j ≤ G_{j+1}` (layer `j` is completely revealed by `x K`) or
    `(K ⊓ G_j) ⊔ G_{j+1} = G_j` (layer `j` is completely erased by `x K`). -/
lemma ChiefSeries.normal_dichotomy {G : Type*} [Group G] (ser : ChiefSeries G)
    (K : Subgroup G) [K.Normal] (j : Fin ser.len) :
    K ⊓ ser.sub j.castSucc ≤ ser.sub j.succ ∨
    (K ⊓ ser.sub j.castSucc) ⊔ ser.sub j.succ = ser.sub j.castSucc := by
  haveI := ser.normal j.castSucc
  haveI := ser.normal j.succ
  let M : Subgroup G := (K ⊓ ser.sub j.castSucc) ⊔ ser.sub j.succ
  have hM_norm : M.Normal := Subgroup.sup_normal (K ⊓ ser.sub j.castSucc) (ser.sub j.succ)
  have h1 : ser.sub j.succ ≤ M := le_sup_right
  have h2 : M ≤ ser.sub j.castSucc := sup_le inf_le_right (ser.antitone j)
  rcases ser.maximal j M hM_norm h1 h2 with hbot | htop
  · left; exact le_sup_left.trans hbot.le
  · right; exact htop

/-- Index telescoping along a chief series for a normal subgroup `K ⊴ G`:
    `∏_{j : K ⊓ G_j ≤ G_{j+1}} |F_j| = K.index`. -/
theorem ChiefSeries.normal_index_telescope {G : Type*} [Group G] [Fintype G]
    (ser : ChiefSeries G) (K : Subgroup G) [K.Normal] :
    (∏ j : Fin ser.len,
      if K ⊓ ser.sub j.castSucc ≤ ser.sub j.succ then Fintype.card (ser.layer j) else 1) =
      K.index := by
  classical
  -- For each `j`, `c_j * |K ∩ G_j| * |G_{j+1}| = |G_j| * |K ∩ G_{j+1}|`,
  -- where `c_j = |F_j|` if `K ⊓ G_j ≤ G_{j+1}` and `c_j = 1` otherwise!
  have hstep : ∀ j : Fin ser.len,
      (if K ⊓ ser.sub j.castSucc ≤ ser.sub j.succ then Fintype.card (ser.layer j) else 1) *
        Fintype.card (K ⊓ ser.sub j.castSucc : Subgroup G) *
        Fintype.card (ser.sub j.succ) =
      Fintype.card (ser.sub j.castSucc) *
        Fintype.card (K ⊓ ser.sub j.succ : Subgroup G) := by
    intro j
    haveI := ser.normal j.castSucc
    haveI := ser.normal j.succ
    let N_j : Subgroup (ser.sub j.castSucc) := (ser.sub j.succ).subgroupOf (ser.sub j.castSucc)
    have hV_card : Fintype.card (ser.layer j) * Fintype.card (ser.sub j.succ) =
        Fintype.card (ser.sub j.castSucc) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N_j
      have hN_card : Fintype.card N_j = Fintype.card (ser.sub j.succ) := by
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, ser.antitone j y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      simpa [Nat.card_eq_fintype_card, hN_card] using h1.symm
    rcases ser.normal_dichotomy K j with hrev | herase
    · simp only [hrev, ↓reduceIte]
      have hinf_eq : (K ⊓ ser.sub j.castSucc : Subgroup G) = K ⊓ ser.sub j.succ :=
        le_antisymm (le_inf inf_le_left hrev) (inf_le_inf_left K (ser.antitone j))
      rw [hinf_eq, mul_right_comm, hV_card]
    · by_cases hrev : K ⊓ ser.sub j.castSucc ≤ ser.sub j.succ
      · simp only [hrev, ↓reduceIte]
        have hinf_eq : (K ⊓ ser.sub j.castSucc : Subgroup G) = K ⊓ ser.sub j.succ :=
          le_antisymm (le_inf inf_le_left hrev) (inf_le_inf_left K (ser.antitone j))
        rw [hinf_eq, mul_right_comm, hV_card]
      · simp only [hrev, ↓reduceIte, one_mul]
        -- Here `(K ⊓ G_j) ⊔ G_{j+1} = G_j`, so by the Second Isomorphism Theorem:
        -- `|K ∩ G_j| * |G_{j+1}| = |G_j| * |K ∩ G_{j+1}|`!
        let H := K ⊓ ser.sub j.castSucc
        let N := ser.sub j.succ
        have hiso := QuotientGroup.quotientInfEquivProdNormalQuotient H N
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf H)
        have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N : Subgroup G))
        have hcard_q : Nat.card (H ⧸ N.subgroupOf H) = Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N : Subgroup G)) :=
          Nat.card_congr hiso.toEquiv
        have hcard_inf : Nat.card (N.subgroupOf H) = Nat.card (K ⊓ ser.sub j.succ : Subgroup G) := by
          refine Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.1.2.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.1, ser.antitone j y.2.2⟩, y.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hcard_N : Nat.card (N.subgroupOf (H ⊔ N : Subgroup G)) = Nat.card N := by
          refine Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, (le_sup_right : N ≤ H ⊔ N) y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hmul_card : Nat.card H * Nat.card N = Nat.card (H ⊔ N : Subgroup G) * Nat.card (K ⊓ ser.sub j.succ : Subgroup G) := by
          rw [h1, h2, hcard_q, hcard_inf, hcard_N]; ring
        rw [show (H ⊔ N : Subgroup G) = ser.sub j.castSucc from herase] at hmul_card
        simpa [Nat.card_eq_fintype_card, H, N] using hmul_card
  -- Telescope across `k = 0, ..., ser.len` exactly as in `ElemAbelianSeries.coset_index_telescope`
  let c (j : Fin ser.len) : ℕ :=
    if K ⊓ ser.sub j.castSucc ≤ ser.sub j.succ then Fintype.card (ser.layer j) else 1
  have htele : ∀ k : ℕ, (hk : k ≤ ser.len) →
      (∏ j : Fin ser.len, if j.val < k then c j else 1) *
        Fintype.card (K ⊓ ser.sub 0 : Subgroup G) *
        Fintype.card (ser.sub ⟨k, Nat.lt_succ_of_le hk⟩) =
      Fintype.card (ser.sub 0) *
        Fintype.card (K ⊓ ser.sub ⟨k, Nat.lt_succ_of_le hk⟩ : Subgroup G) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one, one_mul]
      exact mul_comm _ _
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin ser.len := ⟨k, hk⟩
      have hprod_step :
          (∏ j : Fin ser.len, if j.val < k + 1 then c j else 1) =
          (∏ j : Fin ser.len, if j.val < k then c j else 1) * c j₀ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        have hj0_lt : j₀.val < k + 1 := by simp [j₀]
        have hj0_nlt : ¬ (j₀.val < k) := by simp [j₀]
        simp only [hj0_lt, hj0_nlt, ↓reduceIte, one_mul]
        rw [mul_comm]; congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j.val ≠ k := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (j.val < k + 1) := by omega
          simp [hlt, hlt']
      rw [hprod_step]
      have hst := hstep j₀
      have hpos : 0 < Fintype.card (ser.sub j₀.castSucc) *
          Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G) :=
        Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have hmul :
          ((∏ j : Fin ser.len, if j.val < k then c j else 1) * c j₀ *
            Fintype.card (K ⊓ ser.sub 0 : Subgroup G) *
            Fintype.card (ser.sub ⟨k + 1, Nat.lt_succ_of_le hk⟩)) *
          (Fintype.card (ser.sub j₀.castSucc) * Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G)) =
          (Fintype.card (ser.sub 0) *
            Fintype.card (K ⊓ ser.sub ⟨k + 1, Nat.lt_succ_of_le hk⟩ : Subgroup G)) *
          (Fintype.card (ser.sub j₀.castSucc) * Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G)) := by
        have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (ser.len + 1)) = j₀.castSucc := rfl
        have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (ser.len + 1)) = j₀.succ := rfl
        rw [hcast] at ihk
        rw [hsucc]
        calc _ = ((∏ j : Fin ser.len, if j.val < k then c j else 1) *
                    Fintype.card (K ⊓ ser.sub 0 : Subgroup G) * Fintype.card (ser.sub j₀.castSucc)) *
                  (c j₀ * Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G) *
                    Fintype.card (ser.sub j₀.succ)) := by ring
          _ = (Fintype.card (ser.sub 0) * Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G)) *
              (Fintype.card (ser.sub j₀.castSucc) * Fintype.card (K ⊓ ser.sub j₀.succ : Subgroup G)) := by
              rw [ihk, hst]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hfull := htele ser.len le_rfl
  have hall : (∏ j : Fin ser.len, if j.val < ser.len then c j else 1) = ∏ j : Fin ser.len, c j :=
    Finset.prod_congr rfl fun j _ => by simp [j.isLt]
  rw [hall, ser.sub_zero, show (⟨ser.len, Nat.lt_succ_of_le le_rfl⟩ : Fin (ser.len + 1)) = Fin.last ser.len from rfl,
    ser.sub_last, inf_top_eq, inf_bot_eq] at hfull
  have hbot : Nat.card (⊥ : Subgroup G) = 1 := by
    haveI : Unique (⊥ : Subgroup G) := ⟨⟨⟨1, rfl⟩⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    exact Nat.card_unique
  have htop : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hfull' : (∏ j : Fin ser.len, c j) * Nat.card K * Nat.card (⊥ : Subgroup G) =
      Nat.card (⊤ : Subgroup G) * Nat.card (⊥ : Subgroup G) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    convert hfull <;> exact Subsingleton.elim _ _
  rw [hbot, htop, mul_one, mul_one] at hfull'
  have hlag : K.index * Nat.card K = Nat.card G := Subgroup.index_mul_card K
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hfull'.trans hlag.symm)

end ChiefSeriesSection

/-! ### 2. Theorem 2(b): Arbitrary Finite Group, Normal Subgroups -/

section DetCosetChief

/-- Product over `Fin l.length` of `l[r.val]` equals `l.prod`. -/
private lemma prod_fin_getElem (l : List ℕ) : (∏ r : Fin l.length, l[r.val]) = l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, List.prod_cons]
    rw [ih]

set_option maxHeartbeats 600000 in
/-- **Theorem 2(b) (Deterministic normal-subgroup coset switching over arbitrary finite groups):**
    If `G` is any finite group (not necessarily solvable) and `K : S → Subgroup G` is a family
    of normal subgroups (`∀ s, (K s).Normal`), then
    `cl C_max(detCosetMAC K) = C_avg(detCosetMAC K) = R_sw(detCosetRates K)`. -/
theorem detCosetSwitching_chief_series_normal {G S : Type*} [Group G] [Fintype G]
    [Fintype S] [Nonempty S] [DecidableEq S] (K : S → Subgroup G)
    (hK_norm : ∀ s : S, (K s).Normal) :
    closure (macMaxErrorRegion (detCosetMAC K)) = switchingRegion (detCosetRates K) ∧
    macOperationalRegion (detCosetMAC K) = switchingRegion (detCosetRates K) := by
  classical
  haveI (s : S) : (K s).Normal := hK_norm s
  set W := detCosetMAC K
  set c := detCosetRates K
  have hconv : macOperationalRegion W ⊆ switchingRegion c := detCosetMAC_converse K
  have hsub : closure (macMaxErrorRegion W) ⊆ macOperationalRegion W :=
    closure_macMaxErrorRegion_subset_macOperationalRegion W
  suffices hach_region : switchingRegion c ⊆ closure (macMaxErrorRegion W) by
    exact ⟨Set.Subset.antisymm (hsub.trans hconv) hach_region,
      Set.Subset.antisymm hconv (hach_region.trans hsub)⟩
  obtain ⟨ser⟩ := exists_chiefSeries G
  let σ : ∀ j : Fin ser.len, ser.layer j → ser.sub j.castSucc :=
    fun j => quotientSection ((ser.sub j.succ).subgroupOf (ser.sub j.castSucc))
  -- Prime factorization of each chief factor `|F_j| = ∏_r p_{j,r}` and arbitrary set bijection `φ_j`
  let plist (j : Fin ser.len) : List ℕ := (Fintype.card (ser.layer j)).primeFactorsList
  let pPrime (j : Fin ser.len) (r : Fin (plist j).length) : ℕ := (plist j)[r]
  have hpPrime : ∀ j r, Nat.Prime (pPrime j r) := fun j r =>
    Nat.prime_of_mem_primeFactorsList (List.getElem_mem r.isLt)
  haveI (j : Fin ser.len) (r : Fin (plist j).length) : Fact (Nat.Prime (pPrime j r)) := ⟨hpPrime j r⟩
  have hcard_prod : ∀ j : Fin ser.len,
      Fintype.card (ser.layer j) = Fintype.card (∀ r : Fin (plist j).length, ZMod (pPrime j r)) := by
    intro j
    rw [Fintype.card_pi]
    have h1 : ∏ r : Fin (plist j).length, Fintype.card (ZMod (pPrime j r)) = (plist j).prod := by
      simp_rw [ZMod.card]
      exact prod_fin_getElem (plist j)
    rw [h1]
    exact (Nat.prod_primeFactorsList (Fintype.card_pos.ne')).symm
  let φ (j : Fin ser.len) : ser.layer j ≃ (∀ r : Fin (plist j).length, ZMod (pPrime j r)) :=
    Fintype.equivOfCardEq (hcard_prod j)
  -- Reveal predicate `rev s j : Prop := K s ⊓ G_j ≤ G_{j+1}`
  let rev (s : S) (j : Fin ser.len) : Prop := K s ⊓ ser.sub j.castSucc ≤ ser.sub j.succ
  -- Prove strict interior achievability
  have hach_strict : ∀ (Q : ProbDist S) (R₁ R₂ : ℝ),
      0 ≤ R₁ → 0 ≤ R₂ →
      (R₁ = 0 ∨ R₁ < expectedRate c Q) →
      (R₂ = 0 ∨ R₂ < shannonEntropy Q) →
      IsMacMaxErrorAchievable W R₁ R₂ := by
    intro Q R₁ R₂ hR₁0 hR₂0 hR₁ hR₂
    let ρ (j : Fin ser.len) (Q' : ProbDist S) : ℝ :=
      ∑ s : S, if rev s j then Q'.pmf s else 0
    have hsum_ρ : ∀ Q' : ProbDist S,
        ∑ j : Fin ser.len, ρ j Q' * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) =
          expectedRate c Q' := by
      intro Q'
      unfold ρ expectedRate c detCosetRates
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hterm : ∀ j : Fin ser.len,
          (if rev s j then Q'.pmf s else 0) * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) =
          Q'.pmf s * Real.logb 2 ((if rev s j then Fintype.card (ser.layer j) else 1 : ℕ) : ℝ) := by
        intro j; split_ifs <;> simp
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hpos : ∀ j : Fin ser.len, ((if rev s j then Fintype.card (ser.layer j) else 1 : ℕ) : ℝ) ≠ 0 := by
        intro j; split_ifs; exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'; norm_num
      rw [← Real.logb_prod Finset.univ (fun j => ((if rev s j then Fintype.card (ser.layer j) else 1 : ℕ) : ℝ))
        (fun j _ => hpos j)]
      congr 1
      exact_mod_cast ser.normal_index_telescope (K s)
    let Jpos : Finset (Fin ser.len) := Finset.univ.filter (fun j => 0 < ρ j Q)
    have hsum_Jpos : ∑ j ∈ Jpos, ρ j Q * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) =
        expectedRate c Q := by
      rw [← hsum_ρ Q]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      have hnn : 0 ≤ ρ j Q := Finset.sum_nonneg fun s _ => by split_ifs; exact Q.nonneg s; exact le_rfl
      have h0 : ρ j Q = 0 := le_antisymm hj hnn
      rw [h0, zero_mul]
    set Δ := if R₁ = 0 then (1 : ℝ) else expectedRate c Q - R₁
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]; split_ifs with h0
      · norm_num
      · rcases hR₁ with h | hlt
        · exact (h0 h).elim
        · linarith
    set logG : ℝ := max 1 (Real.logb 2 (Fintype.card G : ℝ))
    have hlogG_pos : 0 < logG := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let ρmin : ℝ := if h : Jpos.Nonempty then Jpos.inf' h (fun j => ρ j Q) else 1
    have hρmin_pos : 0 < ρmin := by
      dsimp only [ρmin]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun j hj => (Finset.mem_filter.mp hj).2
      · norm_num
    set δ' := min (ρmin / 2) (Δ / (2 * logG))
    have hδ'_pos : 0 < δ' := lt_min (half_pos hρmin_pos) (div_pos hΔ_pos (by positivity))
    set δtype := δ' / (2 * (Fintype.card S : ℝ))
    have hδtype_pos : 0 < δtype := div_pos hδ'_pos (by
      have hS : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos; positivity)
    obtain ⟨N_type, hN_type⟩ := eventually_typeClass_approx_and_size Q hδtype_pos hR₂0 hR₂
    -- Total number of `(j, r)` pairs
    let numPairs : ℕ := ∑ j : Fin ser.len, (plist j).length
    refine ⟨hR₁0, hR₂0, fun ε hε => ?_⟩
    set ε' := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_lt1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨N_err, hN_err⟩ := exists_nat_gt
      ((2 / δ') * max 0 (Real.logb 2 (2 * max 1 (numPairs : ℝ) / ε')))
    obtain ⟨N_u1, hN_u1⟩ := exists_nat_gt (2 * Real.logb 2 (Fintype.card G : ℝ) / Δ)
    refine ⟨max (max N_type 1) (max N_err N_u1), fun n hn => ?_⟩
    dsimp only
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have hn_type : N_type ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_err : N_err ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_u1 : N_u1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    obtain ⟨Qn, hQn_mem, hQn_approx, hT_ne, hT_size⟩ := hN_type n hn_pos hn_type
    set T := typeClass hn_pos Qn
    -- For each `(j, r)`, `k j := if R₁ = 0 ∨ j ∉ Jpos then 0 else ⌊n * (ρ j Q - δ')⌋`
    let kj (j : Fin ser.len) : ℕ :=
      if R₁ = 0 ∨ j ∉ Jpos then 0 else Nat.floor ((n : ℝ) * (ρ j Q - δ'))
    -- Ensemble `Ω := ∀ (j : Fin ser.len) (r : Fin (plist j).length), Fin n → Fin (kj j) → ZMod (pPrime j r)`
    let Ω := ∀ (j : Fin ser.len) (r : Fin (plist j).length), Fin n → Fin (kj j) → ZMod (pPrime j r)
    let U := ∀ (j : Fin ser.len) (r : Fin (plist j).length), Fin (kj j) → ZMod (pPrime j r)
    let encCoord (B : Ω) (u : U) (t : Fin n) (j : Fin ser.len) : ser.layer j :=
      (φ j).symm (fun r => ∑ i : Fin (kj j), u j r i * B j r t i)
    let encU (B : Ω) (u : U) (t : Fin n) : G := seriesAssemble ser.sub σ (encCoord B u t)
    -- Bad event: some `(j, r)` has `v ≠ 0` that vanishes on all revealed coordinates `t`
    let Bad (B : Ω) (s_seq : Fin n → S) : Prop :=
      ∃ (j : Fin ser.len) (r : Fin (plist j).length) (v : Fin (kj j) → ZMod (pPrime j r)),
        v ≠ 0 ∧ ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0
    let β (B : Ω) (s_seq : Fin n → S) : ℝ := if Bad B s_seq then 1 else 0
    -- Average bound for `β B s_seq` over `B : Ω`
    have havg : ∀ s_seq ∈ T, (∑ B : Ω, β B s_seq) ≤ (Fintype.card Ω : ℝ) * (ε' / 2) := by
      intro s_seq hs_seq
      have hbad_le : (∑ B : Ω, β B s_seq) ≤
          ∑ j : Fin ser.len, ∑ r : Fin (plist j).length,
            ∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0),
              ((Finset.univ.filter (fun B : Ω =>
                ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0)).card : ℝ) := by
        have h1 : (∑ B : Ω, β B s_seq) = ((Finset.univ.filter (fun B : Ω => Bad B s_seq)).card : ℝ) := by
          simp [β, Finset.sum_ite]
        rw [h1]
        have hsub_u : Finset.univ.filter (fun B : Ω => Bad B s_seq) ⊆
            (Finset.univ : Finset (Fin ser.len)).biUnion fun j =>
              (Finset.univ : Finset (Fin (plist j).length)).biUnion fun r =>
                ((Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0)).biUnion fun v =>
                  Finset.univ.filter (fun B : Ω =>
                    ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0) := by
          intro B hB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hB
          obtain ⟨j, r, v, hv, hall⟩ := hB
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
              Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩⟩⟩
        have hnat := (Finset.card_le_card hsub_u).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_biUnion_le)))
        exact_mod_cast hnat
      -- Number of revealed coordinates at layer `j`: `n_j = |{ t | rev (s_seq t) j }| = n * ρ j Qn`
      have hrev_count : ∀ j : Fin ser.len,
          ((Finset.univ.filter (fun t : Fin n => rev (s_seq t) j)).card : ℝ) = (n : ℝ) * ρ j Qn := by
        intro j
        have hemp : empiricalType hn_pos s_seq = Qn := (Finset.mem_filter.mp hs_seq).2
        have hpart : (Finset.univ.filter (fun t : Fin n => rev (s_seq t) j)).card =
            ∑ s : S, if rev s j then typeCount s_seq s else 0 := by
          rw [← Finset.sum_filter]
          have hbiU : Finset.univ.filter (fun t : Fin n => rev (s_seq t) j) =
              (Finset.univ.filter (fun s : S => rev s j)).biUnion
                (fun s => Finset.univ.filter (fun t : Fin n => s_seq t = s)) := by
            ext t; simp
          rw [hbiU, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun s _ => ?_
            unfold typeCount; congr 1; ext t; simp
          · intro s₁ _ s₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro t ht₁ ht₂
            exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
        rw [hpart, Nat.cast_sum]
        unfold ρ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hQn_s : Qn.pmf s = (typeCount s_seq s : ℝ) / (n : ℝ) := by rw [← hemp]; rfl
        split_ifs
        · rw [hQn_s, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]
        · simp
      -- For fixed `(j, r)` and `v ≠ 0`, fraction of `B : Ω` vanishing on all revealed `t` is `p_{j,r}^(-n_j)`
      have hsingle : ∀ (j : Fin ser.len) (r : Fin (plist j).length)
          (v : Fin (kj j) → ZMod (pPrime j r)), v ≠ 0 →
          ((Finset.univ.filter (fun B : Ω =>
            ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0)).card : ℝ) *
          ((pPrime j r : ℝ) ^ (Finset.univ.filter (fun t : Fin n => rev (s_seq t) j)).card) =
          (Fintype.card Ω : ℝ) := by
        intro j r v hv
        -- Factor `Ω` into `(B j r)` and all other `(j', r') ≠ (j, r)`
        let idx := Σ j' : Fin ser.len, Fin (plist j').length
        let eΩ : Ω ≃ (Fin n → Fin (kj j) → ZMod (pPrime j r)) ×
            (∀ q : { q : idx // q ≠ ⟨j, r⟩ }, Fin n → Fin (kj q.1.1) → ZMod (pPrime q.1.1 q.1.2)) :=
          { toFun := fun B => (B j r, fun q => B q.1.1 q.1.2)
            invFun := fun p j' r' =>
              if h : (⟨j', r'⟩ : idx) = ⟨j, r⟩ then by cases h; exact p.1
              else p.2 ⟨⟨j', r'⟩, h⟩
            left_inv := fun B => by
              funext j' r'; dsimp only
              split_ifs with h
              · cases h; rfl
              · rfl
            right_inv := fun ⟨a, b⟩ =>
              Prod.ext (by simp) (funext fun q => by dsimp only; rw [dif_neg q.2]) }
        have hfilt_card : (Finset.univ.filter (fun B : Ω =>
            ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0)).card =
            (∏ t : Fin n, (Finset.univ.filter (fun b : Fin (kj j) → ZMod (pPrime j r) =>
              rev (s_seq t) j → ∑ i : Fin (kj j), v i * b i = 0)).card) *
            Fintype.card (∀ q : { q : idx // q ≠ ⟨j, r⟩ },
              Fin n → Fin (kj q.1.1) → ZMod (pPrime q.1.1 q.1.2)) := by
          have hbij : Fintype.card (Finset.univ.filter (fun B : Ω =>
              ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0)) =
              Fintype.card ((∀ t : Fin n, Finset.univ.filter (fun b : Fin (kj j) → ZMod (pPrime j r) =>
                rev (s_seq t) j → ∑ i : Fin (kj j), v i * b i = 0)) ×
              (∀ q : { q : idx // q ≠ ⟨j, r⟩ },
                Fin n → Fin (kj q.1.1) → ZMod (pPrime q.1.1 q.1.2))) := by
            refine Fintype.card_congr
              { toFun := fun ⟨B, hB⟩ =>
                  (fun t => ⟨B j r t, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢; exact hB t⟩,
                   fun q => B q.1.1 q.1.2)
                invFun := fun ⟨f, rest⟩ =>
                  ⟨eΩ.symm (fun t => (f t).1, rest), by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eΩ, Equiv.coe_fn_symm_mk,
                      ↓reduceDIte]
                    intro t; exact (Finset.mem_filter.mp (f t).2).2⟩
                left_inv := fun ⟨B, _⟩ => by
                  apply Subtype.ext; funext j' r'
                  simp only [eΩ, Equiv.coe_fn_symm_mk]
                  split_ifs with h
                  · cases h; rfl
                  · rfl
                right_inv := fun ⟨f, rest⟩ => Prod.ext
                  (funext fun t => Subtype.ext (by simp [eΩ]))
                  (funext fun q => by dsimp only [eΩ, Equiv.coe_fn_symm_mk]; rw [dif_neg q.2]) }
          rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi] at hbij
          simpa only [Fintype.card_coe] using hbij
        have hcard_Ω : (Fintype.card Ω : ℝ) =
            (∏ _t : Fin n, (Fintype.card (Fin (kj j) → ZMod (pPrime j r)) : ℝ)) *
            (Fintype.card (∀ q : { q : idx // q ≠ ⟨j, r⟩ },
              Fin n → Fin (kj q.1.1) → ZMod (pPrime q.1.1 q.1.2)) : ℝ) := by
          have hc := Fintype.card_congr eΩ
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hc' : (Fintype.card Ω : ℝ) =
              ((Fintype.card (Fin (kj j) → ZMod (pPrime j r)) ^ n *
                Fintype.card (∀ q : { q : idx // q ≠ ⟨j, r⟩ },
                  Fin n → Fin (kj q.1.1) → ZMod (pPrime q.1.1 q.1.2)) : ℕ) : ℝ) := by exact_mod_cast hc
          simpa using hc'
        have hpow_prod : ((pPrime j r : ℝ) ^ (Finset.univ.filter (fun t : Fin n => rev (s_seq t) j)).card) =
            ∏ t : Fin n, if rev (s_seq t) j then (pPrime j r : ℝ) else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rw [hfilt_card, Nat.cast_mul, Nat.cast_prod, hcard_Ω, hpow_prod, mul_right_comm,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        by_cases hrev : rev (s_seq t) j
        · simp only [hrev, true_implies, ↓reduceIte]
          have hf := card_linear_eval_fiber (p := pPrime j r) (V := ZMod (pPrime j r)) v hv 0
          simp only [smul_eq_mul, ZMod.card] at hf
          exact_mod_cast hf
        · simp [hrev]
      -- Bound each `(j, r)` sum by `|Ω| * 2^(-n * δ' / 2)`
      have hterm_le : ∀ (j : Fin ser.len) (r : Fin (plist j).length),
          ∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0),
            ((Finset.univ.filter (fun B : Ω =>
              ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0)).card : ℝ) ≤
          (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δ' / 2)) := by
        intro j r
        by_cases hj : R₁ = 0 ∨ j ∉ Jpos
        · have hkj0 : kj j = 0 := by simp [kj, hj]
          have hemp : (Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0) = ∅ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_not]
            funext i; exact (Nat.not_lt_zero i.val (hkj0 ▸ i.isLt)).elim
          rw [hemp, Finset.sum_empty]; positivity
        · push Not at hj
          obtain ⟨hR₁_ne, hj_pos⟩ := hj
          have hp2 : (2 : ℝ) ≤ (pPrime j r : ℝ) := by exact_mod_cast (hpPrime j r).two_le
          have hp_pos : (0 : ℝ) < (pPrime j r : ℝ) := by linarith
          set nj := (Finset.univ.filter (fun t : Fin n => rev (s_seq t) j)).card
          have heach : ∀ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0),
              ((Finset.univ.filter (fun B : Ω =>
                ∀ t : Fin n, rev (s_seq t) j → ∑ i : Fin (kj j), v i * B j r t i = 0)).card : ℝ) =
              (Fintype.card Ω : ℝ) / ((pPrime j r : ℝ) ^ nj) := by
            intro v hv
            rw [eq_div_iff (pow_ne_zero nj hp_pos.ne')]
            exact hsingle j r v (Finset.mem_filter.mp hv).2
          rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
          have hcard_v : (((Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0)).card : ℝ) ≤
              (pPrime j r : ℝ) ^ (kj j) := by
            have hnat : ((Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0)).card ≤
                (pPrime j r) ^ (kj j) := by
              calc _ ≤ Fintype.card (Fin (kj j) → ZMod (pPrime j r)) := Finset.card_le_univ _
                _ = (pPrime j r) ^ (kj j) := by simp [ZMod.card]
            exact_mod_cast hnat
          -- Compare `kj j` vs `nj`: `kj j ≤ n * (ρ j Q - δ')` and `nj = n * ρ j Qn ≥ n * (ρ j Q - δ'/2)`
          have hρ_diff : ρ j Q - δ' / 2 ≤ ρ j Qn := by
            have hdiff : |ρ j Qn - ρ j Q| ≤ (Fintype.card S : ℝ) * δtype := by
              have hsub_eq : ρ j Qn - ρ j Q = ∑ s : S, if rev s j then Qn.pmf s - Q.pmf s else 0 := by
                unfold ρ; rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
              rw [hsub_eq]
              calc |∑ s : S, if rev s j then Qn.pmf s - Q.pmf s else 0|
                  ≤ ∑ s : S, |if rev s j then Qn.pmf s - Q.pmf s else 0| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _s : S, δtype := by
                    refine Finset.sum_le_sum fun s _ => ?_
                    split_ifs
                    · exact (hQn_approx s).le
                    · simpa using hδtype_pos.le
                _ = (Fintype.card S : ℝ) * δtype := by simp
            have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have hcancel : (Fintype.card S : ℝ) * δtype = δ' / 2 := by
              dsimp only [δtype]; field_simp [hS_pos.ne']
            have := (abs_le.mp (hcancel ▸ hdiff)).1
            linarith
          have hkj_le : (kj j : ℝ) ≤ (n : ℝ) * (ρ j Q - δ') := by
            have hnot : ¬ (R₁ = 0 ∨ j ∉ Jpos) := by push Not; exact ⟨hR₁_ne, hj_pos⟩
            simp only [kj, hnot, ↓reduceIte]
            have hρj_ge : δ' ≤ ρ j Q := by
              have hne : Jpos.Nonempty := ⟨j, hj_pos⟩
              have h1 : ρmin ≤ ρ j Q := by simp only [ρmin, hne, ↓reduceDIte]; exact Finset.inf'_le _ hj_pos
              have h2 : δ' ≤ ρmin / 2 := min_le_left _ _
              linarith
            exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (by linarith))
          have hgap_exp : (kj j : ℝ) - (nj : ℝ) ≤ -((n : ℝ) * δ' / 2) := by
            have hnj_eq : (nj : ℝ) = (n : ℝ) * ρ j Qn := hrev_count j
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hpow_ratio : (pPrime j r : ℝ) ^ (kj j) / (pPrime j r : ℝ) ^ nj ≤
              (2 : ℝ) ^ (-((n : ℝ) * δ' / 2)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hp_pos]
            calc (pPrime j r : ℝ) ^ ((kj j : ℝ) - (nj : ℝ))
                ≤ (pPrime j r : ℝ) ^ (-((n : ℝ) * δ' / 2)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hgap_exp
              _ ≤ (2 : ℝ) ^ (-((n : ℝ) * δ' / 2)) := by
                  rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num)]
                  exact inv_anti₀ (by positivity)
                    (Real.rpow_le_rpow (by norm_num) hp2 (by positivity))
          calc (((Finset.univ : Finset (Fin (kj j) → ZMod (pPrime j r))).filter (· ≠ 0)).card : ℝ) *
                ((Fintype.card Ω : ℝ) / (pPrime j r : ℝ) ^ nj)
              ≤ (pPrime j r : ℝ) ^ (kj j) * ((Fintype.card Ω : ℝ) / (pPrime j r : ℝ) ^ nj) :=
                mul_le_mul_of_nonneg_right hcard_v (by positivity)
            _ = (Fintype.card Ω : ℝ) * ((pPrime j r : ℝ) ^ (kj j) / (pPrime j r : ℝ) ^ nj) := by ring
            _ ≤ (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δ' / 2)) :=
                mul_le_mul_of_nonneg_left hpow_ratio (Nat.cast_nonneg _)
      refine hbad_le.trans ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hterm_le j r).trans ?_)
      have hsum_const : (∑ j : Fin ser.len, ∑ _r : Fin (plist j).length,
          (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δ' / 2))) =
          (Fintype.card Ω : ℝ) * ((numPairs : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δ' / 2))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul, numPairs, Nat.cast_sum]
        ring
      rw [hsum_const]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hn_gt : (2 / δ') * max 0 (Real.logb 2 (2 * max 1 (numPairs : ℝ) / ε')) < (n : ℝ) :=
        lt_of_lt_of_le hN_err (by exact_mod_cast hn_err)
      have hlog_le : Real.logb 2 (2 * max 1 (numPairs : ℝ) / ε') ≤ (n : ℝ) * δ' / 2 := by
        have h1 := mul_lt_mul_of_pos_left hn_gt (div_pos hδ'_pos (by norm_num : (0 : ℝ) < 2))
        have h2 : δ' / 2 * (2 / δ' * max 0 (Real.logb 2 (2 * max 1 (numPairs : ℝ) / ε'))) =
            max 0 (Real.logb 2 (2 * max 1 (numPairs : ℝ) / ε')) := by field_simp [hδ'_pos.ne']
        rw [h2] at h1
        have h3 : (n : ℝ) * δ' / 2 = δ' / 2 * (n : ℝ) := by ring
        exact (le_max_right 0 _).trans (h1.le.trans_eq h3.symm)
      have h2pow : 2 * max 1 (numPairs : ℝ) / ε' ≤ (2 : ℝ) ^ ((n : ℝ) * δ' / 2) := by
        have hpos : 0 < 2 * max 1 (numPairs : ℝ) / ε' := by positivity
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos] at this
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 : (numPairs : ℝ) ≤ max 1 (numPairs : ℝ) := le_max_right _ _
      have h2 := (div_le_iff₀ hε'_pos).mp h2pow
      nlinarith
    -- Controller-only Markov expurgation
    have hβ_nn : ∀ B s_seq, 0 ≤ β B s_seq := fun B s_seq => by dsimp only [β]; split_ifs <;> norm_num
    obtain ⟨B, hB_card⟩ := controller_markov_expurgation T β hβ_nn hε'_pos le_rfl havg
    set A := T.filter (fun s_seq => β B s_seq ≤ ε')
    have hA_good : ∀ s_seq ∈ A, ¬ Bad B s_seq := by
      intro s_seq hs_seq hbad
      have hle : β B s_seq ≤ ε' := (Finset.mem_filter.mp hs_seq).2
      simp only [β, hbad, ↓reduceIte] at hle
      linarith
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    have hM₂_le_A : M₂ ≤ A.card := by
      rcases hT_size with rfl | h2M
      · have hM₂1 : M₂ = 1 := by simp [M₂]
        rw [hM₂1]; have := Finset.card_pos.mpr hT_ne; omega
      · omega
    have hM₁_le_U : M₁ ≤ Fintype.card U := by
      have hU_card : Fintype.card U = ∏ j : Fin ser.len, (Fintype.card (ser.layer j)) ^ (kj j) := by
        have h1 : Fintype.card U = ∏ j : Fin ser.len, ∏ r : Fin (plist j).length, (pPrime j r) ^ (kj j) := by
          simp [U, Fintype.card_pi, ZMod.card]
        rw [h1]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.prod_pow (s := Finset.univ) (f := fun r : Fin (plist j).length => pPrime j r) (n := kj j)]
        congr 1
        exact (prod_fin_getElem (plist j)).trans (Nat.prod_primeFactorsList (Fintype.card_pos.ne'))
      rw [hU_card]
      by_cases hR₁0' : R₁ = 0
      · have hM₁1 : M₁ = 1 := by simp [M₁, hR₁0']
        rw [hM₁1]; exact Finset.one_le_prod' fun j _ => Nat.one_le_pow _ _ Fintype.card_pos
      · refine max_le (Finset.one_le_prod' fun j _ => Nat.one_le_pow _ _ Fintype.card_pos)
          (Nat.floor_le_of_le ?_)
        have hG_eq : ∏ j : Fin ser.len, Fintype.card (ser.layer j) = Fintype.card G := by
          have hbij := seriesAssemble_bijective ser.sub ser.sub_zero ser.sub_last ser.antitone
            (fun j => ser.layerNormal j) σ (fun j v => mk_quotientSection _ v)
          simpa [Fintype.card_pi] using Fintype.card_of_bijective hbij
        have hprod_ge : ((∏ j : Fin ser.len, (Fintype.card (ser.layer j)) ^ (kj j) : ℕ) : ℝ) ≥
            (Fintype.card G : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (expectedRate c Q - Δ / 2)) := by
          push_cast
          have hterm : ∀ j : Fin ser.len,
              (if j ∈ Jpos then (Fintype.card (ser.layer j) : ℝ)⁻¹ *
                (2 : ℝ) ^ ((n : ℝ) * (ρ j Q - δ') * Real.logb 2 (Fintype.card (ser.layer j) : ℝ)) else 1) ≤
              (Fintype.card (ser.layer j) : ℝ) ^ (kj j) := by
            intro j
            by_cases hj : j ∈ Jpos
            · simp only [hj, ↓reduceIte]
              have hnot : ¬ (R₁ = 0 ∨ j ∉ Jpos) := by push Not; exact ⟨hR₁0', hj⟩
              have hF_pos : (0 : ℝ) < (Fintype.card (ser.layer j) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
              have hlogF_nn : 0 ≤ Real.logb 2 (Fintype.card (ser.layer j) : ℝ) :=
                Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
              have hfl_gt : (n : ℝ) * (ρ j Q - δ') - 1 < (kj j : ℝ) := by
                simp only [kj, hnot, ↓reduceIte]; exact Nat.sub_one_lt_floor _
              have hexp : ((n : ℝ) * (ρ j Q - δ') - 1) * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) ≤
                  (kj j : ℝ) * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) :=
                mul_le_mul_of_nonneg_right hfl_gt.le hlogF_nn
              have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
              have hsub_mul : ((n : ℝ) * (ρ j Q - δ') - 1) * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) =
                  (n : ℝ) * (ρ j Q - δ') * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) -
                  Real.logb 2 (Fintype.card (ser.layer j) : ℝ) := by ring
              rw [hsub_mul, Real.rpow_sub (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) hF_pos, div_eq_inv_mul] at hpow
              have hFk : (2 : ℝ) ^ ((kj j : ℝ) * Real.logb 2 (Fintype.card (ser.layer j) : ℝ)) =
                  (Fintype.card (ser.layer j) : ℝ) ^ (kj j) := by
                rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  Real.rpow_logb (by norm_num) (by norm_num) hF_pos, Real.rpow_natCast]
              rwa [hFk] at hpow
            · simp only [hj, ↓reduceIte]
              exact one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
          have hprod1 : (∏ j : Fin ser.len,
                if j ∈ Jpos then (Fintype.card (ser.layer j) : ℝ)⁻¹ *
                  (2 : ℝ) ^ ((n : ℝ) * (ρ j Q - δ') * Real.logb 2 (Fintype.card (ser.layer j) : ℝ)) else 1) ≤
              ∏ j : Fin ser.len, (Fintype.card (ser.layer j) : ℝ) ^ (kj j) := by
            have hgen : ∀ s : Finset (Fin ser.len),
                (∏ j ∈ s, if j ∈ Jpos then (Fintype.card (ser.layer j) : ℝ)⁻¹ *
                  (2 : ℝ) ^ ((n : ℝ) * (ρ j Q - δ') * Real.logb 2 (Fintype.card (ser.layer j) : ℝ)) else 1) ≤
                ∏ j ∈ s, (Fintype.card (ser.layer j) : ℝ) ^ (kj j) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                refine mul_le_mul (hterm a) ih ?_ (by positivity)
                exact Finset.prod_nonneg fun j _ => by split_ifs <;> positivity
            exact hgen Finset.univ
          refine le_trans ?_ hprod1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
            Finset.prod_inv_distrib, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hfilt : Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos) = Jpos := by ext j; simp
          rw [hfilt]
          have hinv_ge : (Fintype.card G : ℝ)⁻¹ ≤ (∏ j ∈ Jpos, (Fintype.card (ser.layer j) : ℝ))⁻¹ := by
            refine inv_anti₀ (Finset.prod_pos fun j _ => Nat.cast_pos.mpr Fintype.card_pos) ?_
            have hnat : ∏ j ∈ Jpos, Fintype.card (ser.layer j) ≤ Fintype.card G := by
              rw [← hG_eq]
              exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) (fun _ _ _ => Fintype.card_pos)
            exact_mod_cast hnat
          have hexp_ge : (n : ℝ) * (expectedRate c Q - Δ / 2) ≤
              ∑ j ∈ Jpos, (n : ℝ) * (ρ j Q - δ') * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) := by
            have hrew : ∑ j ∈ Jpos, (n : ℝ) * (ρ j Q - δ') * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) =
                (n : ℝ) * (∑ j ∈ Jpos, ρ j Q * Real.logb 2 (Fintype.card (ser.layer j) : ℝ) -
                  δ' * ∑ j ∈ Jpos, Real.logb 2 (Fintype.card (ser.layer j) : ℝ)) := by
              rw [Finset.mul_sum (a := δ'), ← Finset.sum_sub_distrib, Finset.mul_sum (a := (n : ℝ))]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hrew, hsum_Jpos]
            have hsum_log : ∑ j ∈ Jpos, Real.logb 2 (Fintype.card (ser.layer j) : ℝ) ≤ logG := by
              refine le_trans ?_ (le_max_right 1 _)
              have h1 : ∑ j ∈ Jpos, Real.logb 2 (Fintype.card (ser.layer j) : ℝ) ≤
                  ∑ j : Fin ser.len, Real.logb 2 (Fintype.card (ser.layer j) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun j _ _ => Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
              have h2 : ∑ j : Fin ser.len, Real.logb 2 (Fintype.card (ser.layer j) : ℝ) =
                  Real.logb 2 (Fintype.card G : ℝ) := by
                have hlp := (Real.logb_prod (b := 2) Finset.univ
                  (fun j : Fin ser.len => (Fintype.card (ser.layer j) : ℝ))
                  (fun j _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).symm
                rw [hlp]; congr 1; exact_mod_cast hG_eq
              linarith
            have hδ'log : δ' * ∑ j ∈ Jpos, Real.logb 2 (Fintype.card (ser.layer j) : ℝ) ≤ Δ / 2 := by
              have h1 : δ' ≤ Δ / (2 * logG) := min_le_right _ _
              have h2 : δ' * logG ≤ Δ / 2 := by
                have := (le_div_iff₀ (show 0 < 2 * logG by positivity)).mp h1; linarith
              nlinarith [hδ'_pos]
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul hinv_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge)
            (by positivity) (by positivity)
        -- Finish `|G|⁻¹ * 2^(n * (R₁ + Δ/2)) ≥ 2^(n * R₁)`
        have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hΔ_eq : expectedRate c Q - Δ / 2 = R₁ + Δ / 2 := by
          simp only [Δ, hR₁0', ↓reduceIte]; ring
        have hlogG_le : Real.logb 2 (Fintype.card G : ℝ) ≤ (n : ℝ) * (Δ / 2) := by
          have hn_gt : 2 * Real.logb 2 (Fintype.card G : ℝ) / Δ < (n : ℝ) :=
            lt_of_lt_of_le hN_u1 (by exact_mod_cast hn_u1)
          have h1 := (div_lt_iff₀ hΔ_pos).mp hn_gt; linarith
        have hG_le_pow : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Δ / 2)) := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogG_le
          rwa [Real.rpow_logb (by norm_num) (by norm_num) hG_pos] at this
        have h1 : (2 : ℝ) ^ ((n : ℝ) * R₁) ≤
            (Fintype.card G : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (R₁ + Δ / 2)) := by
          rw [inv_mul_eq_div, le_div_iff₀ hG_pos, mul_add, Real.rpow_add (by norm_num)]
          exact mul_le_mul_of_nonneg_left hG_le_pow (by positivity)
        rw [hΔ_eq] at hprod_ge
        exact h1.trans hprod_ge
    -- Build zero-error code on `U × A`
    let eU : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let f₁ : Fin M₁ → Fin n → G := fun m₁ => encU B (eU (Fin.castLE hM₁_le_U m₁))
    let f₂ : Fin M₂ → Fin n → S := fun m₂ => (eA (Fin.castLE hM₂_le_A m₂)).1
    have hinj : Function.Injective (fun p : Fin M₁ × Fin M₂ =>
        fun t => detCosetOut K (f₁ p.1 t, f₂ p.2 t)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
      have hs_eq : f₂ a₂ = f₂ b₂ := funext fun t => by
        have := congrArg Sigma.fst (congrFun heq t); simpa [detCosetOut] using this
      have ha2 : a₂ = b₂ := Fin.castLE_injective hM₂_le_A (eA.injective (Subtype.ext hs_eq))
      subst ha2
      set s_seq := f₂ a₂
      have hs_good : ¬ Bad B s_seq := hA_good s_seq (eA (Fin.castLE hM₂_le_A a₂)).2
      set u := eU (Fin.castLE hM₁_le_U a₁)
      set u' := eU (Fin.castLE hM₁_le_U b₁)
      have hu_eq : ∀ k : ℕ, (hk : k ≤ ser.len) → ∀ j : Fin ser.len, j.val < k → u j = u' j := by
        intro k
        induction k with
        | zero => intro _ j hj; exact (Nat.not_lt_zero _ hj).elim
        | succ k ih =>
          intro hk
          have hprev := ih (Nat.le_of_succ_le hk)
          let j₀ : Fin ser.len := ⟨k, hk⟩
          have hpref_eq : ∀ t : Fin n,
              seriesPrefix ser.sub σ (encCoord B u t) k =
              seriesPrefix ser.sub σ (encCoord B u' t) k := by
            intro t
            unfold seriesPrefix
            have hcongr : ∀ j ∈ (List.finRange ser.len).take k,
                (σ j (encCoord B u t j)).1 = (σ j (encCoord B u' t j)).1 := by
              intro j hj
              rw [List.mem_iff_getElem] at hj
              obtain ⟨m, hm, hmj⟩ := hj
              have hmlt : m < k := by rw [List.length_take] at hm; exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
              have hjv : j.val = m := by rw [← hmj]; simp
              have hu_j : u j = u' j := hprev j (by omega)
              simp [encCoord, hu_j]
            generalize ((List.finRange ser.len).take k) = L at hcongr ⊢
            induction L with
            | nil => rfl
            | cons a l ihl =>
              simp only [List.foldr_cons]
              rw [hcongr a List.mem_cons_self, ihl fun j hj => hcongr j (List.mem_cons_of_mem _ hj)]
          -- On every revealed coordinate `t` (`rev (s_seq t) j₀`), `encCoord B u t j₀ = encCoord B u' t j₀`!
          have hrev_eq : ∀ t : Fin n, rev (s_seq t) j₀ → encCoord B u t j₀ = encCoord B u' t j₀ := by
            intro t hrev
            have hcoset : (QuotientGroup.mk (encU B u t) : G ⧸ K (s_seq t)) =
                QuotientGroup.mk (encU B u' t) := by
              have h1 := congrFun heq t
              simp only [detCosetOut, Sigma.mk.injEq, heq_eq_eq, true_and] at h1; exact h1
            rw [QuotientGroup.eq] at hcoset
            dsimp only [encU] at hcoset
            rw [seriesAssemble_eq_prefix_mul_suffix ser.sub σ (encCoord B u t) k,
              seriesAssemble_eq_prefix_mul_suffix ser.sub σ (encCoord B u' t) k,
              hpref_eq t] at hcoset
            have hcancel : (seriesPrefix ser.sub σ (encCoord B u' t) k *
                seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                (seriesPrefix ser.sub σ (encCoord B u' t) k *
                seriesSuffix ser.sub σ (encCoord B u' t) k) =
                (seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                seriesSuffix ser.sub σ (encCoord B u' t) k := by group
            rw [hcancel] at hcoset
            have hsuf_u : seriesSuffix ser.sub σ (encCoord B u t) k ∈ ser.sub j₀.castSucc :=
              seriesSuffix_mem ser.sub ser.antitone σ (encCoord B u t) j₀.castSucc
            have hsuf_u' : seriesSuffix ser.sub σ (encCoord B u' t) k ∈ ser.sub j₀.castSucc :=
              seriesSuffix_mem ser.sub ser.antitone σ (encCoord B u' t) j₀.castSucc
            have hmem_G : (seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                seriesSuffix ser.sub σ (encCoord B u' t) k ∈ ser.sub j₀.castSucc :=
              (ser.sub j₀.castSucc).mul_mem ((ser.sub j₀.castSucc).inv_mem hsuf_u) hsuf_u'
            -- Since `rev (s_seq t) j₀ : K (s_seq t) ⊓ G_{j₀} ≤ G_{j₀+1}`, this product lies in `G_{j₀+1}`!
            have hmem_succ : (seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                seriesSuffix ser.sub σ (encCoord B u' t) k ∈ ser.sub j₀.succ :=
              hrev ⟨hcoset, hmem_G⟩
            have hmk_suf : ∀ (c' : ∀ j : Fin ser.len, ser.layer j),
                (QuotientGroup.mk ⟨seriesSuffix ser.sub σ c' k,
                  seriesSuffix_mem ser.sub ser.antitone σ c' j₀.castSucc⟩ : ser.layer j₀) = c' j₀ := by
              intro c'
              have hstep := seriesSuffix_step ser.sub σ c' j₀
              have htail : seriesSuffix ser.sub σ c' (k + 1) ∈ ser.sub j₀.succ :=
                seriesSuffix_mem ser.sub ser.antitone σ c' j₀.succ
              rw [← mk_quotientSection ((ser.sub j₀.succ).subgroupOf (ser.sub j₀.castSucc)) (c' j₀),
                QuotientGroup.eq]
              change (seriesSuffix ser.sub σ c' k)⁻¹ * (σ j₀ (c' j₀)).1 ∈ ser.sub j₀.succ
              rw [show (seriesSuffix ser.sub σ c' k)⁻¹ * (σ j₀ (c' j₀)).1 =
                (seriesSuffix ser.sub σ c' (k + 1))⁻¹ by
                change seriesSuffix ser.sub σ c' k =
                  (σ j₀ (c' j₀)).1 * seriesSuffix ser.sub σ c' (k + 1) at hstep
                rw [hstep]; group]
              exact (ser.sub j₀.succ).inv_mem htail
            rw [← hmk_suf (encCoord B u t), ← hmk_suf (encCoord B u' t), QuotientGroup.eq]
            exact hmem_succ
          have hj₀_eq : u j₀ = u' j₀ := by
            funext r
            by_contra hne
            apply hs_good
            refine ⟨j₀, r, fun i => u' j₀ r i - u j₀ r i, ?_, fun t hrev => ?_⟩
            · intro h0; apply hne; funext i
              exact (sub_eq_zero.mp (congrFun h0 i)).symm
            · have h1 := congrFun (Equiv.injective (φ j₀).symm (hrev_eq t hrev)) r
              have hsub : ∑ i : Fin (kj j₀), (u' j₀ r i - u j₀ r i) * B j₀ r t i =
                  (∑ i : Fin (kj j₀), u' j₀ r i * B j₀ r t i) -
                  (∑ i : Fin (kj j₀), u j₀ r i * B j₀ r t i) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
              rw [hsub, h1, sub_self]
          intro j hj
          by_cases hlt : j.val < k
          · exact hprev j hlt
          · have : j = j₀ := Fin.ext (by show j.val = k; omega)
            rw [this]; exact hj₀_eq
      have hu_all : u = u' := funext fun j => hu_eq ser.len le_rfl j j.isLt
      have ha1 : a₁ = b₁ := Fin.castLE_injective hM₁_le_U (eU.injective hu_all)
      rw [ha1]
    haveI : Nonempty (Fin M₁) := ⟨⟨0, max_one_floor_rpow_pos n R₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, max_one_floor_rpow_pos n R₂⟩⟩
    let dec : (Fin n → Σ s : S, G ⧸ K s) → Fin M₁ × Fin M₂ :=
      Function.invFun (fun p => fun t => detCosetOut K (f₁ p.1 t, f₂ p.2 t))
    refine ⟨f₁, f₂, dec, fun m₁ m₂ => ?_⟩
    have herr : macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ = 0 := by
      unfold macMsgPairError
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · have hex : ∃ t : Fin n, y t ≠ detCosetOut K (f₁ m₁ t, f₂ m₂ t) := by
          by_contra hall; push Not at hall
          apply hy; rw [funext hall]; exact Function.leftInverse_invFun hinj (m₁, m₂)
        obtain ⟨t₀, ht₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [W, detCosetMAC, ht₀])
      · rfl
    rw [herr]; exact hε.le
  -- Conclude `switchingRegion c ⊆ closure (macMaxErrorRegion W)`
  rintro ⟨r₁, r₂⟩ ⟨hr₁0, hr₂0, Q, hr₁Q, hr₂Q⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r₁' := if r₁ = 0 then 0 else max 0 (r₁ - ε / 2)
  let r₂' := if r₂ = 0 then 0 else max 0 (r₂ - ε / 2)
  have hr₁'_ach : r₁' = 0 ∨ r₁' < expectedRate c Q := by
    dsimp only [r₁']; split_ifs with h0
    · exact Or.inl rfl
    · right; have : 0 < r₁ := lt_of_le_of_ne hr₁0 (Ne.symm h0); exact max_lt (by linarith) (by linarith)
  have hr₂'_ach : r₂' = 0 ∨ r₂' < shannonEntropy Q := by
    dsimp only [r₂']; split_ifs with h0
    · exact Or.inl rfl
    · right; have : 0 < r₂ := lt_of_le_of_ne hr₂0 (Ne.symm h0); exact max_lt (by linarith) (by linarith)
  have hr₁'0 : 0 ≤ r₁' := by dsimp only [r₁']; split_ifs; exact le_rfl; exact le_max_left _ _
  have hr₂'0 : 0 ≤ r₂' := by dsimp only [r₂']; split_ifs; exact le_rfl; exact le_max_left _ _
  refine ⟨(r₁', r₂'), hach_strict Q r₁' r₂' hr₁'0 hr₂'0 hr₁'_ach hr₂'_ach, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · dsimp only [r₁']; split_ifs with h0
    · simpa [h0] using hε
    · rw [abs_lt]
      have hle : max (0 : ℝ) (r₁ - ε / 2) ≤ r₁ := max_le hr₁0 (by linarith)
      have hge : r₁ - ε / 2 ≤ max (0 : ℝ) (r₁ - ε / 2) := le_max_right _ _
      constructor <;> linarith
  · dsimp only [r₂']; split_ifs with h0
    · simpa [h0] using hε
    · rw [abs_lt]
      have hle : max (0 : ℝ) (r₂ - ε / 2) ≤ r₂ := max_le hr₂0 (by linarith)
      have hge : r₂ - ε / 2 ≤ max (0 : ℝ) (r₂ - ε / 2) := le_max_right _ _
      constructor <;> linarith

end DetCosetChief

/-! ### 3. Corollary 1: Regular sd-MACs with `|X₁| ≤ 5` -/

section SmallSdMac

/-- A deterministic two-user MAC `W` with output map `g : X₁ × S → Y`. -/
def IsDetMac {X₁ S Y : Type*} [Fintype X₁] [Fintype S] [Fintype Y] [DecidableEq Y]
    (W : DMC (X₁ × S) Y) (g : X₁ × S → Y) : Prop :=
  ∀ x y, W.trans x y = if y = g x then 1 else 0

/-- A regular seminoisy deterministic MAC (Ahlswede–Cai 2002):
    `W` is deterministic with output map `g : X₁ × S → Y` that reveals `s : S` noiselessly
    (`g(x₁, s₁) = g(x₂, s₂) → s₁ = s₂`), and for every `s : S`, all nonempty fibers
    `{ x : X₁ | g(x, s) = y }` have equal cardinality. -/
def IsRegularSdMac {X₁ S Y : Type*} [Fintype X₁] [Fintype S] [Fintype Y] [DecidableEq Y]
    (W : DMC (X₁ × S) Y) (g : X₁ × S → Y) : Prop :=
  IsDetMac W g ∧
  (∀ x₁ x₂ s₁ s₂, g (x₁, s₁) = g (x₂, s₂) → s₁ = s₂) ∧
  (∀ s : S, ∀ x₁ x₂ : X₁,
    (Finset.univ.filter (fun x : X₁ => g (x, s) = g (x₁, s))).card =
    (Finset.univ.filter (fun x : X₁ => g (x, s) = g (x₂, s))).card)

/-- Helper: for a deterministic MAC with output `g`, `macMsgPairError` is 0 or 1. -/
private lemma macMsgPairError_det {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    {n M₁ M₂ : ℕ} (W : DMC (A × B) C) (g : A × B → C) (hW : IsDetMac W g)
    (fa : Fin M₁ → Fin n → A) (fb : Fin M₂ → Fin n → B) (d : (Fin n → C) → Fin M₁ × Fin M₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    macMsgPairError W n M₁ M₂ fa fb d m₁ m₂ =
      if d (fun i => g (fa m₁ i, fb m₂ i)) ≠ (m₁, m₂) then 1 else 0 := by
  unfold macMsgPairError
  rw [Finset.sum_eq_single (fun i => g (fa m₁ i, fb m₂ i))]
  · split_ifs
    · exact Finset.prod_eq_one fun i _ => by rw [hW]; simp
    · rfl
  · intro y _ hy
    split_ifs
    · have hex : ∃ i, y i ≠ g (fa m₁ i, fb m₂ i) := by
        by_contra h; push Not at h; exact hy (funext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hW]; simp [hi])
    · rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Output-relabeling invariance for deterministic MACs:**
    If `W₁` (on `X₁ × S → Y₁`, output `g₁`) and `W₂` (on `X₁' × S → Y₂`, output `g₂`) are
    deterministic MACs related by a bijection `e : X₁ ≃ X₁'` preserving the collision relation
    `g₁ (x, s) = g₁ (x', s') ↔ g₂ (e x, s) = g₂ (e x', s')`, then their maximal-error and
    average-error capacity regions coincide. -/
theorem det_mac_relabel_eq {X₁ X₁' S Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₁'] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq Y₁] [DecidableEq Y₂] [Nonempty Y₁] [Nonempty Y₂]
    (W₁ : DMC (X₁ × S) Y₁) (g₁ : X₁ × S → Y₁) (hW₁ : IsDetMac W₁ g₁)
    (W₂ : DMC (X₁' × S) Y₂) (g₂ : X₁' × S → Y₂) (hW₂ : IsDetMac W₂ g₂)
    (e : X₁ ≃ X₁')
    (hrel : ∀ x x' s s', g₁ (x, s) = g₁ (x', s') ↔ g₂ (e x, s) = g₂ (e x', s')) :
    macMaxErrorRegion W₁ = macMaxErrorRegion W₂ ∧
    macOperationalRegion W₁ = macOperationalRegion W₂ := by
  classical
  -- Construct maps `φ : Y₁ → Y₂` and `ψ : Y₂ → Y₁` inverting each other on the images of `g₁, g₂`!
  let φ : Y₁ → Y₂ := fun y =>
    if h : ∃ p : X₁ × S, g₁ p = y then g₂ (e (Classical.choose h).1, (Classical.choose h).2)
    else Classical.arbitrary Y₂
  let ψ : Y₂ → Y₁ := fun y =>
    if h : ∃ p : X₁ × S, g₂ (e p.1, p.2) = y then g₁ (Classical.choose h)
    else Classical.arbitrary Y₁
  have hφ : ∀ x s, φ (g₁ (x, s)) = g₂ (e x, s) := by
    intro x s
    have hex : ∃ p : X₁ × S, g₁ p = g₁ (x, s) := ⟨(x, s), rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    exact (hrel _ x _ s).mp (Classical.choose_spec hex)
  have hψ : ∀ x s, ψ (g₂ (e x, s)) = g₁ (x, s) := by
    intro x s
    have hex : ∃ p : X₁ × S, g₂ (e p.1, p.2) = g₂ (e x, s) := ⟨(x, s), rfl⟩
    simp only [ψ, hex, ↓reduceDIte]
    exact (hrel _ x _ s).mpr (Classical.choose_spec hex)
  -- Error-preserving code transport in both directions
  have htrans₁₂ : ∀ {n M₁ M₂ : ℕ} (f₁ : Fin M₁ → Fin n → X₁) (f₂ : Fin M₂ → Fin n → S)
      (dec : (Fin n → Y₁) → Fin M₁ × Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂),
      macMsgPairError W₂ n M₁ M₂ (fun m i => e (f₁ m i)) f₂ (fun y => dec (fun i => ψ (y i))) m₁ m₂ =
      macMsgPairError W₁ n M₁ M₂ f₁ f₂ dec m₁ m₂ := by
    intro n M₁ M₂ f₁ f₂ dec m₁ m₂
    rw [macMsgPairError_det W₂ g₂ hW₂, macMsgPairError_det W₁ g₁ hW₁]
    have hcomp : (fun i => ψ (g₂ (e (f₁ m₁ i), f₂ m₂ i))) = fun i => g₁ (f₁ m₁ i, f₂ m₂ i) :=
      funext fun i => hψ (f₁ m₁ i) (f₂ m₂ i)
    rw [hcomp]
  have htrans₂₁ : ∀ {n M₁ M₂ : ℕ} (f₁ : Fin M₁ → Fin n → X₁') (f₂ : Fin M₂ → Fin n → S)
      (dec : (Fin n → Y₂) → Fin M₁ × Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂),
      macMsgPairError W₁ n M₁ M₂ (fun m i => e.symm (f₁ m i)) f₂ (fun y => dec (fun i => φ (y i))) m₁ m₂ =
      macMsgPairError W₂ n M₁ M₂ f₁ f₂ dec m₁ m₂ := by
    intro n M₁ M₂ f₁ f₂ dec m₁ m₂
    rw [macMsgPairError_det W₁ g₁ hW₁, macMsgPairError_det W₂ g₂ hW₂]
    have hcomp : (fun i => φ (g₁ (e.symm (f₁ m₁ i), f₂ m₂ i))) = fun i => g₂ (f₁ m₁ i, f₂ m₂ i) :=
      funext fun i => by rw [hφ, Equiv.apply_symm_apply]
    rw [hcomp]
  constructor
  · ext ⟨R₁, R₂⟩
    simp only [macMaxErrorRegion, Set.mem_setOf_eq, IsMacMaxErrorAchievable]
    constructor
    · rintro ⟨h1, h2, hach⟩
      refine ⟨h1, h2, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hach ε hε
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
      exact ⟨fun m i => e (f₁ m i), f₂, fun y => dec (fun i => ψ (y i)),
        fun m₁ m₂ => by rw [htrans₁₂]; exact herr m₁ m₂⟩
    · rintro ⟨h1, h2, hach⟩
      refine ⟨h1, h2, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hach ε hε
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
      exact ⟨fun m i => e.symm (f₁ m i), f₂, fun y => dec (fun i => φ (y i)),
        fun m₁ m₂ => by rw [htrans₂₁]; exact herr m₁ m₂⟩
  · -- Same for `macOperationalRegion` (average error is the average of `macMsgPairError`)
    have havg_eq : { r : ℝ × ℝ | IsMACAchievable W₁ r.1 r.2 } =
        { r : ℝ × ℝ | IsMACAchievable W₂ r.1 r.2 } := by
      ext ⟨R₁, R₂⟩
      simp only [Set.mem_setOf_eq, IsMACAchievable]
      constructor
      · rintro ⟨h1, h2, hach⟩
        refine ⟨h1, h2, fun δ hδ => ?_⟩
        obtain ⟨N, hN⟩ := hach δ hδ
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
        refine ⟨fun m i => e (f₁ m i), f₂, fun y => dec (fun i => ψ (y i)), ?_⟩
        convert herr using 1
        unfold macAvgError
        split_ifs
        · rfl
        · congr 1
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => htrans₁₂ _ _ _ m₁ m₂
      · rintro ⟨h1, h2, hach⟩
        refine ⟨h1, h2, fun δ hδ => ?_⟩
        obtain ⟨N, hN⟩ := hach δ hδ
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
        refine ⟨fun m i => e.symm (f₁ m i), f₂, fun y => dec (fun i => φ (y i)), ?_⟩
        convert herr using 1
        unfold macAvgError
        split_ifs
        · rfl
        · congr 1
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => htrans₂₁ _ _ _ m₁ m₂
    unfold macOperationalRegion
    rw [havg_eq]

/-- Helper for `|X₁| = 4`: every regular partition of `ZMod 2 × ZMod 2` into equal-size fibers
    coincides with the coset partition of a subgroup of `Multiplicative (ZMod 2 × ZMod 2)`. -/
private lemma regular_partition_four_is_subgroup
    (f : Multiplicative (ZMod 2 × ZMod 2) → Fin 4)
    (hreg : ∀ x₁ x₂,
      (Finset.univ.filter (fun x => f x = f x₁)).card =
      (Finset.univ.filter (fun x => f x = f x₂)).card) :
    ∃ K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      ∀ x y, f x = f y ↔ (QuotientGroup.mk x : Multiplicative (ZMod 2 × ZMod 2) ⧸ K) = QuotientGroup.mk y := by
  classical
  -- Look at the fiber of `1 = ofAdd (0, 0)`: its size `k` divides `4`, so `k ∈ {1, 2, 4}`!
  let F₁ : Finset (Multiplicative (ZMod 2 × ZMod 2)) := Finset.univ.filter (fun x => f x = f 1)
  have h1_mem : (1 : Multiplicative (ZMod 2 × ZMod 2)) ∈ F₁ := by simp [F₁]
  have hF₁_pos : 0 < F₁.card := Finset.card_pos.mpr ⟨1, h1_mem⟩
  have hF₁_le4 : F₁.card ≤ 4 := by
    calc F₁.card ≤ Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) := Finset.card_le_univ _
      _ = 4 := by decide
  -- Case split on `F₁.card`:
  -- If `F₁.card = 1`: `f` is injective, take `K = ⊥`.
  -- If `F₁.card = 4`: `f` is constant, take `K = ⊤`.
  -- If `F₁.card = 2`: `F₁ = {1, a}` for a unique `a ≠ 1`, take `K = Subgroup.zpowers a` (since `a^2 = 1`, `K = {1, a}`!),
  --   and the remaining 2 elements `{b, c}` must form the other fiber of size 2, which is the other coset `b K`!
  -- Wait: can `F₁.card = 3`? No! Because any `y ∉ F₁` has fiber of size `3` disjoint from `F₁`, so `3 + 3 = 6 ≤ 4`, impossible!
  have hne3 : F₁.card ≠ 3 := by
    intro h3
    have hex : ∃ y, y ∉ F₁ := by
      by_contra hall; push Not at hall
      have : F₁ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hc : F₁.card = 4 := by rw [this, Finset.card_univ]; decide
      omega
    obtain ⟨y, hy⟩ := hex
    let Fy := Finset.univ.filter (fun x => f x = f y)
    have hdisj : Disjoint F₁ Fy := by
      rw [Finset.disjoint_left]
      intro x hx1 hxy
      simp only [F₁, Fy, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hxy hy
      exact hy (hxy.symm.trans hx1)
    have hFy_card : Fy.card = 3 := (hreg y 1).trans h3
    have hunion : (F₁ ∪ Fy).card ≤ 4 := by
      calc (F₁ ∪ Fy).card ≤ Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) := Finset.card_le_univ _
        _ = 4 := by decide
    rw [Finset.card_union_of_disjoint hdisj, h3, hFy_card] at hunion
    omega
  by_cases h1 : F₁.card = 1
  · refine ⟨⊥, fun x y => ?_⟩
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro hxy
      have hcard : (Finset.univ.filter (fun z => f z = f x)).card = 1 := (hreg x 1).trans h1
      rw [Finset.card_eq_one] at hcard
      obtain ⟨z₀, hz₀⟩ := hcard
      have hx : x ∈ ({z₀} : Finset _) := hz₀ ▸ by simp
      have hy : y ∈ ({z₀} : Finset _) := hz₀ ▸ by simp [hxy]
      simp only [Finset.mem_singleton] at hx hy
      exact hx.trans hy.symm
    · intro hxy; rw [hxy]
  · by_cases h4 : F₁.card = 4
    · refine ⟨⊤, fun x y => ?_⟩
      simp only [QuotientGroup.eq, Subgroup.mem_top, iff_true]
      have hall : F₁ = Finset.univ := Finset.eq_univ_of_card F₁ (by rw [h4]; decide)
      have hx_mem : x ∈ F₁ := hall.symm ▸ Finset.mem_univ x
      have hy_mem : y ∈ F₁ := hall.symm ▸ Finset.mem_univ y
      have hx : f x = f 1 := (Finset.mem_filter.mp hx_mem).2
      have hy : f y = f 1 := (Finset.mem_filter.mp hy_mem).2
      exact hx.trans hy.symm
    · have h2 : F₁.card = 2 := by omega
      -- `F₁` has size 2 and contains `1`, so `F₁ = {1, a}` for some `a ≠ 1`.
      have hex_a : ∃ a ∈ F₁, a ≠ 1 := by
        by_contra hall; push Not at hall
        have hsub : F₁ ⊆ {1} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨a, haF₁, ha_ne1⟩ := hex_a
      -- `K = {1, a}` is a subgroup because `a * a = 1` in `Multiplicative (ZMod 2 × ZMod 2)`!
      have ha2 : a * a = 1 :=
        (show ∀ z : Multiplicative (ZMod 2 × ZMod 2), z * z = 1 by decide) a
      let K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
        { carrier := { x | x = 1 ∨ x = a }
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro x y (rfl | rfl) (rfl | rfl) <;> simp [ha2]
          inv_mem' := by
            rintro x (rfl | rfl)
            · exact Or.inl inv_one
            · right; exact inv_eq_of_mul_eq_one_right ha2 }
      have hF₁_eq : ∀ x, x ∈ F₁ ↔ x ∈ K := by
        have hsub : ({1, a} : Finset _) ⊆ F₁ := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1_mem
          · rw [Finset.mem_singleton.mp hx']; exact haF₁
        have hpair_card : ({1, a} : Finset (Multiplicative (ZMod 2 × ZMod 2))).card = 2 :=
          Finset.card_pair ha_ne1.symm
        have heq_set : ({1, a} : Finset _) = F₁ := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro x; rw [← heq_set]; simp [K]
      -- The complement `F₁ᶜ` has size 2; since every fiber has size 2, `f` is constant on `F₁ᶜ`!
      have hcompl_const : ∀ x y, x ∉ F₁ → y ∉ F₁ → f x = f y := by
        intro x y hx hy
        let Fx := Finset.univ.filter (fun z => f z = f x)
        have hFx_card : Fx.card = 2 := (hreg x 1).trans h2
        have hFx_sub : Fx ⊆ F₁ᶜ := by
          intro z hz
          simp only [Finset.mem_compl, F₁, Fx, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          intro h1z
          exact hx (by simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact hz.symm.trans h1z)
        have hc_card : F₁ᶜ.card = 2 := by
          rw [Finset.card_compl, h2]; decide
        have hFx_eq : Fx = F₁ᶜ := Finset.eq_of_subset_of_card_le hFx_sub (by omega)
        have hy_mem : y ∈ Fx := hFx_eq.symm ▸ Finset.mem_compl.mpr hy
        exact ((Finset.mem_filter.mp hy_mem).2).symm
      refine ⟨K, fun x y => ?_⟩
      rw [QuotientGroup.eq]
      -- Since `K` has index 2 in a 4-element group, `x⁻¹ * y ∈ K ↔ (x ∈ K ↔ y ∈ K)`!
      have hidx2 : x⁻¹ * y ∈ K ↔ (x ∈ K ↔ y ∈ K) := by
        constructor
        · intro hxy
          constructor
          · intro hx; simpa using K.mul_mem hx hxy
          · intro hy; have := K.mul_mem hy (K.inv_mem hxy); simpa [mul_assoc] using this
        · intro hiff
          by_cases hx : x ∈ K
          · exact K.mul_mem (K.inv_mem hx) (hiff.mp hx)
          · have hy : y ∉ K := fun hy' => hx (hiff.mpr hy')
            -- Both `x, y ∈ Kᶜ`; since `|Kᶜ| = 2` and `x * K` has size 2 disjoint from `K`, `x * K = Kᶜ`, so `y ∈ x * K`!
            have hK_card : (Finset.univ.filter (fun z => z ∈ K)).card = 2 := by
              have : Finset.univ.filter (fun z => z ∈ K) = F₁ := by ext z; simp [hF₁_eq z]
              rw [this, h2]
            have hxK_card : (Finset.univ.filter (fun z => x⁻¹ * z ∈ K)).card = 2 := by
              have hbij : (Finset.univ.filter (fun z => x⁻¹ * z ∈ K)).card =
                  (Finset.univ.filter (fun z => z ∈ K)).card := by
                refine Finset.card_bij (fun z _ => x⁻¹ * z) ?_ ?_ ?_
                · intro z hz; simpa using hz
                · intro z₁ _ z₂ _ h; exact mul_left_cancel h
                · intro w hw; exact ⟨x * w, by simpa using hw, by simp⟩
              rw [hbij, hK_card]
            have hxK_sub : Finset.univ.filter (fun z => x⁻¹ * z ∈ K) ⊆ F₁ᶜ := by
              intro z hz
              simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              intro hz1
              have hzK : z ∈ K := (hF₁_eq z).mp hz1
              have hxK : x ∈ K := by
                have := K.mul_mem hzK (K.inv_mem hz)
                simpa [mul_assoc] using this
              exact hx hxK
            have hc_card : F₁ᶜ.card = 2 := by rw [Finset.card_compl, h2]; decide
            have hxK_eq : Finset.univ.filter (fun z => x⁻¹ * z ∈ K) = F₁ᶜ :=
              Finset.eq_of_subset_of_card_le hxK_sub (by omega)
            have hy_mem : y ∈ Finset.univ.filter (fun z => x⁻¹ * z ∈ K) :=
              hxK_eq.symm ▸ Finset.mem_compl.mpr (mt (hF₁_eq y).mp hy)
            exact (Finset.mem_filter.mp hy_mem).2
      rw [hidx2, ← hF₁_eq x, ← hF₁_eq y]
      constructor
      · intro hxy
        simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hxy]
      · intro hiff
        by_cases hx : x ∈ F₁
        · have hy := hiff.mp hx
          exact ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
        · exact hcompl_const x y hx (fun hy => hx (hiff.mpr hy))

/-- **Corollary 1 (Regular sd-MACs with `|X₁| ≤ 5`):**
    Every regular seminoisy deterministic MAC `W` with `1 ≤ |X₁| ≤ 5` satisfies
    `cl C_max(W) = C_avg(W)`. -/
theorem regularSdMac_card_le_five {X₁ S Y : Type*}
    [Fintype X₁] [Fintype S] [Fintype Y] [DecidableEq Y] [DecidableEq S]
    [Nonempty X₁] [Nonempty S] [Nonempty Y]
    (W : DMC (X₁ × S) Y) (g : X₁ × S → Y) (hreg : IsRegularSdMac W g)
    (hcard : Fintype.card X₁ ≤ 5) :
    closure (macMaxErrorRegion W) = macOperationalRegion W := by
  classical
  obtain ⟨hdet, hrevS, hfib⟩ := hreg
  have hpos : 1 ≤ Fintype.card X₁ := Fintype.card_pos
  -- Helper for prime `p` (`2, 3, 5`) and `p = 1`: every regular partition has fiber size `1` or `|X₁|`
  have hprime_case : ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
      (e : X₁ ≃ G), (∀ s : S, ∃ K : Subgroup G,
        ∀ x y : X₁, g (x, s) = g (y, s) ↔
          (QuotientGroup.mk (e x) : G ⧸ K) = QuotientGroup.mk (e y)) →
      closure (macMaxErrorRegion W) = macOperationalRegion W := by
    intro G _ _ _ e hK
    choose K hKspec using hK
    have hrel : ∀ x x' s s', g (x, s) = g (x', s') ↔
        detCosetOut K (e x, s) = detCosetOut K (e x', s') := by
      intro x x' s s'
      constructor
      · intro h
        have hs : s = s' := hrevS x x' s s' h
        subst hs
        simp only [detCosetOut, Sigma.mk.injEq, heq_eq_eq, true_and]
        exact (hKspec s x x').mp h
      · intro h
        have hs : s = s' := congrArg Sigma.fst h
        subst hs
        simp only [detCosetOut, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact (hKspec s x x').mpr h
    haveI : Nonempty (Σ s : S, G ⧸ K s) := ⟨⟨Classical.arbitrary S, QuotientGroup.mk 1⟩⟩
    have hdet_coset : IsDetMac (detCosetMAC K) (detCosetOut K) := fun _ _ => rfl
    obtain ⟨hmax_eq, havg_eq⟩ := det_mac_relabel_eq W g hdet (detCosetMAC K) (detCosetOut K) hdet_coset e hrel
    rw [hmax_eq, havg_eq]
    obtain ⟨h1, h2⟩ := detCosetSwitching_solvable_subgroup K
    rw [h1, h2]
  -- Helper: if `Fintype.card X₁` is `1` or prime, every regular fiber has size `1` or `|X₁|`
  have hprime_sub : ∀ (p : ℕ), p = 1 ∨ Nat.Prime p → Fintype.card X₁ = p →
      closure (macMaxErrorRegion W) = macOperationalRegion W := by
    intro p hp hcp
    let G := Multiplicative (ZMod p)
    haveI : NeZero p := ⟨by rcases hp with rfl | hp'; norm_num; exact hp'.ne_zero⟩
    let e : X₁ ≃ G := Fintype.equivOfCardEq (by rw [hcp]; simp [G, ZMod.card])
    refine hprime_case G e fun s => ?_
    let x₀ : X₁ := Classical.arbitrary X₁
    let F₀ := Finset.univ.filter (fun x : X₁ => g (x, s) = g (x₀, s))
    -- `F₀.card ∣ Fintype.card X₁`: partition `X₁` into nonempty fibers of equal cardinality `F₀.card`
    have hdvd : F₀.card ∣ p := by
      let imgs := Finset.univ.image (fun x : X₁ => g (x, s))
      have hsum : ∑ y ∈ imgs, (Finset.univ.filter (fun x : X₁ => g (x, s) = y)).card = Fintype.card X₁ := by
        rw [← Finset.card_biUnion]
        · convert Finset.card_univ; ext x; simp [imgs]
        · intro y₁ _ y₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have heq : ∀ y ∈ imgs, (Finset.univ.filter (fun x : X₁ => g (x, s) = y)).card = F₀.card := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact hfib s x x₀
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, hcp] at hsum
      exact ⟨imgs.card, by linarith⟩
    have hcases : F₀.card = 1 ∨ F₀.card = p := by
      rcases hp with rfl | hp'
      · exact Or.inl (Nat.dvd_one.mp hdvd)
      · exact (Nat.dvd_prime hp').mp hdvd
    rcases hcases with h1 | hp_eq
    · refine ⟨⊥, fun x y => ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one, Equiv.apply_eq_iff_eq]
      constructor
      · intro hxy
        have hc : (Finset.univ.filter (fun z : X₁ => g (z, s) = g (x, s))).card = 1 :=
          (hfib s x x₀).trans h1
        rw [Finset.card_eq_one] at hc
        obtain ⟨z₀, hz₀⟩ := hc
        have hx : x ∈ ({z₀} : Finset _) := hz₀ ▸ by simp
        have hy : y ∈ ({z₀} : Finset _) := hz₀ ▸ by simp [hxy]
        simp only [Finset.mem_singleton] at hx hy
        exact hx.trans hy.symm
      · intro hxy; rw [hxy]
    · refine ⟨⊤, fun x y => ?_⟩
      simp only [QuotientGroup.eq, Subgroup.mem_top, iff_true]
      have hall : F₀ = Finset.univ := Finset.eq_univ_of_card F₀ (by rw [hp_eq, hcp])
      have hx_mem : x ∈ F₀ := hall.symm ▸ Finset.mem_univ x
      have hy_mem : y ∈ F₀ := hall.symm ▸ Finset.mem_univ y
      have hx : g (x, s) = g (x₀, s) := (Finset.mem_filter.mp hx_mem).2
      have hy : g (y, s) = g (x₀, s) := (Finset.mem_filter.mp hy_mem).2
      exact hx.trans hy.symm
  -- Split on `Fintype.card X₁ ∈ {1, 2, 3, 4, 5}`
  have hcases : Fintype.card X₁ = 1 ∨ Fintype.card X₁ = 2 ∨ Fintype.card X₁ = 3 ∨
      Fintype.card X₁ = 4 ∨ Fintype.card X₁ = 5 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h5
  · exact hprime_sub 1 (Or.inl rfl) h1
  · exact hprime_sub 2 (Or.inr Nat.prime_two) h2
  · exact hprime_sub 3 (Or.inr Nat.prime_three) h3
  · -- `|X₁| = 4`: identify `X₁ ≃ Multiplicative (ZMod 2 × ZMod 2)`
    let G := Multiplicative (ZMod 2 × ZMod 2)
    let e : X₁ ≃ G := Fintype.equivOfCardEq (by rw [h4]; decide)
    refine hprime_case G e fun s => ?_
    -- Map outputs `g (e.symm x, s)` into `Fin 4` via `Fintype.equivFin` on the image
    let imgs := Finset.univ.image (fun x : G => g (e.symm x, s))
    have himgs_le : imgs.card ≤ 4 := by
      calc imgs.card ≤ (Finset.univ : Finset G).card := Finset.card_image_le
        _ = 4 := by decide
    let eImg : imgs ≃ Fin imgs.card := Fintype.equivFinOfCardEq (Fintype.card_coe imgs)
    let f : G → Fin 4 := fun x =>
      Fin.castLE himgs_le (eImg ⟨g (e.symm x, s), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    have hf_iff : ∀ a b : G, f a = f b ↔ g (e.symm a, s) = g (e.symm b, s) := by
      intro a b
      constructor
      · intro h
        have h1 := eImg.injective (Fin.castLE_injective himgs_le h)
        exact congrArg Subtype.val h1
      · intro h
        dsimp only [f]; congr 2; exact Subtype.ext h
    have hf_reg : ∀ a b : G,
        (Finset.univ.filter (fun z : G => f z = f a)).card =
        (Finset.univ.filter (fun z : G => f z = f b)).card := by
      intro a b
      have hcard_e : ∀ c : G,
          (Finset.univ.filter (fun z : G => f z = f c)).card =
          (Finset.univ.filter (fun x : X₁ => g (x, s) = g (e.symm c, s))).card := by
        intro c
        refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact (hf_iff z c).mp hz
        · intro z₁ _ z₂ _ h; exact e.symm.injective h
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨e x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf_iff,
            Equiv.symm_apply_apply]; exact hx, Equiv.symm_apply_apply e x⟩
      rw [hcard_e a, hcard_e b]
      exact hfib s (e.symm a) (e.symm b)
    obtain ⟨K, hK⟩ := regular_partition_four_is_subgroup f hf_reg
    exact ⟨K, fun x y => by rw [← Equiv.symm_apply_apply e x, ← Equiv.symm_apply_apply e y,
      ← hf_iff, hK, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  · exact hprime_sub 5 (Or.inr Nat.prime_five) h5

end SmallSdMac

end InfoTheory.PaperProofs.MacMaxErrorSwitching
