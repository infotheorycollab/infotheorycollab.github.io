import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Model

/-!
# Lemma 1 (`lem:prelim`): Round-1 Privacy, Universal Rate Bounds, and Coalition Chaining

Formalizes all three parts of Lemma 1 in `main.tex`:
1. Round-1 privacy: `I(W_{H_C}; X_{[K]} | D_C) = 0` and `H(W_{H_C} | X_{[K]}, D_C) = (K - |C|) L`.
2. Individual determinacy `H(W_i | X_i, Z_i) = 0` and universal bounds
   `R_1 ≥ 1`, `R_2 ≥ 1 / (U - T)`, `∑_{e ∈ E_C} R_e ≥ K - |C|`.
3. Coalition chaining: security for all `|C| ≤ T` iff security for all maximal `|C| = T`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

namespace SecAggScheme

variable {K U T : ℕ} {H : Hypergraph K} (S : SecAggScheme H U T)

/-- Marginal distribution on each primitive coordinate. -/
noncomputable def primDist : ∀ i : PrimIdx H, ProbDist (S.PrimCoord i)
  | Sum.inl _ => ProbDist.uniform (α := Fin S.L → S.F)
  | Sum.inr e => S.keyDist e

lemma dist_eq_piDist : S.dist = piDist S.primDist := rfl

/-! ### Helper Entropies of Inputs and Subset Sums -/

/-- `H_q(W_A) = |A| * L`. -/
lemma Hq_WSet (A : Finset (Fin K)) : Hq S.q S.dist (S.WSet A) = (A.card : ℝ) * (S.L : ℝ) := by
  let Sidx : Finset (PrimIdx H) := A.image Sum.inl
  let e : (∀ i : ↥Sidx, S.PrimCoord i.1) ≃ (∀ _ : ↥A, Fin S.L → S.F) :=
    { toFun := fun f k => f ⟨Sum.inl k.1, Finset.mem_image_of_mem _ k.2⟩
      invFun := fun g i => by
        have hi := Finset.mem_image.mp i.2
        cases h : i.1 with
        | inl k =>
          have hk : k ∈ A := by
            rcases hi with ⟨k', hk', heq⟩
            rw [h] at heq; cases heq; exact hk'
          exact g ⟨k, hk⟩
        | inr e =>
          exfalso; rcases hi with ⟨k', _, heq⟩; rw [h] at heq; cases heq
      left_inv := fun f => by
        funext i
        cases i with | mk v hv =>
        rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
        rfl
      right_inv := fun g => by funext k; rfl }
  have hcomp : S.WSet A = e ∘ (fun (ω : S.Omega) (i : ↥Sidx) => ω i.1) := rfl
  unfold Hq H2
  rw [hcomp, ← map_comp_eq, dist_eq_piDist, piDist_map_restrict, shannonEntropy_map_equiv,
      shannonEntropy_piDist]
  have hsum : (∑ i : ↥Sidx, shannonEntropy (S.primDist i.1)) =
      (A.card : ℝ) * shannonEntropy (ProbDist.uniform (α := Fin S.L → S.F)) := by
    have h1 : ∀ i : ↥Sidx, shannonEntropy (S.primDist i.1) =
        shannonEntropy (ProbDist.uniform (α := Fin S.L → S.F)) := by
      intro i
      rcases Finset.mem_image.mp i.2 with ⟨k, _, hk⟩
      rw [← hk]; rfl
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Sidx,
      Finset.card_image_of_injective _ Sum.inl_injective, nsmul_eq_mul]
  rw [hsum, mul_div_assoc]
  unfold q
  rw [Hq_uniform_vec S.two_le_q S.L]

/-- `H_q(W_k) = L` for every user `k`. -/
lemma Hq_W (k : Fin K) : Hq S.q S.dist (S.W k) = (S.L : ℝ) := by
  let e : (∀ _ : ↥({k} : Finset (Fin K)), Fin S.L → S.F) ≃ (Fin S.L → S.F) :=
    { toFun := fun f => f ⟨k, Finset.mem_singleton_self k⟩
      invFun := fun w _ => w
      left_inv := fun f => by
        funext i
        cases i with | mk v hv =>
        have hv' : v = k := Finset.mem_singleton.mp hv
        subst hv'; rfl
      right_inv := fun _ => rfl }
  have hcomp : S.W k = e ∘ S.WSet {k} := rfl
  unfold Hq
  rw [hcomp, H2_comp_equiv]
  have h := S.Hq_WSet {k}
  unfold Hq at h
  simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h
  exact h

/-- Primitive index set for `D_C = (W_C, Z_{colludingEdges C})`. -/
def DIdx (H : Hypergraph K) (C : Finset (Fin K)) : Finset (PrimIdx H) :=
  C.image Sum.inl ∪ (Finset.univ.filter (fun e : {e // e ∈ H.edges} => ¬ Disjoint e.1 C)).image Sum.inr

/-- Primitive index set for `W_A`. -/
def WIdx (H : Hypergraph K) (A : Finset (Fin K)) : Finset (PrimIdx H) :=
  A.image Sum.inl

lemma D_eq_comp_restrict (C : Finset (Fin K)) :
    ∃ φ : (∀ i : ↥(DIdx H C), S.PrimCoord i.1) → _,
      S.D C = fun ω => φ (restrictTuple (fun i (ω : S.Omega) => ω i) (DIdx H C) ω) := by
  refine ⟨fun f =>
    (fun k => f ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2)⟩,
     fun e => f ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _
       (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩))⟩), ?_⟩
  funext ω; rfl

lemma WSet_eq_comp_restrict (A : Finset (Fin K)) :
    ∃ φ : (∀ i : ↥(WIdx H A), S.PrimCoord i.1) → _,
      S.WSet A = fun ω => φ (restrictTuple (fun i (ω : S.Omega) => ω i) (WIdx H A) ω) := by
  refine ⟨fun f k => f ⟨Sum.inl k.1, Finset.mem_image_of_mem _ k.2⟩, ?_⟩
  funext ω; rfl

/-- Helper: conditioning on empty coordinate tuple is a no-op. -/
lemma H2Cond_empty_prim {α : Type*} [Fintype α] (f : S.Omega → α) :
    H2Cond S.dist f (restrictTuple (fun i (ω : S.Omega) => ω i) ∅) = H2 S.dist f := by
  unfold H2Cond
  have h0 : H2 S.dist (restrictTuple (fun i (ω : S.Omega) => ω i) ∅) = 0 := by
    have hle := H2_le_log2_card S.dist (restrictTuple (fun i (ω : S.Omega) => ω i) ∅)
    have hge := H2_nonneg S.dist (restrictTuple (fun i (ω : S.Omega) => ω i) ∅)
    have hcard : Fintype.card (∀ i : ↥(∅ : Finset (PrimIdx H)), S.PrimCoord i.1) = 1 :=
      Fintype.card_unique
    rw [hcard] at hle; simp [log2] at hle; linarith
  have hp : H2 S.dist (fun ω => (f ω, restrictTuple (fun i (ω : S.Omega) => ω i) ∅ ω)) =
      H2 S.dist f :=
    H2_eq_of_bij S.dist _ _ (Equiv.prodUnique α (∀ i : ↥(∅ : Finset (PrimIdx H)), S.PrimCoord i.1))
      (fun _ => rfl)
  rw [h0, hp, sub_zero]

lemma H2Cond_pair_empty_prim {α β : Type*} [Fintype α] [Fintype β]
    (f : S.Omega → α) (g : S.Omega → β) :
    H2Cond S.dist f (fun ω => (g ω, restrictTuple (fun i (ω : S.Omega) => ω i) ∅ ω)) =
      H2Cond S.dist f g := by
  unfold H2Cond
  have h1 : H2 S.dist (fun ω => (f ω, (g ω, restrictTuple (fun i (ω : S.Omega) => ω i) ∅ ω))) =
      H2 S.dist (fun ω => (f ω, g ω)) :=
    H2_eq_of_bij S.dist _ _
      (Equiv.prodCongr (Equiv.refl α)
        (Equiv.prodUnique β (∀ i : ↥(∅ : Finset (PrimIdx H)), S.PrimCoord i.1)))
      (fun _ => rfl)
  have h2 : H2 S.dist (fun ω => (g ω, restrictTuple (fun i (ω : S.Omega) => ω i) ∅ ω)) =
      H2 S.dist g :=
    H2_eq_of_bij S.dist _ _ (Equiv.prodUnique β (∀ i : ↥(∅ : Finset (PrimIdx H)), S.PrimCoord i.1))
      (fun _ => rfl)
  rw [h1, h2]

/-- If `A` is disjoint from `C`, then `H_q(W_A | D_C) = |A| * L`. -/
lemma HqCond_WSet_D_of_disjoint (C A : Finset (Fin K)) (hdisj : Disjoint A C) :
    HqCond S.q S.dist (S.WSet A) (S.D C) = (A.card : ℝ) * (S.L : ℝ) := by
  have hd : Disjoint (WIdx H A) (DIdx H C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k, hk, rfl⟩
    rcases Finset.mem_union.mp hx2 with hx2a | hx2b
    · rcases Finset.mem_image.mp hx2a with ⟨k', hk', heq⟩
      cases heq
      exact Finset.disjoint_left.mp hdisj hk hk'
    · rcases Finset.mem_image.mp hx2b with ⟨e, _, heq⟩
      cases heq
  obtain ⟨φ1, hφ1⟩ := S.WSet_eq_comp_restrict A
  obtain ⟨φ2, hφ2⟩ := S.D_eq_comp_restrict C
  have hind : I2Cond S.dist (S.WSet A) (S.D C)
      (restrictTuple (fun i (ω : S.Omega) => ω i) ∅) = 0 := by
    rw [hφ1, hφ2, dist_eq_piDist]
    exact I2Cond_piDist_eq_zero S.primDist _ _ ∅
      (by rw [Finset.disjoint_iff_inter_eq_empty.mp hd]) φ1 φ2
  rw [I2Cond_eq_sub, S.H2Cond_empty_prim, S.H2Cond_pair_empty_prim] at hind
  unfold HqCond
  have heq : H2Cond S.dist (S.WSet A) (S.D C) = H2 S.dist (S.WSet A) := by linarith
  rw [heq]
  exact S.Hq_WSet A

lemma HqCond_WSet_D (C : Finset (Fin K)) :
    HqCond S.q S.dist (S.WSet (Hypergraph.honestUsers C)) (S.D C) =
      ((Hypergraph.honestUsers C).card : ℝ) * (S.L : ℝ) :=
  S.HqCond_WSet_D_of_disjoint C (Hypergraph.honestUsers C) disjoint_sdiff_self_left

/-- For any nonempty `B` disjoint from `C`, `H_q(Σ_B | D_C) = L`. -/
lemma HqCond_Sigma_D (C B : Finset (Fin K)) (hB : B.Nonempty) (hBC : Disjoint B C) :
    HqCond S.q S.dist (S.Sigma B) (S.D C) = (S.L : ℝ) := by
  obtain ⟨b₀, hb₀⟩ := hB
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  have hle : HqCond S.q S.dist (S.Sigma B) (S.D C) ≤ (S.L : ℝ) := by
    have h1 : HqCond S.q S.dist (S.Sigma B) (S.D C) ≤ Hq S.q S.dist (S.Sigma B) :=
      div_le_div_of_nonneg_right (H2Cond_le S.dist (S.Sigma B) (S.D C)) hqpos.le
    have h2 : Hq S.q S.dist (S.Sigma B) ≤ (S.L : ℝ) := Hq_vec_le S.two_le_q S.L S.dist (S.Sigma B)
    linarith
  let dec : (Fin S.L → S.F) × (∀ _ : ↥(B.erase b₀), Fin S.L → S.F) → (∀ _ : ↥B, Fin S.L → S.F) :=
    fun p k =>
      if h : k.1 = b₀ then
        fun l => p.1 l - ∑ j ∈ (B.erase b₀).attach, p.2 j l
      else p.2 ⟨k.1, Finset.mem_erase.mpr ⟨h, k.2⟩⟩
  have hdec : S.WSet B = dec ∘ (fun ω => (S.Sigma B ω, S.WSet (B.erase b₀) ω)) := by
    funext ω k l
    dsimp [WSet, Sigma, dec]
    split_ifs with h
    · subst h
      dsimp only
      have hsum : (∑ j ∈ (B.erase k.1).attach, S.W j.1 ω l) =
          ∑ j ∈ B.erase k.1, S.W j ω l := Finset.sum_attach (B.erase k.1) (fun j => S.W j ω l)
      rw [hsum, ← Finset.add_sum_erase B (fun j => S.W j ω l) k.2]
      ring
    · rfl
  have hge2 : H2Cond S.dist (S.WSet B) (S.D C) ≤
      H2Cond S.dist (S.Sigma B) (S.D C) + H2Cond S.dist (S.WSet (B.erase b₀)) (S.D C) := by
    calc H2Cond S.dist (S.WSet B) (S.D C)
      _ ≤ H2Cond S.dist (fun ω => (S.Sigma B ω, S.WSet (B.erase b₀) ω)) (S.D C) := by
          rw [hdec]; exact H2Cond_comp_left_le S.dist _ dec (S.D C)
      _ ≤ H2Cond S.dist (S.Sigma B) (S.D C) + H2Cond S.dist (S.WSet (B.erase b₀)) (S.D C) :=
          H2Cond_subadd_pair S.dist (S.Sigma B) (S.WSet (B.erase b₀)) (S.D C)
  have hge : HqCond S.q S.dist (S.WSet B) (S.D C) ≤
      HqCond S.q S.dist (S.Sigma B) (S.D C) + HqCond S.q S.dist (S.WSet (B.erase b₀)) (S.D C) := by
    unfold HqCond
    rw [← add_div]
    exact div_le_div_of_nonneg_right hge2 hqpos.le
  rw [S.HqCond_WSet_D_of_disjoint C B hBC,
      S.HqCond_WSet_D_of_disjoint C (B.erase b₀) (Disjoint.mono_left (Finset.erase_subset _ _) hBC)] at hge
  have hcard : ((B.erase b₀).card : ℝ) + 1 = (B.card : ℝ) := by
    have := Finset.card_erase_add_one hb₀
    exact_mod_cast this
  nlinarith

/-- Two distinct equal-size nonempty subsets `S₁, S₂` disjoint from `C` have conditionally
    independent sums `Σ_{S₁}` and `Σ_{S₂}` given `D_C`. -/
lemma I2Cond_Sigma_pair_eq_zero (C S₁ S₂ : Finset (Fin K))
    (h1C : Disjoint S₁ C) (h2C : Disjoint S₂ C)
    (hcard : S₁.card = S₂.card) (hne : S₁ ≠ S₂) :
    I2Cond S.dist (S.Sigma S₁) (S.Sigma S₂) (S.D C) = 0 := by
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  have h1s2 : (S₁ \ S₂).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hne (Finset.eq_of_subset_of_card_le hempty hcard.ge)
  have h2s1 : (S₂ \ S₁).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hne (Finset.eq_of_subset_of_card_le hempty hcard.le).symm
  obtain ⟨i₁, hi₁⟩ := h1s2
  obtain ⟨i₂, hi₂⟩ := h2s1
  have hi₁_in : i₁ ∈ S₁ := (Finset.mem_sdiff.mp hi₁).1
  have hi₁_not : i₁ ∉ S₂ := (Finset.mem_sdiff.mp hi₁).2
  have hi₂_in : i₂ ∈ S₂ := (Finset.mem_sdiff.mp hi₂).1
  have hi₂_not : i₂ ∉ S₁ := (Finset.mem_sdiff.mp hi₂).2
  have hi12 : i₁ ≠ i₂ := fun h => hi₁_not (h ▸ hi₂_in)
  let U := S₁ ∪ S₂
  let R := U \ {i₁, i₂}
  have hUC : Disjoint U C := Finset.disjoint_union_left.mpr ⟨h1C, h2C⟩
  have hRC : Disjoint R C := Disjoint.mono_left Finset.sdiff_subset hUC
  let dec : ((Fin S.L → S.F) × (Fin S.L → S.F)) × (∀ _ : ↥R, Fin S.L → S.F) →
      (∀ _ : ↥U, Fin S.L → S.F) :=
    fun p k =>
      if h1 : k.1 = i₁ then
        fun l => p.1.1 l - ∑ j ∈ (S₁.erase i₁).attach,
          p.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.subset_union_left (Finset.mem_of_mem_erase j.2), by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(Finset.mem_erase.mp j.2).1, fun h => hi₂_not (h ▸ Finset.mem_of_mem_erase j.2)⟩⟩⟩ l
      else if h2 : k.1 = i₂ then
        fun l => p.1.2 l - ∑ j ∈ (S₂.erase i₂).attach,
          p.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.subset_union_right (Finset.mem_of_mem_erase j.2), by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hi₁_not (h ▸ Finset.mem_of_mem_erase j.2), (Finset.mem_erase.mp j.2).1⟩⟩⟩ l
      else
        p.2 ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, by simp [h1, h2]⟩⟩
  have hdec : S.WSet U = dec ∘ (fun ω => ((S.Sigma S₁ ω, S.Sigma S₂ ω), S.WSet R ω)) := by
    funext ω k l
    dsimp [WSet, Sigma, dec]
    split_ifs with h1 h2
    · subst h1
      dsimp only
      have hsum : (∑ j ∈ (S₁.erase k.1).attach, S.W j.1 ω l) =
          ∑ j ∈ S₁.erase k.1, S.W j ω l := Finset.sum_attach (S₁.erase k.1) (fun j => S.W j ω l)
      rw [hsum, ← Finset.add_sum_erase S₁ (fun j => S.W j ω l) hi₁_in]
      ring
    · subst h2
      dsimp only
      have hsum : (∑ j ∈ (S₂.erase k.1).attach, S.W j.1 ω l) =
          ∑ j ∈ S₂.erase k.1, S.W j ω l := Finset.sum_attach (S₂.erase k.1) (fun j => S.W j ω l)
      rw [hsum, ← Finset.add_sum_erase S₂ (fun j => S.W j ω l) hi₂_in]
      ring
    · rfl
  have hge2 : H2Cond S.dist (S.WSet U) (S.D C) ≤
      H2Cond S.dist (fun ω => (S.Sigma S₁ ω, S.Sigma S₂ ω)) (S.D C) +
      H2Cond S.dist (S.WSet R) (S.D C) := by
    calc H2Cond S.dist (S.WSet U) (S.D C)
      _ ≤ H2Cond S.dist (fun ω => ((S.Sigma S₁ ω, S.Sigma S₂ ω), S.WSet R ω)) (S.D C) := by
          rw [hdec]; exact H2Cond_comp_left_le S.dist _ dec (S.D C)
      _ ≤ H2Cond S.dist (fun ω => (S.Sigma S₁ ω, S.Sigma S₂ ω)) (S.D C) +
          H2Cond S.dist (S.WSet R) (S.D C) :=
          H2Cond_subadd_pair S.dist _ _ (S.D C)
  have hpair_ge : 2 * (S.L : ℝ) ≤
      HqCond S.q S.dist (fun ω => (S.Sigma S₁ ω, S.Sigma S₂ ω)) (S.D C) := by
    have hge : HqCond S.q S.dist (S.WSet U) (S.D C) ≤
        HqCond S.q S.dist (fun ω => (S.Sigma S₁ ω, S.Sigma S₂ ω)) (S.D C) +
        HqCond S.q S.dist (S.WSet R) (S.D C) := by
      unfold HqCond; rw [← add_div]; exact div_le_div_of_nonneg_right hge2 hqpos.le
    rw [S.HqCond_WSet_D_of_disjoint C U hUC, S.HqCond_WSet_D_of_disjoint C R hRC] at hge
    have hsub : ({i₁, i₂} : Finset (Fin K)) ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.subset_union_left hi₁_in
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.subset_union_right hi₂_in
    have hcardR : (R.card : ℝ) + 2 = (U.card : ℝ) := by
      have h1 : R.card = U.card - ({i₁, i₂} : Finset (Fin K)).card := Finset.card_sdiff_of_subset hsub
      have h2 : ({i₁, i₂} : Finset (Fin K)).card = 2 := Finset.card_pair hi12
      rw [h2] at h1
      have hle : 2 ≤ U.card := by rw [← h2]; exact Finset.card_le_card hsub
      exact_mod_cast (show R.card + 2 = U.card by omega)
    nlinarith
  have hS1 := S.HqCond_Sigma_D C S₁ ⟨i₁, hi₁_in⟩ h1C
  have hS2 := S.HqCond_Sigma_D C S₂ ⟨i₂, hi₂_in⟩ h2C
  have hI_nonneg := I2Cond_nonneg S.dist (S.Sigma S₁) (S.Sigma S₂) (S.D C)
  have hI_eq : I2Cond S.dist (S.Sigma S₁) (S.Sigma S₂) (S.D C) =
      H2Cond S.dist (S.Sigma S₁) (S.D C) + H2Cond S.dist (S.Sigma S₂) (S.D C) -
      H2Cond S.dist (fun ω => (S.Sigma S₁ ω, S.Sigma S₂ ω)) (S.D C) := by
    unfold I2Cond H2Cond
    rw [H2_pair_assoc]
    ring
  have hI_le : I2Cond S.dist (S.Sigma S₁) (S.Sigma S₂) (S.D C) ≤ 0 := by
    unfold HqCond at hS1 hS2 hpair_ge
    have h1 : H2Cond S.dist (S.Sigma S₁) (S.D C) = (S.L : ℝ) * log2 S.q :=
      (div_eq_iff (ne_of_gt hqpos)).mp hS1
    have h2 : H2Cond S.dist (S.Sigma S₂) (S.D C) = (S.L : ℝ) * log2 S.q :=
      (div_eq_iff (ne_of_gt hqpos)).mp hS2
    have h3 : 2 * (S.L : ℝ) * log2 S.q ≤
        H2Cond S.dist (fun ω => (S.Sigma S₁ ω, S.Sigma S₂ ω)) (S.D C) :=
      (le_div_iff₀ hqpos).mp hpair_ge
    linarith
  linarith

/-! ### Lemma 1 Part 1: Round-1 Privacy -/

/-- **Lemma 1 Part 1 (`lem:prelim`)**: Every valid scheme satisfies
    `I_q(W_{H_C}; X_{[K]} | D_C) = 0` and `H_q(W_{H_C} | X_{[K]}, D_C) = (K - |C|) L`
    for every coalition `C` with `|C| ≤ T`. -/
theorem lem_prelim_round1_privacy (hvalid : S.IsValid) (hTU : T < U) (hUK : U < K)
    (C : Finset (Fin K)) (hC : C.card ≤ T) :
    IqCond S.q S.dist (S.WSet (Hypergraph.honestUsers C)) S.XAll (S.D C) = 0 ∧
    HqCond S.q S.dist (S.WSet (Hypergraph.honestUsers C)) (fun ω => (S.XAll ω, S.D C ω)) =
      ((K - C.card : ℕ) : ℝ) * (S.L : ℝ) := by
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  let HC := Hypergraph.honestUsers C
  have hHC_card : HC.card = K - C.card := by
    simp [HC, Hypergraph.honestUsers, Finset.card_sdiff]
  have hd_pos : 1 ≤ U - C.card := by omega
  have hd_lt : U - C.card < HC.card := by omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq (le_of_lt hd_lt)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S₁.card by omega)
  have hdiff_pos : 0 < (HC \ S₁).card := by
    rw [Finset.card_sdiff_of_subset hS₁_sub]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff_pos
  have hy_in : y ∈ HC := (Finset.mem_sdiff.mp hy).1
  have hy_not : y ∉ S₁ := (Finset.mem_sdiff.mp hy).2
  let S₂ := insert y (S₁.erase x)
  have hS₂_sub : S₂ ⊆ HC := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hy_in
    · exact hS₁_sub (Finset.mem_of_mem_erase hz')
  have hS₂_card : S₂.card = U - C.card := by
    have hy_not' : y ∉ S₁.erase x := fun h => hy_not (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hy_not', Finset.card_erase_of_mem hx, hS₁_card]
    omega
  have hS12_ne : S₁ ≠ S₂ := fun h => hy_not (h ▸ Finset.mem_insert_self y _)
  have hS₁_disj : Disjoint S₁ C := Disjoint.mono_left hS₁_sub disjoint_sdiff_self_left
  have hS₂_disj : Disjoint S₂ C := Disjoint.mono_left hS₂_sub disjoint_sdiff_self_left
  have hsec_X : ∀ (S₀ : Finset (Fin K)), S₀ ⊆ HC → S₀.card = U - C.card →
      I2Cond S.dist (S.WSet HC) S.XAll (fun ω => (S.Sigma S₀ ω, S.D C ω)) = 0 := by
    intro S₀ hS₀_sub hS₀_card
    have hdisj0 : Disjoint S₀ C := Disjoint.mono_left hS₀_sub disjoint_sdiff_self_left
    let U₁ := C ∪ S₀
    have hU₁_card : U ≤ U₁.card := by
      rw [Finset.card_union_of_disjoint hdisj0.symm, hS₀_card]; omega
    have hU₁_sdiff : U₁ \ C = S₀ := by
      rw [Finset.union_sdiff_cancel_left hdisj0.symm]
    have hsec := hvalid.2 U₁ C hU₁_card hC
    rw [hU₁_sdiff] at hsec
    unfold IqCond at hsec
    have hsec2 : I2Cond S.dist (S.WSet HC)
        (fun ω => (S.XAll ω, S.YSet U₁ U₁ hU₁_card Finset.Subset.rfl ω))
        (fun ω => (S.Sigma S₀ ω, S.D C ω)) = 0 :=
      (div_eq_zero_iff.mp hsec).resolve_right (ne_of_gt hqpos)
    have hge := I2Cond_nonneg S.dist (S.WSet HC) S.XAll (fun ω => (S.Sigma S₀ ω, S.D C ω))
    have hle : I2Cond S.dist (S.WSet HC) S.XAll (fun ω => (S.Sigma S₀ ω, S.D C ω)) ≤
        I2Cond S.dist (S.WSet HC)
          (fun ω => (S.XAll ω, S.YSet U₁ U₁ hU₁_card Finset.Subset.rfl ω))
          (fun ω => (S.Sigma S₀ ω, S.D C ω)) := by
      rw [I2Cond_eq_sub, I2Cond_eq_sub]
      have hsub := H2Cond_comp_right_le S.dist (S.WSet HC)
        (fun ω => ((S.XAll ω, S.YSet U₁ U₁ hU₁_card Finset.Subset.rfl ω), (S.Sigma S₀ ω, S.D C ω)))
        (fun p => (p.1.1, p.2))
      change H2Cond S.dist (S.WSet HC) (fun ω => ((S.XAll ω, S.YSet U₁ U₁ hU₁_card Finset.Subset.rfl ω), (S.Sigma S₀ ω, S.D C ω))) ≤
        H2Cond S.dist (S.WSet HC) (fun ω => (S.XAll ω, (S.Sigma S₀ ω, S.D C ω))) at hsub
      linarith
    linarith
  have hsec1 := hsec_X S₁ hS₁_sub hS₁_card
  have hsec2 := hsec_X S₂ hS₂_sub hS₂_card
  have hsec1_S2 : I2Cond S.dist (S.Sigma S₂) S.XAll (fun ω => (S.Sigma S₁ ω, S.D C ω)) = 0 := by
    let sumS₂ : (∀ _ : ↥HC, Fin S.L → S.F) → (Fin S.L → S.F) :=
      fun w l => ∑ k ∈ S₂.attach, w ⟨k.1, hS₂_sub k.2⟩ l
    have hcomp : S.Sigma S₂ = sumS₂ ∘ S.WSet HC := by
      funext ω l; dsimp [Sigma, sumS₂, WSet]; exact (Finset.sum_attach S₂ (fun k => S.W k ω l)).symm
    have hge := I2Cond_nonneg S.dist (S.Sigma S₂) S.XAll (fun ω => (S.Sigma S₁ ω, S.D C ω))
    have hle : I2Cond S.dist (S.Sigma S₂) S.XAll (fun ω => (S.Sigma S₁ ω, S.D C ω)) ≤
        I2Cond S.dist (S.WSet HC) S.XAll (fun ω => (S.Sigma S₁ ω, S.D C ω)) := by
      rw [I2Cond_comm, I2Cond_comm S.dist (S.WSet HC), I2Cond_eq_sub, I2Cond_eq_sub, hcomp]
      have hsub := H2Cond_comp_right_le S.dist S.XAll
        (fun ω => (S.WSet HC ω, (S.Sigma S₁ ω, S.D C ω))) (fun p => (sumS₂ p.1, p.2))
      change H2Cond S.dist S.XAll (fun ω => (S.WSet HC ω, (S.Sigma S₁ ω, S.D C ω))) ≤
        H2Cond S.dist S.XAll (fun ω => ((sumS₂ ∘ S.WSet HC) ω, (S.Sigma S₁ ω, S.D C ω))) at hsub
      linarith
    linarith
  have hind := S.I2Cond_Sigma_pair_eq_zero C S₁ S₂ hS₁_disj hS₂_disj (by omega) hS12_ne
  rw [I2Cond_comm, I2Cond_eq_sub] at hind
  have hS2_X : I2Cond S.dist (S.Sigma S₂) S.XAll (S.D C) = 0 := by
    have hge := I2Cond_nonneg S.dist (S.Sigma S₂) S.XAll (S.D C)
    rw [I2Cond_eq_sub] at hsec1_S2 hge ⊢
    have hmono : H2Cond S.dist (S.Sigma S₂) (fun ω => (S.XAll ω, (S.Sigma S₁ ω, S.D C ω))) ≤
        H2Cond S.dist (S.Sigma S₂) (fun ω => (S.XAll ω, S.D C ω)) :=
      H2Cond_comp_right_le S.dist (S.Sigma S₂)
        (fun ω => (S.XAll ω, (S.Sigma S₁ ω, S.D C ω))) (fun p => (p.1, p.2.2))
    linarith
  have hI0 : I2Cond S.dist (S.WSet HC) S.XAll (S.D C) = 0 := by
    let sumS₂ : (∀ _ : ↥HC, Fin S.L → S.F) → (Fin S.L → S.F) :=
      fun w l => ∑ k ∈ S₂.attach, w ⟨k.1, hS₂_sub k.2⟩ l
    have hdet1 : H2Cond S.dist (S.Sigma S₂) (fun ω => (S.WSet HC ω, S.D C ω)) = 0 := by
      have hcomp : S.Sigma S₂ = (fun p : (∀ _ : ↥HC, Fin S.L → S.F) × _ => sumS₂ p.1) ∘
          (fun ω => (S.WSet HC ω, S.D C ω)) := by
        funext ω l; dsimp [Sigma, sumS₂, WSet]; exact (Finset.sum_attach S₂ (fun k => S.W k ω l)).symm
      rw [hcomp]; exact H2Cond_zero_of_func S.dist _ _
    have hdet2 : H2Cond S.dist (S.Sigma S₂) (fun ω => (S.WSet HC ω, (S.XAll ω, S.D C ω))) = 0 := by
      have hcomp : S.Sigma S₂ = (fun p : (∀ _ : ↥HC, Fin S.L → S.F) × _ => sumS₂ p.1) ∘
          (fun ω => (S.WSet HC ω, (S.XAll ω, S.D C ω))) := by
        funext ω l; dsimp [Sigma, sumS₂, WSet]; exact (Finset.sum_attach S₂ (fun k => S.W k ω l)).symm
      rw [hcomp]; exact H2Cond_zero_of_func S.dist _ _
    have hch1 : H2Cond S.dist (S.WSet HC) (S.D C) =
        H2Cond S.dist (S.Sigma S₂) (S.D C) +
        H2Cond S.dist (S.WSet HC) (fun ω => (S.Sigma S₂ ω, S.D C ω)) := by
      have h1 := H2Cond_pair_left S.dist (S.WSet HC) (S.Sigma S₂) (S.D C)
      have h2 := H2Cond_pair_left S.dist (S.Sigma S₂) (S.WSet HC) (S.D C)
      have hcomm : H2Cond S.dist (fun ω => (S.WSet HC ω, S.Sigma S₂ ω)) (S.D C) =
          H2Cond S.dist (fun ω => (S.Sigma S₂ ω, S.WSet HC ω)) (S.D C) := by
        unfold H2Cond; congr 1
        exact H2_eq_of_bij S.dist _ _
          { toFun := fun t => ((t.1.2, t.1.1), t.2)
            invFun := fun t => ((t.1.2, t.1.1), t.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } (fun _ => rfl)
      linarith
    have hch2 : H2Cond S.dist (S.WSet HC) (fun ω => (S.XAll ω, S.D C ω)) =
        H2Cond S.dist (S.Sigma S₂) (fun ω => (S.XAll ω, S.D C ω)) +
        H2Cond S.dist (S.WSet HC) (fun ω => (S.XAll ω, (S.Sigma S₂ ω, S.D C ω))) := by
      have h1 := H2Cond_pair_left S.dist (S.WSet HC) (S.Sigma S₂) (fun ω => (S.XAll ω, S.D C ω))
      have h2 := H2Cond_pair_left S.dist (S.Sigma S₂) (S.WSet HC) (fun ω => (S.XAll ω, S.D C ω))
      have hcomm : H2Cond S.dist (fun ω => (S.WSet HC ω, S.Sigma S₂ ω)) (fun ω => (S.XAll ω, S.D C ω)) =
          H2Cond S.dist (fun ω => (S.Sigma S₂ ω, S.WSet HC ω)) (fun ω => (S.XAll ω, S.D C ω)) := by
        unfold H2Cond; congr 1
        exact H2_eq_of_bij S.dist _ _
          { toFun := fun t => ((t.1.2, t.1.1), t.2)
            invFun := fun t => ((t.1.2, t.1.1), t.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } (fun _ => rfl)
      have hreord : H2Cond S.dist (S.WSet HC) (fun ω => (S.Sigma S₂ ω, (S.XAll ω, S.D C ω))) =
          H2Cond S.dist (S.WSet HC) (fun ω => (S.XAll ω, (S.Sigma S₂ ω, S.D C ω))) := by
        unfold H2Cond
        have ha : H2 S.dist (fun ω => (S.WSet HC ω, (S.Sigma S₂ ω, (S.XAll ω, S.D C ω)))) =
            H2 S.dist (fun ω => (S.WSet HC ω, (S.XAll ω, (S.Sigma S₂ ω, S.D C ω)))) :=
          H2_eq_of_bij S.dist _ _
            { toFun := fun t => (t.1, (t.2.2.1, (t.2.1, t.2.2.2)))
              invFun := fun t => (t.1, (t.2.2.1, (t.2.1, t.2.2.2)))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } (fun _ => rfl)
        have hb : H2 S.dist (fun ω => (S.Sigma S₂ ω, (S.XAll ω, S.D C ω))) =
            H2 S.dist (fun ω => (S.XAll ω, (S.Sigma S₂ ω, S.D C ω))) :=
          H2_eq_of_bij S.dist _ _
            { toFun := fun t => (t.2.1, (t.1, t.2.2))
              invFun := fun t => (t.2.1, (t.1, t.2.2))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } (fun _ => rfl)
        rw [ha, hb]
      linarith
    rw [I2Cond_eq_sub] at hS2_X hsec2 ⊢
    linarith
  refine ⟨by unfold IqCond; rw [hI0, zero_div], ?_⟩
  rw [I2Cond_eq_sub] at hI0
  have heq : H2Cond S.dist (S.WSet HC) (fun ω => (S.XAll ω, S.D C ω)) =
      H2Cond S.dist (S.WSet HC) (S.D C) := by linarith
  unfold HqCond
  rw [heq]
  have hD := S.HqCond_WSet_D C
  unfold HqCond at hD
  rw [hHC_card] at hD
  exact hD

/-! ### Lemma 1 Part 2: Individual Determinacy and Universal Rate Bounds -/

/-- **Lemma 1 Part 2a (`lem:prelim`)**: Individual determinacy `H_q(W_i | X_i, Z_i) = 0`. -/
theorem lem_prelim_individual_det (hdec : S.IsDecodable) (hUK : U < K) (i : Fin K) :
    HqCond S.q S.dist (S.W i) (fun ω => (S.X i ω, S.ZUser i ω)) = 0 := by
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  let U1 : Finset (Fin K) := Finset.univ
  have hU1 : U ≤ U1.card := by simp [U1]; omega
  have herase : U ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨U2, hU2_sub, hU2_card⟩ := Finset.exists_subset_card_eq herase
  have hU2_U1 : U2 ⊆ U1 := Finset.subset_univ U2
  have hdec0 := hdec U1 U2 hU1 hU2_U1 (by omega)
  unfold HqCond at hdec0
  have hdec2 : H2Cond S.dist (S.Sigma U1)
      (fun ω => (S.XSet U1 ω, S.YSet U1 U2 hU1 hU2_U1 ω)) = 0 :=
    (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
  let restIdx : Finset (PrimIdx H) :=
    (Finset.univ.erase i).image Sum.inl ∪
    (Finset.univ.filter (fun e : {e // e ∈ H.edges} => i ∉ e.1)).image Sum.inr
  let ziIdx : Finset (PrimIdx H) :=
    (Finset.univ.filter (fun e : {e // e ∈ H.edges} => i ∈ e.1)).image Sum.inr
  let rest (ω : S.Omega) := restrictTuple (fun idx (ω : S.Omega) => ω idx) restIdx ω
  have hdet_full : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, S.ZUser i ω, rest ω)) = 0 := by
    let getZ : (S.XType i × (∀ e' : {e' : {e // e ∈ H.edges} // i ∈ e'.1}, S.KeyType e'.1) ×
        (∀ idx : ↥restIdx, S.PrimCoord idx.1)) → (e : {e // e ∈ H.edges}) → S.KeyType e :=
      fun p e =>
        if hi : i ∈ e.1 then p.2.1 ⟨e, hi⟩
        else p.2.2 ⟨Sum.inr e, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))⟩
    let getW : (S.XType i × (∀ e' : {e' : {e // e ∈ H.edges} // i ∈ e'.1}, S.KeyType e'.1) ×
        (∀ idx : ↥restIdx, S.PrimCoord idx.1)) → (k : Fin K) → k ≠ i → (Fin S.L → S.F) :=
      fun p k hk => p.2.2 ⟨Sum.inl k, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩))⟩
    let toObs : (S.XType i × (∀ e' : {e' : {e // e ∈ H.edges} // i ∈ e'.1}, S.KeyType e'.1) ×
        (∀ idx : ↥restIdx, S.PrimCoord idx.1)) →
        ((∀ k : ↥U1, S.XType k.1) × (∀ k : ↥U2, S.YType U1 hU1 k.1)) :=
      fun p =>
        (fun k => if hki : k.1 = i then hki.symm ▸ p.1
                  else S.enc1 k.1 (getW p k.1 hki) (fun e => getZ p e.1),
         fun k =>
           have hki : k.1 ≠ i := (Finset.mem_erase.mp (hU2_sub k.2)).1
           S.enc2 U1 hU1 k.1 (hU2_U1 k.2) (getW p k.1 hki) (fun e => getZ p e.1))
    have htoObs : (fun ω => (S.XSet U1 ω, S.YSet U1 U2 hU1 hU2_U1 ω)) =
        toObs ∘ (fun ω => (S.X i ω, S.ZUser i ω, rest ω)) := by
      funext ω
      have hgetZ : ∀ e, getZ (S.X i ω, S.ZUser i ω, rest ω) e = S.Z e ω := by
        intro e; dsimp [getZ, ZUser, rest, restrictTuple, Z]
        by_cases hi : i ∈ e.1 <;> simp [hi] <;> rfl
      ext k
      · dsimp [XSet, toObs]
        split_ifs with hki
        · cases k with | mk v hv => dsimp at hki; subst hki; rfl
        · dsimp [X, getW, ZUser, rest, restrictTuple, W]
          congr 1; funext e; exact (hgetZ e.1).symm
      · dsimp [YSet, Y, toObs, getW, ZUser, rest, restrictTuple, W]
        congr 1; funext e; exact (hgetZ e.1).symm
    have hSig0 : H2Cond S.dist (S.Sigma U1) (fun ω => (S.X i ω, S.ZUser i ω, rest ω)) = 0 := by
      have hle := H2Cond_comp_right_le S.dist (S.Sigma U1)
        (fun ω => (S.X i ω, S.ZUser i ω, rest ω)) toObs
      have hge := H2Cond_nonneg S.dist (S.Sigma U1) (fun ω => (S.X i ω, S.ZUser i ω, rest ω))
      rw [← htoObs] at hle
      linarith
    let recW : (Fin S.L → S.F) × (S.XType i ×
        (∀ e' : {e' : {e // e ∈ H.edges} // i ∈ e'.1}, S.KeyType e'.1) ×
        (∀ idx : ↥restIdx, S.PrimCoord idx.1)) → (Fin S.L → S.F) :=
      fun p l => p.1 l - ∑ k ∈ (Finset.univ.erase i).attach,
        getW p.2 k.1 (Finset.mem_erase.mp k.2).1 l
    have hrecW : S.W i = recW ∘ (fun ω => (S.Sigma U1 ω, (S.X i ω, S.ZUser i ω, rest ω))) := by
      funext ω l
      change S.W i ω l = (∑ k ∈ U1, S.W k ω l) - ∑ k ∈ (Finset.univ.erase i).attach, S.W k.1 ω l
      have hsum : (∑ k ∈ (Finset.univ.erase i).attach, S.W k.1 ω l) =
          ∑ k ∈ Finset.univ.erase i, S.W k ω l :=
        Finset.sum_attach (Finset.univ.erase i) (fun k => S.W k ω l)
      rw [hsum, ← Finset.add_sum_erase U1 (fun k => S.W k ω l) (Finset.mem_univ i)]
      ring
    have hle := H2Cond_le_of_zero_pair S.dist (S.W i) (S.Sigma U1)
      (fun ω => (S.X i ω, S.ZUser i ω, rest ω)) (by rw [hrecW]; exact H2Cond_zero_of_func S.dist _ _)
    have hge := H2Cond_nonneg S.dist (S.W i) (fun ω => (S.X i ω, S.ZUser i ω, rest ω))
    linarith
  let wiIdx : Finset (PrimIdx H) := insert (Sum.inl i) ziIdx
  have hsep : wiIdx ∩ restIdx ⊆ ziIdx := by
    intro idx hidx
    rcases Finset.mem_inter.mp hidx with ⟨h1, h2⟩
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases Finset.mem_image.mp h2a with ⟨k, hk, heq⟩
        cases heq; exact absurd rfl (Finset.mem_erase.mp hk).1
      · rcases Finset.mem_image.mp h2b with ⟨e, _, heq⟩; cases heq
    · exact h1'
  let fWX : (∀ idx : ↥wiIdx, S.PrimCoord idx.1) → (Fin S.L → S.F) × S.XType i :=
    fun p =>
      let wi : Fin S.L → S.F := p ⟨Sum.inl i, Finset.mem_insert_self _ _⟩
      let zi : ∀ e : {e : {e // e ∈ H.edges} // i ∈ e.1}, S.KeyType e.1 :=
        fun e => p ⟨Sum.inr e.1, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩))⟩
      (wi, S.enc1 i wi zi)
  have hfWX : (fun ω => (S.W i ω, S.X i ω)) =
      fun ω => fWX (restrictTuple (fun idx (ω : S.Omega) => ω idx) wiIdx ω) := rfl
  have hind := I2Cond_piDist_eq_zero S.primDist wiIdx restIdx ziIdx hsep fWX id
  rw [← dist_eq_piDist] at hind
  change I2Cond S.dist (fun ω => fWX (restrictTuple (fun idx (ω : S.Omega) => ω idx) wiIdx ω))
    rest (restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx) = 0 at hind
  rw [← hfWX] at hind
  let eZ : (∀ idx : ↥ziIdx, S.PrimCoord idx.1) ≃
      (∀ e : {e : {e // e ∈ H.edges} // i ∈ e.1}, S.KeyType e.1) :=
    { toFun := fun p e => p ⟨Sum.inr e.1, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)⟩
      invFun := fun z idx => by
        have h := Finset.mem_image.mp idx.2
        cases h1 : idx.1 with
        | inl k => exfalso; rcases h with ⟨e, _, heq⟩; rw [h1] at heq; cases heq
        | inr e =>
          have he : i ∈ e.1 := by
            rcases h with ⟨e', he', heq⟩; rw [h1] at heq; cases heq
            exact (Finset.mem_filter.mp he').2
          exact z ⟨e, he⟩
      left_inv := fun p => by
        funext idx; cases idx with | mk v hv =>
        rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩; rfl
      right_inv := fun z => by funext e; rfl }
  have hindZ : I2Cond S.dist (fun ω => (S.W i ω, S.X i ω)) rest (S.ZUser i) = 0 := by
    have hcomp : S.ZUser i = eZ ∘ restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx := rfl
    unfold I2Cond at hind ⊢
    rw [hcomp]
    have h1 := H2_eq_of_bij S.dist (fun ω => ((S.W i ω, S.X i ω), (eZ ∘ restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx) ω))
      (fun ω => ((S.W i ω, S.X i ω), restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx ω))
      (Equiv.prodCongr (Equiv.refl _) eZ.symm) (fun _ => by simp)
    have h2 := H2_eq_of_bij S.dist (fun ω => (rest ω, (eZ ∘ restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx) ω))
      (fun ω => (rest ω, restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx ω))
      (Equiv.prodCongr (Equiv.refl _) eZ.symm) (fun _ => by simp)
    have h3 := H2_eq_of_bij S.dist (fun ω => ((S.W i ω, S.X i ω), rest ω, (eZ ∘ restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx) ω))
      (fun ω => ((S.W i ω, S.X i ω), rest ω, restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx ω))
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eZ.symm)) (fun _ => by simp)
    have h4 := H2_comp_equiv S.dist (restrictTuple (fun idx (ω : S.Omega) => ω idx) ziIdx) eZ
    linarith
  have hI_W_rest : I2Cond S.dist (S.W i) rest (fun ω => (S.X i ω, S.ZUser i ω)) = 0 := by
    have hge := I2Cond_nonneg S.dist (S.W i) rest (fun ω => (S.X i ω, S.ZUser i ω))
    have hge2 := I2Cond_nonneg S.dist (S.X i) rest (S.ZUser i)
    have hchain : I2Cond S.dist (fun ω => (S.W i ω, S.X i ω)) rest (S.ZUser i) =
        I2Cond S.dist (S.X i) rest (S.ZUser i) +
        I2Cond S.dist (S.W i) rest (fun ω => (S.X i ω, S.ZUser i ω)) := by
      rw [I2Cond_eq_sub, I2Cond_eq_sub, I2Cond_eq_sub, H2Cond_pair_left, H2Cond_pair_left]
      have hreord : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, (rest ω, S.ZUser i ω))) =
          H2Cond S.dist (S.W i) (fun ω => (rest ω, (S.X i ω, S.ZUser i ω))) := by
        unfold H2Cond
        have ha : H2 S.dist (fun ω => (S.W i ω, (S.X i ω, (rest ω, S.ZUser i ω)))) =
            H2 S.dist (fun ω => (S.W i ω, (rest ω, (S.X i ω, S.ZUser i ω)))) :=
          H2_eq_of_bij S.dist _ _
            { toFun := fun t => (t.1, (t.2.2.1, (t.2.1, t.2.2.2)))
              invFun := fun t => (t.1, (t.2.2.1, (t.2.1, t.2.2.2)))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } (fun _ => rfl)
        have hb : H2 S.dist (fun ω => (S.X i ω, (rest ω, S.ZUser i ω))) =
            H2 S.dist (fun ω => (rest ω, (S.X i ω, S.ZUser i ω))) :=
          H2_eq_of_bij S.dist _ _
            { toFun := fun t => (t.2.1, (t.1, t.2.2))
              invFun := fun t => (t.2.1, (t.1, t.2.2))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } (fun _ => rfl)
        rw [ha, hb]
      linarith
    linarith
  rw [I2Cond_eq_sub] at hI_W_rest
  have hreord2 : H2Cond S.dist (S.W i) (fun ω => (rest ω, (S.X i ω, S.ZUser i ω))) =
      H2Cond S.dist (S.W i) (fun ω => (S.X i ω, S.ZUser i ω, rest ω)) := by
    unfold H2Cond
    have ha : H2 S.dist (fun ω => (S.W i ω, (rest ω, (S.X i ω, S.ZUser i ω)))) =
        H2 S.dist (fun ω => (S.W i ω, (S.X i ω, S.ZUser i ω, rest ω))) :=
      H2_eq_of_bij S.dist _ _
        { toFun := fun t => (t.1, (t.2.2.1, t.2.2.2, t.2.1))
          invFun := fun t => (t.1, (t.2.2.2, (t.2.1, t.2.2.1)))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (fun _ => rfl)
    have hb : H2 S.dist (fun ω => (rest ω, (S.X i ω, S.ZUser i ω))) =
        H2 S.dist (fun ω => (S.X i ω, S.ZUser i ω, rest ω)) :=
      H2_eq_of_bij S.dist _ _
        { toFun := fun t => (t.2.1, t.2.2, t.1)
          invFun := fun t => (t.2.2, (t.1, t.2.1))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (fun _ => rfl)
    rw [ha, hb]
  unfold HqCond
  have h0 : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, S.ZUser i ω)) = 0 := by linarith
  rw [h0, zero_div]

/-- **Lemma 1 Part 2b (`lem:prelim`)**: Universal bounds `R_1 ≥ 1`, `R_2 ≥ 1 / (U - T)`,
    and `∑_{e ∈ E_C} R_e ≥ K - |C|` for every coalition `|C| ≤ T`. -/
theorem lem_prelim_universal_bounds {R1 R2 : ℝ} {Re : {e // e ∈ H.edges} → ℝ}
    (hach : S.AchievesRates R1 R2 Re) (hK : 0 < K) (hTU : T < U) (hUK : U < K) :
    1 ≤ R1 ∧
    1 / ((U - T : ℕ) : ℝ) ≤ R2 ∧
    ∀ (C : Finset (Fin K)), C.card ≤ T →
      ((K - C.card : ℕ) : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ H.edges} => Disjoint e.1 C), Re e := by
  have hLpos : (0 : ℝ) < (S.L : ℝ) := Nat.cast_pos.mpr S.hL
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  refine ⟨?_, ?_, ?_⟩
  · let i0 : Fin K := ⟨0, hK⟩
    have hdet := S.lem_prelim_individual_det hach.1.1 hUK i0
    let ziIdx : Finset (PrimIdx H) :=
      (Finset.univ.filter (fun e : {e // e ∈ H.edges} => i0 ∈ e.1)).image Sum.inr
    have hdisj : Disjoint ({Sum.inl i0} : Finset (PrimIdx H)) ziIdx := by
      rw [Finset.disjoint_singleton_left]
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨e, _, heq⟩; cases heq
    have hWZ : HqCond S.q S.dist (S.W i0) (S.ZUser i0) = (S.L : ℝ) := by
      have hind := I2Cond_piDist_eq_zero S.primDist
        {Sum.inl i0} ziIdx ∅ (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj])
        (fun p => p ⟨Sum.inl i0, Finset.mem_singleton_self _⟩)
        (fun p (e : {e : {e // e ∈ H.edges} // i0 ∈ e.1}) =>
          p ⟨Sum.inr e.1, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)⟩)
      rw [← dist_eq_piDist] at hind
      change I2Cond S.dist (S.W i0) (S.ZUser i0)
        (restrictTuple (fun idx (ω : S.Omega) => ω idx) ∅) = 0 at hind
      rw [I2Cond_eq_sub, S.H2Cond_empty_prim, S.H2Cond_pair_empty_prim] at hind
      unfold HqCond
      have heq : H2Cond S.dist (S.W i0) (S.ZUser i0) = H2 S.dist (S.W i0) := by linarith
      rw [heq]
      exact S.Hq_W i0
    have hXge : (S.L : ℝ) ≤ Hq S.q S.dist (S.X i0) := by
      have h1 : H2Cond S.dist (S.X i0) (S.ZUser i0) ≤ H2 S.dist (S.X i0) := H2Cond_le _ _ _
      have h2 := H2Cond_pair_left S.dist (S.W i0) (S.X i0) (S.ZUser i0)
      have h3 := H2Cond_pair_left S.dist (S.X i0) (S.W i0) (S.ZUser i0)
      have hcomm : H2Cond S.dist (fun ω => (S.W i0 ω, S.X i0 ω)) (S.ZUser i0) =
          H2Cond S.dist (fun ω => (S.X i0 ω, S.W i0 ω)) (S.ZUser i0) := by
        unfold H2Cond; congr 1
        exact H2_eq_of_bij S.dist _ _
          { toFun := fun t => ((t.1.2, t.1.1), t.2)
            invFun := fun t => ((t.1.2, t.1.1), t.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } (fun _ => rfl)
      have h4 := H2Cond_nonneg S.dist (S.X i0) (fun ω => (S.W i0 ω, S.ZUser i0 ω))
      unfold HqCond at hdet hWZ
      have hdet2 : H2Cond S.dist (S.W i0) (fun ω => (S.X i0 ω, S.ZUser i0 ω)) = 0 :=
        (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
      have hWZ2 : H2Cond S.dist (S.W i0) (S.ZUser i0) = (S.L : ℝ) * log2 S.q :=
        (div_eq_iff (ne_of_gt hqpos)).mp hWZ
      unfold Hq
      rw [le_div_iff₀ hqpos]
      linarith
    have hR1 := hach.2.1 i0
    rw [div_le_iff₀ hLpos] at hR1
    have : (1 : ℝ) * (S.L : ℝ) ≤ R1 * (S.L : ℝ) := by linarith
    exact le_of_mul_le_mul_right this hLpos
  · have hTK : T ≤ (Finset.univ : Finset (Fin K)).card := by simp; omega
    obtain ⟨C, _, hC_card⟩ := Finset.exists_subset_card_eq hTK
    let HC := Hypergraph.honestUsers C
    have hd_le : U - T ≤ HC.card := by
      simp [HC, Hypergraph.honestUsers, Finset.card_sdiff, hC_card]; omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hd_le
    have hBC : Disjoint B C := Disjoint.mono_left hB_sub disjoint_sdiff_self_left
    let U1 := C ∪ B
    have hU1_card : U ≤ U1.card := by
      rw [Finset.card_union_of_disjoint hBC.symm, hC_card, hB_card]; omega
    have hB_pos : B.Nonempty := Finset.card_pos.mp (by omega)
    have hpriv := (S.lem_prelim_round1_privacy hach.1 hTU hUK C (le_of_eq hC_card)).1
    unfold IqCond at hpriv
    have hpriv2 : I2Cond S.dist (S.WSet HC) S.XAll (S.D C) = 0 :=
      (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
    have hSigX : H2Cond S.dist (S.Sigma B) (fun ω => (S.XAll ω, S.D C ω)) = (S.L : ℝ) * log2 S.q := by
      let sumB : (∀ _ : ↥HC, Fin S.L → S.F) → (Fin S.L → S.F) :=
        fun w l => ∑ k ∈ B.attach, w ⟨k.1, hB_sub k.2⟩ l
      have hcomp : S.Sigma B = sumB ∘ S.WSet HC := by
        funext ω l; dsimp [Sigma, sumB, WSet]; exact (Finset.sum_attach B (fun k => S.W k ω l)).symm
      have hI0 : I2Cond S.dist (S.Sigma B) S.XAll (S.D C) = 0 := by
        have hge := I2Cond_nonneg S.dist (S.Sigma B) S.XAll (S.D C)
        have hle : I2Cond S.dist (S.Sigma B) S.XAll (S.D C) ≤
            I2Cond S.dist (S.WSet HC) S.XAll (S.D C) := by
          rw [I2Cond_comm, I2Cond_comm S.dist (S.WSet HC), I2Cond_eq_sub, I2Cond_eq_sub, hcomp]
          have hsub := H2Cond_comp_right_le S.dist S.XAll
            (fun ω => (S.WSet HC ω, S.D C ω)) (fun p => (sumB p.1, p.2))
          change H2Cond S.dist S.XAll (fun ω => (S.WSet HC ω, S.D C ω)) ≤
            H2Cond S.dist S.XAll (fun ω => ((sumB ∘ S.WSet HC) ω, S.D C ω)) at hsub
          linarith
        linarith
      rw [I2Cond_eq_sub] at hI0
      have hSD := S.HqCond_Sigma_D C B hB_pos hBC
      unfold HqCond at hSD
      have hSD2 : H2Cond S.dist (S.Sigma B) (S.D C) = (S.L : ℝ) * log2 S.q :=
        (div_eq_iff (ne_of_gt hqpos)).mp hSD
      linarith
    have hdec0 := hach.1.1 U1 U1 hU1_card Finset.Subset.rfl hU1_card
    unfold HqCond at hdec0
    have hdec2 : H2Cond S.dist (S.Sigma U1)
        (fun ω => (S.XSet U1 ω, S.YSet U1 U1 hU1_card Finset.Subset.rfl ω)) = 0 :=
      (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
    have hdecB : H2Cond S.dist (S.Sigma B)
        (fun ω => (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω))) = 0 := by
      let toObs : ((∀ k : ↥B, S.YType U1 hU1_card k.1) ×
          ((∀ k : Fin K, S.XType k) ×
            ((∀ _ : ↥C, Fin S.L → S.F) ×
             (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)))) →
          ((∀ k : ↥U1, S.XType k.1) × (∀ k : ↥U1, S.YType U1 hU1_card k.1)) :=
        fun p =>
          (fun k => p.2.1 k.1,
           fun k =>
             if hk : k.1 ∈ B then p.1 ⟨k.1, hk⟩
             else
               have hkC : k.1 ∈ C := (Finset.mem_union.mp k.2).resolve_right hk
               S.enc2 U1 hU1_card k.1 k.2 (p.2.2.1 ⟨k.1, hkC⟩)
                 (fun e => p.2.2.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, by
                   rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, hkC⟩⟩⟩))
      have htoObs : (fun ω => (S.XSet U1 ω, S.YSet U1 U1 hU1_card Finset.Subset.rfl ω)) =
          toObs ∘ (fun ω => (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω))) := by
        funext ω; ext k
        · rfl
        · dsimp [YSet, Y, toObs, D, WSet, ZEdges, ZUser, W, Z]
          split_ifs with hk
          · rfl
          · rfl
      have hSigU1 : H2Cond S.dist (S.Sigma U1)
          (fun ω => (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω))) = 0 := by
        have hle := H2Cond_comp_right_le S.dist (S.Sigma U1)
          (fun ω => (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω))) toObs
        have hge := H2Cond_nonneg S.dist (S.Sigma U1)
          (fun ω => (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω)))
        rw [← htoObs] at hle; linarith
      let subC : (Fin S.L → S.F) ×
          ((∀ k : ↥B, S.YType U1 hU1_card k.1) ×
            ((∀ k : Fin K, S.XType k) ×
              ((∀ _ : ↥C, Fin S.L → S.F) ×
               (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)))) →
          (Fin S.L → S.F) :=
        fun p l => p.1 l - ∑ k ∈ C.attach, p.2.2.2.1 k l
      have hsubC : S.Sigma B = subC ∘ (fun ω => (S.Sigma U1 ω,
          (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω)))) := by
        funext ω l
        dsimp [Sigma, subC, D, WSet, U1]
        rw [Finset.sum_union hBC.symm, Finset.sum_attach C (fun k => S.W k ω l)]
        ring
      have hle := H2Cond_le_of_zero_pair S.dist (S.Sigma B) (S.Sigma U1)
        (fun ω => (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω)))
        (by rw [hsubC]; exact H2Cond_zero_of_func S.dist _ _)
      have hge := H2Cond_nonneg S.dist (S.Sigma B)
        (fun ω => (S.YSet U1 B hU1_card Finset.subset_union_right ω, (S.XAll ω, S.D C ω)))
      linarith
    have hleY : H2Cond S.dist (S.Sigma B) (fun ω => (S.XAll ω, S.D C ω)) ≤
        H2 S.dist (S.YSet U1 B hU1_card Finset.subset_union_right) := by
      have h1 := H2Cond_le_of_zero_pair S.dist (S.Sigma B)
        (S.YSet U1 B hU1_card Finset.subset_union_right) (fun ω => (S.XAll ω, S.D C ω)) hdecB
      have h2 := H2Cond_le S.dist (S.YSet U1 B hU1_card Finset.subset_union_right) (fun ω => (S.XAll ω, S.D C ω))
      linarith
    have hsubY : H2 S.dist (S.YSet U1 B hU1_card Finset.subset_union_right) ≤
        ∑ k ∈ B.attach, H2 S.dist (S.Y U1 hU1_card k.1 (Finset.subset_union_right k.2)) := by
      have h1 := H2Cond_restrict_le_sum S.dist
        (f := fun (k : ↥B) ω => S.Y U1 hU1_card k.1 (Finset.subset_union_right k.2) ω)
        (g := fun _ => ()) Finset.univ
      have hunit : ∀ {α : Type} [Fintype α] (f : S.Omega → α),
          H2Cond S.dist f (fun _ => ()) = H2 S.dist f := by
        intro α _ f
        unfold H2Cond
        have h0 : H2 S.dist (fun _ : S.Omega => ()) = 0 := by
          have hle := H2_le_log2_card S.dist (fun _ : S.Omega => ())
          have hge := H2_nonneg S.dist (fun _ : S.Omega => ())
          rw [Fintype.card_unique, Nat.cast_one] at hle
          unfold log2 at hle
          rw [Real.log_one, zero_div] at hle
          linarith
        have hp : H2 S.dist (fun ω => (f ω, ())) = H2 S.dist f :=
          H2_eq_of_bij S.dist _ _ (Equiv.prodPUnit α) (fun _ => rfl)
        rw [h0, hp, sub_zero]
      rw [hunit] at h1
      rw [Finset.sum_congr rfl fun _ _ => hunit _] at h1
      have heq : H2 S.dist (S.YSet U1 B hU1_card Finset.subset_union_right) =
          H2 S.dist (restrictTuple (fun (k : ↥B) ω => S.Y U1 hU1_card k.1 (Finset.subset_union_right k.2) ω) Finset.univ) :=
        H2_eq_of_bij S.dist _ _
          { toFun := fun f k => f k.1
            invFun := fun f k => f ⟨k, Finset.mem_univ k⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } (fun _ => rfl)
      rw [heq]
      exact le_trans h1 (le_of_eq (Finset.sum_congr rfl fun _ _ => rfl))
    have hsumR2 : (∑ k ∈ B.attach, H2 S.dist (S.Y U1 hU1_card k.1 (Finset.subset_union_right k.2))) ≤
        ((U - T : ℕ) : ℝ) * (R2 * (S.L : ℝ) * log2 S.q) := by
      have hterm : ∀ k ∈ B.attach,
          H2 S.dist (S.Y U1 hU1_card k.1 (Finset.subset_union_right k.2)) ≤ R2 * (S.L : ℝ) * log2 S.q := by
        intro k _
        have hY := hach.2.2.1 U1 hU1_card k.1 (Finset.subset_union_right k.2)
        unfold Hq at hY
        rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at hY
        linarith
      calc _ ≤ ∑ _k ∈ B.attach, (R2 * (S.L : ℝ) * log2 S.q) := Finset.sum_le_sum hterm
        _ = (B.card : ℝ) * (R2 * (S.L : ℝ) * log2 S.q) := by simp [Finset.card_attach]
        _ = ((U - T : ℕ) : ℝ) * (R2 * (S.L : ℝ) * log2 S.q) := by rw [hB_card]
    have hdpos : (0 : ℝ) < ((U - T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hdpos]
    have hLqpos : 0 < (S.L : ℝ) * log2 S.q := mul_pos hLpos hqpos
    have : 1 * ((S.L : ℝ) * log2 S.q) ≤ (R2 * ((U - T : ℕ) : ℝ)) * ((S.L : ℝ) * log2 S.q) := by linarith
    exact le_of_mul_le_mul_right this hLqpos
  · intro C hC
    let HC := Hypergraph.honestUsers C
    have hpriv := (S.lem_prelim_round1_privacy hach.1 hTU hUK C hC).2
    let EC := Finset.univ.filter (fun e : {e // e ∈ H.edges} => Disjoint e.1 C)
    have hdet_all : H2Cond S.dist (S.WSet HC)
        (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) = 0 := by
      have hge := H2Cond_nonneg S.dist (S.WSet HC)
        (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω)))
      have hsum0 : H2Cond S.dist (S.WSet HC)
          (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) ≤
          ∑ k ∈ HC.attach, H2Cond S.dist (S.W k.1)
            (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) := by
        have h1 := H2Cond_restrict_le_sum S.dist (f := fun (k : ↥HC) ω => S.W k.1 ω)
          (g := fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) Finset.univ
        have heq : H2Cond S.dist (S.WSet HC)
            (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) =
            H2Cond S.dist (restrictTuple (fun (k : ↥HC) ω => S.W k.1 ω) Finset.univ)
              (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) := by
          unfold H2Cond; congr 1
          exact H2_eq_of_bij S.dist _ _
            (Equiv.prodCongr
              { toFun := fun f k => f k.1
                invFun := fun f k => f ⟨k, Finset.mem_univ k⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
              (Equiv.refl _)) (fun _ => rfl)
        rw [heq]; exact le_trans h1 (le_of_eq (Finset.sum_congr rfl fun _ _ => rfl))
      have hterm0 : ∀ k ∈ HC.attach, H2Cond S.dist (S.W k.1)
          (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) = 0 := by
        intro k _
        have hdet_k := S.lem_prelim_individual_det hach.1.1 hUK k.1
        unfold HqCond at hdet_k
        have hdet_k2 : H2Cond S.dist (S.W k.1) (fun ω => (S.X k.1 ω, S.ZUser k.1 ω)) = 0 :=
          (div_eq_zero_iff.mp hdet_k).resolve_right (ne_of_gt hqpos)
        let proj : ((∀ e : ↥EC, S.KeyType e.1) ×
            ((∀ j : Fin K, S.XType j) ×
              ((∀ _ : ↥C, Fin S.L → S.F) ×
               (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)))) →
            (S.XType k.1 × (∀ e : {e : {e // e ∈ H.edges} // k.1 ∈ e.1}, S.KeyType e.1)) :=
          fun p => (p.2.1 k.1, fun e =>
            if hd : Disjoint e.1.1 C then p.1 ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
            else p.2.2.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, hd⟩⟩)
        have hcomp : (fun ω => (S.X k.1 ω, S.ZUser k.1 ω)) =
            proj ∘ (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) := by
          funext ω; ext e
          · rfl
          · dsimp [proj, ZUser, restrictTuple, D, ZEdges, Z]; by_cases hd : Disjoint e.1.1 C <;> simp [hd] <;> rfl
        have hle := H2Cond_comp_right_le S.dist (S.W k.1)
          (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω))) proj
        have hge_k := H2Cond_nonneg S.dist (S.W k.1)
          (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω)))
        rw [← hcomp] at hle; linarith
      have hsum_zero : (∑ k ∈ HC.attach, H2Cond S.dist (S.W k.1)
          (fun ω => (restrictTuple (fun e ω => S.Z e ω) EC ω, (S.XAll ω, S.D C ω)))) = 0 :=
        Finset.sum_eq_zero hterm0
      linarith
    have hleZ : H2Cond S.dist (S.WSet HC) (fun ω => (S.XAll ω, S.D C ω)) ≤
        H2 S.dist (restrictTuple (fun e ω => S.Z e ω) EC) := by
      have h1 := H2Cond_le_of_zero_pair S.dist (S.WSet HC)
        (restrictTuple (fun e ω => S.Z e ω) EC) (fun ω => (S.XAll ω, S.D C ω)) hdet_all
      have h2 := H2Cond_le S.dist (restrictTuple (fun e ω => S.Z e ω) EC) (fun ω => (S.XAll ω, S.D C ω))
      linarith
    have hsubZ : H2 S.dist (restrictTuple (fun e ω => S.Z e ω) EC) ≤
        ∑ e ∈ EC, H2 S.dist (S.Z e) := by
      have h1 := H2Cond_restrict_le_sum S.dist (f := fun e ω => S.Z e ω) (g := fun _ => ()) EC
      have hunit : ∀ {α : Type} [Fintype α] (f : S.Omega → α),
          H2Cond S.dist f (fun _ => ()) = H2 S.dist f := by
        intro α _ f; unfold H2Cond
        have h0 : H2 S.dist (fun _ : S.Omega => ()) = 0 := by
          have hle := H2_le_log2_card S.dist (fun _ : S.Omega => ())
          have hge := H2_nonneg S.dist (fun _ : S.Omega => ())
          rw [Fintype.card_unique, Nat.cast_one] at hle
          unfold log2 at hle
          rw [Real.log_one, zero_div] at hle
          linarith
        have hp : H2 S.dist (fun ω => (f ω, ())) = H2 S.dist f :=
          H2_eq_of_bij S.dist _ _ (Equiv.prodPUnit α) (fun _ => rfl)
        rw [h0, hp, sub_zero]
      rw [hunit] at h1
      rw [Finset.sum_congr rfl fun _ _ => hunit _] at h1; exact h1
    have hsumRe : (∑ e ∈ EC, H2 S.dist (S.Z e)) ≤
        (∑ e ∈ EC, Re e) * ((S.L : ℝ) * log2 S.q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      have hZ := hach.2.2.2 e
      unfold Hq at hZ
      rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at hZ
      linarith
    unfold HqCond at hpriv
    have hpriv2 : H2Cond S.dist (S.WSet HC) (fun ω => (S.XAll ω, S.D C ω)) =
        ((K - C.card : ℕ) : ℝ) * ((S.L : ℝ) * log2 S.q) := by
      have := (div_eq_iff (ne_of_gt hqpos)).mp hpriv; linarith
    have hLqpos : 0 < (S.L : ℝ) * log2 S.q := mul_pos hLpos hqpos
    exact le_of_mul_le_mul_right (show ((K - C.card : ℕ) : ℝ) * ((S.L : ℝ) * log2 S.q) ≤
      (∑ e ∈ EC, Re e) * ((S.L : ℝ) * log2 S.q) by linarith) hLqpos

/-! ### Lemma 1 Part 3: Coalition Chaining -/

/-- Split `Omega` into `(inputs, keys)`. -/
def splitOmega : S.Omega ≃ (Fin K → Fin S.L → S.F) × (∀ e : {e // e ∈ H.edges}, S.KeyType e) where
  toFun ω := (fun k => S.W k ω, fun e => S.Z e ω)
  invFun p idx := match idx with
    | Sum.inl k => p.1 k
    | Sum.inr e => p.2 e
  left_inv ω := by funext idx; cases idx <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Key distribution `KDist` on `∀ e, KeyType e`. -/
noncomputable def keyProductDist : ProbDist (∀ e : {e // e ∈ H.edges}, S.KeyType e) :=
  piDist S.keyDist

lemma dist_pmf_split (w : Fin K → Fin S.L → S.F) (z : ∀ e : {e // e ∈ H.edges}, S.KeyType e) :
    S.dist.pmf (S.splitOmega.symm (w, z)) =
      (1 / ((Fintype.card (Fin S.L → S.F) : ℝ) ^ K)) * S.keyProductDist.pmf z := by
  unfold dist piDist keyProductDist
  dsimp [splitOmega]
  rw [Fintype.prod_sum_type]
  congr 1
  simp [ProbDist.uniform]

/-- Pointwise characterization of security for a coalition `C`:
    `I(W_{H_C}; V | Σ_{U1 \ C}, D_C) = 0` iff the joint law of `(V(w, Z), Z_{touch C})` under `Z`
    depends on `w` only through `(w|_C, Σ_{U1 \ C}(w))`. -/
lemma security_iff_law_eq (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card) :
    I2Cond S.dist (S.WSet (Hypergraph.honestUsers C))
      (fun ω => (S.XAll ω, S.YSet U1 U1 hU1 Finset.Subset.rfl ω))
      (fun ω => (S.Sigma (U1 \ C) ω, S.D C ω)) = 0 ↔
    ∀ (w w' : Fin K → Fin S.L → S.F),
      (∀ k ∈ C, w k = w' k) →
      (fun l => ∑ k ∈ U1 \ C, w k l) = (fun l => ∑ k ∈ U1 \ C, w' k l) →
      S.keyProductDist.map (fun z =>
        ((S.XAll (S.splitOmega.symm (w, z)), S.YSet U1 U1 hU1 Finset.Subset.rfl (S.splitOmega.symm (w, z))),
         S.ZEdges (H.colludingEdges C) (S.splitOmega.symm (w, z)))) =
      S.keyProductDist.map (fun z =>
        ((S.XAll (S.splitOmega.symm (w', z)), S.YSet U1 U1 hU1 Finset.Subset.rfl (S.splitOmega.symm (w', z))),
         S.ZEdges (H.colludingEdges C) (S.splitOmega.symm (w', z)))) := by
  classical
  let V (ω : S.Omega) := (S.XAll ω, S.YSet U1 U1 hU1 Finset.Subset.rfl ω)
  let ZC (ω : S.Omega) := S.ZEdges (H.colludingEdges C) ω
  let Llaw (w : Fin K → Fin S.L → S.F) :=
    S.keyProductDist.map (fun z => (V (S.splitOmega.symm (w, z)), ZC (S.splitOmega.symm (w, z))))
  let KZC := S.keyProductDist.map (fun z => ZC (S.splitOmega.symm (fun _ _ => 0, z)))
  let P := S.dist.map (fun ω => (S.WSet (Hypergraph.honestUsers C) ω, V ω, (S.Sigma (U1 \ C) ω, S.D C ω)))
  let c0 : ℝ := 1 / ((Fintype.card (Fin S.L → S.F) : ℝ) ^ K)
  have hc0_pos : 0 < c0 := by positivity
  -- Helper: assemble a full input vector from (wH, wC)
  let glue (wH : ∀ _ : ↥(Hypergraph.honestUsers C), Fin S.L → S.F)
           (wC : ∀ _ : ↥C, Fin S.L → S.F) : Fin K → Fin S.L → S.F :=
    fun k => if hk : k ∈ C then wC ⟨k, hk⟩
             else wH ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have hZC_indep : ∀ w z, ZC (S.splitOmega.symm (w, z)) = ZC (S.splitOmega.symm (fun _ _ => 0, z)) := by
    intro w z; rfl
  -- Exact formula for P.pmf
  have hP_pmf : ∀ wH v s wC zc,
      P.pmf (wH, v, (s, (wC, zc))) =
        if (fun l => ∑ k ∈ U1 \ C, glue wH wC k l) = s then
          c0 * (Llaw (glue wH wC)).pmf (v, zc)
        else 0 := by
    intro wH v s wC zc
    unfold P ProbDist.map
    dsimp only
    rw [Fintype.sum_equiv S.splitOmega _ (fun p =>
      if (S.WSet (Hypergraph.honestUsers C) (S.splitOmega.symm p),
          V (S.splitOmega.symm p),
          (S.Sigma (U1 \ C) (S.splitOmega.symm p), S.D C (S.splitOmega.symm p))) =
         (wH, v, (s, (wC, zc)))
      then S.dist.pmf (S.splitOmega.symm p) else 0) (fun ω => by simp)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (glue wH wC)]
    · by_cases hs : (fun l => ∑ k ∈ U1 \ C, glue wH wC k l) = s
      · simp only [hs, ↓reduceIte]
        simp_rw [S.dist_pmf_split]
        unfold Llaw ProbDist.map
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hiff : ((S.WSet (Hypergraph.honestUsers C) (S.splitOmega.symm (glue wH wC, z)),
            V (S.splitOmega.symm (glue wH wC, z)),
            (S.Sigma (U1 \ C) (S.splitOmega.symm (glue wH wC, z)), S.D C (S.splitOmega.symm (glue wH wC, z)))) =
            (wH, v, (s, (wC, zc)))) ↔
            ((V (S.splitOmega.symm (glue wH wC, z)), ZC (S.splitOmega.symm (glue wH wC, z))) = (v, zc)) := by
          have h1 : S.WSet (Hypergraph.honestUsers C) (S.splitOmega.symm (glue wH wC, z)) = wH := by
            funext k
            change glue wH wC k.1 = wH k
            dsimp [glue]
            have hnk : k.1 ∉ C := (Finset.mem_sdiff.mp k.2).2
            rw [dite_eq_right (fun h => absurd h hnk)]
          have h2 : S.WSet C (S.splitOmega.symm (glue wH wC, z)) = wC := by
            funext k
            change glue wH wC k.1 = wC k
            dsimp [glue]
            simp [k.2]
          have h3 : S.Sigma (U1 \ C) (S.splitOmega.symm (glue wH wC, z)) = s := hs
          simp only [D, Prod.mk.injEq, h1, h2, h3, true_and]
          rfl
        by_cases hB : (V (S.splitOmega.symm (glue wH wC, z)), ZC (S.splitOmega.symm (glue wH wC, z))) = (v, zc)
        · have hA := hiff.mpr hB
          simp only [hA, hB, ↓reduceIte]; rfl
        · have hA : ¬ ((S.WSet (Hypergraph.honestUsers C) (S.splitOmega.symm (glue wH wC, z)),
              V (S.splitOmega.symm (glue wH wC, z)),
              (S.Sigma (U1 \ C) (S.splitOmega.symm (glue wH wC, z)), S.D C (S.splitOmega.symm (glue wH wC, z)))) =
              (wH, v, (s, (wC, zc)))) := fun h => hB (hiff.mp h)
          simp only [hA, hB, ↓reduceIte, mul_zero]
      · simp only [hs, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hne : ¬ ((S.WSet (Hypergraph.honestUsers C) (S.splitOmega.symm (glue wH wC, z)),
            V (S.splitOmega.symm (glue wH wC, z)),
            (S.Sigma (U1 \ C) (S.splitOmega.symm (glue wH wC, z)), S.D C (S.splitOmega.symm (glue wH wC, z)))) =
            (wH, v, (s, (wC, zc)))) := by
          intro h; exact hs (congrArg (fun t => t.2.2.1) h)
        simp [hne]
    · intro u _ hne
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne' : ¬ ((S.WSet (Hypergraph.honestUsers C) (S.splitOmega.symm (u, z)),
          V (S.splitOmega.symm (u, z)),
          (S.Sigma (U1 \ C) (S.splitOmega.symm (u, z)), S.D C (S.splitOmega.symm (u, z)))) =
          (wH, v, (s, (wC, zc)))) := by
        intro h
        apply hne; funext k
        dsimp [glue]
        split_ifs with hk
        · exact congrFun (congrArg (fun t => t.2.2.2.1) h) ⟨k, hk⟩
        · exact congrFun (congrArg Prod.fst h) ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Exact formulas for marginals Pxz, Pyz, Pz
  have hL_sum_v : ∀ w zc, (∑ v, (Llaw w).pmf (v, zc)) = KZC.pmf zc := by
    intro w zc
    unfold Llaw KZC ProbDist.map
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzc : ZC (S.splitOmega.symm (fun _ _ => 0, z)) = zc
    · have hzc' : ZC (S.splitOmega.symm (w, z)) = zc := (hZC_indep w z).trans hzc
      rw [Finset.sum_eq_single (V (S.splitOmega.symm (w, z)))]
      · simp [hzc, hzc']
      · intro v' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzc' : ZC (S.splitOmega.symm (w, z)) ≠ zc := fun h => hzc ((hZC_indep w z).symm.trans h)
      simp only [hzc, ↓reduceIte]
      refine Finset.sum_eq_zero fun v' _ => ?_
      simp [hzc']
  have hPxz : ∀ wH s wC zc,
      (P.map (fun t => (t.1, t.2.2))).pmf (wH, (s, (wC, zc))) =
        if (fun l => ∑ k ∈ U1 \ C, glue wH wC k l) = s then c0 * KZC.pmf zc else 0 := by
    intro wH s wC zc
    have hsum : (P.map (fun t => (t.1, t.2.2))).pmf (wH, (s, (wC, zc))) =
        ∑ v, P.pmf (wH, v, (s, (wC, zc))) := by
      unfold ProbDist.map
      dsimp only
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single wH]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single (s, (wC, zc))]
        · simp
        · intro z' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    by_cases hs : (fun l => ∑ k ∈ U1 \ C, glue wH wC k l) = s
    · simp only [hs, ↓reduceIte, hP_pmf, ← Finset.mul_sum, hL_sum_v]
    · simp only [hs, ↓reduceIte, hP_pmf, Finset.sum_const_zero]
  have hPyz : ∀ v s wC zc,
      (P.map (fun t => (t.2.1, t.2.2))).pmf (v, (s, (wC, zc))) =
        c0 * ∑ wH ∈ Finset.univ.filter (fun wH => (fun l => ∑ k ∈ U1 \ C, glue wH wC k l) = s),
          (Llaw (glue wH wC)).pmf (v, zc) := by
    intro v s wC zc
    have hsum : (P.map (fun t => (t.2.1, t.2.2))).pmf (v, (s, (wC, zc))) =
        ∑ wH, P.pmf (wH, v, (s, (wC, zc))) := by
      unfold ProbDist.map
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun wH _ => ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single (s, (wC, zc))]
        · simp
        · intro z' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v' _ hne
        refine Finset.sum_eq_zero fun z' _ => ?_
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simp_rw [hP_pmf]
    rw [← Finset.sum_filter, Finset.mul_sum]
  have hPz : ∀ s wC zc,
      (P.map (fun t => t.2.2)).pmf (s, (wC, zc)) =
        c0 * ((Finset.univ.filter (fun wH => (fun l => ∑ k ∈ U1 \ C, glue wH wC k l) = s)).card : ℝ) *
          KZC.pmf zc := by
    intro s wC zc
    have hsum : (P.map (fun t => t.2.2)).pmf (s, (wC, zc)) =
        ∑ v, (P.map (fun t => (t.2.1, t.2.2))).pmf (v, (s, (wC, zc))) := by
      unfold ProbDist.map
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.2.2 = (s, (wC, zc))
      · rw [Finset.sum_eq_single t.2.1]
        · simp [ht]
        · intro v' _ hne
          have : (t.2.1, t.2.2) ≠ (v', (s, (wC, zc))) := fun h => hne (congrArg Prod.fst h).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ht, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun v' _ => ?_
        have : (t.2.1, t.2.2) ≠ (v', (s, (wC, zc))) := fun h => ht (congrArg Prod.snd h)
        simp [this]
    rw [hsum]
    simp_rw [hPyz, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hL_sum_v, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [I2Cond_eq_condMutualInfo, condMutualInfo_eq_zero_iff]
  change P = condIndepDist P ↔ _
  constructor
  · intro hPeq w w' hagree hsum
    have hpmf : ∀ p, (Llaw w).pmf p = (Llaw w').pmf p := by
      rintro ⟨v, zc⟩
      let wH : ∀ _ : ↥(Hypergraph.honestUsers C), Fin S.L → S.F := fun k => w k.1
      let wH' : ∀ _ : ↥(Hypergraph.honestUsers C), Fin S.L → S.F := fun k => w' k.1
      let wC : ∀ _ : ↥C, Fin S.L → S.F := fun k => w k.1
      let s : Fin S.L → S.F := fun l => ∑ k ∈ U1 \ C, w k l
      have hgw : glue wH wC = w := by
        funext k; dsimp [glue, wH, wC]; split_ifs <;> rfl
      have hgw' : glue wH' wC = w' := by
        funext k; dsimp [glue, wH', wC]; split_ifs with hk
        · exact hagree k hk
        · rfl
      have h1 := congrArg (fun Q => Q.pmf (wH, v, (s, (wC, zc)))) hPeq
      have h2 := congrArg (fun Q => Q.pmf (wH', v, (s, (wC, zc)))) hPeq
      dsimp [condIndepDist] at h1 h2
      rw [hP_pmf, hPxz] at h1 h2
      rw [hgw] at h1
      rw [hgw'] at h2
      simp only [s, ↓reduceIte, hsum.symm] at h1 h2
      have hmul : c0 * (Llaw w).pmf (v, zc) = c0 * (Llaw w').pmf (v, zc) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hc0_pos) hmul
    suffices ∀ (A B : ProbDist _), (∀ p, A.pmf p = B.pmf p) → A = B from this _ _ hpmf
    intro A B h; cases A; cases B; congr; funext p; exact h p
  · intro hlaw
    have hpmf : ∀ p, P.pmf p = (condIndepDist P).pmf p := by
      rintro ⟨wH, v, ⟨s, ⟨wC, zc⟩⟩⟩
      dsimp [condIndepDist]
      rw [hP_pmf, hPxz, hPyz, hPz]
      by_cases hs : (fun l => ∑ k ∈ U1 \ C, glue wH wC k l) = s
      · simp only [hs, ↓reduceIte]
        set Fset := Finset.univ.filter (fun wH' => (fun l => ∑ k ∈ U1 \ C, glue wH' wC k l) = s)
        have hwH_mem : wH ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        have hF_pos : (0 : ℝ) < (Fset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨wH, hwH_mem⟩)
        have hsum_eq : (∑ wH' ∈ Fset, (Llaw (glue wH' wC)).pmf (v, zc)) =
            (Fset.card : ℝ) * (Llaw (glue wH wC)).pmf (v, zc) := by
          have hconst : ∀ wH' ∈ Fset, (Llaw (glue wH' wC)).pmf (v, zc) = (Llaw (glue wH wC)).pmf (v, zc) := by
            intro wH' hwH'
            have hlaw' := hlaw (glue wH' wC) (glue wH wC)
              (fun k hk => by simp [glue, hk])
              ((Finset.mem_filter.mp hwH').2.trans hs.symm)
            exact congrArg (fun Q => Q.pmf (v, zc)) hlaw'
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        by_cases hK0 : KZC.pmf zc = 0
        · have hL0 : (Llaw (glue wH wC)).pmf (v, zc) = 0 := by
            have hle : (Llaw (glue wH wC)).pmf (v, zc) ≤ ∑ v', (Llaw (glue wH wC)).pmf (v', zc) :=
              Finset.single_le_sum (fun v' _ => (Llaw (glue wH wC)).nonneg (v', zc)) (Finset.mem_univ v)
            have hge := (Llaw (glue wH wC)).nonneg (v, zc)
            rw [hL_sum_v, hK0] at hle
            linarith
          simp [hK0, hL0]
        · have hdenom : c0 * (Fset.card : ℝ) * KZC.pmf zc ≠ 0 :=
            mul_ne_zero (mul_ne_zero (ne_of_gt hc0_pos) (ne_of_gt hF_pos)) hK0
          simp only [hdenom, ↓reduceIte]
          field_simp [ne_of_gt hc0_pos, ne_of_gt hF_pos, hK0]
      · simp only [hs, ↓reduceIte, zero_mul, zero_div, ite_self]
    suffices ∀ (A B : ProbDist _), (∀ p, A.pmf p = B.pmf p) → A = B from this _ _ hpmf
    intro A B h; cases A; cases B; congr; funext p; exact h p

/-- **Lemma 1 Part 3 (`lem:prelim`)**: A scheme satisfies security for all coalitions `|C| ≤ T`
    if and only if it satisfies security for all maximal coalitions `|C| = T`. -/
theorem lem_prelim_coalition_chaining (hTU : T < U) (hUK : U < K) :
    S.IsSecure ↔
    ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card),
      C.card = T →
      IqCond S.q S.dist
        (S.WSet (Hypergraph.honestUsers C))
        (fun ω => (S.XAll ω, S.YSet U1 U1 hU1 Finset.Subset.rfl ω))
        (fun ω => (S.Sigma (U1 \ C) ω, S.D C ω)) = 0 := by
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  constructor
  · intro hsec U1 C hU1 hC; exact hsec U1 C hU1 (le_of_eq hC)
  · intro hmax U1 C' hU1 hC'
    unfold IqCond
    rw [div_eq_zero_iff]
    left
    rw [S.security_iff_law_eq U1 C' hU1]
    -- Helper: law equality for C ⊇ C' implies law equality for C' by marginalizing Z_{touch C \ touch C'}
    have hstep : ∀ (C : Finset (Fin K)), C' ⊆ C → C.card = T →
        ∀ (w w' : Fin K → Fin S.L → S.F),
          (∀ k ∈ C, w k = w' k) →
          (fun l => ∑ k ∈ U1 \ C, w k l) = (fun l => ∑ k ∈ U1 \ C, w' k l) →
          S.keyProductDist.map (fun z =>
            ((S.XAll (S.splitOmega.symm (w, z)), S.YSet U1 U1 hU1 Finset.Subset.rfl (S.splitOmega.symm (w, z))),
             S.ZEdges (H.colludingEdges C') (S.splitOmega.symm (w, z)))) =
          S.keyProductDist.map (fun z =>
            ((S.XAll (S.splitOmega.symm (w', z)), S.YSet U1 U1 hU1 Finset.Subset.rfl (S.splitOmega.symm (w', z))),
             S.ZEdges (H.colludingEdges C') (S.splitOmega.symm (w', z)))) := by
      intro C hsub hC w w' hagree hsum
      have hsecC := hmax U1 C hU1 hC
      unfold IqCond at hsecC
      have hI0 := (div_eq_zero_iff.mp hsecC).resolve_right (ne_of_gt hqpos)
      have hlawC := (S.security_iff_law_eq U1 C hU1).mp hI0 w w' hagree hsum
      -- Project ZEdges (colludingEdges C) down to ZEdges (colludingEdges C')
      have hcoll_sub : H.colludingEdges C' ⊆ H.colludingEdges C := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hnd⟩
        refine Finset.mem_filter.mpr ⟨heE, fun hd => hnd (Disjoint.mono_right hsub hd)⟩
      let proj : ((∀ k : Fin K, S.XType k) × (∀ k : ↥U1, S.YType U1 hU1 k.1)) ×
          (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C}, S.KeyType e.1) →
          ((∀ k : Fin K, S.XType k) × (∀ k : ↥U1, S.YType U1 hU1 k.1)) ×
          (∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ H.colludingEdges C'}, S.KeyType e.1) :=
        fun p => (p.1, fun e => p.2 ⟨e.1, hcoll_sub e.2⟩)
      have h1 := congrArg (ProbDist.map proj) hlawC
      rw [map_comp_eq, map_comp_eq] at h1
      exact h1
    -- Strong induction on the number of coordinates where w and w' differ
    suffices ∀ (m : ℕ) (w w' : Fin K → Fin S.L → S.F),
        (Finset.univ.filter (fun k : Fin K => w k ≠ w' k)).card ≤ m →
        (∀ k ∈ C', w k = w' k) →
        (fun l => ∑ k ∈ U1 \ C', w k l) = (fun l => ∑ k ∈ U1 \ C', w' k l) →
        S.keyProductDist.map (fun z =>
          ((S.XAll (S.splitOmega.symm (w, z)), S.YSet U1 U1 hU1 Finset.Subset.rfl (S.splitOmega.symm (w, z))),
           S.ZEdges (H.colludingEdges C') (S.splitOmega.symm (w, z)))) =
        S.keyProductDist.map (fun z =>
          ((S.XAll (S.splitOmega.symm (w', z)), S.YSet U1 U1 hU1 Finset.Subset.rfl (S.splitOmega.symm (w', z))),
           S.ZEdges (H.colludingEdges C') (S.splitOmega.symm (w', z)))) by
      intro w w' hagree hsum
      exact this K w w' (by simpa using Finset.card_filter_le Finset.univ (fun k : Fin K => w k ≠ w' k)) hagree hsum
    intro m
    induction m with
    | zero =>
      intro w w' hcard _ _
      have heq : w = w' := by
        funext k
        by_contra hne
        have : k ∈ Finset.univ.filter (fun k : Fin K => w k ≠ w' k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have := Finset.card_pos.mpr ⟨k, this⟩
        omega
      rw [heq]
    | succ m ih =>
      intro w w' hcard hagree hsum
      let Dset := Finset.univ.filter (fun k : Fin K => w k ≠ w' k)
      by_cases hD0 : Dset = ∅
      · have heq : w = w' := by
          funext k
          by_contra hne
          have hmem : k ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hD0] at hmem; exact Finset.notMem_empty _ hmem
        rw [heq]
      · -- Case 1: there exists j ∈ Dset \ U1
        by_cases hout : (Dset \ U1).Nonempty
        · obtain ⟨j, hj⟩ := hout
          have hjD : j ∈ Dset := (Finset.mem_sdiff.mp hj).1
          have hjU1 : j ∉ U1 := (Finset.mem_sdiff.mp hj).2
          have hjC' : j ∉ C' := fun h => (Finset.mem_filter.mp hjD).2 (hagree j h)
          -- Pick C ⊇ C' of size T avoiding j
          have havail : T - C'.card ≤ ((Finset.univ \ C').erase j).card := by
            have hj_in : j ∈ Finset.univ \ C' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjC'⟩
            rw [Finset.card_erase_of_mem hj_in, Finset.card_sdiff_of_subset (Finset.subset_univ C')]
            simp; omega
          obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq havail
          have hEC' : Disjoint C' E := by
            rw [Finset.disjoint_right]
            intro x hx hxC'
            exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hE_sub hx))).2 hxC'
          let C := C' ∪ E
          have hC_card : C.card = T := by
            rw [Finset.card_union_of_disjoint hEC', hE_card]; omega
          have hjC : j ∉ C := by
            intro h
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hjC' h1
            · exact (Finset.mem_erase.mp (hE_sub h2)).1 rfl
          let w1 : Fin K → Fin S.L → S.F := fun k => if k = j then w' j else w k
          have hstep1 := hstep C Finset.subset_union_left hC_card w w1
            (fun k hk => by dsimp [w1]; have hkj : k ≠ j := fun h => hjC (h ▸ hk); simp [hkj])
            (by funext l; refine Finset.sum_congr rfl fun k hk => ?_
                have hkj : k ≠ j := fun h => hjU1 (h ▸ (Finset.mem_sdiff.mp hk).1)
                simp [w1, hkj])
          have hD1 : (Finset.univ.filter (fun k : Fin K => w1 k ≠ w' k)) ⊆ Dset.erase j := by
            intro k hk
            have hne := (Finset.mem_filter.mp hk).2
            have hkj : k ≠ j := by intro h; subst h; simp [w1] at hne
            exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [w1, hkj] using hne⟩⟩
          have hcard1 : (Finset.univ.filter (fun k : Fin K => w1 k ≠ w' k)).card ≤ m := by
            have h1 := Finset.card_le_card hD1
            have h2 := Finset.card_erase_of_mem hjD
            change Dset.card ≤ m + 1 at hcard
            omega
          have hagree1 : ∀ k ∈ C', w1 k = w' k := fun k hk => by
            have hkj : k ≠ j := fun h => hjC' (h ▸ hk)
            simp [w1, hkj, hagree k hk]
          have hsum1 : (fun l => ∑ k ∈ U1 \ C', w1 k l) = (fun l => ∑ k ∈ U1 \ C', w' k l) := by
            rw [← hsum]; funext l; refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := fun h => hjU1 (h ▸ (Finset.mem_sdiff.mp hk).1)
            simp [w1, hkj]
          exact hstep1.trans (ih w1 w' hcard1 hagree1 hsum1)
        · -- Case 2: Dset ⊆ U1 \ C'
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hout
          have hD_sub : Dset ⊆ U1 \ C' := by
            intro k hk
            exact Finset.mem_sdiff.mpr ⟨hout hk, fun h => (Finset.mem_filter.mp hk).2 (hagree k h)⟩
          -- Dset must have size ≥ 2 (cannot be singleton because sums on U1 \ C' match)
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
          have hD_gt1 : (Dset.erase j).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hagree_other : ∀ k ∈ (U1 \ C').erase j, w k = w' k := by
              intro k hk
              by_contra hne
              have hmem : k ∈ Dset.erase j :=
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
              rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
            have hj_eq : w j = w' j := by
              funext l
              have h1 := congrFun hsum l
              rw [← Finset.add_sum_erase (U1 \ C') (fun k => w k l) (hD_sub hj),
                  ← Finset.add_sum_erase (U1 \ C') (fun k => w' k l) (hD_sub hj)] at h1
              have hrest : (∑ k ∈ (U1 \ C').erase j, w k l) = ∑ k ∈ (U1 \ C').erase j, w' k l :=
                Finset.sum_congr rfl fun k hk => congrFun (hagree_other k hk) l
              rw [hrest] at h1
              exact add_right_cancel h1
            exact (Finset.mem_filter.mp hj).2 hj_eq
          obtain ⟨i, hi⟩ := hD_gt1
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hiD : i ∈ Dset := Finset.mem_of_mem_erase hi
          have hiU1C' : i ∈ U1 \ C' := hD_sub hiD
          have hjU1C' : j ∈ U1 \ C' := hD_sub hj
          have hiC' : i ∉ C' := (Finset.mem_sdiff.mp hiU1C').2
          have hjC' : j ∉ C' := (Finset.mem_sdiff.mp hjU1C').2
          -- Pick C ⊇ C' of size T avoiding {i, j}
          have havail : T - C'.card ≤ ((Finset.univ \ C') \ {i, j}).card := by
            have hsub2 : ({i, j} : Finset (Fin K)) ⊆ Finset.univ \ C' := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiC'⟩
              · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjC'⟩
            rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hij,
                Finset.card_sdiff_of_subset (Finset.subset_univ C')]
            simp; omega
          obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq havail
          have hEC' : Disjoint C' E := by
            rw [Finset.disjoint_right]
            intro x hx hxC'
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hE_sub hx)).1).2 hxC'
          let C := C' ∪ E
          have hC_card : C.card = T := by
            rw [Finset.card_union_of_disjoint hEC', hE_card]; omega
          have hiC : i ∉ C := by
            intro h; rcases Finset.mem_union.mp h with h1 | h2
            · exact hiC' h1
            · exact (Finset.mem_sdiff.mp (hE_sub h2)).2 (Finset.mem_insert_self i _)
          have hjC : j ∉ C := by
            intro h; rcases Finset.mem_union.mp h with h1 | h2
            · exact hjC' h1
            · exact (Finset.mem_sdiff.mp (hE_sub h2)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
          let w1 : Fin K → Fin S.L → S.F := fun k =>
            if k = j then w' j
            else if k = i then fun l => w i l + (w j l - w' j l)
            else w k
          have hsum_same : ∀ (A : Finset (Fin K)), i ∈ A → j ∈ A →
              (fun l => ∑ k ∈ A, w k l) = (fun l => ∑ k ∈ A, w1 k l) := by
            intro A hiA hjA
            funext l
            rw [← Finset.add_sum_erase A (fun k => w k l) hjA,
                ← Finset.add_sum_erase A (fun k => w1 k l) hjA]
            have hiAe : i ∈ A.erase j := Finset.mem_erase.mpr ⟨hij, hiA⟩
            rw [← Finset.add_sum_erase (A.erase j) (fun k => w k l) hiAe,
                ← Finset.add_sum_erase (A.erase j) (fun k => w1 k l) hiAe]
            have hrest : (∑ k ∈ (A.erase j).erase i, w k l) = ∑ k ∈ (A.erase j).erase i, w1 k l := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
              simp [w1, hki, hkj]
            rw [hrest]
            simp only [w1, ↓reduceIte, hij]
            ring
          have hiU1C : i ∈ U1 \ C := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hiU1C').1, hiC⟩
          have hjU1C : j ∈ U1 \ C := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hjU1C').1, hjC⟩
          have hstep1 := hstep C Finset.subset_union_left hC_card w w1
            (fun k hk => by
              have hkj : k ≠ j := fun h => hjC (h ▸ hk)
              have hki : k ≠ i := fun h => hiC (h ▸ hk)
              simp [w1, hkj, hki])
            (hsum_same (U1 \ C) hiU1C hjU1C)
          have hD1 : (Finset.univ.filter (fun k : Fin K => w1 k ≠ w' k)) ⊆ Dset.erase j := by
            intro k hk
            have hne := (Finset.mem_filter.mp hk).2
            have hkj : k ≠ j := by intro h; subst h; simp [w1] at hne
            refine Finset.mem_erase.mpr ⟨hkj, ?_⟩
            by_cases hki : k = i
            · subst hki; exact hiD
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [w1, hkj, hki] using hne⟩
          have hcard1 : (Finset.univ.filter (fun k : Fin K => w1 k ≠ w' k)).card ≤ m := by
            have h1 := Finset.card_le_card hD1
            have h2 := Finset.card_erase_of_mem hj
            change Dset.card ≤ m + 1 at hcard
            omega
          have hagree1 : ∀ k ∈ C', w1 k = w' k := fun k hk => by
            have hkj : k ≠ j := fun h => hjC' (h ▸ hk)
            have hki : k ≠ i := fun h => hiC' (h ▸ hk)
            simp [w1, hkj, hki, hagree k hk]
          have hsum1 : (fun l => ∑ k ∈ U1 \ C', w1 k l) = (fun l => ∑ k ∈ U1 \ C', w' k l) :=
            (hsum_same (U1 \ C') hiU1C' hjU1C').symm.trans hsum
          exact hstep1.trans (ih w1 w' hcard1 hagree1 hsum1)

end SecAggScheme

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
