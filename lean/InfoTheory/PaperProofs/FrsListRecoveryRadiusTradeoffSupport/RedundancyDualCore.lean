import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.FiberRank

/-!
# Lemmas 5 & 6 and Theorem 3(1) (`r ∈ {0, 1, 2}`): Projective Helly, Bad Lines, and Affine-Redundancy Duality

Formalizes:
- **Lemma 6 (`lem:proj-helly`)**: Projective Helly Fact for 2D subspaces pairwise meeting in 1D.
- **Lemma 5 (`lem:bad-lines`)**: Distinct 1D bad lines span a bad 2D plane.
- **Theorem 3(1)** for `r ∈ {0, 1, 2}` over an arbitrary field `F`, plus field-independent
  tightness witnesses for `d₀ ≥ 2r`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module

/-! ### 1. Lemma 6 (`lem:proj-helly`): Projective Helly Fact -/

/-- **Lemma 6 (`lem:proj-helly`)**:
If a family `F_fam` of 2D subspaces of a vector space `W` (with `dim W ≥ 1`) satisfies
`dim(P₁ ⊓ P₂) = 1` for all distinct `P₁, P₂ ∈ F_fam`, then either all `P ∈ F_fam` contain a
common 1D line `M`, or all `P ∈ F_fam` lie inside a common 3D subspace `H ≤ W`. -/
theorem lemma_proj_helly {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hW : 1 ≤ finrank F W)
    (F_fam : Set (Submodule F W))
    (hdim2 : ∀ P ∈ F_fam, finrank F P = 2)
    (hinter1 : ∀ P₁ ∈ F_fam, ∀ P₂ ∈ F_fam, P₁ ≠ P₂ → finrank F ↥(P₁ ⊓ P₂) = 1) :
    (∃ M : Submodule F W, finrank F M = 1 ∧ ∀ P ∈ F_fam, M ≤ P) ∨
    (∃ H : Submodule F W, finrank F H = 3 ∧ ∀ P ∈ F_fam, P ≤ H) := by
  classical
  by_cases h1 : ∀ P₁ ∈ F_fam, ∀ P₂ ∈ F_fam, P₁ = P₂
  · by_cases hne : F_fam.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      have hP0_dim : finrank F P₀ = 2 := hdim2 P₀ hP₀
      have hP0_ne : P₀ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hP0_dim; omega
      rw [Submodule.ne_bot_iff] at hP0_ne
      obtain ⟨v, hvP0, hv0⟩ := hP0_ne
      let M : Submodule F W := Submodule.span F {v}
      have hM_dim : finrank F M = 1 := finrank_span_singleton hv0
      left
      refine ⟨M, hM_dim, fun P hP => ?_⟩
      rw [h1 P hP P₀ hP₀]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvP0)
    · have hW_ne : (⊤ : Submodule F W) ≠ ⊥ := fun h => by
        have : finrank F W = 0 := by rw [← finrank_top F W, h, finrank_bot]
        omega
      rw [Submodule.ne_bot_iff] at hW_ne
      obtain ⟨v, _, hv0⟩ := hW_ne
      left
      refine ⟨Submodule.span F {v}, finrank_span_singleton hv0, fun P hP => ?_⟩
      exact absurd ⟨P, hP⟩ hne
  · push Not at h1
    rcases h1 with ⟨P₁, hP₁, P₂, hP₂, hne12⟩
    let M : Submodule F W := P₁ ⊓ P₂
    have hM_dim : finrank F M = 1 := hinter1 P₁ hP₁ P₂ hP₂ hne12
    by_cases hall : ∀ P ∈ F_fam, M ≤ P
    · exact Or.inl ⟨M, hM_dim, hall⟩
    · push Not at hall
      rcases hall with ⟨P₃, hP₃, hnotM3⟩
      let H : Submodule F W := P₁ ⊔ P₂
      have hH_dim : finrank F H = 3 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
        have h1 := hdim2 P₁ hP₁
        have h2 := hdim2 P₂ hP₂
        dsimp only [H, M] at hM_dim ⊢
        omega
      have hleH_of_notM : ∀ P ∈ F_fam, ¬ (M ≤ P) → P ≤ H := by
        intro P hP hnotM
        have hne1 : P ≠ P₁ := fun h => hnotM (by rw [h]; exact inf_le_left)
        have hne2 : P ≠ P₂ := fun h => hnotM (by rw [h]; exact inf_le_right)
        have h1dim : finrank F ↥(P ⊓ P₁) = 1 := hinter1 P hP P₁ hP₁ hne1
        have h2dim : finrank F ↥(P ⊓ P₂) = 1 := hinter1 P hP P₂ hP₂ hne2
        have hinf0 : finrank F ↥((P ⊓ P₁) ⊓ (P ⊓ P₂)) = 0 := by
          have heq : (P ⊓ P₁) ⊓ (P ⊓ P₂) = P ⊓ M := by
            ext x; simp [M, and_comm, and_left_comm, and_assoc]
          rw [heq]
          by_contra hpos
          have hge1 : 1 ≤ finrank F ↥(P ⊓ M) := Nat.pos_of_ne_zero hpos
          have hle1 : finrank F ↥(P ⊓ M) ≤ finrank F M := Submodule.finrank_mono inf_le_right
          have hEq : P ⊓ M = M := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
          exact hnotM (inf_eq_right.mp hEq)
        have hsup_dim : finrank F ↥((P ⊓ P₁) ⊔ (P ⊓ P₂)) = 2 := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ P₁) (P ⊓ P₂)
          omega
        have hsup_le_P : (P ⊓ P₁) ⊔ (P ⊓ P₂) ≤ P := sup_le inf_le_left inf_le_left
        have hP_eq : (P ⊓ P₁) ⊔ (P ⊓ P₂) = P :=
          Submodule.eq_of_le_of_finrank_eq hsup_le_P (by rw [hsup_dim, hdim2 P hP])
        rw [← hP_eq]
        exact sup_le (le_trans inf_le_right le_sup_left) (le_trans inf_le_right le_sup_right)
      have hP₃_le : P₃ ≤ H := hleH_of_notM P₃ hP₃ hnotM3
      right
      refine ⟨H, hH_dim, fun P hP => ?_⟩
      by_cases hMP : M ≤ P
      · have hne3 : P ≠ P₃ := fun h => hnotM3 (h ▸ hMP)
        have h3dim : finrank F ↥(P ⊓ P₃) = 1 := hinter1 P hP P₃ hP₃ hne3
        have hinf0 : finrank F ↥(M ⊓ (P ⊓ P₃)) = 0 := by
          have heq : M ⊓ (P ⊓ P₃) = M ⊓ P₃ := by
            ext x; simp only [Submodule.mem_inf]
            exact ⟨fun ⟨hM, _, h3⟩ => ⟨hM, h3⟩, fun ⟨hM, h3⟩ => ⟨hM, hMP hM, h3⟩⟩
          rw [heq]
          by_contra hpos
          have hge1 : 1 ≤ finrank F ↥(M ⊓ P₃) := Nat.pos_of_ne_zero hpos
          have hle1 : finrank F ↥(M ⊓ P₃) ≤ finrank F M := Submodule.finrank_mono inf_le_left
          have hEq : M ⊓ P₃ = M := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
          exact hnotM3 (inf_eq_left.mp hEq)
        have hsup_dim : finrank F ↥(M ⊔ (P ⊓ P₃)) = 2 := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq M (P ⊓ P₃)
          omega
        have hP_eq : M ⊔ (P ⊓ P₃) = P :=
          Submodule.eq_of_le_of_finrank_eq (sup_le hMP inf_le_left) (by rw [hsup_dim, hdim2 P hP])
        rw [← hP_eq]
        exact sup_le (le_trans inf_le_left le_sup_left) (le_trans inf_le_right hP₃_le)
      · exact hleH_of_notM P hP hMP

/-! ### 2. Affine-Relation Space Helpers -/

instance instFiniteDimensionalBalanced {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    [DecidableEq β] (g : α → β) : FiniteDimensional F (Balanced F g) := by
  unfold Balanced; infer_instance

instance instFiniteDimensionalAffRelK {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : Finset V) (K : Submodule F V) : FiniteDimensional F (affRelK F S K) := by
  unfold affRelK; infer_instance

/-- Every balanced function `c ∈ Balanced F g` has total sum `0`. -/
lemma balanced_sum_eq_zero {F α β : Type*} [Field F] [Fintype α] [Fintype β] {inst : DecidableEq β}
    (g : α → β) (c : @Balanced F _ α β _ inst g) : ∑ a : α, c.val a = 0 := by
  let _ : DecidableEq β := inst
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_eq_zero fun j _ => fiber_zero c j

/-- Any function `c : T → F` with total sum `0` is balanced on the trivial quotient `V ⧸ ⊤`. -/
lemma mem_balanced_top {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Finset V) (c : T → F) (hsum : ∑ y : T, c y = 0) :
    @Membership.mem (T → F) (Submodule F (T → F)) _
      (@Balanced F _ (↥T) (OccupiedCosets T (⊤ : Submodule F V)) _
        (@Subtype.instDecidableEq _ _ (Classical.decEq _)) (cosetMap T (⊤ : Submodule F V))) c := by
  let _ : DecidableEq (V ⧸ (⊤ : Submodule F V)) := Classical.decEq _
  rw [LinearMap.mem_ker]
  ext j
  change (∑ y : T with cosetMap T (⊤ : Submodule F V) y = j, c y) = 0
  have hall : ∀ y : T, cosetMap T (⊤ : Submodule F V) y = j := fun y =>
    Subtype.ext (Subsingleton.elim _ _)
  convert hsum using 1
  rw [Finset.sum_subset (Finset.filter_subset _ _)]
  intro y _ hnot
  exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hall y⟩) hnot

/-- In a 1-dimensional `affRel F S`, any relation is a scalar multiple of any nonzero relation. -/
lemma exists_pair_comb_of_finrank_two {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hdim : finrank F W = 2) {v₁ v₂ : W} (hv₁ : v₁ ≠ 0)
    (hv₂ : ∀ α : F, α • v₁ ≠ v₂) (w : W) :
    ∃ α β : F, α • v₁ + β • v₂ = w := by
  have htop : Submodule.span F ({v₁, v₂} : Set W) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hli : LinearIndependent F ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_two] at ha
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have ha1 : a 1 = 0 := by
        by_contra hnz
        have h1 : a 1 • v₂ = -(a 0 • v₁) := eq_neg_of_add_eq_zero_right ha
        have h2 : (-(a 1)⁻¹ * a 0) • v₁ = v₂ := by
          symm; rw [← inv_smul_smul₀ hnz v₂, h1, smul_neg, smul_smul, ← neg_smul, neg_mul]
        exact hv₂ (-(a 1)⁻¹ * a 0) h2
      have ha0 : a 0 = 0 := by
        rw [ha1, zero_smul, add_zero] at ha
        exact (smul_eq_zero.mp ha).resolve_right hv₁
      intro j; fin_cases j; exact ha0; exact ha1
    have hrange : Set.range ![v₁, v₂] = {v₁, v₂} := by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hw : w ∈ Submodule.span F ({v₁, v₂} : Set W) := by rw [htop]; trivial
  exact Submodule.mem_span_pair.mp hw

lemma exists_smul_eq_of_affRel_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : Finset V) (hR1 : finrank F (affRel F S) = 1) {v : affRel F S} (hv : v ≠ 0) (w : affRel F S) :
    ∃ α : F, α • v = w := by
  have h1 : finrank F (Submodule.span F ({v} : Set ↥(affRel F S))) = 1 :=
    finrank_span_singleton (K := F) (V := ↥(affRel F S)) hv
  have htop : Submodule.span F ({v} : Set ↥(affRel F S)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (K := F) (V := ↥(affRel F S)) (h1.trans hR1.symm)
  have hw : w ∈ Submodule.span F ({v} : Set ↥(affRel F S)) := by rw [htop]; trivial
  exact Submodule.mem_span_singleton.mp hw

/-- Support of an affine relation `c ∈ affRelK F S K`. -/
def relSupport {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Finset V} {K : Submodule F V} (c : affRelK F S K) : Finset V :=
  letI := Classical.decEq F
  letI := Classical.decEq V
  (S.attach.filter fun x => c.val.val x ≠ 0).image Subtype.val

lemma relSupport_subset {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Finset V} {K : Submodule F V} (c : affRelK F S K) :
    relSupport c ⊆ S := by
  classical
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
  exact x.property

lemma mem_relSupport_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Finset V} {K : Submodule F V} (c : affRelK F S K) (p : V) :
    p ∈ relSupport c ↔ ∃ hp : p ∈ S, c.val.val ⟨p, hp⟩ ≠ 0 := by
  classical
  simp only [relSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hne, rfl⟩; exact ⟨ha, hne⟩
  · rintro ⟨hp, hne⟩; exact ⟨p, hp, hne, rfl⟩

/-- Every `c ∈ affRelK F S K` has total coefficient sum `0` and vector sum `0`. -/
lemma affRelK_sum_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Finset V} {K : Submodule F V} (c : affRelK F S K) :
    (∑ x : S, c.val.val x = 0) ∧ (∑ x : S, c.val.val x • x.val = 0) := by
  classical
  constructor
  · rw [← Finset.sum_fiberwise_of_maps_to (g := cosetMap S K) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_eq_zero fun j _ => fiber_zero c.val j
  · exact LinearMap.mem_ker.mp c.property

/-- Any nonzero affine relation `c ∈ R_K(S)` has support of size at least `3`. -/
lemma three_le_card_relSupport {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Finset V} {K : Submodule F V} (c : affRelK F S K) (hc : c ≠ 0) :
    3 ≤ (relSupport c).card := by
  classical
  obtain ⟨hsum_zero, hvec_zero⟩ := affRelK_sum_zero c
  have hT_ne : (relSupport c).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc
    apply Subtype.ext; apply Subtype.ext; funext x
    by_contra hnz
    have hmem : x.val ∈ relSupport c := (mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  by_contra hlt
  have hle2 : (relSupport c).card ≤ 2 := by omega
  rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
  · -- |relSupport c| = 1: single nonzero entry contradicts hsum_zero
    have heq1 : (relSupport c).card = 1 := by
      have := Finset.card_pos.mpr hT_ne; omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp heq1
    have hpS : p ∈ relSupport c := by rw [hp]; exact Finset.mem_singleton_self p
    rcases (mem_relSupport_iff c p).mp hpS with ⟨hp_in, hcp_ne⟩
    have hsingle : ∑ x : S, c.val.val x = c.val.val ⟨p, hp_in⟩ := by
      rw [Finset.sum_eq_single ⟨p, hp_in⟩]
      · intro x _ hne
        by_contra hnz
        have hxT : x.val ∈ relSupport c := (mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩
        rw [hp, Finset.mem_singleton] at hxT
        exact hne (Subtype.ext hxT)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle] at hsum_zero
    exact hcp_ne hsum_zero
  · -- |relSupport c| = 2: {p, q} with p ≠ q, c_p + c_q = 0 and c_p • p + c_q • q = 0 ⇒ p = q
    obtain ⟨p, q, hpq, hT_eq⟩ := Finset.card_eq_two.mp heq2
    have hpT : p ∈ relSupport c := by rw [hT_eq]; simp
    have hqT : q ∈ relSupport c := by rw [hT_eq]; simp
    rcases (mem_relSupport_iff c p).mp hpT with ⟨hpS, hcp_ne⟩
    rcases (mem_relSupport_iff c q).mp hqT with ⟨hqS, hcq_ne⟩
    have hpair_ne : (⟨p, hpS⟩ : S) ≠ ⟨q, hqS⟩ := fun h => hpq (Subtype.mk.inj h)
    have hsum2 : ∑ x : S, c.val.val x = c.val.val ⟨p, hpS⟩ + c.val.val ⟨q, hqS⟩ := by
      rw [Finset.sum_eq_add ⟨p, hpS⟩ ⟨q, hqS⟩ hpair_ne]
      · intro x _ ⟨h1, h2⟩
        by_contra hnz
        have hxT : x.val ∈ relSupport c := (mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩
        rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with hEq | hEq
        · exact h1 (Subtype.ext hEq)
        · exact h2 (Subtype.ext hEq)
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hvec2 : ∑ x : S, c.val.val x • x.val = c.val.val ⟨p, hpS⟩ • p + c.val.val ⟨q, hqS⟩ • q := by
      rw [Finset.sum_eq_add ⟨p, hpS⟩ ⟨q, hqS⟩ hpair_ne]
      · intro x _ ⟨h1, h2⟩
        have hcz : c.val.val x = 0 := by
          by_contra hnz
          have hxT : x.val ∈ relSupport c := (mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩
          rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with hEq | hEq
          · exact h1 (Subtype.ext hEq)
          · exact h2 (Subtype.ext hEq)
        simp [hcz]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum2] at hsum_zero
    rw [hvec2] at hvec_zero
    have hcq_eq : c.val.val ⟨q, hqS⟩ = -c.val.val ⟨p, hpS⟩ := eq_neg_of_add_eq_zero_right hsum_zero
    rw [hcq_eq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hvec_zero
    have hsub0 : p - q = 0 := (smul_eq_zero.mp hvec_zero).resolve_left hcp_ne
    exact hpq (sub_eq_zero.mp hsub0)

/-- Natural inclusion `R_K(S) →ₗ[F] R(S)` (and more generally `K₁ ≤ K₂ → R_{K₁}(S) →ₗ[F] R_{K₂}(S)`). -/
def affRelK_mono_map {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : Finset V) {K₁ K₂ : Submodule F V} (hK : K₁ ≤ K₂) :
    affRelK F S K₁ →ₗ[F] affRelK F S K₂ where
  toFun c :=
    ⟨⟨c.val.val, by
      classical
      rw [LinearMap.mem_ker]
      ext ⟨q₂, hq₂⟩
      change (∑ x : S with cosetMap S K₂ x = ⟨q₂, hq₂⟩, c.val.val x) = 0
      -- Partition {x : S | K₂.mkQ x = q₂} by K₁.mkQ x
      let fibers : Finset (OccupiedCosets S K₁) :=
        Finset.univ.filter fun j => ∀ x : S, cosetMap S K₁ x = j → cosetMap S K₂ x = ⟨q₂, hq₂⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := cosetMap S K₁) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hex : ∃ x : S, cosetMap S K₁ x = j ∧ cosetMap S K₂ x = ⟨q₂, hq₂⟩
      · rcases hex with ⟨x₀, hx₀1, hx₀2⟩
        have hfilt : (Finset.univ.filter fun x : S => cosetMap S K₂ x = ⟨q₂, hq₂⟩).filter
            (fun x : S => cosetMap S K₁ x = j) =
            Finset.univ.filter (fun x : S => cosetMap S K₁ x = j) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hx1
          have hsub : x.val - x₀.val ∈ K₁ := cosetMap_sub_mem S K₁ x x₀ (hx1.trans hx₀1.symm)
          have hsub2 : x.val - x₀.val ∈ K₂ := hK hsub
          have hmk2 : K₂.mkQ x.val = K₂.mkQ x₀.val := (Submodule.Quotient.eq K₂).mpr hsub2
          exact Subtype.ext (hmk2.trans (congrArg Subtype.val hx₀2))
        rw [hfilt]
        exact fiber_zero c.val j
      · have hemp : (Finset.univ.filter fun x : S => cosetMap S K₂ x = ⟨q₂, hq₂⟩).filter
            (fun x : S => cosetMap S K₁ x = j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hex ⟨x, hx.2, hx.1⟩
        rw [hemp, Finset.sum_empty]⟩,
    c.property⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma affRelK_mono_injective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : Finset V) {K₁ K₂ : Submodule F V} (hK : K₁ ≤ K₂) :
    Function.Injective (affRelK_mono_map S hK) := by
  intro c₁ c₂ h
  apply Subtype.ext; apply Subtype.ext
  exact congrArg (fun x => x.val.val) h

lemma finrank_affRelK_mono {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : Finset V) {K₁ K₂ : Submodule F V} (hK : K₁ ≤ K₂) :
    finrank F (affRelK F S K₁) ≤ finrank F (affRelK F S K₂) :=
  LinearMap.finrank_le_finrank_of_injective (affRelK_mono_injective S hK)

lemma affRelK_mono_surjective_of_finrank_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : Finset V) {K : Submodule F V}
    (hfin : finrank F (affRelK F S K) = finrank F (affRel F S)) :
    Function.Surjective (affRelK_mono_map S (le_top : K ≤ ⊤)) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq (K := F) (V := ↥(affRel F S))
  rw [LinearMap.finrank_range_of_inj (affRelK_mono_injective S le_top), hfin]

/-- Dimension of `R(S) = affRel F S` equals `|S| - 1 - affDim F S` (for nonempty `S`). -/
lemma finrank_affRel_eq_redundancy {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Finset V} (hS : S.Nonempty) :
    finrank F (affRel F S) = affRedundancy F S := by
  classical
  have h1 := (lemma_rank_nullity_identity (F := F) S ⊤).2.1
  -- deltaInf S ⊤ = S.card - 1 (since V ⧸ ⊤ is subsingleton)
  have hdelta : deltaInf S (⊤ : Submodule F V) = S.card - 1 := by
    unfold deltaInf
    have htop_card : @Finset.card (V ⧸ (⊤ : Submodule F V))
        (@Finset.image V (V ⧸ (⊤ : Submodule F V)) (Classical.decEq _) (⊤ : Submodule F V).mkQ S) = 1 := by
      obtain ⟨p₀, hp₀⟩ := hS
      have heq : @Finset.image V (V ⧸ (⊤ : Submodule F V)) (Classical.decEq _) (⊤ : Submodule F V).mkQ S =
          {(⊤ : Submodule F V).mkQ p₀} := by
        ext q
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨p, _, rfl⟩
          exact (Submodule.Quotient.eq (⊤ : Submodule F V)).mpr trivial
        · rintro rfl; exact ⟨p₀, hp₀, rfl⟩
      rw [heq, Finset.card_singleton]
    rw [htop_card]
  -- range (phiK F S ⊤) = affDiffSpan F S!
  have hrange : LinearMap.range (phiK F S ⊤) = affDiffSpan F S := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      obtain ⟨p₀, hp₀⟩ := hS
      have hsum0 : ∑ x : S, c.val x = 0 := balanced_sum_eq_zero _ c
      have heq : (∑ x : S, c.val x • x.val) = ∑ x : S, c.val x • (x.val - p₀) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
      change (∑ x : S, c.val x • x.val) ∈ affDiffSpan F S
      rw [heq]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.val, x.property, p₀, hp₀, rfl⟩)
    · rw [affDiffSpan, Submodule.span_le]
      rintro v ⟨p, hp, q, hq, rfl⟩
      by_cases hpq : p = q
      · subst hpq; rw [sub_self]; exact Submodule.zero_mem _
      · let c_fun : S → F := fun x => if x.val = p then 1 else if x.val = q then -1 else 0
        have hc_sum : ∑ x : S, c_fun x = 0 := by
          rw [Finset.sum_eq_add ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hpq (Subtype.mk.inj h))]
          · simp [c_fun, Ne.symm hpq]
          · intro x _ ⟨h1, h2⟩
            have h1' : x.val ≠ p := fun h => h1 (Subtype.ext h)
            have h2' : x.val ≠ q := fun h => h2 (Subtype.ext h)
            simp [c_fun, h1', h2']
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        have hc_bal := mem_balanced_top (F := F) S c_fun hc_sum
        refine ⟨⟨c_fun, hc_bal⟩, ?_⟩
        change ∑ x : S, c_fun x • x.val = p - q
        rw [Finset.sum_eq_add ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hpq (Subtype.mk.inj h))]
        · simp [c_fun, Ne.symm hpq, sub_eq_add_neg]
        · intro x _ ⟨h1, h2⟩
          have h1' : x.val ≠ p := fun h => h1 (Subtype.ext h)
          have h2' : x.val ≠ q := fun h => h2 (Subtype.ext h)
          simp [c_fun, h1', h2']
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdelta, hrange] at h1
  change S.card - 1 = finrank F (affDiffSpan F S) + finrank F (affRel F S) at h1
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  unfold affRedundancy affDim
  omega

section
open scoped Classical

/-- Embedding `R_K(T)` into `R_K(S)` for any subset `T ⊆ S` (zero-padding outside `T`). -/
def affRelK_extend {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {T S : Finset V} (hTS : T ⊆ S) (K : Submodule F V) :
    affRelK F T K →ₗ[F] affRelK F S K where
  toFun c :=
    ⟨⟨fun x => if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0, by
      rw [LinearMap.mem_ker]; ext ⟨q, hq⟩
      change (∑ x : S with cosetMap S K x = ⟨q, hq⟩, if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0) = 0
      by_cases hqT : q ∈ T.image K.mkQ
      · have h0 := fiber_zero c.val ⟨q, hqT⟩
        trans (∑ i : T with cosetMap T K i = ⟨q, hqT⟩, c.val.val i)
        · have hfilt : (∑ x : S with cosetMap S K x = ⟨q, hq⟩,
              if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0) =
              ∑ x ∈ (Finset.univ.filter fun x : S => cosetMap S K x = ⟨q, hq⟩).filter (fun x : S => x.val ∈ T),
                if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0 := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x hx hnot
            have hnt : x.val ∉ T := fun ht => hnot (Finset.mem_filter.mpr ⟨hx, ht⟩)
            simp [hnt]
          rw [hfilt]
          refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact Subtype.ext (congrArg Subtype.val hx.1 : K.mkQ x.val = q)
          · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨⟨y.val, hTS y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Subtype.ext (congrArg Subtype.val hy : K.mkQ y.val = q)⟩, y.property⟩, rfl⟩
          · intro x hx; simp [(Finset.mem_filter.mp hx).2]
        · exact h0
      · apply Finset.sum_eq_zero
        intro x hx
        have hnt : x.val ∉ T := by
          intro ht
          have hmk : K.mkQ x.val = q := congrArg Subtype.val (Finset.mem_filter.mp hx).2
          exact hqT (Finset.mem_image.mpr ⟨x.val, ht, hmk⟩)
        simp [hnt]⟩,
    by
      change (∑ x : S, (if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0) • x.val) = 0
      have hvec := (affRelK_sum_zero c).2
      trans (∑ y : T, c.val.val y • y.val)
      · have hfilt : (∑ x : S, (if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0) • x.val) =
            ∑ x : S with x.val ∈ T, (if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0) • x.val := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro x _ hnot
          have hnt : x.val ∉ T := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          simp [hnt]
        rw [hfilt]
        refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro y _; exact ⟨⟨y.val, hTS y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
        · intro x hx; simp [(Finset.mem_filter.mp hx).2]
      · exact hvec⟩
  map_add' := fun a b => by
    apply Subtype.ext; apply Subtype.ext; funext x
    change (if hx : x.val ∈ T then (a.val.val ⟨x.val, hx⟩ + b.val.val ⟨x.val, hx⟩) else 0) =
      (if hx : x.val ∈ T then a.val.val ⟨x.val, hx⟩ else 0) +
      (if hx : x.val ∈ T then b.val.val ⟨x.val, hx⟩ else 0)
    split_ifs <;> simp
  map_smul' := fun r a => by
    apply Subtype.ext; apply Subtype.ext; funext x
    change (if hx : x.val ∈ T then r * a.val.val ⟨x.val, hx⟩ else 0) =
      r * (if hx : x.val ∈ T then a.val.val ⟨x.val, hx⟩ else 0)
    split_ifs <;> simp

lemma affRelK_extend_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {T S : Finset V} (hTS : T ⊆ S) (K : Submodule F V) (c : affRelK F T K) (x : S) :
    (affRelK_extend hTS K c).val.val x =
      if hx : x.val ∈ T then c.val.val ⟨x.val, hx⟩ else 0 := rfl

end

lemma affRelK_extend_injective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {T S : Finset V} (hTS : T ⊆ S) (K : Submodule F V) :
    Function.Injective (affRelK_extend hTS K) := by
  classical
  intro c₁ c₂ h
  apply Subtype.ext; apply Subtype.ext; funext y
  have hfun := congrFun (congrArg (fun z => z.val.val) h) ⟨y.val, hTS y.property⟩
  rw [affRelK_extend_apply, affRelK_extend_apply, dite_eq_left y.property, dite_eq_left y.property] at hfun
  exact hfun

lemma finrank_affRelK_subset_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {T S : Finset V} (hTS : T ⊆ S) (K : Submodule F V) :
    finrank F (affRelK F T K) ≤ finrank F (affRelK F S K) :=
  LinearMap.finrank_le_finrank_of_injective (affRelK_extend_injective hTS K)

/-! ### 3. Theorem 3(1) for `r ∈ {0, 1, 2}` Over Arbitrary Fields -/

/-- **Theorem 3 (`thm:redundancy-dual`), Part 1 (`r ∈ {0, 1, 2}`)**:
For any finite set `S` in a finite-dimensional vector space `V` over an arbitrary field `F` with
affine dimension `d₀ = affDim F S` and affine redundancy `r = affRedundancy F S ∈ {0, 1, 2}`,
`S` admits a `DualCertInf` of cost at most `d₀ + 2 * r`, hence `C_BL(∞, S) ≤ d₀ + 2 * r`. -/
theorem theorem_redundancy_dual_r_le_2 {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (S : Finset V) (hr : affRedundancy F S ≤ 2) :
    ∃ D : DualCertInf F S, D.cost ≤ (affDim F S : ℝ) + 2 * (affRedundancy F S : ℝ) := by
  classical
  let V₀ := affDiffSpan F S
  by_cases hS_emp : ¬ S.Nonempty
  · rw [Finset.not_nonempty_iff_eq_empty] at hS_emp; subst hS_emp
    refine ⟨⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun K => by simp [deltaInf]⟩, ?_⟩
    simp only [DualCertInf.cost, Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  push Not at hS_emp
  have hdimR : finrank F (affRel F S) = affRedundancy F S := finrank_affRel_eq_redundancy hS_emp
  -- Note: for any K ≤ V, im(Φ_K) ≤ K ⊓ V₀, so Δ_∞(S mod K) ≤ dim(K ⊓ V₀) + dim(R_K(S))
  have hbase_rn : ∀ K : Submodule F V,
      deltaInf S K ≤ finrank F ↥(K ⊓ V₀) + finrank F (affRelK F S K) := by
    intro K
    obtain ⟨himK, hid, _⟩ := lemma_rank_nullity_identity (F := F) S K
    have himV₀ : LinearMap.range (phiK F S K) ≤ V₀ := by
      rintro _ ⟨c, rfl⟩
      obtain ⟨p₀, hp₀⟩ := hS_emp
      have hsum0 : ∑ x : S, c.val x = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := cosetMap S K) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_eq_zero fun j _ => fiber_zero c j
      have heq : (∑ x : S, c.val x • x.val) = ∑ x : S, c.val x • (x.val - p₀) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
      change (∑ x : S, c.val x • x.val) ∈ V₀
      rw [heq]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.val, x.property, p₀, hp₀, rfl⟩)
    rw [hid]
    exact Nat.add_le_add_right (Submodule.finrank_mono (le_inf himK himV₀)) _
  -- Case split on r = 0, 1, 2
  rcases Nat.le_succ_iff.mp hr with hr1 | hr2
  · rcases Nat.le_succ_iff.mp hr1 with hr0 | hr1_eq
    · -- Case r = 0
      have hr0_eq : affRedundancy F S = 0 := Nat.eq_zero_of_le_zero hr0
      refine ⟨⟨1, fun _ => V₀, fun _ => 1, fun _ => zero_le_one, fun K => ?_⟩, ?_⟩
      · have hRK0 : finrank F (affRelK F S K) = 0 := by
          have := finrank_affRelK_mono S (le_top : K ≤ ⊤)
          change finrank F (affRelK F S K) ≤ finrank F (affRel F S) at this; omega
        have := hbase_rn K
        rw [hRK0, add_zero] at this
        simpa using (Nat.cast_le.mpr this : (deltaInf S K : ℝ) ≤ (finrank F ↥(K ⊓ V₀) : ℝ))
      · simp [DualCertInf.cost, V₀, affDim, hr0_eq]
    · -- Case r = 1
      have hR1 : finrank F (affRel F S) = 1 := by omega
      have hR_ne : (⊤ : Submodule F (affRel F S)) ≠ ⊥ := fun h => by
        have : finrank F (affRel F S) = 0 := by rw [← finrank_top F (affRel F S), h, finrank_bot]
        omega
      rw [Submodule.ne_bot_iff] at hR_ne
      obtain ⟨c₁, _, hc₁_ne⟩ := hR_ne
      let T₁ := relSupport c₁
      have hs1_ge3 : 3 ≤ T₁.card := three_le_card_relSupport c₁ hc₁_ne
      let U₁ := affDiffSpan F T₁
      have hRT1_eq1 : finrank F (affRel F T₁) = 1 := by
        have hle : finrank F (affRel F T₁) ≤ 1 := by
          have := finrank_affRelK_subset_le (F := F) (relSupport_subset c₁) (⊤ : Submodule F V)
          change finrank F (affRel F T₁) ≤ finrank F (affRel F S) at this; omega
        have hge : 1 ≤ finrank F (affRel F T₁) := by
          -- c₁ restricted to T₁ is nonzero in affRel F T₁
          have hT1_sub : T₁ ⊆ S := relSupport_subset c₁
          let cT : T₁ → F := fun y => c₁.val.val ⟨y.val, hT1_sub y.property⟩
          have hcT_ne : cT ≠ 0 := by
            intro h0
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
            have hnz := ((mem_relSupport_iff c₁ p).mp hp).2
            have hzero := congrFun h0 ⟨p, hp⟩
            exact hnz hzero
          have hsum0 : ∑ y : T₁, cT y = 0 := by
            have h1 := (affRelK_sum_zero c₁).1
            rw [← h1]
            have hfilt : ∑ x : S, c₁.val.val x = ∑ x : S with x.val ∈ T₁, c₁.val.val x := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro x _ hnot
              by_contra hnz
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_relSupport_iff c₁ x.val).mpr ⟨x.property, hnz⟩⟩)
            rw [hfilt]; symm
            refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro y _; exact ⟨⟨y.val, hT1_sub y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
            · intro _ _; rfl
          have hvec0 : ∑ y : T₁, cT y • y.val = 0 := by
            have h1 := (affRelK_sum_zero c₁).2
            rw [← h1]
            have hfilt : ∑ x : S, c₁.val.val x • x.val = ∑ x : S with x.val ∈ T₁, c₁.val.val x • x.val := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro x _ hnot
              have hcz : c₁.val.val x = 0 := by
                by_contra hnz
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_relSupport_iff c₁ x.val).mpr ⟨x.property, hnz⟩⟩)
              simp [hcz]
            rw [hfilt]; symm
            refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro y _; exact ⟨⟨y.val, hT1_sub y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
            · intro _ _; rfl
          have hcT_bal := mem_balanced_top (F := F) T₁ cT hsum0
          let cT_rel : affRel F T₁ := ⟨⟨cT, hcT_bal⟩, hvec0⟩
          have hcT_rel_ne : cT_rel ≠ 0 := fun h => hcT_ne (congrArg (fun z => z.val.val) h)
          have h1 : finrank F (Submodule.span F ({cT_rel} : Set ↥(affRel F T₁))) = 1 :=
            finrank_span_singleton (K := F) (V := ↥(affRel F T₁)) hcT_rel_ne
          have hle_top := Submodule.finrank_le (Submodule.span F ({cT_rel} : Set ↥(affRel F T₁)))
          omega
        omega
      have ht1_eq : finrank F U₁ = T₁.card - 2 := by
        have h1 := finrank_affRel_eq_redundancy (F := F) (Finset.card_pos.mp (by omega : 0 < T₁.card))
        unfold affRedundancy affDim at h1
        change finrank F (affDiffSpan F T₁) = T₁.card - 2
        omega
      let t₁ := finrank F U₁
      let denom : ℕ := (t₁ + 1) / 2
      have hdenom_pos : 1 ≤ denom := by dsimp only [denom, t₁]; omega
      have hdenom_r : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast hdenom_pos
      refine ⟨⟨2, ![V₀, U₁], ![1, (1 : ℝ) / (denom : ℝ)], ?_, fun K => ?_⟩, ?_⟩
      · intro j; fin_cases j
        · exact zero_le_one
        · exact div_nonneg zero_le_one (le_of_lt hdenom_r)
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        have hRK_le1 : finrank F (affRelK F S K) ≤ 1 := by
          have := finrank_affRelK_mono S (le_top : K ≤ ⊤)
          change finrank F (affRelK F S K) ≤ finrank F (affRel F S) at this; omega
        by_cases hRK0 : finrank F (affRelK F S K) = 0
        · have h1 := hbase_rn K; rw [hRK0, add_zero] at h1
          have h1r : (deltaInf S K : ℝ) ≤ (finrank F ↥(K ⊓ V₀) : ℝ) := Nat.cast_le.mpr h1
          have hnn : 0 ≤ 1 / (denom : ℝ) * (finrank F ↥(K ⊓ U₁) : ℝ) := by positivity
          exact le_trans h1r (le_add_of_nonneg_right hnn)
        · -- dim R_K(S) = 1: pick nonzero c ∈ R_K(S); its image in R(S) is a nonzero scalar multiple of c₁, so relSupport c = T₁!
          have hRK1 : finrank F (affRelK F S K) = 1 := by omega
          have hne_RK : (⊤ : Submodule F (affRelK F S K)) ≠ ⊥ := fun h => by
            have : finrank F (affRelK F S K) = 0 := by rw [← finrank_top F _, h, finrank_bot]
            omega
          rw [Submodule.ne_bot_iff] at hne_RK
          obtain ⟨c, _, hc_ne⟩ := hne_RK
          -- c and c₁ are proportional in R(S) (dim = 1)
          have hsupp_eq : relSupport c = T₁ := by
            let c_top : affRel F S := affRelK_mono_map S le_top c
            have hctop_ne : c_top ≠ 0 := fun h => hc_ne (affRelK_mono_injective S le_top (by simpa using h))
            obtain ⟨α, hα⟩ := exists_smul_eq_of_affRel_one S hR1 hc₁_ne c_top
            have hα_ne : α ≠ 0 := fun h => by rw [h, zero_smul] at hα; exact hctop_ne hα.symm
            ext p
            simp only [T₁, mem_relSupport_iff]
            constructor
            · rintro ⟨hp, hnz⟩
              refine ⟨hp, fun h0 => hnz ?_⟩
              have hval := congrFun (congrArg (fun z => z.val.val) hα.symm) ⟨p, hp⟩
              change c.val.val ⟨p, hp⟩ = α * c₁.val.val ⟨p, hp⟩ at hval
              rw [hval, h0, mul_zero]
            · rintro ⟨hp, hnz⟩
              refine ⟨hp, fun h0 => ?_⟩
              have hval := congrFun (congrArg (fun z => z.val.val) hα.symm) ⟨p, hp⟩
              change c.val.val ⟨p, hp⟩ = α * c₁.val.val ⟨p, hp⟩ at hval
              exact mul_ne_zero hα_ne hnz (hval.symm.trans h0)
          have hsb' : ((relSupport c).card + 1) / 2 - finrank F (affRelK F (relSupport c) K) ≤
              finrank F ↥(K ⊓ affDiffSpan F (relSupport c)) := lemma_rank_nullity_support_bound S K c
          rw [hsupp_eq] at hsb'
          have hRTK_le1 : finrank F (affRelK F T₁ K) ≤ 1 :=
            le_trans (finrank_affRelK_mono T₁ le_top) (le_of_eq hRT1_eq1)
          have hdim_ge : denom ≤ finrank F ↥(K ⊓ U₁) := by
            dsimp only [denom, t₁, U₁] at *
            omega
          have h1 : (1 : ℝ) ≤ 1 / (denom : ℝ) * (finrank F ↥(K ⊓ U₁) : ℝ) := by
            rw [one_div_mul_eq_div, le_div_iff₀ hdenom_r, one_mul]
            exact_mod_cast hdim_ge
          have hbase_r : (deltaInf S K : ℝ) ≤ (finrank F ↥(K ⊓ V₀) : ℝ) + 1 := by
            have := hbase_rn K; rw [hRK1] at this; exact_mod_cast this
          exact le_trans hbase_r (add_le_add le_rfl h1)
      · -- Cost = d₀ + t₁ / denom ≤ d₀ + 2
        simp only [DualCertInf.cost, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, hr1_eq, Nat.cast_one, mul_one]
        have hcost2 : (t₁ : ℝ) / (denom : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hdenom_r]
          have : t₁ ≤ 2 * denom := by dsimp only [denom]; omega
          exact_mod_cast this
        rw [one_div_mul_eq_div]
        change (affDim F S : ℝ) + (t₁ : ℝ) / (denom : ℝ) ≤ (affDim F S : ℝ) + 2
        linarith
  · -- Case r = 2: minimum-weight circuit basis (c₁, c₂) of R(S)
    have hR2 : finrank F (affRel F S) = 2 := by omega
    -- Pick c₁ ∈ R(S) \ {0} minimizing |relSupport c₁|
    let nz_set : Set (affRel F S) := {c | c ≠ 0}
    have hnz_ne : nz_set.Nonempty := by
      have hne : (⊤ : Submodule F (affRel F S)) ≠ ⊥ := fun h => by
        have : finrank F (affRel F S) = 0 := by rw [← finrank_top F _, h, finrank_bot]
        omega
      rw [Submodule.ne_bot_iff] at hne
      rcases hne with ⟨c, _, hc⟩; exact ⟨c, hc⟩
    -- Well-ordering on ℕ for support size
    have hex_c1 : ∃ c₁ : affRel F S, c₁ ≠ 0 ∧ ∀ c : affRel F S, c ≠ 0 → (relSupport c₁).card ≤ (relSupport c).card := by
      let sizes : Set ℕ := {k | ∃ c : affRel F S, c ≠ 0 ∧ (relSupport c).card = k}
      have hs_ne : sizes.Nonempty := by rcases hnz_ne with ⟨c, hc⟩; exact ⟨_, c, hc, rfl⟩
      obtain ⟨c₁, hc₁_ne, hc₁_min⟩ := Nat.sInf_mem hs_ne
      exact ⟨c₁, hc₁_ne, fun c hc => hc₁_min ▸ Nat.sInf_le ⟨c, hc, rfl⟩⟩
    obtain ⟨c₁, hc₁_ne, hc₁_min⟩ := hex_c1
    -- Pick c₂ ∈ R(S) \ span{c₁} minimizing |relSupport c₂|
    have hex_c2 : ∃ c₂ : affRel F S, c₂ ∉ Submodule.span F {c₁} ∧
        ∀ c : affRel F S, c ∉ Submodule.span F {c₁} → (relSupport c₂).card ≤ (relSupport c).card := by
      let sizes : Set ℕ := {k | ∃ c : affRel F S, c ∉ Submodule.span F {c₁} ∧ (relSupport c).card = k}
      have hs_ne : sizes.Nonempty := by
        have hnot_top : Submodule.span F ({c₁} : Set ↥(affRel F S)) ≠ ⊤ := fun h => by
          have h1 : finrank F (Submodule.span F ({c₁} : Set ↥(affRel F S))) = 1 :=
            finrank_span_singleton (K := F) (V := ↥(affRel F S)) hc₁_ne
          have : finrank F (affRel F S) = 1 := by
            rw [← finrank_top F ↥(affRel F S), ← h, h1]
          omega
        have hnot_le : ¬ ((⊤ : Submodule F (affRel F S)) ≤ Submodule.span F {c₁}) := fun h =>
          hnot_top (top_unique h)
        rw [IsConcreteLE.not_le_iff_exists] at hnot_le
        rcases hnot_le with ⟨c, _, hc⟩
        exact ⟨_, c, hc, rfl⟩
      obtain ⟨c₂, hc₂_not, hc₂_min⟩ := Nat.sInf_mem hs_ne
      exact ⟨c₂, hc₂_not, fun c hc => hc₂_min ▸ Nat.sInf_le ⟨c, hc, rfl⟩⟩
    obtain ⟨c₂, hc₂_not, hc₂_min⟩ := hex_c2
    have hc₂_ne : c₂ ≠ 0 := fun h => hc₂_not (h ▸ Submodule.zero_mem _)
    let T₁ := relSupport c₁
    let T₂ := relSupport c₂
    let U₁ := affDiffSpan F T₁
    let U₂ := affDiffSpan F T₂
    have hs1_ge3 : 3 ≤ T₁.card := three_le_card_relSupport c₁ hc₁_ne
    have hs1_le_s2 : T₁.card ≤ T₂.card := hc₁_min c₂ hc₂_ne
    -- Both c₁ and c₂ are circuits: finrank (affRel F T₁) = 1 and finrank (affRel F T₂) = 1!
    -- Helper: if c ∈ R(S) \ {0} has minimal support among all elements not in a 1D subspace (or all ≠ 0),
    -- then any relation supported on relSupport c must be a scalar multiple of c!
    have hcircuit : ∀ (c : affRel F S), c ≠ 0 →
        (∀ c' : affRel F S, c' ≠ 0 → relSupport c' ⊆ relSupport c → c' ∈ Submodule.span F {c}) →
        finrank F (affRel F (relSupport c)) = 1 := by
      intro c hc hmin_c
      -- Map affRel F (relSupport c) injectively into Submodule.span F {c} via affRelK_extend!
      let T := relSupport c
      have hsub : T ⊆ S := relSupport_subset c
      have hmap_mem : ∀ d : affRel F T, affRelK_extend hsub ⊤ d ∈ Submodule.span F {c} := by
        intro d
        by_cases hd0 : d = 0
        · rw [hd0, map_zero]; exact Submodule.zero_mem _
        · apply hmin_c (affRelK_extend hsub ⊤ d) (fun h => hd0 (affRelK_extend_injective hsub ⊤ (by simpa using h)))
          intro p hp
          rcases (mem_relSupport_iff _ p).mp hp with ⟨hpS, hnz⟩
          by_contra hnt
          rw [affRelK_extend_apply, dite_eq_right hnt] at hnz
          exact hnz rfl
      let φ : affRel F T →ₗ[F] Submodule.span F {c} :=
        { toFun := fun d => ⟨affRelK_extend hsub ⊤ d, hmap_mem d⟩
          map_add' := fun a b => Subtype.ext (map_add _ a b)
          map_smul' := fun r a => Subtype.ext (map_smul _ r a) }
      have hφ_inj : Function.Injective φ := fun a b h =>
        affRelK_extend_injective hsub ⊤ (Subtype.mk.inj h)
      have hle1 : finrank F (affRel F T) ≤ 1 := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hφ_inj
        have h2 : finrank F (Submodule.span F ({c} : Set ↥(affRel F S))) = 1 :=
          finrank_span_singleton (K := F) (V := ↥(affRel F S)) hc
        omega
      -- And finrank ≥ 1 since c restricts to a nonzero element of affRel F T
      have hge1 : 1 ≤ finrank F (affRel F T) := by
        let cT : T → F := fun y => c.val.val ⟨y.val, hsub y.property⟩
        have hcT_ne : cT ≠ 0 := by
          intro h0
          obtain ⟨p, hp⟩ := Finset.card_pos.mp (by dsimp only [T]; have := three_le_card_relSupport c hc; omega : 0 < T.card)
          exact ((mem_relSupport_iff c p).mp hp).2 (congrFun h0 ⟨p, hp⟩)
        have hsum0 : ∑ y : T, cT y = 0 := by
          have h1 := (affRelK_sum_zero c).1
          rw [← h1]
          have hfilt : ∑ x : S, c.val.val x = ∑ x : S with x.val ∈ T, c.val.val x := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x _ hnot; by_contra hnz
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩⟩)
          rw [hfilt]; symm
          refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro y _; exact ⟨⟨y.val, hsub y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
          · intro _ _; rfl
        have hvec0 : ∑ y : T, cT y • y.val = 0 := by
          have h1 := (affRelK_sum_zero c).2
          rw [← h1]
          have hfilt : ∑ x : S, c.val.val x • x.val = ∑ x : S with x.val ∈ T, c.val.val x • x.val := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x _ hnot
            have hcz : c.val.val x = 0 := by
              by_contra hnz
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩⟩)
            simp [hcz]
          rw [hfilt]; symm
          refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro y _; exact ⟨⟨y.val, hsub y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
          · intro _ _; rfl
        have hcT_bal := mem_balanced_top (F := F) T cT hsum0
        let cT_rel : affRel F T := ⟨⟨cT, hcT_bal⟩, hvec0⟩
        have hcT_rel_ne : cT_rel ≠ 0 := fun h => hcT_ne (congrArg (fun z => z.val.val) h)
        have h1 : finrank F (Submodule.span F ({cT_rel} : Set ↥(affRel F T))) = 1 :=
          finrank_span_singleton (K := F) (V := ↥(affRel F T)) hcT_rel_ne
        have hle_top := Submodule.finrank_le (Submodule.span F ({cT_rel} : Set ↥(affRel F T)))
        omega
      dsimp only [T] at hle1 hge1; omega
    have hRT1 : finrank F (affRel F T₁) = 1 := by
      apply hcircuit c₁ hc₁_ne
      intro c' hc' hsub
      by_contra hnot
      -- Pick p ∈ relSupport c' ⊆ relSupport c₁ and cancel coordinate p to get a strictly smaller nonzero relation
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by have := three_le_card_relSupport c' hc'; omega : 0 < (relSupport c').card)
      rcases (mem_relSupport_iff c' p).mp hp with ⟨hpS, hcp'⟩
      rcases (mem_relSupport_iff c₁ p).mp (hsub hp) with ⟨_, hcp1⟩
      let d : affRel F S := c' - (c'.val.val ⟨p, hpS⟩ * (c₁.val.val ⟨p, hpS⟩)⁻¹) • c₁
      have hd_ne : d ≠ 0 := fun h => hnot (by
        have heq : c' = (c'.val.val ⟨p, hpS⟩ * (c₁.val.val ⟨p, hpS⟩)⁻¹) • c₁ := sub_eq_zero.mp h
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      have hd_sub : relSupport d ⊆ T₁.erase p := by
        intro q hq
        rcases (mem_relSupport_iff d q).mp hq with ⟨hqS, hdq⟩
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hqp; subst hqp
          apply hdq
          change c'.val.val ⟨q, hqS⟩ - (c'.val.val ⟨q, hqS⟩ * (c₁.val.val ⟨q, hqS⟩)⁻¹) * c₁.val.val ⟨q, hqS⟩ = 0
          rw [mul_assoc, inv_mul_cancel₀ hcp1, mul_one, sub_self]
        · by_contra hnq
          apply hdq
          have h1 : c₁.val.val ⟨q, hqS⟩ = 0 := by
            by_contra hnz; exact hnq ((mem_relSupport_iff c₁ q).mpr ⟨hqS, hnz⟩)
          have h2 : c'.val.val ⟨q, hqS⟩ = 0 := by
            by_contra hnz; exact hnq (hsub ((mem_relSupport_iff c' q).mpr ⟨hqS, hnz⟩))
          change c'.val.val ⟨q, hqS⟩ - _ * c₁.val.val ⟨q, hqS⟩ = 0
          rw [h1, h2, mul_zero, sub_zero]
      have hcard_lt : (relSupport d).card < T₁.card :=
        lt_of_le_of_lt (Finset.card_le_card hd_sub) (Finset.card_erase_lt_of_mem (hsub hp))
      have hmin1 := hc₁_min d hd_ne
      dsimp only [T₁] at hcard_lt; omega
    have hRT2 : finrank F (affRel F T₂) = 1 := by
      apply hcircuit c₂ hc₂_ne
      intro c' hc' hsub
      by_contra hnot
      -- If c' ∉ span{c₁}, cancel a coordinate of c' against c₂ (or vice versa) to contradict minimality of c₂!
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by have := three_le_card_relSupport c' hc'; omega : 0 < (relSupport c').card)
      rcases (mem_relSupport_iff c' p).mp hp with ⟨hpS, hcp'⟩
      rcases (mem_relSupport_iff c₂ p).mp (hsub hp) with ⟨_, hcp2⟩
      let d : affRel F S := c₂ - (c₂.val.val ⟨p, hpS⟩ * (c'.val.val ⟨p, hpS⟩)⁻¹) • c'
      have hd_sub : relSupport d ⊆ T₂.erase p := by
        intro q hq
        rcases (mem_relSupport_iff d q).mp hq with ⟨hqS, hdq⟩
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hqp; subst hqp
          apply hdq
          change c₂.val.val ⟨q, hqS⟩ - (c₂.val.val ⟨q, hqS⟩ * (c'.val.val ⟨q, hqS⟩)⁻¹) * c'.val.val ⟨q, hqS⟩ = 0
          rw [mul_assoc, inv_mul_cancel₀ hcp', mul_one, sub_self]
        · by_contra hnq
          apply hdq
          have h1 : c₂.val.val ⟨q, hqS⟩ = 0 := by
            by_contra hnz; exact hnq ((mem_relSupport_iff c₂ q).mpr ⟨hqS, hnz⟩)
          have h2 : c'.val.val ⟨q, hqS⟩ = 0 := by
            by_contra hnz; exact hnq (hsub ((mem_relSupport_iff c' q).mpr ⟨hqS, hnz⟩))
          change c₂.val.val ⟨q, hqS⟩ - _ * c'.val.val ⟨q, hqS⟩ = 0
          rw [h1, h2, mul_zero, sub_zero]
      have hcard_lt : (relSupport d).card < T₂.card :=
        lt_of_le_of_lt (Finset.card_le_card hd_sub) (Finset.card_erase_lt_of_mem (hsub hp))
      by_cases hc'1 : c' ∈ Submodule.span F {c₁}
      · -- Then d = c₂ - α • c' ∉ span{c₁} (since c₂ ∉ span{c₁} and c' ∈ span{c₁}), contradicting hc₂_min!
        have hd_not : d ∉ Submodule.span F {c₁} := fun hd_in => hc₂_not (by
          have : c₂ = d + (c₂.val.val ⟨p, hpS⟩ * (c'.val.val ⟨p, hpS⟩)⁻¹) • c' := by dsimp only [d]; abel
          rw [this]; exact Submodule.add_mem _ hd_in (Submodule.smul_mem _ _ hc'1))
        have hmin2 := hc₂_min d hd_not
        dsimp only [T₂] at hcard_lt; omega
      · -- Then c' ∉ span{c₁}, so |relSupport c'| ≥ |T₂|, hence relSupport c' = T₂,
        by_cases hd0 : d = 0
        · apply hnot
          let γ : F := c₂.val.val ⟨p, hpS⟩ * (c'.val.val ⟨p, hpS⟩)⁻¹
          have heq : c₂ = γ • c' := sub_eq_zero.mp hd0
          have hcoef_ne : γ ≠ 0 := mul_ne_zero hcp2 (inv_ne_zero hcp')
          have heq' : c' = γ⁻¹ • c₂ := by rw [heq, inv_smul_smul₀ hcoef_ne]
          rw [heq']; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · have hd_in1 : d ∈ Submodule.span F {c₁} := by
            by_contra hd_not
            have hmin2 := hc₂_min d hd_not; dsimp only [T₂] at hcard_lt; omega
          -- Since d ∈ span{c₁} and d ≠ 0, d = α • c₁ with α ≠ 0, so T₁ = relSupport d ⊆ T₂.erase p ⊂ T₂!
          rcases Submodule.mem_span_singleton.mp hd_in1 with ⟨α, hα⟩
          have hα_ne : α ≠ 0 := fun h => by rw [h, zero_smul] at hα; exact hd0 hα.symm
          have hT1_sub : T₁ ⊆ T₂ := fun q hq => by
            rcases (mem_relSupport_iff c₁ q).mp hq with ⟨hqS, hnz⟩
            have hdq : q ∈ relSupport d := (mem_relSupport_iff d q).mpr ⟨hqS, by
              have hval := congrFun (congrArg (fun z => z.val.val) hα.symm) ⟨q, hqS⟩
              change d.val.val ⟨q, hqS⟩ = α * c₁.val.val ⟨q, hqS⟩ at hval
              rw [hval]; exact mul_ne_zero hα_ne hnz⟩
            exact Finset.mem_of_mem_erase (hd_sub hdq)
          -- Pick q ∈ T₁ ⊆ T₂ and subtract a multiple of c₁ from c₂ to get a relation ∉ span{c₁} with support < |T₂|!
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
          rcases (mem_relSupport_iff c₁ q).mp hq with ⟨hqS, hcq1⟩
          let e : affRel F S := c₂ - (c₂.val.val ⟨q, hqS⟩ * (c₁.val.val ⟨q, hqS⟩)⁻¹) • c₁
          have he_not : e ∉ Submodule.span F {c₁} := fun he_in => hc₂_not (by
            have : c₂ = e + (c₂.val.val ⟨q, hqS⟩ * (c₁.val.val ⟨q, hqS⟩)⁻¹) • c₁ := by dsimp only [e]; abel
            rw [this]; exact Submodule.add_mem _ he_in (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          have he_sub : relSupport e ⊆ T₂.erase q := by
            intro x hx
            rcases (mem_relSupport_iff e x).mp hx with ⟨hxS, hex⟩
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hxq; subst hxq; apply hex
              change c₂.val.val ⟨x, hxS⟩ - (c₂.val.val ⟨x, hxS⟩ * (c₁.val.val ⟨x, hxS⟩)⁻¹) * c₁.val.val ⟨x, hxS⟩ = 0
              rw [mul_assoc, inv_mul_cancel₀ hcq1, mul_one, sub_self]
            · by_contra hnx
              apply hex
              have h1 : c₂.val.val ⟨x, hxS⟩ = 0 := by
                by_contra hnz; exact hnx ((mem_relSupport_iff c₂ x).mpr ⟨hxS, hnz⟩)
              have h2 : c₁.val.val ⟨x, hxS⟩ = 0 := by
                by_contra hnz; exact hnx (hT1_sub ((mem_relSupport_iff c₁ x).mpr ⟨hxS, hnz⟩))
              change c₂.val.val ⟨x, hxS⟩ - _ * c₁.val.val ⟨x, hxS⟩ = 0
              rw [h1, h2, mul_zero, sub_zero]
          have he_lt : (relSupport e).card < T₂.card :=
            lt_of_le_of_lt (Finset.card_le_card he_sub) (Finset.card_erase_lt_of_mem (hT1_sub hq))
          have hmin2 := hc₂_min e he_not
          dsimp only [T₂] at he_lt; omega
    -- Now t₁ = dim U₁ = |T₁| - 2, t₂ = dim U₂ = |T₂| - 2, 1 ≤ t₁ ≤ t₂
    let t₁ := finrank F U₁
    let t₂ := finrank F U₂
    have ht1_eq : t₁ = T₁.card - 2 := by
      have h1 := finrank_affRel_eq_redundancy (F := F) (Finset.card_pos.mp (by omega : 0 < T₁.card))
      unfold affRedundancy affDim at h1; dsimp only [t₁, U₁]; omega
    have ht2_eq : t₂ = T₂.card - 2 := by
      have h1 := finrank_affRel_eq_redundancy (F := F) (Finset.card_pos.mp (by omega : 0 < T₂.card))
      unfold affRedundancy affDim at h1; dsimp only [t₂, U₂]; omega
    have ht1_le_t2 : t₁ ≤ t₂ := by omega
    let den1 : ℕ := (t₁ + 1) / 2
    let den2 : ℕ := (t₂ + 1) / 2
    have hden1_pos : 1 ≤ den1 := by dsimp only [den1]; omega
    have hden2_pos : 1 ≤ den2 := by dsimp only [den2]; omega
    have hden1_le_den2 : den1 ≤ den2 := Nat.div_le_div_right (by omega)
    have hden1_r : (0 : ℝ) < (den1 : ℝ) := by exact_mod_cast hden1_pos
    have hden2_r : (0 : ℝ) < (den2 : ℝ) := by exact_mod_cast hden2_pos
    -- Basis span{c₁, c₂} = ⊤ in R(S)
    have hcomb12 : ∀ w : affRel F S, ∃ α β : F, α • c₁ + β • c₂ = w :=
      @exists_pair_comb_of_finrank_two F ↥(affRel F S) _ _ _ (instFiniteDimensionalAffRelK S ⊤)
        hR2 c₁ c₂ hc₁_ne fun α hα =>
          hc₂_not (hα ▸ Submodule.smul_mem _ α (Submodule.subset_span rfl))
    -- Build 4-term DualCertInf: V₀ (weight 1), U₁ (1/den1 - 1/den2), U₁ ⊔ U₂ (1/den2), U₁ ⊓ U₂ (1/den2)
    let lam1 : ℝ := 1 / (den1 : ℝ) - 1 / (den2 : ℝ)
    let lam2 : ℝ := 1 / (den2 : ℝ)
    have hlam1_nn : 0 ≤ lam1 := by
      dsimp only [lam1]
      have : (1 : ℝ) / (den2 : ℝ) ≤ 1 / (den1 : ℝ) :=
        one_div_le_one_div_of_le hden1_r (Nat.cast_le.mpr hden1_le_den2)
      linarith
    have hlam2_nn : 0 ≤ lam2 := by dsimp only [lam2]; positivity
    refine ⟨⟨4, ![V₀, U₁, U₁ ⊔ U₂, U₁ ⊓ U₂], ![1, lam1, lam2, lam2], ?_, fun K => ?_⟩, ?_⟩
    · intro j; fin_cases j
      · exact zero_le_one
      · exact hlam1_nn
      · exact hlam2_nn
      · exact hlam2_nn
    · -- Coverage for every subspace K ≤ V
      rw [Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons, one_mul]
      have hRK_le2 : finrank F (affRelK F S K) ≤ 2 := by
        have := finrank_affRelK_mono S (le_top : K ≤ ⊤)
        change finrank F (affRelK F S K) ≤ finrank F (affRel F S) at this; omega
      let L_K : ℝ := lam1 * (finrank F ↥(K ⊓ U₁) : ℝ) +
        lam2 * (finrank F ↥(K ⊓ (U₁ ⊔ U₂)) : ℝ) + lam2 * (finrank F ↥(K ⊓ (U₁ ⊓ U₂)) : ℝ)
      suffices hL : (finrank F (affRelK F S K) : ℝ) ≤ L_K by
        have hbase_r : (deltaInf S K : ℝ) ≤ (finrank F ↥(K ⊓ V₀) : ℝ) + (finrank F (affRelK F S K) : ℝ) := by
          exact_mod_cast hbase_rn K
        have hstep : (deltaInf S K : ℝ) ≤ (finrank F ↥(K ⊓ V₀) : ℝ) + L_K :=
          le_trans hbase_r (add_le_add le_rfl hL)
        dsimp only [L_K] at hstep
        rw [← add_assoc, ← add_assoc] at hstep
        exact hstep
      -- Case split on dim R_K(S) ∈ {0, 1, 2}
      rcases Nat.le_succ_iff.mp hRK_le2 with hRK1 | hRK2
      · rcases Nat.le_succ_iff.mp hRK1 with hRK0 | hRK1_eq
        · have h0 : finrank F (affRelK F S K) = 0 := Nat.eq_zero_of_le_zero hRK0
          rw [h0, Nat.cast_zero]
          dsimp only [L_K]; positivity
        · -- dim R_K(S) = 1: pick nonzero c ∈ R_K(S)
          rw [hRK1_eq, Nat.cast_one]
          have hne_RK : (⊤ : Submodule F (affRelK F S K)) ≠ ⊥ := fun h => by
            have : finrank F (affRelK F S K) = 0 := by rw [← finrank_top F _, h, finrank_bot]
            omega
          rw [Submodule.ne_bot_iff] at hne_RK
          obtain ⟨c, _, hc_ne⟩ := hne_RK
          let c_top : affRel F S := affRelK_mono_map S le_top c
          have hctop_ne : c_top ≠ 0 := fun h => hc_ne (affRelK_mono_injective S le_top (by simpa using h))
          have hsupp_same : relSupport c = relSupport c_top := rfl
          by_cases hc_in1 : c_top ∈ Submodule.span F {c₁}
          · -- c_top = α • c₁ ⇒ relSupport c = T₁, so dim(K ⊓ U₁) ≥ den1
            rcases Submodule.mem_span_singleton.mp hc_in1 with ⟨α, hα⟩
            have hα_ne : α ≠ 0 := fun h => by rw [h, zero_smul] at hα; exact hctop_ne hα.symm
            have hsupp_eq : relSupport c = T₁ := by
              ext p; simp only [T₁, mem_relSupport_iff]
              constructor
              · rintro ⟨hp, hnz⟩; refine ⟨hp, fun h0 => hnz ?_⟩
                have hval := congrFun (congrArg (fun z => z.val.val) hα.symm) ⟨p, hp⟩
                change c.val.val ⟨p, hp⟩ = α * c₁.val.val ⟨p, hp⟩ at hval
                rw [hval, h0, mul_zero]
              · rintro ⟨hp, hnz⟩; refine ⟨hp, fun h0 => ?_⟩
                have hval := congrFun (congrArg (fun z => z.val.val) hα.symm) ⟨p, hp⟩
                change c.val.val ⟨p, hp⟩ = α * c₁.val.val ⟨p, hp⟩ at hval
                exact mul_ne_zero hα_ne hnz (hval.symm.trans h0)
            have hsb := lemma_rank_nullity_support_bound S K c
            have hsb' : ((relSupport c).card + 1) / 2 - finrank F (affRelK F (relSupport c) K) ≤
                finrank F ↥(K ⊓ affDiffSpan F (relSupport c)) := hsb
            rw [hsupp_eq] at hsb'
            have hRT1K : finrank F (affRelK F T₁ K) ≤ 1 :=
              le_trans (finrank_affRelK_mono T₁ le_top) (le_of_eq hRT1)
            have hdim1 : den1 ≤ finrank F ↥(K ⊓ U₁) := by dsimp only [den1, U₁]; omega
            have hdim12 : finrank F ↥(K ⊓ U₁) ≤ finrank F ↥(K ⊓ (U₁ ⊔ U₂)) :=
              Submodule.finrank_mono (inf_le_inf_left K le_sup_left)
            have h1 : (1 : ℝ) ≤ (lam1 + lam2) * (finrank F ↥(K ⊓ U₁) : ℝ) := by
              have hsum : lam1 + lam2 = 1 / (den1 : ℝ) := by dsimp only [lam1, lam2]; ring
              rw [hsum, one_div_mul_eq_div, le_div_iff₀ hden1_r, one_mul]
              exact_mod_cast hdim1
            have hle_L : (lam1 + lam2) * (finrank F ↥(K ⊓ U₁) : ℝ) ≤ L_K := by
              dsimp only [L_K]
              have h2 : lam2 * (finrank F ↥(K ⊓ U₁) : ℝ) ≤ lam2 * (finrank F ↥(K ⊓ (U₁ ⊔ U₂)) : ℝ) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdim12) hlam2_nn
              have h3 : 0 ≤ lam2 * (finrank F ↥(K ⊓ (U₁ ⊓ U₂)) : ℝ) := by positivity
              linarith
            exact le_trans h1 hle_L
          · -- c_top ∉ span{c₁}: show den2 ≤ finrank (K ⊓ (U₁ ⊔ U₂))!
            -- Write c_top = α • c₁ + β • c₂ with β ≠ 0
            obtain ⟨α, β, hαβ⟩ := hcomb12 c_top
            have hβ_ne : β ≠ 0 := fun h => hc_in1 (by
              rw [← hαβ, h, zero_smul, add_zero]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            have hsupp_sub : relSupport c ⊆ T₁ ∪ T₂ := by
              intro p hp
              rcases (mem_relSupport_iff c p).mp hp with ⟨hpS, hnz⟩
              by_contra hnot
              rw [Finset.mem_union, not_or] at hnot
              have h1 : c₁.val.val ⟨p, hpS⟩ = 0 := by
                by_contra h; exact hnot.1 ((mem_relSupport_iff c₁ p).mpr ⟨hpS, h⟩)
              have h2 : c₂.val.val ⟨p, hpS⟩ = 0 := by
                by_contra h; exact hnot.2 ((mem_relSupport_iff c₂ p).mpr ⟨hpS, h⟩)
              have hval := congrFun (congrArg (fun z => z.val.val) hαβ.symm) ⟨p, hpS⟩
              change c.val.val ⟨p, hpS⟩ = α * c₁.val.val ⟨p, hpS⟩ + β * c₂.val.val ⟨p, hpS⟩ at hval
              rw [h1, h2, mul_zero, mul_zero, add_zero] at hval
              exact hnz hval
            have hsb := lemma_rank_nullity_support_bound S K c
            have hsb' : ((relSupport c).card + 1) / 2 - finrank F (affRelK F (relSupport c) K) ≤
                finrank F ↥(K ⊓ affDiffSpan F (relSupport c)) := hsb
            have hRTc_le1 : finrank F (affRelK F (relSupport c) K) ≤ 1 := by
              have := finrank_affRelK_subset_le (relSupport_subset c) K; omega
            have hdim_sup : den2 ≤ finrank F ↥(K ⊓ (U₁ ⊔ U₂)) := by
              by_cases hinter : (T₁ ∩ T₂).Nonempty
              · -- Nonempty intersection: affDiffSpan F (relSupport c) ≤ U₁ ⊔ U₂!
                obtain ⟨p₀, hp₀⟩ := hinter
                rcases Finset.mem_inter.mp hp₀ with ⟨hp₀1, hp₀2⟩
                have hUc_le : affDiffSpan F (relSupport c) ≤ U₁ ⊔ U₂ := by
                  rw [affDiffSpan, Submodule.span_le]
                  rintro v ⟨p, hp, q, hq, rfl⟩
                  have hmem : ∀ x ∈ relSupport c, x - p₀ ∈ U₁ ⊔ U₂ := fun x hx => by
                    rcases Finset.mem_union.mp (hsupp_sub hx) with hx1 | hx2
                    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx1, p₀, hp₀1, rfl⟩)
                    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, hx2, p₀, hp₀2, rfl⟩)
                  rw [show p - q = (p - p₀) - (q - p₀) by abel]
                  exact Submodule.sub_mem _ (hmem p hp) (hmem q hq)
                have hle_K : finrank F ↥(K ⊓ affDiffSpan F (relSupport c)) ≤ finrank F ↥(K ⊓ (U₁ ⊔ U₂)) :=
                  Submodule.finrank_mono (inf_le_inf_left K hUc_le)
                have hc_ge_s2 : T₂.card ≤ (relSupport c).card := hc₂_min c_top hc_in1
                dsimp only [den2]; omega
              · -- Disjoint supports: T₁ ∩ T₂ = ∅
                by_cases hα0 : α = 0
                · -- c_top = β • c₂ ⇒ relSupport c = T₂, affDiffSpan = U₂ ≤ U₁ ⊔ U₂
                  have hsupp_eq : relSupport c = T₂ := by
                    ext p; simp only [T₂, mem_relSupport_iff]
                    constructor
                    · rintro ⟨hp, hnz⟩; refine ⟨hp, fun h0 => hnz ?_⟩
                      have hval := congrFun (congrArg (fun z => z.val.val) hαβ.symm) ⟨p, hp⟩
                      change c.val.val ⟨p, hp⟩ = α * c₁.val.val ⟨p, hp⟩ + β * c₂.val.val ⟨p, hp⟩ at hval
                      rw [hval, hα0, zero_mul, zero_add, h0, mul_zero]
                    · rintro ⟨hp, hnz⟩; refine ⟨hp, fun h0 => ?_⟩
                      have hval := congrFun (congrArg (fun z => z.val.val) hαβ.symm) ⟨p, hp⟩
                      change c.val.val ⟨p, hp⟩ = α * c₁.val.val ⟨p, hp⟩ + β * c₂.val.val ⟨p, hp⟩ at hval
                      rw [hα0, zero_mul, zero_add] at hval
                      exact mul_ne_zero hβ_ne hnz (hval.symm.trans h0)
                  rw [hsupp_eq] at hsb'
                  have hle_K : finrank F ↥(K ⊓ U₂) ≤ finrank F ↥(K ⊓ (U₁ ⊔ U₂)) :=
                    Submodule.finrank_mono (inf_le_inf_left K le_sup_right)
                  have hRT2K : finrank F (affRelK F T₂ K) ≤ 1 :=
                    le_trans (finrank_affRelK_mono T₂ le_top) (le_of_eq hRT2)
                  dsimp only [den2, U₂] at *; omega
                · -- α ≠ 0 and β ≠ 0 with T₁ ∩ T₂ = ∅ ⇒ relSupport c = T₁ ∪ T₂, card = |T₁| + |T₂|
                  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr
                    (Finset.not_nonempty_iff_eq_empty.mp hinter)
                  have hsupp_eq : relSupport c = T₁ ∪ T₂ := by
                    apply Finset.Subset.antisymm hsupp_sub
                    intro p hp
                    rcases Finset.mem_union.mp hp with hp1 | hp2
                    · rcases (mem_relSupport_iff c₁ p).mp hp1 with ⟨hpS, hnz1⟩
                      have h2 : c₂.val.val ⟨p, hpS⟩ = 0 := by
                        by_contra hnz2
                        exact Finset.disjoint_left.mp hdisj hp1 ((mem_relSupport_iff c₂ p).mpr ⟨hpS, hnz2⟩)
                      refine (mem_relSupport_iff c p).mpr ⟨hpS, ?_⟩
                      have hval := congrFun (congrArg (fun z => z.val.val) hαβ.symm) ⟨p, hpS⟩
                      change c.val.val ⟨p, hpS⟩ = α * c₁.val.val ⟨p, hpS⟩ + β * c₂.val.val ⟨p, hpS⟩ at hval
                      rw [hval, h2, mul_zero, add_zero]
                      exact mul_ne_zero hα0 hnz1
                    · rcases (mem_relSupport_iff c₂ p).mp hp2 with ⟨hpS, hnz2⟩
                      have h1 : c₁.val.val ⟨p, hpS⟩ = 0 := by
                        by_contra hnz1
                        exact Finset.disjoint_right.mp hdisj hp2 ((mem_relSupport_iff c₁ p).mpr ⟨hpS, hnz1⟩)
                      refine (mem_relSupport_iff c p).mpr ⟨hpS, ?_⟩
                      have hval := congrFun (congrArg (fun z => z.val.val) hαβ.symm) ⟨p, hpS⟩
                      change c.val.val ⟨p, hpS⟩ = α * c₁.val.val ⟨p, hpS⟩ + β * c₂.val.val ⟨p, hpS⟩ at hval
                      rw [hval, h1, mul_zero, zero_add]
                      exact mul_ne_zero hβ_ne hnz2
                  have hcard_c : (relSupport c).card = T₁.card + T₂.card := by
                    rw [hsupp_eq, Finset.card_union_of_disjoint hdisj]
                  -- Pick p₁ ∈ T₁, p₂ ∈ T₂: affDiffSpan F (relSupport c) ≤ (U₁ ⊔ U₂) ⊔ span{p₂ - p₁}
                  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
                  obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < T₂.card)
                  have hUc_le : affDiffSpan F (relSupport c) ≤ (U₁ ⊔ U₂) ⊔ Submodule.span F {p₂ - p₁} := by
                    rw [affDiffSpan, Submodule.span_le]
                    rintro v ⟨p, hp, q, hq, rfl⟩
                    have hmem : ∀ x ∈ relSupport c, x - p₁ ∈ (U₁ ⊔ U₂) ⊔ Submodule.span F {p₂ - p₁} := fun x hx => by
                      rcases Finset.mem_union.mp (hsupp_sub hx) with hx1 | hx2
                      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx1, p₁, hp₁, rfl⟩))
                      · rw [show x - p₁ = (x - p₂) + (p₂ - p₁) by abel]
                        exact Submodule.add_mem _
                          (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨x, hx2, p₂, hp₂, rfl⟩)))
                          (Submodule.mem_sup_right (Submodule.subset_span rfl))
                    rw [show p - q = (p - p₁) - (q - p₁) by abel]
                    exact Submodule.sub_mem _ (hmem p hp) (hmem q hq)
                  -- Hence dim(K ⊓ affDiffSpan(relSupport c)) ≤ dim(K ⊓ (U₁ ⊔ U₂)) + 1!
                  have hcodim1 : finrank F ↥(K ⊓ affDiffSpan F (relSupport c)) ≤
                      finrank F ↥(K ⊓ (U₁ ⊔ U₂)) + 1 := by
                    let A := K ⊓ affDiffSpan F (relSupport c)
                    let B := U₁ ⊔ U₂
                    have hAB_le : A ⊔ B ≤ B ⊔ Submodule.span F {p₂ - p₁} :=
                      sup_le (le_trans inf_le_right hUc_le) le_sup_left
                    have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq A B
                    have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span F {p₂ - p₁})
                    have hspan1 : finrank F (Submodule.span F {p₂ - p₁}) ≤ 1 := by
                      by_cases h0 : p₂ - p₁ = 0
                      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
                      · rw [finrank_span_singleton h0]
                    have hle_sup : finrank F ↥(A ⊔ B) ≤ finrank F ↥(B ⊔ Submodule.span F {p₂ - p₁}) :=
                      Submodule.finrank_mono hAB_le
                    have hinf_le : finrank F ↥(A ⊓ B) ≤ finrank F ↥(K ⊓ B) :=
                      Submodule.finrank_mono (inf_le_inf_right B inf_le_left)
                    dsimp only [A, B] at hmod1 hmod2 hle_sup hinf_le
                    omega
                  dsimp only [den2]; omega
            have h1 : (1 : ℝ) ≤ lam2 * (finrank F ↥(K ⊓ (U₁ ⊔ U₂)) : ℝ) := by
              dsimp only [lam2]
              rw [one_div_mul_eq_div, le_div_iff₀ hden2_r, one_mul]
              exact_mod_cast hdim_sup
            have hle_L : lam2 * (finrank F ↥(K ⊓ (U₁ ⊔ U₂)) : ℝ) ≤ L_K := by
              dsimp only [L_K]
              have hnn1 : 0 ≤ lam1 * (finrank F ↥(K ⊓ U₁) : ℝ) := by positivity
              have hnn2 : 0 ≤ lam2 * (finrank F ↥(K ⊓ (U₁ ⊓ U₂)) : ℝ) := by positivity
              linarith
            exact le_trans h1 hle_L
      · -- dim R_K(S) = 2: affRelK_mono_map is an isomorphism onto R(S), so both c₁, c₂ come from R_K(S)!
        rw [hRK2, Nat.cast_two]
        have hsurj : Function.Surjective (affRelK_mono_map S (le_top : K ≤ ⊤)) :=
          affRelK_mono_surjective_of_finrank_eq S (by omega)
        obtain ⟨c₁K, hc₁K⟩ := hsurj c₁
        obtain ⟨c₂K, hc₂K⟩ := hsurj c₂
        have hsupp1 : relSupport c₁K = T₁ := by
          ext p; simp only [T₁, mem_relSupport_iff]
          constructor
          · rintro ⟨hp, hnz⟩; refine ⟨hp, ?_⟩
            have hval : c₁.val.val ⟨p, hp⟩ = c₁K.val.val ⟨p, hp⟩ := by
              rw [← hc₁K]; rfl
            rwa [hval]
          · rintro ⟨hp, hnz⟩; refine ⟨hp, ?_⟩
            have hval : c₁.val.val ⟨p, hp⟩ = c₁K.val.val ⟨p, hp⟩ := by
              rw [← hc₁K]; rfl
            rwa [← hval]
        have hsupp2 : relSupport c₂K = T₂ := by
          ext p; simp only [T₂, mem_relSupport_iff]
          constructor
          · rintro ⟨hp, hnz⟩; refine ⟨hp, ?_⟩
            have hval : c₂.val.val ⟨p, hp⟩ = c₂K.val.val ⟨p, hp⟩ := by
              rw [← hc₂K]; rfl
            rwa [hval]
          · rintro ⟨hp, hnz⟩; refine ⟨hp, ?_⟩
            have hval : c₂.val.val ⟨p, hp⟩ = c₂K.val.val ⟨p, hp⟩ := by
              rw [← hc₂K]; rfl
            rwa [← hval]
        have hsb1 : ((relSupport c₁K).card + 1) / 2 - finrank F (affRelK F (relSupport c₁K) K) ≤
            finrank F ↥(K ⊓ affDiffSpan F (relSupport c₁K)) := lemma_rank_nullity_support_bound S K c₁K
        have hsb2 : ((relSupport c₂K).card + 1) / 2 - finrank F (affRelK F (relSupport c₂K) K) ≤
            finrank F ↥(K ⊓ affDiffSpan F (relSupport c₂K)) := lemma_rank_nullity_support_bound S K c₂K
        rw [hsupp1] at hsb1; rw [hsupp2] at hsb2
        have hRT1K : finrank F (affRelK F T₁ K) ≤ 1 := le_trans (finrank_affRelK_mono T₁ le_top) (le_of_eq hRT1)
        have hRT2K : finrank F (affRelK F T₂ K) ≤ 1 := le_trans (finrank_affRelK_mono T₂ le_top) (le_of_eq hRT2)
        have hdim1 : den1 ≤ finrank F ↥(K ⊓ U₁) := by dsimp only [den1, U₁]; omega
        have hdim2 : den2 ≤ finrank F ↥(K ⊓ U₂) := by dsimp only [den2, U₂]; omega
        -- Submodularity: dim(K ⊓ (U₁ ⊔ U₂)) + dim(K ⊓ (U₁ ⊓ U₂)) ≥ dim(K ⊓ U₁) + dim(K ⊓ U₂)
        have hsubmod : finrank F ↥(K ⊓ U₁) + finrank F ↥(K ⊓ U₂) ≤
            finrank F ↥(K ⊓ (U₁ ⊔ U₂)) + finrank F ↥(K ⊓ (U₁ ⊓ U₂)) := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ U₁) (K ⊓ U₂)
          have hle_sup : (K ⊓ U₁) ⊔ (K ⊓ U₂) ≤ K ⊓ (U₁ ⊔ U₂) :=
            sup_le (inf_le_inf_left K le_sup_left) (inf_le_inf_left K le_sup_right)
          have heq_inf : (K ⊓ U₁) ⊓ (K ⊓ U₂) = K ⊓ (U₁ ⊓ U₂) := by
            ext x; simp [and_comm, and_left_comm, and_assoc]
          rw [heq_inf] at hmod
          have hmono := Submodule.finrank_mono hle_sup
          omega
        have hsubmod_r : (finrank F ↥(K ⊓ U₁) : ℝ) + (finrank F ↥(K ⊓ U₂) : ℝ) ≤
            (finrank F ↥(K ⊓ (U₁ ⊔ U₂)) : ℝ) + (finrank F ↥(K ⊓ (U₁ ⊓ U₂)) : ℝ) := by
          exact_mod_cast hsubmod
        have hL_ge : (finrank F ↥(K ⊓ U₁) : ℝ) / (den1 : ℝ) + (finrank F ↥(K ⊓ U₂) : ℝ) / (den2 : ℝ) ≤ L_K := by
          dsimp only [L_K, lam1, lam2]
          have h1 := mul_le_mul_of_nonneg_left hsubmod_r (by positivity : (0 : ℝ) ≤ 1 / (den2 : ℝ))
          linarith [show (1 / (den1 : ℝ) - 1 / (den2 : ℝ)) * (finrank F ↥(K ⊓ U₁) : ℝ) +
              1 / (den2 : ℝ) * ((finrank F ↥(K ⊓ U₁) : ℝ) + (finrank F ↥(K ⊓ U₂) : ℝ)) =
              (finrank F ↥(K ⊓ U₁) : ℝ) / (den1 : ℝ) + (finrank F ↥(K ⊓ U₂) : ℝ) / (den2 : ℝ) by ring]
        have h1 : (1 : ℝ) ≤ (finrank F ↥(K ⊓ U₁) : ℝ) / (den1 : ℝ) := by
          rw [le_div_iff₀ hden1_r, one_mul]; exact_mod_cast hdim1
        have h2 : (1 : ℝ) ≤ (finrank F ↥(K ⊓ U₂) : ℝ) / (den2 : ℝ) := by
          rw [le_div_iff₀ hden2_r, one_mul]; exact_mod_cast hdim2
        linarith
    · -- Cost = d₀ + t₁ / den1 + t₂ / den2 ≤ d₀ + 4
      simp only [DualCertInf.cost, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, one_mul, hr2]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
      have hmod_r : (finrank F ↥(U₁ ⊔ U₂) : ℝ) + (finrank F ↥(U₁ ⊓ U₂) : ℝ) = (t₁ : ℝ) + (t₂ : ℝ) := by
        exact_mod_cast hmod
      have hcost1 : (t₁ : ℝ) / (den1 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hden1_r]
        have : t₁ ≤ 2 * den1 := by dsimp only [den1]; omega
        exact_mod_cast this
      have hcost2 : (t₂ : ℝ) / (den2 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hden2_r]
        have : t₂ ≤ 2 * den2 := by dsimp only [den2]; omega
        exact_mod_cast this
      have hsum_eq : lam1 * (t₁ : ℝ) + lam2 * (finrank F ↥(U₁ ⊔ U₂) : ℝ) + lam2 * (finrank F ↥(U₁ ⊓ U₂) : ℝ) =
          (t₁ : ℝ) / (den1 : ℝ) + (t₂ : ℝ) / (den2 : ℝ) := by
        dsimp only [lam1, lam2]
        have hcomb : 1 / (den2 : ℝ) * (finrank F ↥(U₁ ⊔ U₂) : ℝ) + 1 / (den2 : ℝ) * (finrank F ↥(U₁ ⊓ U₂) : ℝ) =
            1 / (den2 : ℝ) * ((t₁ : ℝ) + (t₂ : ℝ)) := by rw [← mul_add, hmod_r]
        linarith [show (1 / (den1 : ℝ) - 1 / (den2 : ℝ)) * (t₁ : ℝ) + 1 / (den2 : ℝ) * ((t₁ : ℝ) + (t₂ : ℝ)) =
          (t₁ : ℝ) / (den1 : ℝ) + (t₂ : ℝ) / (den2 : ℝ) by ring]
      change (affDim F S : ℝ) + lam1 * (t₁ : ℝ) + lam2 * (finrank F ↥(U₁ ⊔ U₂) : ℝ) +
        lam2 * (finrank F ↥(U₁ ⊓ U₂) : ℝ) ≤ (affDim F S : ℝ) + 2 * 2
      linarith

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
