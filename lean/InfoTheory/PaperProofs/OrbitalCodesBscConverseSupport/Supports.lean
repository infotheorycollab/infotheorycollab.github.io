import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.GeneralWords

/-! Coordinate splits and disjointly supported subgroups.

* `succ_glue`: success factorizes over a split of the coordinates into `A` and its
  complement (Lemma 1(2) on an arbitrary coordinate set).
* `succ_orb_sup` and `card_orb_sup`: two subgroups supported on disjoint coordinate
  sets generate a subgroup whose orbit code is the Cartesian product of the two
  orbit codes.
* `succ_orb_le_prod`: the disjoint-support product bound of Lemma 1(4), in the form
  `P_c(vG) ≤ ∏ (1 - p^{d_i})`. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open ZeroUndetectedErrorThetaConverse (channelProduct)
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Split

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- Splitting a word into its restrictions to `A` and to the complement of `A`. -/
def splitW (A : Finset ι) : (ι → Bool) ≃ (({i // i ∈ A} → Bool) × ({i // i ∉ A} → Bool)) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => Bool)

/-- Restriction of a word to `A`. -/
def rIn (A : Finset ι) (w : ι → Bool) : {i // i ∈ A} → Bool := fun i => w i

/-- Restriction of a word to the complement of `A`. -/
def rOut (A : Finset ι) (w : ι → Bool) : {i // i ∉ A} → Bool := fun i => w i

@[simp] theorem splitW_apply (A : Finset ι) (w : ι → Bool) :
    splitW A w = (rIn A w, rOut A w) := rfl

theorem bscPow_splitW (A : Finset ι) (x y : ι → Bool) :
    (channelProduct (bscPow p hp0 hp1 {i // i ∈ A}) (bscPow p hp0 hp1 {i // i ∉ A})).trans
        (splitW A x) (splitW A y) = (bscPow p hp0 hp1 ι).trans x y := by
  change (∏ i : {i // i ∈ A}, (bsc p hp0 hp1).trans (x i) (y i)) *
      (∏ i : {i // i ∉ A}, (bsc p hp0 hp1).trans (x i) (y i)) =
    ∏ i, (bsc p hp0 hp1).trans (x i) (y i)
  convert Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ A)
    (fun i => (bsc p hp0 hp1).trans (x i) (y i)) using 2
  exact Finset.prod_congr (by ext; simp) (fun _ _ => rfl)

/-- The code on `ι` whose restrictions to `A` and to its complement range
independently over `C₁` and `C₂`. -/
noncomputable def glue (A : Finset ι) (C₁ : Finset ({i // i ∈ A} → Bool))
    (C₂ : Finset ({i // i ∉ A} → Bool)) : Finset (ι → Bool) :=
  (C₁ ×ˢ C₂).map (splitW A).symm.toEmbedding

theorem mem_glue {A : Finset ι} {C₁ : Finset ({i // i ∈ A} → Bool)}
    {C₂ : Finset ({i // i ∉ A} → Bool)} {w : ι → Bool} :
    w ∈ glue A C₁ C₂ ↔ rIn A w ∈ C₁ ∧ rOut A w ∈ C₂ := by
  unfold glue
  rw [Finset.mem_map_equiv, Equiv.symm_symm, splitW_apply, Finset.mem_product]

theorem card_glue (A : Finset ι) (C₁ : Finset ({i // i ∈ A} → Bool))
    (C₂ : Finset ({i // i ∉ A} → Bool)) :
    (glue A C₁ C₂).card = C₁.card * C₂.card := by
  unfold glue
  rw [Finset.card_map, Finset.card_product]

/-- Lemma 1(2) on a split of the coordinates. -/
theorem succ_glue (A : Finset ι) (C₁ : Finset ({i // i ∈ A} → Bool))
    (C₂ : Finset ({i // i ∉ A} → Bool)) (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) :
    succ p hp0 hp1 ι (glue A C₁ C₂) =
      succ p hp0 hp1 {i // i ∈ A} C₁ * succ p hp0 hp1 {i // i ∉ A} C₂ := by
  unfold succ glue
  rw [channelSuccess_relabel
    (channelProduct (bscPow p hp0 hp1 {i // i ∈ A}) (bscPow p hp0 hp1 {i // i ∉ A}))
    (bscPow p hp0 hp1 ι) (C₁ ×ˢ C₂) (h₁.product h₂) (splitW A).symm (splitW A).symm ?_]
  · exact channelSuccess_product _ _ _ _ h₁ h₂
  · intro x y
    rw [← bscPow_splitW p hp0 hp1 A, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem channelSuccess_singleton {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y) (x : X) :
    channelSuccess W {x} = 1 := by
  unfold channelSuccess
  have h (y : Y) : maxLikelihood W {x} y = W.trans x y := by
    rw [maxLikelihood, dif_pos (Finset.singleton_nonempty x), Finset.sup'_singleton]
  simp_rw [h, W.sum_one]
  simp

theorem succ_singleton (κ : Type*) [Fintype κ] [DecidableEq κ] (x : κ → Bool) :
    succ p hp0 hp1 κ {x} = 1 :=
  channelSuccess_singleton _ x

end Split

section Support

/-- Permutations fixing every coordinate outside `A`. -/
def outsideFix (A : Finset ι) : Subgroup (Equiv.Perm ι) where
  carrier := {h | ∀ i ∉ A, h i = i}
  mul_mem' {a b} ha hb i hi := by
    change a (b i) = i
    rw [hb i hi, ha i hi]
  one_mem' i _ := rfl
  inv_mem' {a} ha i hi := by
    change a.symm i = i
    rw [Equiv.symm_apply_eq, ha i hi]

theorem mem_outsideFix {A : Finset ι} {h : Equiv.Perm ι} :
    h ∈ outsideFix A ↔ ∀ i ∉ A, h i = i := Iff.rfl

theorem outsideFix_mono {A B : Finset ι} (hAB : A ⊆ B) : outsideFix A ≤ outsideFix B :=
  fun _ h i hi => h i (fun hA => hi (hAB hA))

theorem apply_mem_of_mem_outsideFix {A : Finset ι} {h : Equiv.Perm ι} (hh : h ∈ outsideFix A)
    {i : ι} (hi : i ∈ A) : h i ∈ A := by
  by_contra hc
  have h1 := hh (h i) hc
  have : h i = i := h.injective h1
  exact hc (by rw [this]; exact hi)

theorem apply_not_mem_of_mem_outsideFix {A B : Finset ι} (hAB : Disjoint A B)
    {h : Equiv.Perm ι} (hh : h ∈ outsideFix B) {i : ι} (hi : i ∉ A) : h i ∉ A := by
  by_cases hiB : i ∈ B
  · exact Finset.disjoint_right.mp hAB (apply_mem_of_mem_outsideFix hh hiB)
  · rw [hh i hiB]; exact hi

theorem commute_of_disjoint {A B : Finset ι} (hAB : Disjoint A B) {a b : Equiv.Perm ι}
    (ha : a ∈ outsideFix A) (hb : b ∈ outsideFix B) : a * b = b * a := by
  ext i
  change a (b i) = b (a i)
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := Finset.disjoint_left.mp hAB hiA
    have haiB : a i ∉ B := Finset.disjoint_left.mp hAB (apply_mem_of_mem_outsideFix ha hiA)
    rw [hb i hiB, hb (a i) haiB]
  · rw [ha i hiA, ha (b i) (apply_not_mem_of_mem_outsideFix hAB hb hiA)]

/-- The product set of two elementwise-commuting subgroups. -/
def prodSubgroup (H₁ H₂ : Subgroup (Equiv.Perm ι))
    (hc : ∀ a ∈ H₁, ∀ b ∈ H₂, a * b = b * a) : Subgroup (Equiv.Perm ι) where
  carrier := {k | ∃ a ∈ H₁, ∃ b ∈ H₂, k = a * b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    refine ⟨a * a', H₁.mul_mem ha ha', b * b', H₂.mul_mem hb hb', ?_⟩
    rw [mul_assoc, ← mul_assoc b, ← hc a' ha' b hb, mul_assoc, mul_assoc]
  one_mem' := ⟨1, H₁.one_mem, 1, H₂.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨a⁻¹, H₁.inv_mem ha, b⁻¹, H₂.inv_mem hb, ?_⟩
    rw [mul_inv_rev]
    exact (hc a⁻¹ (H₁.inv_mem ha) b⁻¹ (H₂.inv_mem hb)).symm

theorem mem_sup_of_disjoint {A B : Finset ι} (hAB : Disjoint A B)
    {H₁ H₂ : Subgroup (Equiv.Perm ι)} (h₁ : H₁ ≤ outsideFix A) (h₂ : H₂ ≤ outsideFix B)
    {k : Equiv.Perm ι} (hk : k ∈ H₁ ⊔ H₂) : ∃ a ∈ H₁, ∃ b ∈ H₂, k = a * b := by
  have hc : ∀ a ∈ H₁, ∀ b ∈ H₂, a * b = b * a :=
    fun a ha b hb => commute_of_disjoint hAB (h₁ ha) (h₂ hb)
  have hle : H₁ ⊔ H₂ ≤ prodSubgroup H₁ H₂ hc := by
    refine sup_le (fun a ha => ⟨a, ha, 1, H₂.one_mem, by simp⟩)
      (fun b hb => ⟨1, H₁.one_mem, b, hb, by simp⟩)
  exact hle hk

theorem sup_le_outsideFix {A B : Finset ι} {H₁ H₂ : Subgroup (Equiv.Perm ι)}
    (h₁ : H₁ ≤ outsideFix A) (h₂ : H₂ ≤ outsideFix B) : H₁ ⊔ H₂ ≤ outsideFix (A ∪ B) :=
  sup_le (h₁.trans (outsideFix_mono Finset.subset_union_left))
    (h₂.trans (outsideFix_mono Finset.subset_union_right))

variable (v : ι → Bool)

private theorem comp_mul_in {A B : Finset ι} (hAB : Disjoint A B) {a b : Equiv.Perm ι}
    (hb : b ∈ outsideFix B) {i : ι} (hi : i ∈ A) : (v ∘ (a * b)) i = (v ∘ a) i := by
  change v (a (b i)) = v (a i)
  rw [hb i (Finset.disjoint_left.mp hAB hi)]

private theorem comp_mul_out {A B : Finset ι} (hAB : Disjoint A B) {a b : Equiv.Perm ι}
    (ha : a ∈ outsideFix A) (hb : b ∈ outsideFix B) {i : ι} (hi : i ∉ A) :
    (v ∘ (a * b)) i = (v ∘ b) i := by
  change v (a (b i)) = v (b i)
  rw [ha (b i) (apply_not_mem_of_mem_outsideFix hAB hb hi)]

theorem orb_eq_glue_of_le {A : Finset ι} {H : Subgroup (Equiv.Perm ι)} (h : H ≤ outsideFix A) :
    orb v H = glue A ((orb v H).image (rIn A)) {rOut A v} := by
  ext w
  rw [mem_glue, Finset.mem_image, Finset.mem_singleton]
  constructor
  · intro hw
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hw
    funext i
    exact congrArg v (h hσ i i.2)
  · rintro ⟨⟨x, hx, hxw⟩, hout⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hx
    refine mem_orb.mpr ⟨σ, hσ, ?_⟩
    funext i
    by_cases hi : i ∈ A
    · exact (congrFun hxw ⟨i, hi⟩).symm
    · have := congrFun hout ⟨i, hi⟩
      simp only [rOut] at this
      rw [this]
      exact congrArg v (h hσ i hi).symm

theorem orb_eq_glue_of_le_out {A B : Finset ι} (hAB : Disjoint A B) {H : Subgroup (Equiv.Perm ι)}
    (h : H ≤ outsideFix B) :
    orb v H = glue A {rIn A v} ((orb v H).image (rOut A)) := by
  ext w
  rw [mem_glue, Finset.mem_image, Finset.mem_singleton]
  constructor
  · intro hw
    refine ⟨?_, ⟨w, hw, rfl⟩⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hw
    funext i
    exact congrArg v (h hσ i (Finset.disjoint_left.mp hAB i.2))
  · rintro ⟨hin, ⟨x, hx, hxw⟩⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hx
    refine mem_orb.mpr ⟨σ, hσ, ?_⟩
    funext i
    by_cases hi : i ∈ A
    · have := congrFun hin ⟨i, hi⟩
      simp only [rIn] at this
      rw [this]
      exact congrArg v (h hσ i (Finset.disjoint_left.mp hAB hi)).symm
    · exact (congrFun hxw ⟨i, hi⟩).symm

theorem orb_sup_eq_glue {A B : Finset ι} (hAB : Disjoint A B) {H₁ H₂ : Subgroup (Equiv.Perm ι)}
    (h₁ : H₁ ≤ outsideFix A) (h₂ : H₂ ≤ outsideFix B) :
    orb v (H₁ ⊔ H₂) = glue A ((orb v H₁).image (rIn A)) ((orb v H₂).image (rOut A)) := by
  ext w
  rw [mem_glue, Finset.mem_image, Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨k, hk, rfl⟩ := mem_orb.mp hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_disjoint hAB h₁ h₂ hk
    refine ⟨⟨v ∘ a, mem_orb.mpr ⟨a, ha, rfl⟩, ?_⟩, ⟨v ∘ b, mem_orb.mpr ⟨b, hb, rfl⟩, ?_⟩⟩
    · funext i
      exact (comp_mul_in v hAB (h₂ hb) i.2).symm
    · funext i
      exact (comp_mul_out v hAB (h₁ ha) (h₂ hb) i.2).symm
  · rintro ⟨⟨x, hx, hxw⟩, ⟨y, hy, hyw⟩⟩
    obtain ⟨a, ha, rfl⟩ := mem_orb.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_orb.mp hy
    refine mem_orb.mpr ⟨a * b, Subgroup.mul_mem _ (Subgroup.mem_sup_left ha)
      (Subgroup.mem_sup_right hb), ?_⟩
    funext i
    by_cases hi : i ∈ A
    · rw [comp_mul_in v hAB (h₂ hb) hi]
      exact (congrFun hxw ⟨i, hi⟩).symm
    · rw [comp_mul_out v hAB (h₁ ha) (h₂ hb) hi]
      exact (congrFun hyw ⟨i, hi⟩).symm

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- Orbit success factorizes over disjointly supported subgroups. -/
theorem succ_orb_sup {A B : Finset ι} (hAB : Disjoint A B) {H₁ H₂ : Subgroup (Equiv.Perm ι)}
    (h₁ : H₁ ≤ outsideFix A) (h₂ : H₂ ≤ outsideFix B) :
    succ p hp0 hp1 ι (orb v (H₁ ⊔ H₂)) =
      succ p hp0 hp1 ι (orb v H₁) * succ p hp0 hp1 ι (orb v H₂) := by
  have n₁ : ((orb v H₁).image (rIn A)).Nonempty := (orb_nonempty v H₁).image _
  have n₂ : ((orb v H₂).image (rOut A)).Nonempty := (orb_nonempty v H₂).image _
  rw [orb_sup_eq_glue v hAB h₁ h₂, succ_glue p hp0 hp1 A _ _ n₁ n₂]
  conv_rhs => rw [orb_eq_glue_of_le v h₁, orb_eq_glue_of_le_out v hAB h₂]
  rw [succ_glue p hp0 hp1 A _ _ n₁ (Finset.singleton_nonempty _),
    succ_glue p hp0 hp1 A _ _ (Finset.singleton_nonempty _) n₂,
    succ_singleton, succ_singleton, mul_one, one_mul]

/-- Orbit sizes multiply over disjointly supported subgroups. -/
theorem card_orb_sup {A B : Finset ι} (hAB : Disjoint A B) {H₁ H₂ : Subgroup (Equiv.Perm ι)}
    (h₁ : H₁ ≤ outsideFix A) (h₂ : H₂ ≤ outsideFix B) :
    (orb v (H₁ ⊔ H₂)).card = (orb v H₁).card * (orb v H₂).card := by
  rw [orb_sup_eq_glue v hAB h₁ h₂, card_glue]
  conv_rhs => rw [orb_eq_glue_of_le v h₁, orb_eq_glue_of_le_out v hAB h₂]
  rw [card_glue, card_glue, Finset.card_singleton, Finset.card_singleton, mul_one, one_mul]

/-- **Lemma 1(4), product bound.** If `G` contains elements `g t` (`t ∈ s`) supported on
pairwise disjoint coordinate sets `A t`, each moving `v`, then
`P_c(vG) ≤ ∏_t (1 - p^{d(v, v ∘ g t)})`. -/
theorem succ_orb_le_prod (hp : p ≤ 1/2) {τ : Type*} [DecidableEq τ] (s : Finset τ)
    (g : τ → Equiv.Perm ι) (A : τ → Finset ι) {G : Subgroup (Equiv.Perm ι)}
    (hdisj : (s : Set τ).PairwiseDisjoint A) (hsupp : ∀ t ∈ s, g t ∈ outsideFix (A t))
    (hG : ∀ t ∈ s, g t ∈ G) (hmove : ∀ t ∈ s, v ∘ g t ≠ v) :
    succ p hp0 hp1 ι (orb v G) ≤ ∏ t ∈ s, (1 - p ^ hammingDist v (v ∘ g t)) := by
  suffices h : ∃ K ≤ G, K ≤ outsideFix (s.biUnion A) ∧
      succ p hp0 hp1 ι (orb v K) ≤ ∏ t ∈ s, (1 - p ^ hammingDist v (v ∘ g t)) by
    obtain ⟨K, hKG, -, hK⟩ := h
    exact (succ_orb_mono p hp0 hp1 v hKG).trans hK
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, bot_le, bot_le, ?_⟩
    rw [Finset.prod_empty]
    exact succ_orb_le_one p hp0 hp1 v ⊥
  | @insert a s ha ih =>
    have hdisj' : (s : Set τ).PairwiseDisjoint A :=
      hdisj.subset (by simp [Set.subset_insert])
    obtain ⟨K, hKG, hKs, hK⟩ := ih hdisj' (fun t ht => hsupp t (Finset.mem_insert_of_mem ht))
      (fun t ht => hG t (Finset.mem_insert_of_mem ht))
      (fun t ht => hmove t (Finset.mem_insert_of_mem ht))
    have hAa : Disjoint (A a) (s.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      intro t ht
      exact hdisj (by simp) (by simp [ht]) (by rintro rfl; exact ha ht)
    have hz : Subgroup.zpowers (g a) ≤ outsideFix (A a) :=
      (Subgroup.zpowers_le).mpr (hsupp a (Finset.mem_insert_self a s))
    refine ⟨Subgroup.zpowers (g a) ⊔ K,
      sup_le ((Subgroup.zpowers_le).mpr (hG a (Finset.mem_insert_self a s))) hKG, ?_, ?_⟩
    · rw [Finset.biUnion_insert]
      exact sup_le_outsideFix hz hKs
    · rw [succ_orb_sup v p hp0 hp1 hAa hz hKs, Finset.prod_insert ha]
      have hpair := pow_le_one_sub_succ_of_move p hp0 hp1 hp (Subgroup.mem_zpowers (g a))
        (hmove a (Finset.mem_insert_self a s))
      exact mul_le_mul (by linarith) hK (succ_orb_nonneg p hp0 hp1 v K)
        (by linarith [succ_orb_nonneg p hp0 hp1 v (Subgroup.zpowers (g a))])

end Support

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
