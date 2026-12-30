import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Multiletter

/-! Capacity-level additivity with an arbitrary partner for channels whose relaxed rates are
dominated by their own inner rates. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge Filter Topology
open scoped Pointwise

variable {X Y Z Y₁ Y₂ X' Y₁' Y₂' : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype X'] [Fintype Y₁'] [Fintype Y₂']

/-- Product of two broadcast channels. -/
def prodBC (W : BroadcastChannel X Y₁ Y₂) (K : BroadcastChannel X' Y₁' Y₂') :
    BroadcastChannel (X × X') (Y₁ × Y₁') (Y₂ × Y₂') where
  trans := fun x y => W.trans x.1 (y.1.1, y.2.1) * K.trans x.2 (y.1.2, y.2.2)
  nonneg := fun x y => mul_nonneg (W.nonneg _ _) (K.nonneg _ _)
  sum_one := fun x => by
    rw [← (Equiv.prodProdProdComm Y₁ Y₂ Y₁' Y₂').sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.prodProdProdComm_apply, ← Finset.mul_sum]
    have e : ∀ x', ∑ i : Y₁' × Y₂', K.trans x' (i.1, i.2) = 1 := fun x' => K.sum_one x'
    simp only [e, mul_one]
    exact W.sum_one x.1

lemma dmc_ext {A B : DMC X Y} (h : ∀ x y, A.trans x y = B.trans x y) : A = B := by
  cases A; cases B; congr; funext x y; exact h x y

lemma marg1_prod (W : BroadcastChannel X Y₁ Y₂) (K : BroadcastChannel X' Y₁' Y₂') :
    marg1 (prodBC W K) = prodCh (marg1 W) (marg1 K) := by
  refine dmc_ext fun x y => ?_
  simp only [marg1, prodBC, prodCh, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma marg2_prod (W : BroadcastChannel X Y₁ Y₂) (K : BroadcastChannel X' Y₁' Y₂') :
    marg2 (prodBC W K) = prodCh (marg2 W) (marg2 K) := by
  refine dmc_ext fun x y => ?_
  simp only [marg2, prodBC, prodCh, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ### Boundedness -/

lemma cmi_le {Ω C C' C'' : Type} [Fintype Ω] [Fintype C] [Fintype C'] [Fintype C''] [Nonempty C']
    (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') (h : Ω → C'') :
    cmi J f g h ≤ log2 (Fintype.card C') := by
  have a := cmi_eq J f g h
  have b : 0 ≤ minf J g h := mutualInfo_nonneg _
  rw [minf_eq] at b
  have c := Hf_le J (fun t => (f t, g t, h t)) (fun p => (p.1, p.2.2))
  have d : Hf J g ≤ log2 (Fintype.card C') := shannonEntropy_le_log2_card _
  dsimp only at c
  linarith

/-- The inner region is bounded. -/
lemma inner_bounded [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    Bornology.IsBounded (InnerH (marg1 W) (marg2 W)) := by
  haveI := nonempty_out (marg1 W); haveI := nonempty_out (marg2 W)
  refine (Metric.isBounded_Icc ((0 : ℝ), (0 : ℝ))
    (log2 (Fintype.card Y₁), log2 (Fintype.card Y₂))).subset ?_
  rw [← lmsyInner_eq]
  rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, h3, h4⟩
  have a1 : iV1Y1 P W ≤ _ := cmi_le _ _ _ _
  have a2 : iV2Y2 P W ≤ _ := cmi_le _ _ _ _
  have b1 : 0 ≤ iV1V2 P W := cmi_nonneg _ _ _ _
  have b2 : 0 ≤ iV1Y2c P W := cmi_nonneg _ _ _ _
  have b3 : 0 ≤ iV2Y1c P W := cmi_nonneg _ _ _ _
  exact Set.mem_Icc.mpr ⟨⟨h1, h2⟩, ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩

lemma closure_add_bounded {S T : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S) :
    closure (S + T) = closure S + closure T := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (Set.add_subset_add subset_closure subset_closure) ?_
    exact isClosed_closure.add_left_of_isCompact hS.isCompact_closure
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact map_mem_closure₂ continuous_add ha hb fun x hx y hy => Set.add_mem_add hx hy

/-! ### Trivial partner -/

/-- The channel with one input and one output. -/
def unitCh : DMC Unit Unit where
  trans := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  sum_one := fun _ => by simp

lemma InnerH.zero_mem [Nonempty X] (A : DMC X Y) (B : DMC X Z) : (0 : ℝ × ℝ) ∈ InnerH A B := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨le_rfl, le_rfl, Unit, Unit, Unit, inferInstance, inferInstance, inferInstance,
    fun _ _ _ x' => by classical exact if x' = x then 1 else 0, fun _ _ _ x' => ?_, ?_, ?_, ?_⟩
  · dsimp; split_ifs <;> simp
  · simp [tmass, mass]
    exact Finset.card_eq_one.mpr ⟨x, by ext; simp⟩
  · simp [rate1, relax1, pen, D0, D1, D2, D3]
  · simp [rate2, relax2, pen, D0, D1, D2, D3]

lemma InnerH.unit : InnerH unitCh unitCh = 0 := by
  refine Set.Subset.antisymm ?_ (Set.zero_subset.mpr (InnerH.zero_mem _ _))
  rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, _, h3, h4⟩
  have g : ∀ v, gam unitCh unitCh v = 0 := fun v => by simp [gam]
  have p := fun u => pen_nonneg unitCh (hm u)
  have k1 : R.1 ≤ 0 := h3.trans (Finset.sum_nonpos fun u _ => by
    have := p u; simp only [rate1, relax1, D2, D3, g, Finset.sum_const_zero]; linarith)
  have k2 : R.2 ≤ 0 := h4.trans (Finset.sum_nonpos fun u _ => by
    have := p u; simp only [rate2, relax2, D2, D0, g, Finset.sum_const_zero]; linarith)
  exact Set.mem_zero.mpr (Prod.ext (le_antisymm k1 h1) (le_antisymm k2 h2))

/-- Block channels of a dominated channel have no more than `n` single-letter regions. -/
lemma InnerH.power_eq [Nonempty X] {A : DMC X Y} {B : DMC X Z} (hD : Dominated A B) (n : ℕ) :
    InnerH (A.power n) (B.power n) = (n : ℝ) • InnerH A B := by
  have h := InnerH.power_prod hD n unitCh unitCh
  rw [InnerH.unit, add_zero] at h
  rw [← h]
  exact (InnerH.equiv (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
    (by intro x y; simp [prodCh, unitCh]) (by intro x y; simp [prodCh, unitCh])).symm

lemma mem_scale {S : Set (ℝ × ℝ)} {n : ℕ} (hn : 0 < n) {R : ℝ × ℝ} :
    ((n : ℝ) * R.1, (n : ℝ) * R.2) ∈ (n : ℝ) • S ↔ R ∈ S := by
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have : ((n : ℝ) * R.1, (n : ℝ) * R.2) = (n : ℝ) • R := rfl
  rw [this, Set.smul_mem_smul_set_iff₀ h0]

lemma multi_eq [Nonempty X] {A : DMC X Y} {B : DMC X Z} (hD : Dominated A B) :
    MultiInner A B = InnerH A B := by
  ext R
  constructor
  · rintro ⟨n, hn, h⟩
    rw [InnerH.power_eq hD] at h
    exact (mem_scale hn).mp h
  · intro h
    refine ⟨1, one_pos, ?_⟩
    rw [InnerH.power_eq hD]
    exact (mem_scale one_pos).mpr h

lemma multi_prod [Nonempty X] {A : DMC X Y₁} {B : DMC X Y₂} (hD : Dominated A B)
    (A' : DMC X' Y₁') (B' : DMC X' Y₂') :
    MultiInner (prodCh A A') (prodCh B B') = InnerH A B + MultiInner A' B' := by
  ext R
  constructor
  · rintro ⟨n, hn, h⟩
    rw [InnerH.power_prodCh, InnerH.power_prod hD] at h
    obtain ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hs⟩ := h
    have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have s1 : (n : ℝ) * P.1 + Q.1 = n * R.1 := congrArg Prod.fst hs
    have s2 : (n : ℝ) * P.2 + Q.2 = n * R.2 := congrArg Prod.snd hs
    refine ⟨P, hP, (Q.1 / n, Q.2 / n), ⟨n, hn, ?_⟩, ?_⟩
    · have : ((n : ℝ) * (Q.1 / n), (n : ℝ) * (Q.2 / n)) = Q :=
        Prod.ext (mul_div_cancel₀ _ h0) (mul_div_cancel₀ _ h0)
      rw [this]; exact hQ
    · refine Prod.ext ?_ ?_
      · change P.1 + Q.1 / n = R.1; field_simp; linarith
      · change P.2 + Q.2 / n = R.2; field_simp; linarith
  · rintro ⟨P, hP, Q, ⟨n, hn, hQ⟩, rfl⟩
    refine ⟨n, hn, ?_⟩
    rw [InnerH.power_prodCh, InnerH.power_prod hD]
    refine ⟨(n : ℝ) • P, Set.smul_mem_smul_set hP, _, hQ, ?_⟩
    refine Prod.ext ?_ ?_
    · change (n : ℝ) * P.1 + n * Q.1 = n * (P.1 + Q.1); ring
    · change (n : ℝ) * P.2 + n * Q.2 = n * (P.2 + Q.2); ring

/-! ### Capacity statements -/

lemma capacity_eq_closure_multi (hL : LMSYInnerBound) [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    secrecyCapacity W = closure (MultiInner (marg1 W) (marg2 W)) :=
  Set.Subset.antisymm (capacity_subset_multi W)
    (closure_minimal (fun _ hR => multi_mem_capacity hL hR) isClosed_closure)

/-- The inner bound is tight for dominated channels. -/
theorem capacity_of_dominated (hL : LMSYInnerBound) [Nonempty X] {W : BroadcastChannel X Y₁ Y₂}
    (hD : Dominated (marg1 W) (marg2 W)) : secrecyCapacity W = closure (lmsyInner W) := by
  rw [capacity_eq_closure_multi hL, multi_eq hD, lmsyInner_eq]

/-- **Additivity with an arbitrary partner.** -/
theorem capacity_prod (hL : LMSYInnerBound) [Nonempty X] [Nonempty X']
    {W : BroadcastChannel X Y₁ Y₂} (hD : Dominated (marg1 W) (marg2 W))
    (K : BroadcastChannel X' Y₁' Y₂') :
    secrecyCapacity (prodBC W K) = secrecyCapacity W + secrecyCapacity K ∧
    closure (lmsyInner (prodBC W K)) = closure (lmsyInner W) + closure (lmsyInner K) := by
  constructor
  · rw [capacity_eq_closure_multi hL, capacity_eq_closure_multi hL W, capacity_eq_closure_multi hL K,
      marg1_prod, marg2_prod, multi_prod hD, multi_eq hD, closure_add_bounded (inner_bounded W)]
  · rw [lmsyInner_eq, lmsyInner_eq, lmsyInner_eq, marg1_prod, marg2_prod, InnerH.prod_eq hD,
      closure_add_bounded (inner_bounded W)]

/-! ### Exchange of the receivers -/

/-- Exchange the two receivers. -/
def swapBC (W : BroadcastChannel X Y₁ Y₂) : BroadcastChannel X Y₂ Y₁ where
  trans := fun x y => W.trans x (y.2, y.1)
  nonneg := fun x y => W.nonneg _ _
  sum_one := fun x => by
    rw [← (Equiv.prodComm Y₁ Y₂).sum_comp]; exact W.sum_one x

lemma marg1_swap (W : BroadcastChannel X Y₁ Y₂) : marg1 (swapBC W) = marg2 W := rfl
lemma marg2_swap (W : BroadcastChannel X Y₁ Y₂) : marg2 (swapBC W) = marg1 W := rfl

/-- Exchange the two coordinates of a set of rate pairs. -/
def swapSet (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {R | (R.2, R.1) ∈ S}

lemma InnerH.swap_eq (A : DMC X Y) (B : DMC X Z) : InnerH B A = swapSet (InnerH A B) :=
  Set.ext fun _ => ⟨fun h => InnerH.swap h, fun h => InnerH.swap h⟩

lemma multi_swap (A : DMC X Y) (B : DMC X Z) : MultiInner B A = swapSet (MultiInner A B) := by
  ext R
  constructor <;> rintro ⟨n, hn, h⟩ <;> exact ⟨n, hn, InnerH.swap h⟩

lemma closure_swapSet (S : Set (ℝ × ℝ)) : closure (swapSet S) = swapSet (closure S) :=
  ((Homeomorph.prodComm ℝ ℝ).preimage_closure S).symm

/-- The capacity region of the reversed channel is the reflected region. -/
theorem capacity_swap (hL : LMSYInnerBound) [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    secrecyCapacity (swapBC W) = swapSet (secrecyCapacity W) := by
  rw [capacity_eq_closure_multi hL, capacity_eq_closure_multi hL W, marg1_swap, marg2_swap,
    multi_swap, closure_swapSet]

lemma swapSet_add (S T : Set (ℝ × ℝ)) : swapSet (S + T) = swapSet S + swapSet T := by
  ext R
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨(a.2, a.1), ha, (b.2, b.1), hb,
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨(a.2, a.1), ha, (b.2, b.1), hb,
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩

lemma swap_prod (W : BroadcastChannel X Y₁ Y₂) (K : BroadcastChannel X' Y₁' Y₂') :
    swapBC (prodBC W K) = prodBC (swapBC W) (swapBC K) := rfl

/-- Additivity when the first factor is dominated after exchanging the receivers. -/
theorem capacity_prod_rev (hL : LMSYInnerBound) [Nonempty X] [Nonempty X']
    {W : BroadcastChannel X Y₁ Y₂} (hD : Dominated (marg2 W) (marg1 W))
    (K : BroadcastChannel X' Y₁' Y₂') :
    secrecyCapacity (prodBC W K) = secrecyCapacity W + secrecyCapacity K ∧
    closure (lmsyInner (prodBC W K)) = closure (lmsyInner W) + closure (lmsyInner K) := by
  have inv : ∀ S : Set (ℝ × ℝ), swapSet (swapSet S) = S := fun S => rfl
  have sw : ∀ {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] (W : BroadcastChannel X Y₁ Y₂),
      closure (lmsyInner (swapBC W)) = swapSet (closure (lmsyInner W)) := by
    intro X Y₁ Y₂ _ _ _ W
    rw [lmsyInner_eq, lmsyInner_eq, marg1_swap, marg2_swap, InnerH.swap_eq, closure_swapSet]
  obtain ⟨h1, h2⟩ := capacity_prod hL (W := swapBC W) hD (swapBC K)
  rw [← swap_prod] at h1 h2
  constructor
  · rw [capacity_swap hL, capacity_swap hL, capacity_swap hL, ← swapSet_add] at h1
    rw [← inv (secrecyCapacity (prodBC W K)), h1, inv]
  · rw [sw, sw, sw, ← swapSet_add] at h2
    rw [← inv (closure (lmsyInner (prodBC W K))), h2, inv]

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
