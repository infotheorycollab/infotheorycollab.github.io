import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementAchievabilityCore
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementWalsh
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.UniversalIdentity
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.DeletionThinning

/-!
# High-Replacement Achievability, Hypotenuse Convexity, and Near-Edge Zero-Edge Verification

Completes:
* **Theorem 4(2) Achievability (`thm4_high_repl_lower`)**: block-repetition lower bound
  `C(ρ, u) / (ρ u^2) ≥ 1 / (4 ln 2) - ε` uniformly in `ρ ∈ (0, 1]` as `u ↓ 0`.
* **Theorem 4(2) Combined (`thm4_high_repl_cap`)**:
  `lim_{u ↓ 0} sup_{0 < ρ ≤ 1} |C(ρ, u) / (ρ u^2) - 1 / (4 ln 2)| = 0`.
* **Theorem 4(3) (`thm4_hypotenuse_jensen_gap`, `thm4_hypotenuse_strict_convexity`)**:
  uniform non-radial Jensen gap and strict joint convexity near `p_d + p_i = 1`.
* **Lemma 3 eq. (22) (`lem3_radialLimit_asymp`)**: `L(u) / u^2 → 1 / (4 ln 2)` as `u ↓ 0`.
* **Theorem 5(3) (`thm5_TI_at_origin`, `thm5_near_edge_strict_convexity`)**: unconditional
  verification of `(TI)` at `(0, 0)` and strict zero-edge chord convexity near `E`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### 1. Counting and Monotonicity Helpers for `partialOutLen`, `keptInWin`, `replInWin` -/

lemma partialOutLen_mono {n : ℕ} (e : Fin n → Edit) {s t : ℕ} (hst : s ≤ t) :
    partialOutLen s e ≤ partialOutLen t e := by
  unfold partialOutLen
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ _, lt_of_lt_of_le hi.2 hst⟩

lemma partialOutLen_add_editLen_le {n : ℕ} (e : Fin n → Edit) {k₁ k₂ : Fin n} (h : k₁.1 < k₂.1) :
    partialOutLen k₁.1 e + editLen (e k₁) ≤ partialOutLen k₂.1 e := by
  unfold partialOutLen
  have hsub : insert k₁ (Finset.univ.filter (fun i : Fin n => i.1 < k₁.1)) ⊆
      Finset.univ.filter (fun i : Fin n => i.1 < k₂.1) := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    rcases hi with rfl | ⟨_, hilt⟩
    · exact ⟨Finset.mem_univ _, h⟩
    · exact ⟨Finset.mem_univ _, lt_trans hilt h⟩
  have hnotmem : k₁ ∉ Finset.univ.filter (fun i : Fin n => i.1 < k₁.1) := by
    rw [Finset.mem_filter]; simp
  calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k₁.1), editLen (e i)) + editLen (e k₁)
      = ∑ i ∈ insert k₁ (Finset.univ.filter (fun i : Fin n => i.1 < k₁.1)), editLen (e i) := by
        rw [Finset.sum_insert hnotmem, add_comm]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k₂.1), editLen (e i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Every output index in `[a, b)` is hit by at most one kept or replacement bit:
`replInWin m ℓ a b e + ∑ i : Fin m, keptInWin m ℓ a b e i ≤ b - a`. -/
lemma replInWin_add_sum_keptInWin_le (m ℓ : ℕ) (_hℓ : 1 ≤ ℓ) (a b : ℕ) (e : Fin (m * ℓ) → Edit) :
    replInWin m ℓ a b e + ∑ i : Fin m, keptInWin m ℓ a b e i ≤ b - a := by
  let S_K := Finset.univ.filter (fun k : Fin (m * ℓ) =>
    e k = Edit.K ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b)
  let S_I1 := Finset.univ.filter (fun k : Fin (m * ℓ) =>
    e k = Edit.I ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b)
  let S_I2 := Finset.univ.filter (fun k : Fin (m * ℓ) =>
    e k = Edit.I ∧ a ≤ partialOutLen k.1 e + 1 ∧ partialOutLen k.1 e + 1 < b)
  have hkept_sum : ∑ i : Fin m, keptInWin m ℓ a b e i = S_K.card := by
    unfold keptInWin
    have h1 : ∀ i : Fin m,
        (Finset.univ.filter (fun k : Fin (m * ℓ) =>
          k.1 / ℓ = i.1 ∧ e k = Edit.K ∧ a ≤ partialOutLen k.1 e ∧ partialOutLen k.1 e < b)).card =
        (S_K.filter (fun k : Fin (m * ℓ) => k.1 / ℓ = i.1)).card := fun i => by
      congr 1; ext k; simp only [S_K, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, hk, _⟩; exact hk
      · intro hk
        exact ⟨⟨k.1 / ℓ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm m ℓ))⟩, hk, rfl⟩
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rw [Finset.mem_filter] at hk₁ hk₂
      exact hne (Fin.ext (hk₁.2.symm.trans hk₂.2))
  rw [hkept_sum]
  let imgK := S_K.image (fun k => partialOutLen k.1 e)
  let imgI1 := S_I1.image (fun k => partialOutLen k.1 e)
  let imgI2 := S_I2.image (fun k => partialOutLen k.1 e + 1)
  have hinj_pos : ∀ {k₁ k₂ : Fin (m * ℓ)}, e k₁ ≠ Edit.D → e k₂ ≠ Edit.D →
      partialOutLen k₁.1 e = partialOutLen k₂.1 e → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle := partialOutLen_add_editLen_le e hlt
      have hpos : 1 ≤ editLen (e k₁) := by cases hk : e k₁ <;> simp_all [editLen]
      omega
    · have hle := partialOutLen_add_editLen_le e hgt
      have hpos : 1 ≤ editLen (e k₂) := by cases hk : e k₂ <;> simp_all [editLen]
      omega
  have hcardK : imgK.card = S_K.card := Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq => by
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    exact hinj_pos (by simp [hk₁.2.1]) (by simp [hk₂.2.1]) heq
  have hcardI1 : imgI1.card = S_I1.card := Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq => by
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    exact hinj_pos (by simp [hk₁.2.1]) (by simp [hk₂.2.1]) heq
  have hcardI2 : imgI2.card = S_I2.card := Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq => by
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    exact hinj_pos (by simp [hk₁.2.1]) (by simp [hk₂.2.1]) (Nat.add_right_cancel heq)
  have hdisj_K_I1 : Disjoint imgK imgI1 := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_filter] at hk₁ hk₂
    have h := hinj_pos (by simp [hk₂.2.1]) (by simp [hk₁.2.1]) heq
    subst h; simp [hk₁.2.1] at hk₂
  have hdisj_K_I2 : Disjoint imgK imgI2 := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_filter] at hk₁ hk₂
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | hsame | hgt
    · have := partialOutLen_add_editLen_le e hlt
      have : editLen (e k₁) = 1 := by simp [hk₁.2.1, editLen]
      omega
    · have : k₁ = k₂ := Fin.ext hsame
      subst this; omega
    · have := partialOutLen_add_editLen_le e hgt
      have : editLen (e k₂) = 2 := by simp [hk₂.2.1, editLen]
      omega
  have hdisj_I1_I2 : Disjoint imgI1 imgI2 := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_filter] at hk₁ hk₂
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | hsame | hgt
    · have := partialOutLen_add_editLen_le e hlt
      have : editLen (e k₁) = 2 := by simp [hk₁.2.1, editLen]
      omega
    · have : k₁ = k₂ := Fin.ext hsame
      subst this; omega
    · have := partialOutLen_add_editLen_le e hgt
      have : editLen (e k₂) = 2 := by simp [hk₂.2.1, editLen]
      omega
  have hsub : imgI1 ∪ imgI2 ∪ imgK ⊆ Finset.Ico a b := by
    intro t ht
    simp only [imgI1, imgI2, imgK, S_I1, S_I2, S_K, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at ht ⊢
    rcases ht with (⟨k, ⟨_, h1, h2⟩, rfl⟩ | ⟨k, ⟨_, h1, h2⟩, rfl⟩) | ⟨k, ⟨_, h1, h2⟩, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  have hcard_union : (imgI1 ∪ imgI2 ∪ imgK).card = replInWin m ℓ a b e + S_K.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_K_I1.symm, hdisj_K_I2.symm⟩),
      Finset.card_union_of_disjoint hdisj_I1_I2, hcardI1, hcardI2, hcardK]
    rfl
  calc replInWin m ℓ a b e + S_K.card
      = (imgI1 ∪ imgI2 ∪ imgK).card := hcard_union.symm
    _ ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
    _ = b - a := Nat.card_Ico a b

/-! ### 2. Standalone Block-Repetition Moment Helpers (Kept Outside `Nat.ceil` Context) -/

/-- Joint distribution of `(Z, idsOut (repEnc m ℓ hℓ Z) E R)` for block-repetition code. -/
noncomputable def repEncQZY {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) : ProbDist ((Fin m → Bool) × OutType (m * ℓ)) :=
  ((ProbDist.uniform : ProbDist (Fin m → Bool)).prod
    ((editDist pd pi hpd hpi hp (m * ℓ)).prod (replDist (m * ℓ)))).map
    (fun t => (t.1, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2))

lemma repEncQZY_j_fair {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin m) (b : Bool) :
    ((repEncQZY hpd hpi hp m ℓ hℓ).map (fun p => (p.1 j, p.2))).fst.pmf b = 1 / 2 := by
  rw [probDist_fst_eq_map, map_comp_eq (P := repEncQZY hpd hpi hp m ℓ hℓ)]
  unfold repEncQZY
  rw [map_comp_eq]
  simp only [ProbDist.map, ProbDist.prod, Function.comp_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ z : Fin m → Bool,
      (∑ er : (Fin (m * ℓ) → Edit) × (Fin (m * ℓ) → Bool × Bool),
        if z j = b then (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z *
          ((editDist pd pi hpd hpi hp (m * ℓ)).pmf er.1 * (replDist (m * ℓ)).pmf er.2) else 0) =
      if z j = b then (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z else 0 := by
    intro z; split_ifs
    · rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ProbDist.sum_one, mul_one, ProbDist.sum_one, mul_one]
    · simp
  simp_rw [h1]
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hpmf : ∀ z : Fin m → Bool, (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf z = 1 / (2 : ℝ) ^ m := fun z => by
    dsimp only [ProbDist.uniform]; rw [hcard]
  simp_rw [hpmf]
  have hdec : ∀ z : Fin m → Bool,
      (if z j = b then (1 : ℝ) / (2 : ℝ) ^ m else 0) =
      if z ∈ Finset.univ.filter (fun z : Fin m → Bool => z j = b) then (1 : ℝ) / (2 : ℝ) ^ m else 0 := fun z => by
    simp
  have hsum_eq : (∑ z : Fin m → Bool, if z j = b then (1 : ℝ) / (2 : ℝ) ^ m else 0) =
      ((Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card : ℝ) * (1 / (2 : ℝ) ^ m) := by
    calc (∑ z : Fin m → Bool, if z j = b then (1 : ℝ) / (2 : ℝ) ^ m else 0)
        = ∑ z : Fin m → Bool, if z ∈ Finset.univ.filter (fun z : Fin m → Bool => z j = b)
            then (1 : ℝ) / (2 : ℝ) ^ m else 0 := Finset.sum_congr rfl fun z _ => hdec z
      _ = ∑ _z ∈ Finset.univ.filter (fun z : Fin m → Bool => z j = b), (1 : ℝ) / (2 : ℝ) ^ m := by
          rw [← Finset.sum_filter]; congr 1; ext z; simp
      _ = ((Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card : ℝ) * (1 / (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have htot : (Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card +
      (Finset.univ.filter (fun z : Fin m → Bool => z j = !b)).card = Fintype.card (Fin m → Bool) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases z j <;> cases b <;> simp
    · rw [Finset.disjoint_filter]; intro z _ h1 h2; rw [h1] at h2; cases b <;> simp at h2
  have heq : (Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card =
      (Finset.univ.filter (fun z : Fin m → Bool => z j = !b)).card := by
    refine Finset.card_bij (fun z _ => Function.update z j (!b)) ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨Finset.mem_univ _, by simp⟩
    · intro z₁ hz₁ z₂ hz₂ h; rw [Finset.mem_filter] at hz₁ hz₂; ext k
      by_cases hk : k = j
      · subst hk; rw [hz₁.2, hz₂.2]
      · have := congrFun h k; simpa [Function.update, hk] using this
    · intro z hz; rw [Finset.mem_filter] at hz
      refine ⟨Function.update z j b, ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp⟩
      · ext k; by_cases hk : k = j
        · subst hk; simp [hz.2]
        · simp [Function.update, hk]
  have hcount : ((Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card : ℝ) = (2 : ℝ) ^ m / 2 := by
    have hcast : (2 : ℝ) * ((Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card : ℝ) = (2 : ℝ) ^ m := by
      have : 2 * (Finset.univ.filter (fun z : Fin m → Bool => z j = b)).card = Fintype.card (Fin m → Bool) := by omega
      exact_mod_cast this.trans (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    linarith
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [hcount]; field_simp

lemma repEncQZY_j_cov_eq {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ) (j : Fin m) :
    ∑ p : Bool × OutType (m * ℓ), ((repEncQZY hpd hpi hp m ℓ hℓ).map (fun p => (p.1 j, p.2))).pmf p *
        (boolSign p.1 * winSignSum a b p.2) =
      ∑ e : Fin (m * ℓ) → Edit, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e * (keptInWin m ℓ a b e j : ℝ) := by
  unfold repEncQZY
  rw [map_comp_eq]
  simp only [ProbDist.map, ProbDist.prod, Function.comp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum_step : (∑ t : (Fin m → Bool) × (Fin (m * ℓ) → Edit) × (Fin (m * ℓ) → Bool × Bool),
      ∑ p : Bool × OutType (m * ℓ),
        (if (t.1 j, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2) = p then
          (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf t.1 *
            ((editDist pd pi hpd hpi hp (m * ℓ)).pmf t.2.1 * (replDist (m * ℓ)).pmf t.2.2) else 0) *
          (boolSign p.1 * winSignSum a b p.2)) =
      ∑ t : (Fin m → Bool) × (Fin (m * ℓ) → Edit) × (Fin (m * ℓ) → Bool × Bool),
        (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf t.1 *
          ((editDist pd pi hpd hpi hp (m * ℓ)).pmf t.2.1 * (replDist (m * ℓ)).pmf t.2.2) *
          (boolSign (t.1 j) * winSignSum a b (idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2)) :=
    Finset.sum_congr rfl fun t _ => by
      rw [Finset.sum_eq_single (t.1 j, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2)]
      · simp
      · intro p _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => by
    by_cases h : (t.1 j, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2) = p <;> simp [h]).trans (hsum_step.trans ?_)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← cond_cross_moment m ℓ hℓ a b e j]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring

lemma repEncQZY_j_var_eq {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ) (j : Fin m) :
    ∑ p : Bool × OutType (m * ℓ), ((repEncQZY hpd hpi hp m ℓ hℓ).map (fun p => (p.1 j, p.2))).pmf p *
        (winSignSum a b p.2) ^ 2 =
      ∑ e : Fin (m * ℓ) → Edit, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
        ((replInWin m ℓ a b e : ℝ) + ∑ i : Fin m, ((keptInWin m ℓ a b e i : ℝ)) ^ 2) := by
  unfold repEncQZY
  rw [map_comp_eq]
  simp only [ProbDist.map, ProbDist.prod, Function.comp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum_step : (∑ t : (Fin m → Bool) × (Fin (m * ℓ) → Edit) × (Fin (m * ℓ) → Bool × Bool),
      ∑ p : Bool × OutType (m * ℓ),
        (if (t.1 j, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2) = p then
          (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf t.1 *
            ((editDist pd pi hpd hpi hp (m * ℓ)).pmf t.2.1 * (replDist (m * ℓ)).pmf t.2.2) else 0) *
          (winSignSum a b p.2) ^ 2) =
      ∑ t : (Fin m → Bool) × (Fin (m * ℓ) → Edit) × (Fin (m * ℓ) → Bool × Bool),
        (ProbDist.uniform : ProbDist (Fin m → Bool)).pmf t.1 *
          ((editDist pd pi hpd hpi hp (m * ℓ)).pmf t.2.1 * (replDist (m * ℓ)).pmf t.2.2) *
          (winSignSum a b (idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2)) ^ 2 :=
    Finset.sum_congr rfl fun t _ => by
      rw [Finset.sum_eq_single (t.1 j, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2)]
      · simp
      · intro p _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => by
    by_cases h : (t.1 j, idsOut (repEnc m ℓ hℓ t.1) t.2.1 t.2.2) = p <;> simp [h]).trans (hsum_step.trans ?_)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← cond_second_moment m ℓ hℓ a b e]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring

/-- Pushforward expectation identity for `ProbDist.map`. -/
lemma probDist_map_expect {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : ProbDist α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, (P.map f).pmf b * g b = ∑ a : α, P.pmf a * g (f a) := by
  simp only [ProbDist.map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; rw [if_neg (Ne.symm hne), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact mean of `lengthDist`: `E[L_n] = (1 - pd + pi) * n`. -/
lemma lengthDist_mean {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1) (n : ℕ) :
    ∑ k : Fin (2 * n + 1), (lengthDist pd pi hpd hpi hp n).pmf k * (k.1 : ℝ) =
      (1 - pd + pi) * (n : ℝ) := by
  unfold lengthDist
  rw [probDist_map_expect]
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      ∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e * (editLen (e i) : ℝ) = 1 - pd + pi := by
    intro i
    have h := iidDist_sum_coord (editDist1 pd pi hpd hpi hp) (fun a : Edit => (editLen a : ℝ)) i
    change (∑ e : Fin n → Edit, (iidDist (editDist1 pd pi hpd hpi hp) n).pmf e * (editLen (e i) : ℝ)) = _
    rw [h]
    have huniv : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
    rw [huniv]; simp [editDist1, editProb1, editLen]; ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### 3. Binomial Moments for Block Keep Counts under `editDist` -/

/-- Expected count of `Edit.K` in an index subset `S : Finset (Fin n)` under `editDist` is `|S| * q`. -/
lemma editDist_avg_keepCount {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {n : ℕ} (S : Finset (Fin n)) :
    ∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e *
      ((S.filter (fun k => e k = Edit.K)).card : ℝ) = (S.card : ℝ) * (1 - pd - pi) := by
  have hcard_eq : ∀ e : Fin n → Edit,
      ((S.filter (fun k => e k = Edit.K)).card : ℝ) =
        ∑ k ∈ S, (if e k = Edit.K then (1 : ℝ) else 0) := fun e => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ S,
      (∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e * (if e k = Edit.K then (1 : ℝ) else 0)) =
        1 - pd - pi := by
    intro k _
    have h := iidDist_sum_coord (editDist1 pd pi hpd hpi hp) (fun a : Edit => if a = Edit.K then (1 : ℝ) else 0) k
    change (∑ e : Fin n → Edit, (iidDist (editDist1 pd pi hpd hpi hp) n).pmf e *
      (if e k = Edit.K then (1 : ℝ) else 0)) = _
    rw [h]
    have huniv : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
    rw [huniv]; simp [editDist1, editProb1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- Second moment of `Edit.K` count in `S : Finset (Fin n)` under `editDist` is
`≤ |S| * q + (|S| * q)^2`. -/
lemma editDist_avg_keepCount_sq_le {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {n : ℕ} (S : Finset (Fin n)) :
    ∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e *
      ((S.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 ≤
      (S.card : ℝ) * (1 - pd - pi) + ((S.card : ℝ) * (1 - pd - pi)) ^ 2 := by
  let ind : Edit → ℝ := fun a => if a = Edit.K then 1 else 0
  have h1 : ∀ k : Fin n,
      ∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e * ind (e k) = 1 - pd - pi := by
    intro k
    have h := iidDist_sum_coord (editDist1 pd pi hpd hpi hp) ind k
    change (∑ e : Fin n → Edit, (iidDist (editDist1 pd pi hpd hpi hp) n).pmf e * ind (e k)) = _
    rw [h]
    have huniv : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
    rw [huniv]; simp [editDist1, editProb1, ind]
  have hsq : ∀ e : Fin n → Edit,
      ((S.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 =
        ∑ k ∈ S, ∑ k' ∈ S, ind (e k) * ind (e k') := fun e => by
    have hcard_eq : ((S.filter (fun k => e k = Edit.K)).card : ℝ) = ∑ k ∈ S, ind (e k) := by
      dsimp only [ind]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ S,
      (∑ e : Fin n → Edit, ∑ k' ∈ S, (editDist pd pi hpd hpi hp n).pmf e * (ind (e k) * ind (e k'))) ≤
        (1 - pd - pi) + (S.card : ℝ) * (1 - pd - pi) ^ 2 := by
    intro k hk
    rw [Finset.sum_comm]
    have hpair : ∀ k' ∈ S,
        (∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e * (ind (e k) * ind (e k'))) =
          if k = k' then 1 - pd - pi else (1 - pd - pi) ^ 2 := by
      intro k' _
      by_cases hkk : k = k'
      · subst hkk; rw [if_pos rfl]
        have hind2 : ∀ a : Edit, ind a * ind a = ind a := fun a => by dsimp only [ind]; split_ifs <;> norm_num
        simp_rw [hind2]; exact h1 k
      · rw [if_neg hkk]
        have h2 := iidDist_sum_two_coords (editDist1 pd pi hpd hpi hp) ind ind hkk
        change (∑ e : Fin n → Edit, (iidDist (editDist1 pd pi hpd hpi hp) n).pmf e * (ind (e k) * ind (e k'))) = _
        rw [h2]
        have h1e : ∑ a : Edit, (editDist1 pd pi hpd hpi hp).pmf a * ind a = 1 - pd - pi := by
          have huniv : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
          rw [huniv]; simp [editDist1, editProb1, ind]
        rw [h1e, sq]
    rw [Finset.sum_congr rfl hpair]
    have hsplit : (∑ k' ∈ S, if k = k' then 1 - pd - pi else (1 - pd - pi) ^ 2) ≤
        (1 - pd - pi) + ∑ _k' ∈ S, (1 - pd - pi) ^ 2 := by
      have hsub : (∑ k' ∈ S, if k = k' then 1 - pd - pi else (1 - pd - pi) ^ 2) =
          (1 - pd - pi) + ∑ k' ∈ S.erase k, (1 - pd - pi) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ hk, if_pos rfl]
        congr 1; refine Finset.sum_congr rfl fun k' hk' => ?_
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hk').1)]
      rw [hsub]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k S)
        (fun _ _ _ => sq_nonneg (1 - pd - pi))]
    simpa only [Finset.sum_const, nsmul_eq_mul] using hsplit
  calc ∑ k ∈ S, ∑ e : Fin n → Edit, ∑ k' ∈ S, (editDist pd pi hpd hpi hp n).pmf e * (ind (e k) * ind (e k'))
      ≤ ∑ _k ∈ S, ((1 - pd - pi) + (S.card : ℝ) * (1 - pd - pi) ^ 2) := Finset.sum_le_sum hinner
    _ = (S.card : ℝ) * (1 - pd - pi) + ((S.card : ℝ) * (1 - pd - pi)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### 4. Elementary Real Bounds for the Asymptotic Parameter Regime -/

/-- Polynomial upper bound on `exp(-x)` for `x > 0`: `exp(-x) ≤ (20! : ℝ) / x^20`. -/
lemma exp_neg_le_fact20_div {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (Nat.factorial 20 : ℝ) / x ^ 20 := by
  have h1 : x ^ 20 / (Nat.factorial 20 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (le_of_lt hx) 20
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx 20)]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hfact : (0 : ℝ) < (Nat.factorial 20 : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hpos]
  have h2 := mul_le_mul_of_nonneg_right h1 hfact.le
  have hne : (Nat.factorial 20 : ℝ) ≠ 0 := ne_of_gt hfact
  have h3 : x ^ 20 / (Nat.factorial 20 : ℝ) * (Nat.factorial 20 : ℝ) = x ^ 20 := by field_simp
  rw [h3] at h2
  exact h2

/-- Elementary bound `Real.log x ≤ 4 * x ^ (1/4)` for all `x > 0`. -/
lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 4))
  rw [Real.log_rpow hx] at h1
  linarith

/-! ### 5. Per-Block Mutual Information Lower Bound (Parameterized by Plain `m ℓ r : ℕ`) -/

set_option maxHeartbeats 1600000 in
/-- Standalone per-block mutual information lower bound for plain `m ℓ r : ℕ` (avoids unfolding `Nat.ceil`). -/
lemma repEnc_block_mi_lower {ρ u δ C_tail : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hδ_pos : 0 < δ) (hδ_le_64 : δ ≤ 1 / 64) (hu_eq_δ8 : u = δ ^ 8)
    (hC_tail_pos : 0 < C_tail) (hsmall_tail : Real.sqrt (6 * C_tail) * δ ≤ 1 / 10)
    (m ℓ r : ℕ) (hℓ_pos : 1 ≤ ℓ) (h4r_le_ℓ : 4 * r ≤ ℓ)
    (hr_ge : 2 * δ * (ℓ : ℝ) ≤ (r : ℝ)) (hr_le : (r : ℝ) ≤ 3 * δ * (ℓ : ℝ))
    (hqℓ_ge : 1 / δ ^ 6 ≤ (ρ * u) * (ℓ : ℝ)) (hqℓ_le : (ρ * u) * (ℓ : ℝ) ≤ 2 / δ ^ 6)
    (hμℓ_ge : 1 / δ ^ 14 ≤ (ρ * (2 - u)) * (ℓ : ℝ)) (hμℓ_le : (ρ * (2 - u)) * (ℓ : ℝ) ≤ 4 / δ ^ 14)
    (hD_ge4 : 4 ≤ δ * (ρ * (2 - u)) * (ℓ : ℝ))
    (hchernoff : ∀ t : ℕ, t ≤ m * ℓ →
      (∑ e ∈ Finset.univ.filter (fun e : Fin (m * ℓ) → Edit =>
        δ * (ρ * (2 - u)) * (ℓ : ℝ) < |(partialOutLen t e : ℝ) - (ρ * (2 - u)) * (t : ℝ)|),
        (editDist (1 - ρ) (ρ * (1 - u)) (by linarith) (by nlinarith) (by nlinarith) (m * ℓ)).pmf e) ≤
        (C_tail / 4) * δ ^ 40)
    (j : Fin m) :
    let pd : ℝ := 1 - ρ
    let pi : ℝ := ρ * (1 - u)
    let q : ℝ := ρ * u
    let μ : ℝ := ρ * (2 - u)
    (q ^ 2 * (ℓ : ℝ) / (2 * μ * Real.log 2)) * (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) /
      (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) ≤
    mutualInfo ((repEncQZY (pd := pd) (pi := pi) (by linarith) (by nlinarith) (by nlinarith) m ℓ hℓ_pos).map
      (fun p => (p.1 j, p.2))) := by
  intro pd pi q μ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpd : 0 ≤ pd := by dsimp only [pd]; linarith
  have hpi : 0 ≤ pi := by dsimp only [pi]; nlinarith
  have hp : pd + pi ≤ 1 := by dsimp only [pd, pi]; nlinarith
  have hq_eq : 1 - pd - pi = q := by dsimp only [pd, pi, q]; ring
  have hq_pos : 0 < q := mul_pos hρ0 hu0
  have hμ_ge : ρ ≤ μ := by dsimp only [μ]; nlinarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le hρ0 hμ_ge
  set D : ℝ := δ * μ * (ℓ : ℝ)
  have hsucc : (j.1 + 1) * ℓ = j.1 * ℓ + ℓ := Nat.succ_mul j.1 ℓ
  let t1 : ℕ := j.1 * ℓ
  let t2 : ℕ := j.1 * ℓ + 2 * r
  let t3 : ℕ := j.1 * ℓ + ℓ - 2 * r
  let t4 : ℕ := (j.1 + 1) * ℓ
  have ht1_le : t1 ≤ m * ℓ := Nat.mul_le_mul_right ℓ (le_of_lt j.isLt)
  have ht4_le : t4 ≤ m * ℓ := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt j.isLt)
  have ht2_le : t2 ≤ m * ℓ := by dsimp only [t2]; omega
  have ht3_le : t3 ≤ m * ℓ := by dsimp only [t3]; omega
  let aj : ℕ := Nat.floor (μ * ((j.1 * ℓ + r : ℕ) : ℝ))
  let bj : ℕ := Nat.floor (μ * ((j.1 * ℓ + ℓ - r : ℕ) : ℝ))
  have haj_le : (aj : ℝ) ≤ μ * ((j.1 * ℓ + r : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have haj_gt : μ * ((j.1 * ℓ + r : ℕ) : ℝ) - 1 < (aj : ℝ) := by
    have := Nat.lt_floor_add_one (μ * ((j.1 * ℓ + r : ℕ) : ℝ)); linarith
  have hbj_le : (bj : ℝ) ≤ μ * ((j.1 * ℓ + ℓ - r : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hbj_gt : μ * ((j.1 * ℓ + ℓ - r : ℕ) : ℝ) - 1 < (bj : ℝ) := by
    have := Nat.lt_floor_add_one (μ * ((j.1 * ℓ + ℓ - r : ℕ) : ℝ)); linarith
  have hba_le : ((bj - aj : ℕ) : ℝ) ≤ μ * (ℓ : ℝ) + 1 := by
    by_cases hab : aj ≤ bj
    · rw [Nat.cast_sub hab]
      have hsub : ((j.1 * ℓ + ℓ - r : ℕ) : ℝ) - ((j.1 * ℓ + r : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
        have h1 : j.1 * ℓ + ℓ - r ≤ j.1 * ℓ + ℓ := Nat.sub_le _ _
        have h2 : ((j.1 * ℓ + ℓ - r : ℕ) : ℝ) ≤ (j.1 : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) := by exact_mod_cast h1
        have h3 : (j.1 : ℝ) * (ℓ : ℝ) ≤ ((j.1 * ℓ + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right (j.1 * ℓ) r
        linarith
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hab), Nat.cast_zero]; positivity
  let bad : (Fin (m * ℓ) → Edit) → Prop := fun e =>
    D < |(partialOutLen t1 e : ℝ) - μ * (t1 : ℝ)| ∨
    D < |(partialOutLen t2 e : ℝ) - μ * (t2 : ℝ)| ∨
    D < |(partialOutLen t3 e : ℝ) - μ * (t3 : ℝ)| ∨
    D < |(partialOutLen t4 e : ℝ) - μ * (t4 : ℝ)|
  have hPr_bad : ∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e ≤ C_tail * δ ^ 40 := by
    have hpt : ∀ e : Fin (m * ℓ) → Edit,
        (if bad e then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) ≤
        (if D < |(partialOutLen t1 e : ℝ) - μ * (t1 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) +
        (if D < |(partialOutLen t2 e : ℝ) - μ * (t2 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) +
        (if D < |(partialOutLen t3 e : ℝ) - μ * (t3 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) +
        (if D < |(partialOutLen t4 e : ℝ) - μ * (t4 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) := by
      intro e; have hnn := (editDist pd pi hpd hpi hp (m * ℓ)).nonneg e
      dsimp only [bad]
      by_cases h1 : D < |(partialOutLen t1 e : ℝ) - μ * (t1 : ℝ)| <;>
      by_cases h2 : D < |(partialOutLen t2 e : ℝ) - μ * (t2 : ℝ)| <;>
      by_cases h3 : D < |(partialOutLen t3 e : ℝ) - μ * (t3 : ℝ)| <;>
      by_cases h4 : D < |(partialOutLen t4 e : ℝ) - μ * (t4 : ℝ)| <;>
      simp [h1, h2, h3, h4] <;> linarith
    calc ∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e
        = ∑ e : Fin (m * ℓ) → Edit, if bad e then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0 := Finset.sum_filter _ _
      _ ≤ ∑ e : Fin (m * ℓ) → Edit,
            ((if D < |(partialOutLen t1 e : ℝ) - μ * (t1 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) +
             (if D < |(partialOutLen t2 e : ℝ) - μ * (t2 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) +
             (if D < |(partialOutLen t3 e : ℝ) - μ * (t3 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0) +
             (if D < |(partialOutLen t4 e : ℝ) - μ * (t4 : ℝ)| then (editDist pd pi hpd hpi hp (m * ℓ)).pmf e else 0)) :=
          Finset.sum_le_sum fun e _ => hpt e
      _ = (∑ e ∈ Finset.univ.filter (fun e => D < |(partialOutLen t1 e : ℝ) - μ * (t1 : ℝ)|), (editDist pd pi hpd hpi hp (m * ℓ)).pmf e) +
          (∑ e ∈ Finset.univ.filter (fun e => D < |(partialOutLen t2 e : ℝ) - μ * (t2 : ℝ)|), (editDist pd pi hpd hpi hp (m * ℓ)).pmf e) +
          (∑ e ∈ Finset.univ.filter (fun e => D < |(partialOutLen t3 e : ℝ) - μ * (t3 : ℝ)|), (editDist pd pi hpd hpi hp (m * ℓ)).pmf e) +
          (∑ e ∈ Finset.univ.filter (fun e => D < |(partialOutLen t4 e : ℝ) - μ * (t4 : ℝ)|), (editDist pd pi hpd hpi hp (m * ℓ)).pmf e) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_filter]
      _ ≤ (C_tail / 4) * δ ^ 40 + (C_tail / 4) * δ ^ 40 + (C_tail / 4) * δ ^ 40 + (C_tail / 4) * δ ^ 40 := by
          linarith [hchernoff t1 ht1_le, hchernoff t2 ht2_le, hchernoff t3 ht3_le, hchernoff t4 ht4_le]
      _ = C_tail * δ ^ 40 := by ring
  let S_core : Finset (Fin (m * ℓ)) := Finset.univ.filter (fun k : Fin (m * ℓ) => t2 ≤ k.1 ∧ k.1 < t3)
  let S_full : Finset (Fin (m * ℓ)) := Finset.univ.filter (fun k : Fin (m * ℓ) => t1 ≤ k.1 ∧ k.1 < t4)
  have hcore_card : S_core.card = ℓ - 4 * r := by
    have hbij : S_core.card = (Finset.Ico t2 t3).card :=
      Finset.card_bij (fun k _ => k.1)
        (fun k hk => by rw [Finset.mem_filter] at hk; exact Finset.mem_Ico.mpr hk.2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun s hs => ⟨⟨s, lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 ht3_le⟩,
          by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_Ico.mp hs⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; dsimp only [t2, t3]; omega
  have hfull_card : S_full.card = ℓ := by
    have hbij : S_full.card = (Finset.Ico t1 t4).card :=
      Finset.card_bij (fun k _ => k.1)
        (fun k hk => by rw [Finset.mem_filter] at hk; exact Finset.mem_Ico.mpr hk.2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun s hs => ⟨⟨s, lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 ht4_le⟩,
          by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_Ico.mp hs⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; dsimp only [t1, t4]; omega
  have hgood_core : ∀ e : Fin (m * ℓ) → Edit, ¬ bad e →
      (S_core.filter (fun k => e k = Edit.K)).card ≤ keptInWin m ℓ aj bj e j := by
    intro e hgood; dsimp only [bad] at hgood; push_neg at hgood
    rcases hgood with ⟨_, h2, h3, _⟩
    have h2l := (abs_le.mp h2).1
    have h3r := (abs_le.mp h3).2
    unfold keptInWin
    refine Finset.card_le_card fun k hk => ?_
    simp only [S_core, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨⟨hk2, hk3⟩, hek⟩
    have hdiv : k.1 / ℓ = j.1 := by
      have hlo : j.1 * ℓ ≤ k.1 := by dsimp only [t2] at hk2; omega
      have hhi : k.1 < (j.1 + 1) * ℓ := by dsimp only [t3] at hk3; omega
      have h1 : j.1 ≤ k.1 / ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
      have h2' : k.1 / ℓ < j.1 + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
      omega
    have hlo_out : aj ≤ partialOutLen k.1 e := by
      have hmono : (partialOutLen t2 e : ℝ) ≤ (partialOutLen k.1 e : ℝ) :=
        Nat.cast_le.mpr (partialOutLen_mono e hk2)
      have ht2_eq : (t2 : ℝ) = ((j.1 * ℓ + r : ℕ) : ℝ) + (r : ℝ) := by dsimp only [t2]; push_cast; ring
      have hμr : 2 * D ≤ μ * (r : ℝ) := by dsimp only [D]; nlinarith
      have hge : (aj : ℝ) ≤ (partialOutLen k.1 e : ℝ) := by rw [ht2_eq] at h2l; linarith
      exact_mod_cast hge
    have hhi_out : partialOutLen k.1 e < bj := by
      have hmono : (partialOutLen k.1 e : ℝ) ≤ (partialOutLen t3 e : ℝ) :=
        Nat.cast_le.mpr (partialOutLen_mono e (le_of_lt hk3))
      have ht3_eq : ((j.1 * ℓ + ℓ - r : ℕ) : ℝ) = (t3 : ℝ) + (r : ℝ) := by
        have : j.1 * ℓ + ℓ - r = t3 + r := by dsimp only [t3]; omega
        exact_mod_cast this
      have hμr : 2 * D ≤ μ * (r : ℝ) := by dsimp only [D]; nlinarith
      have hlt : (partialOutLen k.1 e : ℝ) < (bj : ℝ) := by rw [ht3_eq] at hbj_gt; linarith
      exact_mod_cast hlt
    exact ⟨hdiv, hek, hlo_out, hhi_out⟩
  have hgood_other : ∀ e : Fin (m * ℓ) → Edit, ¬ bad e → ∀ i : Fin m, i ≠ j →
      keptInWin m ℓ aj bj e i = 0 := by
    intro e hgood i hij; dsimp only [bad] at hgood; push_neg at hgood
    rcases hgood with ⟨h1, _, _, h4⟩
    have h1r := (abs_le.mp h1).2
    have h4l := (abs_le.mp h4).1
    unfold keptInWin
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ ⟨hdiv, _, hlo, hhi⟩
    have hμr : 2 * D ≤ μ * (r : ℝ) := by dsimp only [D]; nlinarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hk_le : k.1 ≤ t1 := by
        have : k.1 < (i.1 + 1) * ℓ := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
        have : (i.1 + 1) * ℓ ≤ j.1 * ℓ := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt hlt)
        dsimp only [t1]; omega
      have hmono : (partialOutLen k.1 e : ℝ) ≤ (partialOutLen t1 e : ℝ) :=
        Nat.cast_le.mpr (partialOutLen_mono e hk_le)
      have ht1_eq : ((j.1 * ℓ + r : ℕ) : ℝ) = (t1 : ℝ) + (r : ℝ) := by dsimp only [t1]; push_cast; ring
      have hcontra : (partialOutLen k.1 e : ℝ) < (aj : ℝ) := by rw [ht1_eq] at haj_gt; linarith
      exact absurd (Nat.cast_le (α := ℝ).mpr hlo) (not_le.mpr hcontra)
    · have hk_ge : t4 ≤ k.1 := by
        have : i.1 * ℓ ≤ k.1 := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
        have : (j.1 + 1) * ℓ ≤ i.1 * ℓ := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt hgt)
        dsimp only [t4]; omega
      have hmono : (partialOutLen t4 e : ℝ) ≤ (partialOutLen k.1 e : ℝ) :=
        Nat.cast_le.mpr (partialOutLen_mono e hk_ge)
      have ht4_eq : (t4 : ℝ) = ((j.1 * ℓ + ℓ - r : ℕ) : ℝ) + (r : ℝ) := by
        have : t4 = j.1 * ℓ + ℓ - r + r := by dsimp only [t4]; omega
        exact_mod_cast this
      have hcontra : (bj : ℝ) ≤ (partialOutLen k.1 e : ℝ) := by rw [ht4_eq] at h4l; linarith
      exact absurd (Nat.cast_lt (α := ℝ).mpr hhi) (not_lt.mpr hcontra)
  have hkept_le_full : ∀ e : Fin (m * ℓ) → Edit,
      keptInWin m ℓ aj bj e j ≤ (S_full.filter (fun k => e k = Edit.K)).card := by
    intro e; unfold keptInWin
    refine Finset.card_le_card fun k hk => ?_
    simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hlo : j.1 * ℓ ≤ k.1 := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    have hhi : k.1 < (j.1 + 1) * ℓ := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
    exact ⟨⟨hlo, hhi⟩, hk.2.1⟩
  let Q_j : ProbDist (Bool × OutType (m * ℓ)) :=
    (repEncQZY hpd hpi hp m ℓ hℓ_pos).map (fun p => (p.1 j, p.2))
  have hQ_j_fair : ∀ b : Bool, Q_j.fst.pmf b = 1 / 2 := repEncQZY_j_fair hpd hpi hp m ℓ hℓ_pos j
  have hcov_eq := repEncQZY_j_cov_eq hpd hpi hp m ℓ hℓ_pos aj bj j
  have hvar_eq := repEncQZY_j_var_eq hpd hpi hp m ℓ hℓ_pos aj bj j
  have hEK_sq_le : ∑ e : Fin (m * ℓ) → Edit, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
      ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 ≤ 6 / δ ^ 12 := by
    have h1 := editDist_avg_keepCount_sq_le hpd hpi hp S_full
    rw [hfull_card, hq_eq] at h1
    have h2 : q * (ℓ : ℝ) ≤ 2 / δ ^ 12 := by
      have hδ6 : δ ^ 6 ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) (by linarith)
      have hdiv : 2 / δ ^ 6 ≤ 2 / δ ^ 12 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : δ ^ 12 = δ ^ 6 * δ ^ 6 := by ring
        nlinarith [pow_nonneg (le_of_lt hδ_pos) 6]
      linarith
    have h3 : (q * (ℓ : ℝ)) ^ 2 ≤ 4 / δ ^ 12 := by
      have := pow_le_pow_left₀ (by positivity) hqℓ_le 2
      have hrew : (2 / δ ^ 6) ^ 2 = 4 / δ ^ 12 := by ring
      linarith
    have h6 : 2 / δ ^ 12 + 4 / δ ^ 12 = 6 / δ ^ 12 := by ring
    linarith [show (ℓ : ℝ) * q + ((ℓ : ℝ) * q) ^ 2 = q * (ℓ : ℝ) + (q * (ℓ : ℝ)) ^ 2 by ring]
  have hcov_ge : q * (ℓ : ℝ) * (1 - 12 * δ - Real.sqrt (6 * C_tail) * δ ^ 18) ≤
      ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (boolSign p.1 * winSignSum aj bj p.2) := by
    change _ ≤ ∑ p : Bool × OutType (m * ℓ),
      ((repEncQZY hpd hpi hp m ℓ hℓ_pos).map (fun p => (p.1 j, p.2))).pmf p * (boolSign p.1 * winSignSum aj bj p.2)
    rw [hcov_eq]
    have hpt : ∀ e : Fin (m * ℓ) → Edit,
        ((S_core.filter (fun k => e k = Edit.K)).card : ℝ) -
          (if bad e then ((S_core.filter (fun k => e k = Edit.K)).card : ℝ) else 0) ≤
        (keptInWin m ℓ aj bj e j : ℝ) := by
      intro e; by_cases hb : bad e
      · simp [hb]
      · rw [if_neg hb, sub_zero]; exact Nat.cast_le.mpr (hgood_core e hb)
    have hsum_ge : (∑ e : Fin (m * ℓ) → Edit, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_core.filter (fun k => e k = Edit.K)).card : ℝ)) -
        (∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_core.filter (fun k => e k = Edit.K)).card : ℝ)) ≤
        ∑ e : Fin (m * ℓ) → Edit, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e * (keptInWin m ℓ aj bj e j : ℝ) := by
      have h1 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt e) ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e)
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, ← Finset.sum_filter] at h1
      exact h1
    have hmain : q * (ℓ : ℝ) * (1 - 12 * δ) ≤
        ∑ e : Fin (m * ℓ) → Edit, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_core.filter (fun k => e k = Edit.K)).card : ℝ) := by
      rw [editDist_avg_keepCount, hcore_card, hq_eq, Nat.cast_sub h4r_le_ℓ, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith
    have hloss : ∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_core.filter (fun k => e k = Edit.K)).card : ℝ) ≤
        q * (ℓ : ℝ) * (Real.sqrt (6 * C_tail) * δ ^ 18) := by
      have hcore_le_full : ∀ e : Fin (m * ℓ) → Edit,
          ((S_core.filter (fun k => e k = Edit.K)).card : ℝ) ≤
          ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) := fun e => by
        exact_mod_cast Finset.card_le_card fun k hk => by
          simp only [S_core, S_full, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨⟨by dsimp only [t1, t2] at hk ⊢; omega, by dsimp only [t3, t4] at hk ⊢; omega⟩, hk.2⟩
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter bad)
        (fun e => Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e) * ((S_full.filter (fun k => e k = Edit.K)).card : ℝ))
        (fun e => Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e))
      have hcs_lhs : (∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_full.filter (fun k => e k = Edit.K)).card : ℝ)) ^ 2 ≤
          (∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
            ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2) *
          (∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e) := by
        have hl : ∀ e, (Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e) *
            ((S_full.filter (fun k => e k = Edit.K)).card : ℝ)) *
            Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e) =
            (editDist pd pi hpd hpi hp (m * ℓ)).pmf e * ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) := fun e => by
          calc _ = (Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e) *
                Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e)) *
                ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) := by ring
            _ = _ := by rw [Real.mul_self_sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e)]
        have hr1 : ∀ e, (Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e) *
            ((S_full.filter (fun k => e k = Edit.K)).card : ℝ)) ^ 2 =
            (editDist pd pi hpd hpi hp (m * ℓ)).pmf e * ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 := fun e => by
          rw [mul_pow, Real.sq_sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e)]
        have hr2 : ∀ e, (Real.sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).pmf e)) ^ 2 =
            (editDist pd pi hpd hpi hp (m * ℓ)).pmf e := fun e => Real.sq_sqrt ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e)
        simpa only [hl, hr1, hr2] using hcs
      have hsq_le : (∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_full.filter (fun k => e k = Edit.K)).card : ℝ)) ^ 2 ≤ (6 * C_tail) * δ ^ 28 := by
        have hsub_ek : ∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
            ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 ≤ 6 / δ ^ 12 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun e _ _ => mul_nonneg ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e) (sq_nonneg _))) hEK_sq_le
        have hmul := mul_le_mul hsub_ek hPr_bad
          (Finset.sum_nonneg fun e _ => (editDist pd pi hpd hpi hp (m * ℓ)).nonneg e) (by positivity)
        have hrew : (6 / δ ^ 12) * (C_tail * δ ^ 40) = (6 * C_tail) * δ ^ 28 := by
          have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
        linarith
      have hsqrt_le : ∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ≤ Real.sqrt (6 * C_tail) * δ ^ 14 := by
        have hnn : 0 ≤ ∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
            ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) :=
          Finset.sum_nonneg fun e _ => mul_nonneg ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e) (Nat.cast_nonneg _)
        have h1 := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_sq hnn, Real.sqrt_mul (by positivity),
          show δ ^ 28 = (δ ^ 14) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
        exact h1
      have hstep1 : ∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
          ((S_core.filter (fun k => e k = Edit.K)).card : ℝ) ≤ Real.sqrt (6 * C_tail) * δ ^ 14 :=
        le_trans (Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (hcore_le_full e) ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e)) hsqrt_le
      have hstep2 : δ ^ 14 ≤ q * (ℓ : ℝ) * δ ^ 18 := by
        have h1 : (1 / δ ^ 6) * δ ^ 18 = δ ^ 12 := by
          have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
        have h2 : δ ^ 14 ≤ δ ^ 12 := by
          have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) (by linarith)
          have hrew : δ ^ 14 = δ ^ 12 * δ ^ 2 := by ring
          have hm := mul_le_mul_of_nonneg_left hδ2 (pow_nonneg (le_of_lt hδ_pos) 12)
          linarith only [hrew, hm]
        have h3 : (1 / δ ^ 6) * δ ^ 18 ≤ q * (ℓ : ℝ) * δ ^ 18 :=
          mul_le_mul_of_nonneg_right hqℓ_ge (pow_nonneg (le_of_lt hδ_pos) 18)
        linarith only [h1, h2, h3]
      have hstep3 : Real.sqrt (6 * C_tail) * δ ^ 14 ≤ q * (ℓ : ℝ) * (Real.sqrt (6 * C_tail) * δ ^ 18) := by
        have hm := mul_le_mul_of_nonneg_left hstep2 (Real.sqrt_nonneg (6 * C_tail))
        have hrew : Real.sqrt (6 * C_tail) * (q * (ℓ : ℝ) * δ ^ 18) =
            q * (ℓ : ℝ) * (Real.sqrt (6 * C_tail) * δ ^ 18) := by ring
        linarith only [hm, hrew]
      exact le_trans hstep1 hstep3
    linarith
  have hvar_le : ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2 ≤
      μ * (ℓ : ℝ) * (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) := by
    change ∑ p : Bool × OutType (m * ℓ),
      ((repEncQZY hpd hpi hp m ℓ hℓ_pos).map (fun p => (p.1 j, p.2))).pmf p * (winSignSum aj bj p.2) ^ 2 ≤ _
    rw [hvar_eq]
    have hpt : ∀ e : Fin (m * ℓ) → Edit,
        (replInWin m ℓ aj bj e : ℝ) + ∑ i : Fin m, ((keptInWin m ℓ aj bj e i : ℝ)) ^ 2 ≤
          (μ * (ℓ : ℝ) + 1) + ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 +
          (if bad e then (μ * (ℓ : ℝ) + 1) ^ 2 else 0) := by
      intro e
      have htot := replInWin_add_sum_keptInWin_le m ℓ hℓ_pos aj bj e
      have hrepl_le : (replInWin m ℓ aj bj e : ℝ) ≤ μ * (ℓ : ℝ) + 1 :=
        le_trans (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ _) htot)) hba_le
      by_cases hb : bad e
      · rw [if_pos hb]
        have hsum_kept_le : (∑ i : Fin m, (keptInWin m ℓ aj bj e i : ℝ)) ≤ μ * (ℓ : ℝ) + 1 := by
          have h1 : (∑ i : Fin m, keptInWin m ℓ aj bj e i) ≤ bj - aj := le_trans (Nat.le_add_left _ _) htot
          have h2 : (∑ i : Fin m, (keptInWin m ℓ aj bj e i : ℝ)) = ((∑ i : Fin m, keptInWin m ℓ aj bj e i : ℕ) : ℝ) := by
            push_cast; rfl
          rw [h2]; exact le_trans (Nat.cast_le.mpr h1) hba_le
        have hsq_le_sum_sq : ∑ i : Fin m, ((keptInWin m ℓ aj bj e i : ℝ)) ^ 2 ≤
            (∑ i : Fin m, (keptInWin m ℓ aj bj e i : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : (keptInWin m ℓ aj bj e i : ℝ) ≤ ∑ i' : Fin m, (keptInWin m ℓ aj bj e i' : ℝ) :=
            Finset.single_le_sum (fun i' _ => Nat.cast_nonneg _) (Finset.mem_univ i)
          nlinarith [Nat.cast_nonneg (α := ℝ) (keptInWin m ℓ aj bj e i)]
        have hsq_bound : ∑ i : Fin m, ((keptInWin m ℓ aj bj e i : ℝ)) ^ 2 ≤ (μ * (ℓ : ℝ) + 1) ^ 2 :=
          le_trans hsq_le_sum_sq (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum_kept_le 2)
        nlinarith [sq_nonneg ((S_full.filter (fun k => e k = Edit.K)).card : ℝ)]
      · rw [if_neg hb, add_zero]
        have hsum_eq : ∑ i : Fin m, ((keptInWin m ℓ aj bj e i : ℝ)) ^ 2 = ((keptInWin m ℓ aj bj e j : ℝ)) ^ 2 := by
          rw [Finset.sum_eq_single j]
          · intro i _ hne; rw [hgood_other e hb i hne]; simp
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum_eq]
        have hsq_le : ((keptInWin m ℓ aj bj e j : ℝ)) ^ 2 ≤ ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hkept_le_full e)) 2
        linarith
    have havg := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt e) ((editDist pd pi hpd hpi hp (m * ℓ)).nonneg e)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul,
      mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul] at havg
    have hterm1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * δ ^ 2 * (μ * (ℓ : ℝ)) := by
      have h1 : (1 : ℝ) ≤ δ ^ 14 * (μ * (ℓ : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hμℓ_ge (by positivity : 0 ≤ δ ^ 14)
        have hne : δ ≠ 0 := ne_of_gt hδ_pos
        have h2 : δ ^ 14 * (1 / δ ^ 14) = 1 := by field_simp
        linarith only [hm, h2]
      have hδ12 : δ ^ 12 ≤ 1 / 2 := by
        have hle : δ ^ 12 ≤ (1 / 64 : ℝ) ^ 12 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le_64 12
        linarith only [hle, show (1 / 64 : ℝ) ^ 12 ≤ 1 / 2 by norm_num]
      have hδ14 : δ ^ 14 ≤ (1 / 2 : ℝ) * δ ^ 2 := by
        have hrew : δ ^ 14 = δ ^ 12 * δ ^ 2 := by ring
        have hm := mul_le_mul_of_nonneg_right hδ12 (pow_nonneg (le_of_lt hδ_pos) 2)
        linarith only [hrew, hm]
      have hfin := mul_le_mul_of_nonneg_right hδ14 (mul_nonneg (le_of_lt hμ_pos) (Nat.cast_nonneg (α := ℝ) ℓ))
      linarith only [h1, hfin]
    have hterm2 : ∑ e : Fin (m * ℓ) → Edit, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e *
        ((S_full.filter (fun k => e k = Edit.K)).card : ℝ) ^ 2 ≤ (9 / 2 : ℝ) * δ ^ 2 * (μ * (ℓ : ℝ)) := by
      have h1 := editDist_avg_keepCount_sq_le hpd hpi hp S_full
      rw [hfull_card, hq_eq] at h1
      have h5 : (ℓ : ℝ) * q ≤ (1 / 2 : ℝ) * δ ^ 2 * (μ * (ℓ : ℝ)) := by
        have hq_le' : q ≤ (1 / 2 : ℝ) * δ ^ 2 * μ := by
          have hδ6 : δ ^ 6 ≤ (1 / 64 : ℝ) ^ 6 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le_64 6
          have hsmall : δ ^ 6 ≤ 1 / 2 := by linarith only [hδ6, show (1 / 64 : ℝ) ^ 6 ≤ 1 / 2 by norm_num]
          have hδ8 : δ ^ 8 ≤ (1 / 2 : ℝ) * δ ^ 2 := by
            have hrew : δ ^ 8 = δ ^ 6 * δ ^ 2 := by ring
            have hm := mul_le_mul_of_nonneg_right hsmall (pow_nonneg (le_of_lt hδ_pos) 2)
            linarith only [hrew, hm]
          have hq_le_ρ : q ≤ (1 / 2 : ℝ) * δ ^ 2 * ρ := by
            dsimp only [q]; rw [hu_eq_δ8]
            have hm := mul_le_mul_of_nonneg_left hδ8 (le_of_lt hρ0)
            linarith only [hm]
          have hρ_le_μ : (1 / 2 : ℝ) * δ ^ 2 * ρ ≤ (1 / 2 : ℝ) * δ ^ 2 * μ :=
            mul_le_mul_of_nonneg_left hμ_ge (by positivity)
          exact le_trans hq_le_ρ hρ_le_μ
        have hm := mul_le_mul_of_nonneg_left hq_le' (Nat.cast_nonneg (α := ℝ) ℓ)
        linarith only [hm, show (ℓ : ℝ) * ((1 / 2 : ℝ) * δ ^ 2 * μ) = (1 / 2 : ℝ) * δ ^ 2 * (μ * (ℓ : ℝ)) by ring]
      have hsq : ((ℓ : ℝ) * q) ^ 2 ≤ 4 / δ ^ 12 := by
        have hm := pow_le_pow_left₀ (by positivity) hqℓ_le 2
        have hrew : (2 / δ ^ 6) ^ 2 = 4 / δ ^ 12 := by ring
        have hcomm : (ℓ : ℝ) * q = q * (ℓ : ℝ) := by ring
        rw [hcomm]; linarith only [hm, hrew]
      have h4 : 4 / δ ^ 12 ≤ 4 * δ ^ 2 * (μ * (ℓ : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hμℓ_ge (by positivity : 0 ≤ 4 * δ ^ 2)
        have hne : δ ≠ 0 := ne_of_gt hδ_pos
        have hrew : 4 * δ ^ 2 * (1 / δ ^ 14) = 4 / δ ^ 12 := by field_simp
        linarith only [hm, hrew]
      exact le_trans h1 (by linarith only [h5, hsq, h4])
    have hterm3 : (∑ e ∈ Finset.univ.filter bad, (editDist pd pi hpd hpi hp (m * ℓ)).pmf e) * (μ * (ℓ : ℝ) + 1) ^ 2 ≤
        25 * C_tail * δ ^ 26 * (μ * (ℓ : ℝ)) := by
      have hμℓ1 : μ * (ℓ : ℝ) + 1 ≤ 5 / δ ^ 14 := by
        have h1 : (1 : ℝ) ≤ 1 / δ ^ 14 := (one_le_div (by positivity)).mpr (pow_le_one₀ (le_of_lt hδ_pos) (by linarith only [hδ_le_64]))
        linarith only [hμℓ_le, h1, show 4 / δ ^ 14 + 1 / δ ^ 14 = 5 / δ ^ 14 by ring]
      have hsq : (μ * (ℓ : ℝ) + 1) ^ 2 ≤ 25 / δ ^ 28 := by
        have hm := pow_le_pow_left₀ (by positivity) hμℓ1 2
        have hrew : (5 / δ ^ 14) ^ 2 = 25 / δ ^ 28 := by ring
        linarith only [hm, hrew]
      have hmul := mul_le_mul hPr_bad hsq (sq_nonneg _) (by positivity)
      have hrew : (C_tail * δ ^ 40) * (25 / δ ^ 28) = 25 * C_tail * δ ^ 12 := by
        have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
      have hfinal : 25 * C_tail * δ ^ 12 ≤ 25 * C_tail * δ ^ 26 * (μ * (ℓ : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hμℓ_ge (by positivity : 0 ≤ 25 * C_tail * δ ^ 26)
        have hne : δ ≠ 0 := ne_of_gt hδ_pos
        have hrew2 : 25 * C_tail * δ ^ 26 * (1 / δ ^ 14) = 25 * C_tail * δ ^ 12 := by field_simp
        linarith only [hm, hrew2]
      linarith only [hmul, hrew, hfinal]
    have hexp : μ * (ℓ : ℝ) * (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) =
        μ * (ℓ : ℝ) + (1 / 2 : ℝ) * δ ^ 2 * (μ * (ℓ : ℝ)) +
        (9 / 2 : ℝ) * δ ^ 2 * (μ * (ℓ : ℝ)) + 25 * C_tail * δ ^ 26 * (μ * (ℓ : ℝ)) := by ring
    rw [hexp]
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact le_trans havg (by linarith only [hterm1, hterm2, hterm3])
  have htail_small : Real.sqrt (6 * C_tail) * δ ^ 18 ≤ 1 / 10 := by
    have hδ17 : δ ^ 17 ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) (by linarith only [hδ_le_64])
    have h18 : δ ^ 18 ≤ δ := by
      have hrew : δ ^ 18 = δ ^ 17 * δ := by ring
      have hm := mul_le_mul_of_nonneg_right hδ17 (le_of_lt hδ_pos)
      linarith only [hrew, hm]
    exact le_trans (mul_le_mul_of_nonneg_left h18 (Real.sqrt_nonneg _)) hsmall_tail
  have hvar_pos : 0 < ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2 := by
    have hcov_pos : 0 < ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (boolSign p.1 * winSignSum aj bj p.2) := by
      have hqℓ_pos : 0 < q * (ℓ : ℝ) := mul_pos hq_pos (by exact_mod_cast hℓ_pos)
      have hfac_pos : 0 < 1 - 12 * δ - Real.sqrt (6 * C_tail) * δ ^ 18 := by
        linarith only [hδ_le_64, htail_small]
      exact lt_of_lt_of_le (mul_pos hqℓ_pos hfac_pos) hcov_ge
    by_contra hle0; push_neg at hle0
    have h0 : ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2 = 0 :=
      le_antisymm hle0 (Finset.sum_nonneg fun p _ => mul_nonneg (Q_j.nonneg p) (sq_nonneg _))
    have hall0 : ∀ p ∈ (Finset.univ : Finset (Bool × OutType (m * ℓ))),
        Q_j.pmf p * (winSignSum aj bj p.2) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (Q_j.nonneg p) (sq_nonneg _)).mp h0
    have hcov0 : ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (boolSign p.1 * winSignSum aj bj p.2) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases mul_eq_zero.mp (hall0 p (Finset.mem_univ p)) with hpmf0 | hw20
      · rw [hpmf0, zero_mul]
      · rw [sq_eq_zero_iff.mp hw20, mul_zero, mul_zero]
    linarith
  have hmi_cs : (∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (boolSign p.1 * winSignSum aj bj p.2)) ^ 2 /
      (2 * Real.log 2 * ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2) ≤
      mutualInfo Q_j := by
    rw [div_le_iff₀ (mul_pos (mul_pos two_pos hlog2) hvar_pos)]
    have h := mutualInfo_fairBool_ge_sq_div Q_j hQ_j_fair (winSignSum aj bj)
    linarith only [h, show mutualInfo Q_j * (2 * Real.log 2 * ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2) =
      2 * Real.log 2 * mutualInfo Q_j * ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2 by ring]
  have hcov_nn : 0 ≤ q * (ℓ : ℝ) * (1 - 12 * δ - Real.sqrt (6 * C_tail) * δ ^ 18) := by
    have hqℓ_pos : 0 < q * (ℓ : ℝ) := mul_pos hq_pos (by exact_mod_cast hℓ_pos)
    nlinarith
  have hsq_num : (q * (ℓ : ℝ)) ^ 2 * (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) ≤
      (∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (boolSign p.1 * winSignSum aj bj p.2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ hcov_nn hcov_ge 2
    have h2 : (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) ≤
        (1 - 12 * δ - Real.sqrt (6 * C_tail) * δ ^ 18) ^ 2 := by
      nlinarith [sq_nonneg (12 * δ + Real.sqrt (6 * C_tail) * δ ^ 18)]
    have h3 : (q * (ℓ : ℝ) * (1 - 12 * δ - Real.sqrt (6 * C_tail) * δ ^ 18)) ^ 2 =
        (q * (ℓ : ℝ)) ^ 2 * (1 - 12 * δ - Real.sqrt (6 * C_tail) * δ ^ 18) ^ 2 := by ring
    nlinarith [sq_nonneg (q * (ℓ : ℝ))]
  have hfrac : ((q * (ℓ : ℝ)) ^ 2 * (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18)) /
      (2 * Real.log 2 * (μ * (ℓ : ℝ) * (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26))) ≤
      (∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (boolSign p.1 * winSignSum aj bj p.2)) ^ 2 /
      (2 * Real.log 2 * ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2) := by
    have hnum_nn : 0 ≤ (q * (ℓ : ℝ)) ^ 2 * (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) := by
      nlinarith [sq_nonneg (q * (ℓ : ℝ))]
    calc _ ≤ ((q * (ℓ : ℝ)) ^ 2 * (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18)) /
          (2 * Real.log 2 * ∑ p : Bool × OutType (m * ℓ), Q_j.pmf p * (winSignSum aj bj p.2) ^ 2) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) (by nlinarith)
      _ ≤ _ := div_le_div_of_nonneg_right hsq_num (by positivity)
  have hrew : (q ^ 2 * (ℓ : ℝ) / (2 * μ * Real.log 2)) * (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) /
      (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) =
      ((q * (ℓ : ℝ)) ^ 2 * (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18)) /
      (2 * Real.log 2 * (μ * (ℓ : ℝ) * (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26))) := by
    have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    have hμne : μ ≠ 0 := ne_of_gt hμ_pos
    have hlogne : Real.log 2 ≠ 0 := ne_of_gt hlog2
    have hdenne : 1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26 ≠ 0 := by positivity
    field_simp
  linarith [hmi_cs, hfrac, hrew]

/-! ### 6. Theorem 4(2) Achievability (`thm4_high_repl_lower`) and Combined Limit (`thm4_high_repl_cap`) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 4(2) Achievability (Appendix C):**
For every `ε > 0`, there exists `u₀ > 0` such that for all `u ∈ (0, u₀]` and all `ρ ∈ (0, 1]`,
`radialCap ρ u / (ρ * u^2) ≥ 1 / (4 * Real.log 2) - ε`. -/
theorem thm4_high_repl_lower :
    ∀ ε > 0, ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      1 / (4 * Real.log 2) - ε ≤ radialCap ρ u / (ρ * u ^ 2) := by
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tail : ℝ := 8 * (Nat.factorial 20 : ℝ) * (32 : ℝ) ^ 20
  have hC_tail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  set C_ent : ℝ := (4 / Real.log 2) * (Real.exp 1 * 9) ^ ((1 : ℝ) / 4)
  have hC_ent_pos : 0 < C_ent := by dsimp only [C_ent]; positivity
  let M_err : ℝ := 1 + 100 / Real.log 2 + Real.sqrt (6 * C_tail) + 25 * C_tail + C_ent
  have hM_pos : 0 < M_err := by dsimp only [M_err]; positivity
  set δ₀ : ℝ := min (1 / 64 : ℝ) (min (ε / (10 * M_err)) (1 / (10 * M_err)))
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ 1 / 64 := min_le_left _ _
  have hδ₀_eps : δ₀ * (10 * M_err) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ₀_one : δ₀ * (10 * M_err) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨δ₀ ^ 8, by positivity, ?_⟩
  intro u hu0 hu_le ρ hρ0 hρ1
  set δ : ℝ := u ^ ((1 : ℝ) / 8)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hu0 _
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    have h1 : u ^ ((1 : ℝ) / 8) ≤ (δ₀ ^ 8) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (le_of_lt hu0) hu_le (by norm_num)
    have h2 : (δ₀ ^ 8) ^ ((1 : ℝ) / 8) = δ₀ := by
      rw [← Real.rpow_natCast δ₀ 8, ← Real.rpow_mul (le_of_lt hδ₀_pos)]
      norm_num
    rw [h2] at h1; exact h1
  have hδ_le_64 : δ ≤ 1 / 64 := le_trans hδ_le_δ₀ hδ₀_le
  have hu_eq_δ8 : u = δ ^ 8 := by
    dsimp only [δ]
    rw [← Real.rpow_natCast (u ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul (le_of_lt hu0)]
    norm_num
  have hu1 : u ≤ 1 := by
    rw [hu_eq_δ8]
    exact le_trans (pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le_64 8) (by norm_num)
  set pd : ℝ := 1 - ρ
  set pi : ℝ := ρ * (1 - u)
  set q : ℝ := ρ * u
  set μ : ℝ := ρ * (2 - u)
  have hpd : 0 ≤ pd := by dsimp only [pd]; linarith
  have hpi : 0 ≤ pi := by dsimp only [pi]; nlinarith
  have hp : pd + pi ≤ 1 := by dsimp only [pd, pi]; nlinarith
  have hq_pos : 0 < q := mul_pos hρ0 hu0
  have hμ_ge : ρ ≤ μ := by dsimp only [μ]; nlinarith
  have hμ_le : μ ≤ 2 * ρ := by dsimp only [μ]; nlinarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le hρ0 hμ_ge
  set ℓ : ℕ := Nat.ceil (1 / (ρ * δ ^ 14))
  set m : ℕ := Nat.ceil (1 / δ ^ 10)
  set r : ℕ := Nat.ceil (2 * δ * (ℓ : ℝ))
  set n : ℕ := m * ℓ
  have hδ14_le : ρ * δ ^ 14 ≤ 1 := by
    have h1 : δ ^ 14 ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) (by linarith)
    nlinarith
  have hℓ_ge_real : 1 / (ρ * δ ^ 14) ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_lt_real : (ℓ : ℝ) < 1 / (ρ * δ ^ 14) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hℓ_le_2 : (ℓ : ℝ) ≤ 2 / (ρ * δ ^ 14) := by
    have h1 : (1 : ℝ) ≤ 1 / (ρ * δ ^ 14) := (one_le_div (by positivity)).mpr hδ14_le
    linarith [show 2 / (ρ * δ ^ 14) = 1 / (ρ * δ ^ 14) + 1 / (ρ * δ ^ 14) by ring]
  have hℓ_pos : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := le_trans ((one_le_div (by positivity)).mpr hδ14_le) hℓ_ge_real
    exact_mod_cast h1
  have hm_ge_real : 1 / δ ^ 10 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt_real : (m : ℝ) < 1 / δ ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_le_2 : (m : ℝ) ≤ 2 / δ ^ 10 := by
    have h1 : (1 : ℝ) ≤ 1 / δ ^ 10 := (one_le_div (by positivity)).mpr (pow_le_one₀ (le_of_lt hδ_pos) (by linarith))
    linarith [show 2 / δ ^ 10 = 1 / δ ^ 10 + 1 / δ ^ 10 by ring]
  have hm_pos : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := le_trans ((one_le_div (by positivity)).mpr (pow_le_one₀ (le_of_lt hδ_pos) (by linarith))) hm_ge_real
    exact_mod_cast h1
  have hn_pos : 1 ≤ n := Nat.mul_pos hm_pos hℓ_pos
  have hr_ge : 2 * δ * (ℓ : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < 2 * δ * (ℓ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδℓ_ge : 64 ≤ δ * (ℓ : ℝ) := by
    have h1 : 1 / (ρ * δ ^ 13) ≤ δ * (ℓ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hℓ_ge_real (le_of_lt hδ_pos)
      have hrew : δ * (1 / (ρ * δ ^ 14)) = 1 / (ρ * δ ^ 13) := by
        have hne : δ ≠ 0 := ne_of_gt hδ_pos
        have hρne : ρ ≠ 0 := ne_of_gt hρ0
        field_simp
      linarith
    have h2 : (64 : ℝ) ≤ 1 / (ρ * δ ^ 13) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : δ ^ 13 ≤ (1 / 64 : ℝ) ^ 13 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le_64 13
      have h4 : ρ * δ ^ 13 ≤ 1 * (1 / 64 : ℝ) ^ 13 := mul_le_mul hρ1 h3 (by positivity) zero_le_one
      have h5 : (64 : ℝ) * (1 / 64 : ℝ) ^ 13 ≤ 1 := by norm_num
      linarith [mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 64)]
    linarith
  have hr_le : (r : ℝ) ≤ 3 * δ * (ℓ : ℝ) := by linarith
  have h4r_le_ℓ : 4 * r ≤ ℓ := by
    have h1 : (4 * r : ℝ) ≤ (ℓ : ℝ) := by
      have h2 : (4 * r : ℝ) ≤ 12 * δ * (ℓ : ℝ) := by linarith
      have h3 : 12 * δ ≤ 1 := by linarith
      exact le_trans h2 (by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ])
    exact_mod_cast h1
  have hqℓ_ge : 1 / δ ^ 6 ≤ q * (ℓ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hℓ_ge_real (le_of_lt hq_pos)
    have hrew : q * (1 / (ρ * δ ^ 14)) = 1 / δ ^ 6 := by
      dsimp only [q]; rw [hu_eq_δ8]
      have hne : δ ≠ 0 := ne_of_gt hδ_pos; have hρne : ρ ≠ 0 := ne_of_gt hρ0; field_simp
    linarith
  have hqℓ_le : q * (ℓ : ℝ) ≤ 2 / δ ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left hℓ_le_2 (le_of_lt hq_pos)
    have hrew : q * (2 / (ρ * δ ^ 14)) = 2 / δ ^ 6 := by
      dsimp only [q]; rw [hu_eq_δ8]
      have hne : δ ≠ 0 := ne_of_gt hδ_pos; have hρne : ρ ≠ 0 := ne_of_gt hρ0; field_simp
    linarith
  have hμℓ_ge : 1 / δ ^ 14 ≤ μ * (ℓ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hℓ_ge_real (le_of_lt hρ0)
    have hrew : ρ * (1 / (ρ * δ ^ 14)) = 1 / δ ^ 14 := by
      have hρne : ρ ≠ 0 := ne_of_gt hρ0; field_simp
    have h2 : ρ * (ℓ : ℝ) ≤ μ * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hμ_ge (Nat.cast_nonneg ℓ)
    linarith
  have hμℓ_le : μ * (ℓ : ℝ) ≤ 4 / δ ^ 14 := by
    have h1 := mul_le_mul_of_nonneg_left hℓ_le_2 (le_of_lt hμ_pos)
    have h2 : μ * (2 / (ρ * δ ^ 14)) ≤ (2 * ρ) * (2 / (ρ * δ ^ 14)) :=
      mul_le_mul_of_nonneg_right hμ_le (by positivity)
    have hrew : (2 * ρ) * (2 / (ρ * δ ^ 14)) = 4 / δ ^ 14 := by
      have hρne : ρ ≠ 0 := ne_of_gt hρ0; field_simp; ring
    linarith
  set D : ℝ := δ * μ * (ℓ : ℝ)
  have hD_ge4 : 4 ≤ D := by
    have h1 : 1 / δ ^ 13 ≤ D := by
      dsimp only [D]
      have := mul_le_mul_of_nonneg_left hμℓ_ge (le_of_lt hδ_pos)
      have hrew : δ * (1 / δ ^ 14) = 1 / δ ^ 13 := by
        have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
      linarith
    have h2 : (4 : ℝ) ≤ 1 / δ ^ 13 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : δ ^ 13 ≤ (1 / 64 : ℝ) ^ 13 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le_64 13
      linarith [show (4 : ℝ) * (1 / 64 : ℝ) ^ 13 ≤ 1 by norm_num]
    linarith
  have hD_le_4ρn : D ≤ 4 * ρ * (n : ℝ) := by
    dsimp only [D, n]; push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have h1 : δ * μ ≤ 4 * ρ := by nlinarith
    have h2 : δ * μ * (ℓ : ℝ) ≤ (4 * ρ) * (ℓ : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg ℓ)
    have h3 : (4 * ρ) * (ℓ : ℝ) ≤ (4 * ρ) * ((m : ℝ) * (ℓ : ℝ)) := by
      have : (ℓ : ℝ) ≤ (m : ℝ) * (ℓ : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg ℓ) hm1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hchernoff : ∀ t : ℕ, t ≤ n →
      (∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < |(partialOutLen t e : ℝ) - μ * (t : ℝ)|),
        (editDist pd pi hpd hpi hp n).pmf e) ≤ (C_tail / 4) * δ ^ 40 := by
    intro t htn
    have h1 := editLen_chernoff_tail hρ0 hρ1 (le_of_lt hu0) hu1 htn hn_pos (by linarith) hD_le_4ρn
    have hexp_ge : 1 / (32 * δ ^ 2) ≤ D ^ 2 / (16 * ρ * (n : ℝ)) := by
      have hn_cast : (n : ℝ) = (m : ℝ) * (ℓ : ℝ) := by dsimp only [n]; push_cast; rfl
      rw [hn_cast, div_le_div_iff₀ (by positivity) (by positivity)]
      have hD_sq : (δ * ρ * (ℓ : ℝ)) ^ 2 ≤ D ^ 2 := by
        dsimp only [D]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have hstep1 : 16 * ρ * ((m : ℝ) * (ℓ : ℝ)) ≤ 16 * ρ * ((2 / δ ^ 10) * (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le_2 (Nat.cast_nonneg ℓ)) (by positivity)
      have hstep2 : 16 * ρ * ((2 / δ ^ 10) * (ℓ : ℝ)) ≤ 32 * δ ^ 2 * (δ * ρ * (ℓ : ℝ)) ^ 2 := by
        have h3 : (1 : ℝ) ≤ ρ * δ ^ 14 * (ℓ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hℓ_ge_real (by positivity : 0 ≤ ρ * δ ^ 14)
          have hne : ρ * δ ^ 14 ≠ 0 := by positivity
          have h4 : ρ * δ ^ 14 * (1 / (ρ * δ ^ 14)) = 1 := by field_simp
          linarith
        have h5 : 16 * ρ * ((2 / δ ^ 10) * (ℓ : ℝ)) * (ρ * δ ^ 14 * (ℓ : ℝ)) =
            32 * δ ^ 2 * (δ * ρ * (ℓ : ℝ)) ^ 2 := by
          have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp; ring
        have hnn : 0 ≤ 16 * ρ * ((2 / δ ^ 10) * (ℓ : ℝ)) := by positivity
        nlinarith
      nlinarith [pow_nonneg (le_of_lt hδ_pos) 2]
    have hexp_le : Real.exp (-(D ^ 2) / (16 * ρ * (n : ℝ))) ≤ Real.exp (-(1 / (32 * δ ^ 2))) := by
      apply Real.exp_le_exp.mpr
      have : -(D ^ 2) / (16 * ρ * (n : ℝ)) = -(D ^ 2 / (16 * ρ * (n : ℝ))) := neg_div _ _
      linarith
    have hpoly := exp_neg_le_fact20_div (x := 1 / (32 * δ ^ 2)) (by positivity)
    have hpoly_eq : (Nat.factorial 20 : ℝ) / (1 / (32 * δ ^ 2)) ^ 20 =
        (Nat.factorial 20 : ℝ) * (32 : ℝ) ^ 20 * δ ^ 40 := by
      have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
    rw [hpoly_eq] at hpoly
    calc ∑ e ∈ Finset.univ.filter (fun e : Fin n → Edit => D < |(partialOutLen t e : ℝ) - μ * (t : ℝ)|),
            (editDist pd pi hpd hpi hp n).pmf e
        ≤ 2 * Real.exp (-(D ^ 2) / (16 * ρ * (n : ℝ))) := h1
      _ ≤ 2 * Real.exp (-(1 / (32 * δ ^ 2))) := by linarith
      _ ≤ 2 * ((Nat.factorial 20 : ℝ) * (32 : ℝ) ^ 20 * δ ^ 40) := by linarith
      _ = (C_tail / 4) * δ ^ 40 := by dsimp only [C_tail]; ring
  have hsmall_tail : Real.sqrt (6 * C_tail) * δ ≤ 1 / 10 := by
    have hM : Real.sqrt (6 * C_tail) ≤ M_err := by
      dsimp only [M_err]
      have hpos : 0 ≤ 1 + 100 / Real.log 2 + 25 * C_tail + C_ent := by positivity
      linarith only [hpos]
    have h1 : δ * (10 * M_err) ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hδ_le_δ₀ (by positivity)) hδ₀_one
    have h2 : Real.sqrt (6 * C_tail) * δ ≤ M_err * δ := mul_le_mul_of_nonneg_right hM (le_of_lt hδ_pos)
    have h3 : 10 * (M_err * δ) ≤ 1 := by
      rw [show 10 * (M_err * δ) = δ * (10 * M_err) by ring]; exact h1
    have h4 : M_err * δ ≤ 1 / 10 := by linarith only [h3]
    exact le_trans h2 h4
  let P_rep : ProbDist (Fin n → Bool) :=
    (ProbDist.uniform : ProbDist (Fin m → Bool)).map (repEnc m ℓ hℓ_pos)
  have hmi_total : (m : ℝ) * ((q ^ 2 * (ℓ : ℝ) / (2 * μ * Real.log 2)) *
      (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) /
      (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26)) ≤ idsMI pd pi n P_rep := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      repEnc_block_mi_lower hρ0 hρ1 hu0 hu1 hδ_pos hδ_le_64 hu_eq_δ8 hC_tail_pos hsmall_tail
        m ℓ r hℓ_pos h4r_le_ℓ hr_ge hr_le hqℓ_ge hqℓ_le hμℓ_ge hμℓ_le hD_ge4 hchernoff j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact le_trans hsum (idsMI_repEnc_ge_sum_window hpd hpi hp m ℓ hℓ_pos)
  have hcap_ge := idsCapacity_ge_div_sub_lengthEntropy hpd hpi hp hn_pos P_rep
  -- Bound length-entropy term:
  have hlen_mean : ∑ k : Fin (2 * n + 1), (lengthDist pd pi hpd hpi hp n).pmf k * (k.1 : ℝ) = μ * (n : ℝ) := by
    rw [lengthDist_mean hpd hpi hp n]
    have h1 : 1 - pd + pi = μ := by dsimp only [pd, pi, μ]; ring
    rw [h1]
  have hH_len_le : lengthEntropy pd pi hpd hpi hp n / ((n : ℝ) * (ρ * u ^ 2)) ≤ C_ent * δ ^ 2 := by
    unfold lengthEntropy
    have h1 := shannonEntropy_fin_le_log2_mean (lengthDist pd pi hpd hpi hp n)
    rw [hlen_mean] at h1
    have hμn_le : μ * (n : ℝ) ≤ 8 / δ ^ 24 := by
      have hn_cast : (n : ℝ) = (m : ℝ) * (ℓ : ℝ) := by dsimp only [n]; push_cast; rfl
      rw [hn_cast, show μ * ((m : ℝ) * (ℓ : ℝ)) = (m : ℝ) * (μ * (ℓ : ℝ)) by ring]
      have h2 := mul_le_mul hm_le_2 hμℓ_le (by positivity) (by positivity)
      have hrew : (2 / δ ^ 10) * (4 / δ ^ 14) = 8 / δ ^ 24 := by ring
      linarith only [h2, hrew]
    have hlog_le : log2 (Real.exp 1 * (μ * (n : ℝ) + 1)) ≤ C_ent / δ ^ 6 := by
      have harg_le : Real.exp 1 * (μ * (n : ℝ) + 1) ≤ (Real.exp 1 * 9) * (1 / δ ^ 24) := by
        have h1_le : (1 : ℝ) ≤ 1 / δ ^ 24 := (one_le_div (by positivity)).mpr (pow_le_one₀ (le_of_lt hδ_pos) (by linarith))
        have hsum9 : μ * (n : ℝ) + 1 ≤ 9 * (1 / δ ^ 24) :=
          by linarith only [hμn_le, h1_le, show 8 / δ ^ 24 + 1 / δ ^ 24 = 9 * (1 / δ ^ 24) by ring]
        have hm := mul_le_mul_of_nonneg_left hsum9 (Real.exp_pos 1).le
        linarith only [hm, show Real.exp 1 * (9 * (1 / δ ^ 24)) = Real.exp 1 * 9 * (1 / δ ^ 24) by ring]
      have hlog1 : Real.log (Real.exp 1 * (μ * (n : ℝ) + 1)) ≤ Real.log ((Real.exp 1 * 9) * (1 / δ ^ 24)) :=
        Real.log_le_log (by positivity) harg_le
      have hlog2_b := log_le_four_rpow_quarter (x := (Real.exp 1 * 9) * (1 / δ ^ 24)) (by positivity)
      have hrpow_eq : ((Real.exp 1 * 9) * (1 / δ ^ 24)) ^ ((1 : ℝ) / 4) =
          (Real.exp 1 * 9) ^ ((1 : ℝ) / 4) * (1 / δ ^ 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
          ← Real.rpow_natCast δ 24, ← Real.rpow_mul (le_of_lt hδ_pos)]
        norm_num
      rw [hrpow_eq] at hlog2_b
      unfold log2
      rw [div_le_iff₀ hlog2]
      have hrew : (C_ent / δ ^ 6) * Real.log 2 = 4 * ((Real.exp 1 * 9) ^ ((1 : ℝ) / 4) * (1 / δ ^ 6)) := by
        dsimp only [C_ent]; have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2; field_simp
      linarith only [hlog1, hlog2_b, hrew]
    have hρnu2_ge : 1 / δ ^ 8 ≤ (n : ℝ) * (ρ * u ^ 2) := by
      have hn_cast : (n : ℝ) = (m : ℝ) * (ℓ : ℝ) := by dsimp only [n]; push_cast; rfl
      rw [hn_cast, hu_eq_δ8]
      have hρℓ_ge : 1 / δ ^ 14 ≤ ρ * (ℓ : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hℓ_ge_real (le_of_lt hρ0)
        have hρne : ρ ≠ 0 := ne_of_gt hρ0
        have hrew : ρ * (1 / (ρ * δ ^ 14)) = 1 / δ ^ 14 := by field_simp
        linarith only [hm, hrew]
      have hmul := mul_le_mul hm_ge_real hρℓ_ge (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg (δ ^ 8))
      have h1 : (1 / δ ^ 10) * (1 / δ ^ 14) * (δ ^ 8) ^ 2 = 1 / δ ^ 8 := by
        have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
      have h2 : (m : ℝ) * (ℓ : ℝ) * (ρ * (δ ^ 8) ^ 2) = ((m : ℝ) * (ρ * (ℓ : ℝ))) * (δ ^ 8) ^ 2 := by ring
      linarith only [hmul2, h1, h2]
    calc shannonEntropy (lengthDist pd pi hpd hpi hp n) / ((n : ℝ) * (ρ * u ^ 2))
        ≤ (C_ent / δ ^ 6) / ((n : ℝ) * (ρ * u ^ 2)) :=
          div_le_div_of_nonneg_right (le_trans h1 hlog_le) (by positivity)
      _ ≤ (C_ent / δ ^ 6) / (1 / δ ^ 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hρnu2_ge
      _ = C_ent * δ ^ 2 := by
          have hne : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
  have hsig_ge : (1 / (4 * Real.log 2)) *
      ((1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26)) ≤
      (idsMI pd pi n P_rep / (n : ℝ)) / (ρ * u ^ 2) := by
    have hn_cast : (n : ℝ) = (m : ℝ) * (ℓ : ℝ) := by dsimp only [n]; push_cast; rfl
    have hq2_ge : 1 / (4 * Real.log 2) ≤ (q ^ 2 / (2 * μ * Real.log 2)) / (ρ * u ^ 2) := by
      have hrew : (q ^ 2 / (2 * μ * Real.log 2)) / (ρ * u ^ 2) = 1 / (2 * (2 - u) * Real.log 2) := by
        dsimp only [q, μ]
        have hρne : ρ ≠ 0 := ne_of_gt hρ0; have hune : u ≠ 0 := ne_of_gt hu0
        have h2u : 2 - u ≠ 0 := by linarith only [hu1]
        have hlogne : Real.log 2 ≠ 0 := ne_of_gt hlog2
        field_simp
      rw [hrew]
      have h2u_pos : 0 < 2 * (2 - u) * Real.log 2 := mul_pos (mul_pos two_pos (by linarith only [hu1])) hlog2
      have h2u_le : 2 * (2 - u) * Real.log 2 ≤ 4 * Real.log 2 := by
        have h1 : 2 * (2 - u) ≤ 4 := by linarith only [hu0]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2)
      exact div_le_div_of_nonneg_left zero_le_one h2u_pos h2u_le
    have hfac_nn : 0 ≤ (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) /
        (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) := by
      have hδ17 : δ ^ 17 ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) (by linarith only [hδ_le_64])
      have h18 : δ ^ 18 ≤ δ := by
        have hrew : δ ^ 18 = δ ^ 17 * δ := by ring
        have hm := mul_le_mul_of_nonneg_right hδ17 (le_of_lt hδ_pos)
        linarith only [hrew, hm]
      have h1 : Real.sqrt (6 * C_tail) * δ ^ 18 ≤ 1 / 10 :=
        le_trans (mul_le_mul_of_nonneg_left h18 (Real.sqrt_nonneg _)) hsmall_tail
      have h2 : 2 * (Real.sqrt (6 * C_tail) * δ ^ 18) ≤ 1 / 5 := by linarith only [h1]
      have hnum_nn : 0 ≤ 1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18 := by
        rw [show 2 * Real.sqrt (6 * C_tail) * δ ^ 18 = 2 * (Real.sqrt (6 * C_tail) * δ ^ 18) by ring]
        exact sub_nonneg.mpr (le_trans h2 (by linarith only [hδ_le_64]))
      exact div_nonneg hnum_nn (by positivity)
    have hmi_div : (q ^ 2 / (2 * μ * Real.log 2)) *
        ((1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26)) ≤
        idsMI pd pi n P_rep / (n : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ)), hn_cast]
      have hrew : (q ^ 2 / (2 * μ * Real.log 2)) *
          ((1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26)) *
          ((m : ℝ) * (ℓ : ℝ)) =
          (m : ℝ) * ((q ^ 2 * (ℓ : ℝ) / (2 * μ * Real.log 2)) *
            (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26)) := by
        ring
      linarith
    calc (1 / (4 * Real.log 2)) *
          ((1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26))
        ≤ ((q ^ 2 / (2 * μ * Real.log 2)) / (ρ * u ^ 2)) *
          ((1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26)) :=
          mul_le_mul_of_nonneg_right hq2_ge hfac_nn
      _ = ((q ^ 2 / (2 * μ * Real.log 2)) *
          ((1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26))) /
          (ρ * u ^ 2) := by ring
      _ ≤ (idsMI pd pi n P_rep / (n : ℝ)) / (ρ * u ^ 2) :=
          div_le_div_of_nonneg_right hmi_div (by positivity)
  have hfrac_simp : 1 - (24 * δ + 2 * Real.sqrt (6 * C_tail) * δ ^ 18) - (5 * δ ^ 2 + 25 * C_tail * δ ^ 26) ≤
      (1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18) / (1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) := by
    set A := 24 * δ + 2 * Real.sqrt (6 * C_tail) * δ ^ 18
    set B := 5 * δ ^ 2 + 25 * C_tail * δ ^ 26
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have h1B_pos : 0 < 1 + B := by linarith only [hB_nn]
    have hrew1 : 1 - 24 * δ - 2 * Real.sqrt (6 * C_tail) * δ ^ 18 = 1 - A := by dsimp only [A]; ring
    have hrew2 : 1 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26 = 1 + B := by dsimp only [B]; ring
    rw [hrew1, hrew2, le_div_iff₀ h1B_pos]
    have hprod : 0 ≤ B * (A + B) := mul_nonneg hB_nn (add_nonneg hA_nn hB_nn)
    linarith only [hprod, show (1 - A - B) * (1 + B) = (1 - A) - B * (A + B) by ring]
  have herr_le : (1 / (4 * Real.log 2)) *
      (24 * δ + 2 * Real.sqrt (6 * C_tail) * δ ^ 18 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) +
      C_ent * δ ^ 2 ≤ ε := by
    have hδ2_le : δ ^ 2 ≤ δ := by
      have hm := mul_le_mul_of_nonneg_right (by linarith only [hδ_le_64] : δ ≤ 1) (le_of_lt hδ_pos)
      linarith only [hm, show δ ^ 2 = δ * δ by ring]
    have hδ18_le : δ ^ 18 ≤ δ := by
      have h17 : δ ^ 17 ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) (by linarith only [hδ_le_64])
      have hm := mul_le_mul_of_nonneg_right h17 (le_of_lt hδ_pos)
      linarith only [hm, show δ ^ 18 = δ ^ 17 * δ by ring]
    have hδ26_le : δ ^ 26 ≤ δ := by
      have h25 : δ ^ 25 ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) (by linarith only [hδ_le_64])
      have hm := mul_le_mul_of_nonneg_right h25 (le_of_lt hδ_pos)
      linarith only [hm, show δ ^ 26 = δ ^ 25 * δ by ring]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h1; linarith only [h1]
    have hinv_le : 1 / (4 * Real.log 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hlog2_ge]
    have hsum_le : (1 / (4 * Real.log 2)) *
        (24 * δ + 2 * Real.sqrt (6 * C_tail) * δ ^ 18 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) +
        C_ent * δ ^ 2 ≤ δ * (10 * M_err) := by
      have h1a := mul_le_mul_of_nonneg_left hδ18_le (by positivity : 0 ≤ 2 * Real.sqrt (6 * C_tail))
      have h1b := mul_le_mul_of_nonneg_left hδ2_le (by norm_num : (0 : ℝ) ≤ 5)
      have h1c := mul_le_mul_of_nonneg_left hδ26_le (by positivity : 0 ≤ 25 * C_tail)
      have hinner : 24 * δ + 2 * Real.sqrt (6 * C_tail) * δ ^ 18 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26 ≤
          (29 + 2 * Real.sqrt (6 * C_tail) + 25 * C_tail) * δ := by
        linarith only [h1a, h1b, h1c, show (29 + 2 * Real.sqrt (6 * C_tail) + 25 * C_tail) * δ =
          24 * δ + 2 * Real.sqrt (6 * C_tail) * δ + 5 * δ + 25 * C_tail * δ by ring]
      have hnn : 0 ≤ 24 * δ + 2 * Real.sqrt (6 * C_tail) * δ ^ 18 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26 := by
        positivity
      have h1 := le_trans (mul_le_mul_of_nonneg_right hinv_le hnn) (by simpa only [one_mul] using hinner)
      have h2 : C_ent * δ ^ 2 ≤ C_ent * δ := mul_le_mul_of_nonneg_left hδ2_le (le_of_lt hC_ent_pos)
      have h3 : (29 : ℝ) ≤ 10 * (100 / Real.log 2) := by
        have hlog2_le : Real.log 2 ≤ 1 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [h]
        have h100 : (100 : ℝ) ≤ 100 / Real.log 2 := by rw [le_div_iff₀ hlog2]; linarith only [hlog2_le]
        linarith only [h100]
      have hcoeff : 29 + 2 * Real.sqrt (6 * C_tail) + 25 * C_tail + C_ent ≤ 10 * M_err := by
        dsimp only [M_err]
        have hsq_nn : 0 ≤ Real.sqrt (6 * C_tail) := Real.sqrt_nonneg _
        have hC_tail_nn : 0 ≤ C_tail := le_of_lt hC_tail_pos
        have hC_ent_nn : 0 ≤ C_ent := le_of_lt hC_ent_pos
        have h1 : 29 ≤ 10 + 10 * (100 / Real.log 2) := by linarith only [h3]
        have h2 : 2 * Real.sqrt (6 * C_tail) ≤ 10 * Real.sqrt (6 * C_tail) := by
          have := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 10) hsq_nn; exact this
        have h3' : 25 * C_tail ≤ 250 * C_tail := by
          have := mul_le_mul_of_nonneg_right (by norm_num : (25 : ℝ) ≤ 250) hC_tail_nn; exact this
        have h4 : C_ent ≤ 10 * C_ent := by
          have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 10) hC_ent_nn; simpa only [one_mul] using this
        have hexp : 10 * (1 + 100 / Real.log 2 + Real.sqrt (6 * C_tail) + 25 * C_tail + C_ent) =
            (10 + 10 * (100 / Real.log 2)) + 10 * Real.sqrt (6 * C_tail) + 250 * C_tail + 10 * C_ent := by ring
        rw [hexp]
        exact add_le_add (add_le_add (add_le_add h1 h2) h3') h4
      have hmul := mul_le_mul_of_nonneg_left hcoeff (le_of_lt hδ_pos)
      have hrew : (29 + 2 * Real.sqrt (6 * C_tail) + 25 * C_tail) * δ + C_ent * δ =
          δ * (29 + 2 * Real.sqrt (6 * C_tail) + 25 * C_tail + C_ent) := by ring
      calc (1 / (4 * Real.log 2)) *
            (24 * δ + 2 * Real.sqrt (6 * C_tail) * δ ^ 18 + 5 * δ ^ 2 + 25 * C_tail * δ ^ 26) +
            C_ent * δ ^ 2
          ≤ (29 + 2 * Real.sqrt (6 * C_tail) + 25 * C_tail) * δ + C_ent * δ := add_le_add h1 h2
        _ = δ * (29 + 2 * Real.sqrt (6 * C_tail) + 25 * C_tail + C_ent) := hrew
        _ ≤ δ * (10 * M_err) := hmul
    exact le_trans hsum_le (le_trans (mul_le_mul_of_nonneg_right hδ_le_δ₀ (by positivity)) hδ₀_eps)
  have hcap_div : (idsMI pd pi n P_rep / (n : ℝ)) / (ρ * u ^ 2) -
      lengthEntropy pd pi hpd hpi hp n / ((n : ℝ) * (ρ * u ^ 2)) ≤
      radialCap ρ u / (ρ * u ^ 2) := by
    change _ ≤ idsCapacity pd pi / (ρ * u ^ 2)
    have h1 := div_le_div_of_nonneg_right hcap_ge (by positivity : 0 ≤ ρ * u ^ 2)
    rw [sub_div, sub_div] at h1
    have hdiv : lengthEntropy pd pi hpd hpi hp n / (n : ℝ) / (ρ * u ^ 2) =
        lengthEntropy pd pi hpd hpi hp n / ((n : ℝ) * (ρ * u ^ 2)) := div_div _ _ _
    rw [hdiv] at h1
    exact h1
  have hmul_frac := mul_le_mul_of_nonneg_left hfrac_simp (by positivity : 0 ≤ 1 / (4 * Real.log 2))
  linarith

/-- **Theorem 4(2) (Exact uniform high-replacement capacity asymptotic):**
Uniformly over all `ρ ∈ (0, 1]`,
`lim_{u ↓ 0} sup_{0 < ρ ≤ 1} |C(ρ, u) / (ρ u^2) - 1 / (4 ln 2)| = 0`. -/
theorem thm4_high_repl_cap :
    ∀ ε > 0, ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      |radialCap ρ u / (ρ * u ^ 2) - 1 / (4 * Real.log 2)| ≤ ε := by
  intro ε hε
  obtain ⟨u₁, hu₁_pos, hup⟩ := thm4_high_repl_upper ε hε
  obtain ⟨u₂, hu₂_pos, hlo⟩ := thm4_high_repl_lower ε hε
  refine ⟨min u₁ u₂, lt_min hu₁_pos hu₂_pos, fun u hu0 hu_le ρ hρ0 hρ1 => ?_⟩
  rw [abs_le]
  constructor
  · linarith [hlo u hu0 (le_trans hu_le (min_le_right _ _)) ρ hρ0 hρ1]
  · linarith [hup u hu0 (le_trans hu_le (min_le_left _ _)) ρ hρ0 hρ1]

/-! ### 7. Theorem 4(3): Strict Non-Radial Convexity Near the Zero-Capacity Edge -/

/-- **Theorem 4(3) Part A (Uniform hypotenuse Jensen gap):**
For `ρ₁, ρ₂ ∈ (0, 1]`, `λ ∈ (0, 1)`, `a = λ ρ₁`, `b = (1 - λ) ρ₂`, `ρ̄ = a + b`,
`ū = (a u₁ + b u₂) / (a + b)`, uniformly as `max(u₁, u₂) ↓ 0`:
`|(λ C(ρ₁, u₁) + (1 - λ) C(ρ₂, u₂) - C(ρ̄, ū)) - (a b / (4 (a + b) ln 2)) (u₁ - u₂)^2| ≤ ε (a u₁^2 + b u₂^2)`. -/
theorem thm4_hypotenuse_jensen_gap :
    ∀ ε > 0, ∃ u₀ > 0, ∀ (ρ₁ ρ₂ u₁ u₂ l : ℝ),
      0 < ρ₁ → ρ₁ ≤ 1 → 0 < ρ₂ → ρ₂ ≤ 1 →
      0 ≤ u₁ → u₁ ≤ u₀ → 0 ≤ u₂ → u₂ ≤ u₀ →
      0 < l → l < 1 →
      let a := l * ρ₁
      let b := (1 - l) * ρ₂
      let ρbar := a + b
      let ubar := (a * u₁ + b * u₂) / (a + b)
      |(l * radialCap ρ₁ u₁ + (1 - l) * radialCap ρ₂ u₂ - radialCap ρbar ubar) -
        (a * b / (4 * (a + b) * Real.log 2)) * (u₁ - u₂) ^ 2| ≤
        ε * (a * u₁ ^ 2 + b * u₂ ^ 2) := by
  intro ε hε
  obtain ⟨u₀, hu₀_pos, hcap⟩ := thm4_high_repl_cap (ε / 2) (by linarith)
  refine ⟨min u₀ 1, lt_min hu₀_pos zero_lt_one, ?_⟩
  intro ρ₁ ρ₂ u₁ u₂ l hρ₁0 hρ₁1 hρ₂0 hρ₂1 hu₁0 hu₁_le hu₂0 hu₂_le hl0 hl1 a b ρbar ubar
  have ha_pos : 0 < a := mul_pos hl0 hρ₁0
  have hb_pos : 0 < b := mul_pos (by linarith) hρ₂0
  have hρbar_pos : 0 < ρbar := by dsimp only [ρbar]; linarith
  have hρbar_le : ρbar ≤ 1 := by dsimp only [ρbar, a, b]; nlinarith
  have hubar_nn : 0 ≤ ubar := by dsimp only [ubar]; positivity
  have hubar_le : ubar ≤ min u₀ 1 := by
    dsimp only [ubar]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have happrox : ∀ (ρ u : ℝ), 0 < ρ → ρ ≤ 1 → 0 ≤ u → u ≤ min u₀ 1 →
      |radialCap ρ u - (1 / (4 * Real.log 2)) * (ρ * u ^ 2)| ≤ (ε / 2) * (ρ * u ^ 2) := by
    intro ρ u hρ0 hρ1 hu0 hu_le
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · have h0 : radialCap ρ 0 = 0 := by
        unfold radialCap
        have h1 := idsCapacity_le_keepProb (by linarith : 0 ≤ 1 - ρ) (by nlinarith : 0 ≤ ρ * (1 - 0)) (by nlinarith)
        have h2 : 0 ≤ idsCapacity (1 - ρ) (ρ * (1 - 0)) :=
          ge_of_tendsto (idsCapacity_eq_tendsto (by linarith) (by nlinarith) (by nlinarith))
            (Filter.eventually_atTop.mpr ⟨1, fun n hn =>
              div_nonneg (le_trans (idsMI_nonneg (by linarith) (by nlinarith) (by nlinarith) n ProbDist.uniform)
                (idsMI_le_idsMaxMI (by linarith) (by nlinarith) (by nlinarith) n ProbDist.uniform))
                (Nat.cast_nonneg n)⟩)
        linarith
      simp [h0]
    · have h1 := abs_le.mp (hcap u hu_pos (le_trans hu_le (min_le_left _ _)) ρ hρ0 hρ1)
      have hpos : 0 < ρ * u ^ 2 := by positivity
      have hlo := mul_le_mul_of_nonneg_right h1.1 (le_of_lt hpos)
      have hhi := mul_le_mul_of_nonneg_right h1.2 (le_of_lt hpos)
      have hcancel : radialCap ρ u / (ρ * u ^ 2) * (ρ * u ^ 2) = radialCap ρ u :=
        div_mul_cancel₀ _ (ne_of_gt hpos)
      rw [abs_le]
      constructor <;> linarith [show (radialCap ρ u / (ρ * u ^ 2) - 1 / (4 * Real.log 2)) * (ρ * u ^ 2) =
        radialCap ρ u - 1 / (4 * Real.log 2) * (ρ * u ^ 2) by rw [sub_mul, hcancel]]
  have h1 := abs_le.mp (happrox ρ₁ u₁ hρ₁0 hρ₁1 hu₁0 hu₁_le)
  have h2 := abs_le.mp (happrox ρ₂ u₂ hρ₂0 hρ₂1 hu₂0 hu₂_le)
  have h3 := abs_le.mp (happrox ρbar ubar hρbar_pos hρbar_le hubar_nn hubar_le)
  have hdiff : a * u₁ ^ 2 + b * u₂ ^ 2 - ρbar * ubar ^ 2 = (a * b / (a + b)) * (u₁ - u₂) ^ 2 := by
    dsimp only [ρbar, ubar]; have hne : a + b ≠ 0 := by linarith
    field_simp
    ring
  have halg : (1 / (4 * Real.log 2)) * (a * u₁ ^ 2 + b * u₂ ^ 2 - ρbar * ubar ^ 2) =
      (a * b / (4 * (a + b) * Real.log 2)) * (u₁ - u₂) ^ 2 := by
    rw [hdiff]
    have hne : a + b ≠ 0 := by linarith
    have hlogne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp
  have hbar_sq_le : ρbar * ubar ^ 2 ≤ a * u₁ ^ 2 + b * u₂ ^ 2 := by
    have hnn : 0 ≤ (a * b / (a + b)) * (u₁ - u₂) ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have h1l : -(ε / 2) * (a * u₁ ^ 2) ≤ l * radialCap ρ₁ u₁ - (1 / (4 * Real.log 2)) * (a * u₁ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1.1 (le_of_lt hl0)
    have hr1 : l * -(ε / 2 * (ρ₁ * u₁ ^ 2)) = -(ε / 2) * (a * u₁ ^ 2) := by dsimp only [a]; ring
    have hr2 : l * (radialCap ρ₁ u₁ - 1 / (4 * Real.log 2) * (ρ₁ * u₁ ^ 2)) =
        l * radialCap ρ₁ u₁ - (1 / (4 * Real.log 2)) * (a * u₁ ^ 2) := by dsimp only [a]; ring
    linarith only [this, hr1, hr2]
  have h1r : l * radialCap ρ₁ u₁ - (1 / (4 * Real.log 2)) * (a * u₁ ^ 2) ≤ (ε / 2) * (a * u₁ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1.2 (le_of_lt hl0)
    have hr1 : l * (ε / 2 * (ρ₁ * u₁ ^ 2)) = (ε / 2) * (a * u₁ ^ 2) := by dsimp only [a]; ring
    have hr2 : l * (radialCap ρ₁ u₁ - 1 / (4 * Real.log 2) * (ρ₁ * u₁ ^ 2)) =
        l * radialCap ρ₁ u₁ - (1 / (4 * Real.log 2)) * (a * u₁ ^ 2) := by dsimp only [a]; ring
    linarith only [this, hr1, hr2]
  have h2l : -(ε / 2) * (b * u₂ ^ 2) ≤ (1 - l) * radialCap ρ₂ u₂ - (1 / (4 * Real.log 2)) * (b * u₂ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h2.1 (by linarith : 0 ≤ 1 - l)
    have hr1 : (1 - l) * -(ε / 2 * (ρ₂ * u₂ ^ 2)) = -(ε / 2) * (b * u₂ ^ 2) := by dsimp only [b]; ring
    have hr2 : (1 - l) * (radialCap ρ₂ u₂ - 1 / (4 * Real.log 2) * (ρ₂ * u₂ ^ 2)) =
        (1 - l) * radialCap ρ₂ u₂ - (1 / (4 * Real.log 2)) * (b * u₂ ^ 2) := by dsimp only [b]; ring
    linarith only [this, hr1, hr2]
  have h2r : (1 - l) * radialCap ρ₂ u₂ - (1 / (4 * Real.log 2)) * (b * u₂ ^ 2) ≤ (ε / 2) * (b * u₂ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h2.2 (by linarith : 0 ≤ 1 - l)
    have hr1 : (1 - l) * (ε / 2 * (ρ₂ * u₂ ^ 2)) = (ε / 2) * (b * u₂ ^ 2) := by dsimp only [b]; ring
    have hr2 : (1 - l) * (radialCap ρ₂ u₂ - 1 / (4 * Real.log 2) * (ρ₂ * u₂ ^ 2)) =
        (1 - l) * radialCap ρ₂ u₂ - (1 / (4 * Real.log 2)) * (b * u₂ ^ 2) := by dsimp only [b]; ring
    linarith only [this, hr1, hr2]
  have hεbar : (ε / 2) * (ρbar * ubar ^ 2) ≤ (ε / 2) * (a * u₁ ^ 2 + b * u₂ ^ 2) :=
    mul_le_mul_of_nonneg_left hbar_sq_le (by linarith)
  have hlin_comb : (1 / (4 * Real.log 2)) * (a * u₁ ^ 2 + b * u₂ ^ 2 - ρbar * ubar ^ 2) =
      (1 / (4 * Real.log 2)) * (a * u₁ ^ 2) + (1 / (4 * Real.log 2)) * (b * u₂ ^ 2) -
      (1 / (4 * Real.log 2)) * (ρbar * ubar ^ 2) := by ring
  rw [← halg, hlin_comb, abs_le]
  constructor
  · linarith only [h1l, h2l, h3.2, hεbar]
  · linarith only [h1r, h2r, h3.1, hεbar]

/-- **Theorem 4(3) Part B (Strict hypotenuse-regime convexity along any non-radial chord):**
For any fixed `ρ₁, ρ₂ ∈ (0, 1]`, `λ ∈ (0, 1)`, and distinct `v₁, v₂ ≥ 0`, strict joint convexity
holds at `u₁ = ε v₁`, `u₂ = ε v₂` for all sufficiently small `ε > 0`. -/
theorem thm4_hypotenuse_strict_convexity {ρ₁ ρ₂ l v₁ v₂ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ ≤ 1)
    (hl0 : 0 < l) (hl1 : l < 1) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hne : v₁ ≠ v₂) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let a := l * ρ₁
      let b := (1 - l) * ρ₂
      let ρbar := a + b
      let ubar := (a * (ε * v₁) + b * (ε * v₂)) / (a + b)
      radialCap ρbar ubar < l * radialCap ρ₁ (ε * v₁) + (1 - l) * radialCap ρ₂ (ε * v₂) := by
  set a := l * ρ₁
  set b := (1 - l) * ρ₂
  have ha_pos : 0 < a := mul_pos hl0 hρ₁0
  have hb_pos : 0 < b := mul_pos (by linarith) hρ₂0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiff_pos : 0 < (v₁ - v₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hdenom_pos : 0 < a * v₁ ^ 2 + b * v₂ ^ 2 := by
    by_cases hv10 : v₁ = 0
    · have hv2_ne : v₂ ≠ 0 := by intro h; exact hne (hv10.trans h.symm)
      have hv2_pos : 0 < v₂ := lt_of_le_of_ne hv₂ hv2_ne.symm
      rw [hv10]; positivity
    · have hv1_pos : 0 < v₁ := lt_of_le_of_ne hv₁ (Ne.symm hv10)
      nlinarith [sq_pos_of_pos hv1_pos, sq_nonneg v₂]
  set η : ℝ := (a * b / (8 * (a + b) * Real.log 2)) * (v₁ - v₂) ^ 2 / (a * v₁ ^ 2 + b * v₂ ^ 2)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨u₀, hu₀_pos, hgap⟩ := thm4_hypotenuse_jensen_gap η hη_pos
  set Mv := max v₁ v₂ + 1
  have hMv_pos : 0 < Mv := by dsimp only [Mv]; linarith [le_max_left v₁ v₂]
  refine ⟨u₀ / Mv, div_pos hu₀_pos hMv_pos, fun ε hε0 hε_le => ?_⟩
  have hu₁_le : ε * v₁ ≤ u₀ := by
    have h1 : v₁ ≤ Mv := by dsimp only [Mv]; linarith [le_max_left v₁ v₂]
    calc ε * v₁ ≤ (u₀ / Mv) * Mv := mul_le_mul hε_le h1 hv₁ (le_of_lt (div_pos hu₀_pos hMv_pos))
      _ = u₀ := div_mul_cancel₀ u₀ (ne_of_gt hMv_pos)
  have hu₂_le : ε * v₂ ≤ u₀ := by
    have h1 : v₂ ≤ Mv := by dsimp only [Mv]; linarith [le_max_right v₁ v₂]
    calc ε * v₂ ≤ (u₀ / Mv) * Mv := mul_le_mul hε_le h1 hv₂ (le_of_lt (div_pos hu₀_pos hMv_pos))
      _ = u₀ := div_mul_cancel₀ u₀ (ne_of_gt hMv_pos)
  have h := hgap ρ₁ ρ₂ (ε * v₁) (ε * v₂) l hρ₁0 hρ₁1 hρ₂0 hρ₂1 (by positivity) hu₁_le
    (by positivity) hu₂_le hl0 hl1
  have hlo := (abs_le.mp h).1
  have hmain_eq : (a * b / (4 * (a + b) * Real.log 2)) * (ε * v₁ - ε * v₂) ^ 2 =
      2 * (η * (a * (ε * v₁) ^ 2 + b * (ε * v₂) ^ 2)) := by
    dsimp only [η]
    have hne1 : a * v₁ ^ 2 + b * v₂ ^ 2 ≠ 0 := ne_of_gt hdenom_pos
    have hne2 : a + b ≠ 0 := by linarith
    have hne3 : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp; ring
  have herr_pos : 0 < η * (a * (ε * v₁) ^ 2 + b * (ε * v₂) ^ 2) := by
    have h1 : a * (ε * v₁) ^ 2 + b * (ε * v₂) ^ 2 = ε ^ 2 * (a * v₁ ^ 2 + b * v₂ ^ 2) := by ring
    rw [h1]; positivity
  dsimp only [a, b] at hlo hmain_eq herr_pos ⊢
  linarith

/-! ### 8. Lemma 3 eq. (22): Radial Limit Asymptotic `L(u) / u^2 → 1 / (4 ln 2)` -/

/-- **Lemma 3 eq. (22):** `radialLimit u / u^2 → 1 / (4 * Real.log 2)` as `u ↓ 0`. -/
theorem lem3_radialLimit_asymp :
    Tendsto (fun u : ℝ => radialLimit u / u ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / (4 * Real.log 2))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨u₀, hu₀_pos, hcap⟩ := thm4_high_repl_cap (ε / 2) (by linarith)
  refine ⟨min u₀ 1, lt_min hu₀_pos zero_lt_one, fun u hu_pos hdist => ?_⟩
  rw [Set.mem_Ioi] at hu_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hdist
  have hu_le : u ≤ u₀ := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have hu1 : u ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  have hlim := radialLimit_tendsto (le_of_lt hu_pos) hu1
  have hlim_div : Tendsto (fun ρ : ℝ => (radialCap ρ u / ρ) / u ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (radialLimit u / u ^ 2)) :=
    hlim.div_const (u ^ 2)
  have hle_ev : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      1 / (4 * Real.log 2) - ε / 2 ≤ (radialCap ρ u / ρ) / u ^ 2 ∧
      (radialCap ρ u / ρ) / u ^ 2 ≤ 1 / (4 * Real.log 2) + ε / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    have h1 := hcap u hu_pos hu_le ρ hρ.1 (le_of_lt hρ.2)
    rw [div_div]
    have h2 := abs_le.mp h1
    constructor <;> linarith
  have hlo : 1 / (4 * Real.log 2) - ε / 2 ≤ radialLimit u / u ^ 2 :=
    ge_of_tendsto hlim_div (hle_ev.mono fun _ h => h.1)
  have hhi : radialLimit u / u ^ 2 ≤ 1 / (4 * Real.log 2) + ε / 2 :=
    le_of_tendsto hlim_div (hle_ev.mono fun _ h => h.2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### 9. Theorem 5(3): Unconditional Verification of `(TI)` at `(0, 0)` and Near `E` -/

/-- **Theorem 5(3) Part A:** `(TI)` holds unconditionally at `p = (0, 0)`:
for every `λ ∈ [0, 1]`, `C_IDS(0, 1 - λ) ≤ λ * C_IDS(0, 0)`. -/
theorem thm5_TI_at_origin {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    idsCapacity 0 (1 - l) ≤ l * idsCapacity 0 0 := by
  have h1 := idsCapacity_le_keepProb (le_refl 0) (by linarith : 0 ≤ 1 - l) (by linarith)
  have h0 : idsCapacity 0 0 = 1 := by
    have hup := idsCapacity_le_keepProb (le_refl 0) (le_refl 0) (by norm_num)
    have hlo : 1 ≤ idsCapacity 0 0 := by
      have hmi1 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ idsMaxMI 0 0 n := by
        intro n _
        have hP := idsMI_le_idsMaxMI (le_refl 0) (le_refl 0) (by norm_num) n ProbDist.uniform
        have huni := idsMI_uniform_eq_universal (le_refl 0) (le_refl 0) (by norm_num) n
        have hlen_nn : 0 ≤ lengthEntropy 0 0 (le_refl 0) (le_refl 0) (by norm_num) n :=
          shannonEntropy_nonneg _
        have hce_nn : 0 ≤ condEditEntropy 0 0 (le_refl 0) (le_refl 0) (by norm_num) n ProbDist.uniform :=
          condEntropy_nonneg _
        have htern0 : ternaryEntropy 0 0 = 0 := by
          unfold ternaryEntropy negPLogP log2; norm_num
        rw [huni, htern0] at hP
        linarith
      exact ge_of_tendsto (idsCapacity_eq_tendsto (le_refl 0) (le_refl 0) (by norm_num))
        (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
          rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)), one_mul]
          exact hmi1 n hn⟩)
    linarith
  rw [h0]; linarith

/-- **Theorem 5(3) Part B (Strict near-edge zero-edge chord convexity):**
For every `λ₁ ∈ (0, 1)` and `h₀ ∈ (0, 1]`, there exists `u₀ > 0` such that strict Jensen holds
on every chord from any `p = (p_d, p_i) ∈ Δ` with `p_d < 1` and `0 < u_p ≤ u₀` to any
`h = (1 - h_i, h_i) ∈ E` with `h_i ≥ h₀` and every weight `λ ∈ (0, λ₁]`. -/
theorem thm5_near_edge_strict_convexity {l₁ h₀ : ℝ} (hl₁0 : 0 < l₁) (hl₁1 : l₁ < 1)
    (hh₀0 : 0 < h₀) (_hh₀1 : h₀ ≤ 1) :
    ∃ u₀ > 0, ∀ (pd pi hi l : ℝ),
      0 ≤ pd → pd < 1 → 0 ≤ pi → pd + pi < 1 →
      (1 - pd - pi) / (1 - pd) ≤ u₀ →
      h₀ ≤ hi → hi ≤ 1 →
      0 < l → l ≤ l₁ →
      idsCapacity (l * pd + (1 - l) * (1 - hi)) (l * pi + (1 - l) * hi) <
        l * idsCapacity pd pi + (1 - l) * idsCapacity (1 - hi) hi := by
  set c : ℝ := (1 - l₁) * h₀
  have hc_pos : 0 < c := mul_pos (by linarith) hh₀0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set η : ℝ := c / (8 * (1 + c) * Real.log 2)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨u₀, hu₀_pos, hgap⟩ := thm4_hypotenuse_jensen_gap η hη_pos
  refine ⟨u₀, hu₀_pos, fun pd pi hi l hpd0 hpd1 hpi0 hsum hu_le hhi0 hhi1 hl0 hll₁ => ?_⟩
  set ρp : ℝ := 1 - pd
  set up : ℝ := (1 - pd - pi) / (1 - pd)
  have hρp0 : 0 < ρp := by dsimp only [ρp]; linarith
  have hρp1 : ρp ≤ 1 := by dsimp only [ρp]; linarith
  have hup0 : 0 < up := div_pos (by linarith) hρp0
  have hhi_pos : 0 < hi := lt_of_lt_of_le hh₀0 hhi0
  have hl_lt1 : l < 1 := lt_of_le_of_lt hll₁ hl₁1
  have h := hgap ρp hi up 0 l hρp0 hρp1 hhi_pos hhi1 (le_of_lt hup0) hu_le
    (le_refl 0) (le_of_lt hu₀_pos) hl0 hl_lt1
  have hlo := (abs_le.mp h).1
  have hcap_p : radialCap ρp up = idsCapacity pd pi := by
    unfold radialCap; congr 1
    · dsimp only [ρp]; ring
    · dsimp only [ρp, up]; have hne : 1 - pd ≠ 0 := ne_of_gt hρp0; field_simp; ring
  have hcap_h : radialCap hi 0 = idsCapacity (1 - hi) hi := by
    unfold radialCap; congr 1; ring
  have hcap_bar : radialCap (l * ρp + (1 - l) * hi) ((l * ρp * up + (1 - l) * hi * 0) / (l * ρp + (1 - l) * hi)) =
      idsCapacity (l * pd + (1 - l) * (1 - hi)) (l * pi + (1 - l) * hi) := by
    unfold radialCap; congr 1
    · dsimp only [ρp]; ring
    · dsimp only [ρp, up]
      have hne1 : 1 - pd ≠ 0 := ne_of_gt hρp0
      have hne2 : l * (1 - pd) + (1 - l) * hi ≠ 0 := by positivity
      field_simp; ring
  rw [hcap_p, hcap_h, hcap_bar] at hlo
  set a : ℝ := l * ρp
  set b : ℝ := (1 - l) * hi
  have ha_pos : 0 < a := mul_pos hl0 hρp0
  have ha_le1 : a ≤ 1 := by dsimp only [a]; nlinarith
  have hb_ge_c : c ≤ b := by dsimp only [b, c]; nlinarith
  have hratio : c / (1 + c) ≤ b / (a + b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmain_ge : 2 * (η * (a * up ^ 2 + b * 0 ^ 2)) ≤
      (a * b / (4 * (a + b) * Real.log 2)) * (up - 0) ^ 2 := by
    have h1 : (a * b / (4 * (a + b) * Real.log 2)) * (up - 0) ^ 2 =
        (b / (a + b)) * (a * up ^ 2 / (4 * Real.log 2)) := by
      have hne1 : a + b ≠ 0 := by positivity
      have hne2 : Real.log 2 ≠ 0 := ne_of_gt hlog2
      field_simp; ring
    have h2 : 2 * (η * (a * up ^ 2 + b * 0 ^ 2)) =
        (c / (1 + c)) * (a * up ^ 2 / (4 * Real.log 2)) := by
      dsimp only [η]
      have hne1 : 1 + c ≠ 0 := by positivity
      have hne2 : Real.log 2 ≠ 0 := ne_of_gt hlog2
      field_simp; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  have herr_pos : 0 < η * (a * up ^ 2 + b * 0 ^ 2) := by
    rw [zero_pow (by norm_num), mul_zero, add_zero]; positivity
  dsimp only [a, b] at hmain_ge herr_pos
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
