import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Comparison

/-!
# Lemma 1 (zero form) in Core's operational model

`secretKeyCapacity_eq_zero_of_certificate`: a less-noisy decoupling certificate gives
`secretKeyCapacity P = 0`.

Pipeline (for one protocol of Core's `secretKeyCapacity`):
1. Core's secrecy term `H(K_A | Zⁿ, T)` equals the conditional entropy in the all-`Z` world, and
   then in the all-`Z` world over the common alphabet `Z ⊕ J`.
2. Support-restricted hybrid tensorization: `H(K_A | Zⁿ, T) ≤ H(K_A | Jⁿ, T)`.
3. Under `J` the joint mass of `(K_A, K_B)` given `(Jⁿ, T)` is a product, so
   `H(K_A | Jⁿ, T) = H(K_A | Jⁿ, T, K_B) ≤ H(K_A | K_B) ≤ 1 + P_e log₂ kK` (Fano).
4. With the secrecy and error criteria, `log₂ kK ≤ nε + 1 + ε log₂ kK`, so every achievable
   rate is `0`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Embedding both channels into `Z ⊕ J` -/

section Embed

variable {S Z J : Type*} [Fintype S] [Fintype Z] [Fintype J]

/-- `W` viewed as a channel into `Z ⊕ J`. -/
def dmcInl (W : DMC S Z) : DMC S (Z ⊕ J) where
  trans s := Sum.elim (W.trans s) (fun _ => 0)
  nonneg s o := by cases o <;> simp [W.nonneg]
  sum_one s := by simp [Fintype.sum_sum_type, W.sum_one]

/-- `V` viewed as a channel into `Z ⊕ J`. -/
def dmcInr (V : DMC S J) : DMC S (Z ⊕ J) where
  trans s := Sum.elim (fun _ => 0) (V.trans s)
  nonneg s o := by cases o <;> simp [V.nonneg]
  sum_one s := by simp [Fintype.sum_sum_type, V.sum_one]

lemma colsum_inl {K : Type*} [Fintype K] (W : DMC S Z) (P : K → S → ℝ) :
    ∑ o : Z ⊕ J, colEnt (fun k => ∑ s, P k s * (dmcInl (J := J) W).trans s o) =
      ∑ z, colEnt (fun k => ∑ s, P k s * W.trans s z) := by
  rw [Fintype.sum_sum_type]
  simp only [dmcInl, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_zero (fun j _ => colEnt_zero), add_zero]

lemma colsum_inr {K : Type*} [Fintype K] (V : DMC S J) (P : K → S → ℝ) :
    ∑ o : Z ⊕ J, colEnt (fun k => ∑ s, P k s * (dmcInr (Z := Z) V).trans s o) =
      ∑ j, colEnt (fun k => ∑ s, P k s * V.trans s j) := by
  rw [Fintype.sum_sum_type]
  simp only [dmcInr, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_zero (fun z _ => colEnt_zero), zero_add]

/-- The pair of embedded channels: `true ↦ W`, `false ↦ V`. -/
def embW (W : DMC S Z) (V : DMC S J) : Bool → DMC S (Z ⊕ J) :=
  fun b => cond b (dmcInl W) (dmcInr V)

/-- Conditional entropy in the all-`W` world is unchanged by embedding into `Z ⊕ J`. -/
lemma ivskHC_embed {Ω K F : Type*} [Fintype Ω] [Fintype K] [Fintype F] {n : ℕ}
    (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : DMC S Z) (V : DMC S J) (κ : Ω → K)
    (φ : Ω → F) :
    ivskHC μ src (fun _ => W) κ φ (fun _ => true) =
      ivskHC μ src (embW W V) κ φ (fun _ => true) := by
  classical
  rw [ivskHC_eq, ivskHC_eq]
  refine Fintype.sum_of_injective (fun o i => (Sum.inl (o i) : Z ⊕ J)) ?_ _ _ ?_ ?_
  · intro o o' h
    funext i
    exact Sum.inl_injective (congrFun h i)
  · intro o ho
    have hex : ∃ i, ∀ z, o i ≠ Sum.inl z := by
      by_contra hcon
      push_neg at hcon
      choose g hg using hcon
      exact ho ⟨g, funext fun i => (hg i).symm⟩
    obtain ⟨i, hi⟩ := hex
    obtain ⟨j, hj⟩ : ∃ j, o i = Sum.inr j := by
      cases h : o i with
      | inl z => exact absurd h (hi z)
      | inr j => exact ⟨j, rfl⟩
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [colEnt_congr (w := fun _ => (0 : ℝ)) (fun k => ?_), colEnt_zero]
    unfold ivskCol
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [embW, dmcInl, hj]), mul_zero]
    · rfl
  · intro o
    rfl

end Embed

/-! ## Generic protocol world -/

section Protocol

variable {X Y O : Type*} [Fintype X] [Fintype Y] [Fintype O]

/-- The `n`-fold i.i.d. law. -/
def iidLaw {S : Type*} [Fintype S] (p0 : ProbDist S) (n : ℕ) : ProbDist (Fin n → S) where
  pmf s := ∏ i, p0.pmf (s i)
  nonneg s := Finset.prod_nonneg fun i _ => p0.nonneg _
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => p0.sum_one

/-- `(Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y)`. -/
def skrPair (n : ℕ) : (Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y) where
  toFun p := fun i => (p.1 i, p.2 i)
  invFun s := (fun i => (s i).1, fun i => (s i).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {n r kK kM kRA kRB : ℕ} (p0 : ProbDist (X × Y)) (Pa : ProbDist (Fin kRA))
  (Pb : ProbDist (Fin kRB))
  (aliceMsg : (t : ℕ) → (Fin n → X) → Fin kRA → (Fin t → Fin kM) → Fin kM)
  (bobMsg : (t : ℕ) → (Fin n → Y) → Fin kRB → (Fin t → Fin kM) → Fin kM)
  (keyA : (Fin n → X) → Fin kRA → (Fin r → Fin kM) → Fin kK)
  (keyB : (Fin n → Y) → Fin kRB → (Fin r → Fin kM) → Fin kK)

/-- The world law of `(Xⁿ Yⁿ, R_A, R_B)`. -/
noncomputable def skrMu : ProbDist ((Fin n → X × Y) × Fin kRA × Fin kRB) :=
  (iidLaw p0 n).prod (Pa.prod Pb)

/-- The transcript as a function of the world. -/
def skrTr (r : ℕ) (ω : (Fin n → X × Y) × Fin kRA × Fin kRB) : Fin r → Fin kM :=
  publicDiscussionTranscript aliceMsg bobMsg (fun i => (ω.1 i).1) (fun i => (ω.1 i).2)
    ω.2.1 ω.2.2 r

/-- Alice's key. -/
def skrKA (ω : (Fin n → X × Y) × Fin kRA × Fin kRB) : Fin kK :=
  keyA (fun i => (ω.1 i).1) ω.2.1 (skrTr aliceMsg bobMsg r ω)

/-- Bob's key. -/
def skrKB (ω : (Fin n → X × Y) × Fin kRA × Fin kRB) : Fin kK :=
  keyB (fun i => (ω.1 i).2) ω.2.2 (skrTr aliceMsg bobMsg r ω)

/-- **Exact factorization** under a rank-one (decoupling) channel `Wb false`. -/
lemma skr_factor (Wb : Bool → DMC (X × Y) O) (α : X → O → ℝ) (β : Y → O → ℝ)
    (hα : ∀ x o, 0 ≤ α x o) (hβ : ∀ y o, 0 ≤ β y o)
    (hrank : ∀ x y o, p0.pmf (x, y) * (Wb false).trans (x, y) o = α x o * β y o)
    (o : Fin n → O) (f : Fin r → Fin kM) :
    ∃ gA gB : Fin kK → ℝ, (∀ k, 0 ≤ gA k) ∧ (∀ k', 0 ≤ gB k') ∧ ∀ k k',
      ((ivskWorld (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (fun _ => false)).map
        (fun p => (skrKA aliceMsg bobMsg keyA p.1, (p.2, (skrTr aliceMsg bobMsg r p.1,
          skrKB aliceMsg bobMsg keyB p.1))))).pmf (k, (o, (f, k'))) = gA k * gB k' := by
  classical
  obtain ⟨A, B, hAB⟩ := ivsk_transcript_rect aliceMsg bobMsg r f
  refine ⟨fun k => ∑ x : Fin n → X, ∑ ra : Fin kRA,
      if A x ra ∧ keyA x ra f = k then (∏ i, α (x i) (o i)) * Pa.pmf ra else 0,
    fun k' => ∑ y : Fin n → Y, ∑ rb : Fin kRB,
      if B y rb ∧ keyB y rb f = k' then (∏ i, β (y i) (o i)) * Pb.pmf rb else 0,
    ?_, ?_, ?_⟩
  · intro k
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ra _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => hα _ _) (Pa.nonneg _)
    · exact le_rfl
  · intro k'
    refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun rb _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => hβ _ _) (Pb.nonneg _)
    · exact le_rfl
  · intro k k'
    refine Eq.trans (ivskWorld_map_pmf _ _ _ _ (skrKA aliceMsg bobMsg keyA)
      (fun ω => (skrTr aliceMsg bobMsg r ω, skrKB aliceMsg bobMsg keyB ω)) k o (f, k')) ?_
    beta_reduce
    rw [← ivsk_sum_rect]
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ((skrPair n).sum_comp _).symm ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => ?_
    have hiff : (keyA x ra (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r) = k ∧
        (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r,
          keyB y rb (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r)) = (f, k')) ↔
        (A x ra ∧ keyA x ra f = k) ∧ (B y rb ∧ keyB y rb f = k') := by
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hab := (hAB x y ra rb).1 h2
        rw [h2] at h1 h3
        exact ⟨⟨hab.1, h1⟩, ⟨hab.2, h3⟩⟩
      · rintro ⟨⟨hA, h1⟩, ⟨hB, h3⟩⟩
        have h2 := (hAB x y ra rb).2 ⟨hA, hB⟩
        rw [h2]
        exact ⟨h1, rfl, h3⟩
    have hmass : (∏ i, p0.pmf (x i, y i)) * (Pa.pmf ra * Pb.pmf rb) *
        ∏ i, (Wb false).trans (x i, y i) (o i) =
        ((∏ i, α (x i) (o i)) * Pa.pmf ra) * ((∏ i, β (y i) (o i)) * Pb.pmf rb) := by
      calc (∏ i, p0.pmf (x i, y i)) * (Pa.pmf ra * Pb.pmf rb) *
            ∏ i, (Wb false).trans (x i, y i) (o i)
          = (∏ i, (p0.pmf (x i, y i) * (Wb false).trans (x i, y i) (o i))) *
              (Pa.pmf ra * Pb.pmf rb) := by rw [Finset.prod_mul_distrib]; ring
        _ = _ := by simp only [hrank, Finset.prod_mul_distrib]; ring
    exact ivsk_ite_rect hiff hmass

/-- **Conditional independence given `(Jⁿ, T)`.** -/
lemma skr_CI (Wb : Bool → DMC (X × Y) O) (α : X → O → ℝ) (β : Y → O → ℝ)
    (hα : ∀ x o, 0 ≤ α x o) (hβ : ∀ y o, 0 ≤ β y o)
    (hrank : ∀ x y o, p0.pmf (x, y) * (Wb false).trans (x, y) o = α x o * β y o) :
    ivskHC (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (skrKA aliceMsg bobMsg keyA)
      (skrTr aliceMsg bobMsg r) (fun _ => false) =
    condEntropy ((ivskWorld (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (fun _ => false)).map
      (fun p => (skrKA aliceMsg bobMsg keyA p.1, (p.2, (skrTr aliceMsg bobMsg r p.1,
        skrKB aliceMsg bobMsg keyB p.1))))) := by
  rw [ivskHC_eq, ivsk_condEntropy_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨gA, gB, hA, hB, hfac⟩ :=
    skr_factor p0 Pa Pb aliceMsg bobMsg keyA keyB Wb α β hα hβ hrank o f
  have hL : ivskCol (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (skrKA aliceMsg bobMsg keyA)
      (skrTr aliceMsg bobMsg r) (fun _ => false) o f = fun k => ∑ k', gA k * gB k' := by
    funext k
    rw [ivskCol_marg _ _ _ _ (skrKB aliceMsg bobMsg keyB)]
    exact Finset.sum_congr rfl fun k' _ => hfac k k'
  rw [hL]
  simp only [hfac]
  exact (ivsk_colEnt_product gA gB hA hB).symm

/-- **Conditioning and Fano.** -/
lemma skr_fano (Wb : Bool → DMC (X × Y) O) (hkK : 0 < kK) :
    condEntropy ((ivskWorld (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (fun _ => false)).map
      (fun p => (skrKA aliceMsg bobMsg keyA p.1, (p.2, (skrTr aliceMsg bobMsg r p.1,
        skrKB aliceMsg bobMsg keyB p.1))))) ≤
    1 + (∑ ω, if skrKB aliceMsg bobMsg keyB ω ≠ skrKA aliceMsg bobMsg keyA ω then
      (skrMu p0 Pa Pb).pmf ω else 0) * log2 (kK : ℝ) := by
  set Wd := ivskWorld (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (fun _ => false) with hWd
  have h1 := condEntropy_le_map_right (Wd.map (fun p => (skrKA aliceMsg bobMsg keyA p.1,
    (p.2, (skrTr aliceMsg bobMsg r p.1, skrKB aliceMsg bobMsg keyB p.1)))))
    (fun c => c.2.2)
  rw [map_comp_eq] at h1
  have h2 : Wd.map ((Prod.map id (fun c : (Fin n → O) × (Fin r → Fin kM) × Fin kK => c.2.2)) ∘
      (fun p => (skrKA aliceMsg bobMsg keyA p.1, (p.2, (skrTr aliceMsg bobMsg r p.1,
        skrKB aliceMsg bobMsg keyB p.1))))) =
      Wd.map (fun p => (skrKA aliceMsg bobMsg keyA p.1, skrKB aliceMsg bobMsg keyB p.1)) := rfl
  rw [h2] at h1
  have : Nonempty (Fin kK) := ⟨⟨0, hkK⟩⟩
  have h3 := fano_inequality_card
    (Wd.map (fun p => (skrKA aliceMsg bobMsg keyA p.1, skrKB aliceMsg bobMsg keyB p.1))) id
  rw [Fintype.card_fin] at h3
  have e1 : estErrorProb
      (Wd.map (fun p => (skrKA aliceMsg bobMsg keyA p.1, skrKB aliceMsg bobMsg keyB p.1))) id =
      ∑ ω, if skrKB aliceMsg bobMsg keyB ω ≠ skrKA aliceMsg bobMsg keyA ω then
        (skrMu p0 Pa Pb).pmf ω else 0 := by
    rw [ivsk_estErr_map]
    exact ivskWorld_sum_ite _ _ _ _
      (fun ω => skrKB aliceMsg bobMsg keyB ω ≠ skrKA aliceMsg bobMsg keyA ω)
  have hpe0 := estErrorProb_nonneg
    (Wd.map (fun p => (skrKA aliceMsg bobMsg keyA p.1, skrKB aliceMsg bobMsg keyB p.1))) id
  have hpe1 := estErrorProb_le_one
    (Wd.map (fun p => (skrKA aliceMsg bobMsg keyA p.1, skrKB aliceMsg bobMsg keyB p.1))) id
  have hb := Known.binaryEntropy_le_one hpe0 hpe1
  rw [e1] at h3 hb
  linarith

/-- **World converse.** If `Wb true` is less noisy than `Wb false` on the support of `p0` and
    `Wb false` decouples `p0`, then `H(K_A | O_trueⁿ, T) ≤ 1 + P_e log₂ kK`. -/
theorem skr_world_converse (Wb : Bool → DMC (X × Y) O) (hkK : 0 < kK)
    (hLN : ∀ P : Fin kK → X × Y → ℝ, (∀ k s, 0 ≤ P k s) → (∀ k s, ¬ 0 < p0.pmf s → P k s = 0) →
      ∑ a, colEnt (fun k => ∑ s, P k s * (Wb true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, P k s * (Wb false).trans s a))
    (α : X → O → ℝ) (β : Y → O → ℝ) (hα : ∀ x o, 0 ≤ α x o) (hβ : ∀ y o, 0 ≤ β y o)
    (hrank : ∀ x y o, p0.pmf (x, y) * (Wb false).trans (x, y) o = α x o * β y o) :
    ivskHC (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (skrKA aliceMsg bobMsg keyA)
      (skrTr aliceMsg bobMsg r) (fun _ => true) ≤
    1 + (∑ ω, if skrKB aliceMsg bobMsg keyB ω ≠ skrKA aliceMsg bobMsg keyA ω then
      (skrMu p0 Pa Pb).pmf ω else 0) * log2 (kK : ℝ) := by
  have hsupp : ∀ (ω : (Fin n → X × Y) × Fin kRA × Fin kRB) i,
      ¬ 0 < p0.pmf (ω.1 i) → (skrMu p0 Pa Pb).pmf ω = 0 := by
    intro ω i hi
    have h0 : p0.pmf (ω.1 i) = 0 := le_antisymm (not_lt.mp hi) (p0.nonneg _)
    show (∏ j, p0.pmf (ω.1 j)) * (Pa.pmf ω.2.1 * Pb.pmf ω.2.2) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  have hH := skrHC_mono (skrMu p0 Pa Pb) (fun ω => ω.1) Wb (skrKA aliceMsg bobMsg keyA)
    (skrTr aliceMsg bobMsg r) (fun s => 0 < p0.pmf s) hsupp hLN
  rw [skr_CI p0 Pa Pb aliceMsg bobMsg keyA keyB Wb α β hα hβ hrank] at hH
  exact hH.trans (skr_fano p0 Pa Pb aliceMsg bobMsg keyA keyB Wb hkK)

end Protocol

/-! ## From the decoupling identity to a rank-one factorization -/

section RankOne

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

/-- `X ⊥ Y | J` gives `P_XY(x, y) V(j | x, y) = α(x, j) β(y, j)` with `α, β ≥ 0`. -/
theorem isDecoupling_rankOne {P : ProbDist (X × Y × Z)} {V : DMC (X × Y) J}
    (h : IsDecoupling P V) :
    ∃ (α : X → J → ℝ) (β : Y → J → ℝ), (∀ x j, 0 ≤ α x j) ∧ (∀ y j, 0 ≤ β y j) ∧
      ∀ x y j, certJoint P V x y j = α x j * β y j := by
  classical
  let T : J → ℝ := fun j => ∑ x', ∑ y', certJoint P V x' y' j
  refine ⟨fun x j => ∑ y', certJoint P V x y' j,
    fun y j => if T j = 0 then 0 else (∑ x', certJoint P V x' y j) / T j, ?_, ?_, ?_⟩
  · intro x j; exact Finset.sum_nonneg fun y' _ => certJoint_nonneg P V x y' j
  · intro y j
    have hT : 0 ≤ T j := Finset.sum_nonneg fun x' _ =>
      Finset.sum_nonneg fun y' _ => certJoint_nonneg P V x' y' j
    dsimp only
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun x' _ => certJoint_nonneg P V x' y j) hT
  · intro x y j
    by_cases hT : T j = 0
    · simp only [hT, if_true, mul_zero]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => Finset.sum_nonneg fun y' _ =>
        certJoint_nonneg P V x' y' j)).1 hT x (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => certJoint_nonneg P V x y' j)).1 h1 y
        (Finset.mem_univ _)
    · simp only [hT, if_false]
      have hd := h x y j
      rw [mul_div_assoc', eq_div_iff hT]
      exact hd

/-- The embedded certificate channel is rank one on every output of `Z ⊕ J`. -/
theorem embW_rankOne {P : ProbDist (X × Y × Z)} {W : DMC (X × Y) Z} {V : DMC (X × Y) J}
    (h : IsDecoupling P V) :
    ∃ (α : X → Z ⊕ J → ℝ) (β : Y → Z ⊕ J → ℝ), (∀ x o, 0 ≤ α x o) ∧ (∀ y o, 0 ≤ β y o) ∧
      ∀ x y o, (pxyDist P).pmf (x, y) * (embW W V false).trans (x, y) o = α x o * β y o := by
  obtain ⟨α, β, hα, hβ, hr⟩ := isDecoupling_rankOne h
  refine ⟨fun x => Sum.elim (fun _ => 0) (α x), fun y => Sum.elim (fun _ => 0) (β y), ?_, ?_, ?_⟩
  · intro x o; cases o <;> simp [hα]
  · intro y o; cases o <;> simp [hβ]
  · intro x y o
    cases o with
    | inl z => simp [embW, dmcInr]
    | inr j => simpa [embW, dmcInr, certJoint, pxyDist] using hr x y j

end RankOne

/-! ## Core transport and the zero-capacity theorem -/

section Core

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

/-- `(Fin n → X × Y × Z) × R_A × R_B ≃ ((Fin n → X × Y) × R_A × R_B) × (Fin n → Z)`. -/
def skrSplit (n kRA kRB : ℕ) :
    (Fin n → X × Y × Z) × Fin kRA × Fin kRB ≃
      ((Fin n → X × Y) × Fin kRA × Fin kRB) × (Fin n → Z) where
  toFun w := ((fun i => ((w.1 i).1, (w.1 i).2.1), w.2.1, w.2.2), fun i => (w.1 i).2.2)
  invFun p := ((fun i => ((p.1.1 i).1, (p.1.1 i).2, p.2 i)), p.1.2.1, p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (P : ProbDist (X × Y × Z)) (W : DMC (X × Y) Z) {n r kK kM kRA kRB : ℕ}
  (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB))
  (aliceMsg : (t : ℕ) → (Fin n → X) → Fin kRA → (Fin t → Fin kM) → Fin kM)
  (bobMsg : (t : ℕ) → (Fin n → Y) → Fin kRB → (Fin t → Fin kM) → Fin kM)
  (keyA : (Fin n → X) → Fin kRA → (Fin r → Fin kM) → Fin kK)
  (keyB : (Fin n → Y) → Fin kRB → (Fin r → Fin kM) → Fin kK)

/-- Core's `fullDist`. -/
noncomputable def skrFull (n kRA kRB : ℕ) (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB)) :
    ProbDist ((Fin n → X × Y × Z) × Fin kRA × Fin kRB) :=
  (sourcePower P n).prod (Pa.prod Pb)

/-- Core's `transOf`. -/
def skrTrW (r : ℕ) (w : (Fin n → X × Y × Z) × Fin kRA × Fin kRB) : Fin r → Fin kM :=
  publicDiscussionTranscript aliceMsg bobMsg (fun i => (w.1 i).1) (fun i => (w.1 i).2.1)
    w.2.1 w.2.2 r

/-- Core's `kAOf`. -/
def skrKAW (w : (Fin n → X × Y × Z) × Fin kRA × Fin kRB) : Fin kK :=
  keyA (fun i => (w.1 i).1) w.2.1 (skrTrW aliceMsg bobMsg r w)

/-- Core's `kBOf`. -/
def skrKBW (w : (Fin n → X × Y × Z) × Fin kRA × Fin kRB) : Fin kK :=
  keyB (fun i => (w.1 i).2.1) w.2.2 (skrTrW aliceMsg bobMsg r w)

lemma skrFull_pmf (hW : IsEveChannel P W) (w : (Fin n → X × Y × Z) × Fin kRA × Fin kRB) :
    (skrFull P n kRA kRB Pa Pb).pmf w =
      (ivskWorld (skrMu (pxyDist P) Pa Pb) (fun ω => ω.1) (fun _ => W) (fun _ => true)).pmf
        (skrSplit n kRA kRB w) := by
  show (∏ i, P.pmf (w.1 i)) * (Pa.pmf w.2.1 * Pb.pmf w.2.2) =
    (∏ i, pxy P ((w.1 i).1, (w.1 i).2.1)) * (Pa.pmf w.2.1 * Pb.pmf w.2.2) *
      ∏ i, W.trans ((w.1 i).1, (w.1 i).2.1) (w.1 i).2.2
  have h : ∀ i, P.pmf (w.1 i) =
      pxy P ((w.1 i).1, (w.1 i).2.1) * W.trans ((w.1 i).1, (w.1 i).2.1) (w.1 i).2.2 :=
    fun i => hW _ _ _
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib]
  ring

/-- **Transport** of Core's secrecy term to the all-`Z` world. -/
lemma skr_transport_sec (hW : IsEveChannel P W) :
    condEntropy ((skrFull P n kRA kRB Pa Pb).map (fun w =>
      (skrKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, skrTrW aliceMsg bobMsg r w)))) =
    ivskHC (skrMu (pxyDist P) Pa Pb) (fun ω => ω.1) (fun _ => W) (skrKA aliceMsg bobMsg keyA)
      (skrTr aliceMsg bobMsg r) (fun _ => true) := by
  unfold ivskHC
  exact ivsk_condEntropy_congr fun x =>
    ivsk_map_pmf_equiv (skrSplit n kRA kRB) _ _ (skrFull_pmf P W Pa Pb hW)
      (fun w => (skrKAW aliceMsg bobMsg keyA w,
        (fun i => (w.1 i).2.2, skrTrW aliceMsg bobMsg r w)))
      (fun p => (skrKA aliceMsg bobMsg keyA p.1, (p.2, skrTr aliceMsg bobMsg r p.1)))
      (fun w => rfl) x

/-- **Transport** of the error probability. -/
lemma skr_transport_err (hW : IsEveChannel P W) :
    (∑ w, if skrKAW aliceMsg bobMsg keyA w ≠ skrKBW aliceMsg bobMsg keyB w then
      (skrFull P n kRA kRB Pa Pb).pmf w else 0) =
    ∑ ω, if skrKB aliceMsg bobMsg keyB ω ≠ skrKA aliceMsg bobMsg keyA ω then
      (skrMu (pxyDist P) Pa Pb).pmf ω else 0 := by
  refine Eq.trans ?_ (Eq.trans ((skrSplit n kRA kRB).sum_comp (fun p =>
    if skrKB aliceMsg bobMsg keyB p.1 ≠ skrKA aliceMsg bobMsg keyA p.1 then
      (ivskWorld (skrMu (pxyDist P) Pa Pb) (fun ω => ω.1) (fun _ => W) (fun _ => true)).pmf p
    else 0))
    (ivskWorld_sum_ite (skrMu (pxyDist P) Pa Pb) (fun ω => ω.1) (fun _ => W) (fun _ => true)
      (fun ω => skrKB aliceMsg bobMsg keyB ω ≠ skrKA aliceMsg bobMsg keyA ω)))
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : skrKAW aliceMsg bobMsg keyA w = skrKBW aliceMsg bobMsg keyB w
  · have h' : ¬ (skrKAW aliceMsg bobMsg keyA w ≠ skrKBW aliceMsg bobMsg keyB w) := not_not.mpr h
    have h'' : ¬ (skrKB aliceMsg bobMsg keyB (skrSplit n kRA kRB w).1 ≠
        skrKA aliceMsg bobMsg keyA (skrSplit n kRA kRB w).1) := not_not.mpr h.symm
    rw [if_neg h', if_neg h'']
  · have h' : skrKAW aliceMsg bobMsg keyA w ≠ skrKBW aliceMsg bobMsg keyB w := h
    have h'' : skrKB aliceMsg bobMsg keyB (skrSplit n kRA kRB w).1 ≠
        skrKA aliceMsg bobMsg keyA (skrSplit n kRA kRB w).1 := fun hh => h hh.symm
    rw [if_pos h', if_pos h'', skrFull_pmf P W Pa Pb hW w]

/-- **The one-protocol converse.** -/
theorem skr_converse (V : DMC (X × Y) J) (hW : IsEveChannel P W)
    (hLN : LessNoisyOn (fun s => 0 < pxy P s) W V) (hD : IsDecoupling P V)
    (hkK : 0 < kK) (ε : ℝ)
    (herr : (∑ w, if skrKAW aliceMsg bobMsg keyA w ≠ skrKBW aliceMsg bobMsg keyB w then
      (skrFull P n kRA kRB Pa Pb).pmf w else 0) ≤ ε)
    (hsec : log2 (kK : ℝ) - condEntropy ((skrFull P n kRA kRB Pa Pb).map (fun w =>
      (skrKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, skrTrW aliceMsg bobMsg r w)))) ≤
      (n : ℝ) * ε) :
    log2 (kK : ℝ) ≤ (n : ℝ) * ε + 1 + ε * log2 (kK : ℝ) := by
  rw [skr_transport_sec P W Pa Pb aliceMsg bobMsg keyA hW,
    ivskHC_embed _ _ W V] at hsec
  obtain ⟨α, β, hα, hβ, hr⟩ := embW_rankOne (W := W) hD
  have hcol : ∀ Q : Fin kK → X × Y → ℝ, (∀ k s, 0 ≤ Q k s) →
      (∀ k s, ¬ 0 < (pxyDist P).pmf s → Q k s = 0) →
      ∑ a, colEnt (fun k => ∑ s, Q k s * (embW W V true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, Q k s * (embW W V false).trans s a) := by
    intro Q hQ hQΩ
    show ∑ a, colEnt (fun k => ∑ s, Q k s * (dmcInl (J := J) W).trans s a) ≤
      ∑ a, colEnt (fun k => ∑ s, Q k s * (dmcInr (Z := Z) V).trans s a)
    rw [colsum_inl, colsum_inr]
    exact lessNoisyOn_column hLN (Fin kK) Q hQ hQΩ
  have hH := skr_world_converse (pxyDist P) Pa Pb aliceMsg bobMsg keyA keyB (embW W V) hkK
    hcol α β hα hβ hr
  rw [← skr_transport_err P W Pa Pb aliceMsg bobMsg keyA keyB hW] at hH
  have hlog : 0 ≤ log2 (kK : ℝ) := by
    unfold log2
    have : (1 : ℝ) ≤ kK := by exact_mod_cast hkK
    exact div_nonneg (Real.log_nonneg this) (Real.log_pos one_lt_two).le
  have hpe := mul_le_mul_of_nonneg_right herr hlog
  linarith

end Core

/-- **Lemma 1 (zero form).** If `P` has a less-noisy decoupling certificate, then
    `S(X; Y ‖ Z) = 0`. -/
theorem secretKeyCapacity_eq_zero_of_certificate {X Y Z J : Type*} [Fintype X] [Fintype Y]
    [Fintype Z] [Fintype J] (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J)
    (hV : IsCertificate P V) : secretKeyCapacity P = 0 := by
  obtain ⟨W, hW, hLN, hD⟩ := hV
  refine le_antisymm ?_ (Real.sSup_nonneg fun _ hR => hR.1)
  refine Real.sSup_nonpos fun R hR => ?_
  by_contra hpos
  push_neg at hpos
  obtain ⟨_, hRall⟩ := hR
  set ε := min (R / 4) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hε2 : ε ≤ R / 4 := min_le_left _ _
  obtain ⟨N, hN⟩ := hRall ε hε0
  set n := max N (⌈8 / R⌉₊ + 1) with hn
  obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, -, -, -, hrate,
    hrest⟩ := hN n (le_max_left _ _)
  have hconv := skr_converse P W Pa Pb aliceMsg bobMsg keyA keyB V hW hLN hD hkK ε
    hrest.1 hrest.2
  have hnge : ((⌈8 / R⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
  have hceil : 8 / R ≤ (⌈8 / R⌉₊ : ℝ) := Nat.le_ceil _
  push_cast at hnge
  have hn_pos : (0 : ℝ) < n := by
    have : 0 ≤ 8 / R := by positivity
    linarith
  have hnR : 8 < (n : ℝ) * R := by
    have h8 : 8 / R < (n : ℝ) := by linarith
    rw [div_lt_iff₀ hpos] at h8
    linarith
  have hL : (n : ℝ) * (R - ε) ≤ log2 (kK : ℝ) := by
    have := hrate
    rw [ge_iff_le, le_div_iff₀ hn_pos] at this
    linarith
  have hL0 : 0 ≤ log2 (kK : ℝ) := by
    have : 0 ≤ (n : ℝ) * (R - ε) := mul_nonneg hn_pos.le (by linarith)
    linarith
  have p1 : 0 ≤ (1 / 2 - ε) * log2 (kK : ℝ) := mul_nonneg (by linarith) hL0
  have p2 : 0 ≤ (R / 4 - ε) * (n : ℝ) := mul_nonneg (by linarith) hn_pos.le
  nlinarith

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
