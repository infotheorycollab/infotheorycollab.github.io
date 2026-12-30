import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.UniversalFieldRep
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Theorem 3: Tightened Depth-0 Bounded-Arity Ceiling (`c_r = C(r - 2, ⌊(r - 2) / 2⌋)`)

This module proves:
- `depth0_arity_ceiling` (Theorem 3): For every integer `r ≥ 2` and every monotone access structure
  `Γ` on `n ≥ 1` participants, the normalized `Γ`-polymatroid
  `f(B) = c_r g_P(B)`, `f(B ∪ {d}) = c_r g_P(B) + (1 - w(B))`
  has `f({p}) = c_r n` for every `p ∈ P` and is locally `r`-group linearly representable over every
  field `F` with `|F| ≥ r` (expressed via `Nonempty (Fin r ↪ F)`, which holds for every infinite
  field and every finite field of cardinality `≥ r`).
- `depth0_arity_barrier`: Any depth-0 proof certifying `σ(Γ) ≥ n^{1 + ε}` (`ε > 0`, `n ≥ 1`) via
  the arity-`r` relaxation (`r ≥ 2`) satisfies `r ≥ 2 + ε log₂ n`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings

/-! ### 1. Depth-0 Constant `c_r` and Normalized `Γ`-Polymatroid -/

/-- The tightened depth-0 bounded-arity constant `c_r = C(r - 2, ⌊(r - 2) / 2⌋)`. -/
def depth0Const (r : ℕ) : ℕ := centralBinom (r - 2)

lemma depth0Const_pos (r : ℕ) : 1 ≤ depth0Const r :=
  Nat.choose_pos (Nat.div_le_self (r - 2) 2)

lemma depth0Const_three : depth0Const 3 = 1 := by decide
lemma depth0Const_four : depth0Const 4 = 2 := by decide
lemma depth0Const_five : depth0Const 5 = 3 := by decide

lemma centralBinom_mono_step (m : ℕ) : centralBinom m ≤ centralBinom (m + 1) := by
  unfold centralBinom
  have h1 : (m + 1) / 2 = m / 2 ∨ (m + 1) / 2 = m / 2 + 1 := by omega
  rcases h1 with h | h
  · rw [h]
    exact Nat.choose_le_choose _ (Nat.le_succ m)
  · rw [h, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

lemma centralBinom_mono {m n : ℕ} (h : m ≤ n) : centralBinom m ≤ centralBinom n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (centralBinom_mono_step _)

lemma depth0Const_le_two_pow (r : ℕ) : depth0Const r ≤ 2 ^ (r - 2) := by
  unfold depth0Const centralBinom
  calc (r - 2).choose ((r - 2) / 2)
      ≤ ∑ k ∈ Finset.range (r - 2 + 1), (r - 2).choose k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self (r - 2) 2)))
    _ = 2 ^ (r - 2) := Nat.sum_range_choose (r - 2)

/-- The depth-0 polymatroid `f(B) = c_r g_P(B)`, `f(B ∪ {d}) = c_r g_P(B) + (1 - w(B))`
    on `Option P` (where `none` is the dealer `d` and `some p` is participant `p`). -/
noncomputable def depth0Polymatroid {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (r : ℕ) : Finset (Option P) → ℝ :=
  (initCopyState Γ).eval (depth0Const r) (DParam []) (lParam [])

lemma depth0Polymatroid_eq_without_dealer {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (r : ℕ) (B : Finset P) :
    depth0Polymatroid Γ r (B.image some) =
      (depth0Const r : ℝ) * (csirmazProfile Finset.univ B : ℝ) := by
  have h := initCopyState_eval_participants Γ (depth0Const r) (DParam []) (lParam []) B
  have hD : DParam [] = 1 := rfl
  have hl : lParam [] = 0 := rfl
  rw [depth0Polymatroid, h, hD, hl]
  congr 1
  have hinter : (B.image (some : P → Option P) ∩ Finset.univ.image some).card = B.card := by
    have heq : B.image (some : P → Option P) ∩ Finset.univ.image some = B.image some :=
      Finset.inter_eq_left.mpr (Finset.image_subset_image (Finset.subset_univ B))
    rw [heq, Finset.card_image_of_injective _ (Option.some_injective P)]
  have huniv : (Finset.univ.image (some : P → Option P)).card = Fintype.card P := by
    rw [Finset.card_image_of_injective _ (Option.some_injective P), Finset.card_univ]
  have hcs : csirmazProfile (Finset.univ.image (some : P → Option P)) (B.image some) =
      csirmazProfile Finset.univ B := by
    simp only [csirmazProfile, Finset.inter_univ, Finset.card_univ, hinter, huniv]
  simp only [predBudget, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
  rw [← csirmazProfile_eq_singletons_add_pairs, hcs]

lemma depth0Polymatroid_eq_with_dealer {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (r : ℕ) (B : Finset P) :
    depth0Polymatroid Γ r (insert none (B.image some)) =
      (depth0Const r : ℝ) * (csirmazProfile Finset.univ B : ℝ) +
        (1 - (Γ.indicator B : ℝ)) := by
  have h := initCopyState_eval_with_dealer Γ (depth0Const r) (DParam []) (lParam []) B
  have hD : DParam [] = 1 := rfl
  have hl : lParam [] = 0 := rfl
  rw [depth0Polymatroid, h, hD, hl]
  congr 2
  have hinter : (B.image (some : P → Option P) ∩ Finset.univ.image some).card = B.card := by
    have heq : B.image (some : P → Option P) ∩ Finset.univ.image some = B.image some :=
      Finset.inter_eq_left.mpr (Finset.image_subset_image (Finset.subset_univ B))
    rw [heq, Finset.card_image_of_injective _ (Option.some_injective P)]
  have huniv : (Finset.univ.image (some : P → Option P)).card = Fintype.card P := by
    rw [Finset.card_image_of_injective _ (Option.some_injective P), Finset.card_univ]
  have hcs : csirmazProfile (Finset.univ.image (some : P → Option P)) (B.image some) =
      csirmazProfile Finset.univ B := by
    simp only [csirmazProfile, Finset.inter_univ, Finset.card_univ, hinter, huniv]
  simp only [predBudget, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
  rw [← csirmazProfile_eq_singletons_add_pairs, hcs]

lemma depth0Polymatroid_isNormalized {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (r : ℕ) :
    IsNormalizedGammaPolymatroid Γ (depth0Polymatroid Γ r) :=
  initCopyState_isNormalizedGammaPolymatroid Γ (depth0Const_pos r) (by simp)

lemma depth0Polymatroid_singleton {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (r : ℕ) (p : P) :
    depth0Polymatroid Γ r {some p} = (depth0Const r : ℝ) * (Fintype.card P : ℝ) := by
  have h := initCopyState_singleton_share Γ (depth0Const r) [] p
  have hD : DParam [] = 1 := rfl
  have hl : lParam [] = 0 := rfl
  have hS : copyCeilingShare (Fintype.card P) [] = Fintype.card P := by
    simp [copyCeilingShare, DParam, MParam, lParam]
  rw [depth0Polymatroid, h, hS]

/-! ### 2. Field Cardinality Hypothesis (`|F| ≥ r` ↔ `Nonempty (Fin r ↪ F)`) -/

/-- Every infinite field and every finite field of cardinality `≥ r` admits an injection `Fin r ↪ F`. -/
lemma nonempty_fin_embedding_of_card_ge {F : Type*} (r : ℕ)
    (hF : Infinite F ∨ ∃ (_ : Fintype F), r ≤ Fintype.card F) :
    Nonempty (Fin r ↪ F) := by
  rcases hF with hinf | ⟨hfin, hcard⟩
  · have : Infinite F := hinf
    exact ⟨(Fin.valEmbedding : Fin r ↪ ℕ).trans (Infinite.natEmbedding F)⟩
  · letI : Fintype F := hfin
    exact Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hcard)

/-! ### 3. Vandermonde Evaluation Rank Lemma -/

/-- For any `k` distinct field elements `f : Fin k → F`, the `k` Vandermonde row vectors
    `i ↦ (t ↦ f i ^ t)` form a basis of `Fin k → F`. -/
lemma vandermonde_rows_linearIndependent {F : Type*} [Field F] {k : ℕ}
    (f : Fin k → F) (hf : Function.Injective f) :
    LinearIndependent F (fun i : Fin k => (fun t : Fin k => f i ^ t.1)) := by
  have hdet : (Matrix.vandermonde f).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hf h))
  have hunit : IsUnit (Matrix.vandermonde f) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : (Matrix.vandermonde f).transpose.mulVec g = 0 := by
    ext t
    have ht := congrFun hg t
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using ht
  have hunitT : IsUnit (Matrix.vandermonde f).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hg0 : g = 0 := by
    obtain ⟨u, hu⟩ := hunitT
    have h1 : (↑u⁻¹ : Matrix (Fin k) (Fin k) F).mulVec ((Matrix.vandermonde f).transpose.mulVec g) = 0 := by
      rw [hmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at h1
    exact h1
  intro i
  exact congrFun hg0 i

/-- Over any field `F`, the span of `{t ↦ pts u ^ t | u ∈ B}` in `Fin ℓ → F` has dimension
    `min |B| ℓ` whenever `pts` is injective on `B`. -/
lemma vandermonde_span_finrank {F : Type*} [Field F] {α : Type*} [DecidableEq α]
    (pts : α → F) (B : Finset α) (hpts : ∀ u ∈ B, ∀ v ∈ B, pts u = pts v → u = v) (ℓ : ℕ) :
    Module.finrank F (Submodule.span F (Set.range fun u : B => (fun t : Fin ℓ => pts u.1 ^ t.1))) =
      min B.card ℓ := by
  by_cases hle : ℓ ≤ B.card
  · rw [min_eq_right hle]
    obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hle
    let e : Fin ℓ ≃ B' := (Fintype.equivFinOfCardEq (by simp [hB'card])).symm
    let f : Fin ℓ → F := fun i => pts (e i).1
    have hf : Function.Injective f := fun i j hij =>
      e.injective (Subtype.ext (hpts _ (hB'sub (e i).2) _ (hB'sub (e j).2) hij))
    have hli := vandermonde_rows_linearIndependent f hf
    have htop : Submodule.span F (Set.range fun i : Fin ℓ => (fun t : Fin ℓ => f i ^ t.1)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Module.finrank_fin_fun, Fintype.card_fin]
    have hsub : Submodule.span F (Set.range fun i : Fin ℓ => (fun t : Fin ℓ => f i ^ t.1)) ≤
        Submodule.span F (Set.range fun u : B => (fun t : Fin ℓ => pts u.1 ^ t.1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨(e i).1, hB'sub (e i).2⟩, rfl⟩
    have hspan_top : Submodule.span F (Set.range fun u : B => (fun t : Fin ℓ => pts u.1 ^ t.1)) = ⊤ :=
      top_unique (htop ▸ hsub)
    rw [hspan_top, finrank_top, Module.finrank_fin_fun]
  · push_neg at hle
    have hle' : B.card ≤ ℓ := le_of_lt hle
    rw [min_eq_left hle']
    let k := B.card
    let e : Fin k ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let f : Fin k → F := fun i => pts (e i).1
    have hf : Function.Injective f := fun i j hij =>
      e.injective (Subtype.ext (hpts _ (e i).2 _ (e j).2 hij))
    let proj : (Fin ℓ → F) →ₗ[F] (Fin k → F) :=
      { toFun := fun x j => x ⟨j.1, lt_of_lt_of_le j.2 hle'⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hli_proj : LinearIndependent F (proj ∘ fun i : Fin k => (fun t : Fin ℓ => f i ^ t.1)) :=
      vandermonde_rows_linearIndependent f hf
    have hli_k : LinearIndependent F (fun i : Fin k => (fun t : Fin ℓ => f i ^ t.1)) :=
      LinearIndependent.of_comp proj hli_proj
    have hli_B : LinearIndependent F (fun u : B => (fun t : Fin ℓ => pts u.1 ^ t.1)) := by
      have hcomp : (fun u : B => (fun t : Fin ℓ => pts u.1 ^ t.1)) =
          (fun i : Fin k => (fun t : Fin ℓ => f i ^ t.1)) ∘ e.symm := by
        ext u t; simp [f]
      rw [hcomp]
      exact hli_k.comp e.symm e.symm.injective
    rw [finrank_span_eq_card hli_B, Fintype.card_coe]

/-! ### 4. Combinatorial Identity `∑_{ℓ=1}^{k-1} min(j, ℓ) = C(k, 2) - C(k - j, 2)` -/

lemma sum_min_Ico (k j : ℕ) (hj : j ≤ k) :
    (∑ ℓ ∈ Finset.Ico 1 k, min j ℓ) = k.choose 2 - (k - j).choose 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    have hstep : ∀ ℓ ∈ Finset.Ico 1 k,
        min (j + 1) ℓ = min j ℓ + if j < ℓ then 1 else 0 := by
      intro ℓ _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih hjk]
    have hcnt : (∑ ℓ ∈ Finset.Ico 1 k, if j < ℓ then 1 else 0) = k - 1 - j := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.Ico 1 k).filter (fun ℓ => j < ℓ) = Finset.Ico (j + 1) k := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico]
      omega
    rw [hcnt]
    have hch_step : (k - j).choose 2 = (k - (j + 1)).choose 2 + (k - 1 - j) := by
      have hkj : k - j = (k - (j + 1)) + 1 := by omega
      rw [hkj, show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
      change (k - (j + 1)) + (k - (j + 1)).choose 2 = (k - (j + 1)).choose 2 + (k - 1 - j)
      omega
    have hch_le : (k - j).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le k j)
    omega

lemma pair_hitting_card_eq {V : Type*} [DecidableEq V] (U B : Finset V) :
    ((U.powersetCard 2).filter fun e => (B ∩ e).Nonempty).card =
      U.card.choose 2 - (U.card - (B ∩ U).card).choose 2 := by
  have hcomp : ((U.powersetCard 2).filter fun e => (B ∩ e).Nonempty).card +
      ((U.powersetCard 2).filter fun e => ¬ (B ∩ e).Nonempty).card = (U.powersetCard 2).card :=
    Finset.card_filter_add_card_filter_not _
  have hdisj_eq : ((U.powersetCard 2).filter fun e => ¬ (B ∩ e).Nonempty) = (U \ B).powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨⟨heU, he2⟩, hdisj⟩
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨heU hx, fun hxB => ?_⟩, he2⟩
      have : x ∈ B ∩ e := Finset.mem_inter.mpr ⟨hxB, hx⟩
      rw [hdisj] at this; exact Finset.notMem_empty x this
    · rintro ⟨heUB, he2⟩
      refine ⟨⟨fun x hx => (Finset.mem_sdiff.mp (heUB hx)).1, he2⟩, ?_⟩
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxB hxe; exact (Finset.mem_sdiff.mp (heUB hxe)).2 hxB
  rw [hdisj_eq, Finset.card_powersetCard, Finset.card_powersetCard] at hcomp
  have hsdiff : (U \ B).card = U.card - (B ∩ U).card := by
    rw [Finset.card_sdiff]
  rw [hsdiff] at hcomp
  omega

lemma sum_min_eq_pair_hitting {V : Type*} [DecidableEq V] (U B : Finset V) :
    (∑ ℓ ∈ Finset.Ico 1 U.card, min (B ∩ U).card ℓ) =
      ((U.powersetCard 2).filter fun e => (B ∩ e).Nonempty).card := by
  rw [sum_min_Ico U.card (B ∩ U).card (Finset.card_le_card Finset.inter_subset_right),
    pair_hitting_card_eq]

lemma biSup_pi_eq {F : Type*} [Field F] {P ι : Type*} [DecidableEq P] [Fintype ι] [DecidableEq ι]
    {W' : ι → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module F (W' i)]
    (B₀ : Finset P) (S : P → (i : ι) → Submodule F (W' i)) :
    (⨆ p ∈ B₀, Submodule.pi Set.univ (S p)) = Submodule.pi Set.univ (fun i => ⨆ p ∈ B₀, S p i) := by
  apply le_antisymm
  · refine iSup₂_le fun p hp => Submodule.pi_mono fun i _ => le_biSup (fun p => S p i) hp
  · intro x hx
    have hdec : x = ∑ i : ι, LinearMap.single F W' i (x i) := by
      ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        change (Pi.single j (x j) : ∀ k, W' k) i = 0
        exact Pi.single_eq_of_ne hji.symm (x j)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdec]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hxi : x i ∈ ⨆ p ∈ B₀, S p i := hx i trivial
    have hle : (⨆ p ∈ B₀, S p i).map (LinearMap.single F W' i) ≤
        ⨆ p ∈ B₀, Submodule.pi Set.univ (S p) := by
      rw [Submodule.map_iSup]; refine iSup_le fun p => ?_
      rw [Submodule.map_iSup]; refine iSup_le fun hp => ?_
      refine (le_biSup (fun p => Submodule.pi Set.univ (S p)) hp).trans' ?_
      rintro _ ⟨y, hy, rfl⟩ j _
      by_cases hji : j = i
      · subst hji; simpa using hy
      · change (Pi.single i y : ∀ k, W' k) j ∈ S p j
        rw [Pi.single_eq_of_ne hji]; exact zero_mem _
    exact hle (Submodule.mem_map_of_mem hxi)

/-! ### 5. Theorem 3: Tightened Depth-0 Bounded-Arity Ceiling -/

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (Tightened Depth-0 Bounded-Arity Ceiling).**
    For every integer `r ≥ 2`, every monotone access structure `Γ` on `P`, and every field `F`
    with `|F| ≥ r` (expressed via `Nonempty (Fin r ↪ F)`), the normalized `Γ`-polymatroid
    `f := depth0Polymatroid Γ r` satisfies `f({p}) = c_r |P|` for every `p ∈ P` and is locally
    `r`-group linearly representable over `F`. -/
theorem depth0_arity_ceiling {P : Type*} [Fintype P] [DecidableEq P]
    (Γ : MonotoneAccessStructure P) (r : ℕ) (hr : 2 ≤ r)
    (F : Type*) [Field F] (hF : Nonempty (Fin r ↪ F)) :
    IsNormalizedGammaPolymatroid Γ (depth0Polymatroid Γ r) ∧
    (∀ p : P, depth0Polymatroid Γ r {some p} = (depth0Const r : ℝ) * (Fintype.card P : ℝ)) ∧
    IsLocallyRGroupLinearRep F r (depth0Polymatroid Γ r) := by
  classical
  refine ⟨depth0Polymatroid_isNormalized Γ r, depth0Polymatroid_singleton Γ r, ?_⟩
  intro A
  -- Extract participant parts B_i := A_i \ {d} and their union-closure B_I
  have hid_inj : ∀ (a₁ a₂ : Option P) (b : P), b ∈ id a₁ → b ∈ id a₂ → a₁ = a₂ := by
    intro a₁ a₂ b h1 h2
    simp only [id, Option.mem_def] at h1 h2
    rw [h1, h2]
  let B : Fin r → Finset P := fun i => (A i).filterMap id hid_inj
  let BI : Finset (Fin r) → Finset P := fun I => I.biUnion B
  have hBI_eq : ∀ I : Finset (Fin r),
      (I.biUnion A).filterMap id hid_inj = BI I := by
    intro I; ext p
    simp [BI, B, Finset.mem_filterMap, Finset.mem_biUnion]
  have hAI_eq : ∀ I : Finset (Fin r),
      (I.biUnion A) = if none ∈ I.biUnion A then
        insert none ((BI I).image some)
      else (BI I).image some := by
    intro I
    split_ifs with hd
    · ext x; rcases x with _ | p
      · simp [hd]
      · simp [BI, B, Finset.mem_biUnion, Finset.mem_filterMap]
    · ext x; rcases x with _ | p
      · simp [hd]
      · simp [BI, B, Finset.mem_biUnion, Finset.mem_filterMap]
  -- Family of maximal unqualified index sets M ⊆ 2^{Fin r}
  let Unqual : Finset (Finset (Fin r)) := Finset.univ.filter fun J => ¬ Γ.qualified (BI J)
  let M : Finset (Finset (Fin r)) := Unqual.filter fun X => ∀ B ∈ Unqual, X ⊆ B → B = X
  have hM_anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin r))) := by
    intro A hA B hB hne hAB
    simp only [M, Finset.mem_coe, Finset.mem_filter] at hA hB
    exact hne (hA.2 B hB.1 hAB).symm
  have hEmpty_unq : (∅ : Finset (Fin r)) ∈ Unqual := by
    simp [Unqual, BI, Γ.empty_unqualified]
  have hM_ne : M.Nonempty := by
    obtain ⟨J, hJ, _⟩ := Finset.exists_max_image Unqual Finset.card ⟨∅, hEmpty_unq⟩
    refine ⟨J, Finset.mem_filter.mpr ⟨hJ, fun B hB hJB => ?_⟩⟩
    exact (Finset.eq_of_subset_of_card_le hJB (‹∀ B ∈ Unqual, B.card ≤ J.card› B hB)).symm
  -- For each J ∈ M, choose a minimum-cardinality hitting set U_J ⊆ univ \ BI J
  -- hitting every B i with i ∉ J
  have hUJ_exists : ∀ J ∈ M, ∃ U : Finset P,
      U ⊆ Finset.univ \ BI J ∧
      (∀ i : Fin r, i ∉ J → (B i ∩ U).Nonempty) ∧
      (∀ p ∈ U, ∃ i : Fin r, i ∉ J ∧ B i ∩ U = {p}) ∧
      U.card ≤ r := by
    intro J hJ
    have hJunq : ¬ Γ.qualified (BI J) := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
    have hJmax : ∀ J' ∈ Unqual, J ⊆ J' → J' = J := (Finset.mem_filter.mp hJ).2
    let Hits : Finset (Finset P) :=
      (Finset.univ \ BI J).powerset.filter fun U => ∀ i : Fin r, i ∉ J → (B i ∩ U).Nonempty
    have hHits_ne : Hits.Nonempty := by
      refine ⟨Finset.univ \ BI J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩⟩
      intro i hi
      have hqual : Γ.qualified (BI (insert i J)) := by
        by_contra hunq
        have hin : insert i J ∈ Unqual := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunq⟩
        have heq := hJmax (insert i J) hin (Finset.subset_insert i J)
        exact hi (heq ▸ Finset.mem_insert_self i J)
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : BI (insert i J) ⊆ BI J := by
        intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨j, hj, hjp⟩ := hp
        rw [Finset.mem_insert] at hj
        rcases hj with hji | hj
        · subst hji
          by_contra hpJ
          have : p ∈ B j ∩ (Finset.univ \ BI J) :=
            Finset.mem_inter.mpr ⟨hjp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpJ⟩⟩
          rw [hempty] at this; exact Finset.notMem_empty p this
        · exact Finset.mem_biUnion.mpr ⟨j, hj, hjp⟩
      exact hJunq (Γ.monotone hsub hqual)
    obtain ⟨U, hUmem, hUmin⟩ := Finset.exists_min_image Hits Finset.card hHits_ne
    rw [Finset.mem_filter, Finset.mem_powerset] at hUmem
    have hmin_prop : ∀ p ∈ U, ∃ i : Fin r, i ∉ J ∧ B i ∩ U = {p} := by
      intro p hp
      by_contra hall
      push_neg at hall
      have herase_in : U.erase p ∈ Hits := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨(Finset.erase_subset p U).trans hUmem.1, fun i hi => ?_⟩
        obtain ⟨q, hq⟩ := hUmem.2 i hi
        rw [Finset.mem_inter] at hq
        by_cases hqp : q = p
        · subst hqp
          have hne : B i ∩ U ≠ {q} := hall i hi
          have hsub : {q} ⊆ B i ∩ U := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr hq)
          obtain ⟨q', hq'1, hq'2⟩ := (Finset.ssubset_iff_of_subset hsub).mp (lt_of_le_of_ne hsub hne.symm)
          rw [Finset.mem_inter] at hq'1
          exact ⟨q', Finset.mem_inter.mpr ⟨hq'1.1, Finset.mem_erase.mpr ⟨by simpa using hq'2, hq'1.2⟩⟩⟩
        · exact ⟨q, Finset.mem_inter.mpr ⟨hq.1, Finset.mem_erase.mpr ⟨hqp, hq.2⟩⟩⟩
      have hle := hUmin (U.erase p) herase_in
      rw [Finset.card_erase_of_mem hp] at hle
      have hpos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨p, hp⟩
      omega
    have hcard_le : U.card ≤ r := by
      choose f hf1 hf2 using hmin_prop
      have hinj : ∀ p (hp : p ∈ U) q (hq : q ∈ U), f p hp = f q hq → p = q := by
        intro p hp q hq heq
        have h1 := hf2 p hp
        have h2 := hf2 q hq
        rw [heq] at h1
        exact Finset.singleton_injective (h1.symm.trans h2)
      have hcard := Finset.card_le_card_of_injOn (fun p => if hp : p ∈ U then f p hp else ⟨0, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p hp q hq heq => by
          rw [Finset.mem_coe] at hp hq
          dsimp only at heq
          rw [dif_pos hp, dif_pos hq] at heq
          exact hinj p hp q hq heq)
      simpa using hcard
    exact ⟨U, hUmem.1, hUmem.2, hmin_prop, hcard_le⟩
  choose UJ hUJ_sub hUJ_hit hUJ_min hUJ_card using fun J : M => hUJ_exists J.1 J.2
  -- Key characterization of U_J
  have hUJ_disj_iff : ∀ (J : M) (I : Finset (Fin r)),
      (BI I ∩ UJ J).Nonempty ↔ ¬ I ⊆ J.1 := by
    intro J I
    constructor
    · rintro ⟨p, hp⟩ hIJ
      rw [Finset.mem_inter] at hp
      have hpJ : p ∈ BI J.1 := Finset.biUnion_subset_biUnion_of_subset_left B hIJ hp.1
      exact (Finset.mem_sdiff.mp (hUJ_sub J hp.2)).2 hpJ
    · intro hnot
      obtain ⟨i, hiI, hiJ⟩ := Finset.not_subset.mp hnot
      obtain ⟨p, hp⟩ := hUJ_hit J i hiJ
      rw [Finset.mem_inter] at hp
      exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiI, hp.1⟩, hp.2⟩⟩
  have hqual_iff : ∀ I : Finset (Fin r),
      Γ.qualified (BI I) ↔ ∀ J : M, (BI I ∩ UJ J).Nonempty := by
    intro I
    simp only [hUJ_disj_iff]
    constructor
    · intro hq J hIJ
      have hJunq : ¬ Γ.qualified (BI J.1) := (Finset.mem_filter.mp (Finset.mem_filter.mp J.2).1).2
      exact hJunq (Γ.monotone (Finset.biUnion_subset_biUnion_of_subset_left B hIJ) hq)
    · intro hall
      by_contra hunq
      have hIin : I ∈ Unqual := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hunq⟩
      have hne_sup : (Unqual.filter fun B => I ⊆ B).Nonempty :=
        ⟨I, Finset.mem_filter.mpr ⟨hIin, Finset.Subset.rfl⟩⟩
      obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image (Unqual.filter fun B => I ⊆ B) Finset.card hne_sup
      rw [Finset.mem_filter] at hJmem
      have hJM : J ∈ M := Finset.mem_filter.mpr ⟨hJmem.1, fun B hB hJB =>
        (Finset.eq_of_subset_of_card_le hJB (hJmax B (Finset.mem_filter.mpr ⟨hB, hJmem.2.trans hJB⟩))).symm⟩
      exact hall ⟨J, hJM⟩ hJmem.2
  -- Singleton multiplicity bound: each p appears as a singleton UJ J = {p} at most 1 ≤ c_r time
  let singCount : P → ℕ := fun p => (Finset.univ.filter fun J : M => UJ J = {p}).card
  have hsing_le : ∀ p : P, singCount p ≤ depth0Const r := by
    intro p
    have hle1 : singCount p ≤ 1 := by
      rw [Finset.card_le_one]
      intro J₁ hJ₁ J₂ hJ₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
      apply Subtype.ext; ext i
      have hchar : ∀ (J : M), UJ J = {p} → (i ∈ J.1 ↔ p ∉ B i) := by
        intro J hU
        constructor
        · intro hi hpBi
          have hpJ : p ∈ BI J.1 := Finset.mem_biUnion.mpr ⟨i, hi, hpBi⟩
          have hpU : p ∈ UJ J := hU ▸ Finset.mem_singleton_self p
          exact (Finset.mem_sdiff.mp (hUJ_sub J hpU)).2 hpJ
        · intro hpBi
          by_contra hi
          obtain ⟨q, hq⟩ := hUJ_hit J i hi
          rw [Finset.mem_inter, hU, Finset.mem_singleton] at hq
          exact hpBi (hq.2 ▸ hq.1)
      rw [hchar J₁ hJ₁, hchar J₂ hJ₂]
    exact hle1.trans (depth0Const_pos r)
  -- Pair multiplicity bound: each pair e ∈ univ.powersetCard 2 is contained in at most c_r blocks UJ J
  let pairCount : Finset P → ℕ := fun e => (Finset.univ.filter fun J : M => e ⊆ UJ J).card
  have hpair_le : ∀ e ∈ (Finset.univ : Finset P).powersetCard 2, pairCount e ≤ depth0Const r := by
    intro e he
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at he
    obtain ⟨_, p, q, hpq, rfl⟩ := he
    let T : Finset (Fin r) := Finset.univ.filter fun i => p ∈ B i ∨ q ∈ B i
    let Mpair : Finset (Finset (Fin r)) :=
      (Finset.univ.filter fun J : M => ({p, q} : Finset P) ⊆ UJ J).image Subtype.val
    have hcard_eq : pairCount {p, q} = Mpair.card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    rw [hcard_eq]
    by_cases hne : Mpair.Nonempty
    · -- Every J ∈ Mpair is contained in univ \ T, and |T| ≥ 2
      obtain ⟨J₀, hJ₀⟩ := hne
      rw [Finset.mem_image] at hJ₀
      obtain ⟨J₀', hJ₀'m, _⟩ := hJ₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀'m
      have hpU : p ∈ UJ J₀' := hJ₀'m (Finset.mem_insert_self p {q})
      have hqU : q ∈ UJ J₀' := hJ₀'m (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      obtain ⟨ip, _, hip⟩ := hUJ_min J₀' p hpU
      obtain ⟨iq, _, hiq⟩ := hUJ_min J₀' q hqU
      have hipT : ip ∈ T := by
        have : p ∈ B ip ∩ UJ J₀' := hip ▸ Finset.mem_singleton_self p
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_inter.mp this).1⟩
      have hiqT : iq ∈ T := by
        have : q ∈ B iq ∩ UJ J₀' := hiq ▸ Finset.mem_singleton_self q
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_inter.mp this).1⟩
      have hipq_ne : ip ≠ iq := by
        intro heq; rw [heq] at hip
        exact hpq (Finset.singleton_injective (hip.symm.trans hiq))
      have hT_ge2 : 2 ≤ T.card := by
        have hsub : ({ip, iq} : Finset (Fin r)) ⊆ T := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc 2 = ({ip, iq} : Finset (Fin r)).card := (Finset.card_pair hipq_ne).symm
          _ ≤ T.card := Finset.card_le_card hsub
      -- Embed Mpair as an antichain inside powerset (univ \ T)
      let S := (Finset.univ : Finset (Fin r)) \ T
      have hMpair_sub : ∀ J ∈ Mpair, J ⊆ S := by
        intro J hJ i hi
        rw [Finset.mem_image] at hJ
        obtain ⟨J', hJ'm, rfl⟩ := hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ'm
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiT => ?_⟩
        rw [Finset.mem_filter] at hiT
        rcases hiT.2 with hpB | hqB
        · have hpU' := hJ'm (Finset.mem_insert_self p {q})
          exact (Finset.mem_sdiff.mp (hUJ_sub J' hpU')).2 (Finset.mem_biUnion.mpr ⟨i, hi, hpB⟩)
        · have hqU' := hJ'm (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
          exact (Finset.mem_sdiff.mp (hUJ_sub J' hqU')).2 (Finset.mem_biUnion.mpr ⟨i, hi, hqB⟩)
      -- Pull back Mpair to Finset (Finset S) and apply Sperner
      let embJ : {J : Finset (Fin r) // J ∈ Mpair} → Finset S := fun J =>
        J.1.attach.image fun i => ⟨i.1, hMpair_sub J.1 J.2 i.2⟩
      let MpairS : Finset (Finset S) := Mpair.attach.image embJ
      have hMpairS_card : MpairS.card = Mpair.card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro J₁ J₂ heq
        apply Subtype.ext; ext i
        constructor
        · intro hi
          have hmem : (⟨i, hMpair_sub J₁.1 J₁.2 hi⟩ : S) ∈ embJ J₁ :=
            Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
          rw [heq] at hmem
          obtain ⟨⟨j, hj⟩, _, hji⟩ := Finset.mem_image.mp hmem
          cases hji; exact hj
        · intro hi
          have hmem : (⟨i, hMpair_sub J₂.1 J₂.2 hi⟩ : S) ∈ embJ J₂ :=
            Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
          rw [← heq] at hmem
          obtain ⟨⟨j, hj⟩, _, hji⟩ := Finset.mem_image.mp hmem
          cases hji; exact hj
      have hMpairS_anti : IsAntichain (· ⊆ ·) (MpairS : Set (Finset S)) := by
        intro X hX Y hY hne hXY
        rw [Finset.mem_coe, Finset.mem_image] at hX hY
        obtain ⟨J₁, _, rfl⟩ := hX
        obtain ⟨J₂, _, rfl⟩ := hY
        have hJ12 : J₁.1 ⊆ J₂.1 := by
          intro i hi
          have hmem : (⟨i, hMpair_sub J₁.1 J₁.2 hi⟩ : S) ∈ embJ J₂ :=
            hXY (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
          obtain ⟨⟨j, hj⟩, _, hji⟩ := Finset.mem_image.mp hmem
          cases hji; exact hj
        have hJ1M : J₁.1 ∈ M := by
          obtain ⟨J₁', _, h⟩ := Finset.mem_image.mp J₁.2; exact h ▸ J₁'.2
        have hJ2M : J₂.1 ∈ M := by
          obtain ⟨J₂', _, h⟩ := Finset.mem_image.mp J₂.2; exact h ▸ J₂'.2
        have heq : J₁.1 = J₂.1 := by
          by_contra hneq
          exact hM_anti hJ1M hJ2M hneq hJ12
        exact hne (congrArg embJ (Subtype.ext heq))
      have hsperner := hMpairS_anti.sperner
      rw [Fintype.card_coe] at hsperner
      have hScard : S.card ≤ r - 2 := by
        have : S.card = r - T.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      calc Mpair.card = MpairS.card := hMpairS_card.symm
        _ ≤ centralBinom S.card := hsperner
        _ ≤ centralBinom (r - 2) := centralBinom_mono hScard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  -- Now construct the F-linear representation using Vandermonde evaluations + padding!
  obtain ⟨embF⟩ := hF
  -- For each J : M, pick an injective map pts J : P → F on UJ J (via |UJ J| ≤ r and embF : Fin r ↪ F)
  have hpts_exists : ∀ J : M, ∃ pts : P → F,
      ∀ u ∈ UJ J, ∀ v ∈ UJ J, pts u = pts v → u = v := by
    intro J
    let eU : UJ J ≃ Fin (UJ J).card := Fintype.equivFinOfCardEq (Fintype.card_coe (UJ J))
    refine ⟨fun p => if hp : p ∈ UJ J then embF ⟨(eU ⟨p, hp⟩).1, lt_of_lt_of_le (eU ⟨p, hp⟩).2 (hUJ_card J)⟩ else 0, ?_⟩
    intro u hu v hv heq
    simp only [hu, hv, ↓reduceDIte] at heq
    have hfin := Fin.ext_iff.mp (embF.injective heq)
    have heu : eU ⟨u, hu⟩ = eU ⟨v, hv⟩ := Fin.ext hfin
    exact congrArg Subtype.val (eU.injective heu)
  choose pts hpts using hpts_exists
  -- Ambient space W = ECoord × VandCoord × SingPad × PairPad
  -- ECoord = M → F (one basis vector e_J per J ∈ M)
  -- VandCoord = (J : M) → (ℓ : {ℓ : ℕ // ℓ ∈ Finset.Ico 2 (UJ J).card}) → (Fin ℓ.1 → F)
  -- SingPad = (p : P) → (Fin (depth0Const r - singCount p) → F)
  -- PairPad = (e : {e : Finset P // e ∈ Finset.univ.powersetCard 2}) → (Fin (depth0Const r - pairCount e.1) → F)
  let ECoord := M → F
  let VIdx (J : M) := {ℓ : ℕ // ℓ ∈ Finset.Ico 2 (UJ J).card}
  letI : ∀ J : M, Fintype (VIdx J) := fun J => by dsimp only [VIdx]; infer_instance
  let VandCoord := (J : M) → (ℓ : VIdx J) → (Fin ℓ.1 → F)
  let SingPad := (p : P) → (Fin (depth0Const r - singCount p) → F)
  let PairIdx := {e : Finset P // e ∈ (Finset.univ : Finset P).powersetCard 2}
  letI : Fintype PairIdx := by dsimp only [PairIdx]; infer_instance
  let PairPad := (e : PairIdx) → (Fin (depth0Const r - pairCount e.1) → F)
  let W := ECoord × (VandCoord × (SingPad × PairPad))
  have : Module.Finite F ECoord := by dsimp only [ECoord]; infer_instance
  have : Module.Finite F VandCoord := by dsimp only [VandCoord]; infer_instance
  have : Module.Finite F SingPad := by dsimp only [SingPad]; infer_instance
  have : Module.Finite F PairPad := by dsimp only [PairPad]; infer_instance
  have : Module.Finite F W := by dsimp only [W]; infer_instance
  -- Define subspaces on each coordinate block
  let VE : P → Submodule F ECoord := fun p =>
    Submodule.span F (Set.range fun J : {J : M // p ∈ UJ J} => Pi.single J.1 (1 : F))
  let VV : P → Submodule F VandCoord := fun p =>
    Submodule.pi Set.univ fun J =>
      Submodule.pi Set.univ fun ℓ =>
        if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥
  let VS : P → Submodule F SingPad := fun p =>
    Submodule.pi Set.univ fun q => if p = q then ⊤ else ⊥
  let VP : P → Submodule F PairPad := fun p =>
    Submodule.pi Set.univ fun e => if p ∈ e.1 then ⊤ else ⊥
  let inE : ECoord →ₗ[F] W := LinearMap.inl F _ _
  let inV : VandCoord →ₗ[F] W := (LinearMap.inr F _ _).comp (LinearMap.inl F _ _)
  let inS : SingPad →ₗ[F] W := (LinearMap.inr F _ _).comp ((LinearMap.inr F _ _).comp (LinearMap.inl F _ _))
  let inP : PairPad →ₗ[F] W := (LinearMap.inr F _ _).comp ((LinearMap.inr F _ _).comp (LinearMap.inr F _ _))
  let vDealer : W := inE (fun _ => 1)
  let VsW : Option P → Submodule F W
    | none => F ∙ vDealer
    | some p => (VE p).map inE ⊔ (VV p).map inV ⊔ (VS p).map inS ⊔ (VP p).map inP
  -- Compute finranks of each of the 4 blocks on any B₀ : Finset P
  have hVE_rank : ∀ B₀ : Finset P,
      Module.finrank F (⨆ p ∈ B₀, VE p : Submodule F ECoord) =
        (Finset.univ.filter fun J : M => (B₀ ∩ UJ J).Nonempty).card ∧
      ((fun _ : M => (1 : F)) ∈ (⨆ p ∈ B₀, VE p : Submodule F ECoord) ↔
        ∀ J : M, (B₀ ∩ UJ J).Nonempty) := by
    intro B₀
    let Act : Finset M := Finset.univ.filter fun J : M => (B₀ ∩ UJ J).Nonempty
    have hspan : (⨆ p ∈ B₀, VE p : Submodule F ECoord) =
        Submodule.span F (Set.range fun J : Act => (Pi.single J.1 (1 : F) : ECoord)) := by
      apply le_antisymm
      · refine iSup₂_le fun p hp => ?_
        rw [Submodule.span_le]
        rintro _ ⟨⟨J, hpJ⟩, rfl⟩
        exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ J, ⟨p, Finset.mem_inter.mpr ⟨hp, hpJ⟩⟩⟩⟩, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨⟨J, hJ⟩, rfl⟩
        simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        obtain ⟨p, hp⟩ := hJ
        rw [Finset.mem_inter] at hp
        exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp.1
          (Submodule.subset_span ⟨⟨J, hp.2⟩, rfl⟩))
    have hli : LinearIndependent F (fun J : Act => (Pi.single J.1 (1 : F) : ECoord)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg J
      have h := congrFun hg J.1
      rw [Finset.sum_apply, Finset.sum_eq_single J] at h
      · simpa using h
      · intro J' _ hne
        have hval : J.1 ≠ J'.1 := fun heq => hne (Subtype.ext heq.symm)
        simp [Pi.single_eq_of_ne hval]
      · intro hJ; exact absurd (Finset.mem_univ J) hJ
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    refine ⟨rfl, ?_⟩
    constructor
    · intro hmem J
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      by_contra hnot
      have hJnot : J ∉ Act := by simpa [Act] using hnot
      have hcoord := congrFun hc J
      rw [Finset.sum_apply] at hcoord
      have h0 : (∑ J' : Act, (c J' • (Pi.single J'.1 (1 : F) : ECoord)) J) = 0 := by
        refine Finset.sum_eq_zero fun J' _ => ?_
        have hne : J ≠ J'.1 := fun heq => hJnot (heq ▸ J'.2)
        simp [Pi.single_eq_of_ne hne]
      rw [h0] at hcoord
      exact zero_ne_one hcoord
    · intro hall
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun _ => 1, ?_⟩
      ext J
      have hJ : J ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ J, hall J⟩
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨J, hJ⟩]
      · simp
      · intro J' _ hne
        have hval : J ≠ J'.1 := fun heq => hne (Subtype.ext heq.symm)
        simp [Pi.single_eq_of_ne hval]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hVV_rank : ∀ B₀ : Finset P,
      Module.finrank F (⨆ p ∈ B₀, VV p : Submodule F VandCoord) =
        ∑ J : M, ∑ ℓ ∈ Finset.Ico 2 (UJ J).card, min (B₀ ∩ UJ J).card ℓ := by
    intro B₀
    have h1 : (⨆ p ∈ B₀, VV p : Submodule F VandCoord) =
        Submodule.pi Set.univ fun J => Submodule.pi Set.univ fun ℓ : VIdx J =>
          ⨆ p ∈ B₀, (if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥) := by
      calc (⨆ p ∈ B₀, VV p : Submodule F VandCoord)
          = Submodule.pi Set.univ fun J => ⨆ p ∈ B₀, Submodule.pi Set.univ fun ℓ : VIdx J =>
              (if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥) :=
            biSup_pi_eq B₀ (fun p J => Submodule.pi Set.univ fun ℓ : VIdx J =>
              if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥)
        _ = _ :=
            congrArg (Submodule.pi Set.univ) (funext fun J =>
              biSup_pi_eq B₀ (fun p (ℓ : VIdx J) => if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥))
    rw [h1]
    let e1 : (Submodule.pi Set.univ fun J : M => Submodule.pi Set.univ fun ℓ : VIdx J =>
        ⨆ p ∈ B₀, (if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥)) ≃ₗ[F]
        ((J : M) → (ℓ : VIdx J) →
          (⨆ p ∈ B₀, (if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥) : Submodule F (Fin ℓ.1 → F))) :=
      { toFun := fun x J ℓ => ⟨x.1 J ℓ, (x.2 J trivial) ℓ trivial⟩
        invFun := fun f => ⟨fun J ℓ => (f J ℓ).1, fun J _ ℓ _ => (f J ℓ).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq e1, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Module.finrank_pi_fintype]
    have hinner : ∀ ℓ : VIdx J,
        Module.finrank F (⨆ p ∈ B₀, (if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥) : Submodule F (Fin ℓ.1 → F)) =
          min (B₀ ∩ UJ J).card ℓ.1 := by
      intro ℓ
      have hsp : (⨆ p ∈ B₀, (if p ∈ UJ J then F ∙ (fun t : Fin ℓ.1 => pts J p ^ t.1) else ⊥) : Submodule F (Fin ℓ.1 → F)) =
          Submodule.span F (Set.range fun u : ↥(B₀ ∩ UJ J) => (fun t : Fin ℓ.1 => pts J u.1 ^ t.1)) := by
        apply le_antisymm
        · refine iSup₂_le fun p hp => ?_
          by_cases hpU : p ∈ UJ J
          · simp only [hpU, ↓reduceIte, Submodule.span_le, Set.singleton_subset_iff]
            exact Submodule.subset_span ⟨⟨p, Finset.mem_inter.mpr ⟨hp, hpU⟩⟩, rfl⟩
          · simp [hpU]
        · rw [Submodule.span_le]
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          rw [Finset.mem_inter] at hp
          refine Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp.1 ?_)
          simp only [hp.2, ↓reduceIte]
          exact Submodule.subset_span rfl
      rw [hsp]
      exact vandermonde_span_finrank (pts J) (B₀ ∩ UJ J)
        (fun u hu v hv => hpts J u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2) ℓ.1
    simp only [hinner]
    exact Finset.sum_coe_sort (Finset.Ico 2 (UJ J).card) (fun ℓ => min (B₀ ∩ UJ J).card ℓ)
  have hVS_rank : ∀ B₀ : Finset P,
      Module.finrank F (⨆ p ∈ B₀, VS p : Submodule F SingPad) =
        ∑ p ∈ B₀, (depth0Const r - singCount p) := by
    intro B₀
    have hVS_pi : (⨆ p ∈ B₀, VS p : Submodule F SingPad) =
        Submodule.pi Set.univ fun q : P => ⨆ p ∈ B₀, (if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥) :=
      biSup_pi_eq B₀ (fun p q => if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥)
    rw [hVS_pi]
    let eS : (Submodule.pi Set.univ fun q : P => ⨆ p ∈ B₀, (if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥)) ≃ₗ[F]
        ((q : P) → (⨆ p ∈ B₀, (if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥) : Submodule F _)) :=
      { toFun := fun x q => ⟨x.1 q, x.2 q trivial⟩
        invFun := fun f => ⟨fun q => (f q).1, fun q _ => (f q).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq eS, Module.finrank_pi_fintype]
    have hq : ∀ q : P,
        Module.finrank F (⨆ p ∈ B₀, (if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥) : Submodule F _) =
          if q ∈ B₀ then depth0Const r - singCount q else 0 := by
      intro q
      by_cases hqB : q ∈ B₀
      · have htop : (⨆ p ∈ B₀, (if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥)) = ⊤ :=
          top_unique (by have := le_biSup (fun p => if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥) hqB; simpa using this)
        rw [htop, finrank_top, Module.finrank_fin_fun]; simp [hqB]
      · have hbot : (⨆ p ∈ B₀, (if p = q then (⊤ : Submodule F (Fin (depth0Const r - singCount q) → F)) else ⊥)) = ⊥ := by
          rw [iSup₂_eq_bot]; intro p hp
          have hne : p ≠ q := fun h => hqB (h ▸ hp)
          simp [hne]
        rw [hbot, finrank_bot]; simp [hqB]
    simp only [hq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hVP_rank : ∀ B₀ : Finset P,
      Module.finrank F (⨆ p ∈ B₀, VP p : Submodule F PairPad) =
        ∑ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty),
          (depth0Const r - pairCount e) := by
    intro B₀
    have hVP_pi : (⨆ p ∈ B₀, VP p : Submodule F PairPad) =
        Submodule.pi Set.univ fun e : PairIdx => ⨆ p ∈ B₀, (if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥) :=
      biSup_pi_eq (W' := fun e : PairIdx => Fin (depth0Const r - pairCount e.1) → F) B₀
        (fun p e => if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥)
    rw [hVP_pi]
    let eP : (Submodule.pi Set.univ fun e : PairIdx => ⨆ p ∈ B₀, (if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥)) ≃ₗ[F]
        ((e : PairIdx) → (⨆ p ∈ B₀, (if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥) : Submodule F _)) :=
      { toFun := fun x e => ⟨x.1 e, x.2 e trivial⟩
        invFun := fun f => ⟨fun e => (f e).1, fun e _ => (f e).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq eP, Module.finrank_pi_fintype]
    have he : ∀ e : PairIdx,
        Module.finrank F (⨆ p ∈ B₀, (if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥) : Submodule F _) =
          if (B₀ ∩ e.1).Nonempty then depth0Const r - pairCount e.1 else 0 := by
      intro e
      by_cases hne : (B₀ ∩ e.1).Nonempty
      · obtain ⟨p, hp⟩ := hne
        rw [Finset.mem_inter] at hp
        have htop : (⨆ p ∈ B₀, (if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥)) = ⊤ :=
          top_unique (by have := le_biSup (fun p => if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥) hp.1; simpa [hp.2] using this)
        have hne' : (B₀ ∩ e.1).Nonempty := ⟨p, Finset.mem_inter.mpr hp⟩
        rw [htop, finrank_top, Module.finrank_fin_fun]; simp [hne']
      · have hbot : (⨆ p ∈ B₀, (if p ∈ e.1 then (⊤ : Submodule F (Fin (depth0Const r - pairCount e.1) → F)) else ⊥)) = ⊥ := by
          rw [iSup₂_eq_bot]; intro p hp
          have hpnot : p ∉ e.1 := fun hpe => hne ⟨p, Finset.mem_inter.mpr ⟨hp, hpe⟩⟩
          simp [hpnot]
        rw [hbot, finrank_bot]; simp [hne]
    simp only [he]
    rw [Finset.sum_coe_sort ((Finset.univ : Finset P).powersetCard 2)
      (fun e => if (B₀ ∩ e).Nonempty then depth0Const r - pairCount e else 0),
      ← Finset.sum_filter]
  -- Total participant-block rank equals c_r * csirmazProfile univ B₀!
  have hpart_total : ∀ B₀ : Finset P,
      (Finset.univ.filter fun J : M => (B₀ ∩ UJ J).Nonempty).card +
      (∑ J : M, ∑ ℓ ∈ Finset.Ico 2 (UJ J).card, min (B₀ ∩ UJ J).card ℓ) +
      (∑ p ∈ B₀, (depth0Const r - singCount p)) +
      (∑ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty),
        (depth0Const r - pairCount e)) =
      depth0Const r * csirmazProfile Finset.univ B₀ := by
    intro B₀
    -- Split ECoord + VandCoord by |UJ J| = 0, |UJ J| = 1, |UJ J| ≥ 2
    have hEV : (Finset.univ.filter fun J : M => (B₀ ∩ UJ J).Nonempty).card +
        (∑ J : M, ∑ ℓ ∈ Finset.Ico 2 (UJ J).card, min (B₀ ∩ UJ J).card ℓ) =
        (∑ p ∈ B₀, singCount p) +
        (∑ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty),
          pairCount e) := by
      have hcard_sum : (Finset.univ.filter fun J : M => (B₀ ∩ UJ J).Nonempty).card =
          ∑ J : M, if (B₀ ∩ UJ J).Nonempty then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hcard_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ J : M,
          (if (B₀ ∩ UJ J).Nonempty then 1 else 0) +
            (∑ ℓ ∈ Finset.Ico 2 (UJ J).card, min (B₀ ∩ UJ J).card ℓ) =
          (if ∃ p ∈ B₀, UJ J = {p} then 1 else 0) +
            (((UJ J).powersetCard 2).filter fun e => (B₀ ∩ e).Nonempty).card := by
        intro J
        by_cases h0 : (UJ J).card = 0
        · have hU0 : UJ J = ∅ := Finset.card_eq_zero.mp h0
          have hpow : (∅ : Finset P).powersetCard 2 = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          simp [hU0, hpow]
        · by_cases h1 : (UJ J).card = 1
          · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
            have hIco : Finset.Ico 2 (UJ J).card = ∅ := by rw [h1]; decide
            have hpow : (UJ J).powersetCard 2 = ∅ := by
              rw [Finset.powersetCard_eq_empty]; omega
            rw [hIco, hpow, Finset.sum_empty, Finset.filter_empty, Finset.card_empty, add_zero, add_zero]
            have hiff : (B₀ ∩ UJ J).Nonempty ↔ ∃ q ∈ B₀, UJ J = {q} := by
              rw [hp]
              constructor
              · rintro ⟨q, hq⟩; rw [Finset.mem_inter, Finset.mem_singleton] at hq
                exact ⟨p, hq.2 ▸ hq.1, rfl⟩
              · rintro ⟨q, hqB, hqp⟩
                have := Finset.singleton_injective hqp
                exact ⟨p, Finset.mem_inter.mpr ⟨this ▸ hqB, Finset.mem_singleton_self p⟩⟩
            by_cases h : (B₀ ∩ UJ J).Nonempty
            · simp [h, hiff.mp h]
            · simp [h, mt hiff.mpr h]
          · have hge2 : 2 ≤ (UJ J).card := by omega
            have hno_sing : ¬ ∃ p ∈ B₀, UJ J = {p} := by
              rintro ⟨p, _, hp⟩; rw [hp, Finset.card_singleton] at h1; exact h1 rfl
            simp only [hno_sing, ↓reduceIte, zero_add]
            rw [← sum_min_eq_pair_hitting (UJ J) B₀]
            have hIco : Finset.Ico 1 (UJ J).card = insert 1 (Finset.Ico 2 (UJ J).card) := by
              ext ℓ; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            congr 1
            by_cases hne : (B₀ ∩ UJ J).Nonempty
            · have hpos : 1 ≤ (B₀ ∩ UJ J).card := Finset.one_le_card.mpr hne
              rw [if_pos hne]; omega
            · have h0' : (B₀ ∩ UJ J).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
              simp [hne, h0']
      rw [Finset.sum_congr rfl fun J _ => hterm J, Finset.sum_add_distrib]
      congr 1
      · -- Double count singleton blocks
        have h1 : (∑ J : M, if ∃ p ∈ B₀, UJ J = {p} then 1 else 0) =
            ∑ J : M, ∑ p ∈ B₀, if UJ J = {p} then 1 else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases h : ∃ p ∈ B₀, UJ J = {p}
          · obtain ⟨p, hpB, hpU⟩ := h
            simp only [show ∃ p ∈ B₀, UJ J = {p} from ⟨p, hpB, hpU⟩, ↓reduceIte]
            rw [Finset.sum_eq_single p]
            · simp [hpU]
            · intro q _ hqp
              have : UJ J ≠ {q} := fun hq => hqp (Finset.singleton_injective (hpU.symm.trans hq)).symm
              simp [this]
            · intro hp; exact absurd hpB hp
          · simp only [h, ↓reduceIte]
            symm; refine Finset.sum_eq_zero fun p hp => ?_
            have : UJ J ≠ {p} := fun hpU => h ⟨p, hp, hpU⟩
            simp [this]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [singCount, Finset.sum_boole]
      · -- Double count pair occurrences
        have h1 : (∑ J : M, (((UJ J).powersetCard 2).filter fun e => (B₀ ∩ e).Nonempty).card) =
            ∑ J : M, ∑ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty),
              if e ⊆ UJ J then 1 else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          tauto
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [pairCount, Finset.sum_boole]
    -- Now combine with padding
    have hsing_add : (∑ p ∈ B₀, singCount p) + (∑ p ∈ B₀, (depth0Const r - singCount p)) =
        B₀.card * depth0Const r := by
      rw [← Finset.sum_add_distrib]
      have : ∀ p ∈ B₀, singCount p + (depth0Const r - singCount p) = depth0Const r :=
        fun p _ => Nat.add_sub_of_le (hsing_le p)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hpair_add : (∑ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty),
          pairCount e) +
        (∑ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty),
          (depth0Const r - pairCount e)) =
        (((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty)).card *
          depth0Const r := by
      rw [← Finset.sum_add_distrib]
      have : ∀ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty),
          pairCount e + (depth0Const r - pairCount e) = depth0Const r :=
        fun e he => Nat.add_sub_of_le (hpair_le e (Finset.mem_filter.mp he).1)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hg_eq : (B₀.card : ℝ) +
        ((((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty)).card : ℝ) =
        (csirmazProfile Finset.univ B₀ : ℝ) := by
      rw [csirmazProfile_eq_singletons_add_pairs]
      congr 1
      · simp [hittingCoord_singleton, Finset.sum_boole]
      · simp [hittingCoord, Finset.sum_boole]
    have hg_nat : B₀.card + (((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty)).card =
        csirmazProfile Finset.univ B₀ := by exact_mod_cast hg_eq
    linarith [hEV, hsing_add, hpair_add, show depth0Const r * csirmazProfile Finset.univ B₀ =
      B₀.card * depth0Const r +
        (((Finset.univ : Finset P).powersetCard 2).filter (fun e => (B₀ ∩ e).Nonempty)).card * depth0Const r by
      rw [← hg_nat]; ring]
  -- Assemble W into Fin (finrank F W) → F and build W_i := ⨆ x ∈ A i, VsW x
  let eW : W ≃ₗ[F] (Fin (Module.finrank F W) → F) := (Module.finBasis F W).equivFun
  refine ⟨Module.finrank F W, fun i => (⨆ x ∈ A i, VsW x).map eW.toLinearMap, ?_⟩
  intro I
  have hsup_eq : (⨆ i ∈ I, (⨆ x ∈ A i, VsW x).map eW.toLinearMap) =
      (⨆ x ∈ I.biUnion A, VsW x).map eW.toLinearMap := by
    rw [Submodule.map_iSup]
    have hinner : (⨆ i ∈ I, (⨆ x ∈ A i, VsW x).map eW.toLinearMap) =
        (⨆ i ∈ I, ⨆ x ∈ A i, VsW x).map eW.toLinearMap := by
      simp only [Submodule.map_iSup]
    rw [hinner, ← Submodule.map_iSup]
    congr 1
    apply le_antisymm
    · refine iSup₂_le fun i hi => iSup₂_le fun x hx =>
        le_biSup VsW (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
    · refine iSup₂_le fun x hx => ?_
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact (le_biSup VsW hxi).trans (le_biSup (fun i => ⨆ x ∈ A i, VsW x) hi)
  rw [hsup_eq, LinearEquiv.finrank_map_eq]
  -- Compute finrank of ⨆ x ∈ B_I.image some, VsW x and with dealer none
  have hB_split : (⨆ x ∈ (BI I).image some, VsW x) =
      (⨆ p ∈ BI I, VE p).map inE ⊔
      ((⨆ p ∈ BI I, VV p).map inV ⊔
      ((⨆ p ∈ BI I, VS p).map inS ⊔ (⨆ p ∈ BI I, VP p).map inP)) := by
    have h1 : (⨆ x ∈ (BI I).image some, VsW x) =
        ⨆ p ∈ BI I, VsW (some p) := by
      apply le_antisymm
      · refine iSup₂_le fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact le_biSup (fun p => VsW (some p)) hp
      · refine iSup₂_le fun p hp =>
          le_biSup VsW (Finset.mem_image_of_mem some hp)
    rw [h1]
    simp only [VsW, biSup_sup_eq, Submodule.map_iSup, sup_assoc]
  -- Helper for disjoint direct sum of 4 blocks
  have hdisj_3 : ∀ (SE : Submodule F ECoord) (SV : Submodule F VandCoord)
      (SS : Submodule F SingPad) (SP : Submodule F PairPad),
      Module.finrank F ((SE.map inE ⊔ (SV.map inV ⊔ (SS.map inS ⊔ SP.map inP))) : Submodule F W) =
        Module.finrank F SE + Module.finrank F SV + Module.finrank F SS + Module.finrank F SP := by
    intro SE SV SS SP
    have hinE : Function.Injective inE := fun _ _ h => (Prod.ext_iff.mp h).1
    have hinV : Function.Injective inV := fun _ _ h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
    have hinS : Function.Injective inS := fun _ _ h => (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2).1
    have hinP : Function.Injective inP := fun _ _ h => (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2).2
    have h1 : SE.map inE ⊓ (SV.map inV ⊔ (SS.map inS ⊔ SP.map inP)) = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨xE, xV, xS, xP⟩ ⟨hE, hrest⟩
      obtain ⟨_, _, ha⟩ := Submodule.mem_map.mp hE
      have hfst0 : xE = 0 := by
        obtain ⟨y₁, hy₁, y₂, hy₂, hsum1⟩ := Submodule.mem_sup.mp hrest
        obtain ⟨_, _, rfl⟩ := Submodule.mem_map.mp hy₁
        obtain ⟨z₁, hz₁, z₂, hz₂, hsum2⟩ := Submodule.mem_sup.mp hy₂
        obtain ⟨_, _, rfl⟩ := Submodule.mem_map.mp hz₁
        obtain ⟨_, _, rfl⟩ := Submodule.mem_map.mp hz₂
        rw [← hsum2] at hsum1
        have h0 : (0 : ECoord) + (0 + 0) = xE := (Prod.ext_iff.mp hsum1).1
        simpa using h0.symm
      have hsnd0 : (xV, xS, xP) = 0 := (Prod.ext_iff.mp ha).2.symm
      exact Prod.ext hfst0 hsnd0
    have h2 : SV.map inV ⊓ (SS.map inS ⊔ SP.map inP) = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨xE, xV, xS, xP⟩ ⟨hV, hrest⟩
      obtain ⟨_, _, ha⟩ := Submodule.mem_map.mp hV
      obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := Submodule.mem_sup.mp hrest
      obtain ⟨_, _, rfl⟩ := Submodule.mem_map.mp hz₁
      obtain ⟨_, _, rfl⟩ := Submodule.mem_map.mp hz₂
      have hE0 : xE = 0 := (Prod.ext_iff.mp ha).1.symm
      have hV0 : xV = 0 := by
        have h0 : (0 : VandCoord) + 0 = xV := (Prod.ext_iff.mp (Prod.ext_iff.mp hsum).2).1
        simpa using h0.symm
      have hSP0 : (xS, xP) = 0 := (Prod.ext_iff.mp (Prod.ext_iff.mp ha).2).2.symm
      exact Prod.ext hE0 (Prod.ext hV0 hSP0)
    have h3 : SS.map inS ⊓ SP.map inP = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨xE, xV, xS, xP⟩ ⟨hS, hP⟩
      obtain ⟨_, _, ha⟩ := Submodule.mem_map.mp hS
      obtain ⟨_, _, hb⟩ := Submodule.mem_map.mp hP
      have hE0 : xE = 0 := (Prod.ext_iff.mp ha).1.symm
      have hV0 : xV = 0 := (Prod.ext_iff.mp (Prod.ext_iff.mp ha).2).1.symm
      have hS0 : xS = 0 := (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hb).2).2).1.symm
      have hP0 : xP = 0 := (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp ha).2).2).2.symm
      exact Prod.ext hE0 (Prod.ext hV0 (Prod.ext hS0 hP0))
    have fr1 := Submodule.finrank_sup_add_finrank_inf_eq (SE.map inE) (SV.map inV ⊔ (SS.map inS ⊔ SP.map inP))
    have fr2 := Submodule.finrank_sup_add_finrank_inf_eq (SV.map inV) (SS.map inS ⊔ SP.map inP)
    have fr3 := Submodule.finrank_sup_add_finrank_inf_eq (SS.map inS) (SP.map inP)
    rw [h1, finrank_bot, add_zero] at fr1
    rw [h2, finrank_bot, add_zero] at fr2
    rw [h3, finrank_bot, add_zero] at fr3
    rw [fr1, fr2, fr3, finrank_map_of_injective hinE, finrank_map_of_injective hinV,
      finrank_map_of_injective hinS, finrank_map_of_injective hinP]
    omega
  by_cases hd : none ∈ I.biUnion A
  · -- Case: dealer none ∈ I.biUnion A
    have hAI : I.biUnion A = insert none ((BI I).image some) := by rw [hAI_eq I, if_pos hd]
    rw [hAI, depth0Polymatroid_eq_with_dealer]
    have hsup_d : (⨆ x ∈ insert none ((BI I).image some), VsW x) =
        ((⨆ p ∈ BI I, VE p) ⊔ (F ∙ (fun _ : M => (1 : F)))).map inE ⊔
        ((⨆ p ∈ BI I, VV p).map inV ⊔
        ((⨆ p ∈ BI I, VS p).map inS ⊔ (⨆ p ∈ BI I, VP p).map inP)) := by
      have hins : (⨆ x ∈ insert none ((BI I).image some), VsW x) =
          VsW none ⊔ ⨆ x ∈ (BI I).image some, VsW x := by
        apply le_antisymm
        · refine iSup₂_le fun x hx => ?_
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact le_sup_left
          · exact (le_biSup VsW hx).trans le_sup_right
        · exact sup_le (le_biSup VsW (Finset.mem_insert_self none ((BI I).image some)))
            (iSup₂_le fun x hx => le_biSup VsW (Finset.mem_insert_of_mem hx))
      rw [hins, hB_split, Submodule.map_sup]
      have hdeal : VsW none = (F ∙ (fun _ : M => (1 : F))).map inE := by
        simp [VsW, vDealer, Submodule.map_span]
      rw [hdeal]; ac_rfl
    rw [hsup_d, hdisj_3, hVV_rank, hVS_rank, hVP_rank]
    have hv1_ne : (fun _ : M => (1 : F)) ≠ 0 := by
      intro h; obtain ⟨J₀, hJ₀⟩ := hM_ne
      exact one_ne_zero (congrFun h ⟨J₀, hJ₀⟩)
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ p ∈ BI I, VE p : Submodule F ECoord) (F ∙ (fun _ : M => (1 : F)))
    rw [finrank_span_singleton hv1_ne] at hsup_inf
    by_cases hq : Γ.qualified (BI I)
    · have hmem : (fun _ : M => (1 : F)) ∈ (⨆ p ∈ BI I, VE p : Submodule F ECoord) :=
        (hVE_rank (BI I)).2.mpr ((hqual_iff I).mp hq)
      have hle : (F ∙ (fun _ : M => (1 : F))) ≤ (⨆ p ∈ BI I, VE p : Submodule F ECoord) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      rw [inf_of_le_right hle, finrank_span_singleton hv1_ne] at hsup_inf
      have hfrE : Module.finrank F ((⨆ p ∈ BI I, VE p) ⊔ F ∙ (fun _ : M => (1 : F)) : Submodule F ECoord) =
          (Finset.univ.filter fun J : M => (BI I ∩ UJ J).Nonempty).card := by
        rw [← (hVE_rank (BI I)).1]; omega
      rw [hfrE, hpart_total (BI I)]
      have hind : Γ.indicator (BI I) = 1 := by simp [MonotoneAccessStructure.indicator, hq]
      rw [hind]; push_cast; ring
    · have hnotmem : (fun _ : M => (1 : F)) ∉ (⨆ p ∈ BI I, VE p : Submodule F ECoord) :=
        fun h => hq ((hqual_iff I).mpr ((hVE_rank (BI I)).2.mp h))
      have hbot : (⨆ p ∈ BI I, VE p : Submodule F ECoord) ⊓ (F ∙ (fun _ : M => (1 : F))) = ⊥ := by
        rw [eq_bot_iff]; rintro y ⟨hy1, hy2⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy2
        by_cases ha : a = 0
        · simp [ha]
        · exfalso
          have : (fun _ : M => (1 : F)) ∈ (⨆ p ∈ BI I, VE p : Submodule F ECoord) := by
            have := Submodule.smul_mem _ a⁻¹ hy1
            simpa [inv_smul_smul₀ ha] using this
          exact hnotmem this
      rw [hbot, finrank_bot, add_zero] at hsup_inf
      have hfrE : Module.finrank F ((⨆ p ∈ BI I, VE p) ⊔ F ∙ (fun _ : M => (1 : F)) : Submodule F ECoord) =
          (Finset.univ.filter fun J : M => (BI I ∩ UJ J).Nonempty).card + 1 := by
        rw [← (hVE_rank (BI I)).1]; exact hsup_inf
      rw [hfrE]
      have htot := hpart_total (BI I)
      have hnat : (Finset.univ.filter fun J : M => (BI I ∩ UJ J).Nonempty).card + 1 +
          (∑ J : M, ∑ ℓ ∈ Finset.Ico 2 (UJ J).card, min (BI I ∩ UJ J).card ℓ) +
          (∑ p ∈ BI I, (depth0Const r - singCount p)) +
          (∑ e ∈ ((Finset.univ : Finset P).powersetCard 2).filter (fun e => (BI I ∩ e).Nonempty),
            (depth0Const r - pairCount e)) =
          depth0Const r * csirmazProfile Finset.univ (BI I) + 1 := by omega
      rw [hnat]
      have hind : Γ.indicator (BI I) = 0 := by simp [MonotoneAccessStructure.indicator, hq]
      rw [hind]; push_cast; ring
  · -- Case: dealer none ∉ I.biUnion A
    have hAI : I.biUnion A = (BI I).image some := by rw [hAI_eq I, if_neg hd]
    rw [hAI, depth0Polymatroid_eq_without_dealer, hB_split, hdisj_3, (hVE_rank (BI I)).1,
      hVV_rank, hVS_rank, hVP_rank, hpart_total (BI I)]
    push_cast; rfl

/-! ### 6. Depth-0 Superlinear Barrier (`r ≥ 2 + ε log₂ n`) -/

/-- **Depth-0 Barrier (Theorem 3, final sentence).**
    If `n ≥ 1`, `r ≥ 2`, `ε > 0`, and `n^(1 + ε) ≤ c_r * n`, then `2 + ε * log₂ n ≤ r`. -/
theorem depth0_arity_barrier {n r : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hbound : (n : ℝ) ^ (1 + ε) ≤ (depth0Const r : ℝ) * (n : ℝ)) :
    2 + ε * Real.logb 2 (n : ℝ) ≤ (r : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcr : (depth0Const r : ℝ) ≤ (2 : ℝ) ^ (r - 2) := by exact_mod_cast depth0Const_le_two_pow r
  have h1 : (n : ℝ) ^ ε * (n : ℝ) ≤ (2 : ℝ) ^ (r - 2) * (n : ℝ) := by
    calc (n : ℝ) ^ ε * (n : ℝ) = (n : ℝ) ^ (1 + ε) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
      _ ≤ (depth0Const r : ℝ) * (n : ℝ) := hbound
      _ ≤ (2 : ℝ) ^ (r - 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hcr (le_of_lt hn_pos)
  have h2 : (n : ℝ) ^ ε ≤ (2 : ℝ) ^ (r - 2) := le_of_mul_le_mul_right h1 hn_pos
  have h3 : Real.logb 2 ((n : ℝ) ^ ε) ≤ Real.logb 2 ((2 : ℝ) ^ (r - 2)) :=
    Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hn_pos ε) h2
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h3
  have hr_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
    rw [Nat.cast_sub hr]; norm_num
  linarith

end InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings
