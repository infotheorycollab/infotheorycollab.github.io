import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.InterBoundsCore
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.ProjGap

/-!
# Section VI (Part 2b): Conditional Intersection Bounds (Proposition 3)

Completes **Proposition 3 (`prop:inter-bounds`)**:
- Connects right-multiplication by rank-`j` matrices to `projEntropy Q V_A` (`discEntropy_pushforward_matProjD`);
- Partial overlap bound (`1 ≤ j < r`) via Lemma 12 (`lem_cond_type`) + strict projection gap;
- Strict entropy increase `H_q(∑_{ν=1}^s X_ν A_{i_ν}) > H` for retained total-overlap patterns
  (eq. (36) of the manuscript) and uniform margin `η₁ > 0`;
- Non-identical shifted Hoeffding bound via concavity of entropy + `hoeffding_prod_abs`;
- Total overlap bound (`j = r`) via pointwise domination by `Q^m`;
- Full **Proposition 3 (`prop_inter_bounds`)** combining Part 1 (from `InterBoundsCore`) and Part 2.
-/

open scoped BigOperators Classical
open Finset Module

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section InterBounds

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFiniteIB {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

local instance instFiniteRandLinMapIB {b k m : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} :
    Finite (RandLinMap U k m) :=
  Finite.of_injective (fun G : RandLinMap U k m => (G : (Fin k → 𝔽) → (Fin m → U)))
    DFunLike.coe_injective

private lemma minorityCost_eq_zero_iff {b r : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (v : QuotD U (r + 1)) : minorityCost v = 0 ↔ v = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  constructor
  · intro h
    have hcost : tupleMinorityCost (fun i => (x i).1) = 0 := h
    obtain ⟨y, _, hy⟩ := Finset.exists_min_image (univ : Finset (Fin b → 𝔽))
      (fun y => ∑ i : Fin (r + 1), hammingDist (x i).1 y) Finset.univ_nonempty
    have hmin : tupleMinorityCost (fun i => (x i).1) = ∑ i : Fin (r + 1), hammingDist (x i).1 y := by
      unfold tupleMinorityCost
      apply le_antisymm
      · exact Finset.inf'_le (fun y' => ∑ i : Fin (r + 1), hammingDist (x i).1 y') (mem_univ y)
      · exact Finset.le_inf' _ _ fun y' hy' => hy y' hy'
    rw [hmin] at hcost
    have hall : ∀ i : Fin (r + 1), (x i).1 = y := by
      intro i
      have hdi : hammingDist (x i).1 y = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hcost)
      funext j
      by_contra hne
      have hpos : 0 < hammingDist (x i).1 y := by
        simp only [hammingDist, hammingWt, Finset.card_pos]
        exact ⟨j, mem_filter.mpr ⟨mem_univ j, sub_ne_zero.mpr hne⟩⟩
      omega
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨x 0, ?_⟩
    funext i
    exact Subtype.ext ((hall i).trans (hall 0).symm)
  · rintro h
    rw [h]
    change tupleMinorityCost (fun _ : Fin (r + 1) => (0 : Fin b → 𝔽)) = 0
    unfold tupleMinorityCost
    apply Nat.eq_zero_of_le_zero
    calc (univ.inf' Finset.univ_nonempty fun y : Fin b → 𝔽 =>
            ∑ _ : Fin (r + 1), hammingDist (0 : Fin b → 𝔽) y)
        ≤ ∑ _ : Fin (r + 1), hammingDist (0 : Fin b → 𝔽) 0 :=
          Finset.inf'_le (fun y : Fin b → 𝔽 => ∑ _ : Fin (r + 1), hammingDist (0 : Fin b → 𝔽) y) (mem_univ 0)
      _ = 0 := Finset.sum_eq_zero fun _ _ => by simp [hammingDist, hammingWt]

/-! ### Matrix Projections and Connection to `projEntropy` -/

/-- Canonical injection `𝔽^r →ₗ[𝔽] E` (`E = zeroSumHyperplane 𝔽 (r + 1)`):
`c ↦ (c_0, ..., c_{r-1}, -∑_i c_i)`. -/
def colToE (r : ℕ) : (Fin r → 𝔽) →ₗ[𝔽] zeroSumHyperplane 𝔽 (r + 1) where
  toFun c := ⟨Fin.snoc c (-∑ i : Fin r, c i), by
    change ∑ i : Fin (r + 1), Fin.snoc c (-∑ j : Fin r, c j) i = 0
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext; funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last, Finset.sum_add_distrib, add_comm]
  map_smul' a c := by
    apply Subtype.ext; funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last, Finset.mul_sum]

lemma colToE_injective (r : ℕ) : Function.Injective (colToE (𝔽 := 𝔽) r) := by
  intro c₁ c₂ h
  funext j
  have h1 := congr_fun (congr_arg Subtype.val h) j.castSucc
  simpa [colToE, Fin.snoc_castSucc] using h1

/-- Exact pairing identity: `pairingEV (colToE r c) v = ∑ i, c i • quotDEquiv U r v i`. -/
lemma pairingEV_colToE {b r : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (c : Fin r → 𝔽) (v : QuotD U (r + 1)) :
    pairingEV (colToE r c) v = ∑ i : Fin r, c i • quotDEquiv U r v i := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change ∑ i : Fin (r + 1), (colToE r c).1 i • x i =
    ∑ i : Fin r, c i • (x i.castSucc - x (Fin.last r))
  rw [Fin.sum_univ_castSucc]
  simp only [colToE, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.snoc_last,
    smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, sub_eq_add_neg]
  congr 1
  exact neg_smul (∑ i : Fin r, c i) (x (Fin.last r))

/-- Right-multiplication map `QuotD U (r + 1) → (Fin j → U)` by a matrix `A : Matrix (Fin r) (Fin j) 𝔽`. -/
def matProjD {b r j : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (A : Matrix (Fin r) (Fin j) 𝔽) (v : QuotD U (r + 1)) : Fin j → U :=
  fun s => ∑ i : Fin r, A i s • quotDEquiv U r v i

/-- Right-multiplication map `QuotD U (r + 1) →ₗ[𝔽] QuotD U (r + 1)` by a square matrix `A`. -/
def matRightActD {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (A : Matrix (Fin r) (Fin r) 𝔽) : QuotD U (r + 1) →ₗ[𝔽] QuotD U (r + 1) :=
  (quotDEquiv U r).symm.toLinearMap.comp ((matRightActU U A).comp (quotDEquiv U r).toLinearMap)

/-- The entropy of `matProjD U A` equals `projEntropy T V_A` where `V_A ≤ E` is spanned by
the columns of `A` under `colToE`. -/
lemma discEntropy_pushforward_matProjD {b r j : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (A : Matrix (Fin r) (Fin j) 𝔽) (T : QuotD U (r + 1) → ℝ) :
    let V_A : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) :=
      Submodule.span 𝔽 (Set.range fun s : Fin j => colToE r (fun i => A i s))
    discEntropy (Fintype.card 𝔽) (pushforward (matProjD U A) T) = projEntropy T V_A := by
  intro V_A
  -- Define `evalCols : (V_A → U) → (Fin j → U)` by evaluating at the spanning vectors `colToE r (col_s)`
  let gen : Fin j → V_A := fun s =>
    ⟨colToE r (fun i => A i s), Submodule.subset_span ⟨s, rfl⟩⟩
  let evalCols : (V_A → U) → (Fin j → U) := fun f s => f (gen s)
  -- `evalCols ∘ projMap V_A = matProjD U A`
  have hcomp : ∀ v : QuotD U (r + 1), evalCols (projMap V_A v) = matProjD U A v := by
    intro v; funext s
    change pairingEV (colToE r (fun i => A i s)) v = ∑ i : Fin r, A i s • quotDEquiv U r v i
    exact pairingEV_colToE (fun i => A i s) v
  -- `evalCols` is injective on the range of `projMap V_A` because `projMap V_A v` is `𝔽`-linear in `u ∈ V_A`
  have hinj_on : ∀ v₁ v₂ : QuotD U (r + 1),
      matProjD U A v₁ = matProjD U A v₂ → projMap V_A v₁ = projMap V_A v₂ := by
    intro v₁ v₂ heq
    funext ⟨u, hu⟩
    change pairingEV u v₁ = pairingEV u v₂
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨s, rfl⟩
      have hs := congr_fun heq s
      change pairingEV (colToE r (fun i => A i s)) v₁ = pairingEV (colToE r (fun i => A i s)) v₂
      rw [pairingEV_colToE, pairingEV_colToE]; exact hs
    · change pairingEV (0 : zeroSumHyperplane 𝔽 (r + 1)) v₁ = pairingEV (0 : zeroSumHyperplane 𝔽 (r + 1)) v₂
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ v₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ v₂
      change (∑ i : Fin (r + 1), (0 : 𝔽) • x₁ i) = ∑ i : Fin (r + 1), (0 : 𝔽) • x₂ i
      simp
    · intro x y _ _ hx hy
      have hadd : ∀ v : QuotD U (r + 1), pairingEV (x + y) v = pairingEV x v + pairingEV y v := by
        intro v; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change ∑ i : Fin (r + 1), (x.1 i + y.1 i) • z i =
          (∑ i : Fin (r + 1), x.1 i • z i) + ∑ i : Fin (r + 1), y.1 i • z i
        simp [add_smul, Finset.sum_add_distrib]
      change pairingEV (x + y) v₁ = pairingEV (x + y) v₂
      rw [hadd v₁, hadd v₂, hx, hy]
    · intro c x _ hx
      have hsmul : ∀ v : QuotD U (r + 1), pairingEV (c • x) v = c • pairingEV x v := by
        intro v; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change ∑ i : Fin (r + 1), (c * x.1 i) • z i = c • ∑ i : Fin (r + 1), x.1 i • z i
        simp [mul_smul, Finset.smul_sum]
      change pairingEV (c • x) v₁ = pairingEV (c • x) v₂
      rw [hsmul v₁, hsmul v₂, hx]
  -- Two maps with identical fibers have identical pushforward entropy!
  unfold projEntropy discEntropy
  congr 1
  -- Match nonzero terms in `∑ y, P y * logq q (P y)` via bijection between images
  let img₁ : Finset (Fin j → U) := univ.image (matProjD U A)
  let img₂ : Finset (V_A → U) := univ.image (projMap V_A)
  have hzero₁ : ∀ y ∉ img₁, pushforward (matProjD U A) T y = 0 := by
    intro y hy; unfold pushforward
    have hfilt : (univ.filter fun v : QuotD U (r + 1) => matProjD U A v = y) = ∅ := by
      ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hy (mem_image.mpr ⟨v, mem_univ v, h⟩)
    rw [hfilt, Finset.sum_empty]
  have hzero₂ : ∀ y ∉ img₂, pushforward (projMap V_A) T y = 0 := by
    intro y hy; unfold pushforward
    have hfilt : (univ.filter fun v : QuotD U (r + 1) => projMap V_A v = y) = ∅ := by
      ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hy (mem_image.mpr ⟨v, mem_univ v, h⟩)
    rw [hfilt, Finset.sum_empty]
  rw [← Finset.sum_subset (Finset.subset_univ img₁) (fun y _ hy => by rw [hzero₁ y hy, zero_mul]),
      ← Finset.sum_subset (Finset.subset_univ img₂) (fun y _ hy => by rw [hzero₂ y hy, zero_mul])]
  symm
  refine Finset.sum_nbij evalCols ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, img₂, img₁, mem_image, mem_univ, true_and] at hf ⊢
    rcases hf with ⟨v, rfl⟩
    exact ⟨v, (hcomp v).symm⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_coe, img₂, mem_image, mem_univ, true_and] at hf₁ hf₂
    rcases hf₁ with ⟨v₁, rfl⟩
    rcases hf₂ with ⟨v₂, rfl⟩
    rw [hcomp v₁, hcomp v₂] at heq
    exact hinj_on v₁ v₂ heq
  · intro g hg
    simp only [Finset.mem_coe, img₁, mem_image, mem_univ, true_and] at hg
    rcases hg with ⟨v, rfl⟩
    exact ⟨projMap V_A v, by simp only [Finset.mem_coe, img₂, mem_image, mem_univ, true_and]; exact ⟨v, rfl⟩,
      hcomp v⟩
  · intro f hf
    simp only [Finset.mem_coe, img₂, mem_image, mem_univ, true_and] at hf
    rcases hf with ⟨v₀, rfl⟩
    have hpf : pushforward (projMap V_A) T (projMap V_A v₀) =
        pushforward (matProjD U A) T (evalCols (projMap V_A v₀)) := by
      unfold pushforward
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp only [mem_filter, mem_univ, true_and, hcomp v₀]
      exact ⟨fun h => by rw [← hcomp v, h, hcomp v₀], fun h => hinj_on v v₀ h⟩
    rw [hpf]

/-! ### Chain Rule and Independent-Sum Entropy Lower Bound -/

/-- Exact deterministic chain rule for `natEntropy`:
`H(Z) = H(π(Z)) + ∑_{w : P_W(w) > 0} P_W(w) H(Z | π(Z) = w)`. -/
lemma natEntropy_chain_det {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (π : α → β) {P : α → ℝ} (hP : IsProbDist P) :
    let PW := pushforward π P
    natEntropy P = natEntropy PW +
      ∑ w ∈ univ.filter (fun w : β => 0 < PW w),
        PW w * natEntropy (fun a : α => if π a = w then P a / PW w else 0) := by
  intro PW
  have hPW : IsProbDist PW := pushforward_isProbDist π hP
  -- Expand each conditional entropy term
  have hcond : ∀ w ∈ univ.filter (fun w : β => 0 < PW w),
      PW w * natEntropy (fun a : α => if π a = w then P a / PW w else 0) =
        PW w * Real.log (PW w) - ∑ a ∈ univ.filter (fun a : α => π a = w), P a * Real.log (P a) := by
    intro w hw
    have hPw : 0 < PW w := (mem_filter.mp hw).2
    unfold natEntropy
    rw [mul_neg, Finset.mul_sum]
    have hsum_filt : ∑ a : α, PW w * ((if π a = w then P a / PW w else 0) *
          Real.log (if π a = w then P a / PW w else 0)) =
        ∑ a ∈ univ.filter (fun a : α => π a = w), P a * Real.log (P a) - PW w * Real.log (PW w) := by
      rw [← Finset.sum_subset (Finset.subset_univ (univ.filter fun a => π a = w))
        (fun a _ ha => by
          have hne : π a ≠ w := fun h => ha (mem_filter.mpr ⟨mem_univ a, h⟩)
          simp [hne])]
      have hterm : ∀ a ∈ univ.filter (fun a : α => π a = w),
          PW w * ((if π a = w then P a / PW w else 0) * Real.log (if π a = w then P a / PW w else 0)) =
          P a * Real.log (P a) - P a * Real.log (PW w) := by
        intro a ha
        have hπ : π a = w := (mem_filter.mp ha).2
        rw [if_pos hπ]
        by_cases hPa : P a = 0
        · simp [hPa]
        · have hPa_pos : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hPa)
          rw [Real.log_div hPa_pos.ne' hPw.ne']
          field_simp [hPw.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    rw [hsum_filt]; ring
  rw [Finset.sum_congr rfl hcond, Finset.sum_sub_distrib]
  -- Match `∑_{w : PW w > 0} PW w * log (PW w)` with `- natEntropy PW`
  have hPW_sum : ∑ w ∈ univ.filter (fun w : β => 0 < PW w), PW w * Real.log (PW w) = -natEntropy PW := by
    unfold natEntropy; rw [neg_neg]
    exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
      have hle : PW w ≤ 0 := not_lt.mp fun h => hw (mem_filter.mpr ⟨mem_univ w, h⟩)
      have h0 : PW w = 0 := le_antisymm hle (hPW.1 w)
      simp [h0]
  -- Match `∑_{w : PW w > 0} ∑_{a : π a = w} P a * log (P a)` with `- natEntropy P`
  have hP_sum : ∑ w ∈ univ.filter (fun w : β => 0 < PW w),
      ∑ a ∈ univ.filter (fun a : α => π a = w), P a * Real.log (P a) = -natEntropy P := by
    unfold natEntropy; rw [neg_neg]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := (univ : Finset β))
      (g := π) (f := fun a => P a * Real.log (P a)) (fun _ _ => mem_univ _)
    rw [← hfib]
    exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
      have hle : PW w ≤ 0 := not_lt.mp fun h => hw (mem_filter.mpr ⟨mem_univ w, h⟩)
      have h0 : PW w = 0 := le_antisymm hle (hPW.1 w)
      apply Finset.sum_eq_zero; intro a ha
      have hPa0 : P a = 0 := by
        have hle2 : P a ≤ PW w := Finset.single_le_sum (fun x _ => hP.1 x) ha
        linarith [hP.1 a]
      simp [hPa0]
  rw [hPW_sum, hP_sum]; ring

/-- Independent-sum entropy lower bound (eq. (37) of the manuscript):
If `X ~ P_X` and `Y ~ P_Y` are independent, `Z = f X + g Y`, and `π : γ →+ δ` annihilates `g Y`,
then `natEntropy(Z) ≥ natEntropy(π ∘ f) + natEntropy(g)`. -/
lemma natEntropy_indep_sum_ge {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] [AddCommGroup γ] [AddCommGroup δ]
    (P_X : α → ℝ) (hPX : IsProbDist P_X)
    (P_Y : β → ℝ) (hPY : IsProbDist P_Y)
    (f : α → γ) (g : β → γ) (π : γ →+ δ)
    (hker : ∀ y : β, π (g y) = 0) :
    let P_prod : α × β → ℝ := fun xy => P_X xy.1 * P_Y xy.2
    let P_Z : γ → ℝ := pushforward (fun xy : α × β => f xy.1 + g xy.2) P_prod
    natEntropy (pushforward (fun x : α => π (f x)) P_X) + natEntropy (pushforward g P_Y) ≤
      natEntropy P_Z := by
  intro P_prod P_Z
  have hP_prod : IsProbDist P_prod := by
    refine ⟨fun xy => mul_nonneg (hPX.1 xy.1) (hPY.1 xy.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [P_prod, ← Finset.mul_sum, hPY.2, mul_one, hPX.2]
  have hPZ : IsProbDist P_Z := pushforward_isProbDist _ hP_prod
  -- Pushforward of `P_Z` under `π` equals `pushforward (π ∘ f) P_X`!
  have hπZ : pushforward π P_Z = pushforward (fun x : α => π (f x)) P_X := by
    funext w
    unfold pushforward P_Z P_prod
    -- Expand `∑_{z : π z = w} ∑_{(x,y) : f x + g y = z} P_X x * P_Y y`
    calc ∑ z ∈ univ.filter (fun z : γ => π z = w),
          ∑ xy ∈ univ.filter (fun xy : α × β => f xy.1 + g xy.2 = z), P_X xy.1 * P_Y xy.2
        = ∑ xy ∈ univ.filter (fun xy : α × β => π (f xy.1 + g xy.2) = w), P_X xy.1 * P_Y xy.2 := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := univ.filter (fun xy : α × β => π (f xy.1 + g xy.2) = w))
            (t := univ.filter (fun z : γ => π z = w))
            (g := fun xy : α × β => f xy.1 + g xy.2)
            (fun xy hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxy).2⟩)]
          apply Finset.sum_congr rfl; intro z hz
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext xy; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨by rw [h]; exact (mem_filter.mp hz).2, h⟩, fun h => h.2⟩
      _ = ∑ xy ∈ univ.filter (fun xy : α × β => π (f xy.1) = w), P_X xy.1 * P_Y xy.2 := by
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext xy; simp [map_add, hker]
      _ = ∑ x ∈ univ.filter (fun x : α => π (f x) = w), P_X x := by
          have h1 : (univ.filter (fun xy : α × β => π (f xy.1) = w)) =
              (univ.filter (fun x : α => π (f x) = w)) ×ˢ (univ : Finset β) := by
            ext ⟨x, y⟩; simp
          rw [h1, Finset.sum_product]
          simp_rw [← Finset.mul_sum, hPY.2, mul_one]
  -- Apply chain rule to `P_Z` and `π`
  have hchain := natEntropy_chain_det π hPZ
  rw [hπZ] at hchain
  let PW := pushforward (fun x : α => π (f x)) P_X
  have hPW : IsProbDist PW := pushforward_isProbDist _ hPX
  -- For each `w` with `PW w > 0`, conditional law `P_Z(· | π Z = w)` is a convex combination of shifts of `pushforward g P_Y`
  have hcond_ge : ∀ w ∈ univ.filter (fun w : δ => 0 < PW w),
      natEntropy (pushforward g P_Y) ≤
        natEntropy (fun z : γ => if π z = w then P_Z z / PW w else 0) := by
    intro w hw
    have hPw : 0 < PW w := (mem_filter.mp hw).2
    let wt : α → ℝ := fun x => if π (f x) = w then P_X x / PW w else 0
    have hwt : IsProbDist wt := by
      refine ⟨fun x => by dsimp only [wt]; split_ifs <;> [exact div_nonneg (hPX.1 x) hPw.le; exact le_rfl], ?_⟩
      dsimp only [wt]
      rw [← Finset.sum_filter, ← Finset.sum_div]
      exact div_self hPw.ne'
    let P_shift : α → γ → ℝ := fun x z => pushforward g P_Y (z - f x)
    have hP_shift : ∀ x : α, IsProbDist (P_shift x) := fun x => by
      have hPg : IsProbDist (pushforward g P_Y) := pushforward_isProbDist g hPY
      refine ⟨fun z => hPg.1 (z - f x), ?_⟩
      simpa [P_shift, hPg.2] using Equiv.sum_comp (Equiv.subRight (f x)) (pushforward g P_Y)
    have hmix : (fun z : γ => if π z = w then P_Z z / PW w else 0) =
        (fun z : γ => ∑ x : α, wt x * P_shift x z) := by
      funext z
      by_cases hπz : π z = w
      · rw [if_pos hπz]
        have hPZ_z : P_Z z = ∑ x ∈ univ.filter (fun x : α => π (f x) = w), P_X x * P_shift x z := by
          unfold P_Z P_prod pushforward P_shift
          have h1 : (univ.filter fun xy : α × β => f xy.1 + g xy.2 = z) =
              (univ.filter fun x : α => π (f x) = w).biUnion
                (fun x => (univ.filter fun y : β => g y = z - f x).map
                  ⟨fun y => (x, y), fun y₁ y₂ h => (Prod.mk.inj h).2⟩) := by
            ext ⟨x, y⟩
            simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_map, Function.Embedding.coeFn_mk]
            constructor
            · intro hxy
              have hπx : π (f x) = w := by
                have := congr_arg π hxy; rw [map_add, hker, add_zero] at this; exact this.trans hπz
              exact ⟨x, hπx, y, eq_sub_of_add_eq' hxy, rfl⟩
            · rintro ⟨x', _, y', hy', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact add_eq_of_eq_sub' hy'
          rw [h1, Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_map]
            change ∑ y ∈ univ.filter (fun y : β => g y = z - f x), P_X x * P_Y y =
              P_X x * ∑ y ∈ univ.filter (fun y : β => g y = z - f x), P_Y y
            rw [← Finset.mul_sum]
          · intro x₁ _ x₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro ⟨x, y⟩ h₁ h₂
            simp only [mem_map, Function.Embedding.coeFn_mk] at h₁ h₂
            rcases h₁ with ⟨_, _, h1'⟩; rcases h₂ with ⟨_, _, h2'⟩
            exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
        rw [hPZ_z, Finset.sum_div]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (univ.filter fun x => π (f x) = w))
          (fun x _ hx => by simp [wt, show π (f x) ≠ w from fun h => hx (mem_filter.mpr ⟨mem_univ x, h⟩)])]
        apply Finset.sum_congr rfl; intro x hx
        have hπx : π (f x) = w := (mem_filter.mp hx).2
        simp [wt, hπx, div_mul_eq_mul_div]
      · rw [if_neg hπz]
        symm; apply Finset.sum_eq_zero; intro x _
        by_cases hπx : π (f x) = w
        · have hshift0 : P_shift x z = 0 := by
            unfold P_shift pushforward
            apply Finset.sum_eq_zero; intro y hy
            exfalso
            have hgy : g y = z - f x := (mem_filter.mp hy).2
            have := congr_arg π hgy
            rw [hker, map_sub, hπx] at this
            exact hπz (sub_eq_zero.mp this.symm)
          simp [hshift0]
        · simp [wt, hπx]
    rw [hmix]
    have hconc := natEntropy_concave hwt hP_shift
    have hent_shift : ∀ x : α, natEntropy (P_shift x) = natEntropy (pushforward g P_Y) := fun x => by
      unfold natEntropy P_shift; congr 1
      exact Equiv.sum_comp (Equiv.subRight (f x)) (fun z => pushforward g P_Y z * Real.log (pushforward g P_Y z))
    simp_rw [hent_shift, ← Finset.sum_mul, hwt.2, one_mul] at hconc
    exact hconc
  -- Sum `PW w * natEntropy (pushforward g P_Y)` over `{w : PW w > 0}`
  have hsum_PW : ∑ w ∈ univ.filter (fun w : δ => 0 < PW w), PW w = 1 := by
    rw [← hPW.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw =>
      le_antisymm (not_lt.mp fun h => hw (mem_filter.mpr ⟨mem_univ w, h⟩)) (hPW.1 w)
  have h2 : natEntropy (pushforward g P_Y) ≤
      ∑ w ∈ univ.filter (fun w : δ => 0 < PW w),
        PW w * natEntropy (fun z : γ => if π z = w then P_Z z / PW w else 0) := by
    calc natEntropy (pushforward g P_Y)
        = (∑ w ∈ univ.filter (fun w : δ => 0 < PW w), PW w) * natEntropy (pushforward g P_Y) := by
          rw [hsum_PW, one_mul]
      _ = ∑ w ∈ univ.filter (fun w : δ => 0 < PW w), PW w * natEntropy (pushforward g P_Y) :=
          Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hcond_ge w hw) (hPW.1 w)
  linarith

/-! ### Retained Total-Overlap Patterns and Strict Entropy Increase (Eq. (36)) -/

/-- Row space of an `r × r` matrix `A` as a submodule of `Fin r → 𝔽`. -/
def matRowSpace {r : ℕ} (A : Matrix (Fin r) (Fin r) 𝔽) : Submodule 𝔽 (Fin r → 𝔽) :=
  Submodule.span 𝔽 (Set.range fun i : Fin r => fun j : Fin r => A i j)

/-- Distribution of the independent sum `∑_{ν=1}^s X_ν A_ν` where `X_ν ~ Q` i.i.d. -/
def retainedSumDist {b r s : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (Q : QuotD U (r + 1) → ℝ) (A : Fin s → Matrix (Fin r) (Fin r) 𝔽) :
    QuotD U (r + 1) → ℝ :=
  pushforward (fun X : Fin s → QuotD U (r + 1) => ∑ ν : Fin s, matRightActD U (A ν) (X ν))
    (fun X : Fin s → QuotD U (r + 1) => ∏ ν : Fin s, Q (X ν))

lemma retainedSumDist_isProbDist {b r s : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {Q : QuotD U (r + 1) → ℝ} (hQ : IsProbDist Q) (A : Fin s → Matrix (Fin r) (Fin r) 𝔽) :
    IsProbDist (retainedSumDist U Q A) := by
  apply pushforward_isProbDist
  refine ⟨fun X => Finset.prod_nonneg fun ν _ => hQ.1 (X ν), ?_⟩
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => hQ.2

/-- A retained tuple `A : Fin s → Matrix (Fin r) (Fin r) 𝔽` (`2 ≤ s ≤ r`) is *valid* if either:
(1) `s = 2`, `A 0` is invertible, and `A 1 ≠ 0`; OR
(2) every `A ν` has `finrank (matRowSpace (A ν)) < r`, and the partial row-space sums strictly
increase to `⊤` at every step `0 = dim W_0 < dim W_1 < ... < dim W_s = r`. -/
def IsValidRetained {r s : ℕ} (A : Fin s → Matrix (Fin r) (Fin r) 𝔽) : Prop :=
  (2 ≤ s ∧ s ≤ r) ∧
  ((∃ h0 : 0 < s, ∃ h1 : 1 < s, IsUnit (A ⟨0, h0⟩).det ∧ A ⟨1, h1⟩ ≠ 0) ∨
   ((∀ ν : Fin s, Module.finrank 𝔽 (matRowSpace (A ν)) < r) ∧
    (∀ a : Fin s,
      Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin s => ν.val < a.val) (fun ν => matRowSpace (A ν))) <
      Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin s => ν.val ≤ a.val) (fun ν => matRowSpace (A ν)))) ∧
    (Finset.sup univ (fun ν : Fin s => matRowSpace (A ν)) = ⊤)))

/-- **Eq. (36)**: For every valid retained pattern `A : Fin s → Matrix (Fin r) (Fin r) 𝔽`,
`H_q(∑_{ν=1}^s X_ν A_ν) > H`. -/
lemma retained_sum_entropy_gt {b r s : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    {z H : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hH_ent : discEntropy (Fintype.card 𝔽) (minorityTilt U (r + 1) z) = H)
    (hproj_gap : ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / (r : ℝ)) * H < projEntropy (minorityTilt U (r + 1) z) V)
    {A : Fin s → Matrix (Fin r) (Fin r) 𝔽} (hvalid : IsValidRetained A) :
    H < discEntropy (Fintype.card 𝔽) (retainedSumDist U (minorityTilt U (r + 1) z) A) := by
  let Q := minorityTilt U (r + 1) z
  have hQ : IsProbDist Q := minorityTilt_isProbDist U (r + 1) hz0
  have hQ_pos : ∀ v : QuotD U (r + 1), 0 < Q v := fun v =>
    div_pos (pow_pos hz0 _) (P_poly_pos U (r + 1) hz0)
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  rcases hvalid with ⟨⟨hs2, hsr⟩, hcase1 | hcase2⟩
  · -- Case 1: `A 0` is invertible and `A 1 ≠ 0`
    rcases hcase1 with ⟨h0, h1, hunit, hA1_ne⟩
    -- Express `∑_{ν} X_ν A_ν = X_0 A_0 + R` where `R = ∑_{ν ≠ 0} X_ν A_ν` is independent of `X_0`
    let f0 : QuotD U (r + 1) → QuotD U (r + 1) := matRightActD U (A ⟨0, h0⟩)
    let gRest : ({ν : Fin s // ν ≠ ⟨0, h0⟩} → QuotD U (r + 1)) → QuotD U (r + 1) :=
      fun Y => ∑ ν : {ν : Fin s // ν ≠ ⟨0, h0⟩}, matRightActD U (A ν.1) (Y ν)
    let PRest_raw : ({ν : Fin s // ν ≠ ⟨0, h0⟩} → QuotD U (r + 1)) → ℝ :=
      fun Y => ∏ ν : {ν : Fin s // ν ≠ ⟨0, h0⟩}, Q (Y ν)
    have hPRest_raw : IsProbDist PRest_raw := by
      refine ⟨fun Y => Finset.prod_nonneg fun _ _ => hQ.1 _, ?_⟩
      rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => hQ.2
    let P_R : QuotD U (r + 1) → ℝ := pushforward gRest PRest_raw
    have hPR : IsProbDist P_R := pushforward_isProbDist gRest hPRest_raw
    -- `f0` is a bijection on `QuotD U (r + 1)` since `A 0` is invertible
    let A0_gl : Matrix.GeneralLinearGroup (Fin r) 𝔽 := Matrix.GeneralLinearGroup.mkOfDetNeZero (A ⟨0, h0⟩) hunit.ne_zero
    have hf0_eq : ∀ v : QuotD U (r + 1), f0 v = glRightActD U A0_gl v := fun v => by
      rfl
    let P₁ : QuotD U (r + 1) → ℝ := pushforward f0 Q
    have hP₁ : IsProbDist P₁ := pushforward_isProbDist f0 hQ
    have hP₁_ent : natEntropy P₁ = natEntropy Q := by
      have : P₁ = pushforward (glRightActD U A0_gl).toEquiv Q :=
        congrArg (fun g => pushforward g Q) (funext hf0_eq)
      rw [this]
      exact natEntropy_map_equiv (glRightActD U A0_gl).toEquiv Q
    -- Unique maximum atom of `P₁` is at `0`!
    have hP₁_max : ∀ v : QuotD U (r + 1), v ≠ 0 → P₁ v < P₁ 0 := by
      intro v hv
      have hpf_eval : ∀ w : QuotD U (r + 1), P₁ w = Q ((glRightActD U A0_gl).symm w) := fun w => by
        unfold P₁ pushforward
        have hfilt : (univ.filter fun x : QuotD U (r + 1) => f0 x = w) =
            {(glRightActD U A0_gl).symm w} := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, hf0_eq]
          exact ⟨fun h => by rw [← h, LinearEquiv.symm_apply_apply],
                 fun h => by rw [h, LinearEquiv.apply_symm_apply]⟩
        rw [hfilt, Finset.sum_singleton]
      rw [hpf_eval v, hpf_eval 0, map_zero]
      have hne0 : (glRightActD U A0_gl).symm v ≠ 0 := by
        intro h; exact hv (by rw [← (glRightActD U A0_gl).apply_symm_apply v, h, map_zero])
      have hcost_pos : 0 < minorityCost ((glRightActD U A0_gl).symm v) := by
        by_contra h0c; push Not at h0c
        have : minorityCost ((glRightActD U A0_gl).symm v) = 0 := by omega
        exact hne0 ((minorityCost_eq_zero_iff _).mp this)
      have hcost0 : minorityCost (0 : QuotD U (r + 1)) = 0 := (minorityCost_eq_zero_iff 0).mpr rfl
      unfold Q minorityTilt
      rw [hcost0, pow_zero]
      exact div_lt_div_of_pos_right (pow_lt_one₀ hz0.le hz1 hcost_pos.ne') (P_poly_pos U (r + 1) hz0)
    -- `P_R` puts positive mass on `0` and on some nonzero `y₀ ≠ 0` (since `A 1 ≠ 0` and `0 < finrank U`)
    have hPR_0 : 0 < P_R 0 := by
      unfold P_R pushforward
      refine Finset.sum_pos' (fun Y _ => hPRest_raw.1 Y) ⟨fun _ => 0, ?_, ?_⟩
      · simp [gRest]
      · exact Finset.prod_pos fun _ _ => hQ_pos 0
    have hex_y0 : ∃ y₀ : QuotD U (r + 1), y₀ ≠ 0 ∧ 0 < P_R y₀ := by
      -- Since `A 1 ≠ 0`, pick `(i₀, j₀)` with `A 1 i₀ j₀ ≠ 0`, and pick `u₀ : U` with `u₀ ≠ 0`
      have hA1_entry : ∃ i₀ j₀ : Fin r, A ⟨1, h1⟩ i₀ j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hA1_ne (Matrix.ext fun i j => h i j)
      rcases hA1_entry with ⟨i₀, j₀, hA1_nz⟩
      have hex_u : ∃ u₀ : U, u₀ ≠ 0 := by
        by_contra h; push Not at h
        have hbot : U = ⊥ := by
          ext x; simp only [Submodule.mem_bot]
          exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0x => h0x ▸ U.zero_mem⟩
        rw [hbot, finrank_bot] at hd; omega
      rcases hex_u with ⟨u₀, hu₀⟩
      let v₀ : QuotD U (r + 1) := (quotDEquiv U r).symm (Pi.single (M := fun _ => U) i₀ u₀)
      let Y₀ : {ν : Fin s // ν ≠ ⟨0, h0⟩} → QuotD U (r + 1) :=
        fun ν => if ν.1 = ⟨1, h1⟩ then v₀ else 0
      let y₀ : QuotD U (r + 1) := gRest Y₀
      have hy₀_ne : y₀ ≠ 0 := by
        have hval : quotDEquiv U r y₀ j₀ = A ⟨1, h1⟩ i₀ j₀ • u₀ := by
          have h1s : ⟨⟨1, h1⟩, by intro h; simp [Fin.ext_iff] at h⟩ ∈
              (univ : Finset {ν : Fin s // ν ≠ ⟨0, h0⟩}) := mem_univ _
          have hg : y₀ = matRightActD U (A ⟨1, h1⟩) v₀ := by
            dsimp only [y₀, gRest]
            rw [Finset.sum_eq_single ⟨⟨1, h1⟩, by intro h; simp [Fin.ext_iff] at h⟩]
            · simp [Y₀]
            · intro ν _ hν
              have hne1 : ν.1 ≠ ⟨1, h1⟩ := fun h => hν (Subtype.ext h)
              simp [Y₀, hne1]
            · intro h; exact absurd h1s h
          rw [hg]
          unfold matRightActD v₀
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
            matRightActU, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (mem_univ i₀) h
        intro h0y
        rw [h0y, map_zero] at hval
        exact (smul_ne_zero hA1_nz hu₀) hval.symm
      refine ⟨y₀, hy₀_ne, ?_⟩
      unfold P_R pushforward
      refine Finset.sum_pos' (fun Y _ => hPRest_raw.1 Y) ⟨Y₀, mem_filter.mpr ⟨mem_univ Y₀, rfl⟩, ?_⟩
      exact Finset.prod_pos fun _ _ => hQ_pos _
    rcases hex_y0 with ⟨y₀, hy₀_ne, hPR_y0⟩
    -- Express `retainedSumDist U Q A` as the mixture `∑ y, P_R y * shift_y P₁`
    let P_shift : QuotD U (r + 1) → QuotD U (r + 1) → ℝ := fun y z => P₁ (z - y)
    have hP_shift : ∀ y : QuotD U (r + 1), IsProbDist (P_shift y) := fun y =>
      ⟨fun z => hP₁.1 (z - y), by simpa [P_shift, hP₁.2] using Equiv.sum_comp (Equiv.subRight y) P₁⟩
    have hmix_eq : retainedSumDist U Q A = fun z => ∑ y : QuotD U (r + 1), P_R y * P_shift y z := by
      funext z
      unfold retainedSumDist P_R P_shift P₁ pushforward
      -- Split `X : Fin s → D` into `(X 0, X|_{ν ≠ 0})`
      let eqvX : (Fin s → QuotD U (r + 1)) ≃
          QuotD U (r + 1) × ({ν : Fin s // ν ≠ ⟨0, h0⟩} → QuotD U (r + 1)) :=
        { toFun := fun X => (X ⟨0, h0⟩, fun ν => X ν.1)
          invFun := fun p ν => if h : ν = ⟨0, h0⟩ then p.1 else p.2 ⟨ν, h⟩
          left_inv := fun X => by funext ν; by_cases h : ν = ⟨0, h0⟩ <;> simp [h]
          right_inv := fun ⟨x, Y⟩ => by
            ext
            · simp
            · rename_i ν; simp [ν.2] }
      have hprod_split : ∀ X : Fin s → QuotD U (r + 1),
          (∏ ν : Fin s, Q (X ν)) = Q (X ⟨0, h0⟩) * PRest_raw (fun ν => X ν.1) := by
        intro X
        rw [← Finset.mul_prod_erase univ (fun ν => Q (X ν)) (mem_univ ⟨0, h0⟩)]
        congr 1; unfold PRest_raw
        refine Finset.prod_bij (fun ν hν => ⟨ν, (mem_erase.mp hν).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact congr_arg Subtype.val h
        · intro ν _; exact ⟨ν.1, mem_erase.mpr ⟨ν.2, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hsum_split : ∀ X : Fin s → QuotD U (r + 1),
          (∑ ν : Fin s, matRightActD U (A ν) (X ν)) =
            f0 (X ⟨0, h0⟩) + gRest (fun ν => X ν.1) := by
        intro X
        rw [← Finset.add_sum_erase univ (fun ν => matRightActD U (A ν) (X ν)) (mem_univ ⟨0, h0⟩)]
        congr 1; unfold gRest
        refine Finset.sum_bij (fun ν hν => ⟨ν, (mem_erase.mp hν).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact congr_arg Subtype.val h
        · intro ν _; exact ⟨ν.1, mem_erase.mpr ⟨ν.2, mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      -- Expand RHS: `∑ y, (∑_{Y : gRest Y = y} PRest_raw Y) * (∑_{x : f0 x = z - y} Q x)`
      have hrhs : (∑ y : QuotD U (r + 1),
            (∑ Y ∈ univ.filter (fun Y => gRest Y = y), PRest_raw Y) *
            (∑ x ∈ univ.filter (fun x => f0 x = z - y), Q x)) =
          ∑ p ∈ univ.filter (fun p : QuotD U (r + 1) × ({ν : Fin s // ν ≠ ⟨0, h0⟩} → QuotD U (r + 1)) =>
            f0 p.1 + gRest p.2 = z), Q p.1 * PRest_raw p.2 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := univ.filter (fun p : QuotD U (r + 1) × ({ν : Fin s // ν ≠ ⟨0, h0⟩} → QuotD U (r + 1)) =>
            f0 p.1 + gRest p.2 = z))
          (t := (univ : Finset (QuotD U (r + 1))))
          (g := fun p => gRest p.2) (fun _ _ => mem_univ _)]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_comm]
        have hprod_filt : (univ.filter (fun p : QuotD U (r + 1) × ({ν : Fin s // ν ≠ ⟨0, h0⟩} → QuotD U (r + 1)) =>
            f0 p.1 + gRest p.2 = z)).filter (fun p => gRest p.2 = y) =
            (univ.filter fun x => f0 x = z - y) ×ˢ (univ.filter fun Y => gRest Y = y) := by
          ext ⟨x, Y⟩; simp only [mem_filter, mem_univ, true_and, mem_product]
          constructor
          · rintro ⟨h1p, rfl⟩; exact ⟨eq_sub_of_add_eq h1p, rfl⟩
          · rintro ⟨h1p, rfl⟩; exact ⟨add_eq_of_eq_sub h1p, rfl⟩
        rw [hprod_filt, Finset.sum_product]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro Y _; ring
      rw [hrhs]
      refine Finset.sum_nbij eqvX ?_ ?_ ?_ ?_
      · intro X hX
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hX ⊢
        change f0 (X ⟨0, h0⟩) + gRest (fun ν => X ν.1) = z
        rw [← hsum_split X]; exact hX
      · intro X₁ _ X₂ _ h; exact eqvX.injective h
      · intro p hp
        refine ⟨eqvX.symm p, ?_, eqvX.apply_symm_apply p⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        rw [hsum_split (eqvX.symm p)]
        have h1 : (eqvX.symm p) ⟨0, h0⟩ = p.1 := by simp [eqvX]
        have h2 : (fun ν : {ν : Fin s // ν ≠ ⟨0, h0⟩} => (eqvX.symm p) ν.1) = p.2 := by
          funext ν; simp [eqvX, ν.2]
        rw [h1, h2]; exact hp
      · intro X _; exact hprod_split X
    -- `P_shift 0 ≠ P_shift y₀` because `P₁ 0 > P₁ (-y₀)`
    have hshift_ne : P_shift 0 ≠ P_shift y₀ := by
      intro heq
      have h1 := congr_fun heq 0
      dsimp only [P_shift] at h1
      rw [sub_zero, zero_sub] at h1
      have hlt := hP₁_max (-y₀) (neg_ne_zero.mpr hy₀_ne)
      linarith
    have hPbar_pos : ∀ z : QuotD U (r + 1), 0 < ∑ y : QuotD U (r + 1), P_R y * P_shift y z := by
      intro z
      refine Finset.sum_pos' (fun y _ => mul_nonneg (hPR.1 y) ((hP_shift y).1 z))
        ⟨0, mem_univ 0, mul_pos hPR_0 ?_⟩
      dsimp only [P_shift, P₁, pushforward]
      rw [sub_zero]
      refine Finset.sum_pos' (fun x _ => hQ.1 x) ⟨(glRightActD U A0_gl).symm z, ?_, hQ_pos _⟩
      simp [hf0_eq]
    have hstrict := natEntropy_strict_concave hPR hP_shift hPR_0 hPR_y0 hshift_ne hPbar_pos
    have hent_shift : ∀ y : QuotD U (r + 1), natEntropy (P_shift y) = natEntropy Q := fun y => by
      rw [← hP₁_ent]; unfold natEntropy P_shift; congr 1
      exact Equiv.sum_comp (Equiv.subRight y) (fun z => P₁ z * Real.log (P₁ z))
    simp_rw [hent_shift, ← Finset.sum_mul, hPR.2, one_mul] at hstrict
    rw [← hH_ent, discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div, hmix_eq]
    exact div_lt_div_of_pos_right hstrict hlogq_pos
  · -- Case 2: All `rank A_ν < r`, strictly increasing row-space chain `0 = dim W_0 < ... < dim W_s = r`
    rcases hcase2 with ⟨hrank_lt, hstrict_chain, htop⟩
    -- Define partial sums `W a = ⨆_{ν < a} matRowSpace (A ν)` and partial random sums `Y_a`
    let W : ℕ → Submodule 𝔽 (Fin r → 𝔽) := fun a =>
      Finset.sup (univ.filter fun ν : Fin s => ν.val < a) (fun ν => matRowSpace (A ν))
    let Ydist : ∀ a : ℕ, a ≤ s → (QuotD U (r + 1) → ℝ) := fun a _ =>
      pushforward (fun X : Fin s → QuotD U (r + 1) =>
          ∑ ν ∈ univ.filter (fun ν : Fin s => ν.val < a), matRightActD U (A ν) (X ν))
        (fun X : Fin s → QuotD U (r + 1) => ∏ ν : Fin s, Q (X ν))
    -- Induct on `a = 0, 1, ..., s`: for `a ≥ 1`, `((finrank (W a) : ℝ) / r) * H < discEntropy q (Ydist a)`
    -- (for `a = 0`, `0 ≤ discEntropy q (Ydist 0)`).
    have hind : ∀ a : ℕ, ∀ ha : a ≤ s,
        (a = 0 → ((Module.finrank 𝔽 (W a) : ℝ) / (r : ℝ)) * H ≤
          discEntropy (Fintype.card 𝔽) (Ydist a ha)) ∧
        (1 ≤ a → ((Module.finrank 𝔽 (W a) : ℝ) / (r : ℝ)) * H <
          discEntropy (Fintype.card 𝔽) (Ydist a ha)) := by
      intro a
      induction a with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        have hW0 : W 0 = ⊥ := by
          dsimp only [W]
          have : (univ.filter fun ν : Fin s => ν.val < 0) = ∅ := by ext ν; simp
          rw [this, Finset.sup_empty]
        rw [hW0, finrank_bot, Nat.cast_zero, zero_div, zero_mul]
        exact discEntropy_nonneg hq2 (pushforward_isProbDist _ ⟨fun _ => Finset.prod_nonneg fun _ _ => hQ.1 _,
          by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => hQ.2⟩)
      | succ a ih =>
        intro ha
        have ha_lt : a < s := Nat.lt_of_succ_le ha
        let idx : Fin s := ⟨a, ha_lt⟩
        have hstep_dim : Module.finrank 𝔽 (W a) < Module.finrank 𝔽 (W (a + 1)) := by
          have h1 := hstrict_chain idx
          have hfilt_eq : (univ.filter fun ν : Fin s => ν.val ≤ idx.val) =
              (univ.filter fun ν : Fin s => ν.val < a + 1) := by
            ext ν; simp [idx, Nat.lt_succ_iff]
          rw [hfilt_eq] at h1
          exact h1
        let ja : ℕ := Module.finrank 𝔽 (W (a + 1)) - Module.finrank 𝔽 (W a)
        have hja_pos : 1 ≤ ja := by omega
        have hW_sub : W a ≤ W (a + 1) := by
          apply Finset.sup_mono; intro ν hν
          simp only [mem_filter, mem_univ, true_and] at hν ⊢; omega
        have hW_succ : W (a + 1) = W a ⊔ matRowSpace (A idx) := by
          dsimp only [W]
          have hfilt : (univ.filter fun ν : Fin s => ν.val < a + 1) =
              insert idx (univ.filter fun ν : Fin s => ν.val < a) := by
            ext ν; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx]
            omega
          rw [hfilt, Finset.sup_insert, sup_comm]
        have hja_lt_r : ja < r := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W a) (matRowSpace (A idx))
          rw [← hW_succ] at h1
          have h2 := hrank_lt idx
          omega
        -- Construct a linear map `P_a : (Fin r → 𝔽) →ₗ[𝔽] (Fin ja → 𝔽)` with `W a ≤ ker P_a`
        -- and `(W (a + 1)).map P_a = ⊤`!
        let Wa_in : Submodule 𝔽 (W (a + 1)) := (W a).comap (W (a + 1)).subtype
        have hWa_in_dim : Module.finrank 𝔽 Wa_in = Module.finrank 𝔽 (W a) := by
          have hmap : Wa_in.map (W (a + 1)).subtype = W a := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW_sub]
          rw [← hmap, ← LinearMap.range_domRestrict]
          exact (LinearEquiv.ofInjective ((W (a + 1)).subtype.domRestrict Wa_in) (by
            intro x y h; exact Subtype.ext (Subtype.ext h))).finrank_eq
        obtain ⟨C_a, hCa⟩ := Submodule.exists_isCompl Wa_in
        have hCa_dim : Module.finrank 𝔽 C_a = ja := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wa_in C_a
          rw [hCa.sup_eq_top, hCa.inf_eq_bot, finrank_top, finrank_bot, add_zero, hWa_in_dim] at h1
          omega
        obtain ⟨W_comp, hW_comp⟩ := Submodule.exists_isCompl (W (a + 1))
        haveI : Module.Free 𝔽 C_a := Module.Free.of_divisionRing 𝔽 C_a
        let bCa : Basis (Fin ja) 𝔽 C_a := Module.finBasisOfFinrankEq 𝔽 C_a hCa_dim
        let projW : (Fin r → 𝔽) →ₗ[𝔽] (W (a + 1)) :=
          Submodule.linearProjOfIsCompl (W (a + 1)) W_comp hW_comp
        let projC : (W (a + 1)) →ₗ[𝔽] C_a :=
          Submodule.linearProjOfIsCompl C_a Wa_in hCa.symm
        let P_a : (Fin r → 𝔽) →ₗ[𝔽] (Fin ja → 𝔽) :=
          bCa.equivFun.toLinearMap.comp (projC.comp projW)
        -- Check `W a ≤ ker P_a`
        have hPa_ker : ∀ w ∈ W a, P_a w = 0 := by
          intro w hw
          have hw1 : w ∈ W (a + 1) := hW_sub hw
          have hpw : projW w = ⟨w, hw1⟩ := Submodule.linearProjOfIsCompl_apply_left hW_comp ⟨w, hw1⟩
          have hpc : projC ⟨w, hw1⟩ = 0 :=
            Submodule.linearProjOfIsCompl_apply_right hCa.symm ⟨⟨w, hw1⟩, hw⟩
          change bCa.equivFun (projC (projW w)) = 0
          rw [hpw, hpc]
          exact LinearEquiv.map_zero bCa.equivFun
        -- Check `P_a` maps `matRowSpace (A idx)` onto `⊤ : Submodule 𝔽 (Fin ja → 𝔽)`
        have hPa_surj : (matRowSpace (A idx)).map P_a = ⊤ := by
          rw [eq_top_iff]; intro y _
          let c : C_a := bCa.equivFun.symm y
          have hc_mem : (c : W (a + 1)).1 ∈ W a ⊔ matRowSpace (A idx) := hW_succ ▸ (c : W (a + 1)).2
          rcases Submodule.mem_sup.mp hc_mem with ⟨w₁, hw₁, w₂, hw₂, hsum⟩
          refine ⟨w₂, hw₂, ?_⟩
          have hPw2 : P_a w₂ = P_a (w₁ + w₂) := by rw [map_add, hPa_ker w₁ hw₁, zero_add]
          rw [hPw2, hsum]
          change bCa.equivFun (projC (projW (c : W (a + 1)).1)) = y
          have h1 : projW (c : W (a + 1)).1 = (c : W (a + 1)) :=
            Submodule.linearProjOfIsCompl_apply_left hW_comp (c : W (a + 1))
          have h2 : projC (c : W (a + 1)) = c :=
            Submodule.linearProjOfIsCompl_apply_left hCa.symm c
          rw [h1, h2]
          exact bCa.equivFun.apply_symm_apply y
        -- Matrix `M_P : Matrix (Fin r) (Fin ja) 𝔽` representing `P_a` on the right: `M_P i t = P_a (Pi.single i 1) t`
        let M_P : Matrix (Fin r) (Fin ja) 𝔽 := fun i t => P_a (Pi.single i 1) t
        -- Matrix `B_a = A idx * M_P : Matrix (Fin r) (Fin ja) 𝔽`
        let B_a : Matrix (Fin r) (Fin ja) 𝔽 := A idx * M_P
        -- Define additive homomorphism `π_a : QuotD U (r + 1) →+ (Fin ja → U)` as `matProjD U M_P`
        let π_a : QuotD U (r + 1) →+ (Fin ja → U) :=
          { toFun := matProjD U M_P
            map_zero' := by funext t; simp [matProjD]
            map_add' := fun x y => by funext t; simp [matProjD, smul_add, Finset.sum_add_distrib] }
        -- Check `π_a (matRightActD U (A ν) v) = 0` for all `ν.val < a`
        have hπ_ker : ∀ ν : Fin s, ν.val < a → ∀ v : QuotD U (r + 1),
            π_a (matRightActD U (A ν) v) = 0 := by
          intro ν hν v
          funext t
          simp only [π_a, AddMonoidHom.coe_mk, ZeroHom.coe_mk, matProjD, matRightActD,
            LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
            matRightActU, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero; intro i _
          rw [← Finset.sum_smul]
          have hrow_mem : (fun j : Fin r => A ν i j) ∈ W a := by
            have hle : matRowSpace (A ν) ≤ W a :=
              Finset.le_sup (f := fun μ => matRowSpace (A μ)) (mem_filter.mpr ⟨mem_univ ν, hν⟩)
            exact hle (Submodule.subset_span ⟨i, rfl⟩)
          have hProw := congr_fun (hPa_ker _ hrow_mem) t
          have hcoeff : ∑ j : Fin r, M_P j t * A ν i j = P_a (fun j => A ν i j) t := by
            have hdecomp : (fun j : Fin r => A ν i j) = ∑ j : Fin r, A ν i j • Pi.single j (1 : 𝔽) := by
              funext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hdecomp, map_sum]
            simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, M_P]
            apply Finset.sum_congr rfl; intro j _; ring
          rw [hcoeff, hProw]; simp
        -- Check `π_a (matRightActD U (A idx) v) = matProjD U B_a v`
        have hπ_idx : ∀ v : QuotD U (r + 1), π_a (matRightActD U (A idx) v) = matProjD U B_a v := by
          intro v; funext t
          simp only [π_a, AddMonoidHom.coe_mk, ZeroHom.coe_mk, matProjD, matRightActD,
            LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
            matRightActU, LinearMap.coe_mk, AddHom.coe_mk]
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          dsimp only [B_a]
          rw [← Finset.sum_smul, Matrix.mul_apply]
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
        -- Check `V_Ba` has `finrank = ja` (since `B_a` has row space `⊤` of dim `ja`!)
        let V_Ba : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) :=
          Submodule.span 𝔽 (Set.range fun t : Fin ja => colToE r (fun i => B_a i t))
        have hVBa_dim : Module.finrank 𝔽 V_Ba = ja := by
          -- First show the `ja` columns of `B_a` are linearly independent (by `hPa_surj`!)
          have hcols_li : LinearIndependent 𝔽 (fun t : Fin ja => fun i : Fin r => B_a i t) := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            -- For every row `i`, `∑ t, c t * B_a i t = 0`, i.e., `∑ t, c t * P_a (row_i(A idx)) t = 0`.
            -- By linearity and `hPa_surj`, `∑ t, c t * y t = 0` for ALL `y : Fin ja → 𝔽`!
            have hall_y : ∀ y : Fin ja → 𝔽, ∑ t : Fin ja, c t * y t = 0 := by
              intro y
              have hy : y ∈ (matRowSpace (A idx)).map P_a := by rw [hPa_surj]; trivial
              rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
              · rintro _ ⟨i, rfl⟩
                have hi := congr_fun hc i
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
                rw [← hi]
                apply Finset.sum_congr rfl; intro t _
                congr 1
                have hdecomp : (fun j : Fin r => A idx i j) =
                    ∑ j : Fin r, A idx i j • Pi.single j (1 : 𝔽) := by
                  funext j; simp [Finset.sum_apply, Pi.single_apply]
                change P_a (fun j : Fin r => A idx i j) t = B_a i t
                conv_lhs => rw [hdecomp, map_sum]
                simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, B_a,
                  Matrix.mul_apply, M_P]
                rfl
              · simp
              · intro x₁ x₂ _ _ hx₁ hx₂
                simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx₁, hx₂, add_zero]
              · intro a_sc x _ hx
                simp only [map_smul, Pi.smul_apply, smul_eq_mul]
                have : ∑ t : Fin ja, c t * (a_sc * P_a x t) = a_sc * ∑ t : Fin ja, c t * P_a x t := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
                rw [this, hx, mul_zero]
            intro t
            have ht := hall_y (Pi.single t 1)
            simpa [Pi.single_apply] using ht
          have hli_E : LinearIndependent 𝔽 (fun t : Fin ja => colToE r (fun i => B_a i t)) :=
            hcols_li.map' (colToE r) (LinearMap.ker_eq_bot.mpr (colToE_injective r))
          rw [finrank_span_eq_card hli_E, Fintype.card_fin]
        have hVBa_ne_bot : V_Ba ≠ ⊥ := by
          intro h; rw [h, finrank_bot] at hVBa_dim; omega
        have hVBa_ne_top : V_Ba ≠ ⊤ := by
          intro h
          have hE_dim : Module.finrank 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) = r := by
            -- `colToE r` is an isomorphism `(Fin r → 𝔽) ≃ₗ[𝔽] zeroSumHyperplane 𝔽 (r + 1)`
            have hsurj : Function.Surjective (colToE (𝔽 := 𝔽) r) := by
              intro ⟨u, hu⟩
              refine ⟨fun i : Fin r => u i.castSucc, ?_⟩
              apply Subtype.ext; funext i
              rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
              · simp [colToE, Fin.snoc_castSucc]
              · simp only [colToE, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
                have hsum : (∑ j : Fin r, u j.castSucc) + u (Fin.last r) = 0 := by
                  have hu' : ∑ i : Fin (r + 1), u i = 0 := hu
                  rwa [Fin.sum_univ_castSucc] at hu'
                exact (eq_neg_of_add_eq_zero_right hsum).symm
            have heqv := LinearEquiv.ofBijective (colToE (𝔽 := 𝔽) r) ⟨colToE_injective r, hsurj⟩
            rw [← heqv.finrank_eq, Module.finrank_fin_fun 𝔽]
          rw [h, finrank_top, hE_dim] at hVBa_dim; omega
        -- Strict projection gap for `V_Ba`: `((ja : ℝ) / r) * H < discEntropy q (pushforward (matProjD U B_a) Q)`
        have hgap_a : ((ja : ℝ) / (r : ℝ)) * H <
            discEntropy (Fintype.card 𝔽) (pushforward (matProjD U B_a) Q) := by
          rw [discEntropy_pushforward_matProjD U B_a Q]
          have h1 := hproj_gap V_Ba hVBa_ne_bot hVBa_ne_top
          rwa [hVBa_dim] at h1
        -- Apply `natEntropy_indep_sum_ge` to `Y_{a+1} = X_idx A_idx + Y_a`!
        let P_prod : (Fin s → QuotD U (r + 1)) → ℝ := fun X => ∏ ν : Fin s, Q (X ν)
        have hP_prod : IsProbDist P_prod :=
          ⟨fun _ => Finset.prod_nonneg fun _ _ => hQ.1 _,
           by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => hQ.2⟩
        let g_prev : ({ν : Fin s // ν ≠ idx} → QuotD U (r + 1)) → QuotD U (r + 1) :=
          fun Y => ∑ ν ∈ univ.filter (fun ν : {ν : Fin s // ν ≠ idx} => ν.1.val < a),
            matRightActD U (A ν.1) (Y ν)
        let P_prev : ({ν : Fin s // ν ≠ idx} → QuotD U (r + 1)) → ℝ :=
          fun Y => ∏ ν : {ν : Fin s // ν ≠ idx}, Q (Y ν)
        have hP_prev : IsProbDist P_prev :=
          ⟨fun _ => Finset.prod_nonneg fun _ _ => hQ.1 _,
           by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => hQ.2⟩
        have hker_prev : ∀ Y : {ν : Fin s // ν ≠ idx} → QuotD U (r + 1), π_a (g_prev Y) = 0 := by
          intro Y; dsimp only [g_prev]
          rw [map_sum]
          exact Finset.sum_eq_zero fun ν hν => hπ_ker ν.1 (mem_filter.mp hν).2 (Y ν)
        have hindep := natEntropy_indep_sum_ge Q hQ P_prev hP_prev
          (matRightActD U (A idx)) g_prev π_a hker_prev
        -- Identify the three pushforwards in `hindep` with `matProjD U B_a`, `Ydist a`, and `Ydist (a + 1)`!
        have hpf1 : pushforward (fun x => π_a (matRightActD U (A idx) x)) Q =
            pushforward (matProjD U B_a) Q := by
          congr 1; funext x; exact hπ_idx x
        have hpf2 : pushforward g_prev P_prev = Ydist a (Nat.le_of_succ_le ha) := by
          funext z; unfold Ydist pushforward P_prev
          -- Sum over `X : Fin s → D` factors out `X idx` (since `idx.val = a` is not `< a`)
          let eqvX : (Fin s → QuotD U (r + 1)) ≃
              QuotD U (r + 1) × ({ν : Fin s // ν ≠ idx} → QuotD U (r + 1)) :=
            { toFun := fun X => (X idx, fun ν => X ν.1)
              invFun := fun p ν => if h : ν = idx then p.1 else p.2 ⟨ν, h⟩
              left_inv := fun X => by funext ν; by_cases h : ν = idx <;> simp [h]
              right_inv := fun ⟨x, Y⟩ => by ext; simp; rename_i ν; simp [ν.2] }
          have hsum_eq : ∀ X : Fin s → QuotD U (r + 1),
              (∑ ν ∈ univ.filter (fun ν : Fin s => ν.val < a), matRightActD U (A ν) (X ν)) =
                g_prev (fun ν => X ν.1) := by
            intro X; unfold g_prev
            refine Finset.sum_bij (fun ν hν => ⟨ν, by intro h; rw [h] at hν; exact absurd (mem_filter.mp hν).2 (by simp [idx])⟩)
              ?_ ?_ ?_ ?_
            · intro ν hν
              simp only [mem_filter, mem_univ, true_and] at hν ⊢; exact hν
            · intro ν₁ _ ν₂ _ h; exact congr_arg Subtype.val h
            · intro ν hν
              simp only [mem_filter, mem_univ, true_and] at hν
              exact ⟨ν.1, by simp only [mem_filter, mem_univ, true_and]; exact hν, rfl⟩
            · intro _ _; rfl
          have hprod_eq : ∀ X : Fin s → QuotD U (r + 1),
              (∏ ν : Fin s, Q (X ν)) = Q (X idx) * ∏ ν : {ν : Fin s // ν ≠ idx}, Q (X ν.1) := by
            intro X
            rw [← Finset.mul_prod_erase univ (fun ν => Q (X ν)) (mem_univ idx)]
            congr 1
            refine Finset.prod_bij (fun ν hν => ⟨ν, (mem_erase.mp hν).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro a₁ _ a₂ _ h; exact congr_arg Subtype.val h
            · intro ν _; exact ⟨ν.1, mem_erase.mpr ⟨ν.2, mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          symm
          calc ∑ X ∈ univ.filter (fun X : Fin s → QuotD U (r + 1) =>
                (∑ ν ∈ univ.filter (fun ν : Fin s => ν.val < a), matRightActD U (A ν) (X ν)) = z),
                ∏ ν : Fin s, Q (X ν)
              = ∑ p ∈ (univ : Finset (QuotD U (r + 1))) ×ˢ
                  (univ.filter fun Y : {ν : Fin s // ν ≠ idx} → QuotD U (r + 1) => g_prev Y = z),
                  Q p.1 * ∏ ν : {ν : Fin s // ν ≠ idx}, Q (p.2 ν) := by
                refine Finset.sum_nbij eqvX ?_ ?_ ?_ ?_
                · intro X hX
                  simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, mem_product] at hX ⊢
                  change g_prev (fun ν => X ν.1) = z
                  rw [← hsum_eq X]; exact hX
                · intro X₁ _ X₂ _ h; exact eqvX.injective h
                · intro p hp
                  refine ⟨eqvX.symm p, ?_, eqvX.apply_symm_apply p⟩
                  simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, mem_product] at hp ⊢
                  rw [hsum_eq (eqvX.symm p)]
                  have h2 : (fun ν : {ν : Fin s // ν ≠ idx} => (eqvX.symm p) ν.1) = p.2 := by
                    funext ν
                    change (if h : ν.1 = idx then p.1 else p.2 ⟨ν.1, h⟩) = p.2 ν
                    simp [ν.2]
                  rw [h2]; exact hp
                · intro X _; exact hprod_eq X
            _ = (∑ x : QuotD U (r + 1), Q x) *
                ∑ Y ∈ univ.filter (fun Y => g_prev Y = z), ∏ ν : {ν : Fin s // ν ≠ idx}, Q (Y ν) := by
                rw [Finset.sum_product]
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ = _ := by rw [hQ.2, one_mul]
        have hpf3 : pushforward (fun xy : QuotD U (r + 1) × ({ν : Fin s // ν ≠ idx} → QuotD U (r + 1)) =>
              matRightActD U (A idx) xy.1 + g_prev xy.2)
            (fun xy => Q xy.1 * P_prev xy.2) = Ydist (a + 1) ha := by
          funext z; unfold Ydist pushforward P_prev
          let eqvX : (Fin s → QuotD U (r + 1)) ≃
              QuotD U (r + 1) × ({ν : Fin s // ν ≠ idx} → QuotD U (r + 1)) :=
            { toFun := fun X => (X idx, fun ν => X ν.1)
              invFun := fun p ν => if h : ν = idx then p.1 else p.2 ⟨ν, h⟩
              left_inv := fun X => by funext ν; by_cases h : ν = idx <;> simp [h]
              right_inv := fun ⟨x, Y⟩ => by ext; simp; rename_i ν; simp [ν.2] }
          have hsum_eq : ∀ X : Fin s → QuotD U (r + 1),
              (∑ ν ∈ univ.filter (fun ν : Fin s => ν.val < a + 1), matRightActD U (A ν) (X ν)) =
                matRightActD U (A idx) (X idx) + g_prev (fun ν => X ν.1) := by
            intro X
            have hfilt : (univ.filter fun ν : Fin s => ν.val < a + 1) =
                insert idx (univ.filter fun ν : Fin s => ν.val < a) := by
              ext ν; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx]; omega
            rw [hfilt, Finset.sum_insert (by simp [idx])]
            congr 1; unfold g_prev
            refine Finset.sum_bij (fun ν hν => ⟨ν, by intro h; rw [h] at hν; exact absurd (mem_filter.mp hν).2 (by simp [idx])⟩)
              ?_ ?_ ?_ ?_
            · intro ν hν; simp only [mem_filter, mem_univ, true_and] at hν ⊢; exact hν
            · intro ν₁ _ ν₂ _ h; exact congr_arg Subtype.val h
            · intro ν hν
              simp only [mem_filter, mem_univ, true_and] at hν
              exact ⟨ν.1, by simp only [mem_filter, mem_univ, true_and]; exact hν, rfl⟩
            · intro _ _; rfl
          have hprod_eq : ∀ X : Fin s → QuotD U (r + 1),
              (∏ ν : Fin s, Q (X ν)) = Q (X idx) * ∏ ν : {ν : Fin s // ν ≠ idx}, Q (X ν.1) := by
            intro X
            rw [← Finset.mul_prod_erase univ (fun ν => Q (X ν)) (mem_univ idx)]
            congr 1
            refine Finset.prod_bij (fun ν hν => ⟨ν, (mem_erase.mp hν).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro a₁ _ a₂ _ h; exact congr_arg Subtype.val h
            · intro ν _; exact ⟨ν.1, mem_erase.mpr ⟨ν.2, mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          symm
          refine Finset.sum_nbij eqvX ?_ ?_ ?_ ?_
          · intro X hX
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hX ⊢
            change matRightActD U (A idx) (X idx) + g_prev (fun ν => X ν.1) = z
            rw [← hsum_eq X]; exact hX
          · intro X₁ _ X₂ _ h; exact eqvX.injective h
          · intro p hp
            refine ⟨eqvX.symm p, ?_, eqvX.apply_symm_apply p⟩
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
            rw [hsum_eq (eqvX.symm p)]
            have h1 : (eqvX.symm p) idx = p.1 := by
              change (if h : idx = idx then p.1 else p.2 ⟨idx, h⟩) = p.1; simp
            have h2 : (fun ν : {ν : Fin s // ν ≠ idx} => (eqvX.symm p) ν.1) = p.2 := by
              funext ν
              change (if h : ν.1 = idx then p.1 else p.2 ⟨ν.1, h⟩) = p.2 ν
              simp [ν.2]
            rw [h1, h2]; exact hp
          · intro X _; exact hprod_eq X
        dsimp only at hindep
        rw [hpf1, hpf2, hpf3] at hindep
        -- Divide by `log q > 0`
        have hstep_ent : discEntropy (Fintype.card 𝔽) (pushforward (matProjD U B_a) Q) +
            discEntropy (Fintype.card 𝔽) (Ydist a (Nat.le_of_succ_le ha)) ≤
            discEntropy (Fintype.card 𝔽) (Ydist (a + 1) ha) := by
          rw [discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div,
            ← add_div]
          exact div_le_div_of_nonneg_right hindep hlogq_pos.le
        have hih_le : ((Module.finrank 𝔽 (W a) : ℝ) / (r : ℝ)) * H ≤
            discEntropy (Fintype.card 𝔽) (Ydist a (Nat.le_of_succ_le ha)) := by
          rcases ih (Nat.le_of_succ_le ha) with ⟨h0, h1⟩
          by_cases ha0 : a = 0
          · exact h0 ha0
          · exact (h1 (by omega)).le
        have hdim_cast : ((Module.finrank 𝔽 (W (a + 1)) : ℝ) / (r : ℝ)) * H =
            ((ja : ℝ) / (r : ℝ)) * H + ((Module.finrank 𝔽 (W a) : ℝ) / (r : ℝ)) * H := by
          have hja_eq : (ja : ℝ) = (Module.finrank 𝔽 (W (a + 1)) : ℝ) - (Module.finrank 𝔽 (W a) : ℝ) := by
            exact_mod_cast Nat.cast_sub hstep_dim.le
          rw [hja_eq]; ring
        refine ⟨fun h => by omega, fun _ => ?_⟩
        linarith
    -- Evaluate `hind` at `a = s`
    have hfinal := (hind s le_rfl).2 (by omega)
    have hWs : W s = ⊤ := by
      dsimp only [W]
      have hfilt : (univ.filter fun ν : Fin s => ν.val < s) = univ := by
        ext ν; simp [ν.isLt]
      rw [hfilt]; exact htop
    have hWs_dim : Module.finrank 𝔽 (W s) = r := by
      rw [hWs, finrank_top, Module.finrank_fin_fun 𝔽]
    have hY_eq : Ydist s le_rfl = retainedSumDist U Q A := by
      unfold Ydist retainedSumDist
      congr 1; funext X
      have hfilt : (univ.filter fun ν : Fin s => ν.val < s) = univ := by
        ext ν; simp [ν.isLt]
      rw [hfilt]
    rw [hWs_dim, div_self (by positivity : (r : ℝ) ≠ 0), one_mul, hY_eq] at hfinal
    exact hfinal

/-- Uniform margin `η₁ > 0` across all valid retained patterns `A : Fin s → Matrix (Fin r) (Fin r) 𝔽`. -/
lemma exists_retained_entropy_margin {b r : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    {z H : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hH_ent : discEntropy (Fintype.card 𝔽) (minorityTilt U (r + 1) z) = H)
    (hproj_gap : ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / (r : ℝ)) * H < projEntropy (minorityTilt U (r + 1) z) V) :
    ∃ η₁ > (0 : ℝ), ∀ (s : ℕ) (A : Fin s → Matrix (Fin r) (Fin r) 𝔽),
      IsValidRetained A →
      H + η₁ ≤ discEntropy (Fintype.card 𝔽) (retainedSumDist U (minorityTilt U (r + 1) z) A) := by
  let Pat := Σ s : Fin (r + 1), Fin s.1 → Matrix (Fin r) (Fin r) 𝔽
  let validPats : Finset Pat := univ.filter fun p => IsValidRetained p.2
  by_cases hne : validPats.Nonempty
  · let mval : ℝ := validPats.inf' hne fun p =>
      discEntropy (Fintype.card 𝔽) (retainedSumDist U (minorityTilt U (r + 1) z) p.2) - H
    have hmval_pos : 0 < mval := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hlt := retained_sum_entropy_gt hr U hd hz0 hz1 hH_ent hproj_gap (mem_filter.mp hp).2
      linarith
    refine ⟨mval, hmval_pos, fun s A hvalid => ?_⟩
    have hs_lt : s < r + 1 := Nat.lt_succ_of_le hvalid.1.2
    let p : Pat := ⟨⟨s, hs_lt⟩, A⟩
    have hp_mem : p ∈ validPats := mem_filter.mpr ⟨mem_univ p, hvalid⟩
    have hle := Finset.inf'_le (fun p : Pat =>
      discEntropy (Fintype.card 𝔽) (retainedSumDist U (minorityTilt U (r + 1) z) p.2) - H) hp_mem
    dsimp only [mval] at hle ⊢
    linarith
  · refine ⟨1, one_pos, fun s A hvalid => ?_⟩
    exfalso
    have hs_lt : s < r + 1 := Nat.lt_succ_of_le hvalid.1.2
    exact hne ⟨⟨⟨s, hs_lt⟩, A⟩, mem_filter.mpr ⟨mem_univ _, hvalid⟩⟩

/-! ### Shifted Independent-Block Hoeffding Bound -/

/-- If `ν₀` on `D` satisfies `H_q(ν₀) ≥ H + η₁`, and `δ₁ > 0` is chosen by uniform continuity so that
`tvDist P Q < 2 δ₁ → |H_q(P) - H| < η₁`, then for any deterministic shifts `z : Fin m → D` and
any `0 < δ < δ₁`, independent blocks `Ỹ_k ~ ν₀ * δ_{z_k}` satisfy
`Pr[tvDist (empDist Ỹ) Q ≤ δ] ≤ 2 |D| exp(-8 δ₁^2 m / |D|^2)`. -/
lemma shifted_hoeffding_bound {D : Type*} [Fintype D] [DecidableEq D] [AddCommGroup D]
    {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    {Q ν₀ : D → ℝ} (hQ : IsProbDist Q) (hν₀ : IsProbDist ν₀)
    {η₁ δ₁ δ : ℝ} (hη₁ : 0 < η₁) (hδ₁ : 0 < δ₁) (hδ_lt : δ < δ₁)
    (hent_gap : discEntropy q Q + η₁ ≤ discEntropy q ν₀)
    (huc : ∀ P : D → ℝ, IsProbDist P → tvDist P Q ≤ 2 * δ₁ →
      |discEntropy q P - discEntropy q Q| ≤ η₁ / 2)
    (z : Fin m → D) :
    (∑ Y : Fin m → D,
      if tvDist (empDist (fun k => z k + Y k)) Q ≤ δ then ∏ k : Fin m, ν₀ (Y k) else 0) ≤
      2 * (Fintype.card D : ℝ) *
        Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hD_pos : (0 : ℝ) < Fintype.card D := by
    have : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨0⟩
    positivity
  have hlogq_pos : 0 < Real.log (q : ℝ) := logq_pos_base hq
  -- Shifted block laws `ν_k(v) = ν₀(v - z_k)` and average law `ν̄(v) = (1/m) ∑_k ν_k(v)`
  let ν_blk : Fin m → D → ℝ := fun k v => ν₀ (v - z k)
  have hν_blk : ∀ k : Fin m, IsProbDist (ν_blk k) := fun k =>
    ⟨fun v => hν₀.1 (v - z k), by simpa [ν_blk, hν₀.2] using Equiv.sum_comp (Equiv.subRight (z k)) ν₀⟩
  let wt_unif : Fin m → ℝ := fun _ => (m : ℝ)⁻¹
  have hwt : IsProbDist wt_unif :=
    ⟨fun _ => by positivity, by simp [wt_unif, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']⟩
  let ν_bar : D → ℝ := fun v => ∑ k : Fin m, wt_unif k * ν_blk k v
  have hν_bar : IsProbDist ν_bar := by
    refine ⟨fun v => Finset.sum_nonneg fun k _ => mul_nonneg (hwt.1 k) ((hν_blk k).1 v), ?_⟩
    calc ∑ v : D, ∑ k : Fin m, wt_unif k * ν_blk k v
        = ∑ k : Fin m, wt_unif k * ∑ v : D, ν_blk k v := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = 1 := by simp_rw [(hν_blk _).2, mul_one, hwt.2]
  -- By concavity and translation invariance of entropy, `H_q(ν̄) ≥ H_q(ν₀) ≥ H_q(Q) + η₁`
  have hν_bar_ent : discEntropy q Q + η₁ ≤ discEntropy q ν_bar := by
    have hconc := natEntropy_concave hwt hν_blk
    have hshift_ent : ∀ k : Fin m, natEntropy (ν_blk k) = natEntropy ν₀ := fun k => by
      unfold natEntropy ν_blk; congr 1
      exact Equiv.sum_comp (Equiv.subRight (z k)) (fun v => ν₀ v * Real.log (ν₀ v))
    simp_rw [hshift_ent, ← Finset.sum_mul, hwt.2, one_mul] at hconc
    have hle : discEntropy q ν₀ ≤ discEntropy q ν_bar := by
      rw [discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div]
      exact div_le_div_of_nonneg_right hconc hlogq_pos.le
    linarith
  -- Hence `tvDist ν_bar Q > 2 δ₁`!
  have htv_bar : 2 * δ₁ < tvDist ν_bar Q := by
    by_contra hle; push Not at hle
    have habs := huc ν_bar hν_bar hle
    have h1 := (abs_le.mp habs).2
    linarith
  -- For any `Y` with `tvDist (empDist (z + Y)) Q ≤ δ`, we have `tvDist (empDist (z + Y)) ν_bar > δ₁`,
  -- so `∃ v : D, 2 δ₁ / |D| ≤ |empDist (z + Y) v - ν_bar v|`!
  have hex_coord : ∀ Y : Fin m → D,
      tvDist (empDist (fun k => z k + Y k)) Q ≤ δ →
      ∃ v : D, 2 * δ₁ / (Fintype.card D : ℝ) ≤ |empDist (fun k => z k + Y k) v - ν_bar v| := by
    intro Y hY
    have htri := tvDist_triangle ν_bar (empDist (fun k => z k + Y k)) Q
    rw [tvDist_comm ν_bar (empDist (fun k => z k + Y k))] at htri
    have htv_gt : δ₁ < tvDist (empDist (fun k => z k + Y k)) ν_bar := by linarith
    by_contra hno; push Not at hno
    have hsum_le : ∑ v : D, |empDist (fun k => z k + Y k) v - ν_bar v| < 2 * δ₁ := by
      have h1 : ∑ v : D, |empDist (fun k => z k + Y k) v - ν_bar v| <
          ∑ _v : D, (2 * δ₁ / (Fintype.card D : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (⟨0, mem_univ 0⟩ : (univ : Finset D).Nonempty)
          (fun v _ => hno v)
      simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hD_pos.ne'] using h1
    unfold tvDist at htv_gt
    linarith
  -- Union bound over `v : D` and apply `hoeffding_prod_abs`!
  have hunion : (∑ Y : Fin m → D,
        if tvDist (empDist (fun k => z k + Y k)) Q ≤ δ then ∏ k : Fin m, ν₀ (Y k) else 0) ≤
      ∑ v : D, ∑ Y : Fin m → D,
        if 2 * δ₁ * (m : ℝ) / (Fintype.card D : ℝ) ≤
            |(∑ k : Fin m, if z k + Y k = v then (1 : ℝ) else 0) -
              ∑ k : Fin m, ∑ x : D, ν₀ x * (if z k + x = v then (1 : ℝ) else 0)|
        then ∏ k : Fin m, ν₀ (Y k) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro Y _
    have hnn : 0 ≤ ∏ k : Fin m, ν₀ (Y k) := Finset.prod_nonneg fun k _ => hν₀.1 (Y k)
    by_cases hY : tvDist (empDist (fun k => z k + Y k)) Q ≤ δ
    · rw [if_pos hY]
      rcases hex_coord Y hY with ⟨v₀, hv₀⟩
      have hterm_eq : |(∑ k : Fin m, if z k + Y k = v₀ then (1 : ℝ) else 0) -
            ∑ k : Fin m, ∑ x : D, ν₀ x * (if z k + x = v₀ then (1 : ℝ) else 0)| =
          (m : ℝ) * |empDist (fun k => z k + Y k) v₀ - ν_bar v₀| := by
        have h1 : (∑ k : Fin m, if z k + Y k = v₀ then (1 : ℝ) else 0) =
            (m : ℝ) * empDist (fun k => z k + Y k) v₀ := by
          unfold empDist
          rw [mul_div_cancel₀ _ hm_pos.ne', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : (∑ k : Fin m, ∑ x : D, ν₀ x * (if z k + x = v₀ then (1 : ℝ) else 0)) =
            (m : ℝ) * ν_bar v₀ := by
          dsimp only [ν_bar, wt_unif, ν_blk]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
          have huniq : ∀ x : D, (z k + x = v₀) ↔ x = v₀ - z k :=
            fun x => ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
          simp [huniq]
        rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos hm_pos]
      have hcond_v0 : 2 * δ₁ * (m : ℝ) / (Fintype.card D : ℝ) ≤
          |(∑ k : Fin m, if z k + Y k = v₀ then (1 : ℝ) else 0) -
            ∑ k : Fin m, ∑ x : D, ν₀ x * (if z k + x = v₀ then (1 : ℝ) else 0)| := by
        rw [hterm_eq]
        have := mul_le_mul_of_nonneg_left hv₀ hm_pos.le
        linarith [show (m : ℝ) * (2 * δ₁ / (Fintype.card D : ℝ)) =
          2 * δ₁ * (m : ℝ) / (Fintype.card D : ℝ) by ring]
      calc ∏ k : Fin m, ν₀ (Y k)
          = if 2 * δ₁ * (m : ℝ) / (Fintype.card D : ℝ) ≤
                |(∑ k : Fin m, if z k + Y k = v₀ then (1 : ℝ) else 0) -
                  ∑ k : Fin m, ∑ x : D, ν₀ x * (if z k + x = v₀ then (1 : ℝ) else 0)|
            then ∏ k : Fin m, ν₀ (Y k) else 0 := (if_pos hcond_v0).symm
        _ ≤ ∑ v : D, if 2 * δ₁ * (m : ℝ) / (Fintype.card D : ℝ) ≤
                |(∑ k : Fin m, if z k + Y k = v then (1 : ℝ) else 0) -
                  ∑ k : Fin m, ∑ x : D, ν₀ x * (if z k + x = v then (1 : ℝ) else 0)|
              then ∏ k : Fin m, ν₀ (Y k) else 0 :=
            Finset.single_le_sum (fun v _ => ite_nonneg hnn le_rfl) (mem_univ v₀)
    · rw [if_neg hY]
      exact Finset.sum_nonneg fun v _ => ite_nonneg hnn le_rfl
  calc (∑ Y : Fin m → D,
          if tvDist (empDist (fun k => z k + Y k)) Q ≤ δ then ∏ k : Fin m, ν₀ (Y k) else 0)
      ≤ ∑ v : D, ∑ Y : Fin m → D,
          if 2 * δ₁ * (m : ℝ) / (Fintype.card D : ℝ) ≤
              |(∑ k : Fin m, if z k + Y k = v then (1 : ℝ) else 0) -
                ∑ k : Fin m, ∑ x : D, ν₀ x * (if z k + x = v then (1 : ℝ) else 0)|
          then ∏ k : Fin m, ν₀ (Y k) else 0 := hunion
    _ ≤ ∑ _v : D, 2 * Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum; intro v _
        have hhoeff := hoeffding_prod_abs (m := m) hm (α := fun _ => D)
          (fun _ => ν₀) (fun _ => hν₀)
          (fun k x => if z k + x = v then (1 : ℝ) else 0)
          (a := 0) (b := 1) zero_lt_one
          (fun k x => by split_ifs <;> norm_num)
          (fun k x => by split_ifs <;> norm_num)
          (t := 2 * δ₁ * (m : ℝ) / (Fintype.card D : ℝ)) (by positivity)
        convert hhoeff using 2
        congr 1
        field_simp [hm_pos.ne', hD_pos.ne']; ring
    _ = 2 * (Fintype.card D : ℝ) *
          Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Helper: Number of `m`-Types on a Finite Alphabet -/

/-- Number of distinct length-`m` empirical distributions on `D` is at most `(m + 1)^|D|`. -/
lemma card_empDist_image_le {D : Type*} [Fintype D] [DecidableEq D] (m : ℕ) :
    ((univ.image (empDist (α := D) (m := m))).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ Fintype.card D := by
  let countMap : (Fin m → D) → (D → Fin (m + 1)) := fun X v =>
    ⟨(univ.filter fun r : Fin m => X r = v).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  have hcard_le : (univ.image (empDist (α := D) (m := m))).card ≤
      (univ.image countMap).card := by
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (univ.image (empDist (α := D) (m := 0))).card ≤ 1 := by
        calc (univ.image (empDist (α := D) (m := 0))).card
            ≤ (univ : Finset (Fin 0 → D)).card := Finset.card_image_le
          _ = 1 := by simp
      have h2 : 1 ≤ (univ.image countMap).card :=
        Finset.card_pos.mpr ⟨countMap Fin.elim0, mem_image.mpr ⟨Fin.elim0, mem_univ _, rfl⟩⟩
      omega
    · have hm_pos : (0 : ℝ) < m := by positivity
      let toEmp : (D → Fin (m + 1)) → (D → ℝ) := fun c v => (c v : ℝ) / (m : ℝ)
      have hsub : univ.image (empDist (α := D) (m := m)) ⊆ (univ.image countMap).image toEmp := by
        intro T hT
        rcases mem_image.mp hT with ⟨X, _, rfl⟩
        exact mem_image.mpr ⟨countMap X, mem_image.mpr ⟨X, mem_univ X, rfl⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have htot : (univ.image countMap).card ≤ (m + 1) ^ Fintype.card D := by
    calc (univ.image countMap).card
        ≤ (univ : Finset (D → Fin (m + 1))).card := Finset.card_le_univ _
      _ = (m + 1) ^ Fintype.card D := by simp [Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast hcard_le.trans htot

/-! ### Partial Overlap Bound (`1 ≤ j < r`) for the Linear-Map Model `ℐ` -/

set_option maxHeartbeats 1200000 in
/-- Conditional partial-overlap bound (`1 ≤ j < r`) for a fixed direct subfamily `ℱ` and a fixed
subspace `S` with `dim(S ∩ ℱ.sup id) = j`:
`Pr[IsHit S ∧ ∀ T ∈ ℱ, IsHit T] ≤ |GL_r| * (m + 1)^|D| * q^{m(((r - j)/r) H - δ_gap) - d m (r - j)} * u₀^{|ℱ|}`. -/
private lemma partial_overlap_single_S {b k m r j : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (hj1 : 1 ≤ j) (hjr : j < r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    (p : ℝ) {z δ H δ_gap : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hδ_sep : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ < tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z))
    (hgap_ball : ∀ (T : QuotD U (r + 1) → ℝ), IsProbDist T →
      tvDist T (minorityTilt U (r + 1) z) ≤ δ →
      ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)), V ≠ ⊥ → V ≠ ⊤ →
        Module.finrank 𝔽 V = j →
        discEntropy (Fintype.card 𝔽) T - projEntropy T V ≤
          (((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap)
    {ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))}
    (hℱ_dim : ∀ T ∈ ℱ, Module.finrank 𝔽 T = r)
    (hℱ_dir : IsDirectSubfamily r ℱ)
    {S : Submodule 𝔽 (Fin k → 𝔽)} (hS_dim : Module.finrank 𝔽 S = r)
    (hS_inf : Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j) :
    let Q := minorityTilt U (r + 1) z
    let u₀ := hitProbU0 U m p r Q δ
    (∑ G : RandLinMap U k m,
      if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T then unifRandLinMap U k m G else 0) ≤
      (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
        ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
        (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
          ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) *
        u₀ ^ ℱ.card := by
  intro Q u₀
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hq_gt1 : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast (show 1 < Fintype.card 𝔽 by omega)
  let V := ℱ.sup id
  have hV_dim : Module.finrank 𝔽 V = r * ℱ.card := hℱ_dir
  -- Choose a basis `bV` of `V` (length `dV = r * ℱ.card`), and a basis `B₀` of `S` whose first `j`
  -- vectors span `S ∩ V` and whose last `r - j` vectors are complementary to `S ∩ V` in `S`.
  let dV := r * ℱ.card
  haveI : Module.Free 𝔽 V := Module.Free.of_divisionRing 𝔽 V
  let bV : Basis (Fin dV) 𝔽 V := Module.finBasisOfFinrankEq 𝔽 V hV_dim
  let W₀ : Submodule 𝔽 S := (S ⊓ V).comap S.subtype
  have hW₀_dim : Module.finrank 𝔽 W₀ = j := by
    have hmap : W₀.map S.subtype = S ⊓ V := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    rw [← hS_inf, ← hmap, ← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective (S.subtype.domRestrict W₀) (by
      intro a b h; exact Subtype.ext (Subtype.ext h))).finrank_eq
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl W₀
  have hW₁_dim : Module.finrank 𝔽 W₁ = r - j := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
    rw [hW₁.sup_eq_top, hW₁.inf_eq_bot, finrank_top, finrank_bot, add_zero, hS_dim, hW₀_dim] at h1
    omega
  haveI : Module.Free 𝔽 W₀ := Module.Free.of_divisionRing 𝔽 W₀
  haveI : Module.Free 𝔽 W₁ := Module.Free.of_divisionRing 𝔽 W₁
  let b₀ : Basis (Fin j) 𝔽 W₀ := Module.finBasisOfFinrankEq 𝔽 W₀ hW₀_dim
  let b₁ : Basis (Fin (r - j)) 𝔽 W₁ := Module.finBasisOfFinrankEq 𝔽 W₁ hW₁_dim
  -- Combine `b₀` and `b₁` into a basis `B₀ : Basis (Fin r) 𝔽 S`
  have hj_add : j + (r - j) = r := Nat.add_sub_of_le hjr.le
  let e_idx : Fin j ⊕ Fin (r - j) ≃ Fin r := finSumFinEquiv.trans (finCongr hj_add)
  let B₀_raw : Fin r → S := fun idx =>
    match e_idx.symm idx with
    | Sum.inl s => (b₀ s : S)
    | Sum.inr t => (b₁ t : S)
  have hB₀_li : LinearIndependent 𝔽 B₀_raw := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ s : Fin j, c (e_idx (Sum.inl s)) • (b₀ s : S)) +
        (∑ t : Fin (r - j), c (e_idx (Sum.inr t)) • (b₁ t : S)) = 0 := by
      have h1 := Equiv.sum_comp e_idx (fun idx => c idx • B₀_raw idx)
      rw [Fintype.sum_sum_type] at h1
      simpa [B₀_raw] using h1.trans hc
    have hmem0 : (∑ s : Fin j, c (e_idx (Sum.inl s)) • (b₀ s : S)) ∈ W₀ :=
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (b₀ s).2
    have hmem1 : (∑ t : Fin (r - j), c (e_idx (Sum.inr t)) • (b₁ t : S)) ∈ W₁ :=
      Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (b₁ t).2
    have hbot : (∑ s : Fin j, c (e_idx (Sum.inl s)) • (b₀ s : S)) = 0 ∧
        (∑ t : Fin (r - j), c (e_idx (Sum.inr t)) • (b₁ t : S)) = 0 := by
      have hneg : (∑ s : Fin j, c (e_idx (Sum.inl s)) • (b₀ s : S)) =
          -(∑ t : Fin (r - j), c (e_idx (Sum.inr t)) • (b₁ t : S)) := eq_neg_of_add_eq_zero_left hsplit
      have hmem_inf : (∑ s : Fin j, c (e_idx (Sum.inl s)) • (b₀ s : S)) ∈ W₀ ⊓ W₁ :=
        ⟨hmem0, hneg ▸ W₁.neg_mem hmem1⟩
      rw [hW₁.inf_eq_bot, Submodule.mem_bot] at hmem_inf
      exact ⟨hmem_inf, by rw [hmem_inf, zero_add] at hsplit; exact hsplit⟩
    intro idx
    cases h : e_idx.symm idx with
    | inl s =>
      have h0 : ∑ s' : Fin j, c (e_idx (Sum.inl s')) • b₀ s' = 0 := by
        apply Subtype.ext; simpa [Submodule.coe_sum, SetLike.val_smul] using hbot.1
      have hcs : c (e_idx (Sum.inl s)) = 0 := by
        let f : W₀ →ₗ[𝔽] 𝔽 := (Finsupp.lapply s).comp b₀.repr.toLinearMap
        have h1 := congr_arg f h0
        rw [map_sum, map_zero] at h1
        simpa [f, map_smul, Basis.repr_self, Finsupp.single_apply] using h1
      simpa [← h] using hcs
    | inr t =>
      have h0 : ∑ t' : Fin (r - j), c (e_idx (Sum.inr t')) • b₁ t' = 0 := by
        apply Subtype.ext; simpa [Submodule.coe_sum, SetLike.val_smul] using hbot.2
      have hct : c (e_idx (Sum.inr t)) = 0 := by
        let f : W₁ →ₗ[𝔽] 𝔽 := (Finsupp.lapply t).comp b₁.repr.toLinearMap
        have h1 := congr_arg f h0
        rw [map_sum, map_zero] at h1
        simpa [f, map_smul, Basis.repr_self, Finsupp.single_apply] using h1
      simpa [← h] using hct
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let B₀ : Basis (Fin r) 𝔽 S := basisOfLinearIndependentOfCardEqFinrank hB₀_li (by simp [hS_dim])
  -- Concatenate `bV` (length `dV`) and `b₁` (length `r - j`): linearly independent in `Fin k → 𝔽`!
  let v_all : Fin (dV + (r - j)) → (Fin k → 𝔽) := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl i => (bV i : Fin k → 𝔽)
    | Sum.inr t => ((b₁ t : S) : Fin k → 𝔽)
  have hv_all_li : LinearIndependent 𝔽 v_all := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ i : Fin dV, c (finSumFinEquiv (Sum.inl i)) • (bV i : Fin k → 𝔽)) +
        (∑ t : Fin (r - j), c (finSumFinEquiv (Sum.inr t)) • ((b₁ t : S) : Fin k → 𝔽)) = 0 := by
      have h1 := Equiv.sum_comp finSumFinEquiv (fun idx => c idx • v_all idx)
      rw [Fintype.sum_sum_type] at h1
      simpa [v_all] using h1.trans hc
    have hVmem : (∑ i : Fin dV, c (finSumFinEquiv (Sum.inl i)) • (bV i : Fin k → 𝔽)) ∈ V :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bV i).2
    let wS : S := ∑ t : Fin (r - j), c (finSumFinEquiv (Sum.inr t)) • (b₁ t : S)
    have hwS_W1 : wS ∈ W₁ := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (b₁ t).2
    have hwS_V : (wS : Fin k → 𝔽) ∈ V := by
      have heq : (wS : Fin k → 𝔽) = -(∑ i : Fin dV, c (finSumFinEquiv (Sum.inl i)) • (bV i : Fin k → 𝔽)) := by
        have h1 : (wS : Fin k → 𝔽) = ∑ t : Fin (r - j), c (finSumFinEquiv (Sum.inr t)) • ((b₁ t : S) : Fin k → 𝔽) := by
          simp [wS, Submodule.coe_sum, SetLike.val_smul]
        rw [h1]; exact eq_neg_of_add_eq_zero_right hsplit
      rw [heq]; exact V.neg_mem hVmem
    have hwS_W0 : wS ∈ W₀ := ⟨wS.2, hwS_V⟩
    have hwS_0 : wS = 0 := by
      have : wS ∈ W₀ ⊓ W₁ := ⟨hwS_W0, hwS_W1⟩
      rwa [hW₁.inf_eq_bot, Submodule.mem_bot] at this
    have hV_0 : ∑ i : Fin dV, c (finSumFinEquiv (Sum.inl i)) • (bV i : Fin k → 𝔽) = 0 := by
      have h1 : (wS : Fin k → 𝔽) = ∑ t : Fin (r - j), c (finSumFinEquiv (Sum.inr t)) • ((b₁ t : S) : Fin k → 𝔽) := by
        simp [wS, Submodule.coe_sum, SetLike.val_smul]
      rw [← h1, hwS_0, Submodule.coe_zero, add_zero] at hsplit; exact hsplit
    intro idx
    cases h : finSumFinEquiv.symm idx with
    | inl i =>
      have h0 : ∑ i' : Fin dV, c (finSumFinEquiv (Sum.inl i')) • bV i' = 0 := by
        apply Subtype.ext; simpa [Submodule.coe_sum, SetLike.val_smul] using hV_0
      have hci : c (finSumFinEquiv (Sum.inl i)) = 0 := by
        let f : V →ₗ[𝔽] 𝔽 := (Finsupp.lapply i).comp bV.repr.toLinearMap
        have h1 := congr_arg f h0
        rw [map_sum, map_zero] at h1
        simpa [f, map_smul, Basis.repr_self, Finsupp.single_apply] using h1
      simpa [← h] using hci
    | inr t =>
      have h0 : ∑ t' : Fin (r - j), c (finSumFinEquiv (Sum.inr t')) • b₁ t' = 0 := by
        apply Subtype.ext; simpa [wS, Submodule.coe_sum, SetLike.val_smul] using hwS_0
      have hct : c (finSumFinEquiv (Sum.inr t)) = 0 := by
        let f : W₁ →ₗ[𝔽] 𝔽 := (Finsupp.lapply t).comp b₁.repr.toLinearMap
        have h1 := congr_arg f h0
        rw [map_sum, map_zero] at h1
        simpa [f, map_smul, Basis.repr_self, Finsupp.single_apply] using h1
      simpa [← h] using hct
  -- Union bound over `A ∈ GL_r(𝔽)` using `isHit_iff_exists_gl`
  have hunion_gl : (∑ G : RandLinMap U k m,
        if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T then unifRandLinMap U k m G else 0) ≤
      ∑ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
        ∑ G : RandLinMap U k m,
          if IsTypicalWitness U m p r Q δ
              (fun row => glRightActD U A (basisImgD U G (fun i => (B₀ i : Fin k → 𝔽)) row)) ∧
            (∀ T ∈ ℱ, IsHit U p Q δ G T)
          then unifRandLinMap U k m G else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro G _
    have hnn : 0 ≤ unifRandLinMap U k m G := (unifRandLinMap_isProbDist U k m).1 G
    by_cases hG : IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
    · rw [if_pos hG]
      obtain ⟨A, hA⟩ := (isHit_iff_exists_gl U p Q δ G B₀).mp hG.1
      calc unifRandLinMap U k m G
          = if IsTypicalWitness U m p r Q δ
              (fun row => glRightActD U A (basisImgD U G (fun i => (B₀ i : Fin k → 𝔽)) row)) ∧
              (∀ T ∈ ℱ, IsHit U p Q δ G T)
            then unifRandLinMap U k m G else 0 := (if_pos ⟨hA, hG.2⟩).symm
        _ ≤ ∑ A' : Matrix.GeneralLinearGroup (Fin r) 𝔽,
              if IsTypicalWitness U m p r Q δ
                  (fun row => glRightActD U A' (basisImgD U G (fun i => (B₀ i : Fin k → 𝔽)) row)) ∧
                (∀ T ∈ ℱ, IsHit U p Q δ G T)
              then unifRandLinMap U k m G else 0 :=
            Finset.single_le_sum (fun _ _ => ite_nonneg hnn le_rfl) (mem_univ A)
    · rw [if_neg hG]
      exact Finset.sum_nonneg fun _ _ => ite_nonneg hnn le_rfl
  -- Bound each `A ∈ GL_r(𝔽)` term!
  have hbound_A : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
      (∑ G : RandLinMap U k m,
        if IsTypicalWitness U m p r Q δ
            (fun row => glRightActD U A (basisImgD U G (fun i => (B₀ i : Fin k → 𝔽)) row)) ∧
          (∀ T ∈ ℱ, IsHit U p Q δ G T)
        then unifRandLinMap U k m G else 0) ≤
        ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
        (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
          ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) *
        u₀ ^ ℱ.card := by
    intro A
    -- For fixed `Y_V : Fin dV → Fin m → U` (representing `G ∘ bV`), `∀ T ∈ ℱ, IsHit G T` is a
    -- predicate `Φ_V Y_V`, AND `G (b₀ s)` is a deterministic linear function of `Y_V`!
    let evalV : (Fin dV → Fin m → U) → V → Fin m → U :=
      fun Y_V w row => ∑ i : Fin dV, bV.repr w i • Y_V i row
    have hevalV_eq : ∀ (G : RandLinMap U k m) (w : V),
        evalV (fun i => G (bV i : Fin k → 𝔽)) w = G (w : Fin k → 𝔽) := by
      intro G w; funext row; dsimp only [evalV]
      have hw : (w : Fin k → 𝔽) = ∑ i : Fin dV, bV.repr w i • (bV i : Fin k → 𝔽) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val (bV.sum_repr w).symm
      conv_rhs => rw [hw, map_sum]
      simp [Finset.sum_apply, map_smul, Pi.smul_apply]
    let Φ_V : (Fin dV → Fin m → U) → Prop := fun Y_V =>
      ∀ T, ∀ hT : T ∈ ℱ, ∃ B : Basis (Fin r) 𝔽 T,
        IsTypicalWitness U m p r Q δ
          (fun row => (quotDEquiv U r).symm (fun i =>
            evalV Y_V ⟨(B i : Fin k → 𝔽), (Finset.le_sup (f := id) hT) (B i).2⟩ row))
    have hΦV_iff : ∀ G : RandLinMap U k m,
        (∀ T ∈ ℱ, IsHit U p Q δ G T) ↔ Φ_V (fun i => G (bV i : Fin k → 𝔽)) := by
      intro G; constructor <;> intro h T hT
      · rcases h T hT with ⟨B, hB⟩; refine ⟨B, ?_⟩
        convert hB using 1; funext row; unfold basisImgD; congr 1; funext i
        exact congr_fun (hevalV_eq G ⟨(B i : Fin k → 𝔽),
          (Finset.le_sup (f := id) hT) (B i).2⟩) row
      · rcases h T hT with ⟨B, hB⟩; refine ⟨B, ?_⟩
        convert hB using 1; funext row; unfold basisImgD; congr 1; funext i
        exact (congr_fun (hevalV_eq G ⟨(B i : Fin k → 𝔽),
          (Finset.le_sup (f := id) hT) (B i).2⟩) row).symm
    -- For fixed `(Y_V, Y_1) ∈ (Fin dV → Fin m → U) × (Fin (r - j) → Fin m → U)`, construct
    -- `X(Y_V, Y_1) : Fin m → QuotD U (r + 1)` corresponding to `glRightActD U A ∘ basisImgD U G B₀`
    let buildX : (Fin dV → Fin m → U) → (Fin (r - j) → Fin m → U) → (Fin m → QuotD U (r + 1)) :=
      fun Y_V Y_1 row => glRightActD U A ((quotDEquiv U r).symm (fun idx =>
        match e_idx.symm idx with
        | Sum.inl s => evalV Y_V ⟨((b₀ s : S) : Fin k → 𝔽), ((b₀ s).2 : ((b₀ s : S) : Fin k → 𝔽) ∈ S ⊓ V).2⟩ row
        | Sum.inr t => Y_1 t row))
    have hbuildX_eq : ∀ G : RandLinMap U k m,
        buildX (fun i => G (bV i : Fin k → 𝔽)) (fun t => G (((b₁ t : S) : Fin k → 𝔽))) =
          (fun row => glRightActD U A (basisImgD U G (fun idx => (B₀ idx : Fin k → 𝔽)) row)) := by
      intro G; funext row; dsimp only [buildX, basisImgD]
      congr 2; funext idx
      have hB0 : (B₀ idx : Fin k → 𝔽) = (B₀_raw idx : Fin k → 𝔽) := by
        simp [B₀]
      rw [hB0]; dsimp only [B₀_raw]
      cases h : e_idx.symm idx with
      | inl s => exact congr_fun (hevalV_eq G _) row
      | inr t => rfl
    -- Apply `unif_eval_linIndep` to `v_all`!
    let Φ_all : (Fin (dV + (r - j)) → Fin m → U) → Prop := fun Y =>
      let Y_V : Fin dV → Fin m → U := fun i => Y (finSumFinEquiv (Sum.inl i))
      let Y_1 : Fin (r - j) → Fin m → U := fun t => Y (finSumFinEquiv (Sum.inr t))
      IsTypicalWitness U m p r Q δ (buildX Y_V Y_1) ∧ Φ_V Y_V
    have hiff_all : ∀ G : RandLinMap U k m,
        (IsTypicalWitness U m p r Q δ
          (fun row => glRightActD U A (basisImgD U G (fun idx => (B₀ idx : Fin k → 𝔽)) row)) ∧
          (∀ T ∈ ℱ, IsHit U p Q δ G T)) ↔ Φ_all (fun idx => G (v_all idx)) := by
      intro G; dsimp only [Φ_all]
      have h1 : (fun i : Fin dV => G (v_all (finSumFinEquiv (Sum.inl i)))) =
          (fun i : Fin dV => G (bV i : Fin k → 𝔽)) := by funext i; simp [v_all]
      have h2 : (fun t : Fin (r - j) => G (v_all (finSumFinEquiv (Sum.inr t)))) =
          (fun t : Fin (r - j) => G (((b₁ t : S) : Fin k → 𝔽))) := by funext t; simp [v_all]
      rw [h1, h2, hbuildX_eq G, hΦV_iff G]
    have hsum_all_eq : (∑ G : RandLinMap U k m,
          if IsTypicalWitness U m p r Q δ
              (fun row => glRightActD U A (basisImgD U G (fun idx => (B₀ idx : Fin k → 𝔽)) row)) ∧
            (∀ T ∈ ℱ, IsHit U p Q δ G T)
          then unifRandLinMap U k m G else 0) =
        ((univ.filter Φ_all).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ (dV + (r - j))) := by
      refine (Finset.sum_congr rfl fun G _ => if_congr (hiff_all G) rfl rfl).trans ?_
      convert unif_eval_linIndep U v_all hv_all_li Φ_all
    rw [hsum_all_eq]
    -- Factor `(univ.filter Φ_all).card = ∑_{Y_V : Φ_V Y_V} |{Y_1 : IsTypicalWitness (buildX Y_V Y_1)}|`
    -- For each fixed `Y_V`, `Y_1 ↦ buildX Y_V Y_1` is INJECTIVE and fixes the projection
    -- `matProjD U A_proj (buildX Y_V Y_1 row)` where `A_proj : Matrix (Fin r) (Fin j) 𝔽` consists of
    -- the `j` columns `e_idx (Sum.inl s)` of `(A⁻¹).1`!
    let A_proj : Matrix (Fin r) (Fin j) 𝔽 := fun i s => (A⁻¹).1 i (e_idx (Sum.inl s))
    have hA_proj_li : LinearIndependent 𝔽 (fun s : Fin j => fun i : Fin r => A_proj i s) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- `(A⁻¹).1` is invertible so its columns are linearly independent
      have hcol_li : LinearIndependent 𝔽 (fun idx : Fin r => fun i : Fin r => (A⁻¹).1 i idx) := by
        rw [Fintype.linearIndependent_iff]
        intro d hd_sum
        intro idx
        have hmul : A.1 * (A⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel A)
        have h1 : d idx = ∑ i : Fin r, A.1 idx i * (∑ l : Fin r, d l * (A⁻¹).1 i l) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          have h2 : ∀ l : Fin r, ∑ i : Fin r, A.1 idx i * (d l * (A⁻¹).1 i l) =
              d l * ((A.1 * (A⁻¹).1) idx l) := by
            intro l; rw [Matrix.mul_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          simp_rw [h2, hmul, Matrix.one_apply]; simp
        rw [h1]
        apply Finset.sum_eq_zero; intro i _
        have hi := congr_fun hd_sum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        rw [hi, mul_zero]
      let d : Fin r → 𝔽 := fun idx =>
        match e_idx.symm idx with
        | Sum.inl s => c s
        | Sum.inr _ => 0
      have hd_zero : ∑ idx : Fin r, d idx • (fun i : Fin r => (A⁻¹).1 i idx) = 0 := by
        rw [← Equiv.sum_comp e_idx]
        rw [Fintype.sum_sum_type]
        have h1 : (∑ t : Fin (r - j), d (e_idx (Sum.inr t)) • (fun i : Fin r => (A⁻¹).1 i (e_idx (Sum.inr t)))) = 0 := by
          apply Finset.sum_eq_zero; intro t _; simp [d]
        rw [h1, add_zero]
        simpa [d, A_proj] using hc
      intro s
      have hs := Fintype.linearIndependent_iff.mp hcol_li d hd_zero (e_idx (Sum.inl s))
      simpa [d] using hs
    let V_A : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) :=
      Submodule.span 𝔽 (Set.range fun s : Fin j => colToE r (fun i => A_proj i s))
    have hVA_dim : Module.finrank 𝔽 V_A = j := by
      have hli : LinearIndependent 𝔽 (fun s : Fin j => colToE r (fun i => A_proj i s)) :=
        hA_proj_li.map' (colToE r) (LinearMap.ker_eq_bot.mpr (colToE_injective r))
      dsimp only [V_A]
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hVA_ne_bot : V_A ≠ ⊥ := by intro h; rw [h, finrank_bot] at hVA_dim; omega
    have hVA_ne_top : V_A ≠ ⊤ := by
      intro h
      have hE_dim : Module.finrank 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) = r := by
        have hsurj : Function.Surjective (colToE (𝔽 := 𝔽) r) := by
          intro ⟨u, hu⟩
          refine ⟨fun i : Fin r => u i.castSucc, ?_⟩
          apply Subtype.ext; funext i
          rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
          · simp [colToE, Fin.snoc_castSucc]
          · simp only [colToE, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
            have hu' : ∑ i : Fin (r + 1), u i = 0 := hu
            rw [Fin.sum_univ_castSucc] at hu'
            exact (eq_neg_of_add_eq_zero_right hu').symm
        rw [← (LinearEquiv.ofBijective (colToE (𝔽 := 𝔽) r) ⟨colToE_injective r, hsurj⟩).finrank_eq,
          Module.finrank_fin_fun 𝔽]
      rw [h, finrank_top, hE_dim] at hVA_dim; omega
    -- For every fixed `Y_V`, bound `|{Y_1 : IsTypicalWitness (buildX Y_V Y_1)}|` via `lem_cond_type`!
    have hfiber_bd : ∀ Y_V : Fin dV → Fin m → U,
        ((univ.filter fun Y_1 : Fin (r - j) → Fin m → U =>
            IsTypicalWitness U m p r Q δ (buildX Y_V Y_1)).card : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
            (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap)) := by
      intro Y_V
      let y_fix : Fin m → (Fin j → U) := fun row s =>
        evalV Y_V ⟨((b₀ s : S) : Fin k → 𝔽), ((b₀ s).2 : ((b₀ s : S) : Fin k → 𝔽) ∈ S ⊓ V).2⟩ row
      -- Check `matProjD U A_proj (buildX Y_V Y_1 row) = y_fix row` for ALL `Y_1`!
      have hproj_eq : ∀ (Y_1 : Fin (r - j) → Fin m → U) (row : Fin m),
          matProjD U A_proj (buildX Y_V Y_1 row) = y_fix row := by
        intro Y_1 row; funext s
        unfold matProjD A_proj buildX
        have h1 : ∀ i : Fin r, quotDEquiv U r (glRightActD U A ((quotDEquiv U r).symm (fun idx =>
              match e_idx.symm idx with
              | Sum.inl s' => y_fix row s'
              | Sum.inr t => Y_1 t row))) i =
            quotDEquiv U r (glRightActD U A ((quotDEquiv U r).symm (fun idx =>
              match e_idx.symm idx with
              | Sum.inl s' => y_fix row s'
              | Sum.inr t => Y_1 t row))) i := fun _ => rfl
        have h2 : ∑ i : Fin r, (A⁻¹).1 i (e_idx (Sum.inl s)) •
              quotDEquiv U r (glRightActD U A ((quotDEquiv U r).symm (fun idx =>
                match e_idx.symm idx with
                | Sum.inl s' => y_fix row s'
                | Sum.inr t => Y_1 t row))) i =
            quotDEquiv U r (glRightActD U A⁻¹ (glRightActD U A ((quotDEquiv U r).symm (fun idx =>
              match e_idx.symm idx with
              | Sum.inl s' => y_fix row s'
              | Sum.inr t => Y_1 t row)))) (e_idx (Sum.inl s)) := by
          unfold glRightActD; simp [glRightActU, matRightActU]
        rw [h2]
        have hcancel : ∀ v : QuotD U (r + 1), glRightActD U A⁻¹ (glRightActD U A v) = v := by
          intro v; apply (quotDEquiv U r).injective; funext l; apply Subtype.ext; funext coord
          simp only [glRightActD, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
          change (∑ i : Fin r, (A⁻¹).1 i l • ∑ i' : Fin r, A.1 i' i • quotDEquiv U r v i').1 coord =
            (quotDEquiv U r v l).1 coord
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          have hmul : A.1 * (A⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel A)
          have ht : ∀ i' : Fin r, ∑ i : Fin r, (A⁻¹).1 i l * (A.1 i' i * (quotDEquiv U r v i').1 coord) =
              ((A.1 * (A⁻¹).1) i' l) * (quotDEquiv U r v i').1 coord := by
            intro i'; rw [Matrix.mul_apply, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
          simp_rw [ht, hmul, Matrix.one_apply]; simp
        rw [hcancel, LinearEquiv.apply_symm_apply]
        simp
      -- `buildX Y_V` is injective in `Y_1`
      have hbuild_inj : Function.Injective (buildX Y_V) := by
        intro Y₁ Y₂ h
        funext t row
        have h1 := (quotDEquiv U r).symm.injective ((glRightActD U A).injective (congr_fun h row))
        have h2 := congr_fun h1 (e_idx (Sum.inr t))
        simpa using h2
      -- Map `Y_1 ↦ buildX Y_V Y_1` into `{X : tvDist (empDist X) Q ≤ δ ∧ ∀ row, matProjD U A_proj (X row) = y_fix row}`
      let Xset := univ.filter fun X : Fin m → QuotD U (r + 1) =>
        tvDist (empDist X) Q ≤ δ ∧ ∀ row : Fin m, matProjD U A_proj (X row) = y_fix row
      have hcard_le : (univ.filter fun Y_1 => IsTypicalWitness U m p r Q δ (buildX Y_V Y_1)).card ≤
          Xset.card := by
        calc (univ.filter fun Y_1 => IsTypicalWitness U m p r Q δ (buildX Y_V Y_1)).card
            = ((univ.filter fun Y_1 => IsTypicalWitness U m p r Q δ (buildX Y_V Y_1)).image (buildX Y_V)).card :=
              (Finset.card_image_of_injective _ hbuild_inj).symm
          _ ≤ Xset.card := Finset.card_le_card fun X hX => by
              rcases mem_image.mp hX with ⟨Y_1, hY1, rfl⟩
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hY1).2.2, hproj_eq Y_1⟩
      -- Group `Xset` by `T = empDist X` and apply `lem_cond_type`!
      let Tset := (univ.image (empDist (α := QuotD U (r + 1)) (m := m))).filter
        fun T => tvDist T Q ≤ δ ∧ empDist y_fix = pushforward (matProjD U A_proj) T
      have hfib : Xset.card = ∑ T ∈ Tset,
          (univ.filter fun X : Fin m → QuotD U (r + 1) =>
            empDist X = T ∧ ∀ row : Fin m, matProjD U A_proj (X row) = y_fix row).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := empDist) (s := Xset) (t := Tset)
          (fun X hX => by
            have hXm := (mem_filter.mp hX).2
            refine mem_filter.mpr ⟨mem_image.mpr ⟨X, mem_univ X, rfl⟩, hXm.1, ?_⟩
            have hy : y_fix = (matProjD U A_proj) ∘ X := funext fun row => (hXm.2 row).symm
            rw [hy, empDist_comp])
        rw [h1]
        apply Finset.sum_congr rfl; intro T hT
        congr 1; ext X
        simp only [Xset, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by rw [h.1]; exact (mem_filter.mp hT).2.1, h.2⟩, h.1⟩⟩
      calc ((univ.filter fun Y_1 => IsTypicalWitness U m p r Q δ (buildX Y_V Y_1)).card : ℝ)
          ≤ (Xset.card : ℝ) := by exact_mod_cast hcard_le
        _ = ∑ T ∈ Tset, ((univ.filter fun X : Fin m → QuotD U (r + 1) =>
              empDist X = T ∧ ∀ row : Fin m, matProjD U A_proj (X row) = y_fix row).card : ℝ) := by
            rw [hfib, Nat.cast_sum]
        _ ≤ ∑ _T ∈ Tset, (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap)) := by
            apply Finset.sum_le_sum; intro T hT
            have hTm := mem_filter.mp hT
            rcases mem_image.mp hTm.1 with ⟨X₀, _, rfl⟩
            have hT_prob : IsProbDist (empDist X₀) := by
              refine ⟨fun v => by unfold empDist; positivity, ?_⟩
              unfold empDist; rw [← Finset.sum_div]
              have hsum : ∑ v : QuotD U (r + 1), ((univ.filter fun r : Fin m => X₀ r = v).card : ℝ) = (m : ℝ) := by
                exact_mod_cast (by
                  have h := Finset.card_eq_sum_card_fiberwise (f := X₀) (s := (univ : Finset (Fin m)))
                    (t := (univ : Finset (QuotD U (r + 1)))) (fun _ _ => mem_univ _)
                  simpa using h.symm)
              rw [hsum, div_self (by positivity)]
            have hct := lem_cond_type hq2 hm (matProjD U A_proj) (empDist X₀) hT_prob y_fix hTm.2.2
            have hgap := hgap_ball (empDist X₀) hT_prob hTm.2.1 V_A hVA_ne_bot hVA_ne_top hVA_dim
            rw [discEntropy_pushforward_matProjD U A_proj (empDist X₀)] at hct
            refine hct.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_)
            exact mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = (Tset.card : ℝ) *
            (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
            (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap)) := by
            gcongr
            calc (Tset.card : ℝ)
                ≤ ((univ.image (empDist (α := QuotD U (r + 1)) (m := m))).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
              _ ≤ ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) := card_empDist_image_le m
    -- Sum `hfiber_bd` over `Y_V` with `Φ_V Y_V` and use `hit_direct_sum_matching` for `Pr[Φ_V]`!
    have hcard_all : ((univ.filter Φ_all).card : ℝ) ≤
        ((univ.filter Φ_V).card : ℝ) *
        (((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
          (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap))) := by
      let splitEquiv : (Fin (dV + (r - j)) → Fin m → U) ≃
          (Fin dV → Fin m → U) × (Fin (r - j) → Fin m → U) :=
        { toFun := fun Y => (fun i => Y (finSumFinEquiv (Sum.inl i)),
                              fun t => Y (finSumFinEquiv (Sum.inr t)))
          invFun := fun p idx =>
            match finSumFinEquiv.symm idx with
            | Sum.inl i => p.1 i
            | Sum.inr t => p.2 t
          left_inv := fun Y => by
            funext idx; cases h : finSumFinEquiv.symm idx with
            | inl i => simp [show idx = finSumFinEquiv (Sum.inl i) from by rw [← h, Equiv.apply_symm_apply]]
            | inr t => simp [show idx = finSumFinEquiv (Sum.inr t) from by rw [← h, Equiv.apply_symm_apply]]
          right_inv := fun ⟨a, c⟩ => by ext <;> simp }
      have hcard_eq : (univ.filter Φ_all).card =
          ∑ Y_V ∈ univ.filter Φ_V,
            (univ.filter fun Y_1 : Fin (r - j) → Fin m → U =>
              IsTypicalWitness U m p r Q δ (buildX Y_V Y_1)).card := by
        have h1 : (univ.filter Φ_all).card =
            (univ.filter fun pr : (Fin dV → Fin m → U) × (Fin (r - j) → Fin m → U) =>
              IsTypicalWitness U m p r Q δ (buildX pr.1 pr.2) ∧ Φ_V pr.1).card := by
          refine Finset.card_nbij splitEquiv ?_ ?_ ?_
          · intro Y hY; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, splitEquiv, Φ_all] at hY ⊢; exact hY
          · intro Y₁ _ Y₂ _ h; exact splitEquiv.injective h
          · intro pr hpr
            refine ⟨splitEquiv.symm pr, ?_, splitEquiv.apply_symm_apply pr⟩
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Φ_all, splitEquiv] at hpr ⊢
            simpa using hpr
        rw [h1]
        have h2 := Finset.card_eq_sum_card_fiberwise
          (f := Prod.fst)
          (s := univ.filter fun pr : (Fin dV → Fin m → U) × (Fin (r - j) → Fin m → U) =>
            IsTypicalWitness U m p r Q δ (buildX pr.1 pr.2) ∧ Φ_V pr.1)
          (t := univ.filter Φ_V)
          (fun pr hpr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpr).2.2⟩)
        rw [h2]
        apply Finset.sum_congr rfl; intro Y_V hYV
        refine Finset.card_nbij Prod.snd ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
          rw [← hp.2]; exact hp.1.1
        · intro p₁ hp₁ p₂ hp₂ h
          have h1p := (mem_filter.mp hp₁).2
          have h2p := (mem_filter.mp hp₂).2
          exact Prod.ext (h1p.trans h2p.symm) h
        · intro Y_1 hY1
          refine ⟨(Y_V, Y_1), ?_, rfl⟩
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hY1 hYV ⊢
          simp [hY1, hYV]
      rw [hcard_eq, Nat.cast_sum]
      calc ∑ Y_V ∈ univ.filter Φ_V,
              ((univ.filter fun Y_1 => IsTypicalWitness U m p r Q δ (buildX Y_V Y_1)).card : ℝ)
          ≤ ∑ _Y_V ∈ univ.filter Φ_V,
              (((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
                (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap))) :=
            Finset.sum_le_sum fun Y_V _ => hfiber_bd Y_V
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    -- Relate `(univ.filter Φ_V).card / |Fin m → U|^{dV}` to `u₀ ^ ℱ.card`
    have hΦV_prob : ((univ.filter Φ_V).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ dV) =
        u₀ ^ ℱ.card := by
      have hbV_li : LinearIndependent 𝔽 (fun i : Fin dV => (bV i : Fin k → 𝔽)) :=
        bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
      symm
      rw [← hit_direct_sum_matching hr U hd p hz0 hz1 hδ_sep hℱ_dim hℱ_dir]
      refine (Finset.sum_congr rfl fun G _ => if_congr (hΦV_iff G) rfl rfl).trans ?_
      convert unif_eval_linIndep U (fun i => (bV i : Fin k → 𝔽)) hbV_li Φ_V
    have hdenom_pos : (0 : ℝ) < (Fintype.card (Fin m → U) : ℝ) ^ (dV + (r - j)) := by
      have : 0 < Fintype.card (Fin m → U) := Fintype.card_pos_iff.mpr ⟨0⟩
      positivity
    calc ((univ.filter Φ_all).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ (dV + (r - j)))
        ≤ (((univ.filter Φ_V).card : ℝ) *
            (((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
              (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap)))) /
            ((Fintype.card (Fin m → U) : ℝ) ^ dV * (Fintype.card (Fin m → U) : ℝ) ^ (r - j)) := by
          rw [pow_add]; exact div_le_div_of_nonneg_right hcard_all (by positivity)
      _ = (((univ.filter Φ_V).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ dV)) *
            (((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
              ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap)) /
                ((Fintype.card (Fin m → U) : ℝ) ^ (r - j)))) := by ring
      _ = ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
            (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
              ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) *
            u₀ ^ ℱ.card := by
          rw [hΦV_prob, card_block_U, ← pow_mul, ← Real.rpow_natCast (Fintype.card 𝔽 : ℝ),
            ← Real.rpow_sub hq_pos]
          ring
  calc (∑ G : RandLinMap U k m,
          if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T then unifRandLinMap U k m G else 0)
      ≤ ∑ _A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
          (((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
            (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
              ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) *
            u₀ ^ ℱ.card) := hunion_gl.trans (Finset.sum_le_sum fun A _ => hbound_A A)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Total Overlap Bound (`j = r`, i.e., `S ≤ V`, `S ∉ ℱ`) -/

/-- Greedy extraction of a valid retained subset `J_ret` (`2 ≤ s ≤ r`) from any family
`A : Fin l → Matrix (Fin r) (Fin r) 𝔽` with `⨆ i, matRowSpace (A i) = ⊤` and at least two nonzero `A i`. -/
private lemma exists_valid_retained_subset {r l : ℕ} (hr : 2 ≤ r)
    (A : Fin l → Matrix (Fin r) (Fin r) 𝔽)
    (hspan : Finset.sup univ (fun i : Fin l => matRowSpace (A i)) = ⊤)
    (htwo : ∃ i₁ i₂ : Fin l, i₁ ≠ i₂ ∧ A i₁ ≠ 0 ∧ A i₂ ≠ 0) :
    ∃ (s : ℕ) (idx : Fin s → Fin l), Function.Injective idx ∧ IsValidRetained (fun ν => A (idx ν)) := by
  by_cases hinv : ∃ i₁ : Fin l, IsUnit (A i₁).det
  · rcases hinv with ⟨i₁, hi₁⟩
    rcases htwo with ⟨j₁, j₂, hne, hj₁, hj₂⟩
    obtain ⟨i₂, hi12, hi₂⟩ : ∃ i₂ : Fin l, i₁ ≠ i₂ ∧ A i₂ ≠ 0 := by
      by_cases h : i₁ = j₁
      · exact ⟨j₂, h ▸ hne, hj₂⟩
      · exact ⟨j₁, h, hj₁⟩
    let idx : Fin 2 → Fin l := ![i₁, i₂]
    refine ⟨2, idx, ?_, ⟨⟨le_rfl, hr⟩, Or.inl ⟨by omega, by omega,
      by simpa [idx] using hi₁, by simpa [idx] using hi₂⟩⟩⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢
    · exact absurd hab hi12
    · exact absurd hab.symm hi12
  · push Not at hinv
    have hrank_lt : ∀ i : Fin l, Module.finrank 𝔽 (matRowSpace (A i)) < r := by
      intro i
      have hle : Module.finrank 𝔽 (matRowSpace (A i)) ≤ r := by
        calc Module.finrank 𝔽 (matRowSpace (A i))
            ≤ Module.finrank 𝔽 (Fin r → 𝔽) := Submodule.finrank_le _
          _ = r := Module.finrank_fin_fun 𝔽
      by_contra hge; push Not at hge
      have heq : Module.finrank 𝔽 (matRowSpace (A i)) = r := le_antisymm hle hge
      have htop : matRowSpace (A i) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun 𝔽])
      -- If `matRowSpace (A i) = ⊤`, then `A i` is invertible!
      have hli : LinearIndependent 𝔽 (fun k : Fin r => fun j : Fin r => A i k j) :=
        linearIndependent_iff_card_eq_finrank_span.mpr (by
          change Fintype.card (Fin r) = Module.finrank 𝔽 (matRowSpace (A i))
          rw [Fintype.card_fin, heq])
      have hdet : IsUnit (A i).det :=
        (Matrix.isUnit_iff_isUnit_det (A i)).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)
      exact hinv i hdet
    -- Greedily build a strictly increasing chain of row-space sums up to `⊤`
    have hgreedy : ∀ (n : ℕ) (acc : List (Fin l)),
        acc.Nodup →
        (∀ a : Fin acc.length,
          Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin acc.length => ν.val < a.val)
            (fun ν => matRowSpace (A (acc.get ν)))) <
          Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin acc.length => ν.val ≤ a.val)
            (fun ν => matRowSpace (A (acc.get ν))))) →
        r - Module.finrank 𝔽 ↥(Finset.sup (univ : Finset (Fin acc.length))
          (fun ν => matRowSpace (A (acc.get ν)))) ≤ n →
        ∃ (acc' : List (Fin l)),
          acc'.Nodup ∧ acc'.length ≤ r ∧
          (∀ a : Fin acc'.length,
            Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin acc'.length => ν.val < a.val)
              (fun ν => matRowSpace (A (acc'.get ν)))) <
            Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin acc'.length => ν.val ≤ a.val)
              (fun ν => matRowSpace (A (acc'.get ν))))) ∧
          Finset.sup (univ : Finset (Fin acc'.length)) (fun ν => matRowSpace (A (acc'.get ν))) = ⊤ := by
      intro n
      induction n with
      | zero =>
        intro acc hnodup hinc hrem
        have hdim_top : Module.finrank 𝔽 ↥(Finset.sup (univ : Finset (Fin acc.length))
            (fun ν => matRowSpace (A (acc.get ν)))) = r := by
          have hle : Module.finrank 𝔽 ↥(Finset.sup (univ : Finset (Fin acc.length))
              (fun ν => matRowSpace (A (acc.get ν)))) ≤ r :=
            (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun 𝔽])
          omega
        have hlen_le : acc.length ≤ r := by
          -- Strict increase at each step implies `acc.length ≤ finrank (sup acc) = r`
          have hstep : ∀ k : ℕ, k ≤ acc.length →
              k ≤ Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin acc.length => ν.val < k)
                (fun ν => matRowSpace (A (acc.get ν)))) := by
            intro k; induction k with
            | zero => intro _; omega
            | succ k ihk =>
              intro hk
              have h1 := ihk (Nat.le_of_succ_le hk)
              have h2 := hinc ⟨k, hk⟩
              have hfilt : (univ.filter fun ν : Fin acc.length => ν.val ≤ k) =
                  (univ.filter fun ν : Fin acc.length => ν.val < k + 1) := by
                ext ν; simp [Nat.lt_succ_iff]
              dsimp only at h2
              rw [hfilt] at h2; omega
          have h := hstep acc.length le_rfl
          have hfilt : (univ.filter fun ν : Fin acc.length => ν.val < acc.length) = univ := by
            ext ν; simp [ν.isLt]
          rw [hfilt, hdim_top] at h; exact h
        exact ⟨acc, hnodup, hlen_le, hinc,
          Submodule.eq_top_of_finrank_eq (by rw [hdim_top, Module.finrank_fin_fun 𝔽])⟩
      | succ n ihn =>
        intro acc hnodup hinc hrem
        let Wcur := Finset.sup (univ : Finset (Fin acc.length)) (fun ν => matRowSpace (A (acc.get ν)))
        by_cases htop_cur : Wcur = ⊤
        · have hrem0 : r - Module.finrank 𝔽 Wcur ≤ n := by
            rw [htop_cur, finrank_top, Module.finrank_fin_fun 𝔽]; omega
          exact ihn acc hnodup hinc hrem0
        · -- Since `Wcur ≠ ⊤ = ⨆ i, matRowSpace (A i)`, some `i₀` has `¬ matRowSpace (A i₀) ≤ Wcur`!
          have hex_i : ∃ i₀ : Fin l, ¬ matRowSpace (A i₀) ≤ Wcur := by
            by_contra hall; push Not at hall
            have hle : Finset.sup univ (fun i : Fin l => matRowSpace (A i)) ≤ Wcur :=
              Finset.sup_le fun i _ => hall i
            rw [hspan] at hle
            exact htop_cur (top_unique hle)
          rcases hex_i with ⟨i₀, hi₀⟩
          have hi₀_not_mem : i₀ ∉ acc := by
            intro hmem
            rcases List.mem_iff_get.mp hmem with ⟨ν, rfl⟩
            exact hi₀ (Finset.le_sup (f := fun μ : Fin acc.length => matRowSpace (A (acc.get μ))) (mem_univ ν))
          let acc1 := acc ++ [i₀]
          have hnodup1 : acc1.Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton i₀,
            fun x hx y hy hxy => hi₀_not_mem (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
          have hlen1 : acc1.length = acc.length + 1 := by simp [acc1]
          have hW_lt : Module.finrank 𝔽 Wcur < Module.finrank 𝔽 ↥(Wcur ⊔ matRowSpace (A i₀)) := by
            apply Submodule.finrank_lt_finrank_of_lt
            exact lt_of_le_of_ne le_sup_left (fun h => hi₀ (h.symm ▸ le_sup_right))
          have hW1_eq : Finset.sup (univ : Finset (Fin acc1.length)) (fun ν => matRowSpace (A (acc1.get ν))) =
              Wcur ⊔ matRowSpace (A i₀) := by
            apply le_antisymm
            · refine Finset.sup_le fun ν _ => ?_
              by_cases hlt : ν.val < acc.length
              · have hget : acc1.get ν = acc.get ⟨ν.val, hlt⟩ := List.getElem_append_left hlt
                rw [hget]
                exact (Finset.le_sup (f := fun μ : Fin acc.length => matRowSpace (A (acc.get μ)))
                  (mem_univ ⟨ν.val, hlt⟩)).trans le_sup_left
              · have heq : ν.val = acc.length := by have := ν.isLt; omega
                have hget : acc1.get ν = i₀ := by
                  show (acc ++ [i₀])[ν.val] = i₀
                  simp [heq]
                rw [hget]; exact le_sup_right
            · refine sup_le ?_ ?_
              · refine Finset.sup_le fun μ _ => ?_
                let ν : Fin acc1.length := ⟨μ.val, by have := μ.isLt; omega⟩
                have hget : acc1.get ν = acc.get μ := List.getElem_append_left μ.isLt
                rw [← hget]
                exact Finset.le_sup (f := fun ν : Fin acc1.length => matRowSpace (A (acc1.get ν)))
                  (mem_univ ν)
              · let ν : Fin acc1.length := ⟨acc.length, by omega⟩
                have hget : acc1.get ν = i₀ := by
                  show (acc ++ [i₀])[acc.length] = i₀; simp
                rw [← hget]
                exact Finset.le_sup (f := fun ν : Fin acc1.length => matRowSpace (A (acc1.get ν)))
                  (mem_univ ν)
          have hinc1 : ∀ a : Fin acc1.length,
              Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin acc1.length => ν.val < a.val)
                (fun ν => matRowSpace (A (acc1.get ν)))) <
              Module.finrank 𝔽 ↥(Finset.sup (univ.filter fun ν : Fin acc1.length => ν.val ≤ a.val)
                (fun ν => matRowSpace (A (acc1.get ν)))) := by
            intro a
            by_cases hlt : a.val < acc.length
            · have heq_lt : Finset.sup (univ.filter fun ν : Fin acc1.length => ν.val < a.val)
                  (fun ν => matRowSpace (A (acc1.get ν))) =
                  Finset.sup (univ.filter fun ν : Fin acc.length => ν.val < a.val)
                  (fun ν => matRowSpace (A (acc.get ν))) := by
                apply le_antisymm
                · refine Finset.sup_le fun ν hν => ?_
                  have hν_lt : ν.val < a.val := (mem_filter.mp hν).2
                  let μ : Fin acc.length := ⟨ν.val, by omega⟩
                  have hget : acc1.get ν = acc.get μ := List.getElem_append_left (by omega)
                  rw [hget]
                  exact Finset.le_sup (f := fun μ : Fin acc.length => matRowSpace (A (acc.get μ)))
                    (mem_filter.mpr ⟨mem_univ μ, hν_lt⟩)
                · refine Finset.sup_le fun μ hμ => ?_
                  have hμ_lt : μ.val < a.val := (mem_filter.mp hμ).2
                  let ν : Fin acc1.length := ⟨μ.val, by have := μ.isLt; omega⟩
                  have hget : acc1.get ν = acc.get μ := List.getElem_append_left μ.isLt
                  rw [← hget]
                  exact Finset.le_sup (f := fun ν : Fin acc1.length => matRowSpace (A (acc1.get ν)))
                    (mem_filter.mpr ⟨mem_univ ν, hμ_lt⟩)
              have heq_le : Finset.sup (univ.filter fun ν : Fin acc1.length => ν.val ≤ a.val)
                  (fun ν => matRowSpace (A (acc1.get ν))) =
                  Finset.sup (univ.filter fun ν : Fin acc.length => ν.val ≤ a.val)
                  (fun ν => matRowSpace (A (acc.get ν))) := by
                apply le_antisymm
                · refine Finset.sup_le fun ν hν => ?_
                  have hν_le : ν.val ≤ a.val := (mem_filter.mp hν).2
                  let μ : Fin acc.length := ⟨ν.val, by omega⟩
                  have hget : acc1.get ν = acc.get μ := List.getElem_append_left (by omega)
                  rw [hget]
                  exact Finset.le_sup (f := fun μ : Fin acc.length => matRowSpace (A (acc.get μ)))
                    (mem_filter.mpr ⟨mem_univ μ, hν_le⟩)
                · refine Finset.sup_le fun μ hμ => ?_
                  have hμ_le : μ.val ≤ a.val := (mem_filter.mp hμ).2
                  let ν : Fin acc1.length := ⟨μ.val, by have := μ.isLt; omega⟩
                  have hget : acc1.get ν = acc.get μ := List.getElem_append_left μ.isLt
                  rw [← hget]
                  exact Finset.le_sup (f := fun ν : Fin acc1.length => matRowSpace (A (acc1.get ν)))
                    (mem_filter.mpr ⟨mem_univ ν, hμ_le⟩)
              rw [heq_lt, heq_le]
              exact hinc ⟨a.val, hlt⟩
            · have ha_eq : a.val = acc.length := by have := a.isLt; omega
              have hleft : Finset.sup (univ.filter fun ν : Fin acc1.length => ν.val < a.val)
                  (fun ν => matRowSpace (A (acc1.get ν))) = Wcur := by
                apply le_antisymm
                · refine Finset.sup_le fun ν hν => ?_
                  have hν_lt : ν.val < acc.length := by have := (mem_filter.mp hν).2; omega
                  let μ : Fin acc.length := ⟨ν.val, hν_lt⟩
                  have hget : acc1.get ν = acc.get μ := List.getElem_append_left hν_lt
                  rw [hget]
                  exact Finset.le_sup (f := fun μ : Fin acc.length => matRowSpace (A (acc.get μ)))
                    (mem_univ μ)
                · refine Finset.sup_le fun μ _ => ?_
                  let ν : Fin acc1.length := ⟨μ.val, by have := μ.isLt; omega⟩
                  have hget : acc1.get ν = acc.get μ := List.getElem_append_left μ.isLt
                  rw [← hget]
                  exact Finset.le_sup (f := fun ν : Fin acc1.length => matRowSpace (A (acc1.get ν)))
                    (mem_filter.mpr ⟨mem_univ ν, by change μ.val < a.val; have := μ.isLt; omega⟩)
              have hright : Finset.sup (univ.filter fun ν : Fin acc1.length => ν.val ≤ a.val)
                  (fun ν => matRowSpace (A (acc1.get ν))) = Wcur ⊔ matRowSpace (A i₀) := by
                have hfilt : (univ.filter fun ν : Fin acc1.length => ν.val ≤ a.val) = univ := by
                  ext ν; simp only [mem_filter, mem_univ, true_and, iff_true]; have := ν.isLt; omega
                rw [hfilt]; exact hW1_eq
              rw [hleft, hright]; exact hW_lt
          have hrem' : r - Module.finrank 𝔽 Wcur ≤ n + 1 := hrem
          exact ihn acc1 hnodup1 hinc1 (by rw [hW1_eq]; omega)
    obtain ⟨acc, hnodup, hlen_le, hinc, hacc_top⟩ := hgreedy r [] List.nodup_nil (fun a => Fin.elim0 a) (by simp)
    have hlen_ge2 : 2 ≤ acc.length := by
      by_contra hlt; push Not at hlt
      have hlen_cases : acc.length = 0 ∨ acc.length = 1 := by omega
      rcases hlen_cases with hlen | hlen
      · have : Finset.sup (univ : Finset (Fin acc.length)) (fun ν => matRowSpace (A (acc.get ν))) = ⊥ := by
          have : (univ : Finset (Fin acc.length)) = ∅ := by ext x; have := x.isLt; omega
          rw [this, Finset.sup_empty]
        rw [this] at hacc_top
        have hbot_dim : Module.finrank 𝔽 (⊥ : Submodule 𝔽 (Fin r → 𝔽)) = r := by
          rw [hacc_top, finrank_top, Module.finrank_fin_fun 𝔽]
        rw [finrank_bot] at hbot_dim; omega
      · have hdim1 : Module.finrank 𝔽 ↥(Finset.sup (univ : Finset (Fin acc.length))
            (fun ν => matRowSpace (A (acc.get ν)))) < r := by
          have h1 : Finset.sup (univ : Finset (Fin acc.length)) (fun ν => matRowSpace (A (acc.get ν))) =
              matRowSpace (A (acc.get ⟨0, by omega⟩)) := by
            have hu : (univ : Finset (Fin acc.length)) = {⟨0, by omega⟩} := by
              ext x; simp [Fin.ext_iff]; have := x.isLt; omega
            rw [hu, Finset.sup_singleton]
          rw [h1]; exact hrank_lt _
        rw [hacc_top, finrank_top, Module.finrank_fin_fun 𝔽] at hdim1; omega
    refine ⟨acc.length, fun ν => acc.get ν, ?_,
      ⟨⟨hlen_ge2, hlen_le⟩, Or.inr ⟨fun ν => hrank_lt _, hinc, hacc_top⟩⟩⟩
    exact List.nodup_iff_injective_get.mp hnodup

/-- Left/right invertible matrix multiplication preserves `IsValidRetained`. -/
private lemma isValidRetained_mul_gl {r s : ℕ}
    {A : Fin s → Matrix (Fin r) (Fin r) 𝔽} (hvalid : IsValidRetained A)
    (B_left : Fin s → Matrix.GeneralLinearGroup (Fin r) 𝔽)
    (B_right : Matrix.GeneralLinearGroup (Fin r) 𝔽) :
    IsValidRetained (fun ν => (B_left ν).1 * A ν * B_right.1) := by
  have hrow_eq : ∀ ν : Fin s,
      matRowSpace ((B_left ν).1 * A ν * B_right.1) =
        (matRowSpace (A ν)).map (Matrix.vecMulLinear B_right.1) := by
    -- Wait: let's prove `(matRowSpace ((B_left ν).1 * A ν)) = matRowSpace (A ν)` and
    -- `matRowSpace (M * B_right.1) = (matRowSpace M).map (fun v j => ∑ i, v i * B_right.1 i j)`!
    intro ν
    have hleft : matRowSpace ((B_left ν).1 * A ν) = matRowSpace (A ν) := by
      apply le_antisymm
      · unfold matRowSpace; rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hrow : ((B_left ν).1 * A ν) i =
            ∑ l : Fin r, (B_left ν).1 i l • (fun j : Fin r => A ν l j) := by
          funext j; simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change ((B_left ν).1 * A ν) i ∈ _
        rw [hrow]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · unfold matRowSpace; rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hmul : ((B_left ν)⁻¹).1 * ((B_left ν).1 * A ν) = A ν := by
          rw [← Matrix.mul_assoc, show ((B_left ν)⁻¹).1 * (B_left ν).1 = 1 from
            congr_arg Units.val (inv_mul_cancel (B_left ν)), Matrix.one_mul]
        have hrow : A ν i =
            ∑ l : Fin r, ((B_left ν)⁻¹).1 i l • (fun j : Fin r => ((B_left ν).1 * A ν) l j) := by
          funext j; conv_lhs => rw [← hmul]
          simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change A ν i ∈ _
        rw [hrow]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    rw [← hleft]
    unfold matRowSpace
    rw [Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨fun k => ((B_left ν).1 * A ν) i k, ⟨i, rfl⟩, ?_⟩
      funext j; simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      funext j; simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  -- `Matrix.vecMulLinear B_right.1` is a linear equivalence!
  let eqvR : (Fin r → 𝔽) ≃ₗ[𝔽] (Fin r → 𝔽) :=
    LinearEquiv.ofLinearMap (Matrix.vecMulLinear B_right.1) (Matrix.vecMulLinear (B_right⁻¹).1)
      (by
        apply LinearMap.ext; intro v; funext j
        change ∑ i : Fin r, (∑ l : Fin r, v l * (B_right⁻¹).1 l i) * B_right.1 i j = v j
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        have hmul : (B_right⁻¹).1 * B_right.1 = 1 := congr_arg Units.val (inv_mul_cancel B_right)
        have h1 : ∀ l : Fin r, ∑ i : Fin r, v l * (B_right⁻¹).1 l i * B_right.1 i j =
            v l * (((B_right⁻¹).1 * B_right.1) l j) := by
          intro l; rw [Matrix.mul_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        simp_rw [h1, hmul, Matrix.one_apply]; simp)
      (by
        apply LinearMap.ext; intro v; funext j
        change ∑ i : Fin r, (∑ l : Fin r, v l * B_right.1 l i) * (B_right⁻¹).1 i j = v j
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        have hmul : B_right.1 * (B_right⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel B_right)
        have h1 : ∀ l : Fin r, ∑ i : Fin r, v l * B_right.1 l i * (B_right⁻¹).1 i j =
            v l * ((B_right.1 * (B_right⁻¹).1) l j) := by
          intro l; rw [Matrix.mul_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        simp_rw [h1, hmul, Matrix.one_apply]; simp)
  have hmap_sup : ∀ (I : Finset (Fin s)),
      Finset.sup I (fun ν => matRowSpace ((B_left ν).1 * A ν * B_right.1)) =
        (Finset.sup I (fun ν => matRowSpace (A ν))).map eqvR.toLinearMap := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | insert ν I _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Submodule.map_sup, ← ih, hrow_eq ν]; rfl
  rcases hvalid with ⟨hs, hcase1 | hcase2⟩
  · rcases hcase1 with ⟨h0, h1, hunit, hne⟩
    refine ⟨hs, Or.inl ⟨h0, h1, ?_, ?_⟩⟩
    · rw [Matrix.det_mul, Matrix.det_mul]
      exact (((Matrix.isUnit_iff_isUnit_det _).mp (B_left ⟨0, h0⟩).isUnit).mul hunit).mul
        ((Matrix.isUnit_iff_isUnit_det _).mp B_right.isUnit)
    · intro h0m
      apply hne
      have h1m := congr_arg (fun M => ((B_left ⟨1, h1⟩)⁻¹).1 * M * (B_right⁻¹).1) h0m
      simp only [Matrix.mul_zero, Matrix.zero_mul] at h1m
      have hl : ((B_left ⟨1, h1⟩)⁻¹).1 * (B_left ⟨1, h1⟩).1 = 1 :=
        congr_arg Units.val (inv_mul_cancel (B_left ⟨1, h1⟩))
      have hr' : B_right.1 * (B_right⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel B_right)
      calc A ⟨1, h1⟩
          = 1 * A ⟨1, h1⟩ * 1 := by simp
        _ = ((B_left ⟨1, h1⟩)⁻¹).1 * (B_left ⟨1, h1⟩).1 * A ⟨1, h1⟩ * (B_right.1 * (B_right⁻¹).1) := by
            rw [hl, hr']
        _ = ((B_left ⟨1, h1⟩)⁻¹).1 * ((B_left ⟨1, h1⟩).1 * A ⟨1, h1⟩ * B_right.1) * (B_right⁻¹).1 := by
            simp only [Matrix.mul_assoc]
        _ = 0 := h1m
  · rcases hcase2 with ⟨hrank, hinc, htop⟩
    refine ⟨hs, Or.inr ⟨?_, ?_, ?_⟩⟩
    · intro ν
      rw [hrow_eq ν]
      have heq : Module.finrank 𝔽 ↥((matRowSpace (A ν)).map eqvR.toLinearMap) =
          Module.finrank 𝔽 (matRowSpace (A ν)) :=
        (eqvR.submoduleMap (matRowSpace (A ν))).finrank_eq.symm
      change Module.finrank 𝔽 ↥((matRowSpace (A ν)).map eqvR.toLinearMap) < r
      rw [heq]; exact hrank ν
    · intro a
      rw [hmap_sup, hmap_sup]
      have h1 := (eqvR.submoduleMap (Finset.sup (univ.filter fun ν : Fin s => ν.val < a.val)
        (fun ν => matRowSpace (A ν)))).finrank_eq.symm
      have h2 := (eqvR.submoduleMap (Finset.sup (univ.filter fun ν : Fin s => ν.val ≤ a.val)
        (fun ν => matRowSpace (A ν)))).finrank_eq.symm
      rw [h1, h2]; exact hinc a
    · rw [hmap_sup, htop, Submodule.map_top, LinearEquiv.range]

set_option maxHeartbeats 1200000 in
/-- Total-overlap single-`S` bound (`S ≤ V = ℱ.sup id`, `S ∉ ℱ`):
`Pr[IsHit S ∧ ∀ T ∈ ℱ, IsHit T] ≤ (C₃ m^a)^r * |GL_r|^{r+1} * 2 |D| exp(-8 δ₁^2 m / |D|^2) * u₀^{|ℱ|}`. -/
private lemma total_overlap_single_S {b k m r : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    (p : ℝ) (hp0 : 0 ≤ p) {z δ H η₁ δ₁ c₁ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U (r + 1) z) -
      ((r + 1 : ℕ) : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z)
    (hH_ent : discEntropy (Fintype.card 𝔽) (minorityTilt U (r + 1) z) = H)
    (hδ_sep : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ < tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z))
    (hη₁ : 0 < η₁) (hδ₁ : 0 < δ₁) (hδ_lt : δ < δ₁)
    (hret_margin : ∀ (s : ℕ) (A : Fin s → Matrix (Fin r) (Fin r) 𝔽),
      IsValidRetained A →
      H + η₁ ≤ discEntropy (Fintype.card 𝔽) (retainedSumDist U (minorityTilt U (r + 1) z) A))
    (huc : ∀ P : QuotD U (r + 1) → ℝ, IsProbDist P → tvDist P (minorityTilt U (r + 1) z) ≤ 2 * δ₁ →
      |discEntropy (Fintype.card 𝔽) P - H| ≤ η₁ / 2)
    (hc₁ : 0 < c₁)
    (hW'_lower : c₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
        (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) r) ≤
      (typicalWitnessCount U m p r (minorityTilt U (r + 1) z) δ : ℝ))
    {ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))}
    (hℱ_dim : ∀ T ∈ ℱ, Module.finrank 𝔽 T = r)
    (hℱ_dir : IsDirectSubfamily r ℱ)
    {S : Submodule 𝔽 (Fin k → 𝔽)} (hS_dim : Module.finrank 𝔽 S = r)
    (hS_le : S ≤ ℱ.sup id) (hS_not : S ∉ ℱ) :
    let Q := minorityTilt U (r + 1) z
    let u₀ := hitProbU0 U m p r Q δ
    let a := parityExp (Fintype.card 𝔽) r
    let C₃ := max 1 (c₁⁻¹)
    (∑ G : RandLinMap U k m,
      if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T then unifRandLinMap U k m G else 0) ≤
      (C₃ * (m : ℝ) ^ a) ^ r *
        ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (r + 1)) *
        (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
          Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) *
        u₀ ^ ℱ.card := by
  intro Q u₀ a C₃
  have hQ : IsProbDist Q := minorityTilt_isProbDist U (r + 1) hz0
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hW'_pos : (0 : ℝ) < typicalWitnessCount U m p r Q δ :=
    lt_of_lt_of_le (by positivity) hW'_lower
  let l := ℱ.card
  let e : Fin l ≃ {T : Submodule 𝔽 (Fin k → 𝔽) // T ∈ ℱ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe ℱ)).symm
  let B_T : ∀ i : Fin l, Basis (Fin r) 𝔽 (e i).1 := fun i => by
    haveI : Module.Free 𝔽 (e i).1 := Module.Free.of_divisionRing 𝔽 (e i).1
    exact Module.finBasisOfFinrankEq 𝔽 (e i).1 (hℱ_dim (e i).1 (e i).2)
  haveI : Module.Free 𝔽 S := Module.Free.of_divisionRing 𝔽 S
  let B_S : Basis (Fin r) 𝔽 S := Module.finBasisOfFinrankEq 𝔽 S hS_dim
  -- Concatenated basis `v_V : Fin (l * r) → (Fin k → 𝔽)` of `V = ℱ.sup id`
  let v_V : Fin (l * r) → (Fin k → 𝔽) := fun idx =>
    let ij := finProdFinEquiv.symm idx
    (B_T ij.1 ij.2 : Fin k → 𝔽)
  have hspan_eq : Submodule.span 𝔽 (Set.range v_V) = ℱ.sup id := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
      exact (Finset.le_sup (f := id) (e (finProdFinEquiv.symm idx).1).2) (B_T _ _).2
    · rw [Finset.sup_le_iff]; intro T hT x hx
      let i := e.symm ⟨T, hT⟩
      have hi : (e i).1 = T := congr_arg Subtype.val (e.apply_symm_apply ⟨T, hT⟩)
      have hx_eq : x = ∑ j : Fin r, (B_T i).repr ⟨x, hi.symm ▸ hx⟩ j • (B_T i j : Fin k → 𝔽) := by
        have hsr := congr_arg Subtype.val ((B_T i).sum_repr ⟨x, hi.symm ▸ hx⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hsr
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨finProdFinEquiv (i, j), by dsimp only [v_V]; rw [Equiv.symm_apply_apply]⟩)
  have hvV_li : LinearIndependent 𝔽 v_V := by
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by
      change Fintype.card (Fin (l * r)) = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range v_V))
      rw [hspan_eq, hℱ_dir, Fintype.card_fin, mul_comm])
  let v_V_sub : Fin (l * r) → ↥(ℱ.sup id) := fun idx =>
    ⟨v_V idx, by rw [← hspan_eq]; exact Submodule.subset_span ⟨idx, rfl⟩⟩
  have hvV_sub_li : LinearIndependent 𝔽 v_V_sub := hvV_li.of_comp (ℱ.sup id).subtype
  haveI : Module.Free 𝔽 ↥(ℱ.sup id) := Module.Free.of_divisionRing 𝔽 ↥(ℱ.sup id)
  have hl_pos : 0 < l := by
    by_contra h0
    have hℱ0 : ℱ = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hℱ0, Finset.sup_empty] at hS_le
    have hle := Submodule.finrank_mono hS_le
    rw [finrank_bot, hS_dim] at hle; omega
  haveI : Nonempty (Fin (l * r)) := ⟨⟨0, Nat.mul_pos hl_pos (by omega)⟩⟩
  let bV : Basis (Fin (l * r)) 𝔽 ↥(ℱ.sup id) :=
    basisOfLinearIndependentOfCardEqFinrank hvV_sub_li (by rw [Fintype.card_fin, hℱ_dir, mul_comm])
  -- Express each `B_S j ∈ S ≤ V` in the basis `bV`, yielding matrices `A_i : Matrix (Fin r) (Fin r) 𝔽`
  let A_all : Fin l → Matrix (Fin r) (Fin r) 𝔽 := fun i k_idx j =>
    bV.repr ⟨(B_S j : Fin k → 𝔽), hS_le (B_S j).2⟩ (finProdFinEquiv (i, k_idx))
  have hBS_decomp : ∀ j : Fin r,
      (B_S j : Fin k → 𝔽) = ∑ i : Fin l, ∑ k_idx : Fin r, A_all i k_idx j • (B_T i k_idx : Fin k → 𝔽) := by
    intro j
    have h1 := congr_arg Subtype.val (bV.sum_repr ⟨(B_S j : Fin k → 𝔽), hS_le (B_S j).2⟩).symm
    rw [Submodule.coe_sum] at h1
    simp_rw [SetLike.val_smul] at h1
    have h2 := Equiv.sum_comp finProdFinEquiv
      (fun idx => (bV.repr ⟨(B_S j : Fin k → 𝔽), hS_le (B_S j).2⟩ idx • (bV idx : Fin k → 𝔽)))
    rw [Fintype.sum_prod_type] at h2
    rw [h1, ← h2]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k_idx _
    dsimp only [A_all]
    have hbv : (bV (finProdFinEquiv (i, k_idx)) : Fin k → 𝔽) = (B_T i k_idx : Fin k → 𝔽) := by
      dsimp only [bV]
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      dsimp only [v_V_sub, v_V]
      rw [Equiv.symm_apply_apply]
    rw [hbv]
  -- Check `⨆ i, matRowSpace (A_all i) = ⊤` (since `B_S` is linearly independent!)
  have hA_span : Finset.sup univ (fun i : Fin l => matRowSpace (A_all i)) = ⊤ := by
    rw [eq_top_iff]
    by_contra hnot
    have hlt : Module.finrank 𝔽 ↥(Finset.sup univ (fun i : Fin l => matRowSpace (A_all i))) < r := by
      have hne : Finset.sup univ (fun i : Fin l => matRowSpace (A_all i)) ≠ ⊤ :=
        fun h => hnot (by rw [h])
      have hle := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      rwa [finrank_top, Module.finrank_fin_fun 𝔽] at hle
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Finset.sup univ (fun i : Fin l => matRowSpace (A_all i)))
    have hW'_pos : 0 < Module.finrank 𝔽 W' := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (Finset.sup univ (fun i : Fin l => matRowSpace (A_all i))) W'
      rw [hW'.sup_eq_top, hW'.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun 𝔽] at h1
      omega
    obtain ⟨w', hw'_ne⟩ : ∃ w' : W', w' ≠ 0 := by
      by_contra h; push Not at h
      have : W' = ⊥ := by ext x; exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ W'.zero_mem⟩
      rw [this, finrank_bot] at hW'_pos; omega
    -- Construct a nonzero linear functional `φ : (Fin r → 𝔽) →ₗ[𝔽] 𝔽` vanishing on `sup`
    let projW' : (Fin r → 𝔽) →ₗ[𝔽] W' :=
      Submodule.linearProjOfIsCompl W' (Finset.sup univ (fun i : Fin l => matRowSpace (A_all i))) hW'.symm
    let bW' : Basis (Fin (Module.finrank 𝔽 W')) 𝔽 W' := Module.finBasis 𝔽 W'
    let φ : (Fin r → 𝔽) →ₗ[𝔽] 𝔽 :=
      (LinearMap.proj (⟨0, hW'_pos⟩ : Fin (Module.finrank 𝔽 W'))).comp (bW'.equivFun.toLinearMap.comp projW')
    let c : Fin r → 𝔽 := fun j => φ (Pi.single j 1)
    have hc_nz : c ≠ 0 := by
      intro hc0
      have hφ0 : φ = 0 := by
        apply LinearMap.ext; intro v
        have hv : v = ∑ j : Fin r, v j • Pi.single j (1 : 𝔽) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]; apply Finset.sum_eq_zero; intro j _
        rw [map_smul, show φ (Pi.single j 1) = c j from rfl, hc0]; simp
      have h1 := congr_arg (fun f : (Fin r → 𝔽) →ₗ[𝔽] 𝔽 => f (bW' ⟨0, hW'_pos⟩ : Fin r → 𝔽)) hφ0
      simp only [LinearMap.zero_apply, φ, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearEquiv.coe_coe, projW'] at h1
      have hp : Submodule.linearProjOfIsCompl W' _ hW'.symm (bW' ⟨0, hW'_pos⟩ : Fin r → 𝔽) = bW' ⟨0, hW'_pos⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hW'.symm (bW' ⟨0, hW'_pos⟩)
      rw [hp] at h1
      simp [Basis.equivFun_self] at h1
    have hsum_0 : ∑ j : Fin r, c j • (B_S j : Fin k → 𝔽) = 0 := by
      simp_rw [hBS_decomp, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro k_idx _
      simp_rw [smul_smul, ← Finset.sum_smul]
      have hrow_mem : (fun j : Fin r => A_all i k_idx j) ∈
          Finset.sup univ (fun i : Fin l => matRowSpace (A_all i)) :=
        (Finset.le_sup (f := fun i => matRowSpace (A_all i)) (mem_univ i)) (Submodule.subset_span ⟨k_idx, rfl⟩)
      have hφ_row : φ (fun j => A_all i k_idx j) = 0 := by
        have hp0 : projW' (fun j => A_all i k_idx j) = 0 :=
          Submodule.linearProjOfIsCompl_apply_right hW'.symm ⟨_, hrow_mem⟩
        change bW'.equivFun (projW' (fun j => A_all i k_idx j)) ⟨0, hW'_pos⟩ = 0
        rw [hp0]; simp
      have hcoeff : ∑ j : Fin r, c j * A_all i k_idx j = φ (fun j => A_all i k_idx j) := by
        have hv : (fun j : Fin r => A_all i k_idx j) = ∑ j : Fin r, A_all i k_idx j • Pi.single j (1 : 𝔽) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv, map_sum]
        simp only [map_smul, smul_eq_mul, c]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hcoeff, hφ_row, zero_smul]
    have h0 : ∑ j : Fin r, c j • B_S j = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum, SetLike.val_smul] using hsum_0
    exact hc_nz (funext fun j => Fintype.linearIndependent_iff.mp B_S.linearIndependent c h0 j)
  -- Check at least two `A_all i` are nonzero (since `S ∉ ℱ`)
  have htwo_nz : ∃ i₁ i₂ : Fin l, i₁ ≠ i₂ ∧ A_all i₁ ≠ 0 ∧ A_all i₂ ≠ 0 := by
    -- First, some `i₁` has `A_all i₁ ≠ 0` (since `hA_span = ⊤` and `r ≥ 2`)
    have hex1 : ∃ i₁ : Fin l, A_all i₁ ≠ 0 := by
      by_contra h; push Not at h
      have hbot : Finset.sup univ (fun i : Fin l => matRowSpace (A_all i)) = ⊥ := by
        rw [Finset.sup_eq_bot_iff]; intro i _
        rw [h i]; unfold matRowSpace; rw [Submodule.span_eq_bot]
        rintro _ ⟨j, rfl⟩; rfl
      rw [hbot] at hA_span
      have : Module.finrank 𝔽 (⊥ : Submodule 𝔽 (Fin r → 𝔽)) = r := by
        rw [hA_span, finrank_top, Module.finrank_fin_fun 𝔽]
      rw [finrank_bot] at this; omega
    rcases hex1 with ⟨i₁, hi₁⟩
    by_contra hno2; push Not at hno2
    have hall0 : ∀ i : Fin l, i ≠ i₁ → A_all i = 0 := fun i hi => hno2 i₁ i hi.symm hi₁
    -- Then every `B_S j` lies in `(e i₁).1`, so `S ≤ (e i₁).1`, hence `S = (e i₁).1 ∈ ℱ`, contradiction!
    have hS_le_i1 : S ≤ (e i₁).1 := by
      intro x hx
      have hx_eq : x = ∑ j : Fin r, B_S.repr ⟨x, hx⟩ j • (B_S j : Fin k → 𝔽) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val (B_S.sum_repr ⟨x, hx⟩).symm
      rw [hx_eq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [hBS_decomp j, Finset.sum_eq_single i₁]
      · exact Submodule.sum_mem _ fun k_idx _ => Submodule.smul_mem _ _ (B_T i₁ k_idx).2
      · intro i _ hi; simp [hall0 i hi]
      · intro h; exact absurd (mem_univ i₁) h
    have hS_eq : S = (e i₁).1 :=
      Submodule.eq_of_le_of_finrank_eq hS_le_i1 (hS_dim.trans (hℱ_dim _ (e i₁).2).symm)
    exact hS_not (hS_eq ▸ (e i₁).2)
  -- Extract a valid retained subset `idx : Fin s → Fin l` (`2 ≤ s ≤ r`)
  obtain ⟨s, idx, hidx_inj, hvalid⟩ := exists_valid_retained_subset hr A_all hA_span htwo_nz
  have hs_le : s ≤ r := hvalid.1.2
  -- Express `Pr[IsHit S ∧ ∀ T ∈ ℱ, IsHit T]` in terms of independent matrices `(M_0, ..., M_{l-1}) ∈ (Fin m → D)^l`!
  let hitD : (Fin m → QuotD U (r + 1)) → Prop := fun M =>
    ∃ B : Matrix.GeneralLinearGroup (Fin r) 𝔽,
      IsTypicalWitness U m p r Q δ (fun row => glRightActD U B (M row))
  -- Apply `unif_eval_linIndep` to `v_V`!
  let Φ_tot : (Fin (l * r) → Fin m → U) → Prop := fun Y =>
    let M : Fin l → Fin m → QuotD U (r + 1) :=
      fun i row => (quotDEquiv U r).symm (fun k_idx => Y (finProdFinEquiv (i, k_idx)) row)
    hitD (fun row => ∑ i : Fin l, matRightActD U (A_all i) (M i row)) ∧ ∀ i : Fin l, hitD (M i)
  have hiff_tot : ∀ G : RandLinMap U k m,
      (IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T) ↔ Φ_tot (fun p_idx => G (v_V p_idx)) := by
    intro G; dsimp only [Φ_tot]
    have hMS : basisImgD U G (fun j => (B_S j : Fin k → 𝔽)) =
        fun row => ∑ i : Fin l, matRightActD U (A_all i)
          ((quotDEquiv U r).symm (fun k_idx => G (v_V (finProdFinEquiv (i, k_idx))) row)) := by
      funext row; apply (quotDEquiv U r).injective; funext j
      simp only [basisImgD, LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply,
        matRightActD, LinearMap.comp_apply, LinearEquiv.coe_coe, matRightActU, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [hBS_decomp j, map_sum]
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl; intro i _
      rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
      apply Finset.sum_congr rfl; intro k_idx _
      dsimp only [v_V]; rw [Equiv.symm_apply_apply]
    constructor
    · rintro ⟨hS_hit, hℱ_hit⟩
      rw [isHit_iff_exists_gl U p Q δ G B_S, hMS] at hS_hit
      refine ⟨hS_hit, fun i => ?_⟩
      have hi := hℱ_hit (e i).1 (e i).2
      rw [isHit_iff_exists_gl U p Q δ G (B_T i)] at hi
      have hMi : (fun row => (quotDEquiv U r).symm fun k_idx => G (v_V (finProdFinEquiv (i, k_idx))) row) =
          basisImgD U G (fun j => (B_T i j : Fin k → 𝔽)) := by
        funext row; unfold basisImgD; congr 1; funext k_idx; dsimp only [v_V]; rw [Equiv.symm_apply_apply]
      rw [hMi]; exact hi
    · rintro ⟨hS_hit, hℱ_hit⟩
      refine ⟨(isHit_iff_exists_gl U p Q δ G B_S).mpr (by rw [hMS]; exact hS_hit), fun T hT => ?_⟩
      let i := e.symm ⟨T, hT⟩
      have hi : (e i).1 = T := congr_arg Subtype.val (e.apply_symm_apply ⟨T, hT⟩)
      rw [← hi, isHit_iff_exists_gl U p Q δ G (B_T i)]
      have hMi : (fun row => (quotDEquiv U r).symm fun k_idx => G (v_V (finProdFinEquiv (i, k_idx))) row) =
          basisImgD U G (fun j => (B_T i j : Fin k → 𝔽)) := by
        funext row; unfold basisImgD; congr 1; funext k_idx; dsimp only [v_V]; rw [Equiv.symm_apply_apply]
      have hhi := hℱ_hit i
      rw [hMi] at hhi; exact hhi
  have hsum_tot_eq : (∑ G : RandLinMap U k m,
        if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T then unifRandLinMap U k m G else 0) =
      ((univ.filter Φ_tot).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ (l * r)) := by
    refine (Finset.sum_congr rfl fun G _ => if_congr (hiff_tot G) rfl rfl).trans ?_
    convert unif_eval_linIndep U v_V hvV_li Φ_tot
  rw [hsum_tot_eq]
  -- Translate `(Fin (l * r) → Fin m → U)` via bijection to `Fin l → Fin m → QuotD U (r + 1)`!
  let eqvM : (Fin (l * r) → Fin m → U) ≃ (Fin l → Fin m → QuotD U (r + 1)) :=
    { toFun := fun Y i row => (quotDEquiv U r).symm (fun k_idx => Y (finProdFinEquiv (i, k_idx)) row)
      invFun := fun M p_idx row => quotDEquiv U r (M (finProdFinEquiv.symm p_idx).1 row) (finProdFinEquiv.symm p_idx).2
      left_inv := fun Y => by funext p_idx row; dsimp only; rw [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
      right_inv := fun M => by funext i row; apply (quotDEquiv U r).injective; funext k_idx; simp }
  have hcard_M : (univ.filter Φ_tot).card =
      (univ.filter fun M : Fin l → Fin m → QuotD U (r + 1) =>
        hitD (fun row => ∑ i : Fin l, matRightActD U (A_all i) (M i row)) ∧ ∀ i : Fin l, hitD (M i)).card := by
    refine Finset.card_nbij eqvM ?_ ?_ ?_
    · intro Y hY; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, eqvM, Φ_tot] at hY ⊢; exact hY
    · intro Y₁ _ Y₂ _ h; exact eqvM.injective h
    · intro M hM
      refine ⟨eqvM.symm M, ?_, eqvM.apply_symm_apply M⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Φ_tot] at hM ⊢
      have hEq : ∀ i row, (quotDEquiv U r).symm (fun k_idx => eqvM.symm M (finProdFinEquiv (i, k_idx)) row) = M i row :=
        fun i row => congr_fun (congr_fun (eqvM.apply_symm_apply M) i) row
      simp_rw [hEq]; exact hM
  rw [hcard_M]
  -- Single-factor hit count: `(univ.filter hitD).card = u₀ * |Fin m → U|^r`!
  have hhitD_card : ((univ.filter hitD).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ r) = u₀ := by
    have h1 := hit_prob_eq_u0 (m := m) hr U hd p hz0 hz1 hδ_sep hS_dim
    have hBS_li : LinearIndependent 𝔽 (fun j : Fin r => (B_S j : Fin k → 𝔽)) :=
      B_S.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    let eqv1 : (Fin r → Fin m → U) ≃ (Fin m → QuotD U (r + 1)) :=
      { toFun := fun Y row => (quotDEquiv U r).symm (fun j => Y j row)
        invFun := fun M j row => quotDEquiv U r (M row) j
        left_inv := fun Y => by funext j row; simp
        right_inv := fun M => by funext row; apply (quotDEquiv U r).injective; funext j; simp }
    have hiff1 : ∀ G : RandLinMap U k m,
        IsHit U p Q δ G S ↔ hitD (eqv1 (fun j => G (B_S j : Fin k → 𝔽))) :=
      fun G => isHit_iff_exists_gl U p Q δ G B_S
    have hceq : (univ.filter fun Y => hitD (eqv1 Y)).card = (univ.filter hitD).card := by
      refine Finset.card_nbij eqv1 ?_ ?_ ?_
      · intro Y hY; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hY ⊢; exact hY
      · intro Y₁ _ Y₂ _ h; exact eqv1.injective h
      · intro M hM
        refine ⟨eqv1.symm M, ?_, eqv1.apply_symm_apply M⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hM ⊢; simpa using hM
    dsimp only [u₀]
    rw [← hceq, ← h1]
    symm
    refine (Finset.sum_congr rfl fun G _ => if_congr (hiff1 G) rfl rfl).trans ?_
    convert unif_eval_linIndep U (fun j => (B_S j : Fin k → 𝔽)) hBS_li (fun Y => hitD (eqv1 Y))
  -- Split `Fin l` into retained `J_ret = univ.image idx` (size `s`) and discarded `J_disc = univ \ J_ret` (size `l - s`)
  let J_ret : Finset (Fin l) := univ.image idx
  let J_disc : Finset (Fin l) := univ \ J_ret
  have hJ_ret_card : J_ret.card = s := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  have hJ_disc_card : J_disc.card = l - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hJ_ret_card]
  have hs_le_l : s ≤ l := by
    have := hJ_ret_card ▸ Finset.card_le_univ J_ret; simpa using this
  -- Pointwise domination for any fixed discarded tuple `M_disc : J_disc → Fin m → D`!
  -- For any `X : Fin m → D` with `IsTypicalWitness U m p r Q δ X`,
  -- `1 ≤ (C₃ * m^a) * W'_m * ∏ row, Q (X row)`!
  have hdom_pt : ∀ X : Fin m → QuotD U (r + 1), IsTypicalWitness U m p r Q δ X →
      (1 : ℝ) ≤ C₃ * (m : ℝ) ^ a * (typicalWitnessCount U m p r Q δ : ℝ) * ∏ row : Fin m, Q (X row) := by
    intro X hX
    -- By `tilt_conversion_identity` and `totalMinorityCost_le_of_feasible`, `∏ row, Q (X row) ≥ q^{-m H}`!
    have hQm_ge : (Fintype.card 𝔽 : ℝ) ^ (-(m : ℝ) * H) ≤ ∏ row : Fin m, Q (X row) := by
      have hconv : (∏ row : Fin m, Q (X row)) =
          z ^ totalMinorityCost X / (P_poly U (r + 1) z) ^ m := by
        unfold Q minorityTilt totalMinorityCost
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hcost := totalMinorityCost_le_of_feasible (U := U) (m := m) (L := r) (p := p) hX.1.1
      have hcost_real : (totalMinorityCost X : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (b : ℝ) * p * (m : ℝ) := by
        have hfl : (Nat.floor (p * ((b * m : ℕ) : ℝ)) : ℝ) ≤ p * ((b * m : ℕ) : ℝ) :=
          Nat.floor_le (by positivity)
        have h1 : (totalMinorityCost X : ℝ) ≤
            ((r + 1 : ℕ) : ℝ) * (Nat.floor (p * ((b * m : ℕ) : ℝ)) : ℝ) := by exact_mod_cast hcost
        have h2 : ((r + 1 : ℕ) : ℝ) * (Nat.floor (p * ((b * m : ℕ) : ℝ)) : ℝ) ≤
            ((r + 1 : ℕ) : ℝ) * (p * ((b * m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hfl (by positivity)
        have h3 : ((r + 1 : ℕ) : ℝ) * (p * ((b * m : ℕ) : ℝ)) =
            ((r + 1 : ℕ) : ℝ) * (b : ℝ) * p * (m : ℝ) := by push_cast; ring
        linarith
      have hP_pos := P_poly_pos U (r + 1) hz0
      have hz_pow : z ^ (((r + 1 : ℕ) : ℝ) * (b : ℝ) * p * (m : ℝ)) ≤ z ^ (totalMinorityCost X : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hcost_real
      have hH_exp : (Fintype.card 𝔽 : ℝ) ^ (-(m : ℝ) * H) =
          z ^ (((r + 1 : ℕ) : ℝ) * (b : ℝ) * p * (m : ℝ)) / (P_poly U (r + 1) z) ^ m := by
        rw [hH]
        have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
        rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hz0, ← Real.rpow_natCast,
          Real.rpow_def_of_pos hP_pos, ← Real.exp_sub]
        congr 1; unfold logq; field_simp [hlogq_pos.ne']; ring
      rw [hH_exp, hconv]
      exact div_le_div_of_nonneg_right hz_pow (pow_pos hP_pos m).le
    have hC3_ge : c₁⁻¹ ≤ C₃ := le_max_right _ _
    have hma_pos : (0 : ℝ) < (m : ℝ) ^ a := Real.rpow_pos_of_pos hm_pos a
    calc (1 : ℝ)
        = (c₁⁻¹ * (m : ℝ) ^ a) * (c₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a)) *
            (Fintype.card 𝔽 : ℝ) ^ (-(m : ℝ) * H) := by
          have h1 : (m : ℝ) ^ a * (m : ℝ) ^ (-a) = 1 := by
            rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
          have h2 : (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (Fintype.card 𝔽 : ℝ) ^ (-(m : ℝ) * H) = 1 := by
            rw [← Real.rpow_add hq_pos, show (m : ℝ) * H + -(m : ℝ) * H = 0 by ring, Real.rpow_zero]
          calc (1 : ℝ) = (c₁⁻¹ * c₁) * ((m : ℝ) ^ a * (m : ℝ) ^ (-a)) *
                ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (Fintype.card 𝔽 : ℝ) ^ (-(m : ℝ) * H)) := by
                rw [inv_mul_cancel₀ hc₁.ne', h1, h2]; ring
            _ = _ := by ring
      _ ≤ (C₃ * (m : ℝ) ^ a) * (typicalWitnessCount U m p r Q δ : ℝ) * ∏ row : Fin m, Q (X row) := by
          gcongr
  -- Also `(typicalWitnessCount : ℝ) ≤ (univ.filter hitD).card` (since `hitD` is closed under `GL_r`!)
  -- In fact `(univ.filter hitD).card = |GL_r| / ((q-1)(r+1)!) * W'_m`, so `W'_m ≤ (univ.filter hitD).card`!
  have hW'_le_hitD : (typicalWitnessCount U m p r Q δ : ℝ) ≤ ((univ.filter hitD).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun X hX => by
      simp only [mem_filter, mem_univ, true_and] at hX ⊢
      refine ⟨1, ?_⟩
      have h1 : (fun row => glRightActD U 1 (X row)) = X := by
        funext row; apply (quotDEquiv U r).injective; funext j
        simp [glRightActD, glRightActU, matRightActU, Matrix.one_apply]
      rw [h1]; exact hX
  -- Bound the sum over retained `M_ret : Fin s → Fin m → D` for any fixed `z_shift : Fin m → D`!
  have hret_bd : ∀ z_shift : Fin m → QuotD U (r + 1),
      ((univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
        hitD (fun row => z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row)) ∧
        ∀ ν : Fin s, hitD (M_ret ν)).card : ℝ) ≤
      (C₃ * (m : ℝ) ^ a) ^ s *
        ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (s + 1)) *
        (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
          Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) *
        ((univ.filter hitD).card : ℝ) ^ s := by
    intro z_shift
    -- Union bound over `(B_0, B_ret) ∈ GL_r × (Fin s → GL_r)`!
    have hunion_B : ((univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
          hitD (fun row => z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row)) ∧
          ∀ ν : Fin s, hitD (M_ret ν)).card : ℝ) ≤
        ∑ B_0 : Matrix.GeneralLinearGroup (Fin r) 𝔽,
        ∑ B_ret : Fin s → Matrix.GeneralLinearGroup (Fin r) 𝔽,
          ((univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
            IsTypicalWitness U m p r Q δ
              (fun row => glRightActD U B_0 (z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row))) ∧
            ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (fun row => glRightActD U (B_ret ν) (M_ret ν row))).card : ℝ) := by
      rw [← Finset.sum_product', ← Nat.cast_sum]
      have hsub : (univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
            hitD (fun row => z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row)) ∧
            ∀ ν : Fin s, hitD (M_ret ν)) ⊆
          (univ : Finset (Matrix.GeneralLinearGroup (Fin r) 𝔽 × (Fin s → Matrix.GeneralLinearGroup (Fin r) 𝔽))).biUnion
            fun pB => univ.filter fun M_ret =>
              IsTypicalWitness U m p r Q δ
                (fun row => glRightActD U pB.1 (z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row))) ∧
              ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (fun row => glRightActD U (pB.2 ν) (M_ret ν row)) := by
        intro M_ret hM
        rcases (mem_filter.mp hM).2 with ⟨⟨B_0, hB0⟩, hret⟩
        choose B_ret hBret using hret
        exact Finset.mem_biUnion.mpr ⟨(B_0, B_ret), mem_univ _, mem_filter.mpr ⟨mem_univ _, hB0, hBret⟩⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    -- Bound each `(B_0, B_ret)` term by substituting `X_ν row = glRightActD U (B_ret ν) (M_ret ν row)`
    -- and applying `hdom_pt` + `shifted_hoeffding_bound`!
    have hterm_B : ∀ (B_0 : Matrix.GeneralLinearGroup (Fin r) 𝔽)
        (B_ret : Fin s → Matrix.GeneralLinearGroup (Fin r) 𝔽),
        ((univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
          IsTypicalWitness U m p r Q δ
            (fun row => glRightActD U B_0 (z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row))) ∧
          ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (fun row => glRightActD U (B_ret ν) (M_ret ν row))).card : ℝ) ≤
        (C₃ * (m : ℝ) ^ a) ^ s * ((univ.filter hitD).card : ℝ) ^ s *
          (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
            Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) := by
      intro B_0 B_ret
      let A_tilde : Fin s → Matrix (Fin r) (Fin r) 𝔽 := fun ν => ((B_ret ν)⁻¹).1 * A_all (idx ν) * B_0.1
      let z_tilde : Fin m → QuotD U (r + 1) := fun row => glRightActD U B_0 (z_shift row)
      -- Change variables `X_ν row = glRightActD U (B_ret ν) (M_ret ν row)`
      let chg : (Fin s → Fin m → QuotD U (r + 1)) ≃ (Fin s → Fin m → QuotD U (r + 1)) :=
        { toFun := fun M ν row => glRightActD U (B_ret ν) (M ν row)
          invFun := fun X ν row => glRightActD U (B_ret ν)⁻¹ (X ν row)
          left_inv := fun M => by
            funext ν row; apply (quotDEquiv U r).injective; funext j; apply Subtype.ext; funext coord
            simp only [glRightActD, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
            change (∑ i : Fin r, ((B_ret ν)⁻¹).1 i j • ∑ l : Fin r, (B_ret ν).1 l i • quotDEquiv U r (M ν row) l).1 coord =
              (quotDEquiv U r (M ν row) j).1 coord
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hmul : (B_ret ν).1 * ((B_ret ν)⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel (B_ret ν))
            have h1 : ∀ l : Fin r, ∑ i : Fin r, ((B_ret ν)⁻¹).1 i j * ((B_ret ν).1 l i * (quotDEquiv U r (M ν row) l).1 coord) =
                (((B_ret ν).1 * ((B_ret ν)⁻¹).1) l j) * (quotDEquiv U r (M ν row) l).1 coord := by
              intro l; rw [Matrix.mul_apply, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
            simp_rw [h1, hmul, Matrix.one_apply]; simp
          right_inv := fun X => by
            funext ν row; apply (quotDEquiv U r).injective; funext j; apply Subtype.ext; funext coord
            simp only [glRightActD, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
            change (∑ i : Fin r, (B_ret ν).1 i j • ∑ l : Fin r, ((B_ret ν)⁻¹).1 l i • quotDEquiv U r (X ν row) l).1 coord =
              (quotDEquiv U r (X ν row) j).1 coord
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hmul : ((B_ret ν)⁻¹).1 * (B_ret ν).1 = 1 := congr_arg Units.val (inv_mul_cancel (B_ret ν))
            have h1 : ∀ l : Fin r, ∑ i : Fin r, (B_ret ν).1 i j * (((B_ret ν)⁻¹).1 l i * (quotDEquiv U r (X ν row) l).1 coord) =
                ((((B_ret ν)⁻¹).1 * (B_ret ν).1) l j) * (quotDEquiv U r (X ν row) l).1 coord := by
              intro l; rw [Matrix.mul_apply, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
            simp_rw [h1, hmul, Matrix.one_apply]; simp }
      have hlin_eq : ∀ (X : Fin s → Fin m → QuotD U (r + 1)) (row : Fin m),
          glRightActD U B_0 (z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (chg.symm X ν row)) =
            z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row) := by
        intro X row
        rw [map_add, map_sum]; congr 1
        apply Finset.sum_congr rfl; intro ν _
        apply (quotDEquiv U r).injective; funext j; apply Subtype.ext; funext coord
        simp only [glRightActD, matRightActD, A_tilde, chg,
          Equiv.coe_fn_symm_mk, LinearEquiv.trans_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
        change (∑ i : Fin r, B_0.1 i j • ∑ l : Fin r, A_all (idx ν) l i •
            ∑ t : Fin r, ((B_ret ν)⁻¹).1 t l • quotDEquiv U r (X ν row) t).1 coord =
          (∑ t : Fin r, (((B_ret ν)⁻¹).1 * A_all (idx ν) * B_0.1) t j • quotDEquiv U r (X ν row) t).1 coord
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
        calc ∑ i : Fin r, ∑ l : Fin r, ∑ t : Fin r,
              B_0.1 i j * (A_all (idx ν) l i * (((B_ret ν)⁻¹).1 t l * (quotDEquiv U r (X ν row) t).1 coord))
            = ∑ l : Fin r, ∑ i : Fin r, ∑ t : Fin r,
              B_0.1 i j * (A_all (idx ν) l i * (((B_ret ν)⁻¹).1 t l * (quotDEquiv U r (X ν row) t).1 coord)) :=
              Finset.sum_comm
          _ = ∑ l : Fin r, ∑ t : Fin r, ∑ i : Fin r,
              B_0.1 i j * (A_all (idx ν) l i * (((B_ret ν)⁻¹).1 t l * (quotDEquiv U r (X ν row) t).1 coord)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t : Fin r, ∑ l : Fin r, ∑ i : Fin r,
              B_0.1 i j * (A_all (idx ν) l i * (((B_ret ν)⁻¹).1 t l * (quotDEquiv U r (X ν row) t).1 coord)) :=
              Finset.sum_comm
          _ = ∑ t : Fin r, ∑ i : Fin r, ∑ l : Fin r,
              ((B_ret ν)⁻¹).1 t l * A_all (idx ν) l i * B_0.1 i j * (quotDEquiv U r (X ν row) t).1 coord := by
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro l _; ring
      -- Bound cardinality by summing `∏ ν, (C₃ m^a * W'_m * ∏ row, Q (X ν row))`
      have hcard_chg : (univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
            IsTypicalWitness U m p r Q δ
              (fun row => glRightActD U B_0 (z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row))) ∧
            ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (fun row => glRightActD U (B_ret ν) (M_ret ν row))).card =
          (univ.filter fun X : Fin s → Fin m → QuotD U (r + 1) =>
            IsTypicalWitness U m p r Q δ (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)) ∧
            ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (X ν)).card := by
        refine Finset.card_nbij chg ?_ ?_ ?_
        · intro M hM
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hM ⊢
          refine ⟨?_, hM.2⟩
          have h1 : (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (chg M ν row)) =
              (fun row => glRightActD U B_0 (z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M ν row))) := by
            funext row; rw [← hlin_eq (chg M) row]; simp [chg.symm_apply_apply]
          rw [h1]; exact hM.1
        · intro M₁ _ M₂ _ h; exact chg.injective h
        · intro X hX
          refine ⟨chg.symm X, ?_, chg.apply_symm_apply X⟩
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hX ⊢
          refine ⟨?_, fun ν => ?_⟩
          · have h1 : (fun row => glRightActD U B_0 (z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (chg.symm X ν row))) =
                (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)) :=
              funext fun row => hlin_eq X row
            rw [h1]; exact hX.1
          · have h2 : (fun row => glRightActD U (B_ret ν) (chg.symm X ν row)) = X ν :=
              funext fun row => congr_fun (congr_fun (chg.apply_symm_apply X) ν) row
            rw [h2]; exact hX.2 ν
      rw [hcard_chg]
      -- Bound `1` on each `X` by `(C₃ m^a * W'_m)^s * ∏ row, ∏ ν, Q (X ν row)`
      let ν₀ := retainedSumDist U Q A_tilde
      have hν₀ : IsProbDist ν₀ := retainedSumDist_isProbDist U hQ A_tilde
      have hvalid_tilde : IsValidRetained A_tilde :=
        isValidRetained_mul_gl hvalid (fun ν => (B_ret ν)⁻¹) B_0
      have hν₀_ent : discEntropy (Fintype.card 𝔽) Q + η₁ ≤ discEntropy (Fintype.card 𝔽) ν₀ := by
        rw [hH_ent]; exact hret_margin s A_tilde hvalid_tilde
      have huc' : ∀ P : QuotD U (r + 1) → ℝ, IsProbDist P → tvDist P Q ≤ 2 * δ₁ →
          |discEntropy (Fintype.card 𝔽) P - discEntropy (Fintype.card 𝔽) Q| ≤ η₁ / 2 := by
        intro P hP htv; rw [hH_ent]; exact huc P hP htv
      have hhoeff := shifted_hoeffding_bound hq2 hm hQ hν₀ hη₁ hδ₁ hδ_lt hν₀_ent huc' z_tilde
      -- Relate `∑_{X : tvDist (empDist (z_tilde + ∑ A_tilde X)) Q ≤ δ} ∏ ν, ∏ row, Q (X ν row)`
      -- to `∑_{Y : tvDist (empDist (z_tilde + Y)) Q ≤ δ} ∏ row, ν₀ (Y row)`!
      have hsum_push : (∑ X : Fin s → Fin m → QuotD U (r + 1),
            if tvDist (empDist (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row))) Q ≤ δ
            then ∏ ν : Fin s, ∏ row : Fin m, Q (X ν row) else 0) =
          ∑ Y : Fin m → QuotD U (r + 1),
            if tvDist (empDist (fun row => z_tilde row + Y row)) Q ≤ δ
            then ∏ row : Fin m, ν₀ (Y row) else 0 := by
        -- Group by `Y row = ∑ ν, matRightActD U (A_tilde ν) (X ν row)`
        let mapY : (Fin s → Fin m → QuotD U (r + 1)) → (Fin m → QuotD U (r + 1)) :=
          fun X row => ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := mapY) (fun _ _ => mem_univ _)]
        apply Finset.sum_congr rfl; intro Y _
        have hcond_eq : ∀ X ∈ univ.filter (fun X => mapY X = Y),
            (if tvDist (empDist (fun row => z_tilde row + mapY X row)) Q ≤ δ
              then ∏ ν : Fin s, ∏ row : Fin m, Q (X ν row) else 0) =
            (if tvDist (empDist (fun row => z_tilde row + Y row)) Q ≤ δ
              then ∏ row : Fin m, ∏ ν : Fin s, Q (X ν row) else 0) := by
          intro X hX; rw [(mem_filter.mp hX).2, Finset.prod_comm]
        rw [Finset.sum_congr rfl hcond_eq]
        by_cases hY : tvDist (empDist (fun row => z_tilde row + Y row)) Q ≤ δ
        · simp only [if_pos hY]
          -- `∑_{X : mapY X = Y} ∏ row, ∏ ν, Q (X ν row) = ∏ row, ν₀ (Y row)`
          unfold ν₀ retainedSumDist pushforward
          have hrhs : (∏ row : Fin m, ∑ x ∈ univ.filter (fun x : Fin s → QuotD U (r + 1) =>
                (∑ ν : Fin s, matRightActD U (A_tilde ν) (x ν)) = Y row), ∏ ν : Fin s, Q (x ν)) =
              ∏ row : Fin m, ∑ x : Fin s → QuotD U (r + 1),
                if (∑ ν : Fin s, matRightActD U (A_tilde ν) (x ν)) = Y row
                  then ∏ ν : Fin s, Q (x ν) else 0 :=
            Finset.prod_congr rfl fun row _ => Finset.sum_filter _ _
          rw [hrhs, Fintype.prod_sum]
          have hlhs : (∑ X ∈ univ.filter (fun X => mapY X = Y), ∏ row : Fin m, ∏ ν : Fin s, Q (X ν row)) =
              ∑ X : Fin s → Fin m → QuotD U (r + 1),
                ∏ row : Fin m, if (∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)) = Y row
                  then ∏ ν : Fin s, Q (X ν row) else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro X _
            by_cases hX : mapY X = Y
            · rw [if_pos hX]
              apply Finset.prod_congr rfl; intro row _
              rw [if_pos (congr_fun hX row)]
            · rw [if_neg hX]
              have hex : ∃ row : Fin m, (∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)) ≠ Y row := by
                by_contra hall; push Not at hall; exact hX (funext hall)
              rcases hex with ⟨row₀, hrow₀⟩
              exact (Finset.prod_eq_zero (mem_univ row₀) (if_neg hrow₀)).symm
          rw [hlhs]
          refine Finset.sum_nbij (fun X row ν => X ν row) (fun _ _ => mem_univ _)
            (fun X₁ _ X₂ _ h => by funext ν row; exact congr_fun (congr_fun h row) ν)
            (fun f _ => ⟨fun ν row => f row ν, mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        · simp [if_neg hY]
      calc ((univ.filter fun X : Fin s → Fin m → QuotD U (r + 1) =>
              IsTypicalWitness U m p r Q δ (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)) ∧
              ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (X ν)).card : ℝ)
          = ∑ X ∈ univ.filter (fun X : Fin s → Fin m → QuotD U (r + 1) =>
              IsTypicalWitness U m p r Q δ (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)) ∧
              ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (X ν)), (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ X ∈ univ.filter (fun X : Fin s → Fin m → QuotD U (r + 1) =>
              IsTypicalWitness U m p r Q δ (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row)) ∧
              ∀ ν : Fin s, IsTypicalWitness U m p r Q δ (X ν)),
              (C₃ * (m : ℝ) ^ a * (typicalWitnessCount U m p r Q δ : ℝ)) ^ s *
                ∏ ν : Fin s, ∏ row : Fin m, Q (X ν row) := by
            apply Finset.sum_le_sum; intro X hX
            have hprod : (∏ _ν : Fin s, (1 : ℝ)) ≤
                ∏ ν : Fin s, (C₃ * (m : ℝ) ^ a * (typicalWitnessCount U m p r Q δ : ℝ) * ∏ row : Fin m, Q (X ν row)) := by
              gcongr with ν _
              exact hdom_pt (X ν) ((mem_filter.mp hX).2.2 ν)
            simp only [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin] at hprod
            simpa [mul_pow] using hprod
        _ ≤ (C₃ * (m : ℝ) ^ a * (typicalWitnessCount U m p r Q δ : ℝ)) ^ s *
            ∑ X : Fin s → Fin m → QuotD U (r + 1),
              if tvDist (empDist (fun row => z_tilde row + ∑ ν : Fin s, matRightActD U (A_tilde ν) (X ν row))) Q ≤ δ
              then ∏ ν : Fin s, ∏ row : Fin m, Q (X ν row) else 0 := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro X hX; exact mem_filter.mpr ⟨mem_univ X, (mem_filter.mp hX).2.1.2⟩
            · intro X _ _; exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hQ.1 _
        _ ≤ (C₃ * (m : ℝ) ^ a) ^ s * ((univ.filter hitD).card : ℝ) ^ s *
            (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
              Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) := by
            rw [hsum_push, mul_pow]
            have h1 : (C₃ * (m : ℝ) ^ a) ^ s * (typicalWitnessCount U m p r Q δ : ℝ) ^ s ≤
                (C₃ * (m : ℝ) ^ a) ^ s * ((univ.filter hitD).card : ℝ) ^ s := by gcongr
            exact mul_le_mul h1 hhoeff
              (Finset.sum_nonneg fun Y _ => ite_nonneg (Finset.prod_nonneg fun _ _ => hν₀.1 _) le_rfl)
              (mul_nonneg (pow_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_pos_of_pos hm_pos a).le) _)
                (pow_nonneg (Nat.cast_nonneg _) _))
    calc ((univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
            hitD (fun row => z_shift row + ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row)) ∧
            ∀ ν : Fin s, hitD (M_ret ν)).card : ℝ)
        ≤ ∑ _B_0 : Matrix.GeneralLinearGroup (Fin r) 𝔽,
          ∑ _B_ret : Fin s → Matrix.GeneralLinearGroup (Fin r) 𝔽,
            ((C₃ * (m : ℝ) ^ a) ^ s * ((univ.filter hitD).card : ℝ) ^ s *
              (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
                Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2)))) :=
          hunion_B.trans (Finset.sum_le_sum fun B_0 _ => Finset.sum_le_sum fun B_ret _ => hterm_B B_0 B_ret)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, pow_succ']
          ring
  -- Now sum `hret_bd` over all discarded tuples `M_disc : J_disc → {M // hitD M}` (of which there are `|hitD|^{l - s}`)!
  let splitJ : (Fin l → Fin m → QuotD U (r + 1)) ≃
      (Fin s → Fin m → QuotD U (r + 1)) × ({i : Fin l // i ∈ J_disc} → Fin m → QuotD U (r + 1)) :=
    { toFun := fun M => (fun ν => M (idx ν), fun i => M i.1)
      invFun := fun p i =>
        if h : i ∈ J_ret then p.1 (Classical.choose (mem_image.mp h))
        else p.2 ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩
      left_inv := fun M => by
        funext i
        by_cases h : i ∈ J_ret
        · simp only [dif_pos h]
          have hspec := (Classical.choose_spec (mem_image.mp h)).2
          rw [hspec]
        · simp [dif_neg h]
      right_inv := fun ⟨M_ret, M_disc⟩ => by
        ext ν row
        · have hmem : idx ν ∈ J_ret := mem_image.mpr ⟨ν, mem_univ ν, rfl⟩
          simp only [dif_pos hmem]
          have hspec := (Classical.choose_spec (mem_image.mp hmem)).2
          rw [hidx_inj hspec]
        · have hnot : ν.1 ∉ J_ret := (mem_sdiff.mp ν.2).2
          simp [dif_neg hnot] }
  have hsum_split : ∀ (M : Fin l → Fin m → QuotD U (r + 1)) (row : Fin m),
      (∑ i : Fin l, matRightActD U (A_all i) (M i row)) =
        (∑ i : {i : Fin l // i ∈ J_disc}, matRightActD U (A_all i.1) (M i.1 row)) +
        (∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M (idx ν) row)) := by
    intro M row
    have hunion : (univ : Finset (Fin l)) = J_disc ∪ J_ret := by
      ext i; simp [J_disc, J_ret]
    have hdisj : Disjoint J_disc J_ret := disjoint_sdiff_self_left
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · exact (Finset.sum_attach J_disc fun i => matRightActD U (A_all i) (M i row)).symm
    · rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
  have hcard_tot_le : ((univ.filter fun M : Fin l → Fin m → QuotD U (r + 1) =>
        hitD (fun row => ∑ i : Fin l, matRightActD U (A_all i) (M i row)) ∧ ∀ i : Fin l, hitD (M i)).card : ℝ) ≤
      (C₃ * (m : ℝ) ^ a) ^ s *
        ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (s + 1)) *
        (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
          Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) *
        ((univ.filter hitD).card : ℝ) ^ l := by
    have hcard_fib : (univ.filter fun M : Fin l → Fin m → QuotD U (r + 1) =>
          hitD (fun row => ∑ i : Fin l, matRightActD U (A_all i) (M i row)) ∧ ∀ i : Fin l, hitD (M i)).card =
        ∑ M_disc ∈ univ.filter (fun M_disc : {i : Fin l // i ∈ J_disc} → Fin m → QuotD U (r + 1) =>
            ∀ i, hitD (M_disc i)),
          (univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
            hitD (fun row => (∑ i : {i : Fin l // i ∈ J_disc}, matRightActD U (A_all i.1) (M_disc i row)) +
              ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row)) ∧
            ∀ ν : Fin s, hitD (M_ret ν)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun M : Fin l → Fin m → QuotD U (r + 1) => (splitJ M).2)
        (s := univ.filter fun M : Fin l → Fin m → QuotD U (r + 1) =>
          hitD (fun row => ∑ i : Fin l, matRightActD U (A_all i) (M i row)) ∧ ∀ i : Fin l, hitD (M i))
        (t := univ.filter fun M_disc : {i : Fin l // i ∈ J_disc} → Fin m → QuotD U (r + 1) =>
          ∀ i, hitD (M_disc i))
        (fun M hM => mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp hM).2.2 i.1⟩)
      rw [h1]
      apply Finset.sum_congr rfl; intro M_disc hMdisc
      refine Finset.card_nbij (fun M => (splitJ M).1) ?_ ?_ ?_
      · intro M hM
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hM ⊢
        refine ⟨?_, fun ν => hM.1.2 (idx ν)⟩
        convert hM.1.1 using 1
        funext row; rw [hsum_split M row, ← hM.2]; rfl
      · intro M₁ hM₁ M₂ hM₂ h
        apply splitJ.injective
        exact Prod.ext h ((mem_filter.mp hM₁).2.trans (mem_filter.mp hM₂).2.symm)
      · intro M_ret hMret
        refine ⟨splitJ.symm (M_ret, M_disc), ?_, by dsimp only; rw [splitJ.apply_symm_apply]⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hMret hMdisc ⊢
        have h1s : (splitJ (splitJ.symm (M_ret, M_disc))).1 = M_ret := by rw [splitJ.apply_symm_apply]
        have h2s : (splitJ (splitJ.symm (M_ret, M_disc))).2 = M_disc := by rw [splitJ.apply_symm_apply]
        refine ⟨⟨?_, ?_⟩, h2s⟩
        · convert hMret.1 using 1
          funext row; rw [hsum_split _ row]
          congr 1
          · apply Finset.sum_congr rfl; intro i _
            have hi := congr_fun h2s i; exact congr_arg (matRightActD U (A_all i.1)) (congr_fun hi row)
          · apply Finset.sum_congr rfl; intro ν _
            have hν := congr_fun h1s ν; exact congr_arg (matRightActD U (A_all (idx ν))) (congr_fun hν row)
        · intro i
          by_cases h : i ∈ J_ret
          · rcases mem_image.mp h with ⟨ν, _, rfl⟩
            have hν : splitJ.symm (M_ret, M_disc) (idx ν) = M_ret ν := congr_fun h1s ν
            rw [hν]; exact hMret.2 ν
          · have hi : splitJ.symm (M_ret, M_disc) i = M_disc ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩ :=
              congr_fun h2s ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩
            rw [hi]; exact hMdisc ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩
    rw [hcard_fib, Nat.cast_sum]
    have hdisc_card : (univ.filter fun M_disc : {i : Fin l // i ∈ J_disc} → Fin m → QuotD U (r + 1) =>
        ∀ i, hitD (M_disc i)).card = (univ.filter hitD).card ^ (l - s) := by
      have h1 : (univ.filter fun M_disc : {i : Fin l // i ∈ J_disc} → Fin m → QuotD U (r + 1) =>
          ∀ i, hitD (M_disc i)) = Fintype.piFinset (fun _ : {i : Fin l // i ∈ J_disc} => univ.filter hitD) := by
        ext f; simp [Fintype.mem_piFinset]
      rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJ_disc_card]
    calc ∑ M_disc ∈ univ.filter (fun M_disc : {i : Fin l // i ∈ J_disc} → Fin m → QuotD U (r + 1) =>
            ∀ i, hitD (M_disc i)),
            ((univ.filter fun M_ret : Fin s → Fin m → QuotD U (r + 1) =>
              hitD (fun row => (∑ i : {i : Fin l // i ∈ J_disc}, matRightActD U (A_all i.1) (M_disc i row)) +
                ∑ ν : Fin s, matRightActD U (A_all (idx ν)) (M_ret ν row)) ∧
              ∀ ν : Fin s, hitD (M_ret ν)).card : ℝ)
        ≤ ∑ _M_disc ∈ univ.filter (fun M_disc : {i : Fin l // i ∈ J_disc} → Fin m → QuotD U (r + 1) =>
            ∀ i, hitD (M_disc i)),
            ((C₃ * (m : ℝ) ^ a) ^ s *
              ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (s + 1)) *
              (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
                Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) *
              ((univ.filter hitD).card : ℝ) ^ s) :=
          Finset.sum_le_sum fun M_disc _ => hret_bd _
      _ = _ := by
          rw [Finset.sum_const, hdisc_card, nsmul_eq_mul, Nat.cast_pow]
          have hpow : ((univ.filter hitD).card : ℝ) ^ (l - s) * ((univ.filter hitD).card : ℝ) ^ s =
              ((univ.filter hitD).card : ℝ) ^ l := by
            rw [← pow_add, Nat.sub_add_cancel hs_le_l]
          rw [← hpow]; ring
  -- Divide by `|Fin m → U|^{l * r}` and bound `s ≤ r`!
  have hC3m_ge1 : 1 ≤ C₃ * (m : ℝ) ^ a := by
    have h1 : (1 : ℝ) ≤ C₃ := le_max_left _ _
    have ha_nn : 0 ≤ a := by dsimp only [a]; unfold parityExp; split_ifs <;> positivity
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hm) ha_nn
    nlinarith
  have hgl_ge1 : (1 : ℝ) ≤ Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨1⟩ : 0 < Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽))
  have hdenom_pos : (0 : ℝ) < (Fintype.card (Fin m → U) : ℝ) ^ (l * r) := by
    have : 0 < Fintype.card (Fin m → U) := Fintype.card_pos_iff.mpr ⟨0⟩
    positivity
  calc ((univ.filter fun M : Fin l → Fin m → QuotD U (r + 1) =>
          hitD (fun row => ∑ i : Fin l, matRightActD U (A_all i) (M i row)) ∧ ∀ i : Fin l, hitD (M i)).card : ℝ) /
        ((Fintype.card (Fin m → U) : ℝ) ^ (l * r))
      ≤ ((C₃ * (m : ℝ) ^ a) ^ s *
          ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (s + 1)) *
          (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
            Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) *
          ((univ.filter hitD).card : ℝ) ^ l) /
          ((Fintype.card (Fin m → U) : ℝ) ^ (l * r)) :=
        div_le_div_of_nonneg_right hcard_tot_le hdenom_pos.le
    _ = (C₃ * (m : ℝ) ^ a) ^ s *
          ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (s + 1)) *
          (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
            Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) *
          (((univ.filter hitD).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ r)) ^ l := by
        rw [div_pow, ← pow_mul, mul_comm r l]; ring
    _ ≤ (C₃ * (m : ℝ) ^ a) ^ r *
          ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (r + 1)) *
          (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
            Real.exp (-8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2))) *
          u₀ ^ l := by
        rw [hhitD_card]
        have hu0_nn : 0 ≤ u₀ := by unfold u₀ hitProbU0; positivity
        gcongr

/-! ### Proposition 3 (`prop:inter-bounds`): Full Assembly -/

set_option maxHeartbeats 1200000 in
/-- **Proposition 3 (`prop:inter-bounds`)**: Direct-Sum Matching and Conditional Intersection Bounds.
Assuming the strict projection gap and Proposition 1 (`prop_Wm`) for `(q, U, p, L)` (writing `r = L`),
there exists a sufficiently small fixed `δ > 0` and constants `η > 0`, `B = r^2 + 1` (independent
of `k` and `C`) such that:
1. For every `k ≥ r` and every `r`-subspace `S ≤ 𝔽^k`, `Pr[IsHit G S] = hitProbU0 U m p r Q δ = Θ(q^{m(H - d r)} m^{-a})`,
   and direct-sum matching holds: `Pr[∀ T ∈ ℱ, IsHit G T] = u₀^{|ℱ|}` for every direct subfamily `ℱ`.
2. For all sufficiently large `m` and all `r ≤ k ≤ K + C log_q m`, the conditional intersection
   bound (eq. (35)) holds for BOTH `ℐ` and `ℐ̃` with `ρ = exp(-η m)` and `β_sieve = q^{r^2 + 1}`. -/
theorem prop_inter_bounds {b r : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    {p z H : ℝ} (hp0 : 0 < p) (hz0 : 0 < z) (hz1 : z < 1)
    (hmean : (∑ v : QuotD U (r + 1), minorityTilt U (r + 1) z v * (minorityCost v : ℝ)) =
      ((r + 1 : ℕ) : ℝ) * (b : ℝ) * p)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U (r + 1) z) -
      ((r + 1 : ℕ) : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z)
    (hproj_gap : ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / (r : ℝ)) * H < projEntropy (minorityTilt U (r + 1) z) V) :
    let Q := minorityTilt U (r + 1) z
    ∃ (δ : ℝ), 0 < δ ∧
      -- `δ` is small enough for `prop_Wm` and stabilizer separation
      (∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
        2 * δ < tvDist (pushforward (glRightActD U A) Q) Q) ∧
      -- Part 1: exact `u₀` and direct-sum matching for all `m, k`
      (∀ (m k : ℕ) (S : Submodule 𝔽 (Fin k → 𝔽)), Module.finrank 𝔽 S = r →
        (∑ G : RandLinMap U k m, if IsHit U p Q δ G S then unifRandLinMap U k m G else 0) =
          hitProbU0 U m p r Q δ) ∧
      (∀ (m k : ℕ) (ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))),
        (∀ T ∈ ℱ, Module.finrank 𝔽 T = r) → IsDirectSubfamily r ℱ →
        (∑ G : RandLinMap U k m, if ∀ T ∈ ℱ, IsHit U p Q δ G T then unifRandLinMap U k m G else 0) =
          (hitProbU0 U m p r Q δ) ^ ℱ.card) ∧
      -- Witness scaling bounds at this `δ`
      (∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀,
        c₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) r) ≤
          (typicalWitnessCount U m p r Q δ : ℝ) ∧
        (typicalWitnessCount U m p r Q δ : ℝ) ≤ (witnessCount U m p r : ℝ) ∧
        (witnessCount U m p r : ℝ) ≤
          C₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) r) ∧
        (witnessCount U m p r : ℝ) - (typicalWitnessCount U m p r Q δ : ℝ) ≤
          ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
            (2 * (Fintype.card (QuotD U (r + 1)) : ℝ) *
              Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2)))) ∧
      -- Part 2: conditional intersection bounds for BOTH `ℐ` and `ℐ̃` with `β_sieve = q^{r^2 + 1}`
      (∃ η : ℝ, 0 < η ∧ ∀ C : ℝ, ∃ m₁ : ℕ, 1 ≤ m₁ ∧
        ∀ m ≥ m₁, ∀ k : ℕ, r ≤ k →
          (k : ℝ) ≤ (m : ℝ) * ((Module.finrank 𝔽 U : ℝ) - H / (r : ℝ)) +
            (parityExp (Fintype.card 𝔽) r / (r : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) +
            C * logq (Fintype.card 𝔽) (m : ℝ) →
          let ℳ := rSubspaces 𝔽 k r
          let u₀ := hitProbU0 U m p r Q δ
          let β_sieve : ℝ := (Fintype.card 𝔽 : ℝ) ^ (r ^ 2 + 1)
          (∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ → ℱ.Nonempty →
            (∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
              ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
                then unifRandLinMap U k m G else 0) ≤
              Real.exp (-η * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card) ∧
          (∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ → ℱ.Nonempty →
            (∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
              ∑ ω : BernSpace ℳ, if bernHit ℳ S ω ∧ ∀ T ∈ ℱ, bernHit ℳ T ω
                then bernProb ℳ u₀ ω else 0) ≤
              Real.exp (-η * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card)) := by
  intro Q
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hq_gt1 : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast (show 1 < Fintype.card 𝔽 by omega)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hQ : IsProbDist Q := minorityTilt_isProbDist U (r + 1) hz0
  -- Exact entropy of `Q`: `discEntropy q Q = H`
  have hH_ent : discEntropy (Fintype.card 𝔽) Q = H := by
    rw [hH]
    unfold discEntropy Q minorityTilt
    have hP_pos := P_poly_pos U (r + 1) hz0
    have hterm : ∀ v : QuotD U (r + 1),
        (z ^ minorityCost v / P_poly U (r + 1) z) *
          logq (Fintype.card 𝔽) (z ^ minorityCost v / P_poly U (r + 1) z) =
        (z ^ minorityCost v / P_poly U (r + 1) z) * ((minorityCost v : ℝ) * logq (Fintype.card 𝔽) z) -
        (z ^ minorityCost v / P_poly U (r + 1) z) * logq (Fintype.card 𝔽) (P_poly U (r + 1) z) := by
      intro v
      have hz_pow : 0 < z ^ minorityCost v := pow_pos hz0 _
      unfold logq
      rw [Real.log_div hz_pow.ne' hP_pos.ne', Real.log_pow, sub_div, mul_sub]
      congr 1; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum1 : ∑ v : QuotD U (r + 1), z ^ minorityCost v / P_poly U (r + 1) z = 1 := hQ.2
    have hsum2 : ∑ v : QuotD U (r + 1), (z ^ minorityCost v / P_poly U (r + 1) z) * (minorityCost v : ℝ) =
        ((r + 1 : ℕ) : ℝ) * (b : ℝ) * p := hmean
    rw [hsum1, one_mul]
    have hsum3 : ∑ v : QuotD U (r + 1), (z ^ minorityCost v / P_poly U (r + 1) z) *
          ((minorityCost v : ℝ) * logq (Fintype.card 𝔽) z) =
        (((r + 1 : ℕ) : ℝ) * (b : ℝ) * p) * logq (Fintype.card 𝔽) z := by
      rw [← hsum2, Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _; ring
    rw [hsum3]; ring
  -- Strict bound `H < d * r` (since `Q` is non-uniform on `D` of size `q^{d r}`)
  have hH_lt_dr : H < (Module.finrank 𝔽 U : ℝ) * (r : ℝ) := by
    have hcardD : Fintype.card (QuotD U (r + 1)) = (Fintype.card 𝔽) ^ (Module.finrank 𝔽 U * r) := by
      rw [Fintype.card_congr (quotDEquiv U r).toEquiv, Fintype.card_fun, Fintype.card_fin,
        Module.card_eq_pow_finrank (K := 𝔽) (V := U), ← pow_mul]
    have hne_unif : Q ≠ fun _ => 1 / (Fintype.card (QuotD U (r + 1)) : ℝ) := by
      intro heq
      -- Since `0 < finrank U` and `r ≥ 2`, there exists `v ≠ 0` in `D`, so `Q v < Q 0`!
      have hex_v : ∃ v : QuotD U (r + 1), v ≠ 0 := by
        have hex_u : ∃ u : U, u ≠ 0 := by
          by_contra h; push Not at h
          have : U = ⊥ := by ext x; exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
          rw [this, finrank_bot] at hd; omega
        rcases hex_u with ⟨u, hu⟩
        refine ⟨(quotDEquiv U r).symm (fun _ => u), fun h0 => ?_⟩
        have h1 := congr_arg (quotDEquiv U r) h0
        rw [LinearEquiv.apply_symm_apply, map_zero] at h1
        exact hu (congr_fun h1 ⟨0, by omega⟩)
      rcases hex_v with ⟨v, hv⟩
      have h0 := congr_fun heq 0
      have hv_eq := congr_fun heq v
      have hcost0 : minorityCost (0 : QuotD U (r + 1)) = 0 := (minorityCost_eq_zero_iff 0).mpr rfl
      have hcostv : 0 < minorityCost v := by
        by_contra h; have : minorityCost v = 0 := by omega
        exact hv ((minorityCost_eq_zero_iff v).mp this)
      have hlt : Q v < Q 0 := by
        unfold Q minorityTilt; rw [hcost0, pow_zero]
        exact div_lt_div_of_pos_right (pow_lt_one₀ hz0.le hz1 hcostv.ne') (P_poly_pos U (r + 1) hz0)
      linarith
    have hlt_nat := natEntropy_lt_log_card_of_ne_uniform hQ hne_unif
    rw [← hH_ent, discEntropy_eq_natEntropy_div, div_lt_iff₀ hlogq_pos]
    rw [hcardD, Nat.cast_pow, Real.log_pow] at hlt_nat
    simpa [Nat.cast_mul, mul_assoc] using hlt_nat
  -- Step 1: Collect all smallness requirements on `δ > 0`
  -- (a) `prop_Wm` radius `δ_Wm > 0`
  obtain ⟨δ_Wm, hδWm_pos, hWm⟩ := prop_Wm hr U hd hp0.le hz0 hz1 hmean hH
  -- (b) Stabilizer separation radius `δ_stab > 0`
  obtain ⟨δ_stab, hδstab_pos, hδstab⟩ := exists_stab_sep_radius (r := r) U z
  -- (c) Uniform strict projection gap margin `δ_gap > 0` and continuity radius `δ_proj > 0`
  let propSubs : Finset (Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) :=
    univ.filter fun V => V ≠ ⊥ ∧ V ≠ ⊤
  have hδ_gap_ex : ∃ δ_gap > (0 : ℝ), ∀ V ∈ propSubs,
      ((Module.finrank 𝔽 V : ℝ) / (r : ℝ)) * H + 2 * δ_gap ≤ projEntropy Q V := by
    by_cases hne : propSubs.Nonempty
    · let mval := propSubs.inf' hne fun V => projEntropy Q V - ((Module.finrank 𝔽 V : ℝ) / (r : ℝ)) * H
      have hmval_pos : 0 < mval := by
        rw [Finset.lt_inf'_iff]; intro V hV
        have h1 := hproj_gap V (mem_filter.mp hV).2.1 (mem_filter.mp hV).2.2
        linarith
      refine ⟨mval / 2, by linarith, fun V hV => ?_⟩
      have hle := Finset.inf'_le (fun V => projEntropy Q V - ((Module.finrank 𝔽 V : ℝ) / (r : ℝ)) * H) hV
      dsimp only [mval] at hle ⊢; linarith
    · refine ⟨1, one_pos, fun V hV => absurd ⟨V, hV⟩ hne⟩
  obtain ⟨δ_gap, hδgap_pos, hδgap⟩ := hδ_gap_ex
  obtain ⟨δ_uc1, hδuc1_pos, huc1⟩ := discEntropy_uniformContinuous_simplex hq2 (α := QuotD U (r + 1)) (δ_gap / 2) (by linarith)
  -- Uniform continuity of `projEntropy · V` across all `V ∈ propSubs`
  have huc_proj_ex : ∃ δ_uc2 > (0 : ℝ), ∀ V ∈ propSubs, ∀ T : QuotD U (r + 1) → ℝ,
      IsProbDist T → tvDist T Q ≤ δ_uc2 → |projEntropy T V - projEntropy Q V| ≤ δ_gap / 2 := by
    -- Since `tvDist (pushforward (projMap V) T) (pushforward (projMap V) Q) ≤ tvDist T Q`,
    -- apply `discEntropy_uniformContinuous_simplex` to each `V ∈ propSubs` and take the finite minimum!
    have hex_V : ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)), ∃ δ_V > (0 : ℝ),
        ∀ T : QuotD U (r + 1) → ℝ, IsProbDist T → tvDist T Q ≤ δ_V →
          |projEntropy T V - projEntropy Q V| ≤ δ_gap / 2 := by
      intro V
      obtain ⟨δ_V, hδV, hucV⟩ := discEntropy_uniformContinuous_simplex hq2 (α := V → U) (δ_gap / 2) (by linarith)
      refine ⟨δ_V, hδV, fun T hT htv => ?_⟩
      exact hucV _ _ (pushforward_isProbDist _ hT) (pushforward_isProbDist _ hQ)
        ((tvDist_pushforward_le (projMap V) T Q).trans htv)
    choose δ_V hδV_pos hδV_uc using hex_V
    by_cases hne : propSubs.Nonempty
    · refine ⟨propSubs.inf' hne δ_V, (Finset.lt_inf'_iff _).mpr (fun V _ => hδV_pos V), fun V hV T hT htv => ?_⟩
      exact hδV_uc V T hT (htv.trans (Finset.inf'_le δ_V hV))
    · exact ⟨1, one_pos, fun V hV => absurd ⟨V, hV⟩ hne⟩
  obtain ⟨δ_uc2, hδuc2_pos, huc2⟩ := huc_proj_ex
  -- (d) Uniform retained-pattern entropy margin `η₁ > 0` and continuity radius `δ₁ > 0`
  obtain ⟨η₁, hη₁_pos, hret_margin⟩ := exists_retained_entropy_margin hr U hd hz0 hz1 hH_ent hproj_gap
  obtain ⟨δ_uc3, hδuc3_pos, huc3⟩ := discEntropy_uniformContinuous_simplex hq2 (α := QuotD U (r + 1)) (η₁ / 2) (by linarith)
  let δ₁ : ℝ := δ_uc3 / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  -- Choose final `δ > 0` strictly smaller than ALL five thresholds!
  let δ : ℝ := (min (min δ_Wm δ_stab) (min (min δ_uc1 δ_uc2) δ₁)) / 2
  have hmin_pos : 0 < min (min δ_Wm δ_stab) (min (min δ_uc1 δ_uc2) δ₁) :=
    lt_min (lt_min hδWm_pos hδstab_pos) (lt_min (lt_min hδuc1_pos hδuc2_pos) hδ₁_pos)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt_min : δ < min (min δ_Wm δ_stab) (min (min δ_uc1 δ_uc2) δ₁) := by dsimp only [δ]; linarith
  have hδ_lt_Wm : δ < δ_Wm :=
    lt_of_lt_of_le hδ_lt_min ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_stab : δ ≤ δ_stab :=
    le_trans hδ_lt_min.le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_uc1 : δ ≤ δ_uc1 :=
    le_trans hδ_lt_min.le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_le_uc2 : δ ≤ δ_uc2 :=
    le_trans hδ_lt_min.le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_lt_δ1 : δ < δ₁ :=
    lt_of_lt_of_le hδ_lt_min ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_sep : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ < tvDist (pushforward (glRightActD U A) Q) Q := fun A hA => by
    have := hδstab A hA; linarith
  -- Obtain witness scaling constants at `δ`
  obtain ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, hWm_bd⟩ := hWm δ hδ_pos hδ_lt_Wm
  refine ⟨δ, hδ_pos, hδ_sep,
    fun m k S hS => hit_prob_eq_u0 hr U hd p hz0 hz1 hδ_sep hS,
    fun m k ℱ hℱ_dim hℱ_dir => hit_direct_sum_matching hr U hd p hz0 hz1 hδ_sep hℱ_dim hℱ_dir,
    ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, hWm_bd⟩, ?_⟩
  -- Step 2: Prove Part 2 (conditional intersection bounds for BOTH `ℐ` and `ℐ̃`)!
  -- The Bernoulli bound supplies a rate `η₀ > 0` that is independent of the window.
  obtain ⟨η₀, hη₀_pos, hbern⟩ :=
    bern_cond_inter_bound hr U hd p hz0 hz1 hH_lt_dr hC₁ hm₀
      (fun m hm => (hWm_bd m hm).2.1.trans (hWm_bd m hm).2.2.1)
  -- Choose `η > 0` smaller than `η₀`, `(δ_gap * log q) / 2`, and `4 * δ₁^2 / |D|^2`!
  let η_part : ℝ := δ_gap * Real.log (Fintype.card 𝔽 : ℝ) / 2
  let η_tot : ℝ := 4 * δ₁ ^ 2 / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2)
  have hD_pos : (0 : ℝ) < Fintype.card (QuotD U (r + 1)) := by
    have : 0 < Fintype.card (QuotD U (r + 1)) := Fintype.card_pos_iff.mpr ⟨0⟩
    positivity
  have hη_part_pos : 0 < η_part := by positivity
  have hη_tot_pos : 0 < η_tot := by positivity
  let η : ℝ := min η₀ (min η_part η_tot)
  have hη_pos : 0 < η := lt_min hη₀_pos (lt_min hη_part_pos hη_tot_pos)
  refine ⟨η, hη_pos, ?_⟩
  intro C
  obtain ⟨m_b, hmb_ge, hbern_bd⟩ := hbern C
  -- Polynomial prefactors killed by `exp(-η_part m)` and `exp(-η_tot m)` for large `m`
  let a : ℝ := parityExp (Fintype.card 𝔽) r
  have ha_nn : 0 ≤ a := by dsimp only [a]; unfold parityExp; split_ifs <;> positivity
  let C₃ : ℝ := max 1 c₁⁻¹
  let C_part : ℝ := (r : ℝ) * (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
    (2 : ℝ) ^ Fintype.card (QuotD U (r + 1))
  let pow_part : ℝ := (Fintype.card (QuotD U (r + 1)) : ℝ) + (r : ℝ) * (a / (r : ℝ) + |C|)
  let C_tot : ℝ := C₃ ^ r * ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) ^ (r + 1)) *
    (2 * (Fintype.card (QuotD U (r + 1)) : ℝ))
  let pow_tot : ℝ := (r : ℝ) * a
  have htend1 : Filter.Tendsto (fun m : ℕ => C_part * (m : ℝ) ^ pow_part * Real.exp (-η_part * (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero pow_part η_part hη_part_pos
    simpa [neg_mul, mul_assoc] using (h1.comp tendsto_natCast_atTop_atTop).const_mul C_part
  have htend2 : Filter.Tendsto (fun m : ℕ => C_tot * (m : ℝ) ^ pow_tot * Real.exp (-η_tot * (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero pow_tot η_tot hη_tot_pos
    simpa [neg_mul, mul_assoc] using (h1.comp tendsto_natCast_atTop_atTop).const_mul C_tot
  obtain ⟨m_p, hmp⟩ := (Metric.tendsto_atTop.mp htend1) (1 / 2) (by norm_num)
  obtain ⟨m_t, hmt⟩ := (Metric.tendsto_atTop.mp htend2) (1 / 2) (by norm_num)
  let m₁ : ℕ := max (max m_b m₀) (max (max m_p m_t) 2)
  refine ⟨m₁, by omega, ?_⟩
  intro m hm k hk_ge hk_le ℳ u₀ β_sieve
  have hm_mb : m_b ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_m0 : m₀ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_mp : m_p ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm
  have hm_mt : m_t ≤ m := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm
  have hm_ge2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hu0_nn : 0 ≤ u₀ := by unfold u₀ hitProbU0; positivity
  have hβ_ge_r2 : (Fintype.card 𝔽 : ℝ) ^ (r ^ 2) ≤ β_sieve :=
    pow_le_pow_right₀ hq_gt1.le (Nat.le_succ _)
  constructor
  · -- Linear-map model `ℐ`
    intro ℱ hℱ_pow hℱ_dir hℱ_ne
    have hℱ_sub : ℱ ⊆ ℳ := mem_powerset.mp hℱ_pow
    have hℱ_dim : ∀ T ∈ ℱ, Module.finrank 𝔽 T = r := fun T hT => (mem_filter.mp (hℱ_sub hT)).2
    -- Partition `S ∈ (ℳ \ ℱ).filter (S ⊓ V ≠ ⊥)` into partial (`1 ≤ j < r`) and total (`j = r`)
    let S_all := (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥)
    let S_part := S_all.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) < r)
    let S_tot := S_all.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = r)
    have hS_split : S_all = S_part ∪ S_tot := by
      ext S; simp only [S_part, S_tot, mem_union, mem_filter]
      constructor
      · intro hS
        have hSdim : Module.finrank 𝔽 S = r := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hS).1).1).2
        have hle : Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) ≤ r := (Submodule.finrank_mono inf_le_left).trans hSdim.le
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hS, hlt⟩
        · exact Or.inr ⟨hS, heq⟩
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    have hS_disj : Disjoint S_part S_tot := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [show (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥) = S_all from rfl, hS_split,
      Finset.sum_union hS_disj]
    -- Bound 1: Partial overlaps (`S_part`) ≤ `(1/2) exp(-η m) β_sieve^|ℱ| u₀^|ℱ|`
    have hgap_ball : ∀ (j : ℕ) (T : QuotD U (r + 1) → ℝ), IsProbDist T →
        tvDist T Q ≤ δ →
        ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)), V ≠ ⊥ → V ≠ ⊤ →
          Module.finrank 𝔽 V = j →
          discEntropy (Fintype.card 𝔽) T - projEntropy T V ≤
            (((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap := by
      intro j T hT htv V hVbot hVtop hVdim
      have hVmem : V ∈ propSubs := mem_filter.mpr ⟨mem_univ V, hVbot, hVtop⟩
      have h1 := huc1 T Q hT hQ (htv.trans hδ_le_uc1)
      have h2 := huc2 V hVmem T hT (htv.trans hδ_le_uc2)
      have h3 := hδgap V hVmem
      have h1' := (abs_le.mp h1).2
      have h2' := (abs_le.mp h2).1
      have hj_le : j ≤ r := by
        rw [← hVdim]
        have hE_dim : Module.finrank 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) = r := by
          have hsurj : Function.Surjective (colToE (𝔽 := 𝔽) r) := by
            intro ⟨u, hu⟩
            refine ⟨fun i : Fin r => u i.castSucc, ?_⟩
            apply Subtype.ext; funext i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
            · simp [colToE, Fin.snoc_castSucc]
            · simp only [colToE, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
              have hu' : ∑ i : Fin (r + 1), u i = 0 := hu
              rw [Fin.sum_univ_castSucc] at hu'
              exact (eq_neg_of_add_eq_zero_right hu').symm
          rw [← (LinearEquiv.ofBijective (colToE (𝔽 := 𝔽) r) ⟨colToE_injective r, hsurj⟩).finrank_eq,
            Module.finrank_fin_fun 𝔽]
        exact (Submodule.finrank_le V).trans hE_dim.le
      have hsub : (((r - j : ℕ) : ℝ) / (r : ℝ)) * H = H - ((j : ℝ) / (r : ℝ)) * H := by
        rw [Nat.cast_sub hj_le]; field_simp [show (r : ℝ) ≠ 0 by positivity]
      rw [hVdim] at h3; rw [hH_ent] at h1'; rw [hsub]; linarith
    have hpart_le : (∑ S ∈ S_part,
          ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
            then unifRandLinMap U k m G else 0) ≤
        (1 / 2) * Real.exp (-η * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
      -- Group `S_part` by `j = finrank (S ⊓ ℱ.sup id) ∈ [1, r - 1]`
      have hlogm_nn : 0 ≤ logq (Fintype.card 𝔽) (m : ℝ) := by
        unfold logq; apply div_nonneg _ hlogq_pos.le
        exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      have hk_bound : (k : ℝ) ≤ (m : ℝ) * ((Module.finrank 𝔽 U : ℝ) - H / (r : ℝ)) +
          (a / (r : ℝ) + |C|) * logq (Fintype.card 𝔽) (m : ℝ) := by
        have h1 : C * logq (Fintype.card 𝔽) (m : ℝ) ≤ |C| * logq (Fintype.card 𝔽) (m : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hlogm_nn
        dsimp only [a] at hk_le ⊢; linarith
      have hfib : (∑ S ∈ S_part,
            ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
              then unifRandLinMap U k m G else 0) =
          ∑ j ∈ Finset.Icc 1 (r - 1),
            ∑ S ∈ S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j),
              ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
                then unifRandLinMap U k m G else 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S_part) (t := Finset.Icc 1 (r - 1))
          (g := fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id)) (fun S hS => by
            have hne : S ⊓ ℱ.sup id ≠ ⊥ := (mem_filter.mp (mem_filter.mp hS).1).2
            have hlt : Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) < r := (mem_filter.mp hS).2
            have hpos : 1 ≤ Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) := by
              by_contra h0; push Not at h0
              exact hne (Submodule.finrank_eq_zero.mp (by omega))
            exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩)]
      rw [hfib]
      have hterm_j : ∀ j ∈ Finset.Icc 1 (r - 1),
          (∑ S ∈ S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j),
            ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
              then unifRandLinMap U k m G else 0) ≤
          (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
            (2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) * (m : ℝ) ^ pow_part *
            Real.exp (-2 * η_part * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
        intro j hj
        obtain ⟨hj1, hjr1⟩ := Finset.mem_Icc.mp hj
        have hjr : j < r := by omega
        have hS_each : ∀ S ∈ S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j),
            (∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
              then unifRandLinMap U k m G else 0) ≤
            (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
              ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
              (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
                ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) * u₀ ^ ℱ.card := by
          intro S hS
          have hSdim : Module.finrank 𝔽 S = r :=
            (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hS).1).1).1).1).2
          exact partial_overlap_single_S hr (by omega) hj1 hjr U hd p hz0 hz1 hδ_sep
            (hgap_ball j) hℱ_dim hℱ_dir hSdim (mem_filter.mp hS).2
        have hcard_j : ((S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j)).card : ℝ) ≤
            (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j + k * (r - j)) := by
          have hsub : S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j) ⊆
              ℳ.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j) := by
            intro S hS
            exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hS).1).1).1).1,
              (mem_filter.mp hS).2⟩
          have h1 := card_rSubspaces_overlap_le (k := k) (r := r) hjr.le (ℱ.sup id)
          rw [hℱ_dir] at h1
          exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans h1
        have hmp1_le : ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) ≤
            (2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) * (m : ℝ) ^ (Fintype.card (QuotD U (r + 1)) : ℝ) := by
          rw [Real.rpow_natCast, ← mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast (show m + 1 ≤ 2 * m by omega)
        have hrlj_le : (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j) ≤ β_sieve ^ ℱ.card := by
          calc (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j)
              ≤ (Fintype.card 𝔽 : ℝ) ^ (r ^ 2 * ℱ.card) := by
                apply pow_le_pow_right₀ hq_gt1.le
                calc r * ℱ.card * j ≤ r * ℱ.card * r := Nat.mul_le_mul_left _ hjr.le
                  _ = r ^ 2 * ℱ.card := by ring
            _ = ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card := by rw [pow_mul]
            _ ≤ β_sieve ^ ℱ.card := pow_le_pow_left₀ (by positivity) hβ_ge_r2 _
        have hpow_k : (Fintype.card 𝔽 : ℝ) ^ (k * (r - j)) *
            (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
              ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) ≤
            (m : ℝ) ^ ((r : ℝ) * (a / (r : ℝ) + |C|)) * Real.exp (-2 * η_part * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
          have hrj_nn : (0 : ℝ) ≤ ((r - j : ℕ) : ℝ) := by positivity
          have hrj_le : ((r - j : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r j
          have hexp : ((k * (r - j) : ℕ) : ℝ) + ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
              ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) ≤
              ((r : ℝ) * (a / (r : ℝ) + |C|)) * logq (Fintype.card 𝔽) (m : ℝ) - δ_gap * (m : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hk_bound hrj_nn
            have h2 : ((r - j : ℕ) : ℝ) * ((a / (r : ℝ) + |C|) * logq (Fintype.card 𝔽) (m : ℝ)) ≤
                (r : ℝ) * ((a / (r : ℝ) + |C|) * logq (Fintype.card 𝔽) (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hrj_le (by positivity)
            have hmul : ((r - j : ℕ) : ℝ) * ((m : ℝ) * ((Module.finrank 𝔽 U : ℝ) - H / (r : ℝ))) =
                ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ) -
                  (m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H) := by push_cast; ring
            have hkj : ((k * (r - j) : ℕ) : ℝ) = ((r - j : ℕ) : ℝ) * (k : ℝ) := by push_cast; ring
            linarith
          calc (Fintype.card 𝔽 : ℝ) ^ (((k * (r - j) : ℕ) : ℝ) +
                ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
                  ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)))
              ≤ (Fintype.card 𝔽 : ℝ) ^ (((r : ℝ) * (a / (r : ℝ) + |C|)) * logq (Fintype.card 𝔽) (m : ℝ) -
                  δ_gap * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
            _ = (Fintype.card 𝔽 : ℝ) ^ (((r : ℝ) * (a / (r : ℝ) + |C|)) * logq (Fintype.card 𝔽) (m : ℝ)) *
                (Fintype.card 𝔽 : ℝ) ^ (-δ_gap * (m : ℝ)) := by
                rw [sub_eq_add_neg, Real.rpow_add hq_pos, neg_mul]
            _ = (m : ℝ) ^ ((r : ℝ) * (a / (r : ℝ) + |C|)) * Real.exp (-2 * η_part * (m : ℝ)) := by
                congr 1
                · rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hm_pos]
                  congr 1; unfold logq; field_simp [hlogq_pos.ne']
                · rw [Real.rpow_def_of_pos hq_pos]; congr 1; dsimp only [η_part]; ring
        calc (∑ S ∈ S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j),
                ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
                  then unifRandLinMap U k m G else 0)
            ≤ ((S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j)).card : ℝ) *
                ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
                  ((m + 1 : ℕ) : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
                  (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
                    ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) * u₀ ^ ℱ.card) := by
              calc _ ≤ ∑ _S ∈ S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j), _ :=
                    Finset.sum_le_sum hS_each
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j + k * (r - j)) *
                ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
                  ((2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) * (m : ℝ) ^ (Fintype.card (QuotD U (r + 1)) : ℝ)) *
                  (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
                    ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ)) * u₀ ^ ℱ.card) := by gcongr
          _ = (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
                (2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
                (m : ℝ) ^ (Fintype.card (QuotD U (r + 1)) : ℝ) *
                ((Fintype.card 𝔽 : ℝ) ^ (k * (r - j)) *
                  (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((((r - j : ℕ) : ℝ) / (r : ℝ)) * H - δ_gap) -
                    ((Module.finrank 𝔽 U * m * (r - j) : ℕ) : ℝ))) *
                (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j) * u₀ ^ ℱ.card := by rw [pow_add]; ring
          _ ≤ (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
                (2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
                (m : ℝ) ^ (Fintype.card (QuotD U (r + 1)) : ℝ) *
                ((m : ℝ) ^ ((r : ℝ) * (a / (r : ℝ) + |C|)) * Real.exp (-2 * η_part * (m : ℝ))) *
                β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by gcongr
          _ = _ := by
                have hm_comb : (m : ℝ) ^ (Fintype.card (QuotD U (r + 1)) : ℝ) *
                    (m : ℝ) ^ ((r : ℝ) * (a / (r : ℝ) + |C|)) = (m : ℝ) ^ pow_part := by
                  rw [← Real.rpow_add hm_pos]
                linear_combination
                  (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
                    (2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) *
                    Real.exp (-2 * η_part * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card * hm_comb
      have hsmall1 : C_part * (m : ℝ) ^ pow_part * Real.exp (-η_part * (m : ℝ)) ≤ 1 / 2 := by
        have h := hmp m hm_mp
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
      calc (∑ j ∈ Finset.Icc 1 (r - 1),
              ∑ S ∈ S_part.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j),
                ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
                  then unifRandLinMap U k m G else 0)
          ≤ ∑ _j ∈ Finset.Icc 1 (r - 1),
              ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
                (2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) * (m : ℝ) ^ pow_part *
                Real.exp (-2 * η_part * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card) :=
            Finset.sum_le_sum hterm_j
        _ ≤ (C_part * (m : ℝ) ^ pow_part * Real.exp (-η_part * (m : ℝ))) *
              Real.exp (-η_part * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard_le : ((r - 1 + 1 - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r - 1 + 1 - 1 ≤ r)
            have hexp2 : Real.exp (-2 * η_part * (m : ℝ)) =
                Real.exp (-η_part * (m : ℝ)) * Real.exp (-η_part * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp2]
            have : (C_part * (m : ℝ) ^ pow_part * Real.exp (-η_part * (m : ℝ))) *
                Real.exp (-η_part * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card =
                (r : ℝ) * ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) *
                  (2 : ℝ) ^ Fintype.card (QuotD U (r + 1)) * (m : ℝ) ^ pow_part *
                  (Real.exp (-η_part * (m : ℝ)) * Real.exp (-η_part * (m : ℝ))) *
                  β_sieve ^ ℱ.card * u₀ ^ ℱ.card) := by dsimp only [C_part]; ring
            rw [this]; gcongr
        _ ≤ (1 / 2) * Real.exp (-η * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
            have hη_le : η ≤ η_part := (min_le_right _ _).trans (min_le_left _ _)
            have hexp_le : Real.exp (-η_part * (m : ℝ)) ≤ Real.exp (-η * (m : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            gcongr
    -- Bound 2: Total overlaps (`S_tot`) ≤ `(1/2) exp(-η m) β_sieve^|ℱ| u₀^|ℱ|`
    have htot_le : (∑ S ∈ S_tot,
          ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
            then unifRandLinMap U k m G else 0) ≤
        (1 / 2) * Real.exp (-η * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
      have hcard_tot : (S_tot.card : ℝ) ≤ β_sieve ^ ℱ.card := by
        have hsub : S_tot ⊆ ℳ.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = r) := fun S hS =>
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hS).1).1).1, (mem_filter.mp hS).2⟩
        have h1 := card_rSubspaces_overlap_le (k := k) (r := r) le_rfl (ℱ.sup id)
        rw [hℱ_dir, Nat.sub_self, mul_zero, add_zero] at h1
        calc (S_tot.card : ℝ)
            ≤ ((ℳ.filter (fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = r)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * r) := h1
          _ = ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card := by
              rw [← pow_mul]; congr 1; ring
          _ ≤ β_sieve ^ ℱ.card := pow_le_pow_left₀ (by positivity) hβ_ge_r2 _
      have hS_each : ∀ S ∈ S_tot,
          (∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
            then unifRandLinMap U k m G else 0) ≤
          C_tot * (m : ℝ) ^ pow_tot * Real.exp (-2 * η_tot * (m : ℝ)) * u₀ ^ ℱ.card := by
        intro S hS
        have hSdim : Module.finrank 𝔽 S = r :=
          (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hS).1).1).1).2
        have hSnot : S ∉ ℱ := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hS).1).1).2
        have hSinf : Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = r := (mem_filter.mp hS).2
        have hS_le : S ≤ ℱ.sup id := by
          have h1 : S ⊓ ℱ.sup id = S := Submodule.eq_of_le_of_finrank_eq inf_le_left (hSinf.trans hSdim.symm)
          exact inf_eq_left.mp h1
        have huc_tot : ∀ P : QuotD U (r + 1) → ℝ, IsProbDist P → tvDist P Q ≤ 2 * δ₁ →
            |discEntropy (Fintype.card 𝔽) P - H| ≤ η₁ / 2 := fun P hP htv => by
          rw [← hH_ent]; exact huc3 P Q hP hQ (by dsimp only [δ₁] at htv; linarith)
        have hbd := total_overlap_single_S hr (by omega) U hd p hp0.le hz0 hz1 hH hH_ent hδ_sep
          hη₁_pos hδ₁_pos hδ_lt_δ1 hret_margin huc_tot hc₁ (hWm_bd m hm_m0).1
          hℱ_dim hℱ_dir hSdim hS_le hSnot
        refine hbd.trans (le_of_eq ?_)
        have hma : (C₃ * (m : ℝ) ^ a) ^ r = C₃ ^ r * (m : ℝ) ^ pow_tot := by
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ a), ← Real.rpow_mul hm_pos.le]
          dsimp only [pow_tot]; rw [mul_comm a (r : ℝ)]
        have hexp : -8 * δ₁ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (r + 1)) : ℝ) ^ 2) =
            -2 * η_tot * (m : ℝ) := by dsimp only [η_tot]; ring
        rw [hma, hexp]; dsimp only [C_tot]; ring
      have hsmall2 : C_tot * (m : ℝ) ^ pow_tot * Real.exp (-η_tot * (m : ℝ)) ≤ 1 / 2 := by
        have h := hmt m hm_mt
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
      calc (∑ S ∈ S_tot,
              ∑ G : RandLinMap U k m, if IsHit U p Q δ G S ∧ ∀ T ∈ ℱ, IsHit U p Q δ G T
                then unifRandLinMap U k m G else 0)
          ≤ (S_tot.card : ℝ) * (C_tot * (m : ℝ) ^ pow_tot * Real.exp (-2 * η_tot * (m : ℝ)) * u₀ ^ ℱ.card) := by
            calc _ ≤ ∑ _S ∈ S_tot, _ := Finset.sum_le_sum hS_each
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ β_sieve ^ ℱ.card * (C_tot * (m : ℝ) ^ pow_tot * Real.exp (-2 * η_tot * (m : ℝ)) * u₀ ^ ℱ.card) := by
            gcongr
        _ = (C_tot * (m : ℝ) ^ pow_tot * Real.exp (-η_tot * (m : ℝ))) *
              Real.exp (-η_tot * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
            have hexp2 : Real.exp (-2 * η_tot * (m : ℝ)) =
                Real.exp (-η_tot * (m : ℝ)) * Real.exp (-η_tot * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp2]; ring
        _ ≤ (1 / 2) * Real.exp (-η * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
            have hη_le : η ≤ η_tot := (min_le_right _ _).trans (min_le_right _ _)
            have hexp_le : Real.exp (-η_tot * (m : ℝ)) ≤ Real.exp (-η * (m : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            gcongr
    linarith
  · -- Independent Bernoulli comparison model `ℐ̃`
    intro ℱ hℱ_pow hℱ_dir hℱ_ne
    have hbd := hbern_bd m hm_mb k hk_ge hk_le ℱ hℱ_pow hℱ_dir hℱ_ne
    have hη_le : η ≤ η₀ := min_le_left _ _
    have hexp_le : Real.exp (-η₀ * (m : ℝ)) ≤ Real.exp (-η * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc _ ≤ Real.exp (-η₀ * (m : ℝ)) * ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card * u₀ ^ ℱ.card := hbd
      _ ≤ Real.exp (-η * (m : ℝ)) * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by gcongr

end InterBounds

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
