import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.StoppedSieveCore
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Stabilizer
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.WitnessScaling

/-!
# Section VI (Part 2a): Random Linear Map Model, Direct-Sum Matching, and Bernoulli Comparison

Sets up the random linear map model `G : 𝔽^k →ₗ[𝔽] U^m`, the hit indicator `IsHit`, the i.i.d.
`Bern(u₀)` comparison process, and proves:
- Master uniformity lemma `unif_eval_linIndep` for linearly independent tuples under uniform `G`;
- Exact stabilizer orbit size `(q - 1) t!` for hit bases (using Lemma 4, `lem_stabilizer`);
- **Proposition 3, Part 1**: Exact formula `u₀ = (|GL_r| / ((q - 1) t!)) W'_m q^{-d m r}` and
  direct-sum matching `Pr[∀ T ∈ ℱ, IsHit G T] = u₀^{|ℱ|}`;
- Bernoulli comparison model direct-sum matching and conditional intersection bound;
- Subspace overlap cardinality bound `|{S ∈ ℳ : dim(S ∩ V) = j}| ≤ q^{r l j + k (r - j)}`.
-/

open scoped BigOperators Classical
open Finset Module

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section InterBoundsCore

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFiniteIBC {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-! ### Random Linear Map and Hit Definitions -/

/-- Space of linear maps `G : 𝔽^k →ₗ[𝔽] U^m`. -/
abbrev RandLinMap {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (k m : ℕ) :=
  (Fin k → 𝔽) →ₗ[𝔽] (Fin m → U)

local instance instFiniteRandLinMap {b k m : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} :
    Finite (RandLinMap U k m) :=
  Finite.of_injective (fun f : RandLinMap U k m => (f : (Fin k → 𝔽) → (Fin m → U))) DFunLike.coe_injective

/-- Uniform probability distribution on `RandLinMap U k m`. -/
def unifRandLinMap {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (k m : ℕ) :
    RandLinMap U k m → ℝ :=
  fun _ => (Fintype.card (RandLinMap U k m) : ℝ)⁻¹

lemma unifRandLinMap_isProbDist {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (k m : ℕ) :
    IsProbDist (unifRandLinMap U k m) := by
  have hpos : 0 < Fintype.card (RandLinMap U k m) := Fintype.card_pos_iff.mpr ⟨0⟩
  constructor
  · intro _; unfold unifRandLinMap; positivity
  · unfold unifRandLinMap
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- Collection `ℳ` of all `r`-dimensional subspaces of `𝔽^k`. -/
def rSubspaces (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (k r : ℕ) :
    Finset (Submodule 𝔽 (Fin k → 𝔽)) :=
  univ.filter fun S : Submodule 𝔽 (Fin k → 𝔽) => Module.finrank 𝔽 S = r

/-- Image in `D^m` of an ordered `r`-tuple `B : Fin r → (Fin k → 𝔽)` under `G : 𝔽^k →ₗ U^m`. -/
def basisImgD {b k m r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (G : RandLinMap U k m) (B : Fin r → (Fin k → 𝔽)) : Fin m → QuotD U (r + 1) :=
  fun row => (quotDEquiv U r).symm (fun j => G (B j) row)

/-- Typical full-rank witness predicate `X ∈ 𝒲'_m(δ)`. -/
def IsTypicalWitness {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (r : ℕ)
    (Q : QuotD U (r + 1) → ℝ) (δ : ℝ) (X : Fin m → QuotD U (r + 1)) : Prop :=
  IsFullRankWitness U m p r X ∧ tvDist (empDist X) Q ≤ δ

/-- A subspace `S ≤ 𝔽^k` is a hit (`ℐ_S(G) = 1`) if some ordered `r`-basis of `S` maps into
`𝒲'_m(δ)` under `G`. -/
def IsHit {b k m r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (p : ℝ)
    (Q : QuotD U (r + 1) → ℝ) (δ : ℝ) (G : RandLinMap U k m)
    (S : Submodule 𝔽 (Fin k → 𝔽)) : Prop :=
  ∃ B : Basis (Fin r) 𝔽 S,
    IsTypicalWitness U m p r Q δ (basisImgD U G (fun j => (B j : Fin k → 𝔽)))

/-- Right multiplication of a tuple `B : Fin r → V` by a matrix `A : Matrix (Fin r) (Fin r) 𝔽`:
`(B · A)_j = ∑ i, A i j • B i`. -/
def tupleRightAct {V : Type*} [AddCommGroup V] [Module 𝔽 V] {r : ℕ}
    (B : Fin r → V) (A : Matrix (Fin r) (Fin r) 𝔽) : Fin r → V :=
  fun j => ∑ i : Fin r, A i j • B i

lemma basisImgD_tupleRightAct {b k m r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (G : RandLinMap U k m) (B : Fin r → (Fin k → 𝔽))
    (A : Matrix.GeneralLinearGroup (Fin r) 𝔽) :
    basisImgD U G (tupleRightAct B A.1) =
      fun row => glRightActD U A (basisImgD U G B row) := by
  funext row
  unfold basisImgD glRightActD tupleRightAct
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  congr 1; funext j
  change G (∑ i : Fin r, A.1 i j • B i) row = (glRightActU U A (fun i => G (B i) row)) j
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
  rfl

/-! ### Master Uniformity Lemma for Linearly Independent Evaluations -/

/-- For any linearly independent tuple `v : Fin n → (Fin k → 𝔽)`, the evaluation map
`G ↦ (G (v 0), ..., G (v (n-1)))` is a surjective linear map, so every fiber has the same size
and `Pr_G[Φ (G ∘ v)] = |{y | Φ y}| / |U^m|^n`. -/
lemma unif_eval_linIndep {b k m n : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (v : Fin n → (Fin k → 𝔽)) (hv : LinearIndependent 𝔽 v)
    (Φ : (Fin n → Fin m → U) → Prop) :
    (∑ G : RandLinMap U k m, if Φ (fun i => G (v i)) then unifRandLinMap U k m G else 0) =
      ((univ.filter Φ).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ n) := by
  let eval : RandLinMap U k m →ₗ[𝔽] (Fin n → Fin m → U) :=
    { toFun := fun G i => G (v i)
      map_add' := fun G₁ G₂ => by funext i; rfl
      map_smul' := fun c G => by funext i; rfl }
  -- `eval` is surjective because `v` is linearly independent in `Fin k → 𝔽`
  have hsurj : Function.Surjective eval := by
    intro y
    -- Extend `v` to a basis of `Fin k → 𝔽` via `Submodule.exists_isCompl` on `span(range v)`
    let W : Submodule 𝔽 (Fin k → 𝔽) := Submodule.span 𝔽 (Set.range v)
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let bW : Basis (Fin n) 𝔽 W := Basis.span hv
    let fW : W →ₗ[𝔽] (Fin m → U) := bW.constr 𝔽 y
    let projW : (Fin k → 𝔽) →ₗ[𝔽] W := Submodule.linearProjOfIsCompl W W' hW'
    refine ⟨fW.comp projW, ?_⟩
    funext i
    change fW (projW (v i)) = y i
    have hvi_mem : v i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hproj : projW (v i) = ⟨v i, hvi_mem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW' ⟨v i, hvi_mem⟩
    rw [hproj]
    have hbi : bW i = ⟨v i, hvi_mem⟩ := by
      dsimp only [bW]; exact Basis.span_apply hv i
    rw [← hbi, Basis.constr_basis]
  -- Every fiber of a surjective linear map has the same cardinality `|ker eval|`
  have hfiber_card : ∀ y : Fin n → Fin m → U,
      (univ.filter fun G : RandLinMap U k m => eval G = y).card =
        Fintype.card (LinearMap.ker eval) := by
    intro y
    obtain ⟨G₀, hG₀⟩ := hsurj y
    refine Finset.card_bij (fun G hG => (⟨G - G₀, by
        simp only [LinearMap.mem_ker, map_sub, hG₀]
        exact sub_eq_zero.mpr ((mem_filter.mp hG).2.trans hG₀.symm)⟩ : LinearMap.ker eval)) ?_ ?_ ?_
    · intro G hG; exact mem_univ _
    · intro G₁ _ G₂ _ h
      have : G₁ - G₀ = G₂ - G₀ := congr_arg Subtype.val h
      exact sub_left_inj.mp this
    · intro K _
      refine ⟨K.1 + G₀, mem_filter.mpr ⟨mem_univ _, by
        rw [map_add, LinearMap.mem_ker.mp K.2, zero_add, hG₀]⟩, ?_⟩
      exact Subtype.ext (add_sub_cancel_right K.1 G₀)
  -- Total cardinality identity: `|RandLinMap| = |Fin n → Fin m → U| * |ker eval|`
  have htot_card : Fintype.card (RandLinMap U k m) =
      Fintype.card (Fin n → Fin m → U) * Fintype.card (LinearMap.ker eval) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := eval) (s := (univ : Finset (RandLinMap U k m)))
      (t := (univ : Finset (Fin n → Fin m → U))) (fun _ _ => mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [h1]
    have h2 : ∀ y ∈ (univ : Finset (Fin n → Fin m → U)),
        (univ.filter fun G : RandLinMap U k m => eval G = y).card =
          Fintype.card (LinearMap.ker eval) := fun y _ => hfiber_card y
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Group the sum over `G` by `y = eval G`
  have hsum_card : (univ.filter fun G : RandLinMap U k m => Φ (eval G)).card =
      (univ.filter Φ).card * Fintype.card (LinearMap.ker eval) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := eval)
      (s := univ.filter fun G : RandLinMap U k m => Φ (eval G))
      (t := univ.filter Φ)
      (fun G hG => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2⟩)
    rw [h1]
    have h2 : ∀ y ∈ univ.filter Φ,
        ((univ.filter fun G : RandLinMap U k m => Φ (eval G)).filter fun G => eval G = y).card =
          Fintype.card (LinearMap.ker eval) := by
      intro y hy
      have hfilt : ((univ.filter fun G : RandLinMap U k m => Φ (eval G)).filter fun G => eval G = y) =
          (univ.filter fun G : RandLinMap U k m => eval G = y) := by
        ext G; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (mem_filter.mp hy).2, h⟩⟩
      rw [hfilt, hfiber_card y]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hker_pos : (0 : ℝ) < Fintype.card (LinearMap.ker eval) := by
    have : 0 < Fintype.card (LinearMap.ker eval) := Fintype.card_pos_iff.mpr ⟨0⟩
    positivity
  have hcod_card : (Fintype.card (Fin n → Fin m → U) : ℝ) = (Fintype.card (Fin m → U) : ℝ) ^ n := by
    simp [Fintype.card_fun, Fintype.card_fin]
  have hcod_pos : (0 : ℝ) < (Fintype.card (Fin m → U) : ℝ) ^ n := by
    have : 0 < Fintype.card (Fin m → U) := Fintype.card_pos_iff.mpr ⟨0⟩
    positivity
  unfold unifRandLinMap
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change ((univ.filter fun G : RandLinMap U k m => Φ (eval G)).card : ℝ) *
      (Fintype.card (RandLinMap U k m) : ℝ)⁻¹ = _
  rw [hsum_card, htot_card, Nat.cast_mul, Nat.cast_mul, hcod_card,
    mul_inv, mul_comm ((Fintype.card (Fin m → U) : ℝ) ^ n)⁻¹, ← mul_assoc,
    mul_assoc ((univ.filter Φ).card : ℝ), mul_inv_cancel₀ hker_pos.ne', mul_one, div_eq_mul_inv]

/-- Cardinality of `Fin m → U` is `q^{d m}`. -/
lemma card_block_U {b m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) :
    (Fintype.card (Fin m → U) : ℝ) = (Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 U * m) := by
  have hU : Fintype.card U = (Fintype.card 𝔽) ^ Module.finrank 𝔽 U := Module.card_eq_pow_finrank (K := 𝔽) (V := U)
  simp only [Fintype.card_fun, Fintype.card_fin, hU, ← pow_mul, Nat.cast_pow]

/-! ### Stabilizer Action Preserves Typical Witnesses -/

/-- `permScaleAutD U α π` preserves `IsFeasibleMatrix`. -/
lemma permScaleAutD_preserves_feasible {b m r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (p : ℝ) (α : 𝔽ˣ) (π : Equiv.Perm (Fin (r + 1)))
    {X : Fin m → QuotD U (r + 1)} (hX : IsFeasibleMatrix U m p r X) :
    IsFeasibleMatrix U m p r (fun row => permScaleAutD U α π (X row)) := by
  obtain ⟨y, hy⟩ := hX
  -- For each row, `canonicalRep U r (permScaleAutD U α π (X row))` differs from
  -- `fun i => α • canonicalRep U r (X row) (π.symm i)` by a diagonal shift `u_row`.
  have hshift : ∀ row : Fin m, ∃ u : U, ∀ i : Fin (r + 1),
      canonicalRep U r (permScaleAutD U α π (X row)) i =
        (α : 𝔽) • canonicalRep U r (X row) (π.symm i) + u := by
    intro row
    have hmk : Submodule.Quotient.mk (p := diagSubmodule U (r + 1)) (canonicalRep U r (X row)) = X row := by
      apply (quotDEquiv U r).injective
      funext i
      change canonicalRep U r (X row) i.castSucc - canonicalRep U r (X row) (Fin.last r) =
        quotDEquiv U r (X row) i
      simp [canonicalRep, Fin.snoc_castSucc, Fin.snoc_last]
    have hmk' : Submodule.Quotient.mk (p := diagSubmodule U (r + 1))
          (canonicalRep U r (permScaleAutD U α π (X row))) =
        Submodule.Quotient.mk (p := diagSubmodule U (r + 1))
          (fun i => (α : 𝔽) • canonicalRep U r (X row) (π.symm i)) := by
      have h1 : Submodule.Quotient.mk (p := diagSubmodule U (r + 1))
            (canonicalRep U r (permScaleAutD U α π (X row))) =
          permScaleAutD U α π (X row) := by
        apply (quotDEquiv U r).injective
        funext i
        change canonicalRep U r (permScaleAutD U α π (X row)) i.castSucc -
            canonicalRep U r (permScaleAutD U α π (X row)) (Fin.last r) =
          quotDEquiv U r (permScaleAutD U α π (X row)) i
        simp [canonicalRep, Fin.snoc_castSucc, Fin.snoc_last]
      rw [h1]; conv_lhs => rw [← hmk]
      change permScaleMap U α π (Submodule.Quotient.mk (canonicalRep U r (X row))) = _
      unfold permScaleMap; rw [Submodule.liftQ_apply]; rfl
    rw [Submodule.Quotient.eq] at hmk'
    rcases hmk' with ⟨u, hu⟩
    refine ⟨u, fun i => ?_⟩
    have hi := congr_fun hu i
    exact eq_add_of_sub_eq' hi
  choose u hu using hshift
  refine ⟨fun row => (α : 𝔽) • y row + (u row).1, fun i => ?_⟩
  have hdist_eq : blockHammingDist (fun row => (canonicalRep U r (permScaleAutD U α π (X row)) i).1)
        (fun row => (α : 𝔽) • y row + (u row).1) =
      blockHammingDist (fun row => (canonicalRep U r (X row) (π.symm i)).1) y := by
    unfold blockHammingDist blockHammingWt
    apply Finset.sum_congr rfl
    intro row _
    unfold hammingWt
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hu row i, Submodule.coe_add, SetLike.val_smul]
    have hdiff : (α : 𝔽) * (canonicalRep U r (X row) (π.symm i)).1 j + (u row).1 j -
        ((α : 𝔽) * y row j + (u row).1 j) =
        (α : 𝔽) * ((canonicalRep U r (X row) (π.symm i)).1 j - y row j) := by ring
    rw [hdiff, mul_ne_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨α.ne_zero, h⟩⟩
  rw [hdist_eq]
  exact hy (π.symm i)

/-- Any `A ∈ GL_r(𝔽)` preserves column linear independence (`LinearIndependent 𝔽`). -/
lemma glRightActD_preserves_linIndep {b m r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (A : Matrix.GeneralLinearGroup (Fin r) 𝔽) {X : Fin m → QuotD U (r + 1)}
    (hli : LinearIndependent 𝔽 (fun i : Fin r => fun row : Fin m => quotDEquiv U r (X row) i)) :
    LinearIndependent 𝔽
      (fun i : Fin r => fun row : Fin m => quotDEquiv U r (glRightActD U A (X row)) i) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have hc' : ∀ row : Fin m, ∑ i : Fin r, (∑ j : Fin r, c j * A.1 i j) • quotDEquiv U r (X row) i = 0 := by
    intro row
    have hrow := congr_fun hc row
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hrow
    have heq : ∑ j : Fin r, c j • quotDEquiv U r (glRightActD U A (X row)) j =
        ∑ i : Fin r, (∑ j : Fin r, c j * A.1 i j) • quotDEquiv U r (X row) i := by
      have h1 : ∀ j : Fin r, quotDEquiv U r (glRightActD U A (X row)) j =
          ∑ i : Fin r, A.1 i j • quotDEquiv U r (X row) i := fun j => by
        unfold glRightActD; simp [glRightActU, matRightActU]
      simp_rw [h1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_smul]
    rw [← heq]; exact hrow
  have hzero : ∀ i : Fin r, ∑ j : Fin r, c j * A.1 i j = 0 := by
    apply hli
    funext row
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    exact hc' row
  intro j
  have hmul : A.1 * (A⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel A)
  have h1 : c j = ∑ i : Fin r, (∑ l : Fin r, c l * A.1 i l) * (A⁻¹).1 j i := by
    -- Actually `(A⁻¹).1` is on the right: `∑ i, (∑ l, c l * A.1 i l) * ...` — let's use `(A⁻¹).1 * A.1 = 1`!
    -- Wait: `∑ l, c l * A.1 i l = (A.1ᵀ *ᵥ c) i`, so multiplying by `((A⁻¹).1)ᵀ`:
    -- `∑ i, (A⁻¹).1 i j * (∑ l, c l * A.1 l i)` — no, `i` is the first index of `A.1`!
    -- So `∑ i, (∑ l, c l * A.1 i l) * (A⁻¹).1 j i` = `∑ l, c l * (∑ i, (A⁻¹).1 j i * A.1 i l)` = `c j`!
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ l : Fin r, ∑ i : Fin r, c l * A.1 i l * (A⁻¹).1 j i =
        c l * (((A⁻¹).1 * A.1) j l) := by
      intro l
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hmul' : (A⁻¹).1 * A.1 = 1 := congr_arg Units.val (inv_mul_cancel A)
    simp_rw [h2, hmul', Matrix.one_apply]
    simp
  rw [h1]
  simp [hzero]

/-- Empirical distribution commutes with any map: `empDist (f ∘ X) = pushforward f (empDist X)`. -/
lemma empDist_comp {m : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (X : Fin m → α) :
    empDist (f ∘ X) = pushforward f (empDist X) := by
  funext y
  unfold empDist pushforward
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast (by
    have h := Finset.card_eq_sum_card_fiberwise (f := X)
      (s := univ.filter fun r : Fin m => f (X r) = y)
      (t := univ.filter fun a : α => f a = y)
      (fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩)
    change (univ.filter fun r : Fin m => f (X r) = y).card = _
    rw [h]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1; ext r
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (mem_filter.mp ha).2, h⟩⟩)

/-- `tvDist` is invariant under pushforward by any equivalence `e : α ≃ β`. -/
lemma tvDist_pushforward_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P₁ P₂ : α → ℝ) :
    tvDist (pushforward e P₁) (pushforward e P₂) = tvDist P₁ P₂ := by
  unfold tvDist
  congr 1
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  have hp : ∀ P : α → ℝ, pushforward e P (e x) = P x := fun P => by
    unfold pushforward
    have hfilt : (univ.filter fun a : α => e a = e x) = {x} := by
      ext a; simp [e.injective.eq_iff]
    rw [hfilt, Finset.sum_singleton]
  rw [hp P₁, hp P₂]

/-- Every `A ∈ stabQ U z` preserves `IsTypicalWitness`. -/
lemma stabQ_preserves_typical {b m r : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    (p : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {δ : ℝ}
    {A : Matrix.GeneralLinearGroup (Fin r) 𝔽} (hA : A ∈ stabQ U z)
    {X : Fin m → QuotD U (r + 1)}
    (hX : IsTypicalWitness U m p r (minorityTilt U (r + 1) z) δ X) :
    IsTypicalWitness U m p r (minorityTilt U (r + 1) z) δ
      (fun row => glRightActD U A (X row)) := by
  obtain ⟨hstab_eq, _⟩ := lem_stabilizer hr U hd hz0 hz1
  obtain ⟨α, π, rfl⟩ := (hstab_eq A).mp hA
  have hact := glRightActD_permScaleGL U α π
  refine ⟨⟨?_, glRightActD_preserves_linIndep U (permScaleGL α π) hX.1.2⟩, ?_⟩
  · simp_rw [hact]
    exact permScaleAutD_preserves_feasible U p α π hX.1.1
  · have hQ_eq : pushforward (glRightActD U (permScaleGL α π)) (minorityTilt U (r + 1) z) =
        minorityTilt U (r + 1) z := (mem_filter.mp hA).2
    calc tvDist (empDist (fun row => glRightActD U (permScaleGL α π) (X row)))
          (minorityTilt U (r + 1) z)
        = tvDist (pushforward (glRightActD U (permScaleGL α π)) (empDist X))
            (pushforward (glRightActD U (permScaleGL α π)) (minorityTilt U (r + 1) z)) := by
          rw [hQ_eq]; exact congr_arg (fun f => tvDist f _) (empDist_comp _ X)
      _ = tvDist (empDist X) (minorityTilt U (r + 1) z) :=
          tvDist_pushforward_equiv (glRightActD U (permScaleGL α π)).toEquiv _ _
      _ ≤ δ := hX.2

/-- Minimum TV separation outside `Stab(Q_z)`:
`2 * δ < tvDist (A_* Q_z) Q_z` for all `A ∉ stabQ U z` implies `glRightActD U A ∘ X` is NOT typical. -/
lemma nonStabQ_not_typical {b m r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (p : ℝ) {z δ : ℝ}
    (hδ_sep : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ < tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z))
    {A : Matrix.GeneralLinearGroup (Fin r) 𝔽} (hA : A ∉ stabQ U z)
    {X : Fin m → QuotD U (r + 1)}
    (hX : IsTypicalWitness U m p r (minorityTilt U (r + 1) z) δ X) :
    ¬ IsTypicalWitness U m p r (minorityTilt U (r + 1) z) δ
      (fun row => glRightActD U A (X row)) := by
  intro hAX
  let Q := minorityTilt U (r + 1) z
  have h1 : tvDist (pushforward (glRightActD U A) Q) Q ≤
      tvDist (pushforward (glRightActD U A) Q) (pushforward (glRightActD U A) (empDist X)) +
      tvDist (pushforward (glRightActD U A) (empDist X)) Q :=
    tvDist_triangle _ _ _
  have h2 : tvDist (pushforward (glRightActD U A) Q) (pushforward (glRightActD U A) (empDist X)) =
      tvDist (empDist X) Q := by
    change tvDist (pushforward (glRightActD U A).toEquiv Q)
        (pushforward (glRightActD U A).toEquiv (empDist X)) = _
    rw [tvDist_pushforward_equiv, tvDist_comm]
  have h3 : empDist (fun row => glRightActD U A (X row)) = pushforward (glRightActD U A) (empDist X) :=
    empDist_comp _ X
  have h4 := hδ_sep A hA
  rw [h2, ← h3] at h1
  linarith [hX.2, hAX.2]

/-- Existence of a positive TV separation radius `δ_stab > 0` for `GL_r(𝔽) \ Stab(Q_z)`. -/
lemma exists_stab_sep_radius {b r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z : ℝ) :
    ∃ δ_stab > (0 : ℝ), ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ_stab < tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z) := by
  let S := (univ : Finset (Matrix.GeneralLinearGroup (Fin r) 𝔽)).filter fun A => A ∉ stabQ U z
  by_cases hS : S.Nonempty
  · let mval : ℝ := S.inf' hS fun A =>
      tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z)) (minorityTilt U (r + 1) z)
    have hmval_pos : 0 < mval := by
      rw [Finset.lt_inf'_iff]
      intro A hA
      have hne : pushforward (glRightActD U A) (minorityTilt U (r + 1) z) ≠
          minorityTilt U (r + 1) z := by
        intro heq
        have : A ∈ stabQ U z := mem_filter.mpr ⟨mem_univ A, heq⟩
        exact (mem_filter.mp hA).2 this
      obtain ⟨v, hv⟩ : ∃ v, pushforward (glRightActD U A) (minorityTilt U (r + 1) z) v ≠
          minorityTilt U (r + 1) z v := by
        by_contra h; push Not at h; exact hne (funext h)
      unfold tvDist
      apply mul_pos (by norm_num)
      exact Finset.sum_pos' (fun w _ => abs_nonneg _)
        ⟨v, mem_univ v, abs_pos.mpr (sub_ne_zero.mpr hv)⟩
    refine ⟨mval / 4, by linarith, fun A hA => ?_⟩
    have hle : mval ≤ tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z) :=
      Finset.inf'_le _ (mem_filter.mpr ⟨mem_univ A, hA⟩)
    linarith
  · refine ⟨1, one_pos, fun A hA => ?_⟩
    exfalso; exact hS ⟨A, mem_filter.mpr ⟨mem_univ A, hA⟩⟩

/-- For any fixed basis `B₀` of an `r`-subspace `S`, `IsHit` holds iff `∃ A ∈ GL_r, X_0 · A ∈ 𝒲'_m(δ)`. -/
lemma isHit_iff_exists_gl {b k m r : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (p : ℝ)
    (Q : QuotD U (r + 1) → ℝ) (δ : ℝ) (G : RandLinMap U k m)
    {S : Submodule 𝔽 (Fin k → 𝔽)} (B₀ : Basis (Fin r) 𝔽 S) :
    IsHit U p Q δ G S ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
        IsTypicalWitness U m p r Q δ
          (fun row => glRightActD U A (basisImgD U G (fun j => (B₀ j : Fin k → 𝔽)) row)) := by
  constructor
  · rintro ⟨B, hB⟩
    -- Change-of-basis matrix `A ∈ GL_r(𝔽)` expressing `B` in terms of `B₀`
    let f : S ≃ₗ[𝔽] S := B₀.equiv B (Equiv.refl (Fin r))
    let A_mat : Matrix (Fin r) (Fin r) 𝔽 := LinearMap.toMatrix B₀ B₀ f.toLinearMap
    let A_inv : Matrix (Fin r) (Fin r) 𝔽 := LinearMap.toMatrix B₀ B₀ f.symm.toLinearMap
    have hmul1 : A_mat * A_inv = 1 := by
      rw [← LinearMap.toMatrix_comp B₀ B₀ B₀, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
    have hmul2 : A_inv * A_mat = 1 := by
      rw [← LinearMap.toMatrix_comp B₀ B₀ B₀, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
    let A : Matrix.GeneralLinearGroup (Fin r) 𝔽 := ⟨A_mat, A_inv, hmul1, hmul2⟩
    refine ⟨A, ?_⟩
    have hB_eq : (fun j => (B j : Fin k → 𝔽)) =
        tupleRightAct (fun j => (B₀ j : Fin k → 𝔽)) A.1 := by
      funext j
      have h1 : B j = f (B₀ j) := by simp [f]
      have h2 : f (B₀ j) = ∑ i : Fin r, A_mat i j • B₀ i := by
        have hrepr := (B₀.sum_repr (f (B₀ j))).symm
        convert hrepr using 1
        apply Finset.sum_congr rfl; intro i _
        simp [A_mat, LinearMap.toMatrix_apply]
      rw [h1, h2]
      change (∑ i : Fin r, A_mat i j • B₀ i : S).1 = ∑ i : Fin r, A_mat i j • (B₀ i : Fin k → 𝔽)
      simp [Submodule.coe_sum, SetLike.val_smul]
    rw [hB_eq, basisImgD_tupleRightAct] at hB
    exact hB
  · rintro ⟨A, hA⟩
    -- Construct the basis `B j = ∑ i, A i j • B₀ i`
    let f_lin : S →ₗ[𝔽] S := Matrix.toLin B₀ B₀ A.1
    let g_lin : S →ₗ[𝔽] S := Matrix.toLin B₀ B₀ (A⁻¹).1
    have hfg : f_lin.comp g_lin = LinearMap.id := by
      rw [← Matrix.toLin_mul, show A.1 * (A⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel A),
        Matrix.toLin_one]
    have hgf : g_lin.comp f_lin = LinearMap.id := by
      rw [← Matrix.toLin_mul, show (A⁻¹).1 * A.1 = 1 from congr_arg Units.val (inv_mul_cancel A),
        Matrix.toLin_one]
    let f : S ≃ₗ[𝔽] S := LinearEquiv.ofLinearMap f_lin g_lin hfg hgf
    let B : Basis (Fin r) 𝔽 S := B₀.map f
    refine ⟨B, ?_⟩
    have hB_eq : (fun j => (B j : Fin k → 𝔽)) =
        tupleRightAct (fun j => (B₀ j : Fin k → 𝔽)) A.1 := by
      funext j
      have h1 : B j = f (B₀ j) := by simp [B]
      have h2 : f (B₀ j) = ∑ i : Fin r, A.1 i j • B₀ i := by
        change Matrix.toLin B₀ B₀ A.1 (B₀ j) = _
        rw [Matrix.toLin_apply]
        simp [Matrix.mulVec, dotProduct, B₀.repr_self, Finsupp.single_apply]
      rw [h1, h2]
      simp [tupleRightAct, Submodule.coe_sum, SetLike.val_smul]
    rw [hB_eq, basisImgD_tupleRightAct]
    exact hA

/-- For any hit `S` with fixed basis `B₀`, the number of `A ∈ GL_r(𝔽)` with
`glRightActD U A ∘ basisImgD U G B₀ ∈ 𝒲'_m(δ)` is EXACTLY `(q - 1) * (r + 1)!`. -/
lemma hit_gl_count_eq {b k m r : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    (p : ℝ) {z δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hδ_sep : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ < tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z))
    (G : RandLinMap U k m) {S : Submodule 𝔽 (Fin k → 𝔽)} (B₀ : Basis (Fin r) 𝔽 S)
    (hhit : IsHit U p (minorityTilt U (r + 1) z) δ G S) :
    (univ.filter fun A : Matrix.GeneralLinearGroup (Fin r) 𝔽 =>
      IsTypicalWitness U m p r (minorityTilt U (r + 1) z) δ
        (fun row => glRightActD U A (basisImgD U G (fun j => (B₀ j : Fin k → 𝔽)) row))).card =
      (Fintype.card 𝔽 - 1) * Nat.factorial (r + 1) := by
  obtain ⟨A₀, hA₀⟩ := (isHit_iff_exists_gl U p (minorityTilt U (r + 1) z) δ G B₀).mp hhit
  obtain ⟨_, hstab_card⟩ := lem_stabilizer hr U hd hz0 hz1
  rw [← hstab_card]
  let X₀ : Fin m → QuotD U (r + 1) :=
    fun row => glRightActD U A₀ (basisImgD U G (fun j => (B₀ j : Fin k → 𝔽)) row)
  have hcomp : ∀ (A₁ A₂ : Matrix.GeneralLinearGroup (Fin r) 𝔽) (v : QuotD U (r + 1)),
      glRightActD U (A₁ * A₂) v = glRightActD U A₂ (glRightActD U A₁ v) := by
    intro A₁ A₂ v
    unfold glRightActD
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    congr 1; funext j; apply Subtype.ext; funext coord
    change (∑ i : Fin r, (A₁.1 * A₂.1) i j • quotDEquiv U r v i).1 coord =
      (∑ l : Fin r, A₂.1 l j • ∑ i : Fin r, A₁.1 i l • quotDEquiv U r v i).1 coord
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro l _; ring
  refine Finset.card_nbij (fun A => A₀⁻¹ * A) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hA
    by_contra hnot
    have hbad := nonStabQ_not_typical U p hδ_sep hnot hA₀
    apply hbad
    have heq : (fun row => glRightActD U (A₀⁻¹ * A) (X₀ row)) =
        (fun row => glRightActD U A (basisImgD U G (fun j => (B₀ j : Fin k → 𝔽)) row)) := by
      funext row
      dsimp only [X₀]
      rw [← hcomp A₀ (A₀⁻¹ * A), ← mul_assoc, mul_inv_cancel, one_mul]
    rw [heq]; exact hA
  · intro A₁ _ A₂ _ h
    exact mul_left_cancel h
  · intro C hC
    simp only [Finset.mem_coe] at hC
    refine ⟨A₀ * C, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    have heq : (fun row => glRightActD U (A₀ * C) (basisImgD U G (fun j => (B₀ j : Fin k → 𝔽)) row)) =
        (fun row => glRightActD U C (X₀ row)) := by
      funext row; dsimp only [X₀]; exact hcomp A₀ C _
    rw [heq]
    exact stabQ_preserves_typical hr U hd p hz0 hz1 hC hA₀

/-! ### Proposition 3, Part 1: Exact `u₀` Formula and Direct-Sum Matching -/

/-- Exact single-subspace hit probability `u₀ = (|GL_r| / ((q - 1)(r + 1)!)) W'_m q^{-d m r}`. -/
def hitProbU0 {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (r : ℕ)
    (Q : QuotD U (r + 1) → ℝ) (δ : ℝ) : ℝ :=
  (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
      (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ)) *
    (typicalWitnessCount U m p r Q δ : ℝ) *
    ((Fintype.card 𝔽 : ℝ) ^ (-(Module.finrank 𝔽 U * m * r : ℕ) : ℤ))

/-- **Proposition 3, Part 1a**: For every `r`-subspace `S ≤ 𝔽^k`,
`Pr_G[IsHit G S] = hitProbU0 U m p r Q δ` (independent of `k` and `S`). -/
theorem hit_prob_eq_u0 {b k m r : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    (p : ℝ) {z δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hδ_sep : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ < tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z))
    {S : Submodule 𝔽 (Fin k → 𝔽)} (hS : Module.finrank 𝔽 S = r) :
    (∑ G : RandLinMap U k m,
      if IsHit U p (minorityTilt U (r + 1) z) δ G S then unifRandLinMap U k m G else 0) =
      hitProbU0 U m p r (minorityTilt U (r + 1) z) δ := by
  let Q := minorityTilt U (r + 1) z
  let B₀ : Basis (Fin r) 𝔽 S := Module.finBasisOfFinrankEq 𝔽 S hS
  have hB₀_li : LinearIndependent 𝔽 (fun j : Fin r => (B₀ j : Fin k → 𝔽)) :=
    B₀.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hstab_pos : (0 : ℝ) < (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ)) := by
    have h1 : 0 < Fintype.card 𝔽 - 1 := by omega
    have h2 : 0 < Nat.factorial (r + 1) := Nat.factorial_pos _
    positivity
  -- Double count `(G, A)` with `glRightActD U A ∘ basisImgD U G B₀ ∈ 𝒲'_m(δ)`
  have hdouble : (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ)) *
      (∑ G : RandLinMap U k m, if IsHit U p Q δ G S then unifRandLinMap U k m G else 0) =
      ∑ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
        ∑ G : RandLinMap U k m,
          if IsTypicalWitness U m p r Q δ
              (fun row => glRightActD U A (basisImgD U G (fun j => (B₀ j : Fin k → 𝔽)) row))
          then unifRandLinMap U k m G else 0 := by
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hhit : IsHit U p Q δ G S
    · rw [if_pos hhit]
      have hcnt := hit_gl_count_eq hr U hd p hz0 hz1 hδ_sep G B₀ hhit
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt, Nat.cast_mul]
    · rw [if_neg hhit, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro A _
      rw [if_neg]
      intro htyp
      exact hhit ((isHit_iff_exists_gl U p Q δ G B₀).mpr ⟨A, htyp⟩)
  -- For each `A ∈ GL_r`, the inner sum over `G` equals `W'_m(δ) / q^{d m r}` by `unif_eval_linIndep`
  have hinner : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
      (∑ G : RandLinMap U k m,
        if IsTypicalWitness U m p r Q δ
            (fun row => glRightActD U A (basisImgD U G (fun j => (B₀ j : Fin k → 𝔽)) row))
        then unifRandLinMap U k m G else 0) =
        (typicalWitnessCount U m p r Q δ : ℝ) *
          ((Fintype.card 𝔽 : ℝ) ^ (-(Module.finrank 𝔽 U * m * r : ℕ) : ℤ)) := by
    intro A
    let Φ : (Fin r → Fin m → U) → Prop := fun Y =>
      IsTypicalWitness U m p r Q δ
        (fun row => glRightActD U A ((quotDEquiv U r).symm (fun j => Y j row)))
    have heq := unif_eval_linIndep U (fun j => (B₀ j : Fin k → 𝔽)) hB₀_li Φ
    change (∑ G : RandLinMap U k m, if Φ (fun j => G (B₀ j : Fin k → 𝔽))
        then unifRandLinMap U k m G else 0) = _
    rw [heq]
    -- The bijection `Y ↦ (row ↦ glRightActD U A ((quotDEquiv U r).symm (fun j => Y j row)))`
    -- shows `(univ.filter Φ).card = typicalWitnessCount U m p r Q δ`
    have hcard : (univ.filter Φ).card = typicalWitnessCount U m p r Q δ := by
      unfold typicalWitnessCount
      refine Finset.card_nbij
        (fun Y row => glRightActD U A ((quotDEquiv U r).symm (fun j => Y j row))) ?_ ?_ ?_
      · intro Y hY
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hY ⊢
        exact hY
      · intro Y₁ _ Y₂ _ h
        funext j row
        have hrow := congr_fun h row
        have h1 := (glRightActD U A).injective hrow
        have h2 := (quotDEquiv U r).symm.injective h1
        exact congr_fun h2 j
      · intro X hX
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hX
        let Y : Fin r → Fin m → U := fun j row => quotDEquiv U r ((glRightActD U A).symm (X row)) j
        refine ⟨Y, ?_, ?_⟩
        · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Φ, Y]
          have hEq : (fun row => glRightActD U A ((quotDEquiv U r).symm fun j =>
              (quotDEquiv U r) ((glRightActD U A).symm (X row)) j)) = X := by
            funext row; simp
          rw [hEq]; exact hX
        · funext row; dsimp only [Y]; simp
    rw [hcard, card_block_U, ← pow_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdouble
  unfold hitProbU0
  apply mul_left_cancel₀ hstab_pos.ne'
  rw [hdouble]
  dsimp only [Q]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hstab_pos.ne']

/-- **Proposition 3, Part 1b (Direct-Sum Matching for `ℐ`)**:
For every direct subfamily `ℱ ⊆ rSubspaces 𝔽 k r`,
`Pr_G[∀ T ∈ ℱ, IsHit G T] = (hitProbU0 U m p r Q δ) ^ ℱ.card`. -/
theorem hit_direct_sum_matching {b k m r : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    (p : ℝ) {z δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hδ_sep : ∀ A : Matrix.GeneralLinearGroup (Fin r) 𝔽, A ∉ stabQ U z →
      2 * δ < tvDist (pushforward (glRightActD U A) (minorityTilt U (r + 1) z))
        (minorityTilt U (r + 1) z))
    {ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))}
    (hℱ_dim : ∀ T ∈ ℱ, Module.finrank 𝔽 T = r)
    (hℱ_dir : IsDirectSubfamily r ℱ) :
    (∑ G : RandLinMap U k m,
      if ∀ T ∈ ℱ, IsHit U p (minorityTilt U (r + 1) z) δ G T
      then unifRandLinMap U k m G else 0) =
      (hitProbU0 U m p r (minorityTilt U (r + 1) z) δ) ^ ℱ.card := by
  let Q := minorityTilt U (r + 1) z
  let l := ℱ.card
  -- Index `ℱ` by `e : Fin l ≃ ℱ`
  let e : Fin l ≃ {T : Submodule 𝔽 (Fin k → 𝔽) // T ∈ ℱ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe ℱ)).symm
  -- Choose a basis `B_i` of `e i` for each `i : Fin l`
  let B : ∀ i : Fin l, Basis (Fin r) 𝔽 (e i).1 :=
    fun i => Module.finBasisOfFinrankEq 𝔽 (e i).1 (hℱ_dim (e i).1 (e i).2)
  -- Concatenate into a single tuple `v : Fin (l * r) → (Fin k → 𝔽)` via `finProdFinEquiv`
  let v : Fin (l * r) → (Fin k → 𝔽) := fun idx =>
    let ij := finProdFinEquiv.symm idx
    (B ij.1 ij.2 : Fin k → 𝔽)
  -- Prove `v` is linearly independent using `IsDirectSubfamily r ℱ` (dimension counting!)
  have hv_li : LinearIndependent 𝔽 v := by
    have hspan_le : Submodule.span 𝔽 (Set.range v) ≤ ℱ.sup id := by
      rw [Submodule.span_le]
      rintro x ⟨idx, rfl⟩
      let ij := finProdFinEquiv.symm idx
      exact (Finset.le_sup (f := id) (e ij.1).2) (B ij.1 ij.2).2
    have hsup_le : ℱ.sup id ≤ Submodule.span 𝔽 (Set.range v) := by
      rw [Finset.sup_le_iff]
      intro T hT
      let i := e.symm ⟨T, hT⟩
      have hi : (e i).1 = T := congr_arg Subtype.val (e.apply_symm_apply ⟨T, hT⟩)
      rw [← hi]
      intro x hx
      have hx_eq : x = ∑ j : Fin r, (B i).repr ⟨x, hx⟩ j • (B i j : Fin k → 𝔽) := by
        change (⟨x, hx⟩ : (e i).1).1 = _
        conv_lhs => rw [← (B i).sum_repr ⟨x, hx⟩]
        simp only [Submodule.coe_sum, SetLike.val_smul]
      rw [hx_eq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨finProdFinEquiv (i, j), ?_⟩
      dsimp only [v]; rw [Equiv.symm_apply_apply]
    have hspan_eq : Submodule.span 𝔽 (Set.range v) = ℱ.sup id := le_antisymm hspan_le hsup_le
    have hfr : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range v)) = l * r := by
      rw [hspan_eq, hℱ_dir, mul_comm]
    -- A family of `l * r` vectors whose span has finrank `l * r` is linearly independent
    have hcard_eq : Fintype.card (Fin (l * r)) = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range v)) := by
      rw [Fintype.card_fin, hfr]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hcard_eq
  -- Express `∀ T ∈ ℱ, IsHit G T` as a product predicate on `Fin (l * r) → Fin m → U`
  let singleHit : (Fin r → Fin m → U) → Prop := fun Y =>
    ∃ A : Matrix.GeneralLinearGroup (Fin r) 𝔽,
      IsTypicalWitness U m p r Q δ
        (fun row => glRightActD U A ((quotDEquiv U r).symm (fun j => Y j row)))
  let Φ : (Fin (l * r) → Fin m → U) → Prop := fun Y =>
    ∀ i : Fin l, singleHit (fun j => Y (finProdFinEquiv (i, j)))
  have hiff : ∀ G : RandLinMap U k m,
      (∀ T ∈ ℱ, IsHit U p Q δ G T) ↔ Φ (fun idx => G (v idx)) := by
    intro G
    constructor
    · intro hall i
      have hhit := hall (e i).1 (e i).2
      rw [isHit_iff_exists_gl U p Q δ G (B i)] at hhit
      rcases hhit with ⟨A, hA⟩
      refine ⟨A, ?_⟩
      have hEq : (fun row => glRightActD U A ((quotDEquiv U r).symm fun j => G (v (finProdFinEquiv (i, j))) row)) =
          (fun row => glRightActD U A (basisImgD U G (fun j => (B i j : Fin k → 𝔽)) row)) := by
        funext row; unfold basisImgD; congr 2; funext j; dsimp only [v]; rw [Equiv.symm_apply_apply]
      rw [hEq]; exact hA
    · intro hΦ T hT
      let i := e.symm ⟨T, hT⟩
      have hi : (e i).1 = T := congr_arg Subtype.val (e.apply_symm_apply ⟨T, hT⟩)
      rw [← hi, isHit_iff_exists_gl U p Q δ G (B i)]
      rcases hΦ i with ⟨A, hA⟩
      refine ⟨A, ?_⟩
      have hEq : (fun row => glRightActD U A (basisImgD U G (fun j => (B i j : Fin k → 𝔽)) row)) =
          (fun row => glRightActD U A ((quotDEquiv U r).symm fun j => G (v (finProdFinEquiv (i, j))) row)) := by
        funext row; unfold basisImgD; congr 2; funext j; dsimp only [v]; rw [Equiv.symm_apply_apply]
      rw [hEq]; exact hA
  have hsum_eq : (∑ G : RandLinMap U k m, if ∀ T ∈ ℱ, IsHit U p Q δ G T then unifRandLinMap U k m G else 0) =
      ((univ.filter Φ).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ (l * r)) := by
    refine (Finset.sum_congr rfl fun G _ => if_congr (hiff G) rfl rfl).trans ?_
    convert unif_eval_linIndep U v hv_li Φ
  change (∑ G : RandLinMap U k m, if ∀ T ∈ ℱ, IsHit U p Q δ G T
      then unifRandLinMap U k m G else 0) = _
  rw [hsum_eq]
  -- Count `univ.filter Φ` as `(univ.filter singleHit).card ^ l`
  have hcard_prod : (univ.filter Φ).card = (univ.filter singleHit).card ^ l := by
    let eqv : (Fin (l * r) → Fin m → U) ≃ (Fin l → (Fin r → Fin m → U)) :=
      { toFun := fun Y i j => Y (finProdFinEquiv (i, j))
        invFun := fun Z idx => Z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        left_inv := fun Y => by funext idx; dsimp only; rw [Equiv.apply_symm_apply]
        right_inv := fun Z => by funext i j; dsimp only; rw [Equiv.symm_apply_apply] }
    have hbij : (univ.filter Φ).card =
        (Fintype.piFinset fun _ : Fin l => univ.filter singleHit).card := by
      refine Finset.card_nbij eqv ?_ ?_ ?_
      · intro Y hY
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Fintype.mem_piFinset] at hY ⊢
        exact hY
      · intro Y₁ _ Y₂ _ h; exact eqv.injective h
      · intro Z hZ
        refine ⟨eqv.symm Z, ?_, eqv.apply_symm_apply Z⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Fintype.mem_piFinset] at hZ ⊢
        intro i
        have hEq : (fun j => eqv.symm Z (finProdFinEquiv (i, j))) = Z i := by
          funext j
          change Z (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
              (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = Z i j
          rw [Equiv.symm_apply_apply]
        rw [hEq]; exact hZ i
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hl0 : l = 0
  · rw [hcard_prod, Nat.cast_pow, mul_comm l r, pow_mul, ← div_pow]
    change (((univ.filter singleHit).card : ℝ) / (Fintype.card (Fin m → U) : ℝ) ^ r) ^ l =
      (hitProbU0 U m p r Q δ) ^ l
    simp [hl0]
  · have hsingle_eq : ((univ.filter singleHit).card : ℝ) / ((Fintype.card (Fin m → U) : ℝ) ^ r) =
        hitProbU0 U m p r Q δ := by
      let S₀ := (e ⟨0, Nat.pos_of_ne_zero hl0⟩).1
      have hS₀ : Module.finrank 𝔽 S₀ = r := hℱ_dim S₀ (e ⟨0, Nat.pos_of_ne_zero hl0⟩).2
      have h1 := hit_prob_eq_u0 (m := m) hr U hd p hz0 hz1 hδ_sep hS₀
      let B₀ := B ⟨0, Nat.pos_of_ne_zero hl0⟩
      have hB₀_li : LinearIndependent 𝔽 (fun j : Fin r => (B₀ j : Fin k → 𝔽)) :=
        B₀.linearIndependent.map' S₀.subtype (Submodule.ker_subtype S₀)
      have h2 : ∀ G : RandLinMap U k m,
          IsHit U p Q δ G S₀ ↔ singleHit (fun j => G (B₀ j : Fin k → 𝔽)) :=
        fun G => isHit_iff_exists_gl U p Q δ G B₀
      rw [← h1]
      symm
      refine (Finset.sum_congr rfl fun G _ => if_congr (h2 G) rfl rfl).trans ?_
      convert unif_eval_linIndep U (fun j => (B₀ j : Fin k → 𝔽)) hB₀_li singleHit
    rw [hcard_prod, Nat.cast_pow, mul_comm l r, pow_mul, ← div_pow]
    change (((univ.filter singleHit).card : ℝ) / (Fintype.card (Fin m → U) : ℝ) ^ r) ^ l =
      (hitProbU0 U m p r Q δ) ^ l
    rw [hsingle_eq]

/-! ### Independent Bernoulli Comparison Process `ℐ̃` -/

/-- State space of the i.i.d. `Bern(u₀)` comparison process indexed by `ℳ`. -/
abbrev BernSpace {k : ℕ} (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽))) :=
  {S : Submodule 𝔽 (Fin k → 𝔽) // S ∈ ℳ} → Bool

/-- Product Bernoulli distribution `∏_{S ∈ ℳ} u₀^{ω_S} (1 - u₀)^{1 - ω_S}`. -/
def bernProb {k : ℕ} (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽))) (u₀ : ℝ) :
    BernSpace ℳ → ℝ :=
  fun ω => ∏ S : {S // S ∈ ℳ}, if ω S then u₀ else 1 - u₀

/-- Indicator `ℐ̃_S(ω) := (S ∈ ℳ ∧ ω S = true)`. -/
def bernHit {k : ℕ} (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽)))
    (S : Submodule 𝔽 (Fin k → 𝔽)) (ω : BernSpace ℳ) : Prop :=
  ∃ h : S ∈ ℳ, ω ⟨S, h⟩ = true

lemma bernProb_isProbDist {k : ℕ} (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽)))
    {u₀ : ℝ} (hu0 : 0 ≤ u₀) (hu1 : u₀ ≤ 1) :
    IsProbDist (bernProb ℳ u₀) := by
  constructor
  · intro ω; unfold bernProb
    exact Finset.prod_nonneg fun S _ => by split_ifs <;> linarith
  · unfold bernProb
    have h := (Fintype.prod_sum (fun (_ : {S // S ∈ ℳ}) (b : Bool) => if b then u₀ else 1 - u₀)).symm
    rw [h]
    apply Finset.prod_eq_one
    intro S _
    simp [Fintype.sum_bool]

lemma bernProb_void {k : ℕ} (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽))) (u₀ : ℝ) :
    (∑ ω : BernSpace ℳ, if ∀ S ∈ ℳ, ¬ bernHit ℳ S ω then bernProb ℳ u₀ ω else 0) =
      (1 - u₀) ^ ℳ.card := by
  let ω₀ : BernSpace ℳ := fun _ => false
  have huniq : ∀ ω : BernSpace ℳ, (∀ S ∈ ℳ, ¬ bernHit ℳ S ω) ↔ ω = ω₀ := by
    intro ω
    constructor
    · intro hall; funext ⟨S, hS⟩
      cases h : ω ⟨S, hS⟩
      · rfl
      · exfalso; exact hall S hS ⟨hS, h⟩
    · rintro rfl S hS ⟨_, h⟩; simp [ω₀] at h
  simp_rw [huniq]
  rw [Finset.sum_ite_eq' univ ω₀, if_pos (mem_univ ω₀)]
  unfold bernProb
  simp [ω₀, Finset.prod_const, Fintype.card_coe]

/-- Exact product probability for any subset `ℱ ⊆ ℳ` under `bernProb ℳ u₀`. -/
lemma bernProb_subset {k : ℕ} (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽)))
    {u₀ : ℝ} (ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))) (hℱ : ℱ ⊆ ℳ) :
    (∑ ω : BernSpace ℳ, if ∀ T ∈ ℱ, bernHit ℳ T ω then bernProb ℳ u₀ ω else 0) =
      u₀ ^ ℱ.card := by
  let f : {S // S ∈ ℳ} → Bool → ℝ := fun S b =>
    if S.1 ∈ ℱ then (if b then u₀ else 0) else (if b then u₀ else 1 - u₀)
  have hsum_eq : (∑ ω : BernSpace ℳ, if ∀ T ∈ ℱ, bernHit ℳ T ω then bernProb ℳ u₀ ω else 0) =
      ∑ ω : BernSpace ℳ, ∏ S : {S // S ∈ ℳ}, f S (ω S) := by
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hall : ∀ T ∈ ℱ, bernHit ℳ T ω
    · rw [if_pos hall]; unfold bernProb
      apply Finset.prod_congr rfl; intro S _
      by_cases hSF : S.1 ∈ ℱ
      · rcases hall S.1 hSF with ⟨hSM, htrue⟩
        have hEq : (⟨S.1, hSM⟩ : {S // S ∈ ℳ}) = S := Subtype.ext rfl
        rw [hEq] at htrue
        simp [f, hSF, htrue]
      · simp [f, hSF]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨T, hT, hnot⟩
      have hTM : T ∈ ℳ := hℱ hT
      have hfalse : ω ⟨T, hTM⟩ = false := by
        cases h : ω ⟨T, hTM⟩
        · rfl
        · exfalso; exact hnot ⟨hTM, h⟩
      symm
      exact Finset.prod_eq_zero (mem_univ ⟨T, hTM⟩) (by simp [f, hT, hfalse])
  rw [hsum_eq, ← Fintype.prod_sum]
  have hfactor : ∀ S : {S // S ∈ ℳ}, ∑ b : Bool, f S b = if S.1 ∈ ℱ then u₀ else 1 := by
    intro S; simp only [Fintype.sum_bool, f]
    by_cases h : S.1 ∈ ℱ <;> simp [h]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  refine Finset.card_nbij (fun S => S.1) ?_ ?_ ?_
  · intro S hS; exact (mem_filter.mp hS).2
  · intro S₁ _ S₂ _ h; exact Subtype.ext h
  · intro T hT
    exact ⟨⟨T, hℱ hT⟩, by simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]; exact hT, rfl⟩

/-! ### Subspace Overlap Counting -/

/-- Number of `r`-subspaces `S ≤ 𝔽^k` with `dim(S ∩ V) = j` (where `dim V = dV`) is at most
`q^{dV * j + k * (r - j)}`. -/
lemma card_rSubspaces_overlap_le {k r j : ℕ} (hj : j ≤ r)
    (V : Submodule 𝔽 (Fin k → 𝔽)) :
    (((rSubspaces 𝔽 k r).filter fun S => Module.finrank 𝔽 ↥(S ⊓ V) = j).card : ℝ) ≤
      (Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V * j + k * (r - j)) := by
  let Tset := (rSubspaces 𝔽 k r).filter fun S => Module.finrank 𝔽 ↥(S ⊓ V) = j
  -- Every `S ∈ Tset` has an ordered pair `(u, w) ∈ (Fin j → V) × (Fin (r - j) → (Fin k → 𝔽))`
  -- whose span is `S`!
  have hex_rep : ∀ S ∈ Tset, ∃ p : (Fin j → V) × (Fin (r - j) → (Fin k → 𝔽)),
      Submodule.span 𝔽 (Set.range (fun i => (p.1 i : Fin k → 𝔽))) ⊔
        Submodule.span 𝔽 (Set.range p.2) = S := by
    intro S hS
    have hS_dim : Module.finrank 𝔽 S = r := (mem_filter.mp (mem_filter.mp hS).1).2
    have hinf_dim : Module.finrank 𝔽 ↥(S ⊓ V) = j := (mem_filter.mp hS).2
    let W₀ : Submodule 𝔽 S := (S ⊓ V).comap S.subtype
    have hW₀_dim : Module.finrank 𝔽 W₀ = j := by
      have hmap : W₀.map S.subtype = S ⊓ V := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
      rw [← hinf_dim, ← hmap, ← LinearMap.range_domRestrict]
      exact (LinearEquiv.ofInjective (S.subtype.domRestrict W₀) (by
        intro a b hab; exact Subtype.ext (Subtype.ext hab))).finrank_eq
    obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl W₀
    have hW₁_dim : Module.finrank 𝔽 W₁ = r - j := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
      rw [hW₁.sup_eq_top, hW₁.inf_eq_bot, finrank_top, finrank_bot, add_zero, hS_dim, hW₀_dim] at h1
      omega
    letI : Module.Free 𝔽 W₀ := Module.Free.of_divisionRing 𝔽 W₀
    letI : Module.Free 𝔽 W₁ := Module.Free.of_divisionRing 𝔽 W₁
    let b₀ : Basis (Fin j) 𝔽 W₀ := Module.finBasisOfFinrankEq 𝔽 W₀ hW₀_dim
    let b₁ : Basis (Fin (r - j)) 𝔽 W₁ := Module.finBasisOfFinrankEq 𝔽 W₁ hW₁_dim
    let u : Fin j → V := fun i => ⟨((b₀ i : W₀) : S).1, ((b₀ i).2 : ((b₀ i : W₀) : S).1 ∈ S ⊓ V).2⟩
    let w : Fin (r - j) → (Fin k → 𝔽) := fun i => ((b₁ i : W₁) : S).1
    refine ⟨(u, w), ?_⟩
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ((b₀ i : W₀) : S).2
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ((b₁ i : W₁) : S).2
    · intro x hx
      have htop : (⟨x, hx⟩ : S) ∈ W₀ ⊔ W₁ := by rw [hW₁.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨a, ha, c, hc, hac⟩
      have hx_eq : x = a.1 + c.1 := by simpa using congr_arg Subtype.val hac.symm
      rw [hx_eq]
      refine Submodule.add_mem_sup ?_ ?_
      · have ha_eq : a.1 = ∑ i : Fin j, b₀.repr ⟨a, ha⟩ i • (u i : Fin k → 𝔽) := by
          change ((⟨a, ha⟩ : W₀).1 : S).1 = _
          conv_lhs => rw [← b₀.sum_repr ⟨a, ha⟩]
          simp only [u, Submodule.coe_sum, SetLike.val_smul]
        rw [ha_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · have hc_eq : c.1 = ∑ i : Fin (r - j), b₁.repr ⟨c, hc⟩ i • w i := by
          change ((⟨c, hc⟩ : W₁).1 : S).1 = _
          conv_lhs => rw [← b₁.sum_repr ⟨c, hc⟩]
          simp only [w, Submodule.coe_sum, SetLike.val_smul]
        rw [hc_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- The map `(u, w) ↦ span u ⊔ span w` surjects onto `Tset`
  let mapUW : (Fin j → V) × (Fin (r - j) → (Fin k → 𝔽)) → Submodule 𝔽 (Fin k → 𝔽) :=
    fun p => Submodule.span 𝔽 (Set.range (fun i => (p.1 i : Fin k → 𝔽))) ⊔
      Submodule.span 𝔽 (Set.range p.2)
  have hsub : Tset ⊆ univ.image mapUW := by
    intro S hS
    rcases hex_rep S hS with ⟨p, hp⟩
    exact mem_image.mpr ⟨p, mem_univ p, hp⟩
  have hcard_le : Tset.card ≤ Fintype.card ((Fin j → V) × (Fin (r - j) → (Fin k → 𝔽))) :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hcard_rhs : (Fintype.card ((Fin j → V) × (Fin (r - j) → (Fin k → 𝔽))) : ℝ) =
      (Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 V * j + k * (r - j)) := by
    have hV : Fintype.card V = (Fintype.card 𝔽) ^ Module.finrank 𝔽 V :=
      Module.card_eq_pow_finrank (K := 𝔽) (V := V)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hV,
      ← pow_mul, ← pow_add, Nat.cast_mul, Nat.cast_pow]
  rw [← hcard_rhs]
  exact_mod_cast hcard_le

/-- Conditional intersection bound for the i.i.d. `Bern(u₀)` comparison process `ℐ̃`. -/
lemma bern_cond_inter_bound {b r : ℕ} (hr : 2 ≤ r)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    (p : ℝ) {z δ H : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hH_lt : H < (Module.finrank 𝔽 U : ℝ) * (r : ℝ))
    {C₁ : ℝ} {m₀ : ℕ} (hC₁ : 0 < C₁) (hm₀ : 1 ≤ m₀)
    (hW'_upper : ∀ m ≥ m₀,
      (typicalWitnessCount U m p r (minorityTilt U (r + 1) z) δ : ℝ) ≤
        C₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) *
          (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) r)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ C : ℝ, ∃ m₁ : ℕ, m₀ ≤ m₁ ∧ ∀ m ≥ m₁, ∀ k : ℕ,
      r ≤ k → (k : ℝ) ≤ (m : ℝ) * ((Module.finrank 𝔽 U : ℝ) - H / (r : ℝ)) +
          (parityExp (Fintype.card 𝔽) r / (r : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) +
          C * logq (Fintype.card 𝔽) (m : ℝ) →
      let ℳ := rSubspaces 𝔽 k r
      let u₀ := hitProbU0 U m p r (minorityTilt U (r + 1) z) δ
      ∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ → ℱ.Nonempty →
        (∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
          ∑ ω : BernSpace ℳ, if bernHit ℳ S ω ∧ ∀ T ∈ ℱ, bernHit ℳ T ω
            then bernProb ℳ u₀ ω else 0) ≤
          Real.exp (-η₀ * (m : ℝ)) * ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card * u₀ ^ ℱ.card := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hq_gt1 : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast (show 1 < Fintype.card 𝔽 by omega)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  let d : ℕ := Module.finrank 𝔽 U
  let a : ℝ := parityExp (Fintype.card 𝔽) r
  have hr_pos : (0 : ℝ) < r := by positivity
  have hmargin : 0 < (d : ℝ) - H / (r : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hr_pos]; exact hH_lt
  -- Choose `η₀ = ((d - H/r) * log q) / 2 > 0`
  let η₀ : ℝ := ((d : ℝ) - H / (r : ℝ)) * Real.log (Fintype.card 𝔽 : ℝ) / 2
  have hη₀_pos : 0 < η₀ := by positivity
  refine ⟨η₀, hη₀_pos, ?_⟩
  intro C
  -- Constant prefactor `C_pref = r * (|GL_r| / ((q-1)(r+1)!)) * C₁`
  let C_pref : ℝ := (r : ℝ) *
    ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
      (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ))) * C₁
  have hC_pref_pos : 0 < C_pref := by
    have h1 : 0 < Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) := Fintype.card_pos_iff.mpr ⟨1⟩
    have h2 : 0 < Fintype.card 𝔽 - 1 := by omega
    have h3 : 0 < Nat.factorial (r + 1) := Nat.factorial_pos _
    positivity
  -- For large `m`, `C_pref * m^{max 0 (r * (a / r + |C|) - a)} * exp(-2 η₀ m) ≤ exp(-η₀ m)`
  let powE : ℝ := max 0 ((r : ℝ) * (a / (r : ℝ) + |C|) - a)
  have htend : Filter.Tendsto (fun m : ℕ => C_pref * (m : ℝ) ^ powE * Real.exp (-η₀ * (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ powE * Real.exp (-η₀ * x)) Filter.atTop (nhds 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero powE η₀ hη₀_pos
      simpa [neg_mul] using this
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul C_pref
    simpa [mul_assoc] using h2
  obtain ⟨m₂, hm₂⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
  refine ⟨max m₀ (max m₂ 2), le_max_left _ _, ?_⟩
  intro m hm k hk_ge hk_le ℳ u₀ ℱ hℱ_pow hℱ_dir hℱ_ne
  have hm_m₀ : m₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm_m₂ : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_ge2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hℱ_sub : ℱ ⊆ ℳ := mem_powerset.mp hℱ_pow
  -- Each summand for `S ∈ ℳ \ ℱ` equals `u₀^{|ℱ| + 1}` by `bernProb_subset`
  have hterm : ∀ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
      (∑ ω : BernSpace ℳ, if bernHit ℳ S ω ∧ ∀ T ∈ ℱ, bernHit ℳ T ω
        then bernProb ℳ u₀ ω else 0) = u₀ * u₀ ^ ℱ.card := by
    intro S hS
    have hSM : S ∈ ℳ := (mem_sdiff.mp (mem_filter.mp hS).1).1
    have hSnot : S ∉ ℱ := (mem_sdiff.mp (mem_filter.mp hS).1).2
    have hiff : ∀ ω : BernSpace ℳ,
        (bernHit ℳ S ω ∧ ∀ T ∈ ℱ, bernHit ℳ T ω) ↔ ∀ T ∈ insert S ℱ, bernHit ℳ T ω := by
      intro ω; simp [Finset.forall_mem_insert]
    simp_rw [hiff]
    rw [bernProb_subset ℳ (insert S ℱ) (Finset.insert_subset hSM hℱ_sub),
      Finset.card_insert_of_notMem hSnot, pow_succ']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  -- Partition `S` by `j = dim(S ∩ ℱ.sup id) ∈ {1, ..., r}`
  have hcard_part : (((ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥)).card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 r, (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j + k * (r - j)) := by
    have hsub : (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥) ⊆
        (Finset.Icc 1 r).biUnion fun j => ℳ.filter fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j := by
      intro S hS
      have hSM : S ∈ ℳ := (mem_sdiff.mp (mem_filter.mp hS).1).1
      have hne : S ⊓ ℱ.sup id ≠ ⊥ := (mem_filter.mp hS).2
      have hdim_pos : 1 ≤ Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) := by
        by_contra h0; push Not at h0
        have : Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = 0 := by omega
        exact hne (Submodule.finrank_eq_zero.mp this)
      have hdim_le : Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) ≤ r := by
        have hSdim : Module.finrank 𝔽 S = r := (mem_filter.mp hSM).2
        exact (Submodule.finrank_mono inf_le_left).trans hSdim.le
      exact Finset.mem_biUnion.mpr ⟨Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id),
        Finset.mem_Icc.mpr ⟨hdim_pos, hdim_le⟩, mem_filter.mpr ⟨hSM, rfl⟩⟩
    calc (((ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥)).card : ℝ)
        ≤ (((Finset.Icc 1 r).biUnion fun j =>
            ℳ.filter fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.Icc 1 r,
            ((ℳ.filter fun S => Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = j).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Icc 1 r, (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j + k * (r - j)) := by
          apply Finset.sum_le_sum; intro j hj
          have h := card_rSubspaces_overlap_le (k := k) (r := r) (Finset.mem_Icc.mp hj).2 (ℱ.sup id)
          rw [hℱ_dir] at h; exact h
  -- Upper bound on `u₀`
  have hu₀_nn : 0 ≤ u₀ := by
    unfold u₀ hitProbU0
    have h1 : 0 ≤ ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ) := by positivity
    positivity
  have hu₀_le : u₀ ≤ ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
      (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ))) * C₁ *
      (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ))) * (m : ℝ) ^ (-a) := by
    unfold u₀ hitProbU0
    have hW := hW'_upper m hm_m₀
    have hgl_nn : 0 ≤ (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
        (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ)) := by positivity
    have hpow_eq : (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
        (Fintype.card 𝔽 : ℝ) ^ (-(d * m * r : ℕ) : ℤ) =
        (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ))) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hq_pos]
      congr 1; push_cast; ring
    calc (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
            (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ)) *
          (typicalWitnessCount U m p r (minorityTilt U (r + 1) z) δ : ℝ) *
          (Fintype.card 𝔽 : ℝ) ^ (-(d * m * r : ℕ) : ℤ)
        ≤ (Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
            (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ)) *
          (C₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a)) *
          (Fintype.card 𝔽 : ℝ) ^ (-(d * m * r : ℕ) : ℤ) := by
          gcongr
      _ = _ := by rw [← hpow_eq]; ring
  -- Bound each `j ∈ [1, r]` term
  have hlogm_nn : 0 ≤ logq (Fintype.card 𝔽) (m : ℝ) := by
    unfold logq; apply div_nonneg _ hlogq_pos.le
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hk_bound : (k : ℝ) ≤ (m : ℝ) * ((d : ℝ) - H / (r : ℝ)) +
      (a / (r : ℝ) + |C|) * logq (Fintype.card 𝔽) (m : ℝ) := by
    have h1 : C * logq (Fintype.card 𝔽) (m : ℝ) ≤ |C| * logq (Fintype.card 𝔽) (m : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hlogm_nn
    dsimp only [d, a] at hk_le ⊢
    linarith
  have hterm_j : ∀ j ∈ Finset.Icc 1 r,
      (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j + k * (r - j)) *
        ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ))) * (m : ℝ) ^ (-a)) ≤
      ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card *
        ((m : ℝ) ^ powE * Real.exp (-2 * η₀ * (m : ℝ))) := by
    intro j hj
    obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
    have hrlj : (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j) ≤
        ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card := by
      rw [← pow_mul]
      apply pow_le_pow_right₀ hq_gt1.le
      calc r * ℱ.card * j ≤ r * ℱ.card * r := Nat.mul_le_mul_left _ hjr
        _ = r ^ 2 * ℱ.card := by ring
    have hrj_nn : (0 : ℝ) ≤ ((r - j : ℕ) : ℝ) := by positivity
    have hrj_le : ((r - j : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r j
    have hpow_k : (Fintype.card 𝔽 : ℝ) ^ (k * (r - j)) *
        (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ))) ≤
        (m : ℝ) ^ (((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|)) *
        (Fintype.card 𝔽 : ℝ) ^ (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ))) := by
      have hcast : ((k * (r - j) : ℕ) : ℝ) = ((r - j : ℕ) : ℝ) * (k : ℝ) := by push_cast; ring
      rw [← Real.rpow_natCast, hcast, ← Real.rpow_add hq_pos]
      have hexp_le : ((r - j : ℕ) : ℝ) * (k : ℝ) + (m : ℝ) * (H - (d : ℝ) * (r : ℝ)) ≤
          ((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|) * logq (Fintype.card 𝔽) (m : ℝ) +
            (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hk_bound hrj_nn
        have hrj_sub : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hjr
        have halg : ((r - j : ℕ) : ℝ) * ((m : ℝ) * ((d : ℝ) - H / (r : ℝ))) +
            (m : ℝ) * (H - (d : ℝ) * (r : ℝ)) =
            -(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ)) := by
          rw [hrj_sub]; field_simp [hr_pos.ne']; ring
        linarith
      calc (Fintype.card 𝔽 : ℝ) ^ (((r - j : ℕ) : ℝ) * (k : ℝ) + (m : ℝ) * (H - (d : ℝ) * (r : ℝ)))
          ≤ (Fintype.card 𝔽 : ℝ) ^ (((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|) *
              logq (Fintype.card 𝔽) (m : ℝ) + (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ)))) :=
            Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le
        _ = (Fintype.card 𝔽 : ℝ) ^ (((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|) *
              logq (Fintype.card 𝔽) (m : ℝ)) *
            (Fintype.card 𝔽 : ℝ) ^ (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ))) :=
            Real.rpow_add hq_pos _ _
        _ = (m : ℝ) ^ (((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|)) *
            (Fintype.card 𝔽 : ℝ) ^ (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ))) := by
            congr 1
            rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hm_pos]
            congr 1; unfold logq; field_simp [hlogq_pos.ne']
    have hq_exp_le : (Fintype.card 𝔽 : ℝ) ^ (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ))) ≤
        Real.exp (-2 * η₀ * (m : ℝ)) := by
      rw [Real.rpow_def_of_pos hq_pos]
      apply Real.exp_le_exp.mpr
      have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have h2η : 2 * η₀ = ((d : ℝ) - H / (r : ℝ)) * Real.log (Fintype.card 𝔽 : ℝ) := by
        dsimp only [η₀]; ring
      have h1 : (1 : ℝ) * (2 * η₀ * (m : ℝ)) ≤ (j : ℝ) * (2 * η₀ * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hj1' (by positivity)
      have hrew : Real.log (Fintype.card 𝔽 : ℝ) * (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ))) =
          -(j : ℝ) * (2 * η₀ * (m : ℝ)) := by rw [h2η]; ring
      linarith [h1, hrew]
    have hm_pow_le : (m : ℝ) ^ (((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|)) * (m : ℝ) ^ (-a) ≤
        (m : ℝ) ^ powE := by
      rw [← Real.rpow_add hm_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega))
      have ha_nn : 0 ≤ a := by
        dsimp only [a]; unfold parityExp; split_ifs <;> positivity
      have h1 : ((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|) ≤ (r : ℝ) * (a / (r : ℝ) + |C|) :=
        mul_le_mul_of_nonneg_right hrj_le (by positivity)
      exact le_trans (by linarith) (le_max_right _ _)
    rw [pow_add]
    calc (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j) * (Fintype.card 𝔽 : ℝ) ^ (k * (r - j)) *
          ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ))) * (m : ℝ) ^ (-a))
        = (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j) *
          (((Fintype.card 𝔽 : ℝ) ^ (k * (r - j)) *
            (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ)))) * (m : ℝ) ^ (-a)) := by ring
      _ ≤ ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card *
          (((m : ℝ) ^ (((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|)) *
            (Fintype.card 𝔽 : ℝ) ^ (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ)))) * (m : ℝ) ^ (-a)) := by
          gcongr
      _ = ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card *
          (((m : ℝ) ^ (((r - j : ℕ) : ℝ) * (a / (r : ℝ) + |C|)) * (m : ℝ) ^ (-a)) *
            (Fintype.card 𝔽 : ℝ) ^ (-(j : ℝ) * (m : ℝ) * ((d : ℝ) - H / (r : ℝ)))) := by ring
      _ ≤ ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card *
          ((m : ℝ) ^ powE * Real.exp (-2 * η₀ * (m : ℝ))) := by gcongr
  -- Combine all bounds
  have hsmall : C_pref * (m : ℝ) ^ powE * Real.exp (-η₀ * (m : ℝ)) ≤ 1 := by
    have h := hm₂ m hm_m₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  have hsum_bd : (((ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥)).card : ℝ) * u₀ ≤
      Real.exp (-η₀ * (m : ℝ)) * ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card := by
    calc (((ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥)).card : ℝ) * u₀
        ≤ (∑ j ∈ Finset.Icc 1 r, (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j + k * (r - j))) *
          (((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
            (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ))) * C₁ *
            ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ))) * (m : ℝ) ^ (-a))) := by
          have h1 := mul_le_mul hcard_part hu₀_le hu₀_nn (by positivity)
          simpa [mul_assoc] using h1
      _ = ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
            (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ))) * C₁ *
          ∑ j ∈ Finset.Icc 1 r,
            (Fintype.card 𝔽 : ℝ) ^ (r * ℱ.card * j + k * (r - j)) *
            ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (H - (d : ℝ) * (r : ℝ))) * (m : ℝ) ^ (-a)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ ((Fintype.card (Matrix.GeneralLinearGroup (Fin r) 𝔽) : ℝ) /
            (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ))) * C₁ *
          ∑ _j ∈ Finset.Icc 1 r,
            ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card *
              ((m : ℝ) ^ powE * Real.exp (-2 * η₀ * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hterm_j j hj)
          have h1 : 0 < Fintype.card 𝔽 - 1 := by omega
          have h2 : 0 < Nat.factorial (r + 1) := Nat.factorial_pos _
          positivity
      _ = (C_pref * (m : ℝ) ^ powE * Real.exp (-η₀ * (m : ℝ))) *
          (Real.exp (-η₀ * (m : ℝ)) * ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card) := by
          rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, nsmul_eq_mul]
          have hexp2 : Real.exp (-2 * η₀ * (m : ℝ)) =
              Real.exp (-η₀ * (m : ℝ)) * Real.exp (-η₀ * (m : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp2]; dsimp only [C_pref]; ring
      _ ≤ 1 * (Real.exp (-η₀ * (m : ℝ)) * ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card) := by
          gcongr
      _ = Real.exp (-η₀ * (m : ℝ)) * ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card := one_mul _
  calc (((ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥)).card : ℝ) * (u₀ * u₀ ^ ℱ.card)
      = ((((ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥)).card : ℝ) * u₀) * u₀ ^ ℱ.card := by ring
    _ ≤ Real.exp (-η₀ * (m : ℝ)) * ((Fintype.card 𝔽 : ℝ) ^ (r ^ 2)) ^ ℱ.card * u₀ ^ ℱ.card := by
        gcongr

end InterBoundsCore

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
