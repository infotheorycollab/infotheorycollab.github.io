import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Chebyshev
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Protocol
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Quadratic margin speedup for γ-approximate sign rank (Theorem 2) and
δ-approximate real rank under low one-sided degree (Corollary 2). -/

open Finset
open scoped RealInnerProductSpace Classical

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

/-- Row span of a real matrix `A : X → Word n → ℝ` inside `Rows (Word n)`. -/
noncomputable def matrixRowSpan {X : Type*} {n : ℕ} (A : X → Word n → ℝ) :
    Submodule ℝ (Rows (Word n)) :=
  Submodule.span ℝ (Set.range fun x => WithLp.toLp 2 (A x))

/-- Real rank of `A : X → Word n → ℝ`, defined as the dimension of its row span. -/
noncomputable def matrixRank {X : Type*} {n : ℕ} (A : X → Word n → ℝ) : ℕ :=
  Module.finrank ℝ (matrixRowSpan A)

/-- Definition 1a: `γ`-margin approximate sign rank `a_γ(S)`. -/
noncomputable def approxSignRank {X : Type*} {n : ℕ} (f : X → Word n → ZMod 2) (γ : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ A : X → Word n → ℝ, matrixRank A = r ∧
    ∀ x z, γ ≤ binarySign (f x z) * A x z ∧ binarySign (f x z) * A x z ≤ 1}

/-- Definition 1b: `δ`-approximate real rank `rank_δ(S)`. -/
noncomputable def approxRealRank {X : Type*} {n : ℕ} (f : X → Word n → ZMod 2) (δ : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ B : X → Word n → ℝ, matrixRank B = r ∧
    ∀ x z, |B x z - binarySign (f x z)| ≤ δ}

/-- Hadamard power rank bound: `rank(A^{\circ k}) ≤ rank(A)^k`. -/
theorem matrixRank_hadamard_pow_le {X : Type*} {n : ℕ} (A : X → Word n → ℝ) (k : ℕ) :
    matrixRank (fun x z => (A x z) ^ k) ≤ (matrixRank A) ^ k := by
  classical
  let V := matrixRowSpan A
  let r := Module.finrank ℝ V
  let B := Module.finBasis ℝ V
  let gen : (Fin k → Fin r) → Rows (Word n) := fun idx =>
    WithLp.toLp 2 (fun z => ∏ j : Fin k, (B (idx j) : Rows (Word n)) z)
  have hcoord : ∀ x : X, ∀ z : Word n,
      A x z = ∑ l : Fin r, B.repr ⟨WithLp.toLp 2 (A x), Submodule.subset_span ⟨x, rfl⟩⟩ l *
        (B l : Rows (Word n)) z := by
    intro x z
    let L : V →ₗ[ℝ] ℝ := (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Word n => ℝ) z).comp V.subtype
    have h := congrArg L (B.sum_repr ⟨WithLp.toLp 2 (A x), Submodule.subset_span ⟨x, rfl⟩⟩)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h.symm
  have hspan : matrixRowSpan (fun x z => (A x z) ^ k) ≤ Submodule.span ℝ (Set.range gen) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    let u : Fin r → ℝ := fun l => B.repr ⟨WithLp.toLp 2 (A x), Submodule.subset_span ⟨x, rfl⟩⟩ l
    have heq : WithLp.toLp 2 (fun z => (A x z) ^ k) =
        ∑ idx : Fin k → Fin r, (∏ j : Fin k, u (idx j)) • gen idx := by
      ext z
      change (A x z) ^ k = (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Word n => ℝ) z)
        (∑ idx : Fin k → Fin r, (∏ j : Fin k, u (idx j)) • gen idx)
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [hcoord x z]
      change (∑ l : Fin r, u l * (B l : Rows (Word n)) z) ^ k =
        ∑ idx : Fin k → Fin r, (∏ j : Fin k, u (idx j)) * (∏ j : Fin k, (B (idx j) : Rows (Word n)) z)
      have hpow : (∑ l : Fin r, u l * (B l : Rows (Word n)) z) ^ k =
          ∏ _j : Fin k, ∑ l : Fin r, u l * (B l : Rows (Word n)) z := by
        simp [Finset.prod_const]
      rw [hpow, Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro idx _
      rw [← Finset.prod_mul_distrib]
    change WithLp.toLp 2 (fun z => (A x z) ^ k) ∈ Submodule.span ℝ (Set.range gen)
    rw [heq]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self idx))
  refine (Submodule.finrank_mono hspan).trans ?_
  change Set.finrank ℝ (Set.range gen) ≤ r ^ k
  simpa [Fintype.card_fun, Fintype.card_fin] using (finrank_range_le_card (R := ℝ) gen)

/-- Subadditivity of `finrank` over finite suprema of submodules. -/
private theorem finrank_biSup_le {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (s : Finset ι) (W : ι → Submodule ℝ E) :
    Module.finrank ℝ (⨆ i ∈ s, W i : Submodule ℝ E) ≤ ∑ i ∈ s, Module.finrank ℝ (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    omega

/-- Binomial bound `∑_{j=0}^m a^{2j+1} ≤ (a + 1)^{2m+1}`. -/
theorem sum_odd_pow_le_succ_pow (a m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), a ^ (2 * j + 1) ≤ (a + 1) ^ (2 * m + 1) := by
  rw [add_pow]
  have hsub : (Finset.range (m + 1)).image (fun j => 2 * j + 1) ⊆ Finset.range (2 * m + 1 + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    omega
  calc ∑ j ∈ Finset.range (m + 1), a ^ (2 * j + 1)
      = ∑ k ∈ (Finset.range (m + 1)).image (fun j => 2 * j + 1), a ^ k := by
        rw [Finset.sum_image]
        intro j₁ _ j₂ _ h; dsimp at h; omega
    _ ≤ ∑ k ∈ (Finset.range (m + 1)).image (fun j => 2 * j + 1),
          a ^ k * 1 ^ (2 * m + 1 - k) * (2 * m + 1).choose k := by
        apply Finset.sum_le_sum
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        have hch : 1 ≤ (2 * m + 1).choose (2 * j + 1) :=
          Nat.choose_pos (by omega)
        simp only [one_pow, mul_one]
        exact Nat.le_mul_of_pos_right _ hch
    _ ≤ ∑ k ∈ Finset.range (2 * m + 1 + 1), a ^ k * 1 ^ (2 * m + 1 - k) * (2 * m + 1).choose k :=
        Finset.sum_le_sum_of_subset hsub

/-- Rank bound for applying an odd polynomial `P(u) = ∑_{j=0}^m c_{2j+1} u^{2j+1}` entrywise
to a matrix `A`: `rank(P ∘ A) ≤ (rank A + 1)^{2m+1}`. -/
theorem matrixRank_odd_poly_le {X : Type*} {n : ℕ} (A : X → Word n → ℝ)
    (P : Polynomial ℝ) (m : ℕ)
    (hodd : ∀ u, P.eval u = ∑ j ∈ Finset.range (m + 1), P.coeff (2 * j + 1) * u ^ (2 * j + 1)) :
    matrixRank (fun x z => P.eval (A x z)) ≤ (matrixRank A + 1) ^ (2 * m + 1) := by
  have hle : matrixRowSpan (fun x z => P.eval (A x z)) ≤
      ⨆ j ∈ Finset.range (m + 1), matrixRowSpan (fun x z => (A x z) ^ (2 * j + 1)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have heq : WithLp.toLp 2 (fun z => P.eval (A x z)) =
        ∑ j ∈ Finset.range (m + 1),
          P.coeff (2 * j + 1) • WithLp.toLp 2 (fun z => (A x z) ^ (2 * j + 1)) := by
      ext z
      change P.eval (A x z) = (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Word n => ℝ) z)
        (∑ j ∈ Finset.range (m + 1),
          P.coeff (2 * j + 1) • WithLp.toLp 2 (fun z => (A x z) ^ (2 * j + 1)))
      simp only [map_sum, map_smul, smul_eq_mul]
      exact hodd (A x z)
    change WithLp.toLp 2 (fun z => P.eval (A x z)) ∈ _
    rw [heq]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    exact le_biSup (fun j => matrixRowSpan (fun x z => (A x z) ^ (2 * j + 1))) hj
      (Submodule.subset_span ⟨x, rfl⟩)
  calc matrixRank (fun x z => P.eval (A x z))
      ≤ Module.finrank ℝ (⨆ j ∈ Finset.range (m + 1),
          matrixRowSpan (fun x z => (A x z) ^ (2 * j + 1)) : Submodule ℝ (Rows (Word n))) :=
        Submodule.finrank_mono hle
    _ ≤ ∑ j ∈ Finset.range (m + 1), matrixRank (fun x z => (A x z) ^ (2 * j + 1)) :=
        finrank_biSup_le _ _
    _ ≤ ∑ j ∈ Finset.range (m + 1), (matrixRank A) ^ (2 * j + 1) :=
        Finset.sum_le_sum fun j _ => matrixRank_hadamard_pow_le A (2 * j + 1)
    _ ≤ (matrixRank A + 1) ^ (2 * m + 1) := sum_odd_pow_le_succ_pow _ _

/-- Existence of a `γ`-margin sign-rank witness (the sign matrix `S` itself always works). -/
theorem approxSignRank_witness {X : Type*} {n : ℕ} (f : X → Word n → ZMod 2)
    {γ : ℝ} (hγ1 : γ ≤ 1) :
    ∃ A : X → Word n → ℝ, matrixRank A = approxSignRank f γ ∧
      ∀ x z, γ ≤ binarySign (f x z) * A x z ∧ binarySign (f x z) * A x z ≤ 1 := by
  have hne : {r : ℕ | ∃ A : X → Word n → ℝ, matrixRank A = r ∧
      ∀ x z, γ ≤ binarySign (f x z) * A x z ∧ binarySign (f x z) * A x z ≤ 1}.Nonempty := by
    refine ⟨matrixRank (fun x z => binarySign (f x z)), fun x z => binarySign (f x z), rfl, ?_⟩
    intro x z
    have hsq : binarySign (f x z) * binarySign (f x z) = 1 := by
      rw [← sq]; exact binarySign_sq _
    rw [hsq]
    exact ⟨hγ1, le_rfl⟩
  exact Nat.sInf_mem hne

/-- Existence of a `δ`-approximate real rank witness (the sign matrix `S` itself works). -/
theorem approxRealRank_witness {X : Type*} {n : ℕ} (f : X → Word n → ZMod 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∃ B : X → Word n → ℝ, matrixRank B = approxRealRank f δ ∧
      ∀ x z, |B x z - binarySign (f x z)| ≤ δ := by
  have hne : {r : ℕ | ∃ B : X → Word n → ℝ, matrixRank B = r ∧
      ∀ x z, |B x z - binarySign (f x z)| ≤ δ}.Nonempty := by
    refine ⟨matrixRank (fun x z => binarySign (f x z)), fun x z => binarySign (f x z), rfl, ?_⟩
    intro x z
    simpa using hδ0
  exact Nat.sInf_mem hne

/-- Relation `a_{(1-δ)/(1+δ)}(S) ≤ rank_δ(S)` (Definition 1 remark). -/
theorem approxSignRank_le_approxRealRank {X : Type*} {n : ℕ} (f : X → Word n → ZMod 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    approxSignRank f ((1 - δ) / (1 + δ)) ≤ approxRealRank f δ := by
  obtain ⟨B, hBrank, hBerr⟩ := approxRealRank_witness f hδ0
  have h1δ : 0 < 1 + δ := by linarith
  let A : X → Word n → ℝ := fun x z => B x z / (1 + δ)
  have hArank : matrixRank A ≤ matrixRank B := by
    have hsub : matrixRowSpan A ≤ matrixRowSpan B := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      have heq : WithLp.toLp 2 (A x) = (1 + δ)⁻¹ • WithLp.toLp 2 (B x) := by
        ext z; simp [A, div_eq_inv_mul]
      change WithLp.toLp 2 (A x) ∈ matrixRowSpan B
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    exact Submodule.finrank_mono hsub
  have hAmargin : ∀ x z,
      (1 - δ) / (1 + δ) ≤ binarySign (f x z) * A x z ∧ binarySign (f x z) * A x z ≤ 1 := by
    intro x z
    have hdiff : |binarySign (f x z) * B x z - 1| ≤ δ := by
      have hsq : binarySign (f x z) ^ 2 = 1 := binarySign_sq _
      have habs : |binarySign (f x z)| = 1 := by
        unfold binarySign; split_ifs <;> norm_num
      calc |binarySign (f x z) * B x z - 1|
          = |binarySign (f x z) * (B x z - binarySign (f x z))| := by
            congr 1; nlinarith
        _ = |binarySign (f x z)| * |B x z - binarySign (f x z)| := abs_mul _ _
        _ = |B x z - binarySign (f x z)| := by rw [habs, one_mul]
        _ ≤ δ := hBerr x z
    have hbounds := abs_le.mp hdiff
    dsimp only [A]
    rw [← mul_div_assoc]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [hbounds.1]) h1δ.le
    · rw [div_le_one h1δ]; linarith [hbounds.2]
  have hmem : matrixRank A ∈ {r : ℕ | ∃ A' : X → Word n → ℝ, matrixRank A' = r ∧
      ∀ x z, (1 - δ) / (1 + δ) ≤ binarySign (f x z) * A' x z ∧ binarySign (f x z) * A' x z ≤ 1} :=
    ⟨A, rfl, hAmargin⟩
  exact (Nat.sInf_le hmem).trans (hArank.trans hBrank.le)

/-- Theorem 2 (Quadratic Margin Speedup for `γ`-Approximate Sign Rank):
For any total Boolean function `f : X → Word n → ZMod 2` of one-sided degree `≤ d` (`d ≥ 1`)
and any margin `γ ∈ (0, 1]`,
`Q*(f) ≤ C * ((d + log₂(1/γ)) / γ) * 2^{d-1} * log₂(a_γ(S) + 2)`. -/
theorem QuantumCommModel.theorem2_signRank (M : QuantumCommModel)
    {X : Type} [Fintype X] [Nonempty X] {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    M.QStar f ≤ 3600 * (((d : ℝ) + Real.logb 2 (1 / γ)) / γ) *
      (2 : ℝ) ^ (d - 1) * Real.logb 2 ((approxSignRank f γ : ℝ) + 2) := by
  obtain ⟨A, hArank, hAmargin⟩ := approxSignRank_witness f hγ1
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogγ_nn : 0 ≤ Real.logb 2 (1 / γ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div hγ0]; exact hγ1
  have hlogA_ge1 : 1 ≤ Real.logb 2 ((approxSignRank f γ : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) (approxSignRank f γ)])
  -- Case 1: γ = 1
  by_cases hγeq : γ = 1
  · subst hγeq
    have hAeq : ∀ x, WithLp.toLp 2 (fun z => binarySign (f x z)) = WithLp.toLp 2 (A x) := by
      intro x; ext z
      have h1 := (hAmargin x z).1
      have h2 := (hAmargin x z).2
      have hprod : binarySign (f x z) * A x z = 1 := le_antisymm h2 h1
      have hsq := binarySign_sq (f x z)
      change binarySign (f x z) = A x z
      calc binarySign (f x z) = binarySign (f x z) * (binarySign (f x z) * A x z) := by
            rw [hprod, mul_one]
        _ = (binarySign (f x z) ^ 2) * A x z := by ring
        _ = A x z := by rw [hsq, one_mul]
    have herr : ∀ x, projectionError (matrixRowSpan A) (WithLp.toLp 2 fun z => binarySign (f x z)) ≤
        (2 : ℝ)⁻¹ ^ d / 64 := by
      intro x
      have hmem : WithLp.toLp 2 (fun z => binarySign (f x z)) ∈ matrixRowSpan A := by
        rw [hAeq x]; exact Submodule.subset_span ⟨x, rfl⟩
      have h0 : projectionError (matrixRowSpan A) (WithLp.toLp 2 fun z => binarySign (f x z)) = 0 := by
        simp [projectionError, Submodule.starProjection_eq_self_iff.mpr hmem]
      rw [h0]; positivity
    have hthm1 := M.theorem1_bound hd f hdeg (matrixRowSpan A) herr
    change M.QStar f ≤ 100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((matrixRank A : ℝ) + 2) at hthm1
    rw [hArank] at hthm1
    have hfac : (100 : ℝ) ≤ 3600 * (((d : ℝ) + Real.logb 2 (1 / 1)) / 1) := by
      simp only [div_one, Real.logb_one, add_zero]
      linarith
    have hpos : 0 ≤ (2 : ℝ) ^ (d - 1) * Real.logb 2 ((approxSignRank f 1 : ℝ) + 2) := by positivity
    nlinarith
  -- Case 2: γ ∈ (0, 1)
  · have hγlt : γ < 1 := lt_of_le_of_ne hγ1 hγeq
    let ε : ℝ := (1 / Real.sqrt 2) ^ d / 8
    have hε0 : 0 < ε := by dsimp [ε]; positivity
    have hε1 : ε < 1 := by
      dsimp [ε]
      have h1 : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hpow : (1 / Real.sqrt 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by positivity) h1
      linarith
    have hε_sq : ε ^ 2 = (2 : ℝ)⁻¹ ^ d / 64 := by
      dsimp [ε]
      rw [div_pow, ← pow_mul, mul_comm d 2, pow_mul]
      have h1s : (1 / Real.sqrt 2 : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), one_div]
      rw [h1s]; norm_num
    let m := chebM γ ε
    let P := chebSignPoly γ m
    have hcheb := chebyshev_integral_sign_poly hγ0 hγlt hε0 hε1
    let Atilde : X → Word n → ℝ := fun x z => P.eval (A x z)
    -- Pointwise approximation |Atilde x z - S x z| ≤ ε
    have hpt : ∀ x z, |Atilde x z - binarySign (f x z)| ≤ ε := by
      intro x z
      have hlo := (hAmargin x z).1
      have hhi := (hAmargin x z).2
      have hcases : binarySign (f x z) = 1 ∨ binarySign (f x z) = -1 := by
        unfold binarySign; split_ifs <;> [left; right] <;> rfl
      rcases hcases with h1 | hm1
      · rw [h1, one_mul] at hlo hhi
        have hdom : A x z ∈ Set.Icc (-1 : ℝ) (-γ) ∨ A x z ∈ Set.Icc γ 1 := Or.inr ⟨hlo, hhi⟩
        have hb := hcheb.2.2.2 (A x z) hdom
        have hpos : 0 ≤ A x z := hγ0.le.trans hlo
        simp only [hpos, ite_true] at hb
        rw [h1]
        exact hb.1.trans hb.2
      · rw [hm1, neg_one_mul] at hlo hhi
        have hdom : A x z ∈ Set.Icc (-1 : ℝ) (-γ) ∨ A x z ∈ Set.Icc γ 1 :=
          Or.inl ⟨by linarith, by linarith⟩
        have hb := hcheb.2.2.2 (A x z) hdom
        have hneg : ¬ (0 ≤ A x z) := by linarith
        simp only [hneg, ite_false] at hb
        rw [hm1]
        exact hb.1.trans hb.2
    -- Row-wise L² error ≤ ε² = 2^{-d}/64
    have herr : ∀ x, projectionError (matrixRowSpan Atilde)
        (WithLp.toLp 2 fun z => binarySign (f x z)) ≤ (2 : ℝ)⁻¹ ^ d / 64 := by
      intro x
      have hmem : WithLp.toLp 2 (Atilde x) ∈ matrixRowSpan Atilde :=
        Submodule.subset_span ⟨x, rfl⟩
      have h1 := projectionError_le_of_mem (matrixRowSpan Atilde)
        (WithLp.toLp 2 fun z => binarySign (f x z)) (WithLp.toLp 2 (Atilde x)) hmem
      have h2 : uniformMean (fun z =>
            ((WithLp.toLp 2 fun z => binarySign (f x z)) z - (WithLp.toLp 2 (Atilde x)) z) ^ 2) ≤
          ε ^ 2 := by
        unfold uniformMean
        have hN : (0 : ℝ) < Fintype.card (Word n) := by exact_mod_cast Fintype.card_pos
        rw [div_le_iff₀ hN]
        calc ∑ z : Word n, ((WithLp.toLp 2 fun z => binarySign (f x z)) z - (WithLp.toLp 2 (Atilde x)) z) ^ 2
            ≤ ∑ _z : Word n, ε ^ 2 := by
              apply Finset.sum_le_sum; intro z _
              have habs : |binarySign (f x z) - Atilde x z| ≤ ε := by
                rw [abs_sub_comm]; exact hpt x z
              change (binarySign (f x z) - Atilde x z) ^ 2 ≤ ε ^ 2
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = ε ^ 2 * Fintype.card (Word n) := by simp [mul_comm]
      exact h1.trans (h2.trans hε_sq.le)
    -- Rank bound: R ≤ (a_γ + 1)^{2m+1}
    have hR_le : matrixRank Atilde ≤ (approxSignRank f γ + 1) ^ (2 * m + 1) := by
      have h := matrixRank_odd_poly_le A P m (chebSignPoly_odd_expansion γ m)
      rwa [hArank] at h
    -- Apply Theorem 1
    have hthm1 := M.theorem1_bound hd f hdeg (matrixRowSpan Atilde) herr
    change M.QStar f ≤ 100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 ((matrixRank Atilde : ℝ) + 2) at hthm1
    -- Bound logb 2 (R + 2) ≤ 2 * (2m + 1) * logb 2 (a_γ + 2)
    have hlogR : Real.logb 2 ((matrixRank Atilde : ℝ) + 2) ≤
        2 * ((2 * m + 1 : ℕ) : ℝ) * Real.logb 2 ((approxSignRank f γ : ℝ) + 2) := by
      have hR_r : (matrixRank Atilde : ℝ) ≤ ((approxSignRank f γ : ℝ) + 1) ^ (2 * m + 1) := by
        exact_mod_cast hR_le
      have hbase_ge1 : (1 : ℝ) ≤ (approxSignRank f γ : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (approxSignRank f γ)]
      have hpow_ge1 : (1 : ℝ) ≤ ((approxSignRank f γ : ℝ) + 1) ^ (2 * m + 1) :=
        one_le_pow₀ hbase_ge1
      have hlog_mono : Real.logb 2 ((approxSignRank f γ : ℝ) + 1) ≤
          Real.logb 2 ((approxSignRank f γ : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hm1_ge1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        have : 1 ≤ 2 * m + 1 := by omega
        exact_mod_cast this
      -- Check a_γ ≥ 1 (since X is Nonempty, A is nonzero so matrixRank A ≥ 1)
      have ha_pos : 1 ≤ approxSignRank f γ := by
        obtain ⟨x0⟩ := ‹Nonempty X›
        have hne : WithLp.toLp 2 (A x0) ≠ 0 := by
          intro h0
          have hv := congrArg (fun v : Rows (Word n) => v 0) h0
          have hlo := (hAmargin x0 0).1
          simp at hv
          rw [hv, mul_zero] at hlo
          linarith
        rw [← hArank]
        exact Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨WithLp.toLp 2 (A x0), Submodule.subset_span ⟨x0, rfl⟩⟩,
            fun h => hne (congrArg Subtype.val h)⟩
      have ha_r : (1 : ℝ) ≤ approxSignRank f γ := by exact_mod_cast ha_pos
      -- Since a_γ ≥ 1, (a_γ + 1)^(2m+1) ≥ 2^1 = 2, so R + 2 ≤ 2 * (a_γ + 1)^(2m+1), giving +1 instead of +2!
      have hpow_ge2 : (2 : ℝ) ≤ ((approxSignRank f γ : ℝ) + 1) ^ (2 * m + 1) := by
        calc (2 : ℝ) = 2 ^ (1 : ℕ) := by norm_num
          _ ≤ 2 ^ (2 * m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ ((approxSignRank f γ : ℝ) + 1) ^ (2 * m + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      have hadd2' : (matrixRank Atilde : ℝ) + 2 ≤ 2 * ((approxSignRank f γ : ℝ) + 1) ^ (2 * m + 1) := by
        linarith
      have hlog2 : Real.logb 2 ((matrixRank Atilde : ℝ) + 2) ≤
          Real.logb 2 (2 * ((approxSignRank f γ : ℝ) + 1) ^ (2 * m + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hadd2'
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)] at hlog2
      have hmul : ((2 * m + 1 : ℕ) : ℝ) * Real.logb 2 ((approxSignRank f γ : ℝ) + 1) ≤
          ((2 * m + 1 : ℕ) : ℝ) * Real.logb 2 ((approxSignRank f γ : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hlog_mono (by positivity)
      nlinarith
    -- Bound 2m + 1 ≤ 18 * (d + logb 2 (1/γ)) / γ
    have h2m1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 18 * (((d : ℝ) + Real.logb 2 (1 / γ)) / γ) := by
      have hm_le : (m : ℝ) ≤ (1 / γ) * Real.log (4 * (1 + 1 / ε) / γ) + 1 := by
        dsimp [m, chebM]
        have harg_ge1 : 1 ≤ 4 * (1 + 1 / ε) / γ := by
          rw [le_div_iff₀ hγ0]
          have : 0 < 1 / ε := by positivity
          linarith
        exact (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg harg_ge1))).le
      -- Bound 1 / ε = 8 * (√2)^d ≤ 8 * 2^d
      have hinv_eps : 1 / ε ≤ 8 * (2 : ℝ) ^ d := by
        dsimp [ε]
        have h1 : 1 / ((1 / Real.sqrt 2) ^ d / 8) = 8 * (Real.sqrt 2) ^ d := by
          rw [one_div_div, div_eq_iff (by positivity)]
          calc (8 : ℝ) = 8 * ((1 / Real.sqrt 2) * Real.sqrt 2) ^ d := by
                rw [one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne', one_pow, mul_one]
            _ = 8 * (Real.sqrt 2) ^ d * (1 / Real.sqrt 2) ^ d := by rw [mul_pow]; ring
        rw [h1]
        have hs2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        gcongr
      have harg_le : 4 * (1 + 1 / ε) / γ ≤ 64 * (2 : ℝ) ^ d * (1 / γ) := by
        have h1 : 1 + 1 / ε ≤ 16 * (2 : ℝ) ^ d := by
          have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          linarith
        rw [div_eq_mul_one_div]
        nlinarith [show (0 : ℝ) < 1 / γ by positivity]
      -- Convert ln to logb 2 using ln x = logb 2 x * ln 2 ≤ logb 2 x (since ln 2 < 1)
      have hln2_lt1 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      have hlog_bound : Real.log (4 * (1 + 1 / ε) / γ) ≤ 6 + (d : ℝ) + Real.logb 2 (1 / γ) := by
        have harg_pos : 0 < 4 * (1 + 1 / ε) / γ := by positivity
        have hle_ln : Real.log (4 * (1 + 1 / ε) / γ) ≤ Real.log (64 * (2 : ℝ) ^ d * (1 / γ)) :=
          Real.log_le_log harg_pos harg_le
        have hlogb_eq : Real.log (64 * (2 : ℝ) ^ d * (1 / γ)) =
            Real.logb 2 (64 * (2 : ℝ) ^ d * (1 / γ)) * Real.log 2 := by
          unfold Real.logb
          rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
        have hlogb_expand : Real.logb 2 (64 * (2 : ℝ) ^ d * (1 / γ)) =
            6 + (d : ℝ) + Real.logb 2 (1 / γ) := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by norm_num) (by positivity),
            Real.logb_pow, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast; ring
        have hlogb_nn : 0 ≤ 6 + (d : ℝ) + Real.logb 2 (1 / γ) := by linarith
        rw [hlogb_eq, hlogb_expand] at hle_ln
        nlinarith
      -- 2m + 1 ≤ (2/γ)*(6 + d + L) + 3 ≤ (12 + 2d + 2L + 3)/γ ≤ 18*(d + L)/γ since γ ≤ 1 and d ≥ 1
      have h3_le : (3 : ℝ) ≤ 3 / γ := by
        rw [le_div_iff₀ hγ0]; nlinarith
      have hstep : 2 * (m : ℝ) + 1 ≤ 2 * ((6 + (d : ℝ) + Real.logb 2 (1 / γ)) / γ) + 3 := by
        have h1 : (1 / γ) * Real.log (4 * (1 + 1 / ε) / γ) ≤
            (6 + (d : ℝ) + Real.logb 2 (1 / γ)) / γ := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hlog_bound hγ0.le
        linarith
      have hcomb : 2 * ((6 + (d : ℝ) + Real.logb 2 (1 / γ)) / γ) + 3 ≤
          18 * (((d : ℝ) + Real.logb 2 (1 / γ)) / γ) := by
        have hnum : (15 + 2 * (d : ℝ) + 2 * Real.logb 2 (1 / γ)) / γ ≤
            (18 * ((d : ℝ) + Real.logb 2 (1 / γ))) / γ :=
          div_le_div_of_nonneg_right (by linarith) hγ0.le
        have heq : 2 * ((6 + (d : ℝ) + Real.logb 2 (1 / γ)) / γ) + 3 / γ =
            (15 + 2 * (d : ℝ) + 2 * Real.logb 2 (1 / γ)) / γ := by
          field_simp [hγ0.ne']; ring
        have heq2 : 18 * (((d : ℝ) + Real.logb 2 (1 / γ)) / γ) =
            (18 * ((d : ℝ) + Real.logb 2 (1 / γ))) / γ := by ring
        linarith
      push_cast
      linarith
    have hpos : 0 ≤ (2 : ℝ) ^ (d - 1) := by positivity
    have hmul : Real.logb 2 ((matrixRank Atilde : ℝ) + 2) ≤
        36 * (((d : ℝ) + Real.logb 2 (1 / γ)) / γ) * Real.logb 2 ((approxSignRank f γ : ℝ) + 2) := by
      have h1 := mul_le_mul_of_nonneg_right h2m1 (by positivity : 0 ≤ Real.logb 2 ((approxSignRank f γ : ℝ) + 2))
      nlinarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 100 * (2 : ℝ) ^ (d - 1))
    linarith

/-- Corollary 2 (δ-Approximate Real Rank Under Low One-Sided Degree):
For any `δ ∈ [0, 1)`,
`Q*(f) ≤ C * ((d + log₂(1/(1-δ))) / (1-δ)) * 2^{d-1} * log₂(rank_δ(S) + 2)`. -/
theorem QuantumCommModel.corollary2_approxRank (M : QuantumCommModel)
    {X : Type} [Fintype X] [Nonempty X] {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    M.QStar f ≤ 14400 * (((d : ℝ) + Real.logb 2 (1 / (1 - δ))) / (1 - δ)) *
      (2 : ℝ) ^ (d - 1) * Real.logb 2 ((approxRealRank f δ : ℝ) + 2) := by
  let γ : ℝ := (1 - δ) / (1 + δ)
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1pδ : 0 < 1 + δ := by linarith
  have hγ0 : 0 < γ := div_pos h1mδ h1pδ
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]; rw [div_le_one h1pδ]; linarith
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hthm2 := M.theorem2_signRank hd f hdeg hγ0 hγ1
  have hrank : approxSignRank f γ ≤ approxRealRank f δ := approxSignRank_le_approxRealRank f hδ0 hδ1
  have hlog_rank : Real.logb 2 ((approxSignRank f γ : ℝ) + 2) ≤
      Real.logb 2 ((approxRealRank f δ : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (approxSignRank f γ : ℝ) ≤ (approxRealRank f δ : ℝ) := by exact_mod_cast hrank
    linarith
  have hinvγ : 1 / γ ≤ 2 / (1 - δ) := by
    dsimp [γ]
    rw [one_div_div, div_le_div_iff₀ h1mδ h1mδ]
    nlinarith
  have hlogγ : Real.logb 2 (1 / γ) ≤ 1 + Real.logb 2 (1 / (1 - δ)) := by
    have h1 : Real.logb 2 (1 / γ) ≤ Real.logb 2 (2 * (1 / (1 - δ))) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [mul_one_div]; exact hinvγ
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h1
    exact h1
  have hlog_nn : 0 ≤ Real.logb 2 (1 / (1 - δ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div h1mδ]; linarith
  have hfac : ((d : ℝ) + Real.logb 2 (1 / γ)) / γ ≤
      4 * (((d : ℝ) + Real.logb 2 (1 / (1 - δ))) / (1 - δ)) := by
    have hnum : (d : ℝ) + Real.logb 2 (1 / γ) ≤ 2 * ((d : ℝ) + Real.logb 2 (1 / (1 - δ))) := by
      linarith
    have hdiv : ((d : ℝ) + Real.logb 2 (1 / γ)) / γ = ((d : ℝ) + Real.logb 2 (1 / γ)) * (1 / γ) := by
      ring
    rw [hdiv]
    calc ((d : ℝ) + Real.logb 2 (1 / γ)) * (1 / γ)
        ≤ (2 * ((d : ℝ) + Real.logb 2 (1 / (1 - δ)))) * (2 / (1 - δ)) :=
          mul_le_mul hnum hinvγ (by positivity) (by positivity)
      _ = 4 * (((d : ℝ) + Real.logb 2 (1 / (1 - δ))) / (1 - δ)) := by ring
  have hlogR_nn : 0 ≤ Real.logb 2 ((approxRealRank f δ : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (approxRealRank f δ)])
  have hlogS_nn : 0 ≤ Real.logb 2 ((approxSignRank f γ : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (approxSignRank f γ)])
  have h2_nn : 0 ≤ (2 : ℝ) ^ (d - 1) := by positivity
  calc M.QStar f
      ≤ 3600 * (((d : ℝ) + Real.logb 2 (1 / γ)) / γ) * (2 : ℝ) ^ (d - 1) *
          Real.logb 2 ((approxSignRank f γ : ℝ) + 2) := hthm2
    _ ≤ 3600 * (4 * (((d : ℝ) + Real.logb 2 (1 / (1 - δ))) / (1 - δ))) * (2 : ℝ) ^ (d - 1) *
          Real.logb 2 ((approxRealRank f δ : ℝ) + 2) := by
        gcongr
    _ = 14400 * (((d : ℝ) + Real.logb 2 (1 / (1 - δ))) / (1 - δ)) *
          (2 : ℝ) ^ (d - 1) * Real.logb 2 ((approxRealRank f δ : ℝ) + 2) := by ring

/-- Corollary 2 specialization to standard `1/3`-approximate rank (`δ = 1/3`, `γ = 1/2`):
`Q*(f) = O(d * 2^{d-1} * log₂(rank_{1/3}(S) + 2))`. -/
theorem QuantumCommModel.corollary2_oneThird (M : QuantumCommModel)
    {X : Type} [Fintype X] [Nonempty X] {n d : ℕ} (hd : 1 ≤ d)
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n d) :
    M.QStar f ≤ 14400 * (d : ℝ) * (2 : ℝ) ^ (d - 1) *
      Real.logb 2 ((approxRealRank f (1 / 3) : ℝ) + 2) := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hthm2 := M.theorem2_signRank hd f hdeg (γ := 1 / 2) (by norm_num) (by norm_num)
  have hrank : approxSignRank f (1 / 2) ≤ approxRealRank f (1 / 3) := by
    have h := approxSignRank_le_approxRealRank f (δ := 1 / 3) (by norm_num) (by norm_num)
    rwa [show ((1 : ℝ) - 1 / 3) / (1 + 1 / 3) = 1 / 2 by norm_num] at h
  have hlog_rank : Real.logb 2 ((approxSignRank f (1 / 2) : ℝ) + 2) ≤
      Real.logb 2 ((approxRealRank f (1 / 3) : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (approxSignRank f (1 / 2) : ℝ) ≤ (approxRealRank f (1 / 3) : ℝ) := by exact_mod_cast hrank
    linarith
  have hlog2 : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
    norm_num
  rw [hlog2] at hthm2
  have hfac : ((d : ℝ) + 1) / (1 / 2 : ℝ) ≤ 4 * (d : ℝ) := by linarith
  have h2_nn : 0 ≤ (2 : ℝ) ^ (d - 1) := by positivity
  have hlogR_nn : 0 ≤ Real.logb 2 ((approxRealRank f (1 / 3) : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (approxRealRank f (1 / 3))])
  have hlogS_nn : 0 ≤ Real.logb 2 ((approxSignRank f (1 / 2) : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (approxSignRank f (1 / 2))])
  calc M.QStar f
      ≤ 3600 * (((d : ℝ) + 1) / (1 / 2)) * (2 : ℝ) ^ (d - 1) *
          Real.logb 2 ((approxSignRank f (1 / 2) : ℝ) + 2) := hthm2
    _ ≤ 3600 * (4 * (d : ℝ)) * (2 : ℝ) ^ (d - 1) *
          Real.logb 2 ((approxRealRank f (1 / 3) : ℝ) + 2) := by gcongr
    _ = 14400 * (d : ℝ) * (2 : ℝ) ^ (d - 1) *
          Real.logb 2 ((approxRealRank f (1 / 3) : ℝ) + 2) := by ring

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
