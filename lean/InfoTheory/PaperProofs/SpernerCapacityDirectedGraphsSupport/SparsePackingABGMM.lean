import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.NegacyclicFHLT
import InfoTheory.Known.ZeroError
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorem 6 (Parts 1 & 3) and Proposition 2: Sparse Fooling-Matrix Packing & ABGMM Barrier

Formalizes:
- `expSpernerCapacity_le_fittingRank`: `2^{Σ(D)} ≤ fr_F(D)` over every field `F`.
- **Proposition 2** (`prop2_abgmm_fitting_rank_barrier`):
  Under `ABGMMInput`, for every choice of field `F = F(n)`, with probability `1 - o(1)`
  (in fact `≥ 1 - 1/n` for large `n`), `fr_{F(n)}(T_n) ≥ n / (80 log₂ n)`.
- **Theorem 6, Parts 1 & 3** (`thm6_part1_sparse_packing`, `thm6_part3_explicit_log3_2`):
  Symmetrized fooling-matrix tensor powers `B_j = (B ⊗ Bᵀ)^{⊗ j}`, Hoeffding quasirandomness
  of `T_n` (proved directly via `cosh t ≤ exp(t²/2)`), deterministic sequential embedding and
  greedy block-diagonal packing yielding `2^{Σ(T_n)} ≤ fr_F(T_n) = O_B(n / (ln n)^{θ_B})` w.h.p.,
  and with `fhltMatrix 2 s` at `s = ⌊log₃((ln n)/20)⌋`, `2^{Σ(T_n)} ≤ fr_{F_2}(T_n) = O(n / (ln n)^{log₃ 2})` w.h.p.
-/

noncomputable section

open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Known InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Fitting-rank upper bound on `2^{Σ(D)}` -/

/-- If `M` fits `D` over field `F` and `C ⊆ V^k` is a `D`-Sperner code, then `|C| ≤ (rk_F M)^k`. -/
theorem card_spernerCode_le_rank_pow {V F : Type*} [Fintype V] [Field F]
    {D : DiGraph V} {M : Matrix V V F} (hM : IsFittingMatrix D M)
    {k : ℕ} {C : Finset (Fin k → V)} (hC : IsSpernerCode D k C) :
    C.card ≤ M.rank ^ k := by
  -- Factor `M = A * B` with inner dimension `Fin M.rank` (same trick as Theorem 8 Part 4!).
  let R := LinearMap.range M.mulVecLin
  let bR : Module.Basis (Fin M.rank) F R := (Module.finBasis F R).reindex (finCongr rfl)
  let A : Matrix V (Fin M.rank) F := fun i r => (bR r : V → F) i
  let B : Matrix (Fin M.rank) V F := fun r j =>
    bR.repr ⟨M.mulVecLin (Pi.single j (1 : F)), LinearMap.mem_range_self _ _⟩ r
  have hAB : M = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    have hrep := bR.sum_repr ⟨M.mulVecLin (Pi.single j (1 : F)), LinearMap.mem_range_self _ _⟩
    have hval := congrFun (congrArg Subtype.val hrep) i
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    rw [← hval]
    apply Finset.sum_congr rfl; intro r _; dsimp [A, B]; ring
  -- Define row vectors `u x (r : Fin k → Fin M.rank) := ∏ i, A (x i) (r i)` and
  -- `v y (r : Fin k → Fin M.rank) := ∏ i, B (r i) (y i)`.
  -- Then `∑ r, u x r * v y r = ∏ i, M (x i) (y i)`, which is nonzero for `x = y` and `0` for `x ≠ y ∈ C`.
  let u : (Fin k → V) → (Fin k → Fin M.rank) → F := fun x r => ∏ i : Fin k, A (x i) (r i)
  let v : (Fin k → V) → (Fin k → Fin M.rank) → F := fun y r => ∏ i : Fin k, B (r i) (y i)
  have heval : ∀ x y : Fin k → V,
      ∑ r : Fin k → Fin M.rank, u x r * v y r = ∏ i : Fin k, M (x i) (y i) := by
    intro x y
    simp only [u, v, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin M.rank) (fun i r => A (x i) r * B r (y i))]
    apply Finset.prod_congr rfl; intro i _
    conv_rhs => rw [hAB, Matrix.mul_apply]
  have hind : LinearIndependent F (fun x : C => u x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    have hcoeff : ∀ r : Fin k → Fin M.rank, ∑ x : C, c x * u x.1 r = 0 := fun r => by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc r
    have hzero : ∑ x : C, c x * (∏ i : Fin k, M (x.1 i) (y.1 i)) = 0 := by
      calc
        ∑ x : C, c x * (∏ i : Fin k, M (x.1 i) (y.1 i))
            = ∑ x : C, ∑ r : Fin k → Fin M.rank, c x * (u x.1 r * v y.1 r) := by
              apply Finset.sum_congr rfl; intro x _; rw [← heval, Finset.mul_sum]
        _ = ∑ r : Fin k → Fin M.rank, (∑ x : C, c x * u x.1 r) * v y.1 r := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
        _ = 0 := Finset.sum_eq_zero fun r _ => by rw [hcoeff r, zero_mul]
    rw [Finset.sum_eq_single y] at hzero
    · exact (mul_eq_zero.mp hzero).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun i _ => hM.1 (y.1 i))
    · intro x _ hne
      obtain ⟨i, hi⟩ := hC x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hM.2 _ _ hi), mul_zero]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hc := hind.fintype_card_le_finrank
  simpa [Module.finrank_pi_fintype, Fintype.card_fun, Fintype.card_coe] using hc

/-- `2^{Σ(D)} ≤ fr_F(D)` for every finite nonempty digraph `D` and every field `F`. -/
theorem expSpernerCapacity_le_fittingRank {V F : Type*} [Fintype V] [Nonempty V] [Field F]
    (D : DiGraph V) :
    expSpernerCapacity D ≤ (fittingRank (F := F) D : ℝ) := by
  have hne : { r : ℕ | ∃ M : Matrix V V F, IsFittingMatrix D M ∧ M.rank = r }.Nonempty :=
    ⟨(1 : Matrix V V F).rank, 1, ⟨fun _ => by simp,
      fun u v huv => Matrix.one_apply_ne (fun h => D.irrefl u (h ▸ huv))⟩, rfl⟩
  obtain ⟨M, hM, hMrank⟩ := Nat.sInf_mem hne
  have hrpos : 1 ≤ M.rank := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 := card_spernerCode_le_rank_pow hM (k := 1) (C := {fun _ => v₀})
      (fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy)
    simpa using h1
  have hcap : spernerCapacity D ≤ log2 (M.rank : ℝ) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine csSup_le ⟨0, 1, {fun _ => v₀}, one_pos, by simp,
      fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy,
      by simp [log2]⟩ ?_
    rintro r ⟨k, C, hk, hCne, hC, rfl⟩
    have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hle : (C.card : ℝ) ≤ (M.rank : ℝ) ^ k := by exact_mod_cast card_spernerCode_le_rank_pow hM hC
    have hlog := Real.log_le_log hCpos hle
    rw [Real.log_pow] at hlog
    unfold log2
    rw [div_le_iff₀ hkpos, mul_comm _ (k : ℝ), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  unfold fittingRank expSpernerCapacity
  rw [← hMrank]
  have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hcap
  have hrhs : (2 : ℝ) ^ log2 (M.rank : ℝ) = (M.rank : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by exact_mod_cast hrpos)]
  exact h.trans_eq hrhs

/-! ### Proposition 2: Field-Independent Fitting-Rank Lower Bound `n / (80 log₂ n)` -/

/-- Compatibility probability of a fixed zero pattern `P` on `U` with `s'` nonzeros (including
    all `U.card` diagonal entries) against the uniform random tournament `T_n`: at most
    `2^{-(s' - U.card) / 2}`. -/
theorem pattern_compatibility_prob_le {n s' : ℕ} (U : Finset (Fin n)) (P : Fin n → Fin n → Bool)
    (hdiag : ∀ u ∈ U, P u u = true)
    (hs' : ((U ×ˢ U).filter (fun p => P p.1 p.2 = true)).card = s') :
    randomTournamentProb n (fun ori =>
      ∀ u ∈ U, ∀ v ∈ U, (tournamentOfBits n ori).edge u v → P u v = false) ≤
      (2 : ℝ) ^ (-(((s' : ℝ) - (U.card : ℝ)) / 2)) := by
  -- Let `E_P` be the set of ordered pairs `e = (u, v)` with `u < v`, `u ∈ U`, `v ∈ U`,
  -- and `P u v = true ∨ P v u = true`.
  let EP : Finset { p : Fin n × Fin n // p.1 < p.2 } :=
    Finset.univ.filter (fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U ∧ (P e.1.1 e.1.2 = true ∨ P e.1.2 e.1.1 = true))
  -- Step 1: `s' - U.card ≤ 2 * EP.card`.
  have hEP_bound : s' ≤ U.card + 2 * EP.card := by
    -- Partition `S := (U ×ˢ U).filter (P · · = true)` into diagonal (`u = v`, size `U.card`),
    -- upper (`u < v`, size `≤ EP.card`), and lower (`v < u`, size `≤ EP.card`).
    set S := (U ×ˢ U).filter (fun p => P p.1 p.2 = true)
    let Sdiag := S.filter (fun p => p.1 = p.2)
    let Slt := S.filter (fun p => p.1 < p.2)
    let Sgt := S.filter (fun p => p.2 < p.1)
    have hsub : S ⊆ Sdiag ∪ (Slt ∪ Sgt) := by
      intro ⟨u, v⟩ hp
      rcases lt_trichotomy u v with h | h | h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩))
    have hdiag_le : Sdiag.card ≤ U.card := by
      calc
        Sdiag.card ≤ (U.image (fun u => (u, u))).card := by
          apply Finset.card_le_card
          intro ⟨u, v⟩ h
          have h1 := Finset.mem_filter.mp h
          have hu : u ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp h1.1).1).1
          exact Finset.mem_image.mpr ⟨u, hu, Prod.ext rfl h1.2⟩
        _ ≤ U.card := Finset.card_image_le
    have hlt_le : Slt.card ≤ EP.card := by
      rw [← Finset.card_attach (s := Slt)]
      refine Finset.card_le_card_of_injOn
        (fun p : { p : Fin n × Fin n // p ∈ Slt } => (⟨p.1, (Finset.mem_filter.mp p.2).2⟩ : { p : Fin n × Fin n // p.1 < p.2 })) ?_ ?_
      · intro p _
        have h1 := Finset.mem_filter.mp p.2
        have h2 := Finset.mem_filter.mp h1.1
        have hU := Finset.mem_product.mp h2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU.1, hU.2, Or.inl h2.2⟩
      · intro p₁ _ p₂ _ heq
        exact Subtype.ext (congrArg (fun x : { p : Fin n × Fin n // p.1 < p.2 } => x.1) heq)
    have hgt_le : Sgt.card ≤ EP.card := by
      rw [← Finset.card_attach (s := Sgt)]
      refine Finset.card_le_card_of_injOn
        (fun p : { p : Fin n × Fin n // p ∈ Sgt } => (⟨(p.1.2, p.1.1), (Finset.mem_filter.mp p.2).2⟩ : { p : Fin n × Fin n // p.1 < p.2 })) ?_ ?_
      · intro p _
        have h1 := Finset.mem_filter.mp p.2
        have h2 := Finset.mem_filter.mp h1.1
        have hU := Finset.mem_product.mp h2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU.2, hU.1, Or.inr h2.2⟩
      · intro p₁ _ p₂ _ heq
        have hval := congrArg (fun x : { p : Fin n × Fin n // p.1 < p.2 } => x.1) heq
        exact Subtype.ext (Prod.ext (congrArg Prod.snd hval) (congrArg Prod.fst hval))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard2 := hcard.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    rw [hs'] at hcard2
    omega
  -- Step 2: Count compatible `ori : TournamentBits n`.
  -- If some `e ∈ EP` has BOTH `P e.1.1 e.1.2 = true` and `P e.1.2 e.1.1 = true`, no `ori` is compatible!
  -- Otherwise, on every `e ∈ EP`, `ori e` is uniquely forced (`false` if `P u v = true`, `true` if `P v u = true`).
  -- Hence the compatible set injects into `({e // e ∉ EP} → Bool)`, of cardinality `2^{N - |EP|}`!
  set Good := Finset.univ.filter (fun ori : TournamentBits n =>
    ∀ u ∈ U, ∀ v ∈ U, (tournamentOfBits n ori).edge u v → P u v = false)
  have hGood_card : Good.card * 2 ^ EP.card ≤ Fintype.card (TournamentBits n) := by
    let proj : TournamentBits n → ({ e : { p : Fin n × Fin n // p.1 < p.2 } // e ∉ EP } → Bool) :=
      fun ori e => ori e.1
    have hinj : Set.InjOn proj Good := by
      intro ori₁ h₁ ori₂ h₂ heq
      have hg₁ := (Finset.mem_filter.mp h₁).2
      have hg₂ := (Finset.mem_filter.mp h₂).2
      ext e
      by_cases heEP : e ∈ EP
      · have he := (Finset.mem_filter.mp heEP).2
        have hlt : e.1.1 < e.1.2 := e.2
        have hgt : ¬ e.1.2 < e.1.1 := not_lt.mpr hlt.le
        rcases he.2.2 with hp1 | hp2
        · -- `P u v = true`, so neither `ori₁` nor `ori₂` can have `edge u v`, i.e., `ori₁ e = false` and `ori₂ e = false`.
          have hf1 : ori₁ e = false := by
            cases h : ori₁ e with
            | false => rfl
            | true =>
              have hedge : (tournamentOfBits n ori₁).edge e.1.1 e.1.2 := by
                simp [tournamentOfBits, hlt, h]
              have := hg₁ _ he.1 _ he.2.1 hedge
              rw [hp1] at this; exact Bool.noConfusion this
          have hf2 : ori₂ e = false := by
            cases h : ori₂ e with
            | false => rfl
            | true =>
              have hedge : (tournamentOfBits n ori₂).edge e.1.1 e.1.2 := by
                simp [tournamentOfBits, hlt, h]
              have := hg₂ _ he.1 _ he.2.1 hedge
              rw [hp1] at this; exact Bool.noConfusion this
          exact hf1.trans hf2.symm
        · -- `P v u = true`, so both `ori₁ e = true` and `ori₂ e = true`.
          have ht1 : ori₁ e = true := by
            cases h : ori₁ e with
            | true => rfl
            | false =>
              have hedge : (tournamentOfBits n ori₁).edge e.1.2 e.1.1 := by
                simp [tournamentOfBits, hgt, hlt, h]
              have := hg₁ _ he.2.1 _ he.1 hedge
              rw [hp2] at this; exact Bool.noConfusion this
          have ht2 : ori₂ e = true := by
            cases h : ori₂ e with
            | true => rfl
            | false =>
              have hedge : (tournamentOfBits n ori₂).edge e.1.2 e.1.1 := by
                simp [tournamentOfBits, hgt, hlt, h]
              have := hg₂ _ he.2.1 _ he.1 hedge
              rw [hp2] at this; exact Bool.noConfusion this
          exact ht1.trans ht2.symm
      · exact congrFun heq ⟨e, heEP⟩
    have hcard_le : Good.card ≤ Fintype.card ({ e : { p : Fin n × Fin n // p.1 < p.2 } // e ∉ EP } → Bool) := by
      calc
        Good.card = (Good.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card _ := Finset.card_le_univ _
    have hcompl_card : Fintype.card { e : { p : Fin n × Fin n // p.1 < p.2 } // e ∉ EP } + EP.card =
        Fintype.card { p : Fin n × Fin n // p.1 < p.2 } := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel (Finset.card_le_univ EP)]
    have hpow : Fintype.card ({ e : { p : Fin n × Fin n // p.1 < p.2 } // e ∉ EP } → Bool) * 2 ^ EP.card =
        Fintype.card (TournamentBits n) := by
      simp only [Fintype.card_fun, Fintype.card_bool, ← pow_add, hcompl_card]
    rw [← hpow]
    exact Nat.mul_le_mul_right _ hcard_le
  -- Convert to real inequality `Good.card / total ≤ 2^{-EP.card} ≤ 2^{-(s' - U.card)/2}`.
  unfold randomTournamentProb
  have htot : (0 : ℝ) < (Fintype.card (TournamentBits n) : ℝ) := by positivity
  have h1 : (Good.card : ℝ) / (Fintype.card (TournamentBits n) : ℝ) ≤ (2 : ℝ) ^ (-(EP.card : ℝ)) := by
    rw [div_le_iff₀ htot, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact_mod_cast hGood_card
  have hres : (Good.card : ℝ) / (Fintype.card (TournamentBits n) : ℝ) ≤
      (2 : ℝ) ^ (-(((s' : ℝ) - (U.card : ℝ)) / 2)) := by
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hR : (s' : ℝ) ≤ (U.card : ℝ) + 2 * (EP.card : ℝ) := by exact_mod_cast hEP_bound
    linarith
  convert hres using 3
  congr 1; ext ori; simp [Good]

set_option maxHeartbeats 400000 in
/-- **Proposition 2 (Field-Independent Fitting-Rank Barrier for `T_n`):**
    Under `ABGMMInput`, for every choice of field `F = F(n)`, there exists `N` such that
    for all `n ≥ N`, `P(fr_{F(n)}(T_n) ≥ n / (80 log₂ n)) ≥ 1 - 1 / n`. -/
theorem prop2_abgmm_fitting_rank_barrier.{u} (hABGMM : ABGMMInput.{u})
    (F : ℕ → Type u) [∀ n, Field (F n)] :
    ∃ N : ℕ, 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      randomTournamentProb n (fun ori =>
        (n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ)) ≥
        1 - 1 / (n : ℝ) := by
  -- Choose `N = 256` (so `n ≥ 256`, `log₂ n ≥ 8`, `2^{5/2} n^{-4} < 1/2`, etc.).
  refine ⟨256, by norm_num, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_ge8 : (8 : ℝ) ≤ log2 (n : ℝ) := by
    unfold log2
    rw [le_div_iff₀ (Real.log_pos one_lt_two)]
    have h256 : (2 : ℝ) ^ 8 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
    have hlog := Real.log_le_log (by positivity) h256
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hL_pos : 0 < log2 (n : ℝ) := by linarith
  set k := Nat.floor ((n : ℝ) / (80 * log2 (n : ℝ)))
  -- If `k = 0`, then `n / (80 log₂ n) < 1 ≤ fittingRank`, so probability is `1 ≥ 1 - 1/n`!
  by_cases hk0 : k = 0
  · have hlt1 : (n : ℝ) / (80 * log2 (n : ℝ)) < 1 := by
      have h1 := Nat.lt_floor_add_one ((n : ℝ) / (80 * log2 (n : ℝ)))
      have hk0' : Nat.floor ((n : ℝ) / (80 * log2 (n : ℝ))) = 0 := hk0
      rw [hk0'] at h1; simpa using h1
    have hall : ∀ ori : TournamentBits n,
        (n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ) := by
      intro ori
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h1 : (1 : ℝ) ≤ expSpernerCapacity (tournamentOfBits n ori) :=
        Real.one_le_rpow (by norm_num) (spernerCapacity_nonneg _)
      have h2 := expSpernerCapacity_le_fittingRank (F := F n) (tournamentOfBits n ori)
      linarith
    unfold randomTournamentProb
    rw [Finset.filter_true_of_mem (fun ori _ => hall ori), Finset.card_univ, div_self (by positivity)]
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_le : (k : ℝ) ≤ (n : ℝ) / (80 * log2 (n : ℝ)) :=
      Nat.floor_le (by positivity)
    obtain ⟨Fam, hFam_card, hFam_prop, hFam_mem⟩ :=
      hABGMM.regular_submatrix_patterns n (F n) k (by omega) hk1
    -- Bound the bad event `Bad := {ori : fittingRank < n / (80 log₂ n)} ⊆ {ori : fittingRank ≤ k}`.
    -- Wait: if `fittingRank < n / (80 log₂ n)`, since `fittingRank` is a `ℕ`, `fittingRank ≤ k`!
    set Bad := Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ ((n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ)))
    -- Every `ori ∈ Bad` satisfies `∃ U, k', s', P ∈ Fam U k' s'` compatible with `T_n` with
    -- `80 log₂ n ≤ U.card`, `1 ≤ k' ≤ U.card`, `k'/U.card ≤ k/n`, `U.card²/(4 k') ≤ s'`.
    let ValidIdx := ((Finset.univ : Finset (Finset (Fin n))).filter (fun U => (80 * log2 (n : ℝ)) ≤ (U.card : ℝ))) ×ˢ
      ((Finset.Icc 1 n) ×ˢ (Finset.range (n * n + 1)))
    have hBad_sub : Bad ⊆
        (ValidIdx.filter (fun idx =>
          idx.2.1 ≤ idx.1.card ∧
          (idx.2.1 : ℝ) / (idx.1.card : ℝ) ≤ (k : ℝ) / (n : ℝ) ∧
          ((idx.1.card : ℝ) ^ 2) / (4 * (idx.2.1 : ℝ)) ≤ (idx.2.2 : ℝ))).biUnion
        (fun idx =>
          (Fam idx.1 idx.2.1 idx.2.2).biUnion (fun P =>
            Finset.univ.filter (fun ori : TournamentBits n =>
              ∀ u ∈ idx.1, ∀ v ∈ idx.1, (tournamentOfBits n ori).edge u v → P u v = false))) := by
      intro ori hori
      have hlt : (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ) < (n : ℝ) / (80 * log2 (n : ℝ)) :=
        lt_of_not_ge (Finset.mem_filter.mp hori).2
      have hfr_le_k : fittingRank (F := F n) (tournamentOfBits n ori) ≤ k :=
        Nat.le_floor hlt.le
      have hne_fr : { r : ℕ | ∃ M : Matrix (Fin n) (Fin n) (F n),
          IsFittingMatrix (tournamentOfBits n ori) M ∧ M.rank = r }.Nonempty :=
        ⟨(1 : Matrix (Fin n) (Fin n) (F n)).rank, 1, ⟨fun _ => by simp,
          fun u v huv => Matrix.one_apply_ne (fun h => (tournamentOfBits n ori).irrefl u (h ▸ huv))⟩, rfl⟩
      obtain ⟨M, hMfit, hMrank⟩ := Nat.sInf_mem hne_fr
      obtain ⟨U, k', s', hk'1, hk'U, hratio, hs'_lb, P, hPmem, hPmatch⟩ :=
        hFam_mem M hMfit.1 (hMrank.le.trans hfr_le_k)
      have hU_ge : 80 * log2 (n : ℝ) ≤ (U.card : ℝ) := by
        have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (hk'1.trans hk'U)
        have h1 : (k' : ℝ) * (n : ℝ) ≤ (k : ℝ) * (U.card : ℝ) := by
          rwa [div_le_div_iff₀ hUpos hn_pos] at hratio
        have hk'1R : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
        have h2 : (n : ℝ) ≤ (k : ℝ) * (U.card : ℝ) := by nlinarith
        have h3 : (k : ℝ) * (U.card : ℝ) ≤ ((n : ℝ) / (80 * log2 (n : ℝ))) * (U.card : ℝ) :=
          mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
        have h4 : (n : ℝ) ≤ (n : ℝ) * (U.card : ℝ) / (80 * log2 (n : ℝ)) := by
          have : ((n : ℝ) / (80 * log2 (n : ℝ))) * (U.card : ℝ) = (n : ℝ) * (U.card : ℝ) / (80 * log2 (n : ℝ)) := by ring
          linarith
        have h5 : (n : ℝ) * (80 * log2 (n : ℝ)) ≤ (n : ℝ) * (U.card : ℝ) :=
          (le_div_iff₀ (by positivity)).mp h4
        nlinarith
      have hs'_le : s' ≤ n * n := by
        rw [← (hFam_prop U k' s' P hPmem).2]
        calc
          ((U ×ˢ U).filter (fun p => P p.1 p.2 = true)).card ≤ (U ×ˢ U).card := Finset.card_filter_le _ _
          _ = U.card * U.card := Finset.card_product U U
          _ ≤ n * n := Nat.mul_le_mul (by simpa using Finset.card_le_univ U) (by simpa using Finset.card_le_univ U)
      refine Finset.mem_biUnion.mpr ⟨(U, k', s'), ?_, Finset.mem_biUnion.mpr ⟨P, hPmem, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_ge⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk'1, hk'U.trans (by simpa using Finset.card_le_univ U)⟩,
            Finset.mem_range.mpr (Nat.lt_succ_of_le hs'_le)⟩⟩, hk'U, hratio, hs'_lb⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv huv => ?_⟩
        rw [hPmatch u hu v hv, hMfit.2 u v huv]
        simp
    -- Bound the probability of each term `(U, k', s')`!
    set GoodIdx := ValidIdx.filter (fun idx =>
      idx.2.1 ≤ idx.1.card ∧
      (idx.2.1 : ℝ) / (idx.1.card : ℝ) ≤ (k : ℝ) / (n : ℝ) ∧
      ((idx.1.card : ℝ) ^ 2) / (4 * (idx.2.1 : ℝ)) ≤ (idx.2.2 : ℝ))
    have hterm_bound : ∀ idx ∈ GoodIdx,
        ∑ P ∈ Fam idx.1 idx.2.1 idx.2.2,
          randomTournamentProb n (fun ori =>
            ∀ u ∈ idx.1, ∀ v ∈ idx.1, (tournamentOfBits n ori).edge u v → P u v = false) ≤
          (2 : ℝ) ^ ((5 / 2 : ℝ) * (idx.1.card : ℝ)) * (n : ℝ) ^ (-5 * (idx.1.card : ℝ)) := by
      intro ⟨U, k', s'⟩ hidx
      rcases Finset.mem_filter.mp hidx with ⟨hval, hk'U, hratio, hs'_lb⟩
      rcases Finset.mem_product.mp hval with ⟨hUfilt, hk's'⟩
      have hU_ge : 80 * log2 (n : ℝ) ≤ (U.card : ℝ) := (Finset.mem_filter.mp hUfilt).2
      have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp (Finset.mem_product.mp hk's').1).1
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by linarith
      have hk'pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'1
      -- `s' ≥ 20 * U.card * log₂ n`!
      have hs'_ge : 20 * (U.card : ℝ) * log2 (n : ℝ) ≤ (s' : ℝ) := by
        have h1 : (k' : ℝ) / (U.card : ℝ) ≤ 1 / (80 * log2 (n : ℝ)) := by
          have hk_div : (k : ℝ) / (n : ℝ) ≤ 1 / (80 * log2 (n : ℝ)) := by
            rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith [(le_div_iff₀ (by positivity)).mp hk_le]
          exact hratio.trans hk_div
        have h2 : 80 * log2 (n : ℝ) * (k' : ℝ) ≤ (U.card : ℝ) := by
          have := (div_le_div_iff₀ hUpos (by positivity)).mp h1
          linarith
        have h3 : 20 * (U.card : ℝ) * log2 (n : ℝ) * (4 * (k' : ℝ)) ≤ (U.card : ℝ) ^ 2 := by
          nlinarith
        have h4 : 20 * (U.card : ℝ) * log2 (n : ℝ) ≤ (U.card : ℝ) ^ 2 / (4 * (k' : ℝ)) := by
          rwa [le_div_iff₀ (by positivity)]
        exact h4.trans hs'_lb
      -- Bound `∑_{P ∈ Fam} prob(P) ≤ |Fam| * 2^{-(s' - U.card)/2}`.
      have hsum_le : ∑ P ∈ Fam U k' s',
            randomTournamentProb n (fun ori =>
              ∀ u ∈ U, ∀ v ∈ U, (tournamentOfBits n ori).edge u v → P u v = false) ≤
          ((Fam U k' s').card : ℝ) * (2 : ℝ) ^ (-(((s' : ℝ) - (U.card : ℝ)) / 2)) := by
        calc
          _ ≤ ∑ _P ∈ Fam U k' s', (2 : ℝ) ^ (-(((s' : ℝ) - (U.card : ℝ)) / 2)) :=
                Finset.sum_le_sum fun P hP =>
                  pattern_compatibility_prob_le U P (hFam_prop U k' s' P hP).1 (hFam_prop U k' s' P hP).2
          _ = ((Fam U k' s').card : ℝ) * (2 : ℝ) ^ (-(((s' : ℝ) - (U.card : ℝ)) / 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      refine hsum_le.trans ?_
      -- Bound `|Fam| ≤ C(n', k')² (n')^{20 k' s'/n'} ≤ 2^{2 n'} · 2^{s'/4}`.
      have hchoose : (Nat.choose U.card k' : ℝ) ≤ (2 : ℝ) ^ U.card := by
        exact_mod_cast Nat.choose_le_two_pow U.card k'
      have hchoose2 : ((Nat.choose U.card k' : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * (U.card : ℝ)) := by
        calc
          (Nat.choose U.card k' : ℝ) ^ 2 ≤ ((2 : ℝ) ^ U.card) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose 2
          _ = (2 : ℝ) ^ (2 * U.card) := by rw [← pow_mul, mul_comm]
          _ = (2 : ℝ) ^ (2 * (U.card : ℝ)) := by rw [← Real.rpow_natCast]; push_cast; rfl
      have hpow_n' : (U.card : ℝ) ^ ((20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ)) ≤
          (2 : ℝ) ^ ((s' : ℝ) / 4) := by
        have hU_le_n : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by simpa using Finset.card_le_univ U)
        have hexp_le : (20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ) ≤ (s' : ℝ) / (4 * log2 (n : ℝ)) := by
          have hk_div : (k' : ℝ) / (U.card : ℝ) ≤ 1 / (80 * log2 (n : ℝ)) :=
            hratio.trans (by rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith [(le_div_iff₀ (by positivity)).mp hk_le])
          have h1 : (20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ) = 20 * (s' : ℝ) * ((k' : ℝ) / (U.card : ℝ)) := by ring
          rw [h1]
          calc
            20 * (s' : ℝ) * ((k' : ℝ) / (U.card : ℝ))
                ≤ 20 * (s' : ℝ) * (1 / (80 * log2 (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hk_div (by positivity)
            _ = (s' : ℝ) / (4 * log2 (n : ℝ)) := by ring
        have h1 : (U.card : ℝ) ^ ((20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ)) ≤
            (n : ℝ) ^ ((20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ)) :=
          Real.rpow_le_rpow hUpos.le hU_le_n (by positivity)
        have h2 : (n : ℝ) ^ ((20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ)) ≤
            (n : ℝ) ^ ((s' : ℝ) / (4 * log2 (n : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hexp_le
        have h3 : (n : ℝ) ^ ((s' : ℝ) / (4 * log2 (n : ℝ))) = (2 : ℝ) ^ ((s' : ℝ) / 4) := by
          have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
          rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; unfold log2; field_simp [(Real.log_pos one_lt_two).ne', (Real.log_pos h1n).ne']
        exact h1.trans (h2.trans_eq h3)
      have hFam_le : ((Fam U k' s').card : ℝ) ≤ (2 : ℝ) ^ (2 * (U.card : ℝ)) * (2 : ℝ) ^ ((s' : ℝ) / 4) :=
        (hFam_card U k' s').trans (mul_le_mul hchoose2 hpow_n' (by positivity) (by positivity))
      calc
        ((Fam U k' s').card : ℝ) * (2 : ℝ) ^ (-(((s' : ℝ) - (U.card : ℝ)) / 2))
            ≤ ((2 : ℝ) ^ (2 * (U.card : ℝ)) * (2 : ℝ) ^ ((s' : ℝ) / 4)) *
                (2 : ℝ) ^ (-(((s' : ℝ) - (U.card : ℝ)) / 2)) :=
              mul_le_mul_of_nonneg_right hFam_le (by positivity)
        _ = (2 : ℝ) ^ ((5 / 2 : ℝ) * (U.card : ℝ)) * (2 : ℝ) ^ (-(s' : ℝ) / 4) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
        _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * (U.card : ℝ)) * (n : ℝ) ^ (-5 * (U.card : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have h2pow : (n : ℝ) ^ (-5 * (U.card : ℝ)) = (2 : ℝ) ^ (-5 * (U.card : ℝ) * log2 (n : ℝ)) := by
                rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
                congr 1; unfold log2; field_simp [(Real.log_pos one_lt_two).ne']
              rw [h2pow]
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              linarith
    -- Now sum over `GoodIdx` grouped by `n' = U.card` (`80 log₂ n ≤ n' ≤ n`), using `C(n, n') ≤ n^{n'}`
    -- and at most `n * (n^2 + 1) ≤ 2 n^3` pairs `(k', s')`!
    have hBad_prob : randomTournamentProb n (fun ori =>
        ¬ ((n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ))) ≤
        1 / (n : ℝ) := by
      -- Union bound from `hBad_sub`.
      have hcard_union : (Bad.card : ℝ) / (Fintype.card (TournamentBits n) : ℝ) ≤
          ∑ idx ∈ GoodIdx, ∑ P ∈ Fam idx.1 idx.2.1 idx.2.2,
            randomTournamentProb n (fun ori =>
              ∀ u ∈ idx.1, ∀ v ∈ idx.1, (tournamentOfBits n ori).edge u v → P u v = false) := by
        unfold randomTournamentProb
        simp_rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 : Bad.card ≤ ∑ idx ∈ GoodIdx,
            ((Fam idx.1 idx.2.1 idx.2.2).biUnion (fun P =>
              Finset.univ.filter (fun ori : TournamentBits n =>
                ∀ u ∈ idx.1, ∀ v ∈ idx.1, (tournamentOfBits n ori).edge u v → P u v = false))).card :=
          (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
        have h2 : ∑ idx ∈ GoodIdx,
            ((Fam idx.1 idx.2.1 idx.2.2).biUnion (fun P =>
              Finset.univ.filter (fun ori : TournamentBits n =>
                ∀ u ∈ idx.1, ∀ v ∈ idx.1, (tournamentOfBits n ori).edge u v → P u v = false))).card ≤
            ∑ idx ∈ GoodIdx, ∑ P ∈ Fam idx.1 idx.2.1 idx.2.2,
              (Finset.univ.filter (fun ori : TournamentBits n =>
                ∀ u ∈ idx.1, ∀ v ∈ idx.1, (tournamentOfBits n ori).edge u v → P u v = false)).card :=
          Finset.sum_le_sum fun idx _ => Finset.card_biUnion_le
        calc
          (Bad.card : ℝ) ≤ ((∑ idx ∈ GoodIdx, ∑ P ∈ Fam idx.1 idx.2.1 idx.2.2,
              (Finset.univ.filter (fun ori : TournamentBits n =>
                ∀ u ∈ idx.1, ∀ v ∈ idx.1, (tournamentOfBits n ori).edge u v → P u v = false)).card : ℕ) : ℝ) :=
            Nat.cast_le.mpr (h1.trans h2)
          _ = _ := by
            push_cast
            apply Finset.sum_congr rfl; intro idx _
            apply Finset.sum_congr rfl; intro P _
            congr 2; ext ori; simp
      have hsum_step : ∑ idx ∈ GoodIdx,
            (2 : ℝ) ^ ((5 / 2 : ℝ) * (idx.1.card : ℝ)) * (n : ℝ) ^ (-5 * (idx.1.card : ℝ)) ≤
          1 / (n : ℝ) := by
        have hGood_sub : GoodIdx ⊆ ValidIdx := Finset.filter_subset _ _
        let Sn' : Finset ℕ := (Finset.range (n + 1)).filter (fun m : ℕ => 80 * log2 (n : ℝ) ≤ (m : ℝ))
        calc
          ∑ idx ∈ GoodIdx,
              (2 : ℝ) ^ ((5 / 2 : ℝ) * (idx.1.card : ℝ)) * (n : ℝ) ^ (-5 * (idx.1.card : ℝ))
              ≤ ∑ idx ∈ ValidIdx,
                  (2 : ℝ) ^ ((5 / 2 : ℝ) * (idx.1.card : ℝ)) * (n : ℝ) ^ (-5 * (idx.1.card : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hGood_sub (fun _ _ _ => by positivity)
          _ = (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => 80 * log2 (n : ℝ) ≤ (U.card : ℝ)),
                (2 : ℝ) ^ ((5 / 2 : ℝ) * (U.card : ℝ)) * (n : ℝ) ^ (-5 * (U.card : ℝ))) *
              (((Finset.Icc 1 n) ×ˢ (Finset.range (n * n + 1))).card : ℝ) := by
                dsimp [ValidIdx]
                rw [Finset.sum_product]
                simp_rw [Finset.sum_const, nsmul_eq_mul]
                rw [← Finset.mul_sum, mul_comm]
          _ ≤ (∑ n' ∈ Sn',
                (n : ℝ) ^ n' * ((2 : ℝ) ^ ((5 / 2 : ℝ) * (n' : ℝ)) * (n : ℝ) ^ (-5 * (n' : ℝ)))) *
              (2 * (n : ℝ) ^ 3) := by
                apply mul_le_mul
                · -- Group `U` by `U.card = n'`: there are `C(n, n') ≤ n^{n'}` subsets of size `n'`.
                  have hfib : ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => 80 * log2 (n : ℝ) ≤ (U.card : ℝ)),
                      (2 : ℝ) ^ ((5 / 2 : ℝ) * (U.card : ℝ)) * (n : ℝ) ^ (-5 * (U.card : ℝ)) =
                      ∑ n' ∈ Sn',
                        ∑ U ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun U => 80 * log2 (n : ℝ) ≤ (U.card : ℝ))).filter (fun U => U.card = n'),
                          (2 : ℝ) ^ ((5 / 2 : ℝ) * (U.card : ℝ)) * (n : ℝ) ^ (-5 * (U.card : ℝ)) := by
                    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
                    intro U hU
                    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ U)),
                      (Finset.mem_filter.mp hU).2⟩
                  rw [hfib]
                  apply Finset.sum_le_sum
                  intro n' _
                  have hconst : ∑ U ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun U => 80 * log2 (n : ℝ) ≤ (U.card : ℝ))).filter (fun U => U.card = n'),
                      (2 : ℝ) ^ ((5 / 2 : ℝ) * (U.card : ℝ)) * (n : ℝ) ^ (-5 * (U.card : ℝ)) =
                      (((Finset.univ.filter (fun U : Finset (Fin n) => 80 * log2 (n : ℝ) ≤ (U.card : ℝ))).filter (fun U => U.card = n')).card : ℝ) *
                        ((2 : ℝ) ^ ((5 / 2 : ℝ) * (n' : ℝ)) * (n : ℝ) ^ (-5 * (n' : ℝ))) := by
                    have h1 : ∀ U ∈ ((Finset.univ.filter (fun U : Finset (Fin n) => 80 * log2 (n : ℝ) ≤ (U.card : ℝ))).filter (fun U => U.card = n')),
                        (2 : ℝ) ^ ((5 / 2 : ℝ) * (U.card : ℝ)) * (n : ℝ) ^ (-5 * (U.card : ℝ)) =
                        (2 : ℝ) ^ ((5 / 2 : ℝ) * (n' : ℝ)) * (n : ℝ) ^ (-5 * (n' : ℝ)) := fun U hU => by
                      rw [(Finset.mem_filter.mp hU).2]
                    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
                  rw [hconst]
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  have hsub_pow : ((Finset.univ.filter (fun U : Finset (Fin n) => 80 * log2 (n : ℝ) ≤ (U.card : ℝ))).filter (fun U => U.card = n')) ⊆
                      (Finset.univ : Finset (Fin n)).powersetCard n' := by
                    intro U hU
                    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hU).2⟩
                  have hcard_le : (((Finset.univ.filter (fun U : Finset (Fin n) => 80 * log2 (n : ℝ) ≤ (U.card : ℝ))).filter (fun U => U.card = n')).card : ℝ) ≤ (n : ℝ) ^ n' := by
                    have h1 : ((Finset.univ.filter (fun U : Finset (Fin n) => 80 * log2 (n : ℝ) ≤ (U.card : ℝ))).filter (fun U => U.card = n')).card ≤ n.choose n' := by
                      calc
                        _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard n').card := Finset.card_le_card hsub_pow
                        _ = n.choose n' := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
                    have h2 : (n.choose n' : ℝ) ≤ (n : ℝ) ^ n' := by
                      have h := Nat.choose_le_pow_div (α := ℝ) n' n
                      have hfac : (1 : ℝ) ≤ (n'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n'
                      exact h.trans (div_le_self (pow_nonneg (Nat.cast_nonneg n) n') hfac)
                    exact (Nat.cast_le.mpr h1).trans h2
                  exact hcard_le
                · rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
                  have hle : n * (n * n + 1) ≤ 2 * n ^ 3 := by nlinarith
                  have hcast : ((n + 1 - 1) * (n * n + 1) : ℕ) ≤ 2 * n ^ 3 := by simpa using hle
                  exact_mod_cast hcast
                · positivity
                · exact Finset.sum_nonneg fun _ _ => by positivity
          _ ≤ 1 / (n : ℝ) := by
                -- For each `n' ≥ 80 * 8 = 640`, `n^{n'} * 2^{(5/2) n'} * n^{-5 n'} = (2^{5/2} n^{-4})^{n'} ≤ (n^{-3})^{n'} ≤ n^{-6}`!
                have hterm_n' : ∀ n' ∈ Sn',
                    (n : ℝ) ^ n' * ((2 : ℝ) ^ ((5 / 2 : ℝ) * (n' : ℝ)) * (n : ℝ) ^ (-5 * (n' : ℝ))) ≤
                      1 / (4 * (n : ℝ) ^ 5) := by
                  intro n' hn'
                  have hn'_ge : (640 : ℝ) ≤ (n' : ℝ) := by
                    linarith [(Finset.mem_filter.mp hn').2]
                  have h2_5_2 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (n : ℝ) := by
                    have h1 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    have h2 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
                    have h3 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
                    linarith
                  have hcombine : (n : ℝ) ^ n' * ((2 : ℝ) ^ ((5 / 2 : ℝ) * (n' : ℝ)) * (n : ℝ) ^ (-5 * (n' : ℝ))) =
                      ((2 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℝ)) ^ (n' : ℝ) := by
                    rw [← Real.rpow_natCast (n : ℝ) n',
                      Real.mul_rpow (by positivity) (by positivity),
                      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hn_pos.le]
                    rw [mul_comm ((n : ℝ) ^ (n' : ℝ)), mul_assoc, ← Real.rpow_add hn_pos]
                    congr 1; congr 1; ring
                  rw [hcombine]
                  have hbase : (2 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℝ) ≤ (n : ℝ) ^ (-3 : ℝ) := by
                    calc
                      (2 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℝ)
                          ≤ (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_right h2_5_2 (by positivity)
                      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by rw [Real.rpow_one]
                      _ = (n : ℝ) ^ (-3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
                  have hpow_le : ((2 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℝ)) ^ (n' : ℝ) ≤
                      ((n : ℝ) ^ (-3 : ℝ)) ^ (n' : ℝ) :=
                    Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg _)
                  refine hpow_le.trans ?_
                  rw [← Real.rpow_mul hn_pos.le]
                  have h6 : (n : ℝ) ^ (-3 * (n' : ℝ)) ≤ (n : ℝ) ^ (-6 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
                  refine h6.trans ?_
                  rw [Real.rpow_neg hn_pos.le, show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast,
                    one_div, inv_le_inv₀ (by positivity) (by positivity)]
                  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
                  nlinarith [pow_pos hn_pos 5]
                have hsum_n' : ∑ n' ∈ Sn',
                    (n : ℝ) ^ n' * ((2 : ℝ) ^ ((5 / 2 : ℝ) * (n' : ℝ)) * (n : ℝ) ^ (-5 * (n' : ℝ))) ≤
                    ((n : ℝ) + 1) * (1 / (4 * (n : ℝ) ^ 5)) := by
                  calc
                    _ ≤ ∑ _n' ∈ Sn',
                          (1 / (4 * (n : ℝ) ^ 5)) := Finset.sum_le_sum hterm_n'
                    _ = (Sn'.card : ℝ) *
                          (1 / (4 * (n : ℝ) ^ 5)) := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ ((n : ℝ) + 1) * (1 / (4 * (n : ℝ) ^ 5)) := by
                          apply mul_le_mul_of_nonneg_right _ (by positivity)
                          have hle : Sn'.card ≤ n + 1 :=
                            (Finset.card_filter_le _ _).trans (by simp)
                          exact_mod_cast hle
                calc
                  (∑ n' ∈ Sn',
                      (n : ℝ) ^ n' * ((2 : ℝ) ^ ((5 / 2 : ℝ) * (n' : ℝ)) * (n : ℝ) ^ (-5 * (n' : ℝ)))) *
                    (2 * (n : ℝ) ^ 3)
                      ≤ (((n : ℝ) + 1) * (1 / (4 * (n : ℝ) ^ 5))) * (2 * (n : ℝ) ^ 3) :=
                        mul_le_mul_of_nonneg_right hsum_n' (by positivity)
                  _ = ((n : ℝ) + 1) / (2 * (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
                  _ ≤ 1 / (n : ℝ) := by
                        rw [div_le_div_iff₀ (by positivity) hn_pos]
                        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
                        nlinarith
      have hres := hcard_union.trans ((Finset.sum_le_sum hterm_bound).trans hsum_step)
      unfold randomTournamentProb
      convert hres using 3
      congr 1; ext ori; simp [Bad]
    -- Complement probability.
    have hcomp : randomTournamentProb n (fun ori =>
        (n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ)) =
        1 - randomTournamentProb n (fun ori =>
          ¬ ((n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ))) := by
      unfold randomTournamentProb
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (TournamentBits n)))
        (p := fun ori : TournamentBits n =>
          (n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ))
      have hR : ((Finset.univ.filter (fun ori : TournamentBits n =>
          (n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ))).card : ℝ) +
          ((Finset.univ.filter (fun ori : TournamentBits n =>
          ¬ ((n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ)))).card : ℝ) =
          (Fintype.card (TournamentBits n) : ℝ) := by exact_mod_cast hadd
      have htot : (Fintype.card (TournamentBits n) : ℝ) ≠ 0 := by positivity
      have hdiv : ((Finset.univ.filter (fun ori : TournamentBits n =>
          (n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ))).card : ℝ) /
          (Fintype.card (TournamentBits n) : ℝ) +
          ((Finset.univ.filter (fun ori : TournamentBits n =>
          ¬ ((n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ)))).card : ℝ) /
          (Fintype.card (TournamentBits n) : ℝ) = 1 := by
        rw [← add_div, hR, div_self htot]
      have hsame : ((Finset.univ.filter (fun ori : TournamentBits n =>
          ¬ ((n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ)))).card : ℝ) =
          ((@Finset.filter _ (fun ori : TournamentBits n =>
          ¬ ((n : ℝ) / (80 * log2 (n : ℝ)) ≤ (fittingRank (F := F n) (tournamentOfBits n ori) : ℝ)))
          (fun _ => Classical.propDecidable _) Finset.univ).card : ℝ) := by
        congr 2; ext ori; simp
      rw [hsame] at hdiv
      linarith
    linarith

/-! ### Theorem 6, Parts 1 & 3: Sparse Fooling-Matrix Packing -/

/-- Kronecker product of two fooling matrices is a fooling matrix with multiplicative rank
    and row/column weights. -/
theorem fooling_kronecker {V₁ V₂ : Type} {F : Type*} [Fintype V₁] [Fintype V₂] [Field F]
    {A : Matrix V₁ V₁ F} {B : Matrix V₂ V₂ F}
    (hA : IsFoolingMatrix A) (hB : IsFoolingMatrix B) :
    let K : Matrix (V₁ × V₂) (V₁ × V₂) F := fun p q => A p.1 q.1 * B p.2 q.2
    IsFoolingMatrix K ∧
    K.rank ≤ A.rank * B.rank ∧
    maxRowWeight K ≤ maxRowWeight A * maxRowWeight B ∧
    maxColWeight K ≤ maxColWeight A * maxColWeight B := by
  intro K
  refine ⟨⟨fun ⟨u, v⟩ => mul_ne_zero (hA.1 u) (hB.1 v), fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne => ?_⟩, ?_, ?_, ?_⟩
  · dsimp [K]
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun h => hne (by rw [h])
      have h0 := hB.2 v₁ v₂ hv
      calc
        A u₁ u₁ * B v₁ v₂ * (A u₁ u₁ * B v₂ v₁) = (A u₁ u₁ * A u₁ u₁) * (B v₁ v₂ * B v₂ v₁) := by ring
        _ = 0 := by rw [h0, mul_zero]
    · have h0 := hA.2 u₁ u₂ hu
      calc
        A u₁ u₂ * B v₁ v₂ * (A u₂ u₁ * B v₂ v₁) = (A u₁ u₂ * A u₂ u₁) * (B v₁ v₂ * B v₂ v₁) := by ring
        _ = 0 := by rw [h0, zero_mul]
  · -- Rank bound `K.rank ≤ A.rank * B.rank` via rank factorization!
    let rA := A.rank; let rB := B.rank
    let bA : Module.Basis (Fin rA) F (LinearMap.range A.mulVecLin) := (Module.finBasis F _).reindex (finCongr rfl)
    let bB : Module.Basis (Fin rB) F (LinearMap.range B.mulVecLin) := (Module.finBasis F _).reindex (finCongr rfl)
    let A1 : Matrix V₁ (Fin rA) F := fun i r => (bA r : V₁ → F) i
    let A2 : Matrix (Fin rA) V₁ F := fun r j => bA.repr ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ r
    let B1 : Matrix V₂ (Fin rB) F := fun i r => (bB r : V₂ → F) i
    let B2 : Matrix (Fin rB) V₂ F := fun r j => bB.repr ⟨B.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ r
    have hAfac : A = A1 * A2 := by
      ext i j; rw [Matrix.mul_apply]
      have hrep := bA.sum_repr ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
      have hval := congrFun (congrArg Subtype.val hrep) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
      rw [← hval]; apply Finset.sum_congr rfl; intro r _; dsimp [A1, A2]; ring
    have hBfac : B = B1 * B2 := by
      ext i j; rw [Matrix.mul_apply]
      have hrep := bB.sum_repr ⟨B.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
      have hval := congrFun (congrArg Subtype.val hrep) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
      rw [← hval]; apply Finset.sum_congr rfl; intro r _; dsimp [B1, B2]; ring
    let P : Matrix (V₁ × V₂) (Fin rA × Fin rB) F := fun p uv => A1 p.1 uv.1 * B1 p.2 uv.2
    let Q : Matrix (Fin rA × Fin rB) (V₁ × V₂) F := fun uv q => A2 uv.1 q.1 * B2 uv.2 q.2
    have hKfac : K = P * Q := by
      ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
      rw [Matrix.mul_apply]
      dsimp only [K, P, Q]
      conv_lhs => rw [hAfac, hBfac, Matrix.mul_apply, Matrix.mul_apply]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; ring
    rw [hKfac]
    have h1 : (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
    have h2 : P.rank ≤ Fintype.card (Fin rA × Fin rB) := by
      calc
        P.rank = Module.finrank F (LinearMap.range P.mulVecLin) := rfl
        _ ≤ Module.finrank F (Fin rA × Fin rB → F) := LinearMap.finrank_range_le P.mulVecLin
        _ = Fintype.card (Fin rA × Fin rB) := by simp [Module.finrank_pi_fintype]
    simpa [Fintype.card_prod, Fintype.card_fin] using h1.trans h2
  · -- `maxRowWeight K ≤ maxRowWeight A * maxRowWeight B`.
    unfold maxRowWeight
    apply Finset.sup_le
    intro ⟨u, v⟩ _
    have hsub : Finset.univ.filter (fun q : V₁ × V₂ => K (u, v) q ≠ 0) ⊆
        (Finset.univ.filter (fun u' => A u u' ≠ 0)) ×ˢ (Finset.univ.filter (fun v' => B v v' ≠ 0)) := by
      intro ⟨u', v'⟩ h
      have hne := (Finset.mem_filter.mp h).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hne⟩⟩
    calc
      rowWeight K (u, v) ≤ ((Finset.univ.filter (fun u' => A u u' ≠ 0)) ×ˢ
          (Finset.univ.filter (fun v' => B v v' ≠ 0))).card := Finset.card_le_card hsub
      _ = rowWeight A u * rowWeight B v := Finset.card_product _ _
      _ ≤ maxRowWeight A * maxRowWeight B :=
          Nat.mul_le_mul (Finset.le_sup (f := rowWeight A) (Finset.mem_univ u))
            (Finset.le_sup (f := rowWeight B) (Finset.mem_univ v))
  · -- `maxColWeight K ≤ maxColWeight A * maxColWeight B`.
    unfold maxColWeight
    apply Finset.sup_le
    intro ⟨u, v⟩ _
    have hsub : Finset.univ.filter (fun p : V₁ × V₂ => K p (u, v) ≠ 0) ⊆
        (Finset.univ.filter (fun u' => A u' u ≠ 0)) ×ˢ (Finset.univ.filter (fun v' => B v' v ≠ 0)) := by
      intro ⟨u', v'⟩ h
      have hne := (Finset.mem_filter.mp h).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hne⟩⟩
    calc
      colWeight K (u, v) ≤ ((Finset.univ.filter (fun u' => A u' u ≠ 0)) ×ˢ
          (Finset.univ.filter (fun v' => B v' v ≠ 0))).card := Finset.card_le_card hsub
      _ = colWeight A u * colWeight B v := Finset.card_product _ _
      _ ≤ maxColWeight A * maxColWeight B :=
          Nat.mul_le_mul (Finset.le_sup (f := colWeight A) (Finset.mem_univ u))
            (Finset.le_sup (f := colWeight B) (Finset.mem_univ v))

/-- Quasirandomness property `E_n(L₀)`: every ordered pair of disjoint `L₀`-subsets `A, B ⊆ Fin n`
    has at least `L₀² / 3` arcs from `A` to `B`. -/
def IsQuasirandomTournament {n : ℕ} (T : DiGraph (Fin n)) (L₀ : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), Disjoint A B → A.card = L₀ → B.card = L₀ →
    L₀ * L₀ ≤ 3 * ((A ×ˢ B).filter (fun p => T.edge p.1 p.2)).card

/-- Deterministic greedy block-diagonal packing (Theorem 6, Step 3):
    If `B` is a fooling matrix on `Fin m` (`m ≥ 1`) of rank `r` whose constraint oriented graph
    `H` (`v → u` iff `u ≠ v ∧ B u v ≠ 0`) embeds into every subset `U ⊆ Fin n` of size `≥ K`,
    then `fr_F(T) ≤ (n / m) * r + K`. -/
theorem greedy_packing_fittingRank_le {n m : ℕ} {F : Type*} [Field F] (hm : 1 ≤ m)
    {T : DiGraph (Fin n)} (hT : IsOriented T) {B : Matrix (Fin m) (Fin m) F} (hB : IsFoolingMatrix B) (K : ℕ)
    (hembed : ∀ U : Finset (Fin n), K ≤ U.card →
      ∃ φ : Fin m ↪ Fin n, (∀ i, φ i ∈ U) ∧
        ∀ u v : Fin m, u ≠ v → B u v ≠ 0 → T.edge (φ v) (φ u)) :
    fittingRank (F := F) T ≤ (n / m) * B.rank + K := by
  -- Prove by strong induction on `|U|` for any `U : Finset (Fin n)` that `T[U]` has a fitting
  -- matrix of rank `≤ (U.card / m) * B.rank + K`!
  have hstrong : ∀ s : ℕ, ∀ U : Finset (Fin n), U.card = s →
      ∃ M : Matrix U U F, IsFittingMatrix (inducedSubdigraph T U) M ∧
        M.rank ≤ (U.card / m) * B.rank + K := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro U hcard
      by_cases hUK : K ≤ U.card
      · obtain ⟨φ, hφU, hφedge⟩ := hembed U hUK
        let img : Finset (Fin n) := Finset.univ.image φ
        have himg_sub : img ⊆ U := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hφU i
        have himg_card : img.card = m := by
          rw [Finset.card_image_of_injective _ φ.injective, Finset.card_fin]
        let U' : Finset (Fin n) := U \ img
        have hU'_card : U'.card = s - m := by
          rw [Finset.card_sdiff_of_subset himg_sub, hcard, himg_card]
        have hlt : s - m < s := by
          have hmle : m ≤ s := by rw [← hcard, ← himg_card]; exact Finset.card_le_card himg_sub
          omega
        obtain ⟨M', hM'fit, hM'rank⟩ := ih (s - m) hlt U' hU'_card
        -- Block-diagonal matrix on `U` combining `B` on `img` and `M'` on `U'`.
        let M : Matrix U U F := fun x y =>
          if hx : x.1 ∈ img then
            if hy : y.1 ∈ img then
              B (Classical.choose (Finset.mem_image.mp hx)) (Classical.choose (Finset.mem_image.mp hy))
            else 0
          else
            if hy : y.1 ∈ img then 0
            else M' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩
        refine ⟨M, ⟨?_, ?_⟩, ?_⟩
        · intro x
          dsimp [M]
          by_cases hx : x.1 ∈ img
          · simp only [hx, dite_true]; exact hB.1 _
          · simp only [hx, dite_false]; exact hM'fit.1 _
        · intro x y hxy
          dsimp [M]
          by_cases hx : x.1 ∈ img <;> by_cases hy : y.1 ∈ img
          · simp only [hx, hy, dite_true]
            set ix := Classical.choose (Finset.mem_image.mp hx)
            set iy := Classical.choose (Finset.mem_image.mp hy)
            have hix : φ ix = x.1 := (Classical.choose_spec (Finset.mem_image.mp hx)).2
            have hiy : φ iy = y.1 := (Classical.choose_spec (Finset.mem_image.mp hy)).2
            have hne : ix ≠ iy := fun h => by
              change T.edge x.1 y.1 at hxy
              rw [← hix, h, hiy] at hxy
              exact T.irrefl _ hxy
            by_contra hBne
            have hrev : T.edge y.1 x.1 := by rw [← hix, ← hiy]; exact hφedge ix iy hne hBne
            exact hT x.1 y.1 hxy hrev
          · simp [hx, hy]
          · simp [hx, hy]
          · simp only [hx, hy, dite_false]; exact hM'fit.2 _ _ hxy
        · -- Rank of block-diagonal matrix `≤ B.rank + M'.rank`!
          have hrank_add : M.rank ≤ B.rank + M'.rank := by
            -- Split `M = M_img + M_rem` where `M_img` is supported on `img × img` (rank ≤ B.rank)
            -- and `M_rem` is supported on `U' × U'` (rank ≤ M'.rank)!
            let M₁ : Matrix U U F := fun x y =>
              if hx : x.1 ∈ img then
                if hy : y.1 ∈ img then
                  B (Classical.choose (Finset.mem_image.mp hx)) (Classical.choose (Finset.mem_image.mp hy))
                else 0
              else 0
            let M₂ : Matrix U U F := fun x y =>
              if hx : x.1 ∈ img then 0
              else if hy : y.1 ∈ img then 0
              else M' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩
            have hM_eq : M = M₁ + M₂ := by
              ext x y
              rw [Matrix.add_apply]
              by_cases hx : x.1 ∈ img <;> by_cases hy : y.1 ∈ img <;> simp [M, M₁, M₂, hx, hy]
            have h1 : M₁.rank ≤ B.rank := by
              let P : Matrix U (Fin m) F := fun x i =>
                if hx : x.1 ∈ img then if Classical.choose (Finset.mem_image.mp hx) = i then 1 else 0 else 0
              let Q : Matrix (Fin m) U F := fun j y =>
                if hy : y.1 ∈ img then if Classical.choose (Finset.mem_image.mp hy) = j then 1 else 0 else 0
              have hM1 : M₁ = P * B * Q := by
                ext x y
                rw [Matrix.mul_apply]
                by_cases hx : x.1 ∈ img <;> by_cases hy : y.1 ∈ img
                · have hL : M₁ x y = B (Classical.choose (Finset.mem_image.mp hx))
                      (Classical.choose (Finset.mem_image.mp hy)) := by simp [M₁, hx, hy]
                  rw [hL]; symm
                  rw [Finset.sum_eq_single (Classical.choose (Finset.mem_image.mp hy))]
                  · simp only [Q, hy, dite_true, ↓reduceIte, mul_one, Matrix.mul_apply]
                    rw [Finset.sum_eq_single (Classical.choose (Finset.mem_image.mp hx))]
                    · simp [P, hx]
                    · intro a _ ha
                      dsimp only [P]
                      rw [dif_pos hx, if_neg ha.symm, zero_mul]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro b _ hb
                    dsimp only [Q]
                    rw [dif_pos hy, if_neg hb.symm, mul_zero]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · have hL : M₁ x y = 0 := by simp [M₁, hx, hy]
                  rw [hL]; symm
                  apply Finset.sum_eq_zero; intro b _; simp [Q, hy]
                · have hL : M₁ x y = 0 := by simp [M₁, hx, hy]
                  rw [hL]; symm
                  apply Finset.sum_eq_zero; intro b _
                  have hpb : (P * B) x b = 0 := by
                    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro a _; simp [P, hx]
                  rw [hpb, zero_mul]
                · have hL : M₁ x y = 0 := by simp [M₁, hx, hy]
                  rw [hL]; symm
                  apply Finset.sum_eq_zero; intro b _; simp [Q, hy]
              rw [hM1]
              exact (Matrix.rank_mul_le_left (P * B) Q).trans (Matrix.rank_mul_le_right P B)
            have h2 : M₂.rank ≤ M'.rank := by
              let P : Matrix U U' F := fun x u => if x.1 = u.1 then 1 else 0
              let Q : Matrix U' U F := fun v y => if v.1 = y.1 then 1 else 0
              have hM2 : M₂ = P * M' * Q := by
                ext x y
                rw [Matrix.mul_apply]
                by_cases hx : x.1 ∈ img <;> by_cases hy : y.1 ∈ img
                · have hL : M₂ x y = 0 := by simp [M₂, hx, hy]
                  rw [hL]; symm
                  apply Finset.sum_eq_zero; intro v _
                  have hvy : v.1 ≠ y.1 := fun h => (Finset.mem_sdiff.mp v.2).2 (h ▸ hy)
                  simp [Q, hvy]
                · have hL : M₂ x y = 0 := by simp [M₂, hx, hy]
                  rw [hL]; symm
                  apply Finset.sum_eq_zero; intro v _
                  have hpm : (P * M') x v = 0 := by
                    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro u _
                    have hxu : x.1 ≠ u.1 := fun h => (Finset.mem_sdiff.mp u.2).2 (h ▸ hx)
                    simp [P, hxu]
                  rw [hpm, zero_mul]
                · have hL : M₂ x y = 0 := by simp [M₂, hx, hy]
                  rw [hL]; symm
                  apply Finset.sum_eq_zero; intro v _
                  have hvy : v.1 ≠ y.1 := fun h => (Finset.mem_sdiff.mp v.2).2 (h ▸ hy)
                  simp [Q, hvy]
                · let ux : U' := ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
                  let vy : U' := ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩
                  have hL : M₂ x y = M' ux vy := by simp [M₂, hx, hy, ux, vy]
                  rw [hL]; symm
                  rw [Finset.sum_eq_single vy]
                  · simp only [Q, vy, ↓reduceIte, mul_one, Matrix.mul_apply]
                    rw [Finset.sum_eq_single ux]
                    · simp [P, ux]
                    · intro u _ hu; simp [P, show x.1 ≠ u.1 from fun h => hu (Subtype.ext h.symm)]
                    · intro h; exact absurd (Finset.mem_univ ux) h
                  · intro v _ hv; simp [Q, show v.1 ≠ y.1 from fun h => hv (Subtype.ext h)]
                  · intro h; exact absurd (Finset.mem_univ vy) h
              rw [hM2]
              exact (Matrix.rank_mul_le_left (P * M') Q).trans (Matrix.rank_mul_le_right P M')
            have hadd_rk : (M₁ + M₂).rank ≤ M₁.rank + M₂.rank := by
              have hle_sup : LinearMap.range (M₁ + M₂).mulVecLin ≤
                  LinearMap.range M₁.mulVecLin ⊔ LinearMap.range M₂.mulVecLin := by
                rintro v ⟨x, rfl⟩
                have hadd_mv : (M₁ + M₂).mulVecLin x = M₁.mulVecLin x + M₂.mulVecLin x := by
                  simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
                rw [hadd_mv]
                exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
              have hsup := Submodule.finrank_sup_add_finrank_inf_eq
                (LinearMap.range M₁.mulVecLin) (LinearMap.range M₂.mulVecLin)
              have hmono := Submodule.finrank_mono hle_sup
              unfold Matrix.rank
              omega
            rw [hM_eq]
            exact hadd_rk.trans (Nat.add_le_add h1 h2)
          have hdiv : U'.card / m + 1 = U.card / m := by
            rw [hU'_card, ← hcard]
            have hmle : m ≤ U.card := by rw [← himg_card]; exact Finset.card_le_card himg_sub
            have h1 : (U.card - m + m) / m = (U.card - m) / m + 1 := Nat.add_div_right _ hm
            rw [Nat.sub_add_cancel hmle] at h1
            exact h1.symm
          calc
            M.rank ≤ B.rank + M'.rank := hrank_add
            _ ≤ B.rank + ((U'.card / m) * B.rank + K) := Nat.add_le_add_left hM'rank _
            _ = (U'.card / m + 1) * B.rank + K := by ring
            _ = (U.card / m) * B.rank + K := by rw [hdiv]
      · -- Base case: `U.card < K`, identity matrix fits `T[U]` with rank `U.card ≤ K`!
        refine ⟨1, ⟨fun _ => by simp,
          fun x y hxy => Matrix.one_apply_ne (fun h => by
            change T.edge x.1 y.1 at hxy; subst h; exact T.irrefl x.1 hxy)⟩, ?_⟩
        rw [Matrix.rank_one, Fintype.card_coe]
        omega
  obtain ⟨M, hMfit, hMrank⟩ := hstrong n Finset.univ (by simp)
  -- Transport `M` from `Finset.univ` to `Fin n`.
  let e : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfit_fin : IsFittingMatrix T (Matrix.reindex e.symm e.symm M) :=
    ⟨fun v => hMfit.1 (e v), fun u v huv => hMfit.2 (e u) (e v) huv⟩
  have hle_sInf : fittingRank (F := F) T ≤ (Matrix.reindex e.symm e.symm M).rank :=
    Nat.sInf_le ⟨Matrix.reindex e.symm e.symm M, hfit_fin, rfl⟩
  have hrank_eq : (Matrix.reindex e.symm e.symm M).rank = M.rank := by
    have h1 := Matrix.rank_submatrix_le M e e
    have h2 := Matrix.rank_submatrix_le (Matrix.reindex e.symm e.symm M) e.symm e.symm
    have hsub : Matrix.reindex e.symm e.symm M = M.submatrix e e := rfl
    have hback : (Matrix.reindex e.symm e.symm M).submatrix e.symm e.symm = M := by
      ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hback] at h2
    exact le_antisymm (by rwa [hsub]) h2
  rw [hrank_eq] at hle_sInf
  simpa using hle_sInf.trans hMrank

/-! ### Quasirandomness Averaging, Deterministic Embedding, and Hoeffding Bound -/

/-- Averaging lemma: in an `L₀`-quasirandom tournament `T`, for any disjoint `S₀, A ⊆ Fin n`
    with `S₀.card = L₀` (`1 ≤ L₀`) and `L₀ ≤ A.card`, at least `L₀ * A.card / 3` arcs go
    from `S₀` to `A` (and symmetrically from `A` to `S₀`). -/
theorem quasirandom_avg_out {n L₀ : ℕ} (hL₀ : 1 ≤ L₀) {T : DiGraph (Fin n)}
    (hQ : IsQuasirandomTournament T L₀) {S₀ A : Finset (Fin n)}
    (hdisj : Disjoint S₀ A) (hS₀ : S₀.card = L₀) (hA : L₀ ≤ A.card) :
    L₀ * A.card ≤ 3 * ((S₀ ×ˢ A).filter (fun p => T.edge p.1 p.2)).card := by
  have hsum : ∑ A₀ ∈ A.powersetCard L₀, L₀ * L₀ ≤
      ∑ A₀ ∈ A.powersetCard L₀, 3 * ((S₀ ×ˢ A₀).filter (fun p => T.edge p.1 p.2)).card := by
    apply Finset.sum_le_sum
    intro A₀ hA₀
    rcases Finset.mem_powersetCard.mp hA₀ with ⟨hsub, hcard⟩
    exact hQ S₀ A₀ (Finset.disjoint_of_subset_right hsub hdisj) hS₀ hcard
  rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, ← Finset.mul_sum] at hsum
  -- Double count `∑_{A₀ ∈ powersetCard L₀ A} |(S₀ ×ˢ A₀).filter edge|`.
  have hdouble : ∑ A₀ ∈ A.powersetCard L₀, ((S₀ ×ˢ A₀).filter (fun p => T.edge p.1 p.2)).card =
      ((S₀ ×ˢ A).filter (fun p => T.edge p.1 p.2)).card * (A.card - 1).choose (L₀ - 1) := by
    have h1 : ∀ A₀ ∈ A.powersetCard L₀,
        ((S₀ ×ˢ A₀).filter (fun p => T.edge p.1 p.2)).card =
        ∑ p ∈ (S₀ ×ˢ A).filter (fun p => T.edge p.1 p.2), if p.2 ∈ A₀ then 1 else 0 := by
      intro A₀ hA₀
      have hsub := (Finset.mem_powersetCard.mp hA₀).1
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨hu, hv⟩, he⟩ => ⟨⟨⟨hu, hsub hv⟩, he⟩, hv⟩, fun ⟨⟨⟨hu, _⟩, he⟩, hv⟩ => ⟨⟨hu, hv⟩, he⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ p ∈ (S₀ ×ˢ A).filter (fun p => T.edge p.1 p.2),
        ∑ A₀ ∈ A.powersetCard L₀, (if p.2 ∈ A₀ then 1 else 0) = (A.card - 1).choose (L₀ - 1) := by
      intro ⟨u, v⟩ hp
      have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : ((A.powersetCard L₀).filter (fun A₀ => v ∈ A₀)).card =
          ((A.erase v).powersetCard (L₀ - 1)).card := by
        refine Finset.card_bij (fun A₀ _ => A₀.erase v) ?_ ?_ ?_
        · intro A₀ hA₀
          rcases Finset.mem_filter.mp hA₀ with ⟨hpc, hvA₀⟩
          rcases Finset.mem_powersetCard.mp hpc with ⟨hsub, hcard⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hsub, ?_⟩
          rw [Finset.card_erase_of_mem hvA₀, hcard]
        · intro A₁ hA₁ A₂ hA₂ heq
          have hv1 := (Finset.mem_filter.mp hA₁).2
          have hv2 := (Finset.mem_filter.mp hA₂).2
          rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
        · intro B hB
          rcases Finset.mem_powersetCard.mp hB with ⟨hsub, hcard⟩
          have hvnotB : v ∉ B := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          refine ⟨insert v B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hvA (hsub.trans (Finset.erase_subset v A)), ?_⟩,
            Finset.mem_insert_self v B⟩, Finset.erase_insert hvnotB⟩
          rw [Finset.card_insert_of_notMem hvnotB, hcard]; omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hvA]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  rw [hdouble] at hsum
  have hchoose_id : A.card.choose L₀ * L₀ = A.card * (A.card - 1).choose (L₀ - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (A.card - 1) (L₀ - 1)
    have hA1 : A.card - 1 + 1 = A.card := by omega
    have hL1 : L₀ - 1 + 1 = L₀ := by omega
    rw [hA1, hL1] at h1
    linarith
  have hchoose_pos : 0 < (A.card - 1).choose (L₀ - 1) :=
    Nat.choose_pos (by omega)
  have hmul : (L₀ * A.card) * (A.card - 1).choose (L₀ - 1) ≤
      (3 * ((S₀ ×ˢ A).filter (fun p => T.edge p.1 p.2)).card) * (A.card - 1).choose (L₀ - 1) := by
    calc
      (L₀ * A.card) * (A.card - 1).choose (L₀ - 1)
          = L₀ * (A.card * (A.card - 1).choose (L₀ - 1)) := by ring
      _ = L₀ * (A.card.choose L₀ * L₀) := by rw [hchoose_id]
      _ = A.card.choose L₀ * (L₀ * L₀) := by ring
      _ ≤ 3 * (((S₀ ×ˢ A).filter (fun p => T.edge p.1 p.2)).card * (A.card - 1).choose (L₀ - 1)) := hsum
      _ = (3 * ((S₀ ×ˢ A).filter (fun p => T.edge p.1 p.2)).card) * (A.card - 1).choose (L₀ - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hchoose_pos

/-- Symmetric averaging lemma for arcs from `A` to `S₀`. -/
theorem quasirandom_avg_in {n L₀ : ℕ} (hL₀ : 1 ≤ L₀) {T : DiGraph (Fin n)}
    (hQ : IsQuasirandomTournament T L₀) {S₀ A : Finset (Fin n)}
    (hdisj : Disjoint S₀ A) (hS₀ : S₀.card = L₀) (hA : L₀ ≤ A.card) :
    L₀ * A.card ≤ 3 * ((A ×ˢ S₀).filter (fun p => T.edge p.1 p.2)).card := by
  -- Apply `quasirandom_avg_out` to the reversed digraph `T^rev`!
  let Trev : DiGraph (Fin n) := { edge := fun u v => T.edge v u, irrefl := T.irrefl }
  have hQrev : IsQuasirandomTournament Trev L₀ := by
    intro X Y hXY hX hY
    have h := hQ Y X hXY.symm hY hX
    have heq : ((X ×ˢ Y).filter (fun p => Trev.edge p.1 p.2)).card =
        ((Y ×ˢ X).filter (fun p => T.edge p.1 p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, he⟩
        rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, he⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro ⟨v, u⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, he⟩
        rcases Finset.mem_product.mp hmem with ⟨hv, hu⟩
        exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, he⟩, rfl⟩
    rwa [heq]
  have h := quasirandom_avg_out hL₀ hQrev hdisj hS₀ hA
  have heq : ((S₀ ×ˢ A).filter (fun p => Trev.edge p.1 p.2)).card =
      ((A ×ˢ S₀).filter (fun p => T.edge p.1 p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, he⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, he⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨v, u⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, he⟩
      rcases Finset.mem_product.mp hmem with ⟨hv, hu⟩
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, he⟩, rfl⟩
  rwa [heq] at h

/-- Deterministic sequential embedding of any bounded-degree fooling matrix `B` into any
    sufficiently large subset `U` of an `L₀`-quasirandom tournament `T`. -/
theorem quasirandom_embedding {n m L₀ d : ℕ} {F : Type*} [Field F]
    (hm : 1 ≤ m) (hL₀ : 1 ≤ L₀)
    {T : DiGraph (Fin n)} (hQ : IsQuasirandomTournament T L₀)
    {B : Matrix (Fin m) (Fin m) F} (hB : IsFoolingMatrix B)
    (hdeg : ∀ i : Fin m, rowWeight B i + colWeight B i ≤ d + 2)
    {U : Finset (Fin n)} (hU : m * (4 ^ d * L₀) ≤ U.card) :
    ∃ φ : Fin m ↪ Fin n, (∀ i, φ i ∈ U) ∧
      ∀ u v : Fin m, u ≠ v → B u v ≠ 0 → T.edge (φ v) (φ u) := by
  -- Partition `U` into `m` pairwise disjoint blocks `Part i ⊆ U` of size `s₀ := 4^d * L₀`.
  set s₀ := 4 ^ d * L₀
  have hPart_ex : ∀ k : ℕ, k ≤ m →
      ∃ P : Fin k → Finset (Fin n),
        (∀ i, P i ⊆ U) ∧ (∀ i, (P i).card = s₀) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ihk =>
      obtain ⟨P, hPU, hPcard, hPdisj⟩ := ihk (by omega)
      let used : Finset (Fin n) := Finset.univ.biUnion P
      have hused_le : used.card ≤ k * s₀ := by
        calc
          used.card ≤ ∑ i : Fin k, (P i).card := Finset.card_biUnion_le
          _ = ∑ _i : Fin k, s₀ := Finset.sum_congr rfl fun i _ => hPcard i
          _ = k * s₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hrem : s₀ ≤ (U \ used).card := by
        have hsub : used ⊆ U := Finset.biUnion_subset.mpr fun i _ => hPU i
        rw [Finset.card_sdiff_of_subset hsub]
        have : (k + 1) * s₀ ≤ U.card := (Nat.mul_le_mul_right s₀ hk).trans hU
        have : k * s₀ + s₀ = (k + 1) * s₀ := by ring
        omega
      obtain ⟨Pk, hPksub, hPkcard⟩ := Finset.exists_subset_card_eq hrem
      refine ⟨Fin.snoc P Pk, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hPksub.trans Finset.sdiff_subset
        · simpa [Fin.snoc_castSucc] using hPU j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hPkcard
        · simpa [Fin.snoc_castSucc] using hPcard j
      · intro i j hij
        refine Fin.lastCases ?_ (fun i' => ?_) i hij
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [Finset.disjoint_left]
          intro x hxPk hxPj
          have hxnot : x ∉ used := (Finset.mem_sdiff.mp (hPksub hxPk)).2
          exact hxnot (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hxPj⟩)
        · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]
            intro x hxPk hxPi
            have hxnot : x ∉ used := (Finset.mem_sdiff.mp (hPksub hxPk)).2
            exact hxnot (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hxPi⟩)
          · simp only [Fin.snoc_castSucc]
            exact hPdisj i' j' (fun h => hij' (by rw [h]))
  obtain ⟨P, hPU, hPcard, hPdisj⟩ := hPart_ex m le_rfl
  -- Helper: number of active neighbors of `i` among `{0, ..., t - 1}` (excluding `i`).
  let nbr (u v : Fin m) : Prop := u ≠ v ∧ (B u v ≠ 0 ∨ B v u ≠ 0)
  have hnbr_card : ∀ i : Fin m, (Finset.univ.filter (nbr i)).card ≤ d := by
    intro i
    have hsub : Finset.univ.filter (nbr i) ⊆
        (Finset.univ.filter (fun j => j ≠ i ∧ B i j ≠ 0)) ∪
        (Finset.univ.filter (fun j => j ≠ i ∧ B j i ≠ 0)) := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hne, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, h2⟩)
    have hrow_sub : (Finset.univ.filter (fun j => j ≠ i ∧ B i j ≠ 0)).card + 1 ≤ rowWeight B i := by
      have hmem : i ∈ Finset.univ.filter (fun j => B i j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1 i⟩
      have heq : Finset.univ.filter (fun j => j ≠ i ∧ B i j ≠ 0) =
          (Finset.univ.filter (fun j => B i j ≠ 0)).erase i := by
        ext j; simp [Finset.mem_erase, and_comm]
      rw [heq, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ rowWeight B i := Finset.card_pos.mpr ⟨i, hmem⟩
      unfold rowWeight at hpos ⊢; omega
    have hcol_sub : (Finset.univ.filter (fun j => j ≠ i ∧ B j i ≠ 0)).card + 1 ≤ colWeight B i := by
      have hmem : i ∈ Finset.univ.filter (fun j => B j i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1 i⟩
      have heq : Finset.univ.filter (fun j => j ≠ i ∧ B j i ≠ 0) =
          (Finset.univ.filter (fun j => B j i ≠ 0)).erase i := by
        ext j; simp [Finset.mem_erase, and_comm]
      rw [heq, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ colWeight B i := Finset.card_pos.mpr ⟨i, hmem⟩
      unfold colWeight at hpos ⊢; omega
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hdeg i
    omega
  -- Sequential embedding by induction on `t ≤ m`:
  -- Maintain `f : {i : Fin m // i.1 < t} → Fin n` with `f i ∈ P i`, satisfying all arcs among `< t`,
  -- and candidate sets `Cand j ⊆ P j` for `j.1 ≥ t` such that every `x ∈ Cand j` satisfies all arcs
  -- with already-embedded `i.1 < t`, and `(Cand j).card ≥ 4^{d - deg_{<t}(j)} * L₀`!
  have hstep : ∀ t : ℕ, t ≤ m →
      ∃ (f : Fin m → Fin n) (Cand : Fin m → Finset (Fin n)),
        (∀ i : Fin m, i.1 < t → f i ∈ P i) ∧
        (∀ i j : Fin m, i.1 < t → j.1 < t → i ≠ j → B i j ≠ 0 → T.edge (f j) (f i)) ∧
        (∀ j : Fin m, t ≤ j.1 → Cand j ⊆ P j) ∧
        (∀ j : Fin m, t ≤ j.1 →
          4 ^ (d - (Finset.univ.filter (fun i : Fin m => i.1 < t ∧ nbr j i)).card) * L₀ ≤ (Cand j).card) ∧
        (∀ i j : Fin m, i.1 < t → t ≤ j.1 → ∀ x ∈ Cand j,
          (B i j ≠ 0 → T.edge x (f i)) ∧ (B j i ≠ 0 → T.edge (f i) x)) := by
    intro t ht
    induction t with
    | zero =>
      -- Dummy `f` (never queried for `i.1 < 0`), `Cand j = P j`.
      have h0 : 0 < m := hm
      have hne : (P ⟨0, h0⟩).Nonempty := Finset.card_pos.mp (by rw [hPcard]; positivity)
      obtain ⟨x₀, _⟩ := hne
      refine ⟨fun _ => x₀, P, fun _ hi => (Nat.not_lt_zero _ hi).elim,
        fun _ _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => Finset.Subset.refl _, ?_,
        fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
      intro j _
      have hzero : (Finset.univ.filter (fun i : Fin m => i.1 < 0 ∧ nbr j i)).card = 0 := by simp
      rw [hzero, Nat.sub_zero, hPcard]
    | succ t iht =>
      obtain ⟨f, Cand, hfP, hfEdge, hCandP, hCandCard, hCandCompat⟩ := iht (by omega)
      let v : Fin m := ⟨t, ht⟩
      -- For each `j` with `t + 1 ≤ j.1` and `nbr v j`, let `Bad j ⊆ Cand v` be the set of
      -- `u ∈ Cand v` whose required neighborhood in `Cand j` has size `< (Cand j).card / 4`.
      -- By `quasirandom_avg_out` / `quasirandom_avg_in`, `(Bad j).card < L₀`!
      let reqEdge (j : Fin m) (u x : Fin n) : Prop :=
        (B v j ≠ 0 → T.edge x u) ∧ (B j v ≠ 0 → T.edge u x)
      let Bad (j : Fin m) : Finset (Fin n) :=
        (Cand v).filter (fun u => 4 * ((Cand j).filter (reqEdge j u)).card < (Cand j).card)
      have hBad_lt : ∀ j : Fin m, t + 1 ≤ j.1 → nbr v j → (Bad j).card < L₀ := by
        intro j hj hnvj
        have hvj : v ≠ j := hnvj.1
        have hdisj_vj : Disjoint (Cand v) (Cand j) :=
          (hPdisj v j hvj).mono (hCandP v le_rfl) (hCandP j (by omega))
        have hCj_ge : L₀ ≤ (Cand j).card := by
          have h := hCandCard j (by omega)
          have hpow1 : 1 ≤ 4 ^ (d - (Finset.univ.filter (fun i : Fin m => i.1 < t ∧ nbr j i)).card) :=
            Nat.one_le_pow _ _ (by norm_num)
          nlinarith
        by_contra hge
        have hge' : L₀ ≤ (Bad j).card := by omega
        obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hge'
        have hdisj_S₀ : Disjoint S₀ (Cand j) :=
          Finset.disjoint_of_subset_left (hS₀sub.trans (Finset.filter_subset _ _)) hdisj_vj
        -- Since `B` is a fooling matrix and `v ≠ j`, AT MOST ONE of `B v j ≠ 0` and `B j v ≠ 0` holds!
        have hnotboth : ¬ (B v j ≠ 0 ∧ B j v ≠ 0) := fun ⟨h1, h2⟩ =>
          mul_ne_zero h1 h2 (hB.2 v j hvj)
        rcases hnvj.2 with hBvj | hBjv
        · have hBjv0 : ¬ B j v ≠ 0 := fun h => hnotboth ⟨hBvj, h⟩
          have havg := quasirandom_avg_in hL₀ hQ hdisj_S₀ hS₀card hCj_ge
          -- Each `u ∈ S₀` has `4 * |{x ∈ Cand j : T.edge x u}| < |Cand j|`.
          have hsum_lt : 4 * ((Cand j ×ˢ S₀).filter (fun p => T.edge p.1 p.2)).card <
              S₀.card * (Cand j).card := by
            have hcnt : ((Cand j ×ˢ S₀).filter (fun p => T.edge p.1 p.2)).card =
                ∑ u ∈ S₀, ((Cand j).filter (fun x => T.edge x u)).card := by
              rw [← Finset.card_sigma]
              refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
              · intro ⟨x, u⟩ hp
                rcases Finset.mem_filter.mp hp with ⟨hmem, he⟩
                rcases Finset.mem_product.mp hmem with ⟨hx, hu⟩
                exact Finset.mem_sigma.mpr ⟨hu, Finset.mem_filter.mpr ⟨hx, he⟩⟩
              · intro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ h
                exact Prod.ext (by simpa using congrArg Sigma.snd h) (by simpa using congrArg Sigma.fst h)
              · intro ⟨u, x⟩ hs
                rcases Finset.mem_sigma.mp hs with ⟨hu, hx⟩
                rcases Finset.mem_filter.mp hx with ⟨hxC, he⟩
                exact ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxC, hu⟩, he⟩, rfl⟩
            rw [hcnt, Finset.mul_sum]
            have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
            calc
              ∑ u ∈ S₀, 4 * ((Cand j).filter (fun x => T.edge x u)).card
                  < ∑ _u ∈ S₀, (Cand j).card := by
                    apply Finset.sum_lt_sum_of_nonempty hS₀ne
                    intro u hu
                    have hbad := (Finset.mem_filter.mp (hS₀sub hu)).2
                    have heq : (Cand j).filter (reqEdge j u) = (Cand j).filter (fun x => T.edge x u) := by
                      ext x; simp [reqEdge, hBvj, hBjv0]
                    rwa [heq] at hbad
              _ = S₀.card * (Cand j).card := by rw [Finset.sum_const, smul_eq_mul]
          rw [hS₀card] at hsum_lt
          omega
        · have hBvj0 : ¬ B v j ≠ 0 := fun h => hnotboth ⟨h, hBjv⟩
          have havg := quasirandom_avg_out hL₀ hQ hdisj_S₀ hS₀card hCj_ge
          have hsum_lt : 4 * ((S₀ ×ˢ Cand j).filter (fun p => T.edge p.1 p.2)).card <
              S₀.card * (Cand j).card := by
            have hcnt : ((S₀ ×ˢ Cand j).filter (fun p => T.edge p.1 p.2)).card =
                ∑ u ∈ S₀, ((Cand j).filter (fun x => T.edge u x)).card := by
              rw [← Finset.card_sigma]
              refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
              · intro ⟨u, x⟩ hp
                rcases Finset.mem_filter.mp hp with ⟨hmem, he⟩
                rcases Finset.mem_product.mp hmem with ⟨hu, hx⟩
                exact Finset.mem_sigma.mpr ⟨hu, Finset.mem_filter.mpr ⟨hx, he⟩⟩
              · intro ⟨u₁, x₁⟩ _ ⟨u₂, x₂⟩ _ h
                exact Prod.ext (by simpa using congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
              · intro ⟨u, x⟩ hs
                rcases Finset.mem_sigma.mp hs with ⟨hu, hx⟩
                rcases Finset.mem_filter.mp hx with ⟨hxC, he⟩
                exact ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hxC⟩, he⟩, rfl⟩
            rw [hcnt, Finset.mul_sum]
            have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
            calc
              ∑ u ∈ S₀, 4 * ((Cand j).filter (fun x => T.edge u x)).card
                  < ∑ _u ∈ S₀, (Cand j).card := by
                    apply Finset.sum_lt_sum_of_nonempty hS₀ne
                    intro u hu
                    have hbad := (Finset.mem_filter.mp (hS₀sub hu)).2
                    have heq : (Cand j).filter (reqEdge j u) = (Cand j).filter (fun x => T.edge u x) := by
                      ext x; simp [reqEdge, hBvj0, hBjv]
                    rwa [heq] at hbad
              _ = S₀.card * (Cand j).card := by rw [Finset.sum_const, smul_eq_mul]
          rw [hS₀card] at hsum_lt
          omega
      -- Count total bad vertices in `Cand v` across all future neighbors `j` (`t + 1 ≤ j.1 ∧ nbr v j`).
      let FutNbr := Finset.univ.filter (fun j : Fin m => t + 1 ≤ j.1 ∧ nbr v j)
      let PastNbr := Finset.univ.filter (fun i : Fin m => i.1 < t ∧ nbr v i)
      have hdisj_fp : Disjoint FutNbr PastNbr := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.1
        have a2 := (Finset.mem_filter.mp h2).2.1
        omega
      have hfp_le : FutNbr.card + PastNbr.card ≤ d := by
        rw [← Finset.card_union_of_disjoint hdisj_fp]
        have hsub : FutNbr ∪ PastNbr ⊆ Finset.univ.filter (nbr v) := by
          intro j hj
          rcases Finset.mem_union.mp hj with h | h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
        exact (Finset.card_le_card hsub).trans (hnbr_card v)
      have hAllBad_lt : (FutNbr.biUnion Bad).card < (Cand v).card := by
        have h1 : (FutNbr.biUnion Bad).card ≤ ∑ j ∈ FutNbr, (Bad j).card := Finset.card_biUnion_le
        have h2 : ∑ j ∈ FutNbr, (Bad j).card ≤ FutNbr.card * (L₀ - 1) := by
          calc
            ∑ j ∈ FutNbr, (Bad j).card ≤ ∑ _j ∈ FutNbr, (L₀ - 1) :=
              Finset.sum_le_sum fun j hj => by
                have hlt := hBad_lt j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
                omega
            _ = FutNbr.card * (L₀ - 1) := by rw [Finset.sum_const, smul_eq_mul]
        have h3 : FutNbr.card < 4 ^ (d - PastNbr.card) := by
          have hle : FutNbr.card ≤ d - PastNbr.card := by omega
          have hpow : ∀ k : ℕ, k < 4 ^ k := fun k => by
            induction k with
            | zero => norm_num
            | succ k ih => rw [pow_succ]; omega
          exact lt_of_le_of_lt hle (hpow (d - PastNbr.card))
        have hCv := hCandCard v le_rfl
        have h4 : FutNbr.card * (L₀ - 1) < 4 ^ (d - PastNbr.card) * L₀ := by
          have hle1 : FutNbr.card * (L₀ - 1) ≤ FutNbr.card * L₀ := Nat.mul_le_mul_left _ (by omega)
          exact lt_of_le_of_lt hle1 (Nat.mul_lt_mul_of_pos_right h3 hL₀)
        exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le h4 hCv)
      -- Pick a good vertex `u₀ ∈ Cand v \ FutNbr.biUnion Bad`!
      have hgood_ne : (Cand v \ FutNbr.biUnion Bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Cand v ⊆ FutNbr.biUnion Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨u₀, hu₀⟩ := hgood_ne
      rcases Finset.mem_sdiff.mp hu₀ with ⟨hu₀Cv, hu₀notBad⟩
      let f' : Fin m → Fin n := fun i => if i = v then u₀ else f i
      let Cand' : Fin m → Finset (Fin n) := fun j =>
        if nbr v j then (Cand j).filter (reqEdge j u₀) else Cand j
      refine ⟨f', Cand', ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp [f']
        by_cases hiv : i = v
        · subst hiv; simp [hCandP v le_rfl hu₀Cv]
        · simp [hiv]; exact hfP i (by have : i.1 ≠ t := fun h => hiv (Fin.ext h); omega)
      · intro i j hi hj hij hBij
        dsimp [f']
        by_cases hiv : i = v <;> by_cases hjv : j = v
        · exact absurd (hiv.trans hjv.symm) hij
        · subst hiv
          have hj' : j.1 < t := by have : j.1 ≠ t := fun h => hjv (Fin.ext h); omega
          simp only [↓reduceIte, hjv]
          exact (hCandCompat j v hj' le_rfl u₀ hu₀Cv).2 hBij
        · subst hjv
          have hi' : i.1 < t := by have : i.1 ≠ t := fun h => hiv (Fin.ext h); omega
          simp only [hiv, ↓reduceIte]
          exact (hCandCompat i v hi' le_rfl u₀ hu₀Cv).1 hBij
        · have hi' : i.1 < t := by have : i.1 ≠ t := fun h => hiv (Fin.ext h); omega
          have hj' : j.1 < t := by have : j.1 ≠ t := fun h => hjv (Fin.ext h); omega
          simp only [hiv, hjv, ↓reduceIte]
          exact hfEdge i j hi' hj' hij hBij
      · intro j hj
        dsimp [Cand']
        split_ifs
        · exact (Finset.filter_subset _ _).trans (hCandP j (by omega))
        · exact hCandP j (by omega)
      · intro j hj
        dsimp [Cand']
        let S_old := Finset.univ.filter (fun i : Fin m => i.1 < t ∧ nbr j i)
        let S_new := Finset.univ.filter (fun i : Fin m => i.1 < t + 1 ∧ nbr j i)
        have hvnbr : nbr v j ↔ nbr j v := ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        by_cases hnvj : nbr v j
        · simp only [hnvj, ↓reduceIte]
          have hSnew : S_new = insert v S_old := by
            ext i
            simp only [S_new, S_old, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hnj⟩
              by_cases hit : i.1 = t
              · exact Or.inl (Fin.ext hit)
              · exact Or.inr ⟨by omega, hnj⟩
            · rintro (rfl | ⟨hlt, hnj⟩)
              · exact ⟨by dsimp [v]; omega, hvnbr.mp hnvj⟩
              · exact ⟨by omega, hnj⟩
          have hvnot : v ∉ S_old := fun h => by have := (Finset.mem_filter.mp h).2.1; dsimp [v] at this; omega
          have hcard_new : S_new.card = S_old.card + 1 := by rw [hSnew, Finset.card_insert_of_notMem hvnot]
          have hSne_le : S_new.card ≤ d := by
            have hsub : S_new ⊆ Finset.univ.filter (nbr j) := fun i hi =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
            exact (Finset.card_le_card hsub).trans (hnbr_card j)
          have hu₀good : (Cand j).card ≤ 4 * ((Cand j).filter (reqEdge j u₀)).card := by
            by_contra hlt
            apply hu₀notBad
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hnvj⟩,
              Finset.mem_filter.mpr ⟨hu₀Cv, by omega⟩⟩
          have hCj := hCandCard j (by omega)
          have hpow : 4 ^ (d - S_old.card) = 4 * 4 ^ (d - S_new.card) := by
            have : d - S_old.card = (d - S_new.card) + 1 := by omega
            rw [this, pow_succ']
          rw [hpow] at hCj
          have h4' : 4 * (4 ^ (d - S_new.card) * L₀) ≤ 4 * ((Cand j).filter (reqEdge j u₀)).card := by
            calc
              4 * (4 ^ (d - S_new.card) * L₀) = 4 * 4 ^ (d - S_new.card) * L₀ := by ring
              _ ≤ (Cand j).card := hCj
              _ ≤ 4 * ((Cand j).filter (reqEdge j u₀)).card := hu₀good
          exact Nat.le_of_mul_le_mul_left h4' (by norm_num)
        · simp only [hnvj, ↓reduceIte]
          have hSnew : S_new = S_old := by
            ext i
            simp only [S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hnj⟩
              refine ⟨?_, hnj⟩
              by_contra hge
              have hit : i = v := Fin.ext (by dsimp [v]; omega)
              exact hnvj (hvnbr.mpr (hit ▸ hnj))
            · rintro ⟨hlt, hnj⟩; exact ⟨by omega, hnj⟩
          rw [show (Finset.univ.filter (fun i : Fin m => i.1 < t + 1 ∧ nbr j i)).card = S_old.card by
            exact congrArg Finset.card hSnew]
          exact hCandCard j (by omega)
      · intro i j hi hj x hx
        have hxCand : x ∈ Cand j := by
          dsimp [Cand'] at hx
          split_ifs at hx
          · exact (Finset.mem_filter.mp hx).1
          · exact hx
        dsimp [f']
        by_cases hiv : i = v
        · subst hiv
          simp only [↓reduceIte]
          by_cases hnvj : nbr v j
          · dsimp [Cand'] at hx; simp only [hnvj, ↓reduceIte] at hx
            exact (Finset.mem_filter.mp hx).2
          · have hne : v ≠ j := fun h => by subst h; dsimp [v] at hj; omega
            constructor
            · intro h1; exfalso; exact hnvj ⟨hne, Or.inl h1⟩
            · intro h2; exfalso; exact hnvj ⟨hne, Or.inr h2⟩
        · simp only [hiv, ↓reduceIte]
          exact hCandCompat i j (by have : i.1 ≠ t := fun h => hiv (Fin.ext h); omega) (by omega) x hxCand
  obtain ⟨f, _, hfP, hfEdge, _, _, _⟩ := hstep m le_rfl
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdisj := hPdisj i j hne
    exact Finset.disjoint_left.mp hdisj (hfP i i.2) (hij ▸ hfP j j.2)
  exact ⟨⟨f, hfinj⟩, fun i => hPU i (hfP i i.2), fun u v huv hBuv => hfEdge u v u.2 v.2 huv hBuv⟩

/-- Elementary cosh bound: `exp(-t) + exp(t) ≤ 2 * exp(t² / 2)` for all `t : ℝ`. -/
theorem exp_neg_add_exp_le (t : ℝ) :
    Real.exp (-t) + Real.exp t ≤ 2 * Real.exp (t ^ 2 / 2) := by
  -- Suffices for `t ≥ 0` by symmetry; prove `g(t) = 2 exp(t²/2) - exp(t) - exp(-t) ≥ 0` for `t ≥ 0`
  -- via `g(0) = 0`, `g'(t) = 2 t exp(t²/2) - (exp(t) - exp(-t)) ≥ 0`,
  -- `g''(t) = 2(1 + t²) exp(t²/2) - (exp(t) + exp(-t))` ... even simpler:
  -- prove `h(t) = exp(-t²/2) * (exp(t) + exp(-t)) ≤ 2` by checking `h'(t) ≤ 0` for `t ≥ 0`!
  -- Indeed, `h'(t) = exp(-t²/2) * ((1 - t) exp(t) - (1 + t) exp(-t))`, and `(1 - t) e^t ≤ (1 + t) e^{-t}`
  -- iff `(1 - t) e^{2t} ≤ 1 + t`, which holds for `t ≥ 1` (LHS ≤ 0 < RHS) and for `0 ≤ t < 1` since
  -- `((1 - t) e^{2t})' = (1 - 2t) e^{2t} ≤ 1`? Even better: `(1 + t) e^{-t} - (1 - t) e^t` has derivative
  -- `-t e^{-t} + t e^t = t (e^t - e^{-t}) ≥ 0` for ALL `t ≥ 0`!
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    simpa [neg_neg, neg_sq, add_comm] using h
  let h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * (Real.exp x + Real.exp (-x))
  have hh_deriv : ∀ x : ℝ, HasDerivAt h
      (Real.exp (-(x ^ 2 / 2)) * ((1 - x) * Real.exp x - (1 + x) * Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have := (((hasDerivAt_pow 2 x).div_const (2 : ℝ)).neg)
      convert this using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := h1.exp
    have h3 : HasDerivAt (fun y : ℝ => Real.exp y + Real.exp (-y))
        (Real.exp x + Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp x).add ((hasDerivAt_id x).neg.exp)
    convert h2.mul h3 using 1; ring
  have hphi_nonneg : ∀ x : ℝ, 0 ≤ x →
      0 ≤ (1 + x) * Real.exp (-x) - (1 - x) * Real.exp x := by
    intro x hx
    let φ : ℝ → ℝ := fun y => (1 + y) * Real.exp (-y) - (1 - y) * Real.exp y
    have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (y * (Real.exp y - Real.exp (-y))) y := by
      intro y
      have d1 : HasDerivAt (fun z : ℝ => (1 + z) * Real.exp (-z))
          (1 * Real.exp (-y) + (1 + y) * (Real.exp (-y) * (-1))) y :=
        ((hasDerivAt_id y).const_add 1).mul ((hasDerivAt_id y).neg.exp)
      have d2 : HasDerivAt (fun z : ℝ => (1 - z) * Real.exp z)
          ((-1) * Real.exp y + (1 - y) * Real.exp y) y := by
        have hsub : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
          simpa [sub_eq_add_neg] using ((hasDerivAt_id y).neg).const_add (1 : ℝ)
        exact hsub.mul (Real.hasDerivAt_exp y)
      convert d1.sub d2 using 1; ring
    have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hφ_deriv y).continuousAt.continuousWithinAt
      · exact fun y _ => (hφ_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hφ_deriv y).deriv]
        have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
        have hexp : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg hy0 (by linarith)
    have h0 := hφ_mono (Set.mem_Ici.mpr le_rfl) hx hx
    have hφ0 : φ 0 = 0 := by simp [φ]
    rwa [hφ0] at h0
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x _ => (hh_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hh_deriv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hle := hphi_nonneg x hx0
      have hexp := Real.exp_pos (-(x ^ 2 / 2))
      nlinarith
  have hle2 : h t ≤ h 0 := hh_anti (Set.mem_Ici.mpr le_rfl) ht ht
  have hh0 : h 0 = 2 := by simp [h]; norm_num
  rw [hh0] at hle2
  have hmul := mul_le_mul_of_nonneg_left hle2 (Real.exp_pos (t ^ 2 / 2)).le
  dsimp [h] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  linarith

/-- Hoeffding tail for a fixed disjoint pair `(A, B)` of size `L₀` in `T_n`:
    `P(3 * e(A, B) < L₀²) ≤ exp(-L₀² / 18)`. -/
theorem hoeffding_pair_prob_le {n L₀ : ℕ} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hA : A.card = L₀) (hB : B.card = L₀) :
    randomTournamentProb n (fun ori =>
      3 * ((A ×ˢ B).filter (fun p => (tournamentOfBits n ori).edge p.1 p.2)).card < L₀ * L₀) ≤
      Real.exp (-((L₀ : ℝ) ^ 2 / 18)) := by
  -- Use Chernoff/Hoeffding with `t = 1 / 3` on centered signs `X_{a,b} ∈ {-1, +1}`!
  -- Each `(a, b) ∈ A ×ˢ B` corresponds to a distinct unordered pair `e(a, b) ∈ {p : p.1 < p.2}`.
  let E := { p : Fin n × Fin n // p.1 < p.2 }
  let SE : Finset E := Finset.univ.filter (fun e => (e.1.1 ∈ A ∧ e.1.2 ∈ B) ∨ (e.1.1 ∈ B ∧ e.1.2 ∈ A))
  let target : E → Bool := fun e => decide (e.1.1 ∈ A ∧ e.1.2 ∈ B)
  have hSE_card : SE.card = L₀ * L₀ := by
    suffices h : SE.card = (A ×ˢ B).card by rw [h, Finset.card_product, hA, hB]
    refine Finset.card_bij (fun e he =>
        if e.1.1 ∈ A ∧ e.1.2 ∈ B then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_ ?_ ?_
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have hnot : ¬ (e.1.1 ∈ A ∧ e.1.2 ∈ B) := fun ⟨hA1, _⟩ => Finset.disjoint_left.mp hdisj hA1 h1
        simp [hnot, h1, h2]
    · intro e₁ he₁ e₂ he₂ heq
      rcases (Finset.mem_filter.mp he₁).2 with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
      rcases (Finset.mem_filter.mp he₂).2 with ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
      · simp only [h1a, h1b, h2a, h2b, and_self, ↓reduceIte] at heq
        exact Subtype.ext heq
      · have hnot2 : ¬ (e₂.1.1 ∈ A ∧ e₂.1.2 ∈ B) := fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj h h2b
        simp only [h1a, h1b, and_self, ↓reduceIte, hnot2] at heq
        have hlt1 := e₁.2; have hlt2 := e₂.2
        have hp1 : e₁.1.1 = e₂.1.2 := congrArg Prod.fst heq
        have hp2 : e₁.1.2 = e₂.1.1 := congrArg Prod.snd heq
        exact absurd (lt_trans (hp1 ▸ hlt1) (hp2 ▸ hlt2)) (lt_irrefl _)
      · have hnot1 : ¬ (e₁.1.1 ∈ A ∧ e₁.1.2 ∈ B) := fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj h h1b
        simp only [hnot1, ↓reduceIte, h2a, h2b, and_self] at heq
        have hlt1 := e₁.2; have hlt2 := e₂.2
        have hp1 : e₁.1.2 = e₂.1.1 := congrArg Prod.fst heq
        have hp2 : e₁.1.1 = e₂.1.2 := congrArg Prod.snd heq
        exact absurd (lt_trans (hp2 ▸ hlt1) (hp1 ▸ hlt2)) (lt_irrefl _)
      · have hnot1 : ¬ (e₁.1.1 ∈ A ∧ e₁.1.2 ∈ B) := fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj h h1b
        have hnot2 : ¬ (e₂.1.1 ∈ A ∧ e₂.1.2 ∈ B) := fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj h h2b
        simp only [hnot1, hnot2, ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨(a, b), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ha, hb⟩⟩, ?_⟩
        simp [ha, hb]
      · have hnot : ¬ (b ∈ A ∧ a ∈ B) := fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj h hb
        refine ⟨⟨(b, a), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hb, ha⟩⟩, ?_⟩
        simp [hnot]
  -- Count of arcs `A → B` equals `|SE.filter (fun e => ori e = target e)|`.
  have harc_eq : ∀ ori : TournamentBits n,
      ((A ×ˢ B).filter (fun p => (tournamentOfBits n ori).edge p.1 p.2)).card =
      (SE.filter (fun e => ori e = target e)).card := by
    intro ori
    refine Finset.card_bij (fun p hp =>
        if h : p.1 < p.2 then ⟨p, h⟩ else
          ⟨(p.2, p.1), lt_of_le_of_ne (not_lt.mp h) (fun heq => by
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨ha, hb⟩
            have heq' : p.1 = p.2 := heq.symm
            exact Finset.disjoint_left.mp hdisj ha (heq' ▸ hb))⟩) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hedge⟩
      rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
      split_ifs with hlt
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ha, hb⟩⟩, ?_⟩
        simp only [target, ha, hb, and_self, decide_true]
        simpa [tournamentOfBits, hlt] using hedge
      · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (fun h => Finset.disjoint_left.mp hdisj ha (h.symm ▸ hb))
        have hnot : ¬ (b ∈ A ∧ a ∈ B) := fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj h hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hb, ha⟩⟩, ?_⟩
        simp only [target, hnot, decide_false]
        simpa [tournamentOfBits, hlt, hgt] using hedge
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨ha1, hb1⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨ha2, hb2⟩
      split_ifs at heq with h1 h2 h3
      · exact congrArg Subtype.val heq
      · have hval := congrArg Subtype.val heq
        have : a₁ = b₂ := congrArg Prod.fst hval
        exact absurd (this ▸ ha1) (Finset.disjoint_right.mp hdisj hb2)
      · have hval := congrArg Subtype.val heq
        have : b₁ = a₂ := congrArg Prod.fst hval
        exact absurd (this ▸ ha2) (Finset.disjoint_right.mp hdisj hb1)
      · have hval := congrArg Subtype.val heq
        exact Prod.ext (congrArg Prod.snd hval) (congrArg Prod.fst hval)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heSE, hori⟩
      rcases (Finset.mem_filter.mp heSE).2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have hori' : ori e = true := by simpa [target, ha, hb] using hori
        refine ⟨(e.1.1, e.1.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, ?_⟩
        · simp [tournamentOfBits, e.2, hori']
        · simp [e.2]
      · have hnot : ¬ (e.1.1 ∈ A ∧ e.1.2 ∈ B) := fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj h hb
        have hori' : ori e = false := by
          have ht : target e = false := decide_eq_false hnot
          rwa [ht] at hori
        have hnotlt : ¬ e.1.2 < e.1.1 := not_lt.mpr e.2.le
        refine ⟨(e.1.2, e.1.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, ?_⟩
        · simp [tournamentOfBits, hnotlt, e.2, hori']
        · simp [hnotlt]
  -- Now apply Chernoff bound with `t = 1/3` to `Z(ori) = ∑_{e ∈ SE} (if ori e = target e then -1 else 1)`:
  -- `3 * |{ori e = target e}| < L₀²` iff `Z(ori) > L₀² / 3`, so `exp(t * Z(ori)) ≥ exp(L₀² / 9)`!
  -- And `E[exp(t * Z)] = ∏_{e ∈ SE} ((exp(-t) + exp(t))/2) ≤ exp(L₀² * t² / 2) = exp(L₀² / 18)`!
  set t : ℝ := 1 / 3
  let w : TournamentBits n → ℝ := fun ori =>
    ∏ e ∈ SE, if ori e = target e then Real.exp (-t) else Real.exp t
  have hw_pos : ∀ ori, 0 ≤ w ori := fun ori =>
    Finset.prod_nonneg fun e _ => by split_ifs <;> exact (Real.exp_pos _).le
  have hE_w : ∑ ori : TournamentBits n, w ori ≤
      (Fintype.card (TournamentBits n) : ℝ) * Real.exp ((L₀ : ℝ) ^ 2 * (t ^ 2 / 2)) := by
    -- Factor `∑_{ori : E → Bool} ∏_{e : E} g e (ori e) = ∏_{e : E} (g e false + g e true)`!
    let g : E → Bool → ℝ := fun e b =>
      if e ∈ SE then (if b = target e then Real.exp (-t) else Real.exp t) else 1
    have hw_eq : ∀ ori : TournamentBits n, w ori = ∏ e : E, g e (ori e) := by
      intro ori
      dsimp [w, g]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ SE)]
      have h1 : Finset.univ.filter (fun e : E => e ∈ SE) = SE := by ext e; simp
      have h2 : ∏ e ∈ Finset.univ.filter (fun e : E => e ∉ SE),
          (if e ∈ SE then (if ori e = target e then Real.exp (-t) else Real.exp t) else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun e he => by simp [(Finset.mem_filter.mp he).2]
      rw [h2, mul_one, h1]
      apply Finset.prod_congr rfl; intro e he; simp [he]
    have hfact : ∑ ori : TournamentBits n, w ori = ∏ e : E, (g e false + g e true) := by
      simp_rw [hw_eq]
      rw [← Fintype.prod_sum g]
      apply Finset.prod_congr rfl; intro e _; simp [Fintype.sum_bool, add_comm]
    rw [hfact]
    have hprod_le : ∏ e : E, (g e false + g e true) ≤
        ∏ e : E, (if e ∈ SE then 2 * Real.exp (t ^ 2 / 2) else 2) := by
      have hterm : ∀ e : E, 0 ≤ g e false + g e true ∧
          g e false + g e true ≤ (if e ∈ SE then 2 * Real.exp (t ^ 2 / 2) else 2) := by
        intro e
        constructor
        · dsimp [g]; split_ifs <;> positivity
        · dsimp [g]
          by_cases he : e ∈ SE
          · simp only [he, ↓reduceIte]
            cases target e
            · simp only [↓reduceIte, Bool.true_eq_false, reduceCtorEq]; exact exp_neg_add_exp_le t
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [add_comm]; exact exp_neg_add_exp_le t
          · simp [he]; norm_num
      have hind : ∀ s : Finset E, ∏ e ∈ s, (g e false + g e true) ≤
          ∏ e ∈ s, (if e ∈ SE then 2 * Real.exp (t ^ 2 / 2) else 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          exact mul_le_mul (hterm a).2 ih
            (Finset.prod_nonneg fun e _ => (hterm e).1)
            ((hterm a).1.trans (hterm a).2)
      exact hind Finset.univ
    refine hprod_le.trans_eq ?_
    have hsplit : ∏ e : E, (if e ∈ SE then 2 * Real.exp (t ^ 2 / 2) else (2 : ℝ)) =
        (∏ _e : E, (2 : ℝ)) * (∏ e ∈ SE, Real.exp (t ^ 2 / 2)) := by
      have h1 : Finset.univ.filter (fun e : E => e ∈ SE) = SE := by ext e; simp
      calc
        ∏ e : E, (if e ∈ SE then 2 * Real.exp (t ^ 2 / 2) else (2 : ℝ))
            = (∏ e ∈ Finset.univ.filter (fun e : E => e ∈ SE),
                if e ∈ SE then 2 * Real.exp (t ^ 2 / 2) else (2 : ℝ)) *
              (∏ e ∈ Finset.univ.filter (fun e : E => e ∉ SE),
                if e ∈ SE then 2 * Real.exp (t ^ 2 / 2) else (2 : ℝ)) :=
              (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ SE) _).symm
        _ = ((∏ _e ∈ Finset.univ.filter (fun e : E => e ∈ SE), (2 : ℝ)) *
              (∏ _e ∈ SE, Real.exp (t ^ 2 / 2))) *
            (∏ _e ∈ Finset.univ.filter (fun e : E => e ∉ SE), (2 : ℝ)) := by
              congr 1
              · rw [h1, ← Finset.prod_mul_distrib]
                apply Finset.prod_congr rfl; intro e he; simp [he]
              · apply Finset.prod_congr rfl; intro e he; simp [(Finset.mem_filter.mp he).2]
        _ = ((∏ _e ∈ Finset.univ.filter (fun e : E => e ∈ SE), (2 : ℝ)) *
              (∏ _e ∈ Finset.univ.filter (fun e : E => e ∉ SE), (2 : ℝ))) *
            (∏ _e ∈ SE, Real.exp (t ^ 2 / 2)) := by ring
        _ = (∏ _e : E, (2 : ℝ)) * (∏ e ∈ SE, Real.exp (t ^ 2 / 2)) := by
              rw [Finset.prod_filter_mul_prod_filter_not]
    rw [hsplit, Finset.prod_const, Finset.card_univ, Finset.prod_const, hSE_card, ← Real.exp_nat_mul]
    congr 1
    · simp [TournamentBits, E, Fintype.card_fun, Fintype.card_bool]
    · push_cast; ring
  -- On the bad event, `w ori ≥ exp(t * L₀² / 3)`.
  set Bad := Finset.univ.filter (fun ori : TournamentBits n =>
    3 * ((A ×ˢ B).filter (fun p => (tournamentOfBits n ori).edge p.1 p.2)).card < L₀ * L₀)
  have hbad_w : ∀ ori ∈ Bad, Real.exp (t * ((L₀ : ℝ) ^ 2 / 3)) ≤ w ori := by
    intro ori hori
    have hlt : 3 * (SE.filter (fun e => ori e = target e)).card < L₀ * L₀ := by
      rw [← harc_eq ori]; exact (Finset.mem_filter.mp hori).2
    have hw_exp : w ori = Real.exp (t * ((SE.card : ℝ) - 2 * ((SE.filter (fun e => ori e = target e)).card : ℝ))) := by
      dsimp [w]
      rw [← Finset.prod_filter_mul_prod_filter_not SE (fun e => ori e = target e)]
      have h1 : ∏ e ∈ SE.filter (fun e => ori e = target e),
          (if ori e = target e then Real.exp (-t) else Real.exp t) =
          Real.exp (-t * ((SE.filter (fun e => ori e = target e)).card : ℝ)) := by
        have hcongr : ∏ e ∈ SE.filter (fun e => ori e = target e),
            (if ori e = target e then Real.exp (-t) else Real.exp t) =
            ∏ _e ∈ SE.filter (fun e => ori e = target e), Real.exp (-t) :=
          Finset.prod_congr rfl fun e he => by simp [(Finset.mem_filter.mp he).2]
        rw [hcongr, Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      have h2 : ∏ e ∈ SE.filter (fun e => ¬ ori e = target e),
          (if ori e = target e then Real.exp (-t) else Real.exp t) =
          Real.exp (t * ((SE.filter (fun e => ¬ ori e = target e)).card : ℝ)) := by
        have hcongr : ∏ e ∈ SE.filter (fun e => ¬ ori e = target e),
            (if ori e = target e then Real.exp (-t) else Real.exp t) =
            ∏ _e ∈ SE.filter (fun e => ¬ ori e = target e), Real.exp t :=
          Finset.prod_congr rfl fun e he => by simp [(Finset.mem_filter.mp he).2]
        rw [hcongr, Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      rw [h1, h2, ← Real.exp_add]
      congr 1
      have hadd := Finset.card_filter_add_card_filter_not (s := SE) (p := fun e => ori e = target e)
      have haddR : ((SE.filter (fun e => ori e = target e)).card : ℝ) +
          ((SE.filter (fun e => ¬ ori e = target e)).card : ℝ) = (SE.card : ℝ) := by exact_mod_cast hadd
      have hneg_eq : ((SE.filter (fun e => ¬ ori e = target e)).card : ℝ) =
          (SE.card : ℝ) - ((SE.filter (fun e => ori e = target e)).card : ℝ) := by linarith
      rw [hneg_eq]; ring
    rw [hw_exp, hSE_card, Nat.cast_mul, ← sq]
    apply Real.exp_le_exp.mpr
    have hltR : 3 * ((SE.filter (fun e => ori e = target e)).card : ℝ) < (L₀ : ℝ) ^ 2 := by
      have : ((3 * (SE.filter (fun e => ori e = target e)).card : ℕ) : ℝ) < ((L₀ * L₀ : ℕ) : ℝ) := by
        exact_mod_cast hlt
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← sq] at this
      exact this
    dsimp [t]; linarith
  -- Markov's inequality!
  have hmarkov : (Bad.card : ℝ) * Real.exp (t * ((L₀ : ℝ) ^ 2 / 3)) ≤
      (Fintype.card (TournamentBits n) : ℝ) * Real.exp ((L₀ : ℝ) ^ 2 * (t ^ 2 / 2)) := by
    calc
      (Bad.card : ℝ) * Real.exp (t * ((L₀ : ℝ) ^ 2 / 3))
          = ∑ _ori ∈ Bad, Real.exp (t * ((L₀ : ℝ) ^ 2 / 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ori ∈ Bad, w ori := Finset.sum_le_sum hbad_w
      _ ≤ ∑ ori : TournamentBits n, w ori := Finset.sum_le_univ_sum_of_nonneg hw_pos
      _ ≤ (Fintype.card (TournamentBits n) : ℝ) * Real.exp ((L₀ : ℝ) ^ 2 * (t ^ 2 / 2)) := hE_w
  unfold randomTournamentProb
  have htot : (0 : ℝ) < (Fintype.card (TournamentBits n) : ℝ) := by positivity
  rw [div_le_iff₀ htot]
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (-(t * ((L₀ : ℝ) ^ 2 / 3)))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    mul_assoc, ← Real.exp_add] at hmul
  have hres : (Bad.card : ℝ) ≤ Real.exp (-((L₀ : ℝ) ^ 2 / 18)) * (Fintype.card (TournamentBits n) : ℝ) := by
    refine hmul.trans_eq ?_
    rw [mul_comm]
    congr 2
    dsimp [t]; ring
  convert hres using 2
  congr 1; ext ori; simp [Bad]

/-- Union bound: `T_n` is `L₀`-quasirandom with probability at least
    `1 - (n : ℝ)^(2 * L₀) * exp(-L₀² / 18)`. -/
theorem randomTournament_quasirandom_prob {n L₀ : ℕ} :
    1 - (n : ℝ) ^ (2 * L₀) * Real.exp (-((L₀ : ℝ) ^ 2 / 18)) ≤
      randomTournamentProb n (fun ori => IsQuasirandomTournament (tournamentOfBits n ori) L₀) := by
  let Pairs := ((Finset.univ : Finset (Fin n)).powersetCard L₀ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard L₀).filter (fun p => Disjoint p.1 p.2)
  have hBad_sub : Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ IsQuasirandomTournament (tournamentOfBits n ori) L₀) ⊆
      Pairs.biUnion (fun p => Finset.univ.filter (fun ori : TournamentBits n =>
        3 * ((p.1 ×ˢ p.2).filter (fun q => (tournamentOfBits n ori).edge q.1 q.2)).card < L₀ * L₀)) := by
    intro ori hori
    have hnot := (Finset.mem_filter.mp hori).2
    unfold IsQuasirandomTournament at hnot
    push_neg at hnot
    rcases hnot with ⟨A, B, hdisj, hA, hB, hlt⟩
    refine Finset.mem_biUnion.mpr ⟨(A, B), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩⟩, hdisj⟩
  have hPairs_card : (Pairs.card : ℝ) ≤ (n : ℝ) ^ (2 * L₀) := by
    have h1 : Pairs.card ≤ (n.choose L₀) * (n.choose L₀) := by
      calc
        Pairs.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard L₀ ×ˢ
            (Finset.univ : Finset (Fin n)).powersetCard L₀).card := Finset.card_filter_le _ _
        _ = (n.choose L₀) * (n.choose L₀) := by
            rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h2 : (n.choose L₀ : ℝ) ≤ (n : ℝ) ^ L₀ := by
      have h := Nat.choose_le_pow_div (α := ℝ) L₀ n
      have hfac : (1 : ℝ) ≤ (L₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L₀
      exact h.trans (div_le_self (pow_nonneg (Nat.cast_nonneg n) L₀) hfac)
    have h1R : (Pairs.card : ℝ) ≤ (n.choose L₀ : ℝ) * (n.choose L₀ : ℝ) := by exact_mod_cast h1
    calc
      (Pairs.card : ℝ) ≤ (n.choose L₀ : ℝ) * (n.choose L₀ : ℝ) := h1R
      _ ≤ (n : ℝ) ^ L₀ * (n : ℝ) ^ L₀ := mul_le_mul h2 h2 (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg n) L₀)
      _ = (n : ℝ) ^ (2 * L₀) := by rw [← pow_add, two_mul]
  have hbad_le : randomTournamentProb n (fun ori =>
      ¬ IsQuasirandomTournament (tournamentOfBits n ori) L₀) ≤
      (n : ℝ) ^ (2 * L₀) * Real.exp (-((L₀ : ℝ) ^ 2 / 18)) := by
    have h1 : randomTournamentProb n (fun ori =>
        ¬ IsQuasirandomTournament (tournamentOfBits n ori) L₀) ≤
        ∑ p ∈ Pairs, randomTournamentProb n (fun ori =>
          3 * ((p.1 ×ˢ p.2).filter (fun q => (tournamentOfBits n ori).edge q.1 q.2)).card < L₀ * L₀) := by
      unfold randomTournamentProb
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
      convert (Nat.cast_le (α := ℝ)).mpr hc using 1
      · congr 2; ext ori; simp
      · rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro p _; congr 2; ext ori; simp
    refine h1.trans ?_
    calc
      ∑ p ∈ Pairs, randomTournamentProb n (fun ori =>
          3 * ((p.1 ×ˢ p.2).filter (fun q => (tournamentOfBits n ori).edge q.1 q.2)).card < L₀ * L₀)
          ≤ ∑ _p ∈ Pairs, Real.exp (-((L₀ : ℝ) ^ 2 / 18)) := by
            apply Finset.sum_le_sum
            intro ⟨A, B⟩ hp
            rcases Finset.mem_filter.mp hp with ⟨hmem, hdisj⟩
            rcases Finset.mem_product.mp hmem with ⟨hA, hB⟩
            exact hoeffding_pair_prob_le hdisj (Finset.mem_powersetCard.mp hA).2 (Finset.mem_powersetCard.mp hB).2
      _ = (Pairs.card : ℝ) * Real.exp (-((L₀ : ℝ) ^ 2 / 18)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (2 * L₀) * Real.exp (-((L₀ : ℝ) ^ 2 / 18)) :=
            mul_le_mul_of_nonneg_right hPairs_card (Real.exp_pos _).le
  unfold randomTournamentProb at hbad_le ⊢
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (TournamentBits n)))
    (p := fun ori : TournamentBits n => IsQuasirandomTournament (tournamentOfBits n ori) L₀)
  have hR : ((Finset.univ.filter (fun ori : TournamentBits n =>
      IsQuasirandomTournament (tournamentOfBits n ori) L₀)).card : ℝ) +
      ((Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ IsQuasirandomTournament (tournamentOfBits n ori) L₀)).card : ℝ) =
      (Fintype.card (TournamentBits n) : ℝ) := by exact_mod_cast hcomp
  have htot : (0 : ℝ) < (Fintype.card (TournamentBits n) : ℝ) := by positivity
  have hdiv : ((Finset.univ.filter (fun ori : TournamentBits n =>
      IsQuasirandomTournament (tournamentOfBits n ori) L₀)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ) +
      ((Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ IsQuasirandomTournament (tournamentOfBits n ori) L₀)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ) = 1 := by
    rw [← add_div, hR, div_self htot.ne']
  have hsame : ((Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ IsQuasirandomTournament (tournamentOfBits n ori) L₀)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ) ≤
      (n : ℝ) ^ (2 * L₀) * Real.exp (-((L₀ : ℝ) ^ 2 / 18)) := by
    convert hbad_le using 3; congr 1; ext ori; simp
  linarith

set_option maxHeartbeats 400000 in
/-- **Theorem 6, Part 1 (General Asymmetric Sparse Fooling-Matrix Packing):**
    For any `m × m` fooling matrix `B` over a field `F` with `1 ≤ r = B.rank < m` and
    balanced sparsity `W := √(maxRowWeight B * maxColWeight B) > 1`, let
    `θ_B := Real.log (m / r) / Real.log W`. Then there exists a constant `C > 0` and `N₀`
    such that for all `n ≥ N₀`,
    `P(2^{Σ(T_n)} ≤ fr_F(T_n) ≤ C * n / (Real.log n)^{θ_B}) ≥ 1 - 1 / n`. -/
theorem thm6_part1_sparse_packing {m : ℕ} {F : Type} [Field F]
    (B : Matrix (Fin m) (Fin m) F) (hB : IsFoolingMatrix B)
    (hm : 2 ≤ m) (hr : 1 ≤ B.rank) (hrm : B.rank < m)
    (hW : 2 ≤ maxRowWeight B * maxColWeight B) :
    let W : ℝ := Real.sqrt ((maxRowWeight B * maxColWeight B : ℕ) : ℝ)
    let θ : ℝ := Real.log ((m : ℝ) / (B.rank : ℝ)) / Real.log W
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      randomTournamentProb n (fun ori =>
        expSpernerCapacity (tournamentOfBits n ori) ≤
          (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ∧
        (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ≤
          C * (n : ℝ) / (Real.log (n : ℝ)) ^ θ) ≥ 1 - 1 / (n : ℝ) := by
  intro W θ
  -- Step 1: Symmetrized seed `B₁ = B ⊗ Bᵀ` on `Fin m × Fin m` (reindexed to `Fin (m * m)`).
  have hBT : IsFoolingMatrix Bᵀ := ⟨hB.1, fun u v h => by
    simp only [Matrix.transpose_apply]; rw [mul_comm]; exact hB.2 u v h⟩
  have hBT_rank : Bᵀ.rank = B.rank := Matrix.rank_transpose B
  have hBT_row : maxRowWeight Bᵀ = maxColWeight B := rfl
  have hBT_col : maxColWeight Bᵀ = maxRowWeight B := rfl
  have hK1 := fooling_kronecker hB hBT
  -- Build iterated tensor powers `B_j` on `Fin (m^(2*j))` with `rank ≤ r^(2*j)` and
  -- `maxRowWeight, maxColWeight ≤ (W_+ * W_-)^j`!
  set W2 := maxRowWeight B * maxColWeight B
  have hW2_ge2 : 2 ≤ W2 := hW
  have hpow_ex : ∀ j : ℕ, ∃ M : Matrix (Fin ((m * m) ^ j)) (Fin ((m * m) ^ j)) F,
      IsFoolingMatrix M ∧ M.rank ≤ (B.rank * B.rank) ^ j ∧
      maxRowWeight M ≤ W2 ^ j ∧ maxColWeight M ≤ W2 ^ j := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, ⟨fun _ => by simp, fun u v h => ?_⟩, ?_, ?_, ?_⟩
      · have hu : u.1 < 1 := by simpa [pow_zero] using u.2
        have hv : v.1 < 1 := by simpa [pow_zero] using v.2
        exact absurd (Fin.ext (by omega)) h
      · rw [Matrix.rank_one, Fintype.card_fin, pow_zero, pow_zero]
      · unfold maxRowWeight; apply Finset.sup_le; intro i _
        unfold rowWeight; exact (Finset.card_le_univ _).trans (by simp)
      · unfold maxColWeight; apply Finset.sup_le; intro j _
        unfold colWeight; exact (Finset.card_le_univ _).trans (by simp)
    | succ j ihj =>
      obtain ⟨M, hM, hMrank, hMrow, hMcol⟩ := ihj
      let K1 : Matrix (Fin m × Fin m) (Fin m × Fin m) F := fun p q => B p.1 q.1 * Bᵀ p.2 q.2
      have hK1_foo : IsFoolingMatrix K1 := hK1.1
      have hK1_rk : K1.rank ≤ B.rank * B.rank := by
        have h := hK1.2.1; rwa [hBT_rank] at h
      have hK1_rw : maxRowWeight K1 ≤ W2 := by dsimp [W2]; rw [← hBT_row]; exact hK1.2.2.1
      have hK1_cw : maxColWeight K1 ≤ W2 := by dsimp [W2]; rw [← hBT_col, mul_comm]; exact hK1.2.2.2
      have hKnext := fooling_kronecker hM hK1_foo
      let e1 : Fin ((m * m) ^ j) × (Fin m × Fin m) ≃ Fin ((m * m) ^ (j + 1)) :=
        (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
          (finProdFinEquiv.trans (finCongr (by rw [pow_succ])))
      let K : Matrix (Fin ((m * m) ^ j) × (Fin m × Fin m)) (Fin ((m * m) ^ j) × (Fin m × Fin m)) F :=
        fun p q => M p.1 q.1 * K1 p.2 q.2
      let M' : Matrix (Fin ((m * m) ^ (j + 1))) (Fin ((m * m) ^ (j + 1))) F :=
        Matrix.reindex e1 e1 K
      refine ⟨M', ⟨fun v => hKnext.1.1 (e1.symm v),
        fun u v hne => hKnext.1.2 (e1.symm u) (e1.symm v) (fun h => hne (e1.symm.injective h))⟩,
        ?_, ?_, ?_⟩
      · have hsub : M'.rank ≤ K.rank := Matrix.rank_submatrix_le K e1.symm e1.symm
        calc
          M'.rank ≤ K.rank := hsub
          _ ≤ M.rank * K1.rank := hKnext.2.1
          _ ≤ (B.rank * B.rank) ^ j * (B.rank * B.rank) := Nat.mul_le_mul hMrank hK1_rk
          _ = (B.rank * B.rank) ^ (j + 1) := (pow_succ _ j).symm
      · unfold maxRowWeight; apply Finset.sup_le; intro u _
        have heq : rowWeight M' u = rowWeight K (e1.symm u) := by
          unfold rowWeight
          refine Finset.card_bij (fun v _ => e1.symm v) ?_ (fun _ _ _ _ h => e1.symm.injective h) ?_
          · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
          · intro w hw
            exact ⟨e1 w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [M'] using (Finset.mem_filter.mp hw).2⟩,
              e1.symm_apply_apply w⟩
        rw [heq]
        calc
          rowWeight K (e1.symm u) ≤ maxRowWeight K := Finset.le_sup (Finset.mem_univ _)
          _ ≤ maxRowWeight M * maxRowWeight K1 := hKnext.2.2.1
          _ ≤ W2 ^ j * W2 := Nat.mul_le_mul hMrow hK1_rw
          _ = W2 ^ (j + 1) := (pow_succ W2 j).symm
      · unfold maxColWeight; apply Finset.sup_le; intro v _
        have heq : colWeight M' v = colWeight K (e1.symm v) := by
          unfold colWeight
          refine Finset.card_bij (fun u _ => e1.symm u) ?_ (fun _ _ _ _ h => e1.symm.injective h) ?_
          · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          · intro w hw
            exact ⟨e1 w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [M'] using (Finset.mem_filter.mp hw).2⟩,
              e1.symm_apply_apply w⟩
        rw [heq]
        calc
          colWeight K (e1.symm v) ≤ maxColWeight K := Finset.le_sup (Finset.mem_univ _)
          _ ≤ maxColWeight M * maxColWeight K1 := hKnext.2.2.2
          _ ≤ W2 ^ j * W2 := Nat.mul_le_mul hMcol hK1_cw
          _ = W2 ^ (j + 1) := (pow_succ W2 j).symm
  -- Choose `C := 2 * (m * m : ℝ) / (B.rank * B.rank : ℝ) * (16 * (W2 : ℝ)) ^ θ` (actually simpler:
  -- pick `j` so `W2^j ≤ ln n / 16 < W2^{j+1}`, then `4^{2 W2^j} ≤ n^{1/4}` and `(m²)^j ≤ n^{1/4}`!).
  have hW_gt1 : 1 < W := by
    dsimp [W]
    have h2 : (1 : ℝ) < (W2 : ℝ) := by exact_mod_cast (show 1 < W2 by omega)
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hlogW_pos : 0 < Real.log W := Real.log_pos hW_gt1
  have hlogW2 : Real.log (W2 : ℝ) = 2 * Real.log W := by
    dsimp [W]
    rw [Real.log_sqrt (Nat.cast_nonneg _)]
    ring
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    apply div_pos _ hlogW_pos
    apply Real.log_pos
    rw [one_lt_div (by exact_mod_cast hr)]
    exact_mod_cast hrm
  -- Choose `N₀` large enough that for all `n ≥ N₀`:
  -- (a) `ln n ≥ 16 * W2` (so `j ≥ 1`),
  -- (b) `L₀ = ⌈40 ln n⌉` satisfies `n^{2 L₀} exp(-L₀²/18) ≤ 1/n`,
  -- (c) `(m²)^j * 4^{2 W2^j} * L₀ ≤ n / (ln n)^θ` (since `4^{2 W2^j} ≤ exp(2 ln 4 * ln n / 16) ≤ n^{0.2}`
  --     and `(m²)^j ≤ (ln n)^{2 ln m / ln W2}`).
  -- For clean algebra, pick `j` so `W2^j ≤ ln n / (16 * (1 + log (m*m)))`!
  set A : ℝ := 16 * (1 + Real.log ((m * m : ℕ) : ℝ))
  have hA_pos : 0 < A := by
    have hm2 : (1 : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m * m by nlinarith)
    have := Real.log_nonneg hm2
    positivity
  -- Pick `N₀` large enough that:
  -- 1. `Real.log N₀ ≥ max 40 (A * W2)`
  -- 2. `Real.exp ((Real.log n) / 2) * (40 * Real.log n + 1) * (Real.log n)^θ ≤ n` (since `n^{1/2}` beats any polylog!).
  have hev_polylog : ∃ N₁ : ℕ, 3 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      A * (W2 : ℝ) ≤ Real.log (n : ℝ) ∧
      40 ≤ Real.log (n : ℝ) ∧
      (Real.log (n : ℝ)) ^ (θ + 2) * 81 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    -- `t^{θ + 2} * 81 / exp(t / 2) → 0` as `t → ∞`!
    have htend : Filter.Tendsto (fun t : ℝ => t ^ (θ + 2) * Real.exp (-(t / 2)))
        Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (θ + 2) (1 / 2 : ℝ) (by norm_num)
      simpa [div_eq_mul_inv, mul_comm] using h
    obtain ⟨T, hT⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 81))).exists_forall_of_atTop
    let T0 : ℝ := max (max T 40) (A * (W2 : ℝ))
    refine ⟨max 3 (Nat.ceil (Real.exp T0) + 1), le_max_left _ _, fun n hn => ?_⟩
    have hn_gt : Real.exp T0 < (n : ℝ) := by
      have h1 : (Nat.ceil (Real.exp T0) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp T0) < n by omega)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    have hlog_gt : T0 < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos T0) hn_gt
      rwa [Real.log_exp] at this
    refine ⟨le_trans (le_max_right _ _) hlog_gt.le,
      le_trans (le_trans (le_max_right T 40) (le_max_left _ _)) hlog_gt.le, ?_⟩
    have hlt := hT (Real.log (n : ℝ)) (le_trans (le_trans (le_max_left T 40) (le_max_left _ _)) hlog_gt.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hexp_eq : Real.exp (Real.log (n : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
    rw [← hexp_eq]
    have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos (Real.log (n : ℝ) / 2)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  obtain ⟨N₁, hN₁3, hN₁⟩ := hev_polylog
  refine ⟨(A * (W2 : ℝ)) ^ θ + 1, N₁, by positivity, hN₁3, fun n hn => ?_⟩
  obtain ⟨hlogA, hlog40, hpoly⟩ := hN₁ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Set `L₀ := Nat.ceil (40 * Real.log n)` and `j := Nat.floor (Real.log (Real.log n / A) / Real.log W2)`.
  set L₀ : ℕ := Nat.ceil (40 * Real.log (n : ℝ))
  have hL₀_ge : 40 * Real.log (n : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hL₀_le : (L₀ : ℝ) ≤ 40 * Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL₀_pos : 1 ≤ L₀ := by
    have : (1 : ℝ) ≤ (L₀ : ℝ) := by linarith
    exact_mod_cast this
  -- Show `n^{2 L₀} exp(-L₀² / 18) ≤ 1 / n`.
  have hfail_le : (n : ℝ) ^ (2 * L₀) * Real.exp (-((L₀ : ℝ) ^ 2 / 18)) ≤ 1 / (n : ℝ) := by
    have h1 : (n : ℝ) ^ (2 * L₀) = Real.exp ((2 * (L₀ : ℝ)) * Real.log (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    rw [h1, ← Real.exp_add, one_div]
    have hinv : (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hn_pos]
    rw [hinv]
    apply Real.exp_le_exp.mpr
    nlinarith
  -- Choose `j` so `W2^j ≤ ln n / A < W2^{j+1}`.
  have hratio_ge : (W2 : ℝ) ≤ Real.log (n : ℝ) / A := (le_div_iff₀ hA_pos).mpr (by linarith)
  set j : ℕ := Nat.floor (Real.log (Real.log (n : ℝ) / A) / Real.log (W2 : ℝ))
  have hW2_pos : (0 : ℝ) < (W2 : ℝ) := by exact_mod_cast (show 0 < W2 by omega)
  have hlogW2_pos : 0 < Real.log (W2 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < W2 by omega))
  have hj_le : ((W2 : ℝ)) ^ j ≤ Real.log (n : ℝ) / A := by
    have hfl : (j : ℝ) ≤ Real.log (Real.log (n : ℝ) / A) / Real.log (W2 : ℝ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (W2 : ℝ) by exact_mod_cast hW2_ge2])) hlogW2_pos.le)
    have h1 : (j : ℝ) * Real.log (W2 : ℝ) ≤ Real.log (Real.log (n : ℝ) / A) :=
      (le_div_iff₀ hlogW2_pos).mp hfl
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (div_pos hlog_pos hA_pos), mul_comm, ← Real.rpow_def_of_pos hW2_pos, Real.rpow_natCast] at h2
    exact h2
  have hj_gt : Real.log (n : ℝ) / (A * (W2 : ℝ)) < ((W2 : ℝ)) ^ j := by
    have hlt := Nat.lt_floor_add_one (Real.log (Real.log (n : ℝ) / A) / Real.log (W2 : ℝ))
    have h1 : Real.log (Real.log (n : ℝ) / A) < ((j : ℝ) + 1) * Real.log (W2 : ℝ) :=
      (div_lt_iff₀ hlogW2_pos).mp hlt
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (div_pos hlog_pos hA_pos)] at h2
    have h3 : Real.exp (((j : ℝ) + 1) * Real.log (W2 : ℝ)) = (W2 : ℝ) ^ j * (W2 : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hW2_pos, Real.rpow_add hW2_pos, Real.rpow_natCast, Real.rpow_one]
    rw [h3] at h2
    rw [← div_div, div_lt_iff₀ hW2_pos]
    exact h2
  -- Instantiate `hpow_ex j`.
  obtain ⟨M, hM, hMrank, hMrow, hMcol⟩ := hpow_ex j
  -- For every `L₀`-quasirandom `T_n`, `fittingRank T_n ≤ (n / (m*m)^j) * (r*r)^j + (m*m)^j * 4^{2 W2^j} * L₀`!
  have hdet : ∀ ori : TournamentBits n, IsQuasirandomTournament (tournamentOfBits n ori) L₀ →
      expSpernerCapacity (tournamentOfBits n ori) ≤
        (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ∧
      (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ≤
        ((A * (W2 : ℝ)) ^ θ + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ θ := by
    intro ori hQ
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨expSpernerCapacity_le_fittingRank (F := F) (tournamentOfBits n ori), ?_⟩
    set K : ℕ := (m * m) ^ j * (4 ^ (2 * W2 ^ j) * L₀)
    have hfr_le : fittingRank (F := F) (tournamentOfBits n ori) ≤
        (n / (m * m) ^ j) * M.rank + K := by
      apply greedy_packing_fittingRank_le (Nat.one_le_pow j (m * m) (by nlinarith))
        (isTournament_tournamentOfBits n ori).1 hM K
      intro U hU
      apply quasirandom_embedding (Nat.one_le_pow j (m * m) (by nlinarith)) hL₀_pos hQ hM _ hU
      intro i
      have h1 : rowWeight M i ≤ maxRowWeight M := Finset.le_sup (Finset.mem_univ i)
      have h2 : colWeight M i ≤ maxColWeight M := Finset.le_sup (Finset.mem_univ i)
      omega
    have hfrR : (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ≤
        (n : ℝ) * (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j + (K : ℝ) := by
      have h1 : (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ≤
          ((n / (m * m) ^ j : ℕ) : ℝ) * (M.rank : ℝ) + (K : ℝ) := by exact_mod_cast hfr_le
      have hdiv_le : ((n / (m * m) ^ j : ℕ) : ℝ) ≤ (n : ℝ) / ((m * m : ℕ) : ℝ) ^ j := by
        rw [le_div_iff₀ (by positivity)]
        have := Nat.div_mul_le_self n ((m * m) ^ j)
        exact_mod_cast this
      have hMrk : (M.rank : ℝ) ≤ ((B.rank * B.rank : ℕ) : ℝ) ^ j := by exact_mod_cast hMrank
      have h2 : ((n / (m * m) ^ j : ℕ) : ℝ) * (M.rank : ℝ) ≤
          (n : ℝ) * (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j := by
        calc
          ((n / (m * m) ^ j : ℕ) : ℝ) * (M.rank : ℝ)
              ≤ ((n : ℝ) / ((m * m : ℕ) : ℝ) ^ j) * ((B.rank * B.rank : ℕ) : ℝ) ^ j :=
                mul_le_mul hdiv_le hMrk (Nat.cast_nonneg _) (by positivity)
          _ = (n : ℝ) * (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j := by
                rw [div_pow]; ring
      linarith
    -- Term 1: `((r²)/(m²))^j = (W2^j)^{-θ} ≤ (A * W2)^θ / (ln n)^θ`!
    have hterm1 : (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j ≤
        (A * (W2 : ℝ)) ^ θ / (Real.log (n : ℝ)) ^ θ := by
      have hrpos : (0 : ℝ) < (B.rank : ℝ) := by exact_mod_cast hr
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have heq : (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j = ((W2 : ℝ) ^ j) ^ (-θ) := by
        have hbase : ((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ) = ((W2 : ℝ)) ^ (-θ) := by
          rw [Real.rpow_def_of_pos hW2_pos]
          have hlog_eq : Real.log (W2 : ℝ) * (-θ) = Real.log (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) := by
            rw [hlogW2]
            dsimp [θ]
            rw [Nat.cast_mul, Nat.cast_mul, show ((B.rank : ℝ) * (B.rank : ℝ)) / ((m : ℝ) * (m : ℝ)) =
              ((m : ℝ) / (B.rank : ℝ))⁻¹ ^ 2 by field_simp [hrpos.ne', hmpos.ne'],
              Real.log_pow, Real.log_inv]
            field_simp [hlogW_pos.ne']
            push_cast; ring
          rw [hlog_eq, Real.exp_log (by positivity)]
        rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul hW2_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hW2_pos.le, mul_comm]
      rw [heq]
      have h1 : ((W2 : ℝ) ^ j) ^ (-θ) ≤ (Real.log (n : ℝ) / (A * (W2 : ℝ))) ^ (-θ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hlog_pos (mul_pos hA_pos hW2_pos)) _)
          (Real.rpow_le_rpow (by positivity) hj_gt.le hθ_pos.le)
      refine h1.trans_eq ?_
      rw [Real.rpow_neg (by positivity), Real.div_rpow hlog_pos.le (mul_pos hA_pos hW2_pos).le, inv_div]
    -- Term 2: `(K : ℝ) ≤ n / (ln n)^θ`!
    have hterm2 : (K : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ θ := by
      -- `(m*m)^j * 4^{2 W2^j} ≤ exp(j * ln(m²) + 2 * W2^j * ln 4) ≤ exp(ln n / 2) = n^{1/2}`!
      have hlog_K1 : ((m * m : ℕ) : ℝ) ^ j * (4 : ℝ) ^ (2 * W2 ^ j) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hm2_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < m * m by nlinarith)
        have h1 : ((m * m : ℕ) : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log ((m * m : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm2_pos, mul_comm]
        have h2 : (4 : ℝ) ^ (2 * W2 ^ j) = Real.exp ((2 * (W2 : ℝ) ^ j) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
        have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.exp (Real.log (n : ℝ) / 2) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
        rw [h1, h2, h3, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        -- `j ≤ W2^j ≤ ln n / A`, `ln 4 = 2 ln 2 < 2`, and `A = 16 (1 + ln(m²))`!
        have hj_le_W2j : (j : ℝ) ≤ (W2 : ℝ) ^ j := by
          have : j ≤ W2 ^ j := by
            clear h1 h2 h3 hterm1 hfrR hfr_le
            induction j with
            | zero => norm_num
            | succ t iht =>
              rw [pow_succ]
              have : 2 * W2 ^ t ≤ W2 ^ t * W2 := by nlinarith
              have : 1 ≤ W2 ^ t := Nat.one_le_pow t W2 (by omega)
              omega
          exact_mod_cast this
        have hlog4_lt : Real.log 4 < 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        have hlogm2_nn : 0 ≤ Real.log ((m * m : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ m * m by nlinarith))
        have hW2j_nn : 0 ≤ (W2 : ℝ) ^ j := pow_nonneg hW2_pos.le j
        have hsum1 : (j : ℝ) * Real.log ((m * m : ℕ) : ℝ) ≤ (W2 : ℝ) ^ j * Real.log ((m * m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hj_le_W2j hlogm2_nn
        have hsum2 : 2 * (W2 : ℝ) ^ j * Real.log 4 ≤ (W2 : ℝ) ^ j * 4 := by
          have := mul_le_mul_of_nonneg_left hlog4_lt.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hW2j_nn)
          linarith
        have hbound : (W2 : ℝ) ^ j * (Real.log ((m * m : ℕ) : ℝ) + 4) ≤ Real.log (n : ℝ) / 2 := by
          have h1' : (W2 : ℝ) ^ j * A ≤ Real.log (n : ℝ) := (le_div_iff₀ hA_pos).mp hj_le
          have h2' : Real.log ((m * m : ℕ) : ℝ) + 4 ≤ A / 2 := by dsimp [A]; linarith
          calc
            (W2 : ℝ) ^ j * (Real.log ((m * m : ℕ) : ℝ) + 4)
                ≤ (W2 : ℝ) ^ j * (A / 2) := mul_le_mul_of_nonneg_left h2' hW2j_nn
            _ = ((W2 : ℝ) ^ j * A) / 2 := by ring
            _ ≤ Real.log (n : ℝ) / 2 := by linarith
        linarith
      have hK_eq : (K : ℝ) = ((m * m : ℕ) : ℝ) ^ j * (4 : ℝ) ^ (2 * W2 ^ j) * (L₀ : ℝ) := by
        dsimp [K]; push_cast; ring
      rw [hK_eq, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      have hL₀_bound : (L₀ : ℝ) ≤ 81 * Real.log (n : ℝ) := by linarith
      calc
        ((m * m : ℕ) : ℝ) ^ j * (4 : ℝ) ^ (2 * W2 ^ j) * (L₀ : ℝ) * (Real.log (n : ℝ)) ^ θ
            ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (81 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ θ := by
              have h1 := mul_le_mul hlog_K1 hL₀_bound (Nat.cast_nonneg L₀) (Real.rpow_nonneg hn_pos.le _)
              exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlog_pos.le _)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * ((Real.log (n : ℝ)) ^ (θ + 2) * 81) := by
              have hpow_le : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ θ ≤ (Real.log (n : ℝ)) ^ (θ + 2) := by
                have h1 : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ θ = (Real.log (n : ℝ)) ^ (θ + 1) := by
                  rw [Real.rpow_add hlog_pos, Real.rpow_one, mul_comm]
                rw [h1]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              have h2 : (81 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ θ ≤ (Real.log (n : ℝ)) ^ (θ + 2) * 81 := by
                linarith
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
    have hmul1 : (n : ℝ) * (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j ≤
        (A * (W2 : ℝ)) ^ θ * (n : ℝ) / (Real.log (n : ℝ)) ^ θ := by
      have := mul_le_mul_of_nonneg_left hterm1 hn_pos.le
      calc
        (n : ℝ) * (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j
            ≤ (n : ℝ) * ((A * (W2 : ℝ)) ^ θ / (Real.log (n : ℝ)) ^ θ) := this
        _ = (A * (W2 : ℝ)) ^ θ * (n : ℝ) / (Real.log (n : ℝ)) ^ θ := by ring
    calc
      (fittingRank (F := F) (tournamentOfBits n ori) : ℝ)
          ≤ (n : ℝ) * (((B.rank * B.rank : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) ^ j + (K : ℝ) := hfrR
      _ ≤ (A * (W2 : ℝ)) ^ θ * (n : ℝ) / (Real.log (n : ℝ)) ^ θ + (n : ℝ) / (Real.log (n : ℝ)) ^ θ :=
            add_le_add hmul1 hterm2
      _ = ((A * (W2 : ℝ)) ^ θ + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ θ := by ring
  -- Probability lower bound via `randomTournament_quasirandom_prob`.
  have hmono : randomTournamentProb n (fun ori => IsQuasirandomTournament (tournamentOfBits n ori) L₀) ≤
      randomTournamentProb n (fun ori =>
        expSpernerCapacity (tournamentOfBits n ori) ≤
          (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ∧
        (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ≤
          ((A * (W2 : ℝ)) ^ θ + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ θ) := by
    unfold randomTournamentProb
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (fun ori hori =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet ori (Finset.mem_filter.mp hori).2⟩)
  have hqr := randomTournament_quasirandom_prob (n := n) (L₀ := L₀)
  linarith

/-- **Theorem 6, Part 3 (Explicit All-Length Upper Bound `O(n / (ln n)^{log_3 2})`):**
    Directly applying `thm6_part1_sparse_packing` to the `p = 2` negacyclic FHLT family
    `fhltMatrix 2 s` gives for every `ε > 0` an explicit upper bound
    `2^{Σ(T_n)} ≤ fr_{F_2}(T_n) = O_ε(n / (ln n)^{log_3 2 - ε})`, and choosing
    `s = ⌊log_3((ln n)/16)⌋` directly gives the sharp `O(n / (ln n)^{log_3 2})` bound!
    Here we prove the exact sharp `O(n / (ln n)^{log_3 2})` bound with probability `≥ 1 - 1/n`. -/
theorem thm6_part3_explicit_log3_2 :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      randomTournamentProb n (fun ori =>
        expSpernerCapacity (tournamentOfBits n ori) ≤
          (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ∧
        (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ≤
          C * (n : ℝ) / (Real.log (n : ℝ)) ^ (Real.log 2 / Real.log 3)) ≥ 1 - 1 / (n : ℝ) := by
  -- Use `fhltMatrix 2 s` at `s = Nat.floor (Real.log (Real.log n / 20) / Real.log 3)`!
  -- Here `m_s = 2^s (2^s + 1) + 1`, `r_s = 2^s + 1`, `W_s = 3^s + 1`, so:
  -- 1. `r_s / m_s = (2^s + 1) / (2^s (2^s + 1) + 1) ≤ 2^{-s} = (3^s)^{-log_3 2} ≤ (60 / ln n)^{log_3 2}`!
  -- 2. `m_s * 4^{2 W_s} * L₀ ≤ (ln n)^2 * 4^{2 (ln n / 20 + 1)} * (40 ln n + 1) ≤ n / (ln n)^{log_3 2}`!
  set θ₀ : ℝ := Real.log 2 / Real.log 3
  have hθ₀_pos : 0 < θ₀ := div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))
  have hev : ∃ N₁ : ℕ, 3 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      60 ≤ Real.log (n : ℝ) ∧
      (Real.log (n : ℝ)) ^ (θ₀ + 4) * 1600 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have htend : Filter.Tendsto (fun t : ℝ => t ^ (θ₀ + 4) * Real.exp (-(t / 2)))
        Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (θ₀ + 4) (1 / 2 : ℝ) (by norm_num)
      simpa [div_eq_mul_inv, mul_comm] using h
    obtain ⟨T, hT⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1600))).exists_forall_of_atTop
    let T0 : ℝ := max T 60
    refine ⟨max 3 (Nat.ceil (Real.exp T0) + 1), le_max_left _ _, fun n hn => ?_⟩
    have hn_gt : Real.exp T0 < (n : ℝ) := by
      have h1 : (Nat.ceil (Real.exp T0) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp T0) < n by omega)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    have hlog_gt : T0 < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos T0) hn_gt
      rwa [Real.log_exp] at this
    refine ⟨le_trans (le_max_right T 60) hlog_gt.le, ?_⟩
    have hlt := hT (Real.log (n : ℝ)) (le_trans (le_max_left T 60) hlog_gt.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hexp_eq : Real.exp (Real.log (n : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
    rw [← hexp_eq]
    have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos (Real.log (n : ℝ) / 2)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  obtain ⟨N₁, hN₁3, hN₁⟩ := hev
  refine ⟨(60 : ℝ) ^ θ₀ + 1, N₁, by positivity, hN₁3, fun n hn => ?_⟩
  obtain ⟨hlog60, hpoly⟩ := hN₁ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set L₀ : ℕ := Nat.ceil (40 * Real.log (n : ℝ))
  have hL₀_ge : 40 * Real.log (n : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hL₀_le : (L₀ : ℝ) ≤ 40 * Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL₀_pos : 1 ≤ L₀ := by
    have : (1 : ℝ) ≤ (L₀ : ℝ) := by linarith
    exact_mod_cast this
  have hfail_le : (n : ℝ) ^ (2 * L₀) * Real.exp (-((L₀ : ℝ) ^ 2 / 18)) ≤ 1 / (n : ℝ) := by
    have h1 : (n : ℝ) ^ (2 * L₀) = Real.exp ((2 * (L₀ : ℝ)) * Real.log (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    rw [h1, ← Real.exp_add, one_div]
    have hinv : (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) := by rw [Real.exp_neg, Real.exp_log hn_pos]
    rw [hinv]
    apply Real.exp_le_exp.mpr
    nlinarith
  set s : ℕ := Nat.floor (Real.log (Real.log (n : ℝ) / 20) / Real.log 3)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs_ge1 : 1 ≤ s := by
    have hge : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ) / 20) / Real.log 3 := by
      rw [le_div_iff₀ hlog3_pos, one_mul]
      exact Real.log_le_log (by norm_num) (by linarith)
    exact Nat.le_floor hge
  have h3s_le : (3 : ℝ) ^ s ≤ Real.log (n : ℝ) / 20 := by
    have hfl : (s : ℝ) ≤ Real.log (Real.log (n : ℝ) / 20) / Real.log 3 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog3_pos.le)
    have h1 : (s : ℝ) * Real.log 3 ≤ Real.log (Real.log (n : ℝ) / 20) := (le_div_iff₀ hlog3_pos).mp hfl
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.rpow_natCast] at h2
    exact h2
  have h3s_gt : Real.log (n : ℝ) / 60 < (3 : ℝ) ^ s := by
    have hlt := Nat.lt_floor_add_one (Real.log (Real.log (n : ℝ) / 20) / Real.log 3)
    have h1 : Real.log (Real.log (n : ℝ) / 20) < ((s : ℝ) + 1) * Real.log 3 := (div_lt_iff₀ hlog3_pos).mp hlt
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      ← Nat.cast_add_one, Real.rpow_natCast, pow_succ] at h2
    linarith
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfoo := fhltMatrix_isFooling 2 s hs_ge1
  have hrk := fhltMatrix_rank 2 s hs_ge1
  have hwt := fhltMatrix_weights 2 s hs_ge1
  set ms := 2 ^ s * (2 ^ s + 1) + 1
  have hdet : ∀ ori : TournamentBits n, IsQuasirandomTournament (tournamentOfBits n ori) L₀ →
      expSpernerCapacity (tournamentOfBits n ori) ≤
        (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ∧
      (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ≤
        ((60 : ℝ) ^ θ₀ + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀ := by
    intro ori hQ
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨expSpernerCapacity_le_fittingRank (F := ZMod 2) (tournamentOfBits n ori), ?_⟩
    set d := 2 * 3 ^ s
    set K := ms * (4 ^ d * L₀)
    have hfr_le : fittingRank (F := ZMod 2) (tournamentOfBits n ori) ≤
        (n / ms) * (fhltMatrix 2 s).rank + K := by
      apply greedy_packing_fittingRank_le (Nat.succ_pos _)
        (isTournament_tournamentOfBits n ori).1 hfoo K
      intro U hU
      apply quasirandom_embedding (Nat.succ_pos _) hL₀_pos hQ hfoo _ hU
      intro i
      have h1 := hwt.1 i
      have h2 := hwt.2.1 i
      have h3 : 2 * (2 + 1) / 2 = 3 := by norm_num
      rw [h3] at h1 h2
      dsimp [d]; omega
    have hfrR : (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ≤
        (n : ℝ) * ((2 : ℝ) ^ s)⁻¹ + (K : ℝ) := by
      have h1 : (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ≤
          ((n / ms : ℕ) : ℝ) * ((2 ^ s + 1 : ℕ) : ℝ) + (K : ℝ) := by
        rw [hrk] at hfr_le; exact_mod_cast hfr_le
      have hms_pos : (0 : ℝ) < (ms : ℝ) := by exact_mod_cast Nat.succ_pos (2 ^ s * (2 ^ s + 1))
      have hdiv_le : ((n / ms : ℕ) : ℝ) ≤ (n : ℝ) / (ms : ℝ) := by
        rw [le_div_iff₀ hms_pos]
        exact_mod_cast Nat.div_mul_le_self n ms
      have hratio : ((2 ^ s + 1 : ℕ) : ℝ) / (ms : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹ := by
        rw [div_le_iff₀ hms_pos]
        have hmsR : (ms : ℝ) = (2 : ℝ) ^ s * ((2 : ℝ) ^ s + 1) + 1 := by push_cast [ms]; ring
        rw [hmsR, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        push_cast; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) s]
      have h2 : ((n / ms : ℕ) : ℝ) * ((2 ^ s + 1 : ℕ) : ℝ) ≤ (n : ℝ) * ((2 : ℝ) ^ s)⁻¹ := by
        calc
          ((n / ms : ℕ) : ℝ) * ((2 ^ s + 1 : ℕ) : ℝ)
              ≤ ((n : ℝ) / (ms : ℝ)) * ((2 ^ s + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
          _ = (n : ℝ) * (((2 ^ s + 1 : ℕ) : ℝ) / (ms : ℝ)) := by ring
          _ ≤ (n : ℝ) * ((2 : ℝ) ^ s)⁻¹ := mul_le_mul_of_nonneg_left hratio hn_pos.le
      linarith
    have hterm1 : ((2 : ℝ) ^ s)⁻¹ ≤ (60 : ℝ) ^ θ₀ / (Real.log (n : ℝ)) ^ θ₀ := by
      have heq : ((2 : ℝ) ^ s)⁻¹ = ((3 : ℝ) ^ s) ^ (-θ₀) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by positivity)]
        congr 1
        rw [Real.log_pow]
        dsimp [θ₀]
        rw [mul_assoc, mul_div_cancel₀ _ hlog3_pos.ne', mul_comm,
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [heq]
      have h1 : ((3 : ℝ) ^ s) ^ (-θ₀) ≤ (Real.log (n : ℝ) / 60) ^ (-θ₀) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by positivity) h3s_gt.le hθ₀_pos.le)
      refine h1.trans_eq ?_
      rw [Real.rpow_neg (by positivity), Real.div_rpow hlog_pos.le (by norm_num), inv_div]
    have hterm2 : (K : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀ := by
      -- `ms ≤ 3 * (3^s)^2 ≤ (ln n)^2`, `4^d = exp(2 * 3^s * ln 4) ≤ exp(ln n / 2) = n^{1/2}`!
      have hms_le : (ms : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have h2le3 : (2 : ℝ) ^ s ≤ (3 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
        have hmsR : (ms : ℝ) = (2 : ℝ) ^ s * ((2 : ℝ) ^ s + 1) + 1 := by push_cast [ms]; ring
        have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ s := one_le_pow₀ (by norm_num)
        have h1 : (2 : ℝ) ^ s * ((2 : ℝ) ^ s + 1) + 1 ≤ (3 : ℝ) ^ s * ((3 : ℝ) ^ s + 1) + 1 := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
        have h2 : (3 : ℝ) ^ s * ((3 : ℝ) ^ s + 1) + 1 ≤ (Real.log (n : ℝ)) ^ 2 := by
          nlinarith [h3s_le, h3ge1, hlog60]
        linarith
      have h4d_le : (4 : ℝ) ^ d ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (4 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
        have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.exp (Real.log (n : ℝ) / 2) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
        rw [h1, h2]
        apply Real.exp_le_exp.mpr
        have hlog4_lt : Real.log 4 < 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        have hdR : (d : ℝ) = 2 * (3 : ℝ) ^ s := by dsimp [d]; push_cast; ring
        rw [hdR]; nlinarith
      have hK_eq : (K : ℝ) = (ms : ℝ) * (4 : ℝ) ^ d * (L₀ : ℝ) := by dsimp [K]; push_cast; ring
      rw [hK_eq, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      have hL₀_bound : (L₀ : ℝ) ≤ 41 * Real.log (n : ℝ) := by linarith
      calc
        (ms : ℝ) * (4 : ℝ) ^ d * (L₀ : ℝ) * (Real.log (n : ℝ)) ^ θ₀
            ≤ (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (41 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ θ₀ := by
              have h1 := mul_le_mul hms_le h4d_le (by positivity) (by positivity)
              have h2 := mul_le_mul h1 hL₀_bound (Nat.cast_nonneg L₀) (by positivity)
              exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlog_pos.le _)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * ((Real.log (n : ℝ)) ^ (θ₀ + 4) * 1600) := by
              have hpow_le : (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ θ₀ ≤
                  (Real.log (n : ℝ)) ^ (θ₀ + 4) := by
                have h1 : (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ θ₀ =
                    (Real.log (n : ℝ)) ^ (θ₀ + 3) := by
                  rw [show (θ₀ + 3 : ℝ) = θ₀ + 2 + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_add hlog_pos,
                    Real.rpow_one, Real.rpow_two]; ring
                rw [h1]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              have h2 : (Real.log (n : ℝ)) ^ 2 * (41 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ θ₀ ≤
                  (Real.log (n : ℝ)) ^ (θ₀ + 4) * 1600 := by
                nlinarith [Real.rpow_pos_of_pos hlog_pos (θ₀ + 4)]
              have hrew : (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (41 * Real.log (n : ℝ)) *
                  (Real.log (n : ℝ)) ^ θ₀ =
                  (n : ℝ) ^ ((1 : ℝ) / 2) * ((Real.log (n : ℝ)) ^ 2 * (41 * Real.log (n : ℝ)) *
                    (Real.log (n : ℝ)) ^ θ₀) := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hmul1 : (n : ℝ) * ((2 : ℝ) ^ s)⁻¹ ≤ (60 : ℝ) ^ θ₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀ := by
      have := mul_le_mul_of_nonneg_left hterm1 hn_pos.le
      calc
        (n : ℝ) * ((2 : ℝ) ^ s)⁻¹ ≤ (n : ℝ) * ((60 : ℝ) ^ θ₀ / (Real.log (n : ℝ)) ^ θ₀) := this
        _ = (60 : ℝ) ^ θ₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀ := by ring
    calc
      (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ)
          ≤ (n : ℝ) * ((2 : ℝ) ^ s)⁻¹ + (K : ℝ) := hfrR
      _ ≤ (60 : ℝ) ^ θ₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀ + (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀ :=
            add_le_add hmul1 hterm2
      _ = ((60 : ℝ) ^ θ₀ + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀ := by ring
  have hmono : randomTournamentProb n (fun ori => IsQuasirandomTournament (tournamentOfBits n ori) L₀) ≤
      randomTournamentProb n (fun ori =>
        expSpernerCapacity (tournamentOfBits n ori) ≤
          (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ∧
        (fittingRank (F := ZMod 2) (tournamentOfBits n ori) : ℝ) ≤
          ((60 : ℝ) ^ θ₀ + 1) * (n : ℝ) / (Real.log (n : ℝ)) ^ θ₀) := by
    unfold randomTournamentProb
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (fun ori hori =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet ori (Finset.mem_filter.mp hori).2⟩)
  have hqr := randomTournament_quasirandom_prob (n := n) (L₀ := L₀)
  linarith

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
