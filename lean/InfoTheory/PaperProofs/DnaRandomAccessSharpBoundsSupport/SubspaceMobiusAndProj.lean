import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceModel
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# General-`k` Möbius Identity, Innovation-Chain Sum, and Simultaneous-Recovery Projection Residual

Formalizes:
- **Theorem 3(1) (`thm:A4-lower`, eq. (15))**: `sum_expTau_eq_chain_sum`.
- **Theorem 2(1) (`thm:A4-upper`, eq. (11))**: `thm_A4_upper_part1_mobius`, via exact subspace
  counting (`card_subspaces_finrank_eq_qBinom`) and Möbius inversion on `Submodule F (Fin k → F)`.
- **Proposition 1 (`prop:proj-residual`, eqs. (22)--(23))**:
  1. Same-clock event equivalence `{τ_{i,j}^- < τ_i} = {τ_i = τ_j}`, innovation-chain
     representation and Möbius projection identity for `R_avg(P)`.
  2. Universal lower bound `R_avg(P) ≥ 2(1 - W_1)/(k(k-1))` and two-line proof of
     `A_2 ≥ 2√2 - 1`.
  3. Asymptotic upper bound `R_avg(G_k) ≤ (1 - W_1) T*_avg + o(1)` with equality
     characterization.
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators

section MobiusAndInnovationSum

open Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Linearly independent ordered `d`-tuples of projective lines in `PP(F^k)`. -/
def orderedIndepLines (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k d : ℕ) :
    Finset (Fin d → ProjLine F k) :=
  univ.filter (fun L => Module.finrank F (⨆ r : Fin d, (L r).1 : Submodule F (Fin k → F)) = d)

/-- **Theorem 3(1) (`thm:A4-lower`, eq. (15)):**
Total expected recovery time expressed as a strictly positive sum over ordered linearly
independent tuples of projective lines. -/
theorem thm_A4_lower_part1_sum {k : ℕ} (P : ProjDist F k) :
    ∑ i : Fin k, expTau P i = (k : ℝ) +
      ∑ d ∈ Ico 1 k, ∑ L ∈ orderedIndepLines F k d,
        (numOmitted (⨆ r : Fin d, (L r).1) : ℝ) * (∏ r : Fin d, P.prob (L r)) /
          (∏ r : Fin d, (1 - subProb P (prefixSpan L r))) := by
  rw [sum_expTau_eq_sum_numOmitted]
  -- Partition subspaces V by their dimension d = finrank F V ∈ range (k + 1)
  have hdim_le : ∀ V : Submodule F (Fin k → F), Module.finrank F V ≤ k := fun V => by
    have := Submodule.finrank_le V
    rwa [Module.finrank_fin_fun] at this
  have htop_zero : numOmitted (⊤ : Submodule F (Fin k → F)) = 0 := by
    unfold numOmitted
    simp
  have hbot_k : numOmitted (⊥ : Submodule F (Fin k → F)) = k := by
    unfold numOmitted
    have : univ.filter (fun i : Fin k => stdBasisVec F i ∉ (⊥ : Submodule F (Fin k → F))) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Submodule.mem_bot, iff_true]
      intro h; have := congr_fun h i; simp [stdBasisVec] at this
    rw [this, card_fin]
  -- Group sum over V by finrank F V ∈ range (k + 1)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun V : Submodule F (Fin k → F) => Module.finrank F V)
    (t := range (k + 1)) (fun V _ => mem_range.mpr (Nat.lt_succ_of_le (hdim_le V)))]
  -- Peel d = k (only V = ⊤, where numOmitted = 0)
  rw [sum_range_succ]
  have hd_k : ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => Module.finrank F V = k),
      (numOmitted V : ℝ) * occTime P V = 0 := by
    apply sum_eq_zero
    intro V hV
    have hdimV : Module.finrank F V = k := (mem_filter.mp hV).2
    have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_fin_fun])
    rw [hVtop, htop_zero, Nat.cast_zero, zero_mul]
  rw [hd_k, add_zero]
  cases k with
  | zero => simp
  | succ k' =>
    -- Peel d = 0 (only V = ⊥, where numOmitted = k'+1 and occTime = 1)
    rw [sum_range_succ']
    have hd_0 : ∑ V ∈ univ.filter (fun V : Submodule F (Fin (k' + 1) → F) => Module.finrank F V = 0),
        (numOmitted V : ℝ) * occTime P V = ((k' + 1 : ℕ) : ℝ) := by
      have hfilt : univ.filter (fun V : Submodule F (Fin (k' + 1) → F) => Module.finrank F V = 0) = {⊥} := by
        ext V; simp [Submodule.finrank_eq_zero]
      rw [hfilt, sum_singleton, hbot_k, occTime_bot, mul_one]
    rw [hd_0, add_comm]
    congr 1
    -- Match range k' (shifted by +1) with Ico 1 (k' + 1)
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl
    intro m hm
    have hm_lt : m < k' := mem_range.mp hm
    -- On each d = m + 1 ∈ [1, k'], group orderedIndepLines by V = ⨆ r, (L r).1
    have h1 : 1 + m = m + 1 := add_comm 1 m
    rw [h1]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := orderedIndepLines F (k' + 1) (m + 1))
      (g := fun L : Fin (m + 1) → ProjLine F (k' + 1) => (⨆ r : Fin (m + 1), (L r).1 : Submodule F (Fin (k' + 1) → F)))
      (t := univ.filter (fun V : Submodule F (Fin (k' + 1) → F) => Module.finrank F V = m + 1))
      (fun L hL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hL).2⟩)]
    apply sum_congr rfl
    intro V hV
    have hdimV : Module.finrank F V = m + 1 := (mem_filter.mp hV).2
    have hVtop : V ≠ ⊤ := by
      intro h; rw [h, finrank_top, Module.finrank_fin_fun] at hdimV; omega
    rw [thm_A4_lower_part1_SV P (m + 1) (by omega) V hdimV hVtop]
    have hfilt_eq : (orderedIndepLines F (k' + 1) (m + 1)).filter
        (fun L => (⨆ r : Fin (m + 1), (L r).1) = V) = orderedBases V (m + 1) := by
      ext L
      simp only [orderedIndepLines, orderedBases, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hdimV, h⟩⟩
    rw [hfilt_eq, ← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro L hL
    have hLspan : (⨆ r : Fin (m + 1), (L r).1) = V := (mem_filter.mp hL).2
    rw [hLspan]
    have hprod_last : ∏ r : Fin (m + 1), (1 - subProb P (prefixSpan L r)) =
        (∏ r : Fin m, (1 - subProb P (prefixSpan L ⟨r.1, by omega⟩))) * (1 - subProb P V) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      have hlast : prefixSpan L (Fin.last m) = V := by
        rw [← hLspan]
        unfold prefixSpan
        apply le_antisymm
        · exact iSup₂_le fun i _ => le_iSup (fun r : Fin (m + 1) => (L r).1) i
        · exact iSup_le fun i => le_iSup₂_of_le i (Fin.le_last i) le_rfl
      rw [hlast]
    rw [hprod_last]
    simp only [div_eq_mul_inv, mul_inv]
    set A := (numOmitted V : ℝ)
    set B := (1 - subProb P V)⁻¹
    set C := ∏ r : Fin (m + 1), P.prob (L r)
    set D := (∏ r : Fin m, (1 - subProb P (prefixSpan L ⟨r.1, by omega⟩)))⁻¹
    change A * C * (D * B) = A * B * (C * D)
    ring

/-! ### Exact Subspace Counting and Theorem 2(1) (`thm:A4-upper` part 1) -/

/-- Alternate `q`-binomial recurrence `qBinom q (n + 1) (k + 1) = qBinom q n (k + 1) + q^(n - k) * qBinom q n k`. -/
lemma qBinom_succ_alt (q : ℝ) : ∀ n k, k ≤ n →
    qBinom q (n + 1) (k + 1) = qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [qBinom]
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      have h1 : qBinom q (m + 1) 1 = qBinom q m 1 + q ^ m := by
        have := ih 0 (Nat.zero_le m)
        have hq0' : qBinom q m 0 = 1 := by cases m <;> rfl
        rw [hq0', mul_one, Nat.sub_zero] at this
        exact this
      have hq0' : qBinom q (m + 1) 0 = 1 := rfl
      have h2 : qBinom q (m + 2) 1 = q * qBinom q (m + 1) 1 + 1 := by
        change q ^ 1 * qBinom q (m + 1) 1 + qBinom q (m + 1) 0 = _
        rw [pow_one, hq0']
      have h3 : qBinom q (m + 1) 1 = q * qBinom q m 1 + 1 := by
        change q ^ 1 * qBinom q m 1 + qBinom q m 0 = _
        have hq0m : qBinom q m 0 = 1 := by cases m <;> rfl
        rw [pow_one, hq0m]
      rw [h2, Nat.sub_zero, hq0', mul_one]
      have hpow : q * q ^ m = q ^ (m + 1) := by rw [pow_succ']
      linear_combination q * h1 - h3 + hpow
    | succ k' =>
      have hle : k' ≤ m := by omega
      by_cases hlt : k' + 1 ≤ m
      · have ih1 := ih (k' + 1) hlt
        have ih2 := ih k' hle
        have hexp3 : m + 1 - (k' + 1) = m - k' := by omega
        have hpow : q ^ (k' + 2) * q ^ (m - (k' + 1)) = q ^ (m - k') * q ^ (k' + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        change q ^ (k' + 2) * qBinom q (m + 1) (k' + 2) + qBinom q (m + 1) (k' + 1) =
          qBinom q (m + 1) (k' + 2) + q ^ (m + 1 - (k' + 1)) * qBinom q (m + 1) (k' + 1)
        rw [hexp3]
        conv_lhs => rw [ih1, ih2]
        have hrec1 : qBinom q (m + 1) (k' + 2) = q ^ (k' + 2) * qBinom q m (k' + 2) + qBinom q m (k' + 1) := rfl
        have hrec2 : qBinom q (m + 1) (k' + 1) = q ^ (k' + 1) * qBinom q m (k' + 1) + qBinom q m k' := rfl
        rw [hrec1, hrec2]
        linear_combination qBinom q m (k' + 1) * hpow
      · have heq : k' = m := by omega
        rw [heq]
        change qBinom q (m + 2) (m + 2) =
          qBinom q (m + 1) (m + 2) + q ^ (m + 1 - (m + 1)) * qBinom q (m + 1) (m + 1)
        simp only [Nat.sub_self, pow_zero, one_mul, qBinom_self]
        rw [qBinom_eq_zero_of_lt q (by omega : m + 1 < m + 2), zero_add]

noncomputable local instance instFintypeSubmoduleGen {M : Type*} [AddCommGroup M] [Module F M]
    [Fintype M] : Fintype (Submodule F M) := by
  haveI : Finite (Submodule F M) :=
    Finite.of_injective (SetLike.coe : Submodule F M → Set M) SetLike.coe_injective
  exact Fintype.ofFinite _

omit [DecidableEq F] in
lemma card_module_eq_pow_finrank {M : Type*} [AddCommGroup M] [Module F M] [Fintype M]
    {n : ℕ} (hM : Module.finrank F M = n) :
    Fintype.card M = (Fintype.card F) ^ n := by
  let e := (Module.finBasisOfFinrankEq F M hM).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

omit [DecidableEq F] in
/-- Number of 1-dimensional subspaces of a `d`-dimensional vector space over `F` not contained
in a fixed `(d - 1)`-dimensional hyperplane `H` equals `q^(d - 1)`. -/
lemma card_lines_not_le_hyperplane {M : Type*} [AddCommGroup M] [Module F M] [Fintype M]
    (H : Submodule F M) {d : ℕ} (hM : Module.finrank F M = d + 1) (hH : Module.finrank F H = d) :
    ((univ.filter (fun L : Submodule F M => Module.finrank F L = 1 ∧ ¬ L ≤ H)).card : ℝ) =
      (Fintype.card F : ℝ) ^ d := by
  set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hcardM : Fintype.card M = q ^ (d + 1) := card_module_eq_pow_finrank hM
  have hcardH : Fintype.card H = q ^ d := card_module_eq_pow_finrank hH
  -- Count vectors v ∈ M \ H by grouping by L = F ∙ v
  have hvec_count : (univ.filter (fun v : M => v ∉ H)).card = q ^ (d + 1) - q ^ d := by
    have hcomp : (univ.filter (fun v : M => v ∈ H)).card + (univ.filter (fun v : M => v ∉ H)).card =
        Fintype.card M := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset M)) (p := fun v : M => v ∈ H)
      rwa [card_univ] at this
    have hHcard : (univ.filter (fun v : M => v ∈ H)).card = Fintype.card H := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x => ⟨x.1, (mem_filter.mp x.2).2⟩,
        fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩, fun _ => rfl, fun _ => rfl⟩
    omega
  have hfiber : (univ.filter (fun v : M => v ∉ H)).card =
      (univ.filter (fun L : Submodule F M => Module.finrank F L = 1 ∧ ¬ L ≤ H)).card * (q - 1) := by
    have hmaps : ∀ v ∈ univ.filter (fun v : M => v ∉ H),
        (Submodule.span F ({v} : Set M)) ∈
          univ.filter (fun L : Submodule F M => Module.finrank F L = 1 ∧ ¬ L ≤ H) := by
      intro v hv
      have hvH : v ∉ H := (mem_filter.mp hv).2
      have hv0 : v ≠ 0 := fun h => hvH (h ▸ H.zero_mem)
      exact mem_filter.mpr ⟨mem_univ _, finrank_span_singleton hv0,
        fun hle => hvH (hle (Submodule.subset_span (Set.mem_singleton v)))⟩
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hconst : ∀ L ∈ univ.filter (fun L : Submodule F M => Module.finrank F L = 1 ∧ ¬ L ≤ H),
        ∑ _v ∈ (univ.filter (fun v : M => v ∉ H)).filter (fun v => Submodule.span F ({v} : Set M) = L), 1 =
          q - 1 := by
      intro L hL
      have ⟨hL1, hLH⟩ := (mem_filter.mp hL).2
      rw [← Finset.card_eq_sum_ones]
      -- The fiber is exactly {v ∈ L | v ≠ 0}
      have hset : (univ.filter (fun v : M => v ∉ H)).filter (fun v => Submodule.span F ({v} : Set M) = L) =
          univ.filter (fun v : M => v ∈ L ∧ v ≠ 0) := by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hvH, hspan⟩
          exact ⟨hspan ▸ Submodule.subset_span (Set.mem_singleton v), fun h0 => hvH (h0 ▸ H.zero_mem)⟩
        · rintro ⟨hvL, hv0⟩
          have hle : Submodule.span F ({v} : Set M) ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
          have hspan : Submodule.span F ({v} : Set M) = L :=
            Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv0, hL1])
          exact ⟨fun hvH => hLH (hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvH)), hspan⟩
      rw [hset]
      have hcardL : Fintype.card L = q := by
        have := card_module_eq_pow_finrank hL1
        rwa [pow_one] at this
      have hcardL' : (univ.filter (fun v : M => v ∈ L)).card = q := by
        rw [← hcardL, ← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun x => ⟨x.1, (mem_filter.mp x.2).2⟩,
          fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩, fun _ => rfl, fun _ => rfl⟩
      have h0mem : (0 : M) ∈ univ.filter (fun v : M => v ∈ L) := mem_filter.mpr ⟨mem_univ _, L.zero_mem⟩
      have herase : univ.filter (fun v : M => v ∈ L ∧ v ≠ 0) = (univ.filter (fun v : M => v ∈ L)).erase 0 := by
        ext v; simp [and_comm]
      rw [herase, card_erase_of_mem h0mem, hcardL']
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  have hmul : (univ.filter (fun L : Submodule F M => Module.finrank F L = 1 ∧ ¬ L ≤ H)).card * (q - 1) =
      q ^ d * (q - 1) := by
    rw [← hfiber, hvec_count, pow_succ, Nat.mul_sub_left_distrib, mul_one]
  have hnat : (univ.filter (fun L : Submodule F M => Module.finrank F L = 1 ∧ ¬ L ≤ H)).card = q ^ d :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hmul
  rw [hnat]; push_cast; rfl

omit [Fintype F] [DecidableEq F] in
lemma finrank_comap_subtype_eq {M : Type*} [AddCommGroup M] [Module F M] [Fintype M]
    {H U : Submodule F M} (h : U ≤ H) :
    Module.finrank F (U.comap H.subtype) = Module.finrank F U := by
  have heq := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective H.subtype
    (Submodule.injective_subtype H) (U.comap H.subtype))
  rw [Submodule.map_comap_eq_of_le (by simpa using h)] at heq
  exact heq

omit [DecidableEq F] in
/-- Exact count of `j`-dimensional subspaces of an `n`-dimensional `F`-vector space equals `qBinom q n j`. -/
theorem card_subspaces_finrank_eq_qBinom {M : Type*} [AddCommGroup M] [Module F M] [Fintype M]
    {n : ℕ} (hM : Module.finrank F M = n) (j : ℕ) :
    ((univ.filter (fun U : Submodule F M => Module.finrank F U = j)).card : ℝ) =
      qBinom (Fintype.card F : ℝ) n j := by
  induction n generalizing M j with
  | zero =>
    cases j with
    | zero =>
      have hfilt : univ.filter (fun U : Submodule F M => Module.finrank F U = 0) = {⊥} := by
        ext U; simp [Submodule.finrank_eq_zero]
      rw [hfilt, card_singleton]; simp [qBinom]
    | succ j' =>
      have hfilt : univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1) = ∅ := by
        ext U; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have := Submodule.finrank_le U; omega
      rw [hfilt, card_empty]; simp [qBinom]
  | succ n' ih =>
    cases j with
    | zero =>
      have hfilt : univ.filter (fun U : Submodule F M => Module.finrank F U = 0) = {⊥} := by
        ext U; simp [Submodule.finrank_eq_zero]
      rw [hfilt, card_singleton]; simp [qBinom]
    | succ j' =>
      by_cases hj : j' ≤ n'
      · -- Choose a hyperplane H ⊂ M of dimension n'
        let b := Module.finBasisOfFinrankEq F M hM
        let H : Submodule F M := Submodule.span F (Set.range (fun i : Fin n' => b i.castSucc))
        have hH : Module.finrank F H = n' := by
          have hinj : Function.Injective (fun i : Fin n' => b i.castSucc) :=
            b.injective.comp (Fin.castSucc_injective n')
          have hli : LinearIndependent F (fun i : Fin n' => b i.castSucc) :=
            b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective n')
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        -- Partition {U | finrank U = j'+1} into U ≤ H and ¬ U ≤ H
        have hsplit :
            (univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1)).card =
            (univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1 ∧ U ≤ H)).card +
            (univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1 ∧ ¬ U ≤ H)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext U; simp only [mem_filter, mem_union, mem_univ, true_and]; tauto
          · rw [Finset.disjoint_filter]; intro U _ h1 h2; exact h2.2 h1.2
        rw [hsplit, Nat.cast_add, qBinom_succ_alt _ n' j' hj]
        congr 1
        · -- Part 1: U ≤ H has count qBinom q n' (j' + 1)
          have hbij : (univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1 ∧ U ≤ H)).card =
              (univ.filter (fun U' : Submodule F H => Module.finrank F U' = j' + 1)).card := by
            apply Finset.card_bij (fun U _ => U.comap H.subtype)
            · intro U hU
              have ⟨hdimU, hUH⟩ := (mem_filter.mp hU).2
              rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
              rw [finrank_comap_subtype_eq hUH, hdimU]
            · intro U₁ hU₁ U₂ hU₂ heq
              have h1 : (U₁.comap H.subtype).map H.subtype = U₁ :=
                Submodule.map_comap_eq_of_le (by simpa using (mem_filter.mp hU₁).2.2)
              have h2 : (U₂.comap H.subtype).map H.subtype = U₂ :=
                Submodule.map_comap_eq_of_le (by simpa using (mem_filter.mp hU₂).2.2)
              rw [← h1, ← h2, heq]
            · intro U' hU'
              refine ⟨U'.map H.subtype, ?_, Submodule.comap_map_eq_of_injective (Submodule.injective_subtype H) U'⟩
              rw [mem_filter]
              refine ⟨mem_univ _, ?_, Submodule.map_subtype_le H U'⟩
              rw [← (mem_filter.mp hU').2]
              exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective H.subtype
                (Submodule.injective_subtype H) U')).symm
          rw [hbij]
          exact ih hH (j' + 1)
        · -- Part 2: ¬ U ≤ H grouped by W = U ⊓ H (of dim j' inside H)
          have hmaps : ∀ U ∈ univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1 ∧ ¬ U ≤ H),
              (U ⊓ H) ∈ univ.filter (fun W : Submodule F M => Module.finrank F W = j' ∧ W ≤ H) := by
            intro U hU
            have ⟨hdimU, hUH⟩ := (mem_filter.mp hU).2
            have hsup : U ⊔ H = ⊤ := by
              have hgt : H < U ⊔ H := lt_of_le_of_ne (le_sup_right : H ≤ U ⊔ H) (fun h => hUH (h ▸ le_sup_left))
              have hlt : Module.finrank F H < Module.finrank F (U ⊔ H : Submodule F M) :=
                Submodule.finrank_lt_finrank_of_lt hgt
              have hle : Module.finrank F (U ⊔ H : Submodule F M) ≤ n' + 1 := hM ▸ Submodule.finrank_le (U ⊔ H)
              exact Submodule.eq_top_of_finrank_eq (by omega)
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq U H
            rw [hsup, finrank_top, hM, hdimU, hH] at hadd
            exact mem_filter.mpr ⟨mem_univ _, by omega, inf_le_right⟩
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps, Nat.cast_sum]
          have hfiber_const : ∀ W ∈ univ.filter (fun W : Submodule F M => Module.finrank F W = j' ∧ W ≤ H),
              ((∑ _U ∈ (univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1 ∧ ¬ U ≤ H)).filter
                (fun U => U ⊓ H = W), 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ (n' - j') := by
            intro W hW
            have ⟨hdimW, hWH⟩ := (mem_filter.mp hW).2
            rw [← Finset.card_eq_sum_ones]
            -- Quotient M ⧸ W has finrank (n' - j') + 1, H.map W.mkQ has finrank n' - j'
            have hqM : Module.finrank F (M ⧸ W) = (n' - j') + 1 := by
              have := Submodule.finrank_quotient_add_finrank W
              rw [hM, hdimW] at this; omega
            have hqH : Module.finrank F (H.map W.mkQ) = n' - j' := by
              have hker : LinearMap.ker (W.mkQ.domRestrict H) = W.comap H.subtype := by
                ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
              have hrt := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict H)
              have hrng : LinearMap.range (W.mkQ.domRestrict H) = H.map W.mkQ := by
                ext y; simp [Submodule.mem_map]
              have hcomap : Module.finrank F (W.comap H.subtype) = j' := by
                rw [finrank_comap_subtype_eq hWH, hdimW]
              rw [hrng, hker, hcomap, hH] at hrt; omega
            have hbij2 :
                ((univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1 ∧ ¬ U ≤ H)).filter
                  (fun U => U ⊓ H = W)).card =
                (univ.filter (fun L : Submodule F (M ⧸ W) =>
                  Module.finrank F L = 1 ∧ ¬ L ≤ H.map W.mkQ)).card := by
              apply Finset.card_bij (fun U _ => U.map W.mkQ)
              · intro U hU
                have ⟨hU1, hUinf⟩ := mem_filter.mp hU
                have ⟨hdimU, hUH⟩ := (mem_filter.mp hU1).2
                have hWU : W ≤ U := hUinf ▸ inf_le_left
                rw [mem_filter]; refine ⟨mem_univ _, ?_, ?_⟩
                · have hrt := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict U)
                  have hrng : LinearMap.range (W.mkQ.domRestrict U) = U.map W.mkQ := by
                    ext y; simp [Submodule.mem_map]
                  have hker : LinearMap.ker (W.mkQ.domRestrict U) = W.comap U.subtype := by
                    ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
                  have hcomap : Module.finrank F (W.comap U.subtype) = j' := by
                    rw [finrank_comap_subtype_eq hWU, hdimW]
                  rw [hrng, hker, hcomap, hdimU] at hrt; omega
                · intro hle
                  apply hUH
                  intro u hu
                  have : W.mkQ u ∈ H.map W.mkQ := hle (Submodule.mem_map_of_mem hu)
                  rcases Submodule.mem_map.mp this with ⟨h, hhH, hEq⟩
                  have hsub : u - h ∈ W := by
                    rw [← Submodule.Quotient.mk_eq_zero]
                    change W.mkQ (u - h) = 0
                    rw [map_sub, hEq, sub_self]
                  have : u = (u - h) + h := by abel
                  rw [this]; exact H.add_mem (hWH hsub) hhH
              · intro U₁ hU₁ U₂ hU₂ heq
                have hW1 : W ≤ U₁ := (mem_filter.mp hU₁).2 ▸ inf_le_left
                have hW2 : W ≤ U₂ := (mem_filter.mp hU₂).2 ▸ inf_le_left
                have hc1 : (U₁.map W.mkQ).comap W.mkQ = U₁ := by
                  rw [Submodule.comap_map_eq, Submodule.ker_mkQ]; exact sup_eq_left.mpr hW1
                have hc2 : (U₂.map W.mkQ).comap W.mkQ = U₂ := by
                  rw [Submodule.comap_map_eq, Submodule.ker_mkQ]; exact sup_eq_left.mpr hW2
                rw [← hc1, ← hc2, heq]
              · intro L hL
                have ⟨hL1, hLH⟩ := (mem_filter.mp hL).2
                refine ⟨L.comap W.mkQ, ?_, Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective W) L⟩
                rw [mem_filter, mem_filter]
                have hWle : W ≤ L.comap W.mkQ := by
                  intro w hw
                  rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw]
                  exact L.zero_mem
                have hdimC : Module.finrank F (L.comap W.mkQ) = j' + 1 := by
                  have hrt := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict (L.comap W.mkQ))
                  have hrng : LinearMap.range (W.mkQ.domRestrict (L.comap W.mkQ)) = L := by
                    ext y; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
                    constructor
                    · rintro ⟨x, hx, rfl⟩; exact hx
                    · intro hy; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W y; exact ⟨x, hy, rfl⟩
                  have hker : LinearMap.ker (W.mkQ.domRestrict (L.comap W.mkQ)) = W.comap (L.comap W.mkQ).subtype := by
                    ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
                  have hcomap : Module.finrank F (W.comap (L.comap W.mkQ).subtype) = j' := by
                    rw [finrank_comap_subtype_eq hWle, hdimW]
                  rw [hrng, hker, hcomap, hL1] at hrt; omega
                have hnotH : ¬ L.comap W.mkQ ≤ H := by
                  intro hle; apply hLH
                  have hmap : (L.comap W.mkQ).map W.mkQ = L :=
                    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective W) L
                  rw [← hmap]; exact Submodule.map_mono hle
                refine ⟨⟨mem_univ _, hdimC, hnotH⟩, ?_⟩
                apply le_antisymm
                · intro x ⟨hxL, hxH⟩
                  by_contra hxW
                  -- Then W ⊔ F ∙ x ≤ L.comap W.mkQ has dim j' + 1 = dim(L.comap W.mkQ)
                  have hle1 : W ⊔ Submodule.span F {x} ≤ L.comap W.mkQ :=
                    sup_le hWle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
                  have hle2 : W ⊔ Submodule.span F {x} ≤ H :=
                    sup_le hWH (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxH))
                  have hgt : W < W ⊔ Submodule.span F {x} :=
                    lt_of_le_of_ne le_sup_left (fun h => hxW (h ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))))
                  have hlt := Submodule.finrank_lt_finrank_of_lt hgt
                  have hle_dim := Submodule.finrank_mono hle1
                  have heq : W ⊔ Submodule.span F {x} = L.comap W.mkQ :=
                    Submodule.eq_of_le_of_finrank_eq hle1 (by omega)
                  exact hnotH (heq ▸ hle2)
                · exact le_inf hWle hWH
            rw [hbij2]
            exact card_lines_not_le_hyperplane (H.map W.mkQ) hqM hqH
          rw [sum_congr rfl hfiber_const, sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          -- Count of W ≤ H with finrank W = j' equals qBinom q n' j'
          have hbijW : (univ.filter (fun W : Submodule F M => Module.finrank F W = j' ∧ W ≤ H)).card =
              (univ.filter (fun W' : Submodule F H => Module.finrank F W' = j')).card := by
            apply Finset.card_bij (fun W _ => W.comap H.subtype)
            · intro W hW
              have ⟨hdimW, hWH⟩ := (mem_filter.mp hW).2
              rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
              rw [finrank_comap_subtype_eq hWH, hdimW]
            · intro W₁ hW₁ W₂ hW₂ heq
              have h1 : (W₁.comap H.subtype).map H.subtype = W₁ :=
                Submodule.map_comap_eq_of_le (by simpa using (mem_filter.mp hW₁).2.2)
              have h2 : (W₂.comap H.subtype).map H.subtype = W₂ :=
                Submodule.map_comap_eq_of_le (by simpa using (mem_filter.mp hW₂).2.2)
              rw [← h1, ← h2, heq]
            · intro W' hW'
              refine ⟨W'.map H.subtype, ?_, Submodule.comap_map_eq_of_injective (Submodule.injective_subtype H) W'⟩
              rw [mem_filter]; refine ⟨mem_univ _, ?_, Submodule.map_subtype_le H W'⟩
              rw [← (mem_filter.mp hW').2]
              exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective H.subtype
                (Submodule.injective_subtype H) W')).symm
          rw [hbijW]
          exact ih hH j'
      · have hfilt : univ.filter (fun U : Submodule F M => Module.finrank F U = j' + 1) = ∅ := by
          ext U; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          have := Submodule.finrank_le U; omega
        rw [hfilt, card_empty, Nat.cast_zero]
        exact (qBinom_eq_zero_of_lt _ (by omega)).symm

/-- Symmetry of `q`-binomial coefficients: `[n choose n - j]_q = [n choose j]_q` for `j ≤ n`. -/
lemma qBinom_symm (q : ℝ) : ∀ n j, j ≤ n → qBinom q n (n - j) = qBinom q n j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ n' ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.sub_zero, qBinom_self]; rfl
    | succ j' =>
      by_cases hlt : j' + 1 ≤ n'
      · have hsub : n' + 1 - (j' + 1) = (n' - (j' + 1)) + 1 := by omega
        rw [hsub, qBinom_succ_alt q n' (n' - (j' + 1)) (by omega)]
        have h1 : n' - (n' - (j' + 1)) = j' + 1 := by omega
        have h2 : n' - (j' + 1) + 1 = n' - j' := by omega
        rw [h1, h2, ih (j' + 1) hlt, ih j' (by omega)]
        change qBinom q n' j' + q ^ (j' + 1) * qBinom q n' (j' + 1) =
          q ^ (j' + 1) * qBinom q n' (j' + 1) + qBinom q n' j'
        ring
      · have heq : j' = n' := by omega
        rw [heq, Nat.sub_self, qBinom_self]; rfl

/-- Subspace-lattice Möbius function `μ(U, V) = (-1)^(dim V - dim U) * q^((dim V - dim U).choose 2)`. -/
def mobiusSub (q : ℝ) {k : ℕ} (U V : Submodule F (Fin k → F)) : ℝ :=
  (-1 : ℝ) ^ (Module.finrank F V - Module.finrank F U) *
    q ^ ((Module.finrank F V - Module.finrank F U).choose 2)

omit [Fintype F] [DecidableEq F] in
lemma finrank_map_mkQ_add {M : Type*} [AddCommGroup M] [Module F M] [Fintype M]
    {U W : Submodule F M} (hUW : U ≤ W) :
    Module.finrank F (W.map U.mkQ) + Module.finrank F U = Module.finrank F W := by
  have hrt := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict W)
  have hrng : LinearMap.range (U.mkQ.domRestrict W) = W.map U.mkQ := by
    ext y; simp [Submodule.mem_map]
  have hker : LinearMap.ker (U.mkQ.domRestrict W) = U.comap W.subtype := by
    ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
  rw [hrng, hker, finrank_comap_subtype_eq hUW] at hrt
  exact hrt

omit [Fintype F] [DecidableEq F] in
lemma finrank_comap_mkQ_eq {M : Type*} [AddCommGroup M] [Module F M] [Fintype M]
    (U : Submodule F M) (W' : Submodule F (M ⧸ U)) :
    Module.finrank F (W'.comap U.mkQ) = Module.finrank F W' + Module.finrank F U := by
  have hUle : U ≤ W'.comap U.mkQ := by
    intro x hx; rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx]
    exact W'.zero_mem
  have h := finrank_map_mkQ_add hUle
  rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U) W'] at h
  exact h.symm

/-- Count of intermediate subspaces `W` with `U ≤ W ≤ V` and `dim W - dim U = j` equals `[dim V - dim U choose j]_q`. -/
lemma card_intermediate_subspaces {k : ℕ} {U V : Submodule F (Fin k → F)} (hUV : U ≤ V) (j : ℕ) :
    (((univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
      (fun W : Submodule F (Fin k → F) => Module.finrank F W - Module.finrank F U = j)).card : ℝ) =
      qBinom (Fintype.card F : ℝ) (Module.finrank F V - Module.finrank F U) j := by
  have hdim_le : Module.finrank F U ≤ Module.finrank F V := Submodule.finrank_mono hUV
  have hqM : Module.finrank F (V ⧸ U.comap V.subtype) = Module.finrank F V - Module.finrank F U := by
    have h1 := Submodule.finrank_quotient_add_finrank (U.comap V.subtype)
    have h2 := finrank_comap_subtype_eq hUV
    omega
  have hbij : ((univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
      (fun W : Submodule F (Fin k → F) => Module.finrank F W - Module.finrank F U = j)).card =
      (univ.filter (fun W' : Submodule F (V ⧸ U.comap V.subtype) => Module.finrank F W' = j)).card := by
    let U' := U.comap V.subtype
    have hU' : Module.finrank F U' = Module.finrank F U := finrank_comap_subtype_eq hUV
    apply Finset.card_bij (fun W _ => (W.comap V.subtype).map U'.mkQ)
    · intro W hW
      have ⟨hW1, hWdim⟩ := mem_filter.mp hW
      have ⟨hUW, hWV⟩ := (mem_filter.mp hW1).2
      have hU'W : U' ≤ W.comap V.subtype := Submodule.comap_mono hUW
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      have hrt := finrank_map_mkQ_add hU'W
      have hcomap2 : Module.finrank F (W.comap V.subtype) = Module.finrank F W := finrank_comap_subtype_eq hWV
      rw [hU', hcomap2] at hrt
      exact (Nat.eq_sub_of_add_eq hrt).trans hWdim
    · intro W₁ hW₁ W₂ hW₂ heq
      have ⟨hUW₁, hWV₁⟩ := (mem_filter.mp (mem_filter.mp hW₁).1).2
      have ⟨hUW₂, hWV₂⟩ := (mem_filter.mp (mem_filter.mp hW₂).1).2
      have hc1 : ((W₁.comap V.subtype).map U'.mkQ).comap U'.mkQ = W₁.comap V.subtype := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ]; exact sup_eq_left.mpr (Submodule.comap_mono hUW₁)
      have hc2 : ((W₂.comap V.subtype).map U'.mkQ).comap U'.mkQ = W₂.comap V.subtype := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ]; exact sup_eq_left.mpr (Submodule.comap_mono hUW₂)
      have hce : W₁.comap V.subtype = W₂.comap V.subtype := by rw [← hc1, ← hc2, heq]
      have hm1 : (W₁.comap V.subtype).map V.subtype = W₁ := Submodule.map_comap_eq_of_le (by simpa using hWV₁)
      have hm2 : (W₂.comap V.subtype).map V.subtype = W₂ := Submodule.map_comap_eq_of_le (by simpa using hWV₂)
      rw [← hm1, ← hm2, hce]
    · intro W' hW'
      have hW'dim : Module.finrank F W' = j := (mem_filter.mp hW').2
      let C := W'.comap U'.mkQ
      have hU'C : U' ≤ C := by
        intro x hx; rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr hx]
        exact W'.zero_mem
      refine ⟨C.map V.subtype, ?_, ?_⟩
      · rw [mem_filter, mem_filter]
        have hUC : U ≤ C.map V.subtype := by
          have h1 : U'.map V.subtype = U := Submodule.map_comap_eq_of_le (by simpa using hUV)
          rw [← h1]; exact Submodule.map_mono hU'C
        have hCV : C.map V.subtype ≤ V := Submodule.map_subtype_le V C
        have hdimC : Module.finrank F C = Module.finrank F U + j := by
          have h1 : Module.finrank F C = Module.finrank F W' + Module.finrank F U' := finrank_comap_mkQ_eq U' W'
          rw [hW'dim, hU'] at h1
          omega
        have hdimMap : Module.finrank F (C.map V.subtype) = Module.finrank F U + j := by
          rw [← hdimC]
          exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype
            (Submodule.injective_subtype V) C)).symm
        exact ⟨⟨mem_univ _, hUC, hCV⟩, by omega⟩
      · rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype V)]
        exact Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U') W'
  rw [hbij]
  exact card_subspaces_finrank_eq_qBinom hqM j

/-- Möbius orthogonality (left form): for `U ≤ V`,
`∑_{U ≤ W ≤ V} μ(U, W) = if U = V then 1 else 0`. -/
lemma sum_mobiusSub_left {k : ℕ} {U V : Submodule F (Fin k → F)} (hUV : U ≤ V) :
    ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V),
      mobiusSub (Fintype.card F : ℝ) U W = if U = V then 1 else 0 := by
  set n := Module.finrank F V - Module.finrank F U
  have hdim_le : Module.finrank F U ≤ Module.finrank F V := Submodule.finrank_mono hUV
  have hmaps : ∀ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V),
      Module.finrank F W - Module.finrank F U ∈ range (n + 1) := by
    intro W hW
    have ⟨hUW, hWV⟩ := (mem_filter.mp hW).2
    have := Submodule.finrank_mono hUW
    have := Submodule.finrank_mono hWV
    exact mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ j ∈ range (n + 1),
      ∑ W ∈ (univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
        (fun W : Submodule F (Fin k → F) => Module.finrank F W - Module.finrank F U = j),
        mobiusSub (Fintype.card F : ℝ) U W =
      (-1 : ℝ) ^ j * qBinom (Fintype.card F : ℝ) n j * (Fintype.card F : ℝ) ^ (j.choose 2) := by
    intro j _
    have hconst : ∀ W ∈ (univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
        (fun W : Submodule F (Fin k → F) => Module.finrank F W - Module.finrank F U = j),
        mobiusSub (Fintype.card F : ℝ) U W = (-1 : ℝ) ^ j * (Fintype.card F : ℝ) ^ (j.choose 2) := by
      intro W hW
      unfold mobiusSub
      rw [(mem_filter.mp hW).2]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_intermediate_subspaces hUV j]
    ring
  rw [sum_congr rfl hterm, qBinom_alt_sum]
  by_cases hEq : U = V
  · subst hEq; simp [n]
  · have hne0 : n ≠ 0 := by
      intro h0
      exact hEq (Submodule.eq_of_le_of_finrank_eq hUV (by omega))
    simp [hEq, hne0]

/-- Möbius orthogonality (right form): for `U ≤ V`,
`∑_{U ≤ W ≤ V} μ(W, V) = if U = V then 1 else 0`. -/
lemma sum_mobiusSub_right {k : ℕ} {U V : Submodule F (Fin k → F)} (hUV : U ≤ V) :
    ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V),
      mobiusSub (Fintype.card F : ℝ) W V = if U = V then 1 else 0 := by
  set n := Module.finrank F V - Module.finrank F U
  have hdim_le : Module.finrank F U ≤ Module.finrank F V := Submodule.finrank_mono hUV
  have hmaps : ∀ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V),
      Module.finrank F V - Module.finrank F W ∈ range (n + 1) := by
    intro W hW
    have ⟨hUW, _⟩ := (mem_filter.mp hW).2
    have := Submodule.finrank_mono hUW
    exact mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ r ∈ range (n + 1),
      ∑ W ∈ (univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
        (fun W : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F W = r),
        mobiusSub (Fintype.card F : ℝ) W V =
      (-1 : ℝ) ^ r * qBinom (Fintype.card F : ℝ) n r * (Fintype.card F : ℝ) ^ (r.choose 2) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hconst : ∀ W ∈ (univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
        (fun W : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F W = r),
        mobiusSub (Fintype.card F : ℝ) W V = (-1 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (r.choose 2) := by
      intro W hW
      unfold mobiusSub
      rw [(mem_filter.mp hW).2]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hset : (univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
        (fun W : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F W = r) =
        (univ.filter (fun W : Submodule F (Fin k → F) => U ≤ W ∧ W ≤ V)).filter
        (fun W : Submodule F (Fin k → F) => Module.finrank F W - Module.finrank F U = n - r) := by
      ext W
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hUW, hWV⟩, hEq⟩
        have := Submodule.finrank_mono hUW
        have := Submodule.finrank_mono hWV
        exact ⟨⟨hUW, hWV⟩, by omega⟩
      · rintro ⟨⟨hUW, hWV⟩, hEq⟩
        have := Submodule.finrank_mono hUW
        have := Submodule.finrank_mono hWV
        exact ⟨⟨hUW, hWV⟩, by omega⟩
    rw [hset, card_intermediate_subspaces hUV (n - r), qBinom_symm _ n r hrle]
    ring
  rw [sum_congr rfl hterm, qBinom_alt_sum]
  by_cases hEq : U = V
  · subst hEq; simp [n]
  · have hne0 : n ≠ 0 := by
      intro h0
      exact hEq (Submodule.eq_of_le_of_finrank_eq hUV (by omega))
    simp [hEq, hne0]

/-- Möbius inversion formula for occupation times:
`S_V = ∑_{U ≤ V} μ(U, V) / (1 - P(U))` for every proper subspace `V < ⊤`. -/
theorem occTime_eq_mobius_sum {k : ℕ} (P : ProjDist F k) {V : Submodule F (Fin k → F)} (hV : V ≠ ⊤) :
    occTime P V =
      ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
        mobiusSub (Fintype.card F : ℝ) U V / (1 - subProb P U) := by
  symm
  have hrew : ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
      mobiusSub (Fintype.card F : ℝ) U V / (1 - subProb P U) =
      ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
        ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => W ≤ U),
          mobiusSub (Fintype.card F : ℝ) U V * occTime P W := by
    apply sum_congr rfl
    intro U hU
    have hUV : U ≤ V := (mem_filter.mp hU).2
    have hUtop : U ≠ ⊤ := fun h => hV (top_unique (h ▸ hUV))
    rw [div_eq_mul_inv, ← sum_occTime_le_eq_inv P hUtop, mul_sum]
  rw [hrew]
  -- Swap sums over (U, W) with W ≤ U ≤ V
  have hswap :
      ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
        ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => W ≤ U),
          mobiusSub (Fintype.card F : ℝ) U V * occTime P W =
      ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => W ≤ V),
        occTime P W * ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => W ≤ U ∧ U ≤ V),
          mobiusSub (Fintype.card F : ℝ) U V := by
    simp_rw [Finset.sum_filter]
    have hpush : ∀ a : Submodule F (Fin k → F),
        (if a ≤ V then ∑ b, if b ≤ a then mobiusSub (Fintype.card F : ℝ) a V * occTime P b else 0 else 0) =
        ∑ b, if a ≤ V then (if b ≤ a then mobiusSub (Fintype.card F : ℝ) a V * occTime P b else 0) else 0 := by
      intro a; split_ifs <;> simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro W _
    by_cases hWV : W ≤ V
    · rw [ite_eq_left hWV, mul_sum]
      apply sum_congr rfl
      intro U _
      by_cases hUV : U ≤ V <;> by_cases hWU : W ≤ U <;> simp [hUV, hWU, mul_comm]
    · rw [ite_eq_right hWV]
      apply sum_eq_zero
      intro U _
      by_cases hUV : U ≤ V
      · have hnot : ¬ W ≤ U := fun h => hWV (h.trans hUV)
        simp [hUV, hnot]
      · simp [hUV]
  rw [hswap]
  have hV_mem : V ∈ univ.filter (fun W : Submodule F (Fin k → F) => W ≤ V) :=
    mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  rw [Finset.sum_eq_single V]
  · rw [sum_mobiusSub_right (le_refl V)]; simp
  · intro W hW hne
    rw [sum_mobiusSub_right (mem_filter.mp hW).2, ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd hV_mem hnot

/-- **Theorem 2(1) (`thm:A4-upper`, eq. (11)):**
General-`k` subspace-lattice Möbius identity for `E[τ_i(P)]`. -/
theorem thm_A4_upper_part1_mobius {k : ℕ} (P : ProjDist F k) (i : Fin k) :
    expTau P i =
      ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => stdBasisVec F i ∉ U),
        (∏ r ∈ Ico 1 (k - Module.finrank F U), (1 - (Fintype.card F : ℝ) ^ r)) /
          (1 - subProb P U) := by
  unfold expTau
  have hrew :
      ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V), occTime P V =
      ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V),
        ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
          mobiusSub (Fintype.card F : ℝ) U V / (1 - subProb P U) := by
    apply sum_congr rfl
    intro V hV
    have hVtop : V ≠ ⊤ := fun h => (mem_filter.mp hV).2 (h ▸ Submodule.mem_top)
    exact occTime_eq_mobius_sum P hVtop
  rw [hrew]
  -- Swap sums over (V, U) with U ≤ V and e_i ∉ V
  have hswap :
      ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V),
        ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
          mobiusSub (Fintype.card F : ℝ) U V / (1 - subProb P U) =
      ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => stdBasisVec F i ∉ U),
        (∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∉ V),
          mobiusSub (Fintype.card F : ℝ) U V) / (1 - subProb P U) := by
    simp_rw [Finset.sum_filter]
    have hpush : ∀ a : Submodule F (Fin k → F),
        (if stdBasisVec F i ∉ a then
          ∑ b, if b ≤ a then mobiusSub (Fintype.card F : ℝ) b a / (1 - subProb P b) else 0
        else 0) =
        ∑ b, if stdBasisVec F i ∉ a then
          (if b ≤ a then mobiusSub (Fintype.card F : ℝ) b a / (1 - subProb P b) else 0)
        else 0 := by
      intro a; split_ifs <;> simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro U _
    by_cases hUi : stdBasisVec F i ∉ U
    · rw [ite_eq_left hUi, sum_div]
      apply sum_congr rfl
      intro V _
      by_cases hVi : stdBasisVec F i ∉ V <;> by_cases hUV : U ≤ V <;> simp [hVi, hUV]
    · rw [ite_eq_right hUi]
      apply sum_eq_zero
      intro V _
      by_cases hVi : stdBasisVec F i ∉ V
      · have hnot : ¬ U ≤ V := fun h => hVi (h (not_not.mp hUi))
        simp [hVi, hnot]
      · simp [hVi]
  rw [hswap]
  apply sum_congr rfl
  intro U hU
  have hUi : stdBasisVec F i ∉ U := (mem_filter.mp hU).2
  congr 1
  -- Evaluate ∑_{V ≥ U, e_i ∉ V} μ(U, V) = - ∑_{V ≥ U ⊔ ⟨e_i⟩} μ(U, V) = ∏_{r=1}^{k - dim U - 1} (1 - q^r)
  have hUtop : U ≠ ⊤ := fun h => hUi (h ▸ Submodule.mem_top)
  have hsum_all :
      ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V),
        mobiusSub (Fintype.card F : ℝ) U V = 0 := by
    have h := sum_mobiusSub_left (U := U) (V := ⊤) le_top
    simp only [le_top, and_true, ite_eq_right hUtop] at h
    exact h
  have hsplit :
      (∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∉ V),
        mobiusSub (Fintype.card F : ℝ) U V) +
      (∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∈ V),
        mobiusSub (Fintype.card F : ℝ) U V) = 0 := by
    rw [← sum_union]
    · convert hsum_all using 2
      ext V; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [Finset.disjoint_filter]; intro V _ h1 h2; exact h1.2 h2.2
  -- Rewrite {V | U ≤ V ∧ e_i ∈ V} as {V | U ⊔ ⟨e_i⟩ ≤ V}
  set U1 : Submodule F (Fin k → F) := U ⊔ (stdBasisLine F i).1
  have hU1_set : univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∈ V) =
      univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤) := by
    ext V
    simp only [mem_filter, mem_univ, true_and, le_top, and_true, U1, sup_le_iff, stdBasisLine]
    constructor
    · rintro ⟨hUV, hiV⟩
      exact ⟨hUV, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hiV)⟩
    · rintro ⟨hUV, hspan⟩
      exact ⟨hUV, hspan (Submodule.subset_span (Set.mem_singleton _))⟩
  have hdimU1 : Module.finrank F U1 = Module.finrank F U + 1 := by
    have hnot : ¬ (stdBasisLine F i).1 ≤ U := fun h =>
      hUi (h (Submodule.subset_span (Set.mem_singleton _)))
    have hsc := sup_line_isSubspaceCover (le_top : U ≤ ⊤) (le_top : (stdBasisLine F i).1 ≤ ⊤) hnot
    exact hsc.1.2.symm
  have hdim_top : Module.finrank F (⊤ : Submodule F (Fin k → F)) = k := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hdimU_lt : Module.finrank F U < k := by
    have hle := Submodule.finrank_le U1
    rw [Module.finrank_fin_fun] at hle
    omega
  set m := k - Module.finrank F U
  have hm_pos : 1 ≤ m := by omega
  have hdim_diff : Module.finrank F (⊤ : Submodule F (Fin k → F)) - Module.finrank F U1 = m - 1 := by omega
  -- Compute ∑_{V ≥ U1} μ(U, V) by grouping by j = dim V - dim U1 ∈ range m
  have hsum_U1 :
      ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤),
        mobiusSub (Fintype.card F : ℝ) U V =
      - (∏ r ∈ Ico 1 m, (1 - (Fintype.card F : ℝ) ^ r)) := by
    have hmaps : ∀ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤),
        Module.finrank F V - Module.finrank F U1 ∈ range m := by
      intro V hV
      have hle := Submodule.finrank_le V
      rw [Module.finrank_fin_fun] at hle
      exact mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ j ∈ range m,
        ∑ V ∈ (univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤)).filter
          (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F U1 = j),
          mobiusSub (Fintype.card F : ℝ) U V =
        - ((-1 : ℝ) ^ j * qBinom (Fintype.card F : ℝ) (m - 1) j *
            (Fintype.card F : ℝ) ^ (j.choose 2) * (Fintype.card F : ℝ) ^ j) := by
      intro j _
      have hconst : ∀ V ∈ (univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤)).filter
          (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F U1 = j),
          mobiusSub (Fintype.card F : ℝ) U V =
            - ((-1 : ℝ) ^ j * (Fintype.card F : ℝ) ^ (j.choose 2) * (Fintype.card F : ℝ) ^ j) := by
        intro V hV
        have ⟨hV1, hVdim⟩ := mem_filter.mp hV
        have hU1V : U1 ≤ V := (mem_filter.mp hV1).2.1
        have hle1 := Submodule.finrank_mono hU1V
        have hsub : Module.finrank F V - Module.finrank F U = j + 1 := by omega
        unfold mobiusSub
        rw [hsub, pow_succ, Nat.choose_succ_succ, Nat.choose_one_right, add_comm, pow_add]
        ring
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul,
        card_intermediate_subspaces (le_top : U1 ≤ ⊤) j, hdim_diff]
      ring
    rw [sum_congr rfl hterm, sum_neg_distrib, qBinom_mobius_coeff, ite_eq_right (by omega : m ≠ 0)]
  rw [hU1_set, hsum_U1] at hsplit
  linarith

end MobiusAndInnovationSum

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
