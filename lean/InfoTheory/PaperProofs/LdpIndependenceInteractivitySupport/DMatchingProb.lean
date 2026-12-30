import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.GeneralDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Pseudorandom `d`-Matching Multigraphs: Probabilistic Existence (Lemma 7, Part 1)

Proves the probabilistic existence of a `d`-regular bipartite multigraph `G` on `Fin k × Fin k`
(represented as `ω : Fin d → Equiv.Perm (Fin k)`) satisfying simultaneously:
- Uniform marginals and Frobenius bound `‖D(P_G)‖_F² ≤ 4 / (k d)` (via exact second moment + Markov);
- Properties (P1), (P2a), (P2b), (P3) for BOTH `ω` and its transpose `ωᵀ = fun r => (ω r).symm`
  (via exact finite permutation counting and sampling-without-replacement union bounds).
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Core Definitions for `d`-Matching Multigraphs -/

/-- Edge multiplicity `(A_G)_{ij}` of `ω : Fin d → Perm (Fin k)` at `(i, j)`. -/
def edgeMult {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (i j : Fin k) : ℕ :=
  (Finset.univ.filter fun r : Fin d => ω r i = j).card

/-- Edge count `e_ω(A, B) = ∑_{i ∈ A} ∑_{j ∈ B} (A_G)_{ij}`. -/
def edgeCount {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (A B : Finset (Fin k)) : ℕ :=
  ∑ i ∈ A, ∑ j ∈ B, edgeMult ω i j

/-- Neighborhood `N_ω(A) = {j : ∃ i ∈ A, ∃ r, ω r i = j}`. -/
def neighborhood {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (A : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k => ∃ i ∈ A, ∃ r : Fin d, ω r i = j

/-- Transpose multigraph `ωᵀ` obtained by inverting each matching. -/
def transposeMatch {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) : Fin d → Equiv.Perm (Fin k) :=
  fun r => (ω r).symm

lemma transposeMatch_involutive {k d : ℕ} :
    Function.Involutive (@transposeMatch k d) := fun ω => by
  funext r; exact Equiv.symm_symm (ω r)

lemma edgeMult_transpose {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (i j : Fin k) :
    edgeMult (transposeMatch ω) i j = edgeMult ω j i := by
  unfold edgeMult transposeMatch
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Equiv.symm_apply_eq (ω r) |>.trans eq_comm

lemma edgeCount_transpose {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (A B : Finset (Fin k)) :
    edgeCount (transposeMatch ω) A B = edgeCount ω B A := by
  unfold edgeCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => edgeMult_transpose ω i j

lemma sum_edgeMult_col {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (i : Fin k) :
    ∑ j : Fin k, edgeMult ω i j = d := by
  unfold edgeMult
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

lemma sum_edgeMult_row {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (j : Fin k) :
    ∑ i : Fin k, edgeMult ω i j = d := by
  have h := sum_edgeMult_col (transposeMatch ω) j
  simpa only [edgeMult_transpose] using h

lemma edgeCount_eq_card_slots {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (A B : Finset (Fin k)) :
    edgeCount ω A B = (((Finset.univ : Finset (Fin d)) ×ˢ A).filter fun p => ω p.1 p.2 ∈ B).card := by
  unfold edgeCount edgeMult
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : ω r i ∈ B
  · simp [h]
  · simp [h]

lemma neighborhood_card_le {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) (A : Finset (Fin k)) :
    (neighborhood ω A).card ≤ d * A.card := by
  have hsub : neighborhood ω A ⊆ ((Finset.univ : Finset (Fin d)) ×ˢ A).image fun p => ω p.1 p.2 := by
    intro j hj
    obtain ⟨i, hi, r, hr⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨(r, i), Finset.mem_product.mpr ⟨Finset.mem_univ r, hi⟩, hr⟩
  calc (neighborhood ω A).card
      ≤ (((Finset.univ : Finset (Fin d)) ×ˢ A).image fun p => ω p.1 p.2).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin d)) ×ˢ A).card := Finset.card_image_le
    _ = d * A.card := by simp [Finset.card_product]

/-- Uniform edge distribution `P_G = (1 / (k d)) A_G` on `Fin k × Fin k`. -/
noncomputable def matchingDist {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (ω : Fin d → Equiv.Perm (Fin k)) : ProbDist (Fin k × Fin k) where
  pmf := fun x => (edgeMult ω x.1 x.2 : ℝ) / ((k : ℝ) * (d : ℝ))
  nonneg := fun _ => by positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hkd : (k : ℝ) * (d : ℝ) ≠ 0 := by positivity
    simp_rw [← Finset.sum_div]
    have h1 : ∀ i : Fin k, ∑ j : Fin k, (edgeMult ω i j : ℝ) = (d : ℝ) := fun i => by
      exact_mod_cast sum_edgeMult_col ω i
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self hkd

lemma matchingDist_fst {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (ω : Fin d → Equiv.Perm (Fin k)) (i : Fin k) :
    (matchingDist hk hd ω).fst.pmf i = 1 / (k : ℝ) := by
  show ∑ j : Fin k, (edgeMult ω i j : ℝ) / ((k : ℝ) * (d : ℝ)) = 1 / (k : ℝ)
  rw [← Finset.sum_div]
  have h1 : ∑ j : Fin k, (edgeMult ω i j : ℝ) = (d : ℝ) := by exact_mod_cast sum_edgeMult_col ω i
  rw [h1]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp [hk0, hd0]

lemma matchingDist_snd {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (ω : Fin d → Equiv.Perm (Fin k)) (j : Fin k) :
    (matchingDist hk hd ω).snd.pmf j = 1 / (k : ℝ) := by
  show ∑ i : Fin k, (edgeMult ω i j : ℝ) / ((k : ℝ) * (d : ℝ)) = 1 / (k : ℝ)
  rw [← Finset.sum_div]
  have h1 : ∑ i : Fin k, (edgeMult ω i j : ℝ) = (d : ℝ) := by exact_mod_cast sum_edgeMult_row ω j
  rw [h1]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp [hk0, hd0]

lemma frobeniusSqK_matchingDist_le {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (ω : Fin d → Equiv.Perm (Fin k)) :
    frobeniusSqK (matchingDist hk hd ω) ≤
      ((∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j : ℝ) ^ 2) / ((k : ℝ) * (d : ℝ)) ^ 2) := by
  unfold frobeniusSqK covMatrix
  have hprod (x : Fin k × Fin k) :
      ((matchingDist hk hd ω).fst.prod (matchingDist hk hd ω).snd).pmf x = 1 / ((k : ℝ) ^ 2) := by
    show (matchingDist hk hd ω).fst.pmf x.1 * (matchingDist hk hd ω).snd.pmf x.2 = 1 / (k : ℝ) ^ 2
    rw [matchingDist_fst, matchingDist_snd]; ring
  have hexp : ∑ x : Fin k × Fin k, ((matchingDist hk hd ω).pmf x - 1 / (k : ℝ) ^ 2) ^ 2 =
      (∑ x : Fin k × Fin k, ((matchingDist hk hd ω).pmf x) ^ 2) - 1 / (k : ℝ) ^ 2 := by
    have h1 : ∀ x : Fin k × Fin k,
        ((matchingDist hk hd ω).pmf x - 1 / (k : ℝ) ^ 2) ^ 2 =
          ((matchingDist hk hd ω).pmf x) ^ 2 - 2 * (1 / (k : ℝ) ^ 2) * (matchingDist hk hd ω).pmf x +
            (1 / (k : ℝ) ^ 2) ^ 2 := fun x => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (matchingDist hk hd ω).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk0]; ring
  simp_rw [hprod]
  rw [hexp]
  have hsub : (∑ x : Fin k × Fin k, ((matchingDist hk hd ω).pmf x) ^ 2) - 1 / (k : ℝ) ^ 2 ≤
      ∑ x : Fin k × Fin k, ((matchingDist hk hd ω).pmf x) ^ 2 := by
    have : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  refine hsub.trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp_rw [matchingDist, div_pow, ← Finset.sum_div]

/-! ### Exact Second Moment of `∑_{i,j} (A_G)_{ij}²` -/

lemma card_perm_fix_pt {k : ℕ} (i j : Fin k) :
    ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => π i = j).card =
      Nat.factorial (k - 1) := by
  have h1 : ∀ j' : Fin k,
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => π i = j').card =
        ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => π i = j).card := by
    intro j'
    let τ := Equiv.swap j j'
    refine Finset.card_bij (fun π _ => τ * π) ?_ ?_ ?_
    · intro π hπ
      have h := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [τ, h]
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro π' hπ'
      have h := (Finset.mem_filter.mp hπ').2
      refine ⟨τ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [τ, h]
      · simp [τ, ← mul_assoc]
  have hsum : ∑ j' : Fin k,
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => π i = j').card =
      Nat.factorial k := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [Fintype.card_perm]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hkpos : 0 < k := Fin.pos i
  have hfac : Nat.factorial k = k * Nat.factorial (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    simp [Nat.factorial_succ]
  rw [hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left hkpos hsum

lemma sum_edgeMult_sq_total {k d : ℕ} (hk : 0 < k) :
    ∑ ω : Fin d → Equiv.Perm (Fin k), ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2 =
      (Nat.factorial k) ^ d * (k * d + d * (d - 1)) := by
  -- Expand (edgeMult ω i j)^2 = ∑_{r₁, r₂ : Fin d} 1_{ω r₁ i = j ∧ ω r₂ i = j}
  have hexp (ω : Fin d → Equiv.Perm (Fin k)) :
      ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2 =
        ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ i : Fin k, if ω r₁ i = ω r₂ i then 1 else 0 := by
    have hpt (i j : Fin k) : (edgeMult ω i j) ^ 2 =
        ∑ r₁ : Fin d, ∑ r₂ : Fin d, if ω r₁ i = j ∧ ω r₂ i = j then 1 else 0 := by
      unfold edgeMult
      rw [sq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hpt]
    have hswap4 : ∑ i : Fin k, ∑ j : Fin k, ∑ r₁ : Fin d, ∑ r₂ : Fin d,
          (if ω r₁ i = j ∧ ω r₂ i = j then (1 : ℕ) else 0) =
        ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ i : Fin k, ∑ j : Fin k,
          (if ω r₁ i = j ∧ ω r₂ i = j then (1 : ℕ) else 0) := by
      trans (∑ i : Fin k, ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ j : Fin k,
          (if ω r₁ i = j ∧ ω r₂ i = j then (1 : ℕ) else 0))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    rw [hswap4]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
      Finset.sum_congr rfl fun i _ => ?_
    by_cases heq : ω r₁ i = ω r₂ i
    · simp [heq]
    · rw [if_neg heq]
      exact Finset.sum_eq_zero fun j _ => if_neg fun (h : ω r₁ i = j ∧ ω r₂ i = j) => heq (h.1.trans h.2.symm)
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hpair (r₁ r₂ : Fin d) :
      ∑ ω : Fin d → Equiv.Perm (Fin k), ∑ i : Fin k, (if ω r₁ i = ω r₂ i then 1 else 0) =
        if r₁ = r₂ then (Nat.factorial k) ^ d * k else (Nat.factorial k) ^ d := by
    by_cases hrr : r₁ = r₂
    · subst hrr
      simp [Fintype.card_perm]
    · rw [if_neg hrr, Finset.sum_comm]
      have hi_eq (i : Fin k) :
          ∑ ω : Fin d → Equiv.Perm (Fin k), (if ω r₁ i = ω r₂ i then 1 else 0) =
            (Nat.factorial k) ^ (d - 1) * Nat.factorial (k - 1) := by
        -- Split ω into (ω r₁, rest) using Equiv.piSplitAt
        let e := Equiv.piSplitAt r₁ (fun _ : Fin d => Equiv.Perm (Fin k))
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have hinner (rest : ∀ r : {r : Fin d // r ≠ r₁}, Equiv.Perm (Fin k)) :
            ∑ π : Equiv.Perm (Fin k),
                (if e.symm (π, rest) r₁ i = e.symm (π, rest) r₂ i then 1 else 0) =
              Nat.factorial (k - 1) := by
          have h1 : ∀ (π : Equiv.Perm (Fin k)), e.symm (π, rest) r₁ = π := fun π => by
            simp [e, Equiv.piSplitAt]
          have h2 : ∀ (π : Equiv.Perm (Fin k)), e.symm (π, rest) r₂ = rest ⟨r₂, Ne.symm hrr⟩ := fun π => by
            simp [e, Equiv.piSplitAt, Ne.symm hrr]
          have hrew : ∀ π : Equiv.Perm (Fin k),
              (if e.symm (π, rest) r₁ i = e.symm (π, rest) r₂ i then 1 else 0) =
                (if π i = rest ⟨r₂, Ne.symm hrr⟩ i then 1 else 0) := fun π => by
            rw [h1 π, h2 π]
          simp_rw [hrew, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          exact card_perm_fix_pt i (rest ⟨r₂, Ne.symm hrr⟩ i)
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
          Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique, smul_eq_mul]
      simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hdpos : 0 < d := Fin.pos r₁
      have hfk : k * Nat.factorial (k - 1) = Nat.factorial k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        simp [Nat.factorial_succ]
      calc k * ((Nat.factorial k) ^ (d - 1) * Nat.factorial (k - 1))
          = (Nat.factorial k) ^ (d - 1) * (k * Nat.factorial (k - 1)) := by ring
        _ = (Nat.factorial k) ^ (d - 1) * Nat.factorial k := by rw [hfk]
        _ = (Nat.factorial k) ^ d := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
            simp [pow_succ]
  -- Now sum over r₁, r₂ : Fin d
  have hswap : ∑ r₁ : Fin d, ∑ ω : Fin d → Equiv.Perm (Fin k), ∑ r₂ : Fin d,
        ∑ i : Fin k, (if ω r₁ i = ω r₂ i then 1 else 0) =
      ∑ r₁ : Fin d, ∑ r₂ : Fin d,
        if r₁ = r₂ then (Nat.factorial k) ^ d * k else (Nat.factorial k) ^ d := by
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r₂ _ => hpair r₁ r₂
  rw [hswap]
  have hrow (r₁ : Fin d) :
      ∑ r₂ : Fin d, (if r₁ = r₂ then (Nat.factorial k) ^ d * k else (Nat.factorial k) ^ d) =
        (Nat.factorial k) ^ d * k + (d - 1) * (Nat.factorial k) ^ d := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
    simp only [↓reduceIte]
    have hrest : ∑ r₂ ∈ Finset.univ.erase r₁,
        (if r₁ = r₂ then (Nat.factorial k) ^ d * k else (Nat.factorial k) ^ d) =
        (d - 1) * (Nat.factorial k) ^ d := by
      have hcongr : ∑ r₂ ∈ Finset.univ.erase r₁,
          (if r₁ = r₂ then (Nat.factorial k) ^ d * k else (Nat.factorial k) ^ d) =
          ∑ _r₂ ∈ Finset.univ.erase r₁, (Nat.factorial k) ^ d :=
        Finset.sum_congr rfl fun r₂ hr₂ => if_neg (Ne.symm (Finset.ne_of_mem_erase hr₂))
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₁),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hrest]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Markov bound on `∑ A_ω² > 4 k d`: strictly fewer than `(1/2) * (k!)^d` realizations fail
    whenever `1 ≤ d < k`. -/
lemma card_frobenius_bad_lt {k d : ℕ} (hk : 0 < k) (hd : 0 < d) (hdk : d < k) :
    (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => 4 * k * d < ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2).card : ℝ) <
      (1 / 2 : ℝ) * ((Nat.factorial k : ℝ) ^ d) := by
  let Bad := (Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
    fun ω => 4 * k * d < ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2
  have h1 : Bad.card * (4 * k * d) ≤
      ∑ ω : Fin d → Equiv.Perm (Fin k), ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2 := by
    calc Bad.card * (4 * k * d)
        = ∑ _ω ∈ Bad, (4 * k * d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ Bad, ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2 :=
          Finset.sum_le_sum fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Fin d → Equiv.Perm (Fin k), ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [sum_edgeMult_sq_total hk] at h1
  have hlt : k * d + d * (d - 1) < 2 * k * d := by
    have hdm : d - 1 < k := by omega
    have h1 : d * (d - 1) < d * k := Nat.mul_lt_mul_of_pos_left hdm hd
    linarith
  have hfac_pos : 0 < (Nat.factorial k) ^ d := pow_pos (Nat.factorial_pos k) d
  have h2 : Bad.card * (4 * k * d) < (Nat.factorial k) ^ d * (2 * k * d) :=
    lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left hlt hfac_pos)
  have hkd_pos : (0 : ℝ) < 4 * (k : ℝ) * (d : ℝ) := by positivity
  have h2R : (Bad.card : ℝ) * (4 * (k : ℝ) * (d : ℝ)) <
      ((Nat.factorial k : ℝ) ^ d) * (2 * (k : ℝ) * (d : ℝ)) := by exact_mod_cast h2
  nlinarith

/-! ### Exact Finite Permutation Counting & Sampling Without Replacement -/

/-- Helper: `k.descFactorial m * (k - m)! = k!` for `m ≤ k`. -/
private lemma descFactorial_mul_factorial_sub :
    ∀ {k m : ℕ}, m ≤ k → k.descFactorial m * Nat.factorial (k - m) = Nat.factorial k
  | k, 0, _ => by simp
  | k, m + 1, hm => by
      have ih := descFactorial_mul_factorial_sub (k := k) (m := m) (Nat.le_of_succ_le hm)
      rw [Nat.descFactorial_succ]
      have hkm : k - m = (k - (m + 1)) + 1 := by omega
      have hfac : Nat.factorial (k - m) = (k - m) * Nat.factorial (k - (m + 1)) := by
        rw [hkm, Nat.factorial_succ]
      calc (k - m) * k.descFactorial m * Nat.factorial (k - (m + 1))
          = k.descFactorial m * ((k - m) * Nat.factorial (k - (m + 1))) := by ring
        _ = k.descFactorial m * Nat.factorial (k - m) := by rw [← hfac]
        _ = Nat.factorial k := ih

/-- Elementary binomial upper bound: `n.choose l ≤ (e * n / l)^l` for `1 ≤ l`. -/
lemma choose_le_exp_div_pow (n l : ℕ) (hl : 1 ≤ l) :
    (Nat.choose n l : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have h1 : (Nat.choose n l : ℝ) * (Nat.factorial l : ℝ) ≤ (n : ℝ) ^ l := by
    have hnat : Nat.choose n l * Nat.factorial l = n.descFactorial l := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [← Nat.cast_mul, hnat]
    exact_mod_cast Nat.descFactorial_le_pow n l
  have h2 : (l : ℝ) ^ l / (Nat.factorial l : ℝ) ≤ Real.exp (l : ℝ) := by
    have hterm := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ)) (l + 1)
    have hsingle : (l : ℝ) ^ l / (Nat.factorial l : ℝ) ≤
        ∑ i ∈ Finset.range (l + 1), (l : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (l : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self l))
    exact hsingle.trans hterm
  have h3 : Real.exp (l : ℝ) = (Real.exp 1) ^ l := by
    rw [← Real.exp_nat_mul, mul_one]
  have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  have h4 : (l : ℝ) ^ l ≤ (Real.exp 1) ^ l * (Nat.factorial l : ℝ) := by
    rw [← h3]; exact (div_le_iff₀ hfac_pos).mp h2
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hl_pos l)]
  calc (Nat.choose n l : ℝ) * (l : ℝ) ^ l
      ≤ (Nat.choose n l : ℝ) * ((Real.exp 1) ^ l * (Nat.factorial l : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = (Real.exp 1) ^ l * ((Nat.choose n l : ℝ) * (Nat.factorial l : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ l * (n : ℝ) ^ l := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Ratio of descending factorials: `b.descFactorial m / k.descFactorial m ≤ (b / k)^m`. -/
lemma descFactorial_div_le_pow {b k : ℕ} (hbk : b ≤ k) (hk : 0 < k) :
    ∀ m : ℕ, (b.descFactorial m : ℝ) ≤ (k.descFactorial m : ℝ) * ((b : ℝ) / (k : ℝ)) ^ m
  | 0 => by simp
  | m + 1 => by
      simp only [Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
      by_cases hbm : b ≤ m
      · have h0 : b - m = 0 := Nat.sub_eq_zero_of_le hbm
        simp only [h0, Nat.cast_zero, zero_mul]
        positivity
      · push Not at hbm
        have hkm : m < k := lt_of_lt_of_le hbm hbk
        have hstep : ((b - m : ℕ) : ℝ) ≤ ((k - m : ℕ) : ℝ) * ((b : ℝ) / (k : ℝ)) := by
          rw [Nat.cast_sub hbm.le, Nat.cast_sub hkm.le]
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          rw [← mul_div_assoc, le_div_iff₀ hk_pos]
          have hbkR : (b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hbk
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have ih := descFactorial_div_le_pow hbk hk m
        calc ((b - m : ℕ) : ℝ) * (b.descFactorial m : ℝ)
            ≤ (((k - m : ℕ) : ℝ) * ((b : ℝ) / (k : ℝ))) *
                ((k.descFactorial m : ℝ) * ((b : ℝ) / (k : ℝ)) ^ m) :=
              mul_le_mul hstep ih (Nat.cast_nonneg _) (by positivity)
          _ = ((k - m : ℕ) : ℝ) * (k.descFactorial m : ℝ) * (((b : ℝ) / (k : ℝ)) ^ m * ((b : ℝ) / (k : ℝ))) := by
              ring

/-- Number of permutations `π : Perm (Fin k)` extending a given injection on `S ⊆ Fin k`
    is `(k - |S|)!`. -/
lemma card_perm_extending_on {k : ℕ} (S : Finset (Fin k)) (g : Fin k → Fin k)
    (hinj : Set.InjOn g S) :
    ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => ∀ i ∈ S, π i = g i).card =
      Nat.factorial (k - S.card) := by
  classical
  let T : Finset (Fin k) := S.image g
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
  let S' : Finset (Fin k) := Finset.univ \ S
  let T' : Finset (Fin k) := Finset.univ \ T
  have hS'card : S'.card = k - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hT'card : T'.card = k - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
  -- Bijection between extending perms and bijections {x // x ∈ S'} ≃ {y // y ∈ T'}
  have heq_card : Fintype.card ({x : Fin k // x ∈ S'} ≃ {y : Fin k // y ∈ T'}) =
      Nat.factorial (k - S.card) := by
    have e1 : {x : Fin k // x ∈ S'} ≃ Fin (k - S.card) :=
      Fintype.equivFinOfCardEq (by simp [hS'card])
    have e2 : {y : Fin k // y ∈ T'} ≃ Fin (k - S.card) :=
      Fintype.equivFinOfCardEq (by simp [hT'card])
    have e3 : ({x : Fin k // x ∈ S'} ≃ {y : Fin k // y ∈ T'}) ≃ Equiv.Perm (Fin (k - S.card)) :=
      { toFun := fun f => e1.symm.trans (f.trans e2)
        invFun := fun p => e1.trans (p.trans e2.symm)
        left_inv := fun f => by ext x; simp
        right_inv := fun p => by ext x; simp }
    rw [Fintype.card_congr e3, Fintype.card_perm, Fintype.card_fin]
  rw [← heq_card]
  -- Explicit bijection from filtered perms to ({x // x ∈ S'} ≃ {y // y ∈ T'})
  let eST : {x : Fin k // x ∈ S} ≃ {y : Fin k // y ∈ T} :=
    Equiv.ofBijective (fun x => ⟨g x.1, Finset.mem_image_of_mem g x.2⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val h)),
       fun y => by
         obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp y.2
         exact ⟨⟨x, hx⟩, Subtype.ext hgx⟩⟩
  refine Finset.card_bij
    (fun (π : Equiv.Perm (Fin k)) (hπ : π ∈ Finset.univ.filter fun π => ∀ i ∈ S, π i = g i) =>
      let hπ' := (Finset.mem_filter.mp hπ).2
      Equiv.ofBijective
        (fun x : {x : Fin k // x ∈ S'} =>
          ⟨π x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
            obtain ⟨s, hs, hgs⟩ := Finset.mem_image.mp hmem
            have hxs : x.1 = s := π.injective (by rw [hπ' s hs, hgs])
            exact (Finset.mem_sdiff.mp x.2).2 (hxs ▸ hs)⟩⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (π.injective (congrArg Subtype.val h)),
         fun y => by
           refine ⟨⟨π.symm y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩⟩,
             Subtype.ext (π.apply_symm_apply y.1)⟩
           have hmem : y.1 ∈ T := by
             rw [← π.apply_symm_apply y.1, hπ' _ hs]
             exact Finset.mem_image_of_mem g hs
           exact (Finset.mem_sdiff.mp y.2).2 hmem⟩)
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro π₁ hπ₁ π₂ hπ₂ heq
    have h1 := (Finset.mem_filter.mp hπ₁).2
    have h2 := (Finset.mem_filter.mp hπ₂).2
    ext x
    by_cases hx : x ∈ S
    · rw [h1 x hx, h2 x hx]
    · have hx' : x ∈ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      have hval : (π₁ x) = (π₂ x) := congrArg (fun f => (f ⟨x, hx'⟩).1) heq
      exact congrArg Fin.val hval
  · intro f _
    let toF : Fin k → Fin k := fun x =>
      if hx : x ∈ S then g x else (f ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
    have hbij : Function.Bijective toF := by
      refine (Fintype.bijective_iff_injective_and_card toF).mpr ⟨?_, rfl⟩
      intro x₁ x₂ heq
      by_cases h₁ : x₁ ∈ S <;> by_cases h₂ : x₂ ∈ S
      · simp only [toF, h₁, h₂, ↓reduceDIte] at heq
        exact hinj h₁ h₂ heq
      · simp only [toF, h₁, h₂, ↓reduceDIte] at heq
        have hmem : g x₁ ∈ T := Finset.mem_image_of_mem g h₁
        have hnot : (f ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₂⟩⟩).1 ∉ T :=
          (Finset.mem_sdiff.mp (f ⟨x₂, _⟩).2).2
        exact absurd (heq ▸ hmem) hnot
      · simp only [toF, h₁, h₂, ↓reduceDIte] at heq
        have hmem : g x₂ ∈ T := Finset.mem_image_of_mem g h₂
        have hnot : (f ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₁⟩⟩).1 ∉ T :=
          (Finset.mem_sdiff.mp (f ⟨x₁, _⟩).2).2
        exact absurd (heq.symm ▸ hmem) hnot
      · simp only [toF, h₁, h₂, ↓reduceDIte] at heq
        have hsub : f ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₁⟩⟩ =
            f ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h₂⟩⟩ := Subtype.ext heq
        exact congrArg Subtype.val (f.injective hsub)
    let π := Equiv.ofBijective toF hbij
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [π, toF, hi]⟩, ?_⟩
    ext x
    have hx : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
    simp [π, toF, hx]

/-- Number of permutations `π : Perm (Fin k)` mapping every element of `S` into `B`
    is `B.card.descFactorial S.card * (k - S.card)!`. -/
lemma card_perm_maps_into {k : ℕ} (S B : Finset (Fin k)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => ∀ i ∈ S, π i ∈ B).card =
      B.card.descFactorial S.card * Nat.factorial (k - S.card) := by
  classical
  induction S using Finset.induction_on generalizing B with
  | empty =>
    simp [Fintype.card_perm]
  | @insert a S ha ih =>
    -- Partition by the value j = π a ∈ B
    have hpart : ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
          fun π => ∀ i ∈ insert a S, π i ∈ B).card =
        ∑ j ∈ B, ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
          fun π => π a = j ∧ ∀ i ∈ S, π i ∈ B.erase j).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases haB : π a ∈ B
      · by_cases hS : ∀ i ∈ S, π i ∈ B
        · have hall : ∀ i ∈ insert a S, π i ∈ B := fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · exact haB
            · exact hS i hiS
          rw [if_pos hall]
          symm
          rw [Finset.sum_eq_single (π a)]
          · rw [if_pos ⟨rfl, fun i hi => Finset.mem_erase.mpr ⟨fun heq => ha (π.injective heq ▸ hi), hS i hi⟩⟩]
          · intro j _ hne; exact if_neg fun h => hne h.1.symm
          · intro hnot; exact absurd haB hnot
        · have hnotall : ¬ ∀ i ∈ insert a S, π i ∈ B := fun h => hS fun i hi => h i (Finset.mem_insert_of_mem hi)
          rw [if_neg hnotall]
          symm
          refine Finset.sum_eq_zero fun j _ => if_neg fun ⟨_, h⟩ => hS fun i hi => (Finset.mem_erase.mp (h i hi)).2
      · have hnotall : ¬ ∀ i ∈ insert a S, π i ∈ B := fun h => haB (h a (Finset.mem_insert_self a S))
        rw [if_neg hnotall]
        symm
        refine Finset.sum_eq_zero fun j hj => if_neg fun ⟨heq, _⟩ => haB (heq ▸ hj)
    rw [hpart]
    -- For each j ∈ B, count perms with π a = j and π '' S ⊆ B.erase j
    -- Notice: summing over all j' ∈ Fin k is NOT needed; instead relate to (B.erase j) by conjugating?
    -- Actually, even simpler: count injections S ↪ B directly via card_perm_extending_on!
    -- Wait: let's just prove the fiber count for each j ∈ B is (B.card - 1).descFactorial S.card * (k - (S.card + 1))!
    -- Wait: for fixed j, π a = j means we can just count by induction on S!
    -- Wait: if we multiply by k? No, let's check: for fixed j ∈ B, the number of perms with
    -- π a = j and ∀ i ∈ S, π i ∈ B.erase j is the SAME for all j ∈ B!
    -- Even better: directly count pairs (g : S → Fin k injective with range ⊆ B) and multiply by (k - |S|)!
    have hstep (j : Fin k) (hj : j ∈ B) :
        ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
          fun π => π a = j ∧ ∀ i ∈ S, π i ∈ B.erase j).card =
        (B.erase j).card.descFactorial S.card * Nat.factorial (k - (S.card + 1)) := by
      -- Map π ↦ (π on Fin k \ {a} with values in Fin k \ {j}) — or just reuse card_perm_extending_on!
      -- Wait: if we define `f` on `insert a S`, each `g : Fin k → Fin k` with `g a = j`, `InjOn g (insert a S)`,
      -- `∀ i ∈ S, g i ∈ B.erase j` has `(k - (S.card + 1))!` extensions.
      -- Let's prove this via a tiny bijection with `Perm (Fin (k - 1))`? No, even cleaner:
      -- Use a Finset.card_biUnion over all injections `S ↪ B.erase j`!
      let Injs := Finset.univ.filter fun f : {x // x ∈ S} → {y // y ∈ B.erase j} => Function.Injective f
      have hcard_injs : Injs.card = (B.erase j).card.descFactorial S.card := by
        -- Standard Fintype.card_embedding_eq!
        have heq : Injs.card = Fintype.card ({x // x ∈ S} ↪ {y // y ∈ B.erase j}) := by
          refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun f₁ _ f₂ _ h => congrArg DFunLike.coe h)
            (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext x; rfl⟩)
        rw [heq, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
      -- Partition the filtered perms by their restriction to S
      have hfib : ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
            fun π => π a = j ∧ ∀ i ∈ S, π i ∈ B.erase j).card =
          ∑ f ∈ Injs, ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
            fun π => π a = j ∧ ∀ x : {x // x ∈ S}, π x.1 = (f x).1).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases h : π a = j ∧ ∀ i ∈ S, π i ∈ B.erase j
        · rw [if_pos h]
          let f₀ : {x // x ∈ S} → {y // y ∈ B.erase j} := fun x => ⟨π x.1, h.2 x.1 x.2⟩
          have hf₀ : f₀ ∈ Injs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x₁ x₂ heq => Subtype.ext (π.injective (congrArg Subtype.val heq))⟩
          symm
          rw [Finset.sum_eq_single f₀]
          · rw [if_pos ⟨h.1, fun _ => rfl⟩]
          · intro f _ hne
            exact if_neg fun ⟨_, hfeq⟩ => hne (funext fun x => Subtype.ext (hfeq x).symm)
          · intro hnot; exact absurd hf₀ hnot
        · rw [if_neg h]
          symm
          refine Finset.sum_eq_zero fun f _ => if_neg fun ⟨h1, h2⟩ => h ⟨h1, fun i hi => by
            rw [h2 ⟨i, hi⟩]; exact (f ⟨i, hi⟩).2⟩
      rw [hfib]
      have hterm (f : {x // x ∈ S} → {y // y ∈ B.erase j}) (hf : f ∈ Injs) :
          ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
            fun π => π a = j ∧ ∀ x : {x // x ∈ S}, π x.1 = (f x).1).card =
          Nat.factorial (k - (S.card + 1)) := by
        let g : Fin k → Fin k := fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else j
        have hinj : Set.InjOn g (insert a S : Finset (Fin k)) := by
          intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' : x₁ ∈ insert a S := hx₁
          have hx₂' : x₂ ∈ insert a S := hx₂
          rcases Finset.mem_insert.mp hx₁' with rfl | h₁ <;>
            rcases Finset.mem_insert.mp hx₂' with rfl | h₂
          · rfl
          · simp only [g, ha, h₂, ↓reduceDIte] at heq
            exact absurd heq.symm (Finset.ne_of_mem_erase (f ⟨x₂, h₂⟩).2)
          · simp only [g, ha, h₁, ↓reduceDIte] at heq
            exact absurd heq (Finset.ne_of_mem_erase (f ⟨x₁, h₁⟩).2)
          · simp only [g, h₁, h₂, ↓reduceDIte] at heq
            have hinjf := (Finset.mem_filter.mp hf).2
            exact congrArg Subtype.val (hinjf (Subtype.ext heq))
        have heq_set : (Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
              π a = j ∧ ∀ x : {x // x ∈ S}, π x.1 = (f x).1) =
            (Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ i ∈ insert a S, π i = g i) := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨ha', hS'⟩ i hi
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · simp [g, ha, ha']
            · simp [g, hiS, hS' ⟨i, hiS⟩]
          · intro hall
            refine ⟨by simpa [g, ha] using hall a (Finset.mem_insert_self a S), fun x => ?_⟩
            simpa [g, x.2] using hall x.1 (Finset.mem_insert_of_mem x.2)
        rw [heq_set, card_perm_extending_on (insert a S) g hinj, Finset.card_insert_of_notMem ha]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard_injs]
    rw [Finset.sum_congr rfl hstep]
    have hcard_er (j : Fin k) (hj : j ∈ B) : (B.erase j).card = B.card - 1 :=
      Finset.card_erase_of_mem hj
    rw [Finset.sum_congr rfl fun j hj => by rw [hcard_er j hj], Finset.sum_const, smul_eq_mul,
      Finset.card_insert_of_notMem ha]
    have hdesc : B.card * (B.card - 1).descFactorial S.card = B.card.descFactorial (S.card + 1) := by
      cases hBc : B.card with
      | zero => simp [Nat.descFactorial_succ]
      | succ n =>
        rw [Nat.succ_sub_one, ← Nat.succ_descFactorial_succ]
    calc B.card * ((B.card - 1).descFactorial S.card * Nat.factorial (k - (S.card + 1)))
        = (B.card * (B.card - 1).descFactorial S.card) * Nat.factorial (k - (S.card + 1)) := by ring
      _ = B.card.descFactorial (S.card + 1) * Nat.factorial (k - (S.card + 1)) := by rw [hdesc]

/-- Sampling-without-replacement bound for `e_ω(A, B) ≥ l`. -/
lemma card_omega_edgeCount_ge {k d : ℕ} (hk : 0 < k) (A B : Finset (Fin k)) (l : ℕ) (hl : 1 ≤ l) :
    (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => l ≤ edgeCount ω A B).card : ℝ) ≤
      ((Nat.factorial k : ℝ) ^ d) *
        ((Real.exp 1 * (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) / ((k : ℝ) * (l : ℝ))) ^ l := by
  classical
  let Slots : Finset (Fin d × Fin k) := (Finset.univ : Finset (Fin d)) ×ˢ A
  -- Union bound over all l-element subsets T of Slots
  have hsub : ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => l ≤ edgeCount ω A B) ⊆
      (Slots.powersetCard l).biUnion fun T =>
        Finset.univ.filter fun ω : Fin d → Equiv.Perm (Fin k) => ∀ p ∈ T, ω p.1 p.2 ∈ B := by
    intro ω hω
    have hge : l ≤ (Slots.filter fun p => ω p.1 p.2 ∈ B).card := by
      rw [← edgeCount_eq_card_slots]; exact (Finset.mem_filter.mp hω).2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => (Finset.mem_filter.mp (hTsub hp)).2⟩⟩
  -- For each fixed T of size l, count ω with ∀ p ∈ T, ω p.1 p.2 ∈ B
  have hfixed (T : Finset (Fin d × Fin k)) (hT : T ∈ Slots.powersetCard l) :
      (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
          fun ω => ∀ p ∈ T, ω p.1 p.2 ∈ B).card : ℝ) ≤
        ((Nat.factorial k : ℝ) ^ d) * ((B.card : ℝ) / (k : ℝ)) ^ l := by
    let Tr (r : Fin d) : Finset (Fin k) := (T.filter fun p => p.1 = r).image Prod.snd
    have hsum_card : ∑ r : Fin d, (Tr r).card = l := by
      have hdisj : ∀ r : Fin d, (Tr r).card = (T.filter fun p => p.1 = r).card := fun r =>
        Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq =>
          Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      simp_rw [hdisj]
      rw [← Finset.card_biUnion]
      · have hun : (Finset.univ : Finset (Fin d)).biUnion (fun r => T.filter fun p => p.1 = r) = T := by
          ext p; simp
        rw [hun, (Finset.mem_powersetCard.mp hT).2]
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    have hprod_card : ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
          fun ω => ∀ p ∈ T, ω p.1 p.2 ∈ B).card =
        ∏ r : Fin d, ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
          fun π => ∀ i ∈ Tr r, π i ∈ B).card := by
      rw [← Fintype.card_piFinset]
      congr 1; ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h r i hi
        obtain ⟨⟨r', i'⟩, hp, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hpT, rfl⟩ := Finset.mem_filter.mp hp
        exact h (r', i') hpT
      · intro h ⟨r, i⟩ hpT
        exact h r i (Finset.mem_image.mpr ⟨(r, i), Finset.mem_filter.mpr ⟨hpT, rfl⟩, rfl⟩)
    rw [hprod_card, Nat.cast_prod]
    have hfac_r (r : Fin d) :
        (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => ∀ i ∈ Tr r, π i ∈ B).card : ℝ) ≤
          (Nat.factorial k : ℝ) * ((B.card : ℝ) / (k : ℝ)) ^ (Tr r).card := by
      rw [card_perm_maps_into, Nat.cast_mul]
      have hdesc := descFactorial_div_le_pow (Finset.card_le_univ B |>.trans_eq (Fintype.card_fin k)) hk (Tr r).card
      have htr_le : (Tr r).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hfk : (k.descFactorial (Tr r).card : ℝ) * (Nat.factorial (k - (Tr r).card) : ℝ) =
          (Nat.factorial k : ℝ) := by
        exact_mod_cast descFactorial_mul_factorial_sub htr_le
      calc (B.card.descFactorial (Tr r).card : ℝ) * (Nat.factorial (k - (Tr r).card) : ℝ)
          ≤ ((k.descFactorial (Tr r).card : ℝ) * ((B.card : ℝ) / (k : ℝ)) ^ (Tr r).card) *
              (Nat.factorial (k - (Tr r).card) : ℝ) :=
            mul_le_mul_of_nonneg_right hdesc (Nat.cast_nonneg _)
        _ = ((k.descFactorial (Tr r).card : ℝ) * (Nat.factorial (k - (Tr r).card) : ℝ)) *
              ((B.card : ℝ) / (k : ℝ)) ^ (Tr r).card := by ring
        _ = (Nat.factorial k : ℝ) * ((B.card : ℝ) / (k : ℝ)) ^ (Tr r).card := by rw [hfk]
    calc ∏ r : Fin d, (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
            fun π => ∀ i ∈ Tr r, π i ∈ B).card : ℝ)
        ≤ ∏ r : Fin d, ((Nat.factorial k : ℝ) * ((B.card : ℝ) / (k : ℝ)) ^ (Tr r).card) := by
          gcongr with r _; exact hfac_r r
      _ = ((Nat.factorial k : ℝ) ^ d) * ((B.card : ℝ) / (k : ℝ)) ^ (∑ r : Fin d, (Tr r).card) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum]
      _ = ((Nat.factorial k : ℝ) ^ d) * ((B.card : ℝ) / (k : ℝ)) ^ l := by rw [hsum_card]
  have hcard_le : (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => l ≤ edgeCount ω A B).card : ℝ) ≤
      ((Slots.powersetCard l).card : ℝ) * (((Nat.factorial k : ℝ) ^ d) * ((B.card : ℝ) / (k : ℝ)) ^ l) := by
    have h1 : ((Finset.univ.filter fun ω : Fin d → Equiv.Perm (Fin k) => l ≤ edgeCount ω A B).card : ℝ) ≤
        ∑ T ∈ Slots.powersetCard l,
          (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
            fun ω => ∀ p ∈ T, ω p.1 p.2 ∈ B).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc _ ≤ ∑ _T ∈ Slots.powersetCard l,
            (((Nat.factorial k : ℝ) ^ d) * ((B.card : ℝ) / (k : ℝ)) ^ l) :=
          h1.trans (Finset.sum_le_sum hfixed)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hslots_card : Slots.card = d * A.card := by simp [Slots, Finset.card_product]
  have hch : ((Slots.powersetCard l).card : ℝ) ≤
      (Real.exp 1 * ((d : ℝ) * (A.card : ℝ)) / (l : ℝ)) ^ l := by
    rw [Finset.card_powersetCard, hslots_card]
    simpa [Nat.cast_mul] using choose_le_exp_div_pow (d * A.card) l hl
  calc (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
          fun ω => l ≤ edgeCount ω A B).card : ℝ)
      ≤ ((Slots.powersetCard l).card : ℝ) *
          (((Nat.factorial k : ℝ) ^ d) * ((B.card : ℝ) / (k : ℝ)) ^ l) := hcard_le
    _ ≤ (Real.exp 1 * ((d : ℝ) * (A.card : ℝ)) / (l : ℝ)) ^ l *
          (((Nat.factorial k : ℝ) ^ d) * ((B.card : ℝ) / (k : ℝ)) ^ l) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = ((Nat.factorial k : ℝ) ^ d) *
          ((Real.exp 1 * (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) / ((k : ℝ) * (l : ℝ))) ^ l := by
        rw [← mul_assoc, mul_comm ((Real.exp 1 * ((d : ℝ) * (A.card : ℝ)) / (l : ℝ)) ^ l),
          mul_assoc, ← mul_pow]
        congr 2; ring

/-! ### Collision Bound (P2a) and Disjoint-Neighborhood Bound (P2b) -/

/-- Number of `ω` extending a fixed restriction `f : Fin d → (Fin a ↪ Fin k)` on `A` (enumerated
    by `eA : Fin a ≃ A`) is `((k - a)!)^d`. -/
lemma card_omega_extending_restr {k d a : ℕ} (A : Finset (Fin k)) (eA : Fin a ≃ A)
    (f : Fin d → (Fin a ↪ Fin k)) :
    ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => ∀ r : Fin d, ∀ j : Fin a, ω r (eA j).1 = f r j).card =
      (Nat.factorial (k - a)) ^ d := by
  classical
  have hAcard : A.card = a := by
    have := Fintype.card_congr eA
    simpa using this.symm
  have hprod : ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => ∀ r : Fin d, ∀ j : Fin a, ω r (eA j).1 = f r j).card =
      ∏ r : Fin d, ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
        fun π => ∀ j : Fin a, π (eA j).1 = f r j).card := by
    rw [← Fintype.card_piFinset]
    congr 1; ext ω; simp [Fintype.mem_piFinset]
  rw [hprod]
  have hterm (r : Fin d) :
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π => ∀ j : Fin a, π (eA j).1 = f r j).card =
        Nat.factorial (k - a) := by
    let g : Fin k → Fin k := fun i => if hi : i ∈ A then f r (eA.symm ⟨i, hi⟩) else i
    have hinj : Set.InjOn g A := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ ∈ A := hx₁
      have h2 : x₂ ∈ A := hx₂
      simp only [g, h1, h2, ↓reduceDIte] at heq
      have := eA.symm.injective ((f r).injective heq)
      exact congrArg Subtype.val this
    have heq_set : (Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ j : Fin a, π (eA j).1 = f r j) =
        (Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ i ∈ A, π i = g i) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        simp only [g, hi, ↓reduceDIte]
        have := h (eA.symm ⟨i, hi⟩)
        simpa using this
      · intro h j
        have := h (eA j).1 (eA j).2
        simpa [g, (eA j).2] using this
    rw [heq_set, card_perm_extending_on A g hinj, hAcard]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Sequential collision count for `f : Fin d → (Fin a ↪ Fin k)`:
    exposing slots `(r, j)` in lexicographic order `t = r * a + j < d * a`,
    the number of slots whose image already appeared in an earlier slot is
    `d * a - |(Finset.univ : Finset (Fin d × Fin a)).image (fun p => f p.1 p.2)|`. -/
lemma card_collision_slots_eq {k d a : ℕ} (ha : 0 < a) (f : Fin d → (Fin a ↪ Fin k)) :
    let val : Fin (d * a) → Fin k := fun t =>
      f ⟨t.1 / a, Nat.div_lt_of_lt_mul (by linarith [t.2])⟩ ⟨t.1 % a, Nat.mod_lt t.1 ha⟩
    ((Finset.univ : Finset (Fin (d * a))).filter
        fun t => ∃ s : Fin (d * a), s.1 < t.1 ∧ val s = val t).card =
      d * a - ((Finset.univ : Finset (Fin (d * a))).image val).card := by
  classical
  intro val
  -- Complement: first-occurrence slots are in bijection with image(val)!
  let First := (Finset.univ : Finset (Fin (d * a))).filter
    fun t => ¬ ∃ s : Fin (d * a), s.1 < t.1 ∧ val s = val t
  let Coll := (Finset.univ : Finset (Fin (d * a))).filter
    fun t => ∃ s : Fin (d * a), s.1 < t.1 ∧ val s = val t
  have hsum : First.card + Coll.card = d * a := by
    have hdisj : Disjoint First Coll :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : First ∪ Coll = Finset.univ := by
      ext t; simp only [First, Coll, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hfirst_eq : First.card = ((Finset.univ : Finset (Fin (d * a))).image val).card := by
    refine Finset.card_bij (fun t _ => val t)
      (fun t _ => Finset.mem_image_of_mem val (Finset.mem_univ t))
      ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact h2 ⟨t₁, hlt, heq⟩
      · exact h1 ⟨t₂, hgt, heq.symm⟩
    · intro y hy
      have hne : (Finset.univ.filter fun t : Fin (d * a) => val t = y).Nonempty := by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
      let t₀ := (Finset.univ.filter fun t : Fin (d * a) => val t = y).min' hne
      have ht₀_mem := Finset.min'_mem _ hne
      have ht₀_val : val t₀ = y := (Finset.mem_filter.mp ht₀_mem).2
      refine ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ht₀_val⟩
      rintro ⟨s, hlt, hseq⟩
      have hs_mem : s ∈ Finset.univ.filter fun t : Fin (d * a) => val t = y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hseq.trans ht₀_val⟩
      have hle : t₀ ≤ s := Finset.min'_le _ s hs_mem
      exact absurd hlt (not_lt.mpr hle)
  dsimp only [Coll] at hsum
  omega

/-- Counting prefixes of length `m ≤ d * a` that are injective within each block of size `a`
    and collide at every `t ∈ T` with `t < m`. -/
lemma card_prefix_collisions_le {k d a : ℕ} (ha : 0 < a) (hak : a < k)
    (T : Finset (Fin (d * a))) :
    ∀ (m : ℕ) (hm : m ≤ d * a),
      (((Finset.univ : Finset (Fin m → Fin k)).filter fun v =>
          (∀ (s t : Fin m), s.1 / a = t.1 / a → v s = v t → s = t) ∧
          (∀ t : Fin m, ⟨t.1, lt_of_lt_of_le t.2 hm⟩ ∈ T →
            ∃ s : Fin m, s.1 < t.1 ∧ v s = v t)).card : ℝ) ≤
        (∏ t : Fin m, ((k - t.1 % a : ℕ) : ℝ)) *
          (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ ((T.filter fun t => t.1 < m).card)
  | 0, _ => by simp
  | m + 1, hm => by
      classical
      have hm' : m ≤ d * a := Nat.le_of_succ_le hm
      let GoodPrev := (Finset.univ : Finset (Fin m → Fin k)).filter fun v =>
        (∀ (s t : Fin m), s.1 / a = t.1 / a → v s = v t → s = t) ∧
        (∀ t : Fin m, ⟨t.1, lt_of_lt_of_le t.2 hm'⟩ ∈ T →
          ∃ s : Fin m, s.1 < t.1 ∧ v s = v t)
      let GoodCurr := (Finset.univ : Finset (Fin (m + 1) → Fin k)).filter fun v =>
        (∀ (s t : Fin (m + 1)), s.1 / a = t.1 / a → v s = v t → s = t) ∧
        (∀ t : Fin (m + 1), ⟨t.1, lt_of_lt_of_le t.2 hm⟩ ∈ T →
          ∃ s : Fin (m + 1), s.1 < t.1 ∧ v s = v t)
      -- Split Fin (m + 1) → Fin k into (Fin m → Fin k) × Fin k
      let trunc (v : Fin (m + 1) → Fin k) : Fin m → Fin k := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let lastV (v : Fin (m + 1) → Fin k) : Fin k := v ⟨m, Nat.lt_succ_self m⟩
      -- For each v ∈ GoodPrev, count valid extensions y : Fin k
      let Ext (v : Fin m → Fin k) : Finset (Fin k) :=
        Finset.univ.filter fun y =>
          (∀ s : Fin m, s.1 / a = m / a → v s ≠ y) ∧
          (⟨m, hm⟩ ∈ T → ∃ s : Fin m, v s = y)
      have hcard_eq : GoodCurr.card = ∑ v ∈ GoodPrev, (Ext v).card := by
        -- Fiber sum over trunc
        have hfib : GoodCurr.card = ∑ v ∈ GoodPrev, (GoodCurr.filter fun w => trunc w = v).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext w
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hw
              refine ⟨trunc w, ?_, hw, rfl⟩
              have hw' := (Finset.mem_filter.mp hw).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · intro s t hdiv heq
                have := hw'.1 ⟨s.1, Nat.lt_succ_of_lt s.2⟩ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ hdiv heq
                exact Fin.ext (Fin.mk.inj this)
              · intro t ht
                obtain ⟨s, hlt, hseq⟩ := hw'.2 ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ht
                exact ⟨⟨s.1, lt_trans hlt t.2⟩, hlt, hseq⟩
            · rintro ⟨_, _, hw, _⟩; exact hw
          · intro v₁ _ v₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro w hw₁ hw₂
            exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
        rw [hfib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv' := (Finset.mem_filter.mp hv).2
        refine Finset.card_bij (fun w _ => lastV w) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwC, rfl⟩ := Finset.mem_filter.mp hw
          have hw' := (Finset.mem_filter.mp hwC).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro s hdiv heq
            have := hw'.1 ⟨s.1, Nat.lt_succ_of_lt s.2⟩ ⟨m, Nat.lt_succ_self m⟩ hdiv heq
            have hsm : s.1 = m := Fin.mk.inj this
            omega
          · intro hmT
            obtain ⟨s, hlt, hseq⟩ := hw'.2 ⟨m, Nat.lt_succ_self m⟩ hmT
            exact ⟨⟨s.1, hlt⟩, hseq⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have ht1 := (Finset.mem_filter.mp hw₁).2
          have ht2 := (Finset.mem_filter.mp hw₂).2
          funext i
          by_cases hi : i.1 < m
          · have h1 := congrFun ht1 ⟨i.1, hi⟩
            have h2 := congrFun ht2 ⟨i.1, hi⟩
            exact h1.trans h2.symm
          · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := by
              apply Fin.ext; simp only [Fin.val_mk]; have := i.2; omega
            subst hieq; exact heq
        · intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          let w : Fin (m + 1) → Fin k := fun i => if h : i.1 < m then v ⟨i.1, h⟩ else y
          have htw : trunc w = v := by funext i; simp [trunc, w, i.2]
          have hlw : lastV w = y := by simp [lastV, w]
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, htw⟩, hlw⟩
          · intro s t hdiv heq
            by_cases hs : s.1 < m <;> by_cases ht : t.1 < m
            · simp only [w, hs, ht, ↓reduceDIte] at heq
              have := hv'.1 ⟨s.1, hs⟩ ⟨t.1, ht⟩ hdiv heq
              exact Fin.ext (Fin.mk.inj this)
            · have htm : t.1 = m := by have := t.2; omega
              simp only [w, hs, ht, ↓reduceDIte] at heq
              have hdiv' : s.1 / a = m / a := by rw [hdiv, htm]
              exact absurd heq (hy'.1 ⟨s.1, hs⟩ hdiv')
            · have hsm : s.1 = m := by have := s.2; omega
              simp only [w, hs, ht, ↓reduceDIte] at heq
              have hdiv' : t.1 / a = m / a := by rw [← hdiv, hsm]
              exact absurd heq.symm (hy'.1 ⟨t.1, ht⟩ hdiv')
            · apply Fin.ext; have := s.2; have := t.2; omega
          · intro t ht
            by_cases htm : t.1 < m
            · obtain ⟨s, hlt, hseq⟩ := hv'.2 ⟨t.1, htm⟩ ht
              refine ⟨⟨s.1, Nat.lt_succ_of_lt s.2⟩, hlt, ?_⟩
              simp [w, s.2, htm, hseq]
            · have hteq : t.1 = m := by have := t.2; omega
              have hmT : ⟨m, hm⟩ ∈ T := by
                convert ht using 1; exact Fin.ext hteq.symm
              obtain ⟨s, hseq⟩ := hy'.2 hmT
              have hslt : s.1 < t.1 := by have := s.2; omega
              refine ⟨⟨s.1, Nat.lt_succ_of_lt s.2⟩, hslt, ?_⟩
              simp [w, s.2, htm, hseq]
      -- Bound (Ext v).card for every v ∈ GoodPrev
      have hExt_bd (v : Fin m → Fin k) (hv : v ∈ GoodPrev) :
          ((Ext v).card : ℝ) ≤
            ((k - m % a : ℕ) : ℝ) *
              (if ⟨m, hm⟩ ∈ T then (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) else 1) := by
        have hv' := (Finset.mem_filter.mp hv).2
        by_cases hmT : ⟨m, hm⟩ ∈ T
        · rw [if_pos hmT]
          have hsub : Ext v ⊆ (Finset.univ : Finset (Fin m)).image v := by
            intro y hy
            obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hy).2.2 hmT
            exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
          have hle_m : (Ext v).card ≤ m :=
            (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
          have hle_da : ((Ext v).card : ℝ) ≤ ((d * a : ℕ) : ℝ) := by
            exact_mod_cast hle_m.trans hm'
          have hka_pos : (0 : ℝ) < ((k - a : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_pos_of_lt hak
          have hmod_le : k - a ≤ k - m % a := by
            have := Nat.mod_lt m ha; omega
          have hfrac : (1 : ℝ) ≤ ((k - m % a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ) := by
            rw [one_le_div hka_pos]; exact_mod_cast hmod_le
          calc ((Ext v).card : ℝ)
              ≤ ((d * a : ℕ) : ℝ) * 1 := by linarith
            _ ≤ ((d * a : ℕ) : ℝ) * (((k - m % a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
            _ = ((k - m % a : ℕ) : ℝ) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) := by ring
        · rw [if_neg hmT, mul_one]
          -- Values already used in block m / a: there are exactly m % a of them, all distinct!
          let Used := ((Finset.univ : Finset (Fin m)).filter fun s => s.1 / a = m / a).image v
          have hUsed_card : Used.card = m % a := by
            have hinj : Set.InjOn v ((Finset.univ : Finset (Fin m)).filter fun s => s.1 / a = m / a) := by
              intro s₁ hs₁ s₂ hs₂ heq
              exact hv'.1 s₁ s₂ ((Finset.mem_filter.mp hs₁).2.trans (Finset.mem_filter.mp hs₂).2.symm) heq
            rw [Finset.card_image_of_injOn hinj]
            -- Bijection between {s : Fin m | s / a = m / a} and Fin (m % a)
            have hbij : ((Finset.univ : Finset (Fin m)).filter fun s => s.1 / a = m / a).card =
                (Finset.univ : Finset (Fin (m % a))).card := by
              refine Finset.card_bij (fun s hs => ⟨s.1 % a, by
                have hdiv := (Finset.mem_filter.mp hs).2
                have h1 := Nat.div_add_mod s.1 a
                have h2 := Nat.div_add_mod m a
                have hdiv' : a * (s.1 / a) = a * (m / a) := congrArg (a * ·) hdiv
                have hs2 := s.2
                omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro s₁ hs₁ s₂ hs₂ heq
                have hd1 := (Finset.mem_filter.mp hs₁).2
                have hd2 := (Finset.mem_filter.mp hs₂).2
                have hmod : s₁.1 % a = s₂.1 % a := Fin.mk.inj heq
                have h1 := Nat.div_add_mod s₁.1 a
                have h2 := Nat.div_add_mod s₂.1 a
                have hdiv' : a * (s₁.1 / a) = a * (s₂.1 / a) := congrArg (a * ·) (hd1.trans hd2.symm)
                exact Fin.ext (by omega)
              · intro r _
                have hlt : a * (m / a) + r.1 < m := by
                  have := Nat.div_add_mod m a; have := r.2; omega
                refine ⟨⟨a * (m / a) + r.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · rw [Nat.mul_add_div ha, Nat.div_eq_of_lt (lt_trans r.2 (Nat.mod_lt m ha)), add_zero]
                · apply Fin.ext; simp only [Fin.val_mk]
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans r.2 (Nat.mod_lt m ha))]
            simpa using hbij
          have hsub : Ext v ⊆ Finset.univ \ Used := by
            intro y hy
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_filter.mp hy).2.1 s (Finset.mem_filter.mp hs).2 rfl
          have hle : (Ext v).card ≤ k - m % a := by
            calc (Ext v).card ≤ (Finset.univ \ Used).card := Finset.card_le_card hsub
              _ = k - Used.card := by
                  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
              _ = k - m % a := by rw [hUsed_card]
          exact_mod_cast hle
      -- Combine with IH
      have ih := card_prefix_collisions_le ha hak T m hm'
      have hfilter_succ : (T.filter fun t => t.1 < m + 1).card =
          (T.filter fun t => t.1 < m).card + (if ⟨m, hm⟩ ∈ T then 1 else 0) := by
        by_cases hmT : ⟨m, hm⟩ ∈ T
        · rw [if_pos hmT]
          have heq : T.filter (fun t => t.1 < m + 1) = insert ⟨m, hm⟩ (T.filter fun t => t.1 < m) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨htT, hlt⟩
              by_cases he : t.1 = m
              · exact Or.inl (Fin.ext he)
              · exact Or.inr ⟨htT, by omega⟩
            · rintro (rfl | ⟨htT, hlt⟩)
              · exact ⟨hmT, Nat.lt_succ_self m⟩
              · exact ⟨htT, Nat.lt_succ_of_lt hlt⟩
          rw [heq, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg hmT, add_zero]
          congr 1; ext t; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨htT, hlt⟩
            refine ⟨htT, ?_⟩
            by_contra hge
            have : t = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
            exact hmT (this ▸ htT)
          · rintro ⟨htT, hlt⟩; exact ⟨htT, Nat.lt_succ_of_lt hlt⟩
      rw [hfilter_succ, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc (GoodCurr.card : ℝ)
          = ∑ v ∈ GoodPrev, ((Ext v).card : ℝ) := by rw [hcard_eq, Nat.cast_sum]
        _ ≤ ∑ _v ∈ GoodPrev, (((k - m % a : ℕ) : ℝ) *
              (if ⟨m, hm⟩ ∈ T then (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) else 1)) :=
            Finset.sum_le_sum hExt_bd
        _ = (GoodPrev.card : ℝ) * (((k - m % a : ℕ) : ℝ) *
              (if ⟨m, hm⟩ ∈ T then (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) else 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((∏ t : Fin m, ((k - t.1 % a : ℕ) : ℝ)) *
              (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ (T.filter fun t => t.1 < m).card) *
              (((k - m % a : ℕ) : ℝ) *
                (if ⟨m, hm⟩ ∈ T then (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) else 1)) :=
            mul_le_mul_of_nonneg_right ih (by split_ifs <;> positivity)
        _ = (∏ t : Fin m, ((k - t.1 % a : ℕ) : ℝ)) * ((k - m % a : ℕ) : ℝ) *
              (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^
                ((T.filter fun t => t.1 < m).card + if ⟨m, hm⟩ ∈ T then 1 else 0) := by
            split_ifs <;> simp [pow_succ] <;> ring

/-- **Collision tail bound (P2a)**: for `1 ≤ |A| < k` and `l ≥ 1`,
    `#{ω | d |A| - |N_ω(A)| ≥ l} ≤ (k!)^d * (e (d |A|)² / ((k - |A|) l))^l`. -/
lemma card_omega_collisions_ge {k d : ℕ} (A : Finset (Fin k)) (hAne : A.Nonempty)
    (hAk : A.card < k) (l : ℕ) (hl : 1 ≤ l) :
    (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => l ≤ d * A.card - (neighborhood ω A).card).card : ℝ) ≤
      ((Nat.factorial k : ℝ) ^ d) *
        ((Real.exp 1 * ((d * A.card : ℕ) : ℝ) ^ 2) / (((k - A.card : ℕ) : ℝ) * (l : ℝ))) ^ l := by
  classical
  set a := A.card
  have ha : 0 < a := Finset.card_pos.mpr hAne
  let eA : Fin a ≃ A := (Fintype.equivFinOfCardEq (by simp [a])).symm
  -- Partition ω by restriction f : Fin d → (Fin a ↪ Fin k)
  let restr (ω : Fin d → Equiv.Perm (Fin k)) : Fin d → (Fin a ↪ Fin k) :=
    fun r => ⟨fun j => ω r (eA j).1, fun j₁ j₂ h => eA.injective (Subtype.ext ((ω r).injective h))⟩
  let valOf (f : Fin d → (Fin a ↪ Fin k)) : Fin (d * a) → Fin k := fun t =>
    f ⟨t.1 / a, Nat.div_lt_of_lt_mul (by linarith [t.2])⟩ ⟨t.1 % a, Nat.mod_lt t.1 ha⟩
  have hnbhd_eq (ω : Fin d → Equiv.Perm (Fin k)) :
      neighborhood ω A = (Finset.univ : Finset (Fin (d * a))).image (valOf (restr ω)) := by
    ext y; simp only [neighborhood, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, r, rfl⟩
      let j := eA.symm ⟨i, hi⟩
      have hlt : r.1 * a + j.1 < d * a := by
        have hr : r.1 + 1 ≤ d := r.2
        have hj : j.1 < a := j.2
        nlinarith
      refine ⟨⟨r.1 * a + j.1, hlt⟩, ?_⟩
      simp only [valOf, restr, Function.Embedding.coeFn_mk]
      have hdiv : (r.1 * a + j.1) / a = r.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (r.1 * a + j.1) % a = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      have hr' : (⟨(r.1 * a + j.1) / a, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin d) = r := Fin.ext hdiv
      have hj' : (⟨(r.1 * a + j.1) % a, Nat.mod_lt _ ha⟩ : Fin a) = j := Fin.ext hmod
      rw [hr', hj']
      change ω r (eA (eA.symm ⟨i, hi⟩)).1 = ω r i
      rw [Equiv.apply_symm_apply]
    · rintro ⟨t, rfl⟩
      exact ⟨(eA ⟨t.1 % a, Nat.mod_lt t.1 ha⟩).1, (eA _).2,
        ⟨t.1 / a, Nat.div_lt_of_lt_mul (by linarith [t.2])⟩, rfl⟩
  -- Count bad restrictions f via union bound over T of size l
  let BadF := (Finset.univ : Finset (Fin d → (Fin a ↪ Fin k))).filter fun f =>
    l ≤ d * a - ((Finset.univ : Finset (Fin (d * a))).image (valOf f)).card
  have hcard_omega_eq :
      ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
          fun ω => l ≤ d * a - (neighborhood ω A).card).card =
        BadF.card * (Nat.factorial (k - a)) ^ d := by
    have hfib : ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
          fun ω => l ≤ d * a - (neighborhood ω A).card).card =
        ∑ f ∈ BadF, ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
          fun ω => ∀ r : Fin d, ∀ j : Fin a, ω r (eA j).1 = f r j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, BadF]
        constructor
        · intro h
          refine ⟨restr ω, ?_, fun r j => rfl⟩
          rw [← hnbhd_eq ω]; exact h
        · rintro ⟨f, hf, heq⟩
          have hrf : restr ω = f := by
            funext r; apply Function.Embedding.ext; intro j; exact heq r j
          rw [hnbhd_eq ω, hrf]; exact hf
      · intro f₁ _ f₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro ω h₁ h₂
        apply hne; funext r; apply Function.Embedding.ext; intro j
        exact ((Finset.mem_filter.mp h₁).2 r j).symm.trans ((Finset.mem_filter.mp h₂).2 r j)
    rw [hfib]
    simp_rw [card_omega_extending_restr A eA, Finset.sum_const, smul_eq_mul]
  -- Bound BadF.card via union bound over T ⊆ Fin (d * a) of size l
  have hBadF_sub : BadF ⊆ ((Finset.univ : Finset (Fin (d * a))).powersetCard l).biUnion fun T =>
      Finset.univ.filter fun f : Fin d → (Fin a ↪ Fin k) =>
        ∀ t ∈ T, ∃ s : Fin (d * a), s.1 < t.1 ∧ valOf f s = valOf f t := by
    intro f hf
    have hge : l ≤ ((Finset.univ : Finset (Fin (d * a))).filter
        fun t => ∃ s : Fin (d * a), s.1 < t.1 ∧ valOf f s = valOf f t).card := by
      rw [card_collision_slots_eq ha f]
      exact (Finset.mem_filter.mp hf).2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => (Finset.mem_filter.mp (hTsub ht)).2⟩⟩
  have hfixed_T (T : Finset (Fin (d * a))) (hT : T ∈ (Finset.univ : Finset (Fin (d * a))).powersetCard l) :
      (((Finset.univ : Finset (Fin d → (Fin a ↪ Fin k))).filter fun f =>
          ∀ t ∈ T, ∃ s : Fin (d * a), s.1 < t.1 ∧ valOf f s = valOf f t).card : ℝ) ≤
        ((k.descFactorial a : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l := by
    -- Inject into Fin (d * a) → Fin k via valOf
    have hinj_card : ((Finset.univ : Finset (Fin d → (Fin a ↪ Fin k))).filter fun f =>
          ∀ t ∈ T, ∃ s : Fin (d * a), s.1 < t.1 ∧ valOf f s = valOf f t).card ≤
        ((Finset.univ : Finset (Fin (d * a) → Fin k)).filter fun v =>
          (∀ (s t : Fin (d * a)), s.1 / a = t.1 / a → v s = v t → s = t) ∧
          (∀ t : Fin (d * a), t ∈ T → ∃ s : Fin (d * a), s.1 < t.1 ∧ v s = v t)).card := by
      refine Finset.card_le_card_of_injOn valOf ?_ ?_
      · intro f hf
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hf).2⟩
        intro s t hdiv heq
        have h1 : (⟨s.1 / a, Nat.div_lt_of_lt_mul (by linarith [s.2])⟩ : Fin d) =
            ⟨t.1 / a, Nat.div_lt_of_lt_mul (by linarith [t.2])⟩ := Fin.ext hdiv
        simp only [valOf, h1] at heq
        have hmod : s.1 % a = t.1 % a := Fin.mk.inj ((f _).injective heq)
        have hs := Nat.div_add_mod s.1 a
        have ht := Nat.div_add_mod t.1 a
        have hdiv' : a * (s.1 / a) = a * (t.1 / a) := congrArg (a * ·) hdiv
        exact Fin.ext (by omega)
      · intro f₁ _ f₂ _ heq
        funext r; apply Function.Embedding.ext; intro j
        have hlt : r.1 * a + j.1 < d * a := by
          have hr : r.1 + 1 ≤ d := r.2; have hj : j.1 < a := j.2; nlinarith
        have h := congrFun heq ⟨r.1 * a + j.1, hlt⟩
        have hdiv : (r.1 * a + j.1) / a = r.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (r.1 * a + j.1) % a = j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hr' : (⟨(r.1 * a + j.1) / a, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin d) = r := Fin.ext hdiv
        have hj' : (⟨(r.1 * a + j.1) % a, Nat.mod_lt _ ha⟩ : Fin a) = j := Fin.ext hmod
        simpa only [valOf, hr', hj'] using h
    have hpref := card_prefix_collisions_le ha hAk T (d * a) le_rfl
    have hTfilt : (T.filter fun t => t.1 < d * a) = T := by
      ext t; simp [t.2]
    rw [hTfilt, (Finset.mem_powersetCard.mp hT).2] at hpref
    have hprod_eq : ∏ t : Fin (d * a), ((k - t.1 % a : ℕ) : ℝ) = (k.descFactorial a : ℝ) ^ d := by
      let e : (Fin d × Fin a) ≃ Fin (d * a) := finProdFinEquiv
      rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
      have hmod_e (r : Fin d) (j : Fin a) : (e (r, j)).1 % a = j.1 := by
        simp [e, finProdFinEquiv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      simp_rw [hmod_e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hdesc : ∀ m : ℕ, ∏ j : Fin m, ((k - j.1 : ℕ) : ℝ) = (k.descFactorial m : ℝ) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihm, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      exact hdesc a
    rw [hprod_eq] at hpref
    exact (Nat.cast_le.mpr hinj_card).trans hpref
  -- Assemble!
  have hBadF_bd : (BadF.card : ℝ) ≤
      (Real.exp 1 * ((d * a : ℕ) : ℝ) / (l : ℝ)) ^ l *
        (((k.descFactorial a : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l) := by
    have h1 : (BadF.card : ℝ) ≤
        (((Finset.univ : Finset (Fin (d * a))).powersetCard l).card : ℝ) *
          (((k.descFactorial a : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l) := by
      have h0 : (BadF.card : ℝ) ≤ ∑ T ∈ (Finset.univ : Finset (Fin (d * a))).powersetCard l,
          (((Finset.univ : Finset (Fin d → (Fin a ↪ Fin k))).filter fun f =>
            ∀ t ∈ T, ∃ s : Fin (d * a), s.1 < t.1 ∧ valOf f s = valOf f t).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hBadF_sub).trans Finset.card_biUnion_le
      calc (BadF.card : ℝ)
          ≤ ∑ _T ∈ (Finset.univ : Finset (Fin (d * a))).powersetCard l,
              (((k.descFactorial a : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l) :=
            h0.trans (Finset.sum_le_sum hfixed_T)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hch : (((Finset.univ : Finset (Fin (d * a))).powersetCard l).card : ℝ) ≤
        (Real.exp 1 * ((d * a : ℕ) : ℝ) / (l : ℝ)) ^ l := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact choose_le_exp_div_pow (d * a) l hl
    exact h1.trans (mul_le_mul_of_nonneg_right hch (by positivity))
  rw [hcard_omega_eq, Nat.cast_mul, Nat.cast_pow]
  have hfk : (k.descFactorial a : ℝ) * (Nat.factorial (k - a) : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_sub hAk.le
  calc (BadF.card : ℝ) * (Nat.factorial (k - a) : ℝ) ^ d
      ≤ ((Real.exp 1 * ((d * a : ℕ) : ℝ) / (l : ℝ)) ^ l *
          (((k.descFactorial a : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l)) *
          (Nat.factorial (k - a) : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hBadF_bd (by positivity)
    _ = ((k.descFactorial a : ℝ) * (Nat.factorial (k - a) : ℝ)) ^ d *
          ((Real.exp 1 * ((d * a : ℕ) : ℝ) / (l : ℝ)) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ))) ^ l := by
        rw [mul_pow, mul_pow]; ring
    _ = (Nat.factorial k : ℝ) ^ d *
          ((Real.exp 1 * ((d * a : ℕ) : ℝ) ^ 2) / (((k - a : ℕ) : ℝ) * (l : ℝ))) ^ l := by
        rw [hfk]; congr 2; ring

/-- **Disjoint-neighborhood tail bound (P2b)**: for `Disjoint A B`, `|A| < k`, `l ≥ 1`,
    `#{ω | e_ω(B, N_ω(A)) ≥ l} ≤ (k!)^d * (e d² |A| |B| / ((k - |A|) l))^l`. -/
lemma card_omega_disj_nbhd_ge {k d : ℕ} (A B : Finset (Fin k)) (hdisj : Disjoint A B)
    (hAk : A.card < k) (l : ℕ) (hl : 1 ≤ l) :
    (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => l ≤ edgeCount ω B (neighborhood ω A)).card : ℝ) ≤
      ((Nat.factorial k : ℝ) ^ d) *
        ((Real.exp 1 * (d : ℝ) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) /
          (((k - A.card : ℕ) : ℝ) * (l : ℝ))) ^ l := by
  classical
  set a := A.card
  let eA : Fin a ≃ A := (Fintype.equivFinOfCardEq (by simp [a])).symm
  let restr (ω : Fin d → Equiv.Perm (Fin k)) : Fin d → (Fin a ↪ Fin k) :=
    fun r => ⟨fun j => ω r (eA j).1, fun j₁ j₂ h => eA.injective (Subtype.ext ((ω r).injective h))⟩
  let nbhdOf (f : Fin d → (Fin a ↪ Fin k)) : Finset (Fin k) :=
    Finset.univ.filter fun y => ∃ r : Fin d, ∃ j : Fin a, f r j = y
  have hnbhd_le (f : Fin d → (Fin a ↪ Fin k)) : (nbhdOf f).card ≤ d * a := by
    have hsub : nbhdOf f ⊆ (Finset.univ : Finset (Fin d × Fin a)).image fun p => f p.1 p.2 := by
      intro y hy
      obtain ⟨r, j, rfl⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hnbhd_eq (ω : Fin d → Equiv.Perm (Fin k)) : neighborhood ω A = nbhdOf (restr ω) := by
    ext y; simp only [neighborhood, nbhdOf, restr, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, r, rfl⟩
      refine ⟨r, eA.symm ⟨i, hi⟩, ?_⟩
      change ω r (eA (eA.symm ⟨i, hi⟩)).1 = ω r i
      rw [Equiv.apply_symm_apply]
    · rintro ⟨r, j, rfl⟩; exact ⟨(eA j).1, (eA j).2, r, rfl⟩
  -- For a fixed restriction f on A, bound #{ω extending f | e_ω(B, nbhdOf f) ≥ l}
  have hcond (f : Fin d → (Fin a ↪ Fin k)) :
      (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
          (∀ r j, ω r (eA j).1 = f r j) ∧ l ≤ edgeCount ω B (nbhdOf f)).card : ℝ) ≤
        ((Nat.factorial (k - a) : ℝ) ^ d) *
          ((Real.exp 1 * (d : ℝ) ^ 2 * (a : ℝ) * (B.card : ℝ)) /
            (((k - a : ℕ) : ℝ) * (l : ℝ))) ^ l := by
    let Slots : Finset (Fin d × Fin k) := (Finset.univ : Finset (Fin d)) ×ˢ B
    let N := nbhdOf f
    have hsub : ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
          (∀ r j, ω r (eA j).1 = f r j) ∧ l ≤ edgeCount ω B N) ⊆
        (Slots.powersetCard l).biUnion fun T =>
          Finset.univ.filter fun ω : Fin d → Equiv.Perm (Fin k) =>
            (∀ r j, ω r (eA j).1 = f r j) ∧ ∀ p ∈ T, ω p.1 p.2 ∈ N := by
      intro ω hω
      obtain ⟨hrest, hge⟩ := (Finset.mem_filter.mp hω).2
      rw [edgeCount_eq_card_slots] at hge
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
      refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest, fun p hp => (Finset.mem_filter.mp (hTsub hp)).2⟩⟩
    have hfixed (T : Finset (Fin d × Fin k)) (hT : T ∈ Slots.powersetCard l) :
        (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
            (∀ r j, ω r (eA j).1 = f r j) ∧ ∀ p ∈ T, ω p.1 p.2 ∈ N).card : ℝ) ≤
          ((Nat.factorial (k - a) : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l := by
      let Tr (r : Fin d) : Finset (Fin k) := (T.filter fun p => p.1 = r).image Prod.snd
      have hTr_sub_B (r : Fin d) : Tr r ⊆ B := by
        intro i hi
        obtain ⟨⟨r', i'⟩, hp, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_product.mp ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_filter.mp hp).1)).2
      have hTr_disj (r : Fin d) : Disjoint A (Tr r) := Disjoint.mono_right (hTr_sub_B r) hdisj
      have hsum_card : ∑ r : Fin d, (Tr r).card = l := by
        have hdisj' : ∀ r : Fin d, (Tr r).card = (T.filter fun p => p.1 = r).card := fun r =>
          Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq =>
            Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
        simp_rw [hdisj']
        rw [← Finset.card_biUnion]
        · have hun : (Finset.univ : Finset (Fin d)).biUnion (fun r => T.filter fun p => p.1 = r) = T := by
            ext p; simp
          rw [hun, (Finset.mem_powersetCard.mp hT).2]
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      have hprod_card : ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
            (∀ r j, ω r (eA j).1 = f r j) ∧ ∀ p ∈ T, ω p.1 p.2 ∈ N).card =
          ∏ r : Fin d, ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π =>
            (∀ j, π (eA j).1 = f r j) ∧ ∀ i ∈ Tr r, π i ∈ N).card := by
        rw [← Fintype.card_piFinset]
        congr 1; ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨h1, h2⟩ r
          refine ⟨h1 r, fun i hi => ?_⟩
          obtain ⟨⟨r', i'⟩, hp, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨hpT, rfl⟩ := Finset.mem_filter.mp hp
          exact h2 (r', i') hpT
        · intro h
          refine ⟨fun r => (h r).1, fun ⟨r, i⟩ hpT =>
            (h r).2 i (Finset.mem_image.mpr ⟨(r, i), Finset.mem_filter.mpr ⟨hpT, rfl⟩, rfl⟩)⟩
      rw [hprod_card, Nat.cast_prod]
      -- For each r, count π extending f r on A and mapping Tr r into N \ range(f r)
      have hfac_r (r : Fin d) :
          (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π =>
              (∀ j, π (eA j).1 = f r j) ∧ ∀ i ∈ Tr r, π i ∈ N).card : ℝ) ≤
            (Nat.factorial (k - a) : ℝ) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ (Tr r).card := by
        let ImgA : Finset (Fin k) := Finset.univ.image (f r)
        let RemN : Finset (Fin k) := N \ ImgA
        -- Any valid π maps Tr r injectively into RemN, and each such injection has (k - a - |Tr r|)! extensions!
        let Injs := Finset.univ.filter fun g : {x // x ∈ Tr r} → {y // y ∈ RemN} => Function.Injective g
        have hcard_injs : Injs.card = RemN.card.descFactorial (Tr r).card := by
          have heq : Injs.card = Fintype.card ({x // x ∈ Tr r} ↪ {y // y ∈ RemN}) := by
            refine Finset.card_bij (fun g hg => ⟨g, (Finset.mem_filter.mp hg).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg DFunLike.coe h)
              (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext x; rfl⟩)
          rw [heq, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
        have hfib : ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π =>
              (∀ j, π (eA j).1 = f r j) ∧ ∀ i ∈ Tr r, π i ∈ N).card =
            Injs.card * Nat.factorial (k - (a + (Tr r).card)) := by
          have h1 : ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π =>
                (∀ j, π (eA j).1 = f r j) ∧ ∀ i ∈ Tr r, π i ∈ N).card =
              ∑ g ∈ Injs, ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π =>
                (∀ j, π (eA j).1 = f r j) ∧ ∀ x : {x // x ∈ Tr r}, π x.1 = (g x).1).card := by
            simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun π _ => ?_
            by_cases h : (∀ j, π (eA j).1 = f r j) ∧ ∀ i ∈ Tr r, π i ∈ N
            · rw [if_pos h]
              have hrem (x : {x // x ∈ Tr r}) : π x.1 ∈ RemN := by
                refine Finset.mem_sdiff.mpr ⟨h.2 x.1 x.2, fun him => ?_⟩
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
                have heq : (eA j).1 = x.1 := π.injective ((h.1 j).trans hj)
                exact Finset.disjoint_left.mp (hTr_disj r) (heq ▸ (eA j).2) x.2
              let g₀ : {x // x ∈ Tr r} → {y // y ∈ RemN} := fun x => ⟨π x.1, hrem x⟩
              have hg₀ : g₀ ∈ Injs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun x₁ x₂ heq => Subtype.ext (π.injective (congrArg Subtype.val heq))⟩
              symm
              rw [Finset.sum_eq_single g₀]
              · rw [if_pos ⟨h.1, fun _ => rfl⟩]
              · intro g _ hne; exact if_neg fun ⟨_, hge⟩ => hne (funext fun x => Subtype.ext (hge x).symm)
              · intro hnot; exact absurd hg₀ hnot
            · rw [if_neg h]; symm
              refine Finset.sum_eq_zero fun g _ => if_neg fun ⟨h1, h2⟩ => h ⟨h1, fun i hi => by
                rw [h2 ⟨i, hi⟩]; exact (Finset.mem_sdiff.mp (g ⟨i, hi⟩).2).1⟩
          rw [h1]
          have hterm (g : {x // x ∈ Tr r} → {y // y ∈ RemN}) (hg : g ∈ Injs) :
              ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π =>
                (∀ j, π (eA j).1 = f r j) ∧ ∀ x : {x // x ∈ Tr r}, π x.1 = (g x).1).card =
              Nat.factorial (k - (a + (Tr r).card)) := by
            let extG : Fin k → Fin k := fun i =>
              if hi : i ∈ A then f r (eA.symm ⟨i, hi⟩)
              else if hi' : i ∈ Tr r then (g ⟨i, hi'⟩).1 else i
            have hinj : Set.InjOn extG (A ∪ Tr r : Finset (Fin k)) := by
              intro x₁ hx₁ x₂ hx₂ heq
              have hx₁' : x₁ ∈ A ∪ Tr r := hx₁
              have hx₂' : x₂ ∈ A ∪ Tr r := hx₂
              rcases Finset.mem_union.mp hx₁' with h₁ | h₁ <;>
                rcases Finset.mem_union.mp hx₂' with h₂ | h₂
              · simp only [extG, h₁, h₂, ↓reduceDIte] at heq
                exact congrArg Subtype.val (eA.symm.injective ((f r).injective heq))
              · have h₂A : x₂ ∉ A := Finset.disjoint_right.mp (hTr_disj r) h₂
                simp only [extG, h₁, h₂A, h₂, ↓reduceDIte] at heq
                exact absurd (heq ▸ Finset.mem_image_of_mem (f r) (Finset.mem_univ _))
                  (Finset.mem_sdiff.mp (g ⟨x₂, h₂⟩).2).2
              · have h₁A : x₁ ∉ A := Finset.disjoint_right.mp (hTr_disj r) h₁
                simp only [extG, h₁A, h₁, h₂, ↓reduceDIte] at heq
                exact absurd (heq.symm ▸ Finset.mem_image_of_mem (f r) (Finset.mem_univ _))
                  (Finset.mem_sdiff.mp (g ⟨x₁, h₁⟩).2).2
              · have h₁A : x₁ ∉ A := Finset.disjoint_right.mp (hTr_disj r) h₁
                have h₂A : x₂ ∉ A := Finset.disjoint_right.mp (hTr_disj r) h₂
                simp only [extG, h₁A, h₂A, h₁, h₂, ↓reduceDIte] at heq
                exact congrArg Subtype.val ((Finset.mem_filter.mp hg).2 (Subtype.ext heq))
            have heq_set : (Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
                  (∀ j, π (eA j).1 = f r j) ∧ ∀ x : {x // x ∈ Tr r}, π x.1 = (g x).1) =
                (Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ i ∈ A ∪ Tr r, π i = extG i) := by
              ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩ i hi
                rcases Finset.mem_union.mp hi with hiA | hiT
                · simp only [extG, hiA, ↓reduceDIte]
                  simpa using h1 (eA.symm ⟨i, hiA⟩)
                · have hiA : i ∉ A := Finset.disjoint_right.mp (hTr_disj r) hiT
                  simp only [extG, hiA, hiT, ↓reduceDIte]
                  exact h2 ⟨i, hiT⟩
              · intro hall
                refine ⟨fun j => ?_, fun x => ?_⟩
                · simpa [extG, (eA j).2] using hall (eA j).1 (Finset.mem_union_left _ (eA j).2)
                · have hxA : x.1 ∉ A := Finset.disjoint_right.mp (hTr_disj r) x.2
                  simpa [extG, hxA, x.2] using hall x.1 (Finset.mem_union_right _ x.2)
            rw [heq_set, card_perm_extending_on (A ∪ Tr r) extG hinj,
              Finset.card_union_of_disjoint (hTr_disj r)]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        rw [hfib, hcard_injs, Nat.cast_mul]
        have hRem_le_ka : RemN.card ≤ k - a := by
          have hImg_card : ImgA.card = a := by
            rw [Finset.card_image_of_injective _ (f r).injective, Finset.card_univ, Fintype.card_fin]
          calc RemN.card ≤ (Finset.univ \ ImgA).card :=
                Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
            _ = k - a := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hImg_card]
        have hRem_le_da : RemN.card ≤ d * a :=
          (Finset.card_le_card Finset.sdiff_subset).trans (hnbhd_le f)
        have hdesc := descFactorial_div_le_pow hRem_le_ka (Nat.sub_pos_of_lt hAk) (Tr r).card
        have hTr_le_ka : (Tr r).card ≤ k - a := by
          have hdisj_card : a + (Tr r).card ≤ k := by
            rw [← Finset.card_union_of_disjoint (hTr_disj r)]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
          omega
        have hfk : ((k - a).descFactorial (Tr r).card : ℝ) *
            (Nat.factorial (k - (a + (Tr r).card)) : ℝ) = (Nat.factorial (k - a) : ℝ) := by
          have hsub_eq : k - (a + (Tr r).card) = (k - a) - (Tr r).card := by omega
          rw [hsub_eq]
          exact_mod_cast descFactorial_mul_factorial_sub hTr_le_ka
        have hrat : (RemN.card : ℝ) / ((k - a : ℕ) : ℝ) ≤ ((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hRem_le_da) (Nat.cast_nonneg _)
        calc (RemN.card.descFactorial (Tr r).card : ℝ) * (Nat.factorial (k - (a + (Tr r).card)) : ℝ)
            ≤ (((k - a).descFactorial (Tr r).card : ℝ) *
                ((RemN.card : ℝ) / ((k - a : ℕ) : ℝ)) ^ (Tr r).card) *
                (Nat.factorial (k - (a + (Tr r).card)) : ℝ) :=
              mul_le_mul_of_nonneg_right hdesc (Nat.cast_nonneg _)
          _ = (((k - a).descFactorial (Tr r).card : ℝ) * (Nat.factorial (k - (a + (Tr r).card)) : ℝ)) *
                ((RemN.card : ℝ) / ((k - a : ℕ) : ℝ)) ^ (Tr r).card := by ring
          _ = (Nat.factorial (k - a) : ℝ) * ((RemN.card : ℝ) / ((k - a : ℕ) : ℝ)) ^ (Tr r).card := by
              rw [hfk]
          _ ≤ (Nat.factorial (k - a) : ℝ) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ (Tr r).card :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat _) (Nat.cast_nonneg _)
      calc ∏ r : Fin d, (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun π =>
              (∀ j, π (eA j).1 = f r j) ∧ ∀ i ∈ Tr r, π i ∈ N).card : ℝ)
          ≤ ∏ r : Fin d, ((Nat.factorial (k - a) : ℝ) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ (Tr r).card) := by
            gcongr with r _; exact hfac_r r
        _ = ((Nat.factorial (k - a) : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_pow_eq_pow_sum, hsum_card]
    -- Sum over T ∈ Slots.powersetCard l
    have h1 : (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
          (∀ r j, ω r (eA j).1 = f r j) ∧ l ≤ edgeCount ω B N).card : ℝ) ≤
        ((Slots.powersetCard l).card : ℝ) *
          (((Nat.factorial (k - a) : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l) := by
      have h0 : (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
            (∀ r j, ω r (eA j).1 = f r j) ∧ l ≤ edgeCount ω B N).card : ℝ) ≤
          ∑ T ∈ Slots.powersetCard l,
            (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
              (∀ r j, ω r (eA j).1 = f r j) ∧ ∀ p ∈ T, ω p.1 p.2 ∈ N).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc _ ≤ ∑ _T ∈ Slots.powersetCard l,
              (((Nat.factorial (k - a) : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l) :=
            h0.trans (Finset.sum_le_sum hfixed)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hch : ((Slots.powersetCard l).card : ℝ) ≤
        (Real.exp 1 * ((d : ℝ) * (B.card : ℝ)) / (l : ℝ)) ^ l := by
      rw [Finset.card_powersetCard]
      have hsc : Slots.card = d * B.card := by simp [Slots, Finset.card_product]
      rw [hsc]; simpa [Nat.cast_mul] using choose_le_exp_div_pow (d * B.card) l hl
    calc _ ≤ (Real.exp 1 * ((d : ℝ) * (B.card : ℝ)) / (l : ℝ)) ^ l *
            (((Nat.factorial (k - a) : ℝ) ^ d) * (((d * a : ℕ) : ℝ) / ((k - a : ℕ) : ℝ)) ^ l) :=
          h1.trans (mul_le_mul_of_nonneg_right hch (by positivity))
      _ = ((Nat.factorial (k - a) : ℝ) ^ d) *
            ((Real.exp 1 * (d : ℝ) ^ 2 * (a : ℝ) * (B.card : ℝ)) /
              (((k - a : ℕ) : ℝ) * (l : ℝ))) ^ l := by
          rw [← mul_assoc, mul_comm ((Real.exp 1 * ((d : ℝ) * (B.card : ℝ)) / (l : ℝ)) ^ l),
            mul_assoc, ← mul_pow]
          congr 2; simp only [Nat.cast_mul]; ring
  -- Sum hcond over all f : Fin d → (Fin a ↪ Fin k)
  have hsum_all : ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter
        fun ω => l ≤ edgeCount ω B (neighborhood ω A)).card =
      ∑ f : Fin d → (Fin a ↪ Fin k),
        ((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
          (∀ r j, ω r (eA j).1 = f r j) ∧ l ≤ edgeCount ω B (nbhdOf f)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; refine ⟨restr ω, fun r j => rfl, ?_⟩; rw [← hnbhd_eq ω]; exact h
      · rintro ⟨f, hrest, h⟩
        have hrf : restr ω = f := by
          funext r; apply Function.Embedding.ext; intro j; exact hrest r j
        rw [hnbhd_eq ω, hrf]; exact h
    · intro f₁ _ f₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ω h₁ h₂
      apply hne; funext r; apply Function.Embedding.ext; intro j
      exact ((Finset.mem_filter.mp h₁).2.1 r j).symm.trans ((Finset.mem_filter.mp h₂).2.1 r j)
  rw [hsum_all, Nat.cast_sum]
  have hcard_F : (Fintype.card (Fin d → (Fin a ↪ Fin k)) : ℝ) = (k.descFactorial a : ℝ) ^ d := by
    simp [Fintype.card_embedding_eq]
  have hfk : (k.descFactorial a : ℝ) * (Nat.factorial (k - a) : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_sub hAk.le
  calc ∑ f : Fin d → (Fin a ↪ Fin k),
        (((Finset.univ : Finset (Fin d → Equiv.Perm (Fin k))).filter fun ω =>
          (∀ r j, ω r (eA j).1 = f r j) ∧ l ≤ edgeCount ω B (nbhdOf f)).card : ℝ)
      ≤ ∑ _f : Fin d → (Fin a ↪ Fin k),
          (((Nat.factorial (k - a) : ℝ) ^ d) *
            ((Real.exp 1 * (d : ℝ) ^ 2 * (a : ℝ) * (B.card : ℝ)) /
              (((k - a : ℕ) : ℝ) * (l : ℝ))) ^ l) :=
        Finset.sum_le_sum fun f _ => hcond f
    _ = (Fintype.card (Fin d → (Fin a ↪ Fin k)) : ℝ) *
          (((Nat.factorial (k - a) : ℝ) ^ d) *
            ((Real.exp 1 * (d : ℝ) ^ 2 * (a : ℝ) * (B.card : ℝ)) /
              (((k - a : ℕ) : ℝ) * (l : ℝ))) ^ l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((Nat.factorial k : ℝ) ^ d) *
          ((Real.exp 1 * (d : ℝ) ^ 2 * (a : ℝ) * (B.card : ℝ)) /
            (((k - a : ℕ) : ℝ) * (l : ℝ))) ^ l := by
        rw [hcard_F, ← mul_assoc, ← mul_pow, hfk]

/-! ### Properties (P1), (P2), (P3) and Simultaneous Existence -/

/-- The three simultaneous pseudorandomness properties (P1)–(P3) for `ω` with constant `K`. -/
def IsPseudorandom (K : ℝ) {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k)) : Prop :=
  -- (P1)
  (∀ A B : Finset (Fin k), A.Nonempty → B.Nonempty →
    (edgeCount ω A B : ℝ) ≤
      K * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ) +
        ((A.card : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ))) ∧
  -- (P2a)
  (∀ A : Finset (Fin k), A.Nonempty → (A.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ) →
    ((d * A.card - (neighborhood ω A).card : ℕ) : ℝ) ≤
      K * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ))) ∧
  -- (P2b)
  (∀ A B : Finset (Fin k), A.Nonempty → (A.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ) → Disjoint A B →
    (edgeCount ω B (neighborhood ω A) : ℝ) ≤
      K * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ) +
        (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ))) ∧
  -- (P3)
  (∀ r : ℕ, (64 : ℝ) ≤ (2 : ℝ) ^ r → (2 : ℝ) ^ r ≤ Real.sqrt (d : ℝ) →
    ∀ A B : Finset (Fin k), A.Nonempty →
      (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊ →
      (edgeCount ω A B : ℝ) ≤
        ((2 : ℝ) ^ r * (B.card : ℝ)) / 8 +
          K * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
          K * (d : ℝ) ^ 2 / (2 : ℝ) ^ r)

/-- Explicit universal constant `K_PR = 100000` (exceeds `max(e^3, 2000 e^2, 33 e^2, 16 (24 e)^2 + 10)`). -/
def K_PR : ℝ := 100000

set_option maxHeartbeats 1600000 in
/-- **Existence of a simultaneously pseudorandom `d`-matching** (Lemma 7, Part 1):
    For `k ≥ 10^10` and `1 ≤ d ≤ √k / (9600 * e)`, there exists `ω : Fin d → Perm (Fin k)`
    such that BOTH `ω` and `transposeMatch ω` satisfy `IsPseudorandom K_PR`, AND
    `∑_{i,j} (edgeMult ω i j)^2 ≤ 4 k d`. -/
theorem exists_pseudorandom_d_matching {k d : ℕ}
    (hk : 10000000000 ≤ k) (hd : 1 ≤ d)
    (hd_ub : (d : ℝ) ≤ Real.sqrt (k : ℝ) / (9600 * Real.exp 1)) :
    ∃ ω : Fin d → Equiv.Perm (Fin k),
      IsPseudorandom K_PR ω ∧
      IsPseudorandom K_PR (transposeMatch ω) ∧
      ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2 ≤ 4 * k * d := by
  classical
  have hk_pos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hs_ge : (100000 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have : (100000 : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast (show 100000 ^ 2 ≤ k by omega)
    nlinarith [Real.sq_sqrt hkR.le, Real.sqrt_nonneg (k : ℝ)]
  have hlogk_ge : (20 : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : Real.exp 20 ≤ (k : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have he20 : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      have h320 : (3 : ℝ) ^ 20 ≤ (k : ℝ) := by exact_mod_cast (show 3 ^ 20 ≤ k by omega)
      calc Real.exp 20 = (Real.exp 1) ^ 20 := he20
        _ ≤ (3 : ℝ) ^ 20 := pow_le_pow_left₀ (by positivity) he1 20
        _ ≤ (k : ℝ) := h320
    exact (Real.le_log_iff_exp_le hkR).mpr h1
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he_gt2 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hdk : d < k := by
    have hdR : (d : ℝ) < (k : ℝ) := by
      calc (d : ℝ) ≤ Real.sqrt (k : ℝ) / (9600 * Real.exp 1) := hd_ub
        _ ≤ Real.sqrt (k : ℝ) := by
            exact div_le_self hs_pos.le (by nlinarith)
        _ < (k : ℝ) := by nlinarith [Real.sq_sqrt hkR.le]
    exact_mod_cast hdR
  set Ω : Finset (Fin d → Equiv.Perm (Fin k)) := Finset.univ
  set M : ℝ := (Nat.factorial k : ℝ) ^ d
  have hM_pos : 0 < M := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) d
  have hΩ_card : (Ω.card : ℝ) = M := by
    simp [Ω, M, Fintype.card_perm]
  -- Define bad sets for Frobenius, P1, P2a, P2b, P3
  let BadFrob := Ω.filter fun ω => 4 * k * d < ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j) ^ 2
  let BadP1 := Ω.filter fun ω => ¬ (∀ A B : Finset (Fin k), A.Nonempty → B.Nonempty →
    (edgeCount ω A B : ℝ) ≤
      K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ) +
        ((A.card : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ)))
  let BadP2a := Ω.filter fun ω => ¬ (∀ A : Finset (Fin k), A.Nonempty →
    (A.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ) →
    ((d * A.card - (neighborhood ω A).card : ℕ) : ℝ) ≤
      K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)))
  let BadP2b := Ω.filter fun ω => ¬ (∀ A B : Finset (Fin k), A.Nonempty →
    (A.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ) → Disjoint A B →
    (edgeCount ω B (neighborhood ω A) : ℝ) ≤
      K_PR * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ) +
        (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ)))
  let BadP3 := Ω.filter fun ω => ¬ (∀ r : ℕ, (64 : ℝ) ≤ (2 : ℝ) ^ r →
    (2 : ℝ) ^ r ≤ Real.sqrt (d : ℝ) →
    ∀ A B : Finset (Fin k), A.Nonempty →
      (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊ →
      (edgeCount ω A B : ℝ) ≤
        ((2 : ℝ) ^ r * (B.card : ℝ)) / 8 +
          K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
          K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r)
  -- Helper: k^m ≤ (k : ℝ)^m for powersetCard
  have hcard_ps (m : ℕ) : (((Finset.univ : Finset (Fin k)).powersetCard m).card : ℝ) ≤ (k : ℝ) ^ m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h1 : Nat.choose k m ≤ k ^ m := by
      have := Nat.descFactorial_le_pow k m
      have h2 := Nat.descFactorial_eq_factorial_mul_choose k m
      have hf : 1 ≤ Nat.factorial m := Nat.factorial_pos m
      nlinarith
    exact_mod_cast h1
  -- 1. BadFrob < M / 2
  have hFrob_bd : (BadFrob.card : ℝ) < (1 / 2 : ℝ) * M := card_frobenius_bad_lt hk_pos hd hdk
  -- 2. BadP1 ≤ M / 16
  have hP1_bd : (BadP1.card : ℝ) ≤ (1 / 16 : ℝ) * M := by
    let Pairs := (Finset.univ.filter fun A : Finset (Fin k) => A.Nonempty) ×ˢ
      (Finset.univ.filter fun B : Finset (Fin k) => B.Nonempty)
    have hsub : BadP1 ⊆ Pairs.biUnion fun AB =>
        Ω.filter fun ω =>
          Nat.ceil (K_PR * ((d : ℝ) * (AB.1.card : ℝ) * (AB.2.card : ℝ) / (k : ℝ) +
            ((AB.1.card : ℝ) + (AB.2.card : ℝ)) * Real.log (k : ℝ))) ≤ edgeCount ω AB.1 AB.2 := by
      intro ω hω
      have hnot := (Finset.mem_filter.mp hω).2
      push Not at hnot
      obtain ⟨A, B, hAne, hBne, hgt⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact Nat.ceil_le.mpr hgt.le
    have hpair_bd (A B : Finset (Fin k)) (hAne : A.Nonempty) (hBne : B.Nonempty) :
        ((Ω.filter fun ω =>
          Nat.ceil (K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ) +
            ((A.card : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ))) ≤ edgeCount ω A B).card : ℝ) ≤
          M * ((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹ := by
      set l := Nat.ceil (K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ) +
        ((A.card : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ)))
      have ha1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hAne)
      have hb1 : (1 : ℝ) ≤ (B.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hBne)
      have hl_ge : K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ) +
          ((A.card : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ)) ≤ (l : ℝ) := Nat.le_ceil _
      have hl1 : 1 ≤ l := by
        have : (1 : ℝ) ≤ (l : ℝ) := by dsimp [K_PR] at hl_ge; nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) hkR.le]
        exact_mod_cast this
      have hcnt := card_omega_edgeCount_ge (d := d) hk_pos A B l hl1
      have hbase : (Real.exp 1 * (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) / ((k : ℝ) * (l : ℝ)) ≤
          Real.exp (-2) := by
        rw [div_le_iff₀ (by positivity)]
        have hl_ge1 : K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ)) ≤ (l : ℝ) := by
          have : 0 ≤ ((A.card : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ) := by positivity
          dsimp [K_PR] at hl_ge ⊢; linarith
        have hkl : K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) ≤ (k : ℝ) * (l : ℝ) := by
          have := mul_le_mul_of_nonneg_left hl_ge1 hkR.le
          have hrew : (k : ℝ) * (K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ))) =
              K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by field_simp [hkR.ne']
          linarith
        have he3 : Real.exp 1 * Real.exp 2 ≤ K_PR := by
          have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          dsimp [K_PR]; nlinarith
        have hmul : Real.exp 1 * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) ≤
            Real.exp (-2) * (K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ))) := by
          have hexp_inv : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
          have : Real.exp 1 ≤ Real.exp (-2) * K_PR := by
            have := mul_le_mul_of_nonneg_left he3 (Real.exp_pos (-2)).le
            linarith [show Real.exp (-2) * (Real.exp 1 * Real.exp 2) = Real.exp 1 by
              calc Real.exp (-2) * (Real.exp 1 * Real.exp 2)
                  = Real.exp 1 * (Real.exp (-2) * Real.exp 2) := by ring
                _ = Real.exp 1 := by rw [hexp_inv, mul_one]]
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (A.card : ℝ) * (B.card : ℝ) by positivity]
        calc Real.exp 1 * (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)
            = Real.exp 1 * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by ring
          _ ≤ Real.exp (-2) * (K_PR * ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ))) := hmul
          _ ≤ Real.exp (-2) * ((k : ℝ) * (l : ℝ)) := mul_le_mul_of_nonneg_left hkl (Real.exp_pos _).le
      have hpow : (Real.exp (-2)) ^ l ≤ ((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹ := by
        rw [← Real.exp_nat_mul]
        have hl_ge2 : (2 : ℝ) * ((A.card : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ) ≤ (l : ℝ) := by
          have : 0 ≤ (d : ℝ) * (A.card : ℝ) * (B.card : ℝ) / (k : ℝ) := by positivity
          dsimp [K_PR] at hl_ge; nlinarith
        have h1 : Real.exp ((l : ℝ) * (-2)) ≤ Real.exp (- (2 * ((A.card + B.card : ℕ) : ℝ) * Real.log (k : ℝ))) := by
          apply Real.exp_le_exp.mpr
          simp only [Nat.cast_add]; linarith
        have h2 : Real.exp (- (2 * ((A.card + B.card : ℕ) : ℝ) * Real.log (k : ℝ))) =
            ((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹ := by
          have hek : Real.exp (((A.card + B.card : ℕ) : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ (A.card + B.card) := by
            rw [Real.exp_nat_mul, Real.exp_log hkR]
          rw [show -(2 * ((A.card + B.card : ℕ) : ℝ) * Real.log (k : ℝ)) =
              -(((A.card + B.card : ℕ) : ℝ) * Real.log (k : ℝ)) +
              -(((A.card + B.card : ℕ) : ℝ) * Real.log (k : ℝ)) by ring,
            Real.exp_add, Real.exp_neg, hek]
        exact h1.trans_eq h2
      calc _ ≤ M * ((Real.exp 1 * (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) / ((k : ℝ) * (l : ℝ))) ^ l := hcnt
        _ ≤ M * (Real.exp (-2)) ^ l :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase l) hM_pos.le
        _ ≤ M * (((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹) :=
            mul_le_mul_of_nonneg_left hpow hM_pos.le
        _ = M * ((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹ := by ring
    -- Sum over sizes a, b ∈ {1, ..., k}
    have hsum_le : (BadP1.card : ℝ) ≤
        ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k,
          M * ((k : ℝ) ^ (a + b))⁻¹ := by
      have h0 : (BadP1.card : ℝ) ≤
          ∑ AB ∈ Pairs, M * ((k : ℝ) ^ (AB.1.card + AB.2.card))⁻¹ * ((k : ℝ) ^ (AB.1.card + AB.2.card))⁻¹ := by
        have hbi : (BadP1.card : ℝ) ≤ ∑ AB ∈ Pairs,
            ((Ω.filter fun ω =>
              Nat.ceil (K_PR * ((d : ℝ) * (AB.1.card : ℝ) * (AB.2.card : ℝ) / (k : ℝ) +
                ((AB.1.card : ℝ) + (AB.2.card : ℝ)) * Real.log (k : ℝ))) ≤ edgeCount ω AB.1 AB.2).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        refine hbi.trans (Finset.sum_le_sum fun AB hAB => ?_)
        have hmem := Finset.mem_product.mp hAB
        exact hpair_bd AB.1 AB.2 (Finset.mem_filter.mp hmem.1).2 (Finset.mem_filter.mp hmem.2).2
      refine h0.trans ?_
      rw [Finset.sum_product]
      -- Group A by card a ∈ Icc 1 k, B by card b ∈ Icc 1 k
      have hgroup : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin k) => A.Nonempty),
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin k) => B.Nonempty),
            M * ((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹ =
          ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k,
            (((Finset.univ : Finset (Fin k)).powersetCard a).card : ℝ) *
            (((Finset.univ : Finset (Fin k)).powersetCard b).card : ℝ) *
            (M * ((k : ℝ) ^ (a + b))⁻¹ * ((k : ℝ) ^ (a + b))⁻¹) := by
        have hA_fib (f : Finset (Fin k) → ℝ) :
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin k) => A.Nonempty), f A =
            ∑ a ∈ Finset.Icc 1 k, ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard a, f A := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext A
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
            constructor
            · intro h; exact ⟨A.card, ⟨Finset.card_pos.mpr h, (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)⟩, rfl⟩
            · rintro ⟨a, ⟨ha1, _⟩, hcard⟩; exact Finset.card_pos.mp (by omega)
          · intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro A h1 h2
            exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
        rw [hA_fib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hinner (A : Finset (Fin k)) (hA : A ∈ (Finset.univ : Finset (Fin k)).powersetCard a) :
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin k) => B.Nonempty),
              M * ((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹ =
            ∑ b ∈ Finset.Icc 1 k, (((Finset.univ : Finset (Fin k)).powersetCard b).card : ℝ) *
              (M * ((k : ℝ) ^ (a + b))⁻¹ * ((k : ℝ) ^ (a + b))⁻¹) := by
          rw [hA_fib]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hAc := (Finset.mem_powersetCard.mp hA).2
          have hcongr : ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard b,
              M * ((k : ℝ) ^ (A.card + B.card))⁻¹ * ((k : ℝ) ^ (A.card + B.card))⁻¹ =
              ∑ _B ∈ (Finset.univ : Finset (Fin k)).powersetCard b,
              M * ((k : ℝ) ^ (a + b))⁻¹ * ((k : ℝ) ^ (a + b))⁻¹ :=
            Finset.sum_congr rfl fun B hB => by rw [hAc, (Finset.mem_powersetCard.mp hB).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hgroup]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hprod_le : (((Finset.univ : Finset (Fin k)).powersetCard a).card : ℝ) *
          (((Finset.univ : Finset (Fin k)).powersetCard b).card : ℝ) ≤ (k : ℝ) ^ (a + b) := by
        rw [pow_add]
        exact mul_le_mul (hcard_ps a) (hcard_ps b) (Nat.cast_nonneg _) (by positivity)
      have hpos : 0 < (k : ℝ) ^ (a + b) := pow_pos hkR _
      calc _ ≤ (k : ℝ) ^ (a + b) * (M * ((k : ℝ) ^ (a + b))⁻¹ * ((k : ℝ) ^ (a + b))⁻¹) :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = M * ((k : ℝ) ^ (a + b))⁻¹ := by field_simp [hpos.ne']
    -- Bound ∑_{a,b ≥ 1} k^{-(a+b)} ≤ (k / k)^2? No, each term ≤ k^{-2} and there are k² terms?
    -- Wait: ∑_{a=1}^k k^{-a} ≤ k^{-1} * (1 + k * k^{-1})? Even simpler:
    -- For a ≥ 1, k^{-a} ≤ k^{-1} (when a = 1) and k^{-a} ≤ k^{-2} (when a ≥ 2), so ∑_{a=1}^k k^{-a} ≤ 1/k + (k-1)/k² ≤ 2/k!
    have hgeom : ∑ a ∈ Finset.Icc 1 k, ((k : ℝ) ^ a)⁻¹ ≤ 2 / (k : ℝ) := by
      have h1mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ h1mem, pow_one]
      have hrest : ∑ a ∈ (Finset.Icc 1 k).erase 1, ((k : ℝ) ^ a)⁻¹ ≤ 1 / (k : ℝ) := by
        have hterm (a : ℕ) (ha : a ∈ (Finset.Icc 1 k).erase 1) : ((k : ℝ) ^ a)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ := by
          have ha2 : 2 ≤ a := by
            have h1 := (Finset.mem_erase.mp ha).1
            have h2 := (Finset.mem_Icc.mp (Finset.mem_erase.mp ha).2).1
            omega
          exact inv_anti₀ (pow_pos hkR 2) (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) ha2)
        calc ∑ a ∈ (Finset.Icc 1 k).erase 1, ((k : ℝ) ^ a)⁻¹
            ≤ ∑ _a ∈ (Finset.Icc 1 k).erase 1, ((k : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
          _ = (((Finset.Icc 1 k).erase 1).card : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
              have hcle : ((Finset.Icc 1 k).erase 1).card ≤ k := by
                calc ((Finset.Icc 1 k).erase 1).card ≤ (Finset.Icc 1 k).card := Finset.card_erase_le
                  _ = k := by simp
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcle) (by positivity)
          _ = 1 / (k : ℝ) := by field_simp [hkR.ne']
      linarith [show ((k : ℝ))⁻¹ = 1 / (k : ℝ) by rw [one_div],
        show 1 / (k : ℝ) + 1 / (k : ℝ) = 2 / (k : ℝ) by ring]
    calc (BadP1.card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 k, M * ((k : ℝ) ^ (a + b))⁻¹ := hsum_le
      _ = M * (∑ a ∈ Finset.Icc 1 k, ((k : ℝ) ^ a)⁻¹) * (∑ b ∈ Finset.Icc 1 k, ((k : ℝ) ^ b)⁻¹) := by
          simp_rw [pow_add, mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ M * (2 / (k : ℝ)) * (2 / (k : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hgeom hM_pos.le
          exact mul_le_mul h1 hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ (1 / 16 : ℝ) * M := by
          have hk64 : (64 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (show 64 ≤ k ^ 2 by nlinarith)
          have h4k : (2 / (k : ℝ)) * (2 / (k : ℝ)) ≤ 1 / 16 := by
            rw [show (2 / (k : ℝ)) * (2 / (k : ℝ)) = 4 / (k : ℝ) ^ 2 by ring,
              div_le_div_iff₀ (pow_pos hkR 2) (by norm_num)]
            linarith
          nlinarith
  -- 3. BadP2a ≤ M / 16
  have hP2a_bd : (BadP2a.card : ℝ) ≤ (1 / 16 : ℝ) * M := by
    let SmallA := Finset.univ.filter fun A : Finset (Fin k) =>
      A.Nonempty ∧ (A.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ)
    set l := Nat.ceil (K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)))
    have hl_ge : K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤ (l : ℝ) := Nat.le_ceil _
    have hl1 : 1 ≤ l := by
      have : (1 : ℝ) ≤ (l : ℝ) := by dsimp [K_PR] at hl_ge; nlinarith
      exact_mod_cast this
    have hsub : BadP2a ⊆ SmallA.biUnion fun A =>
        Ω.filter fun ω => l ≤ d * A.card - (neighborhood ω A).card := by
      intro ω hω
      have hnot := (Finset.mem_filter.mp hω).2
      push Not at hnot
      obtain ⟨A, hAne, hAs, hgt⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAne, hAs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.ceil_le.mpr hgt.le⟩⟩
    have hA_bd (A : Finset (Fin k)) (hA : A ∈ SmallA) :
        ((Ω.filter fun ω => l ≤ d * A.card - (neighborhood ω A).card).card : ℝ) ≤
          M * Real.exp (-(l : ℝ)) := by
      obtain ⟨hAne, hAs⟩ := (Finset.mem_filter.mp hA).2
      have hAk : A.card < k := by
        have : (A.card : ℝ) < (k : ℝ) := by nlinarith [Real.sq_sqrt hkR.le]
        exact_mod_cast this
      have hcnt := card_omega_collisions_ge (d := d) A hAne hAk l hl1
      -- Show e * (d * a)^2 / ((k - a) * l) ≤ e^{-1}
      have hka_ge : (k : ℝ) / 2 ≤ ((k - A.card : ℕ) : ℝ) := by
        rw [Nat.cast_sub hAk.le]
        nlinarith [Real.sq_sqrt hkR.le]
      have hbase : (Real.exp 1 * ((d * A.card : ℕ) : ℝ) ^ 2) / (((k - A.card : ℕ) : ℝ) * (l : ℝ)) ≤
          Real.exp (-1) := by
        have hka_pos : (0 : ℝ) < ((k - A.card : ℕ) : ℝ) := by linarith
        have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
        rw [div_le_iff₀ (mul_pos hka_pos hl_pos)]
        have hda2 : ((d * A.card : ℕ) : ℝ) ^ 2 ≤ 1024 * (d : ℝ) ^ 2 * (k : ℝ) := by
          rw [Nat.cast_mul, mul_pow]
          have ha2 : (A.card : ℝ) ^ 2 ≤ 1024 * (k : ℝ) := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg _) hAs 2
            nlinarith [Real.sq_sqrt hkR.le]
          nlinarith [sq_nonneg (d : ℝ)]
        have hl_d2 : K_PR * (d : ℝ) ^ 2 ≤ (l : ℝ) := by
          dsimp [K_PR] at hl_ge ⊢; nlinarith
        have hden : (K_PR / 2) * (d : ℝ) ^ 2 * (k : ℝ) ≤ ((k - A.card : ℕ) : ℝ) * (l : ℝ) := by
          have := mul_le_mul hka_ge hl_d2 (by dsimp [K_PR]; positivity) hka_pos.le
          linarith
        have hconst : Real.exp 1 * 1024 ≤ Real.exp (-1) * (K_PR / 2) := by
          have hexp_inv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
          have h1 : (Real.exp 1) ^ 2 * 1024 ≤ K_PR / 2 := by dsimp [K_PR]; nlinarith
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-1)).le
          have hrew : Real.exp (-1) * ((Real.exp 1) ^ 2 * 1024) = Real.exp 1 * 1024 := by
            calc Real.exp (-1) * ((Real.exp 1) ^ 2 * 1024)
                = (Real.exp (-1) * Real.exp 1) * (Real.exp 1 * 1024) := by ring
              _ = Real.exp 1 * 1024 := by rw [hexp_inv, one_mul]
          linarith
        calc Real.exp 1 * ((d * A.card : ℕ) : ℝ) ^ 2
            ≤ Real.exp 1 * (1024 * (d : ℝ) ^ 2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hda2 (Real.exp_pos 1).le
          _ = (Real.exp 1 * 1024) * ((d : ℝ) ^ 2 * (k : ℝ)) := by ring
          _ ≤ (Real.exp (-1) * (K_PR / 2)) * ((d : ℝ) ^ 2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = Real.exp (-1) * ((K_PR / 2) * (d : ℝ) ^ 2 * (k : ℝ)) := by ring
          _ ≤ Real.exp (-1) * (((k - A.card : ℕ) : ℝ) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
      calc _ ≤ M * ((Real.exp 1 * ((d * A.card : ℕ) : ℝ) ^ 2) / (((k - A.card : ℕ) : ℝ) * (l : ℝ))) ^ l := hcnt
        _ ≤ M * (Real.exp (-1)) ^ l :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase l) hM_pos.le
        _ = M * Real.exp (-(l : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    -- Count |SmallA| ≤ ∑_{a=1}^{⌊32 s⌋} k^a ≤ 32 s * k^{32 s} ≤ exp(34 s log k)
    have hSmallA_card : (SmallA.card : ℝ) ≤ Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
      set m0 := Nat.floor (32 * Real.sqrt (k : ℝ))
      have hm0_le : (m0 : ℝ) ≤ 32 * Real.sqrt (k : ℝ) := Nat.floor_le (by positivity)
      have hsubA : SmallA ⊆ (Finset.Icc 1 m0).biUnion fun a => (Finset.univ : Finset (Fin k)).powersetCard a := by
        intro A hA
        obtain ⟨hAne, hAs⟩ := (Finset.mem_filter.mp hA).2
        refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hAne, Nat.le_floor hAs⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      have hcard_le : (SmallA.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 m0, (k : ℝ) ^ a := by
        have h0 : (SmallA.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 m0,
            (((Finset.univ : Finset (Fin k)).powersetCard a).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsubA).trans Finset.card_biUnion_le
        exact h0.trans (Finset.sum_le_sum fun a _ => hcard_ps a)
      have h1 : ∑ a ∈ Finset.Icc 1 m0, (k : ℝ) ^ a ≤ (m0 : ℝ) * (k : ℝ) ^ m0 := by
        calc ∑ a ∈ Finset.Icc 1 m0, (k : ℝ) ^ a
            ≤ ∑ _a ∈ Finset.Icc 1 m0, (k : ℝ) ^ m0 :=
              Finset.sum_le_sum fun a ha => pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (Finset.mem_Icc.mp ha).2
          _ = ((Finset.Icc 1 m0).card : ℝ) * (k : ℝ) ^ m0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (m0 : ℝ) * (k : ℝ) ^ m0 := by simp
      have hm0_exp : (m0 : ℝ) ≤ Real.exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
        calc (m0 : ℝ) ≤ 32 * Real.sqrt (k : ℝ) := hm0_le
          _ ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by nlinarith
          _ ≤ Real.exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
              linarith [Real.add_one_le_exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ))]
      have hkm0 : (k : ℝ) ^ m0 ≤ Real.exp (32 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
        have hkb : (k : ℝ) ^ m0 = Real.exp ((m0 : ℝ) * Real.log (k : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hkR]
        rw [hkb]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm0_le hlogk_pos.le)
      calc (SmallA.card : ℝ)
          ≤ (m0 : ℝ) * (k : ℝ) ^ m0 := hcard_le.trans h1
        _ ≤ Real.exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * Real.exp (32 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul hm0_exp hkm0 (by positivity) (by positivity)
        _ = Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hbi : (BadP2a.card : ℝ) ≤ (SmallA.card : ℝ) * (M * Real.exp (-(l : ℝ))) := by
      have h0 : (BadP2a.card : ℝ) ≤ ∑ A ∈ SmallA,
          ((Ω.filter fun ω => l ≤ d * A.card - (neighborhood ω A).card).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc (BadP2a.card : ℝ)
          ≤ ∑ _A ∈ SmallA, (M * Real.exp (-(l : ℝ))) := h0.trans (Finset.sum_le_sum hA_bd)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hexp_le : Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * Real.exp (-(l : ℝ)) ≤ 1 / 16 := by
      rw [← Real.exp_add]
      have hl_s : K_PR * (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤ (l : ℝ) := by
        dsimp [K_PR] at hl_ge ⊢; nlinarith [sq_nonneg (d : ℝ)]
      have hneg : 34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) + -(l : ℝ) ≤ -4 := by
        dsimp [K_PR] at hl_s; nlinarith
      calc Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) + -(l : ℝ))
          ≤ Real.exp (-4) := Real.exp_le_exp.mpr hneg
        _ ≤ 1 / 16 := by
            rw [Real.exp_neg, show (1 : ℝ) / 16 = (16 : ℝ)⁻¹ by norm_num]
            refine inv_anti₀ (by norm_num) ?_
            have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            have h24 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he_gt2.le 4
            rw [h4]; linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    calc (BadP2a.card : ℝ)
        ≤ Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * (M * Real.exp (-(l : ℝ))) :=
          hbi.trans (mul_le_mul_of_nonneg_right hSmallA_card (by positivity))
      _ = M * (Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * Real.exp (-(l : ℝ))) := by ring
      _ ≤ M * (1 / 16) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
      _ = (1 / 16 : ℝ) * M := by ring
  -- 4. BadP2b ≤ M / 16
  have hP2b_bd : (BadP2b.card : ℝ) ≤ (1 / 16 : ℝ) * M := by
    let SmallA := Finset.univ.filter fun A : Finset (Fin k) =>
      A.Nonempty ∧ (A.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ)
    let NonEmptyB := Finset.univ.filter fun B : Finset (Fin k) => B.Nonempty
    let Pairs := (SmallA ×ˢ NonEmptyB).filter fun AB => Disjoint AB.1 AB.2
    have hsub : BadP2b ⊆ Pairs.biUnion fun AB =>
        Ω.filter fun ω =>
          Nat.ceil (K_PR * ((d : ℝ) ^ 2 * (AB.2.card : ℝ) / Real.sqrt (k : ℝ) +
            (Real.sqrt (k : ℝ) + (AB.2.card : ℝ)) * Real.log (k : ℝ))) ≤
            edgeCount ω AB.2 (neighborhood ω AB.1) := by
      intro ω hω
      have hnot := (Finset.mem_filter.mp hω).2
      push Not at hnot
      obtain ⟨A, B, hAne, hAs, hdisj, hgt⟩ := hnot
      have hBne : B.Nonempty := by
        by_contra hBe
        rw [Finset.not_nonempty_iff_eq_empty] at hBe
        subst hBe
        have h0 : (edgeCount ω ∅ (neighborhood ω A) : ℝ) = 0 := by simp [edgeCount]
        have hrhs : 0 ≤ K_PR * ((d : ℝ) ^ 2 * ((∅ : Finset (Fin k)).card : ℝ) / Real.sqrt (k : ℝ) +
            (Real.sqrt (k : ℝ) + ((∅ : Finset (Fin k)).card : ℝ)) * Real.log (k : ℝ)) := by
          dsimp [K_PR]; positivity
        linarith
      refine Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAne, hAs⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne⟩⟩, hdisj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.ceil_le.mpr hgt.le⟩⟩
    have hpair_bd (A B : Finset (Fin k)) (hA : A ∈ SmallA) (hB : B ∈ NonEmptyB) (hdisj : Disjoint A B) :
        ((Ω.filter fun ω =>
          Nat.ceil (K_PR * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ) +
            (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ))) ≤
            edgeCount ω B (neighborhood ω A)).card : ℝ) ≤
          M * Real.exp (-(100 * (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ))) := by
      obtain ⟨_, hAs⟩ := (Finset.mem_filter.mp hA).2
      have hBne := (Finset.mem_filter.mp hB).2
      have hAk : A.card < k := by
        have : (A.card : ℝ) < (k : ℝ) := by nlinarith [Real.sq_sqrt hkR.le]
        exact_mod_cast this
      set l := Nat.ceil (K_PR * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ) +
        (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ)))
      have hl_ge : K_PR * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ) +
          (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ)) ≤ (l : ℝ) := Nat.le_ceil _
      have hl1 : 1 ≤ l := by
        have : (1 : ℝ) ≤ (l : ℝ) := by
          dsimp [K_PR] at hl_ge
          have : 0 ≤ (d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ) := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) B.card]
        exact_mod_cast this
      have hcnt := card_omega_disj_nbhd_ge (d := d) A B hdisj hAk l hl1
      have hka_ge : (k : ℝ) / 2 ≤ ((k - A.card : ℕ) : ℝ) := by
        rw [Nat.cast_sub hAk.le]; nlinarith [Real.sq_sqrt hkR.le]
      have hka_pos : (0 : ℝ) < ((k - A.card : ℕ) : ℝ) := by linarith
      have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
      have hbase : (Real.exp 1 * (d : ℝ) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) /
          (((k - A.card : ℕ) : ℝ) * (l : ℝ)) ≤ Real.exp (-1) := by
        rw [div_le_iff₀ (mul_pos hka_pos hl_pos)]
        have hl_d2b : K_PR * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ)) ≤ (l : ℝ) := by
          have : 0 ≤ (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ) := by positivity
          dsimp [K_PR] at hl_ge ⊢; linarith
        have hden : (K_PR / 2) * (d : ℝ) ^ 2 * (B.card : ℝ) * Real.sqrt (k : ℝ) ≤
            ((k - A.card : ℕ) : ℝ) * (l : ℝ) := by
          have hmul := mul_le_mul hka_ge hl_d2b (by dsimp [K_PR]; positivity) hka_pos.le
          have hrew : (k : ℝ) / 2 * (K_PR * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ))) =
              (K_PR / 2) * (d : ℝ) ^ 2 * (B.card : ℝ) * Real.sqrt (k : ℝ) := by
            have hdiv : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
              rw [div_eq_iff hs_pos.ne']; exact (Real.mul_self_sqrt hkR.le).symm
            calc (k : ℝ) / 2 * (K_PR * ((d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ)))
                = (K_PR / 2) * (d : ℝ) ^ 2 * (B.card : ℝ) * ((k : ℝ) / Real.sqrt (k : ℝ)) := by ring
              _ = (K_PR / 2) * (d : ℝ) ^ 2 * (B.card : ℝ) * Real.sqrt (k : ℝ) := by rw [hdiv]
          linarith
        have hconst : Real.exp 1 * 32 ≤ Real.exp (-1) * (K_PR / 2) := by
          have hexp_inv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
          have h1 : (Real.exp 1) ^ 2 * 32 ≤ K_PR / 2 := by dsimp [K_PR]; nlinarith
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-1)).le
          have hrew : Real.exp (-1) * ((Real.exp 1) ^ 2 * 32) = Real.exp 1 * 32 := by
            calc Real.exp (-1) * ((Real.exp 1) ^ 2 * 32)
                = (Real.exp (-1) * Real.exp 1) * (Real.exp 1 * 32) := by ring
              _ = Real.exp 1 * 32 := by rw [hexp_inv, one_mul]
          linarith
        calc Real.exp 1 * (d : ℝ) ^ 2 * (A.card : ℝ) * (B.card : ℝ)
            ≤ Real.exp 1 * (d : ℝ) ^ 2 * (32 * Real.sqrt (k : ℝ)) * (B.card : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hAs (by positivity : (0 : ℝ) ≤ Real.exp 1 * (d : ℝ) ^ 2)
              exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ = (Real.exp 1 * 32) * ((d : ℝ) ^ 2 * (B.card : ℝ) * Real.sqrt (k : ℝ)) := by ring
          _ ≤ (Real.exp (-1) * (K_PR / 2)) * ((d : ℝ) ^ 2 * (B.card : ℝ) * Real.sqrt (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = Real.exp (-1) * ((K_PR / 2) * (d : ℝ) ^ 2 * (B.card : ℝ) * Real.sqrt (k : ℝ)) := by ring
          _ ≤ Real.exp (-1) * (((k - A.card : ℕ) : ℝ) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
      have hpow : (Real.exp (-1)) ^ l ≤ Real.exp (-(100 * (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ))) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hl_sb : 100 * (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ) ≤ (l : ℝ) := by
          have : 0 ≤ (d : ℝ) ^ 2 * (B.card : ℝ) / Real.sqrt (k : ℝ) := by positivity
          dsimp [K_PR] at hl_ge; nlinarith [Nat.cast_nonneg (α := ℝ) B.card]
        linarith
      exact hcnt.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hbase l).trans hpow) hM_pos.le)
    -- Bound |SmallA| ≤ exp(33 s log k), and ∑_{B ≠ ∅} exp(-100 |B| log k) ≤ ∑_{b=1}^k k^b k^{-100 b} ≤ 2 / k^99
    have hSmallA_card : (SmallA.card : ℝ) ≤ Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
      set m0 := Nat.floor (32 * Real.sqrt (k : ℝ))
      have hm0_le : (m0 : ℝ) ≤ 32 * Real.sqrt (k : ℝ) := Nat.floor_le (by positivity)
      have hsubA : SmallA ⊆ (Finset.Icc 1 m0).biUnion fun a => (Finset.univ : Finset (Fin k)).powersetCard a := by
        intro A hA
        obtain ⟨hAne, hAs⟩ := (Finset.mem_filter.mp hA).2
        refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hAne, Nat.le_floor hAs⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      have hcard_le : (SmallA.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 m0, (k : ℝ) ^ a := by
        have h0 : (SmallA.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 m0,
            (((Finset.univ : Finset (Fin k)).powersetCard a).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsubA).trans Finset.card_biUnion_le
        exact h0.trans (Finset.sum_le_sum fun a _ => hcard_ps a)
      have h1 : ∑ a ∈ Finset.Icc 1 m0, (k : ℝ) ^ a ≤ (m0 : ℝ) * (k : ℝ) ^ m0 := by
        calc ∑ a ∈ Finset.Icc 1 m0, (k : ℝ) ^ a
            ≤ ∑ _a ∈ Finset.Icc 1 m0, (k : ℝ) ^ m0 :=
              Finset.sum_le_sum fun a ha => pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (Finset.mem_Icc.mp ha).2
          _ = (m0 : ℝ) * (k : ℝ) ^ m0 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hm0_exp : (m0 : ℝ) ≤ Real.exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
        calc (m0 : ℝ) ≤ 32 * Real.sqrt (k : ℝ) := hm0_le
          _ ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by nlinarith
          _ ≤ Real.exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
              linarith [Real.add_one_le_exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ))]
      have hkm0 : (k : ℝ) ^ m0 ≤ Real.exp (32 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
        have hkb : (k : ℝ) ^ m0 = Real.exp ((m0 : ℝ) * Real.log (k : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hkR]
        rw [hkb]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm0_le hlogk_pos.le)
      calc (SmallA.card : ℝ) ≤ (m0 : ℝ) * (k : ℝ) ^ m0 := hcard_le.trans h1
        _ ≤ Real.exp (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * Real.exp (32 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul hm0_exp hkm0 (by positivity) (by positivity)
        _ = Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hsumB : ∑ B ∈ NonEmptyB, Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ))) ≤ 1 := by
      have hB_fib' : ∑ B ∈ NonEmptyB, Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ))) =
          ∑ b ∈ Finset.Icc 1 k, ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard b,
            Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ))) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext B
          simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, NonEmptyB, Finset.mem_filter, Finset.mem_univ]
          constructor
          · intro h; exact ⟨B.card, ⟨Finset.card_pos.mpr h, (Finset.card_le_univ B).trans_eq (Fintype.card_fin k)⟩, rfl⟩
          · rintro ⟨b, ⟨hb1, _⟩, hcard⟩; exact Finset.card_pos.mp (by omega)
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro B h1 h2
          exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hB_fib']
      have hterm (b : ℕ) (hb : b ∈ Finset.Icc 1 k) :
          ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard b,
            Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ))) ≤ 1 / (k : ℝ) := by
        have hcongr : ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard b,
            Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ))) =
            (((Finset.univ : Finset (Fin k)).powersetCard b).card : ℝ) *
              Real.exp (-(100 * (b : ℝ) * Real.log (k : ℝ))) := by
          rw [Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have heq : (k : ℝ) ^ b * Real.exp (-(100 * (b : ℝ) * Real.log (k : ℝ))) =
            Real.exp (-(99 * (b : ℝ) * Real.log (k : ℝ))) := by
          have hkb : (k : ℝ) ^ b = Real.exp ((b : ℝ) * Real.log (k : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log hkR]
          rw [hkb, ← Real.exp_add]; congr 1; ring
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hb).1
        calc (((Finset.univ : Finset (Fin k)).powersetCard b).card : ℝ) *
              Real.exp (-(100 * (b : ℝ) * Real.log (k : ℝ)))
            ≤ (k : ℝ) ^ b * Real.exp (-(100 * (b : ℝ) * Real.log (k : ℝ))) :=
              mul_le_mul_of_nonneg_right (hcard_ps b) (by positivity)
          _ = Real.exp (-(99 * (b : ℝ) * Real.log (k : ℝ))) := heq
          _ ≤ Real.exp (-Real.log (k : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = 1 / (k : ℝ) := by rw [Real.exp_neg, Real.exp_log hkR, one_div]
      calc ∑ b ∈ Finset.Icc 1 k, ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard b,
              Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ)))
          ≤ ∑ _b ∈ Finset.Icc 1 k, (1 / (k : ℝ)) := Finset.sum_le_sum hterm
        _ = (k : ℝ) * (1 / (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := mul_one_div_cancel hkR.ne'
    have hbi : (BadP2b.card : ℝ) ≤
        M * (SmallA.card : ℝ) * Real.exp (-(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ))) *
          ∑ B ∈ NonEmptyB, Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ))) := by
      have h0 : (BadP2b.card : ℝ) ≤ ∑ AB ∈ Pairs,
          M * Real.exp (-(100 * (Real.sqrt (k : ℝ) + (AB.2.card : ℝ)) * Real.log (k : ℝ))) := by
        have hbi' : (BadP2b.card : ℝ) ≤ ∑ AB ∈ Pairs,
            ((Ω.filter fun ω =>
              Nat.ceil (K_PR * ((d : ℝ) ^ 2 * (AB.2.card : ℝ) / Real.sqrt (k : ℝ) +
                (Real.sqrt (k : ℝ) + (AB.2.card : ℝ)) * Real.log (k : ℝ))) ≤
                edgeCount ω AB.2 (neighborhood ω AB.1)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        refine hbi'.trans (Finset.sum_le_sum fun AB hAB => ?_)
        have hf := Finset.mem_filter.mp hAB
        have hp := Finset.mem_product.mp hf.1
        exact hpair_bd AB.1 AB.2 hp.1 hp.2 hf.2
      have h1 : ∑ AB ∈ Pairs,
            M * Real.exp (-(100 * (Real.sqrt (k : ℝ) + (AB.2.card : ℝ)) * Real.log (k : ℝ))) ≤
          ∑ AB ∈ SmallA ×ˢ NonEmptyB,
            M * Real.exp (-(100 * (Real.sqrt (k : ℝ) + (AB.2.card : ℝ)) * Real.log (k : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      refine (h0.trans h1).trans_eq ?_
      rw [Finset.sum_product]
      have hsplit (B : Finset (Fin k)) :
          M * Real.exp (-(100 * (Real.sqrt (k : ℝ) + (B.card : ℝ)) * Real.log (k : ℝ))) =
            (M * Real.exp (-(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)))) *
              Real.exp (-(100 * (B.card : ℝ) * Real.log (k : ℝ))) := by
        symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hexp_le : Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) *
        Real.exp (-(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ))) ≤ 1 / 16 := by
      rw [← Real.exp_add]
      calc Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) + -(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)))
          ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ 1 / 16 := by
            rw [Real.exp_neg, show (1 : ℝ) / 16 = (16 : ℝ)⁻¹ by norm_num]
            refine inv_anti₀ (by norm_num) ?_
            have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            have h24 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he_gt2.le 4
            rw [h4]; linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    calc (BadP2b.card : ℝ)
        ≤ M * (SmallA.card : ℝ) * Real.exp (-(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ))) * 1 :=
          hbi.trans (mul_le_mul_of_nonneg_left hsumB (by positivity))
      _ ≤ M * Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) *
            Real.exp (-(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ))) * 1 := by
            have h1 := mul_le_mul_of_nonneg_left hSmallA_card hM_pos.le
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)))).le
            exact mul_le_mul_of_nonneg_right h2 (by norm_num)
      _ = M * (Real.exp (34 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) *
            Real.exp (-(100 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)))) := by ring
      _ ≤ M * (1 / 16) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
      _ = (1 / 16 : ℝ) * M := by ring
  -- 5. BadP3 ≤ M / 16
  have hP3_bd : (BadP3.card : ℝ) ≤ (1 / 16 : ℝ) * M := by
    -- Dyadic indices r with 64 ≤ 2^r ≤ √d: certainly r < k (in fact r ≤ k)
    let GoodR := (Finset.range (k + 1)).filter fun r =>
      (64 : ℝ) ≤ (2 : ℝ) ^ r ∧ (2 : ℝ) ^ r ≤ Real.sqrt (d : ℝ)
    have hsub : BadP3 ⊆ GoodR.biUnion fun r =>
        ((Finset.univ : Finset (Fin k)).powerset.filter fun A =>
          A.Nonempty ∧ (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊).biUnion fun A =>
        (Finset.univ : Finset (Fin k)).powerset.biUnion fun B =>
          Ω.filter fun ω =>
            Nat.ceil (((2 : ℝ) ^ r * (B.card : ℝ)) / 8 +
              K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
              K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r) ≤ edgeCount ω A B := by
      intro ω hω
      have hnot := (Finset.mem_filter.mp hω).2
      push Not at hnot
      obtain ⟨r, hr64, hrd, A, B, hAne, hA_le, hgt⟩ := hnot
      have hr_lt : r < k + 1 := by
        have h2r_lt : (2 : ℝ) ^ r < (k : ℝ) := by
          have hd_le_k : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdk.le
          have hsq : Real.sqrt (d : ℝ) < (k : ℝ) := by
            calc Real.sqrt (d : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hd_le_k
              _ < (k : ℝ) := by nlinarith [Real.sq_sqrt hkR.le]
          linarith
        have hr_lt_k : (r : ℝ) < (k : ℝ) := lt_trans (by exact_mod_cast Nat.lt_two_pow_self (n := r)) h2r_lt
        have : r < k := by exact_mod_cast hr_lt_k
        omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr64, hrd⟩,
        Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hAne, hA_le⟩,
          Finset.mem_biUnion.mpr ⟨B, Finset.mem_powerset.mpr (Finset.subset_univ _),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.ceil_le.mpr hgt.le⟩⟩⟩⟩
    -- Define ρ = 24 * e * d / √k ≤ 1/4
    set ρ : ℝ := 24 * Real.exp 1 * (d : ℝ) / Real.sqrt (k : ℝ)
    have hρ_pos : 0 < ρ := by positivity
    have hρ_le : ρ ≤ 1 / 4 := by
      dsimp [ρ]
      rw [div_le_iff₀ hs_pos]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 9600 * Real.exp 1)).mp hd_ub
      linarith
    have hlog_inv_ρ : 1 ≤ Real.log (1 / ρ) := by
      have h4 : (4 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ_pos]; linarith
      have he4 : Real.exp 1 ≤ 1 / ρ := le_trans (by linarith) h4
      exact (Real.le_log_iff_exp_le (by positivity)).mpr he4
    -- For fixed r ∈ GoodR and A, sum over all B ⊆ Fin k!
    have hfor_rA (r : ℕ) (hr : r ∈ GoodR) (A : Finset (Fin k))
        (hAne : A.Nonempty) (hA_le : (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊) :
        ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset,
          ((Ω.filter fun ω =>
            Nat.ceil (((2 : ℝ) ^ r * (B.card : ℝ)) / 8 +
              K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
              K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r) ≤ edgeCount ω A B).card : ℝ) ≤
          M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
      set u : ℝ := (2 : ℝ) ^ r
      have hu64 : 64 ≤ u := (Finset.mem_filter.mp hr).2.1
      have hu_pos : 0 < u := by linarith
      have ha_le_3us : (A.card : ℝ) ≤ 3 * u * Real.sqrt (k : ℝ) := by
        have hceil : (⌈2 * u * Real.sqrt (k : ℝ)⌉₊ : ℝ) < 2 * u * Real.sqrt (k : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1_le : 1 ≤ u * Real.sqrt (k : ℝ) := by nlinarith
        linarith
      -- Pointwise bound for each B: ≤ M * ρ^l
      have hptB (B : Finset (Fin k)) :
          ((Ω.filter fun ω =>
            Nat.ceil ((u * (B.card : ℝ)) / 8 +
              K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
              K_PR * (d : ℝ) ^ 2 / u) ≤ edgeCount ω A B).card : ℝ) ≤
            M * Real.exp (-((u * (B.card : ℝ)) / 8 +
              K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
              K_PR * (d : ℝ) ^ 2 / u) * Real.log (1 / ρ)) := by
        set l := Nat.ceil ((u * (B.card : ℝ)) / 8 +
          K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) + K_PR * (d : ℝ) ^ 2 / u)
        have hl_ge : (u * (B.card : ℝ)) / 8 + K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
            K_PR * (d : ℝ) ^ 2 / u ≤ (l : ℝ) := Nat.le_ceil _
        have hl1 : 1 ≤ l := by
          have : (1 : ℝ) ≤ (l : ℝ) := by
            dsimp [K_PR] at hl_ge
            have : 0 ≤ (u * (B.card : ℝ)) / 8 := by positivity
            have : 0 ≤ K_PR * (d : ℝ) ^ 2 / u := by dsimp [K_PR]; positivity
            have h3 : (1 : ℝ) ≤ 100000 * (1 + (A.card : ℝ)) * Real.log (k : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
            dsimp [K_PR] at hl_ge this ⊢; linarith
          exact_mod_cast this
        have hcnt := card_omega_edgeCount_ge (d := d) hk_pos A B l hl1
        have hbase : (Real.exp 1 * (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)) / ((k : ℝ) * (l : ℝ)) ≤ ρ := by
          by_cases hB0 : B.card = 0
          · simp [hB0]; exact hρ_pos.le
          · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
            have hl_ge_ub : u * (B.card : ℝ) / 8 ≤ (l : ℝ) := by
              have : 0 ≤ K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) := by dsimp [K_PR]; positivity
              have : 0 ≤ K_PR * (d : ℝ) ^ 2 / u := by dsimp [K_PR]; positivity
              linarith
            rw [div_le_iff₀ (by positivity)]
            have hks : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := (Real.mul_self_sqrt hkR.le).symm
            calc Real.exp 1 * (d : ℝ) * (A.card : ℝ) * (B.card : ℝ)
                ≤ Real.exp 1 * (d : ℝ) * (3 * u * Real.sqrt (k : ℝ)) * (B.card : ℝ) := by
                  have h1 := mul_le_mul_of_nonneg_left ha_le_3us (by positivity : (0 : ℝ) ≤ Real.exp 1 * (d : ℝ))
                  exact mul_le_mul_of_nonneg_right h1 hBpos.le
              _ = ρ * ((k : ℝ) * (u * (B.card : ℝ) / 8)) := by
                  have hdiv : Real.sqrt (k : ℝ) = (k : ℝ) / Real.sqrt (k : ℝ) := by
                    rw [eq_div_iff hs_pos.ne']; exact Real.mul_self_sqrt hkR.le
                  rw [hdiv]; dsimp [ρ]; ring
              _ ≤ ρ * ((k : ℝ) * (l : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl_ge_ub hkR.le) hρ_pos.le
        have hpow : ρ ^ l ≤ Real.exp (-((u * (B.card : ℝ)) / 8 +
            K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
            K_PR * (d : ℝ) ^ 2 / u) * Real.log (1 / ρ)) := by
          have hρ_eq : ρ ^ l = Real.exp (-(l : ℝ) * Real.log (1 / ρ)) := by
            rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow, inv_inv]
          rw [hρ_eq]
          apply Real.exp_le_exp.mpr
          nlinarith [hlog_inv_ρ]
        exact hcnt.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hbase l).trans hpow) hM_pos.le)
      -- Sum over all B ⊆ Fin k: ∑_B exp(-(u |B| / 8) log(1/ρ)) = (1 + ρ^{u/8})^k ≤ exp(k ρ^{u/8})
      set q : ℝ := Real.exp (-(u / 8) * Real.log (1 / ρ))
      have hq_pos : 0 < q := Real.exp_pos _
      have hsum_q : ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset, q ^ B.card = (1 + q) ^ k := by
        have h2 : ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset, q ^ B.card =
            ∑ m ∈ Finset.range (k + 1), ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard m, q ^ B.card := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext B
            simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_powersetCard, true_and]
            constructor
            · intro _; exact ⟨B.card, Nat.lt_succ_of_le ((Finset.card_le_univ B).trans_eq (Fintype.card_fin k)), rfl⟩
            · intro _; trivial
          · intro m₁ _ m₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro B h1 h2
            exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
        rw [h2]
        have hterm (m : ℕ) : ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard m, q ^ B.card =
            q ^ m * (1 : ℝ) ^ (k - m) * (Nat.choose k m : ℝ) := by
          have hcongr : ∑ B ∈ (Finset.univ : Finset (Fin k)).powersetCard m, q ^ B.card =
              ∑ _B ∈ (Finset.univ : Finset (Fin k)).powersetCard m, q ^ m :=
            Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]
          rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, one_pow, mul_one, mul_comm]
        simp_rw [hterm]
        rw [← add_pow q 1 k, add_comm]
      have h1q_le : (1 + q) ^ k ≤ Real.exp ((k : ℝ) * q) := by
        calc (1 + q) ^ k ≤ (Real.exp q) ^ k := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp q]) k
          _ = Real.exp ((k : ℝ) * q) := by rw [← Real.exp_nat_mul]
      -- Bound k * q ≤ 5 * (24 * e)^2 * d^2 / u ≤ K_PR * d^2 / u * log(1/ρ)
      have hkq_le : (k : ℝ) * q ≤ K_PR * (d : ℝ) ^ 2 / u * Real.log (1 / ρ) := by
        -- k * q = s² * ρ² * exp(-(u/8 - 2) * log(1/ρ)) = (24 e)² d² * exp(-(u/8 - 2) * log(1/ρ))
        have hq_split : (k : ℝ) * q = (24 * Real.exp 1) ^ 2 * (d : ℝ) ^ 2 *
            Real.exp (-((u / 8 - 2) * Real.log (1 / ρ))) := by
          have hks : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := (Real.mul_self_sqrt hkR.le).symm
          have hρ2 : Real.exp (-(2 * Real.log (1 / ρ))) = ρ ^ 2 := by
            rw [Real.exp_neg, show 2 * Real.log (1 / ρ) = ((2 : ℕ) : ℝ) * Real.log (1 / ρ) by norm_num,
              Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow, inv_inv]
          have h1 : q = ρ ^ 2 * Real.exp (-((u / 8 - 2) * Real.log (1 / ρ))) := by
            rw [← hρ2, ← Real.exp_add]; dsimp [q]; congr 1; ring
          rw [h1]
          have h2 : (k : ℝ) * ρ ^ 2 = (24 * Real.exp 1) ^ 2 * (d : ℝ) ^ 2 := by
            dsimp [ρ]; rw [div_pow, Real.sq_sqrt hkR.le]; field_simp [hkR.ne']
          calc (k : ℝ) * (ρ ^ 2 * Real.exp (-((u / 8 - 2) * Real.log (1 / ρ))))
              = ((k : ℝ) * ρ ^ 2) * Real.exp (-((u / 8 - 2) * Real.log (1 / ρ))) := by ring
            _ = _ := by rw [h2]
        rw [hq_split]
        -- Since u ≥ 64, (u/8 - 2) * log(1/ρ) ≥ u/16, so exp(-((u/8 - 2) log(1/ρ))) ≤ exp(-u/16) ≤ 16 / u
        have hexp_inv_u : Real.exp (-((u / 8 - 2) * Real.log (1 / ρ))) ≤ 16 / u := by
          have h1 : u / 16 ≤ (u / 8 - 2) * Real.log (1 / ρ) := by nlinarith [hlog_inv_ρ]
          calc Real.exp (-((u / 8 - 2) * Real.log (1 / ρ)))
              ≤ Real.exp (-(u / 16)) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp (u / 16))⁻¹ := Real.exp_neg _
            _ ≤ (u / 16)⁻¹ := inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (u / 16)])
            _ = 16 / u := by field_simp [hu_pos.ne']
        have hconst : (24 * Real.exp 1) ^ 2 * 16 ≤ K_PR := by
          dsimp [K_PR]; nlinarith
        calc (24 * Real.exp 1) ^ 2 * (d : ℝ) ^ 2 * Real.exp (-((u / 8 - 2) * Real.log (1 / ρ)))
            ≤ (24 * Real.exp 1) ^ 2 * (d : ℝ) ^ 2 * (16 / u) :=
              mul_le_mul_of_nonneg_left hexp_inv_u (by positivity)
          _ = ((24 * Real.exp 1) ^ 2 * 16) * ((d : ℝ) ^ 2 / u) := by ring
          _ ≤ K_PR * ((d : ℝ) ^ 2 / u) := mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = (K_PR * (d : ℝ) ^ 2 / u) * 1 := by ring
          _ ≤ (K_PR * (d : ℝ) ^ 2 / u) * Real.log (1 / ρ) :=
              mul_le_mul_of_nonneg_left hlog_inv_ρ (by dsimp [K_PR]; positivity)
      -- Combine!
      calc ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset,
            ((Ω.filter fun ω =>
              Nat.ceil ((u * (B.card : ℝ)) / 8 +
                K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
                K_PR * (d : ℝ) ^ 2 / u) ≤ edgeCount ω A B).card : ℝ)
          ≤ ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset,
              M * Real.exp (-((u * (B.card : ℝ)) / 8 +
                K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
                K_PR * (d : ℝ) ^ 2 / u) * Real.log (1 / ρ)) := Finset.sum_le_sum fun B _ => hptB B
        _ = M * Real.exp (-(K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) + K_PR * (d : ℝ) ^ 2 / u) * Real.log (1 / ρ)) *
              ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset, q ^ B.card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => ?_
            have hqB : q ^ B.card = Real.exp (-((u * (B.card : ℝ)) / 8) * Real.log (1 / ρ)) := by
              dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
            symm; rw [hqB, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ M * Real.exp (-(K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) + K_PR * (d : ℝ) ^ 2 / u) * Real.log (1 / ρ)) *
              Real.exp ((k : ℝ) * q) := by
            rw [hsum_q]; exact mul_le_mul_of_nonneg_left h1q_le (by positivity)
        _ = M * Real.exp (-(K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ)) * Real.log (1 / ρ) +
              ((k : ℝ) * q - K_PR * (d : ℝ) ^ 2 / u * Real.log (1 / ρ))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ M * Real.exp (-((A.card + 3 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hM_pos.le
            apply Real.exp_le_exp.mpr
            have h1 : (A.card + 3 : ℕ) ≤ 3 * (1 + A.card) := by omega
            have h1R : ((A.card + 3 : ℕ) : ℝ) ≤ 3 * (1 + (A.card : ℝ)) := by exact_mod_cast h1
            have hpos_t : 0 ≤ (1 + (A.card : ℝ)) * Real.log (k : ℝ) := by positivity
            dsimp [K_PR] at hkq_le ⊢
            nlinarith [hlog_inv_ρ, hpos_t, hkq_le, h1R]
        _ = M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
            rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hkR,
              show A.card + 3 = (A.card + 1) + 2 by omega, pow_add, mul_inv, mul_assoc]
    -- Now sum over r ∈ GoodR (at most k + 1 values) and A (grouped by size a ∈ Icc 1 k)
    have hbi : (BadP3.card : ℝ) ≤
        ∑ r ∈ GoodR, ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A =>
            A.Nonempty ∧ (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊),
          M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
      have h0 : (BadP3.card : ℝ) ≤
          ∑ r ∈ GoodR, ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A =>
              A.Nonempty ∧ (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊),
            ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset,
              ((Ω.filter fun ω =>
                Nat.ceil (((2 : ℝ) ^ r * (B.card : ℝ)) / 8 +
                  K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
                  K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r) ≤ edgeCount ω A B).card : ℝ) := by
        have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have h2 : ∑ r ∈ GoodR,
            ((((Finset.univ : Finset (Fin k)).powerset.filter fun A =>
              A.Nonempty ∧ (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊).biUnion fun A =>
              (Finset.univ : Finset (Fin k)).powerset.biUnion fun B =>
                Ω.filter fun ω =>
                  Nat.ceil (((2 : ℝ) ^ r * (B.card : ℝ)) / 8 +
                    K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
                    K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r) ≤ edgeCount ω A B).card) ≤
            ∑ r ∈ GoodR, ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A =>
              A.Nonempty ∧ (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊),
              ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset,
                (Ω.filter fun ω =>
                  Nat.ceil (((2 : ℝ) ^ r * (B.card : ℝ)) / 8 +
                    K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) +
                    K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r) ≤ edgeCount ω A B).card :=
          Finset.sum_le_sum fun r _ => Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun A _ => Finset.card_biUnion_le)
        exact_mod_cast h1.trans h2
      refine h0.trans (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun A hA => ?_)
      have hAf := (Finset.mem_filter.mp hA).2
      exact hfor_rA r hr A hAf.1 hAf.2
    have hsumA (r : ℕ) :
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A =>
            A.Nonempty ∧ (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊),
          M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ ≤
        M * ((k : ℝ) ^ 2)⁻¹ := by
      have h1 : ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A =>
            A.Nonempty ∧ (A.card : ℝ) ≤ ⌈2 * (2 : ℝ) ^ r * Real.sqrt (k : ℝ)⌉₊),
          M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ ≤
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin k) => A.Nonempty),
          M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.1⟩) fun _ _ _ => by positivity
      refine h1.trans ?_
      have hfib : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin k) => A.Nonempty),
            M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ =
          ∑ a ∈ Finset.Icc 1 k, ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard a,
            M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext A
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
          constructor
          · intro h; exact ⟨A.card, ⟨Finset.card_pos.mpr h, (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)⟩, rfl⟩
          · rintro ⟨a, ⟨ha1, _⟩, hcard⟩; exact Finset.card_pos.mp (by omega)
        · intro a₁ _ a₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro A h1 h2
          exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hfib]
      have hterm (a : ℕ) :
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard a,
            M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ ≤
          M * (k : ℝ)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
        have hcongr : ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard a,
            M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹ =
            (((Finset.univ : Finset (Fin k)).powersetCard a).card : ℝ) *
              (M * ((k : ℝ) ^ (a + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        calc _ ≤ (k : ℝ) ^ a * (M * ((k : ℝ) ^ (a + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_right (hcard_ps a) (by positivity)
          _ = M * (k : ℝ)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
              rw [pow_succ, mul_inv]; field_simp [hkR.ne']
      calc ∑ a ∈ Finset.Icc 1 k, ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard a,
              M * ((k : ℝ) ^ (A.card + 1))⁻¹ * ((k : ℝ) ^ 2)⁻¹
          ≤ ∑ _a ∈ Finset.Icc 1 k, (M * (k : ℝ)⁻¹ * ((k : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum fun a _ => hterm a
        _ = (k : ℝ) * (M * (k : ℝ)⁻¹ * ((k : ℝ) ^ 2)⁻¹) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = M * ((k : ℝ) ^ 2)⁻¹ := by field_simp [hkR.ne']
    have hGoodR_card : (GoodR.card : ℝ) ≤ (k : ℝ) + 1 := by
      have hle : GoodR.card ≤ k + 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      exact_mod_cast hle
    calc (BadP3.card : ℝ)
        ≤ ∑ _r ∈ GoodR, (M * ((k : ℝ) ^ 2)⁻¹) := hbi.trans (Finset.sum_le_sum fun r _ => hsumA r)
      _ = (GoodR.card : ℝ) * (M * ((k : ℝ) ^ 2)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * (M * ((k : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_right hGoodR_card (by positivity)
      _ ≤ (1 / 16 : ℝ) * M := by
          have hk32 : 16 * ((k : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by
            exact_mod_cast (show 16 * (k + 1) ≤ k ^ 2 by nlinarith)
          have hfrac : ((k : ℝ) + 1) * ((k : ℝ) ^ 2)⁻¹ ≤ 1 / 16 := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hkR 2) (by norm_num)]; linarith
          nlinarith
  -- 6. Total bad count (Frob + P1 + P2a + P2b + P3 + transpose copies of P1..P3) < M!
  let BadPR := BadP1 ∪ BadP2a ∪ BadP2b ∪ BadP3
  let BadPR_T := BadPR.image transposeMatch
  have hBadPR_le : (BadPR.card : ℝ) ≤ (1 / 4 : ℝ) * M := by
    have h1 : BadPR.card ≤ BadP1.card + BadP2a.card + BadP2b.card + BadP3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have h1R : (BadPR.card : ℝ) ≤ (BadP1.card : ℝ) + (BadP2a.card : ℝ) + (BadP2b.card : ℝ) + (BadP3.card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hBadPRT_le : (BadPR_T.card : ℝ) ≤ (1 / 4 : ℝ) * M := by
    have h1 : BadPR_T.card ≤ BadPR.card := Finset.card_image_le
    exact (Nat.cast_le.mpr h1).trans hBadPR_le
  let AllBad := BadFrob ∪ BadPR ∪ BadPR_T
  have hAllBad_lt : (AllBad.card : ℝ) < (Ω.card : ℝ) := by
    have h1 : AllBad.card ≤ BadFrob.card + BadPR.card + BadPR_T.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1R : (AllBad.card : ℝ) ≤ (BadFrob.card : ℝ) + (BadPR.card : ℝ) + (BadPR_T.card : ℝ) := by
      exact_mod_cast h1
    rw [hΩ_card]; linarith
  have hGood_ne : (Ω \ AllBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hsub : Ω ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp he
    have hle : (Ω.card : ℝ) ≤ (AllBad.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  obtain ⟨ω, hω⟩ := hGood_ne
  have hnotAll := (Finset.mem_sdiff.mp hω).2
  have hnotFrob : ω ∉ BadFrob := fun h => hnotAll (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnotPR : ω ∉ BadPR := fun h => hnotAll (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnotPRT : ω ∉ BadPR_T := fun h => hnotAll (Finset.mem_union_right _ h)
  have hnotPR_of_T : transposeMatch ω ∉ BadPR := fun h =>
    hnotPRT (Finset.mem_image.mpr ⟨transposeMatch ω, h, transposeMatch_involutive ω⟩)
  have hPR_of_not (ω' : Fin d → Equiv.Perm (Fin k)) (h : ω' ∉ BadPR) : IsPseudorandom K_PR ω' := by
    have h1 : ω' ∉ BadP1 := fun h' => h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h')))
    have h2 : ω' ∉ BadP2a := fun h' => h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
    have h3 : ω' ∉ BadP2b := fun h' => h (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
    have h4 : ω' ∉ BadP3 := fun h' => h (Finset.mem_union_right _ h')
    simp only [BadP1, BadP2a, BadP2b, BadP3, Finset.mem_filter, Finset.mem_univ, true_and, not_not, Ω] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨ω, hPR_of_not ω hnotPR, hPR_of_not (transposeMatch ω) hnotPR_of_T, ?_⟩
  simp only [BadFrob, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Ω] at hnotFrob
  exact hnotFrob

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
