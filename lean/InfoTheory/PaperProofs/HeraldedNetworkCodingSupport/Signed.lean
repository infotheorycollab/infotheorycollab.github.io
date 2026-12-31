import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Signed (field-valued) restrictions for `Q_m`

Over any field `F` containing an element `ρ` of large multiplicative order, the demand tensor of
`Q_m` is a signed restriction of the `K_{2,m}` wire tensor with no catalyst and wire alphabet
`(3m-2)L + 1`, whenever the common label ranges over a set `G ⊆ [0, L]` with no nontrivial
solution of `u_1 + ⋯ + u_{m-1} = (m-1) u_0` (`qnet_signed`).  With Behrend-type sphere sets this
gives signed rate `1` (`qnet_signed_achievable`).
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.Signed

open InfoTheory.PaperProofs.HeraldedNetworkCoding

section Weights

variable {F : Type*} [Field F]

lemma prod_zpow₀ (ρ : F) (hρ : ρ ≠ 0) {ι : Type*} (s : Finset ι) (e : ι → ℤ) :
    ∏ j ∈ s, ρ ^ (e j) = ρ ^ (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hρ]

/-- Vandermonde weights: `∑_τ w_τ ρ^{kτ} = [k = 0]` for `|k| ≤ K`. -/
theorem exists_weights (ρ : F) (hρ : ρ ≠ 0) (K : ℕ)
    (hord : ∀ k : ℕ, 0 < k → k ≤ 2 * K → ρ ^ k ≠ 1) :
    ∃ w : Fin (2 * K + 1) → F, ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ K →
      ∑ τ : Fin (2 * K + 1), w τ * ρ ^ (k * (τ : ℤ)) = if k = 0 then 1 else 0 := by
  classical
  set n := 2 * K + 1 with hn
  let V : Matrix (Fin n) (Fin n) F := Matrix.vandermonde (fun τ : Fin n => ρ ^ (τ : ℕ))
  have hinj : Function.Injective (fun τ : Fin n => ρ ^ (τ : ℕ)) := by
    have key : ∀ a b : Fin n, (a : ℕ) < b → ρ ^ (a : ℕ) ≠ ρ ^ (b : ℕ) := by
      intro a b hab heq
      have h1 : ρ ^ (a : ℕ) * ρ ^ ((b : ℕ) - a) = ρ ^ (a : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, heq]
      have h2 := mul_left_cancel₀ (pow_ne_zero _ hρ) h1
      exact hord ((b : ℕ) - a) (by omega) (by have := b.isLt; omega) h2
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key a b h hab
    · exact key b a h hab.symm
  have hdet : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  let e : Fin n → F := Pi.single (⟨K, by omega⟩ : Fin n) 1
  let w' : Fin n → F := Matrix.vecMul e V⁻¹
  have hw' : Matrix.vecMul w' V = e := by
    simp only [w', Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul V hdet, Matrix.vecMul_one]
  refine ⟨fun τ => w' τ * ρ ^ (K * (τ : ℕ)), fun k hk1 hk2 => ?_⟩
  set j : ℕ := (k + K).toNat with hj
  have hjk : (j : ℤ) = k + K := Int.toNat_of_nonneg (by omega)
  have hjn : j < n := by omega
  have hterm : ∀ τ : Fin n, w' τ * ρ ^ (K * (τ : ℕ)) * ρ ^ (k * (τ : ℤ)) =
      w' τ * V τ ⟨j, hjn⟩ := by
    intro τ
    rw [mul_assoc]
    congr 1
    simp only [V, Matrix.vandermonde_apply]
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hρ, ← zpow_natCast]
    congr 1
    push_cast
    rw [hjk]; ring
  simp_rw [hterm]
  have := congrFun hw' ⟨j, hjn⟩
  simp only [Matrix.vecMul, dotProduct] at this
  rw [this]
  simp only [e]
  by_cases hk0 : k = 0
  · subst hk0
    have : (⟨j, hjn⟩ : Fin n) = ⟨K, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [this]; simp
  · rw [if_neg hk0, Pi.single_apply, if_neg]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

end Weights

/-! ### The offset pattern -/

/-- Offset of wire `j` in the hub patterns: `0`, then `A_0, …, A_{m-3}`, then `-∑ A`. -/
def pat (m : ℕ) (A : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j = 0 then 0 else if j + 1 < m then A (j - 1) else -∑ i ∈ range (m - 2), A i

lemma pat_zero (m : ℕ) (A : ℕ → ℤ) : pat m A 0 = 0 := by simp [pat]

lemma sum_pat (m : ℕ) (hm : 2 ≤ m) (A : ℕ → ℤ) : ∑ j : Fin m, pat m A j = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => pat m A j) m]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [sum_range_succ, sum_range_succ']
  have h1 : ∑ i ∈ range k, pat (k + 2) A (i + 1) = ∑ i ∈ range k, A i := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    simp [pat, show i + 1 + 1 < k + 2 by omega]
  rw [h1]
  simp [pat]

lemma pat_congr (m : ℕ) (A A' : ℕ → ℤ) (h : ∀ i < m - 2, A i = A' i) (j : ℕ) :
    pat m A j = pat m A' j := by
  unfold pat
  split_ifs with h0 h1
  · rfl
  · exact h _ (by omega)
  · rw [sum_congr rfl fun i hi => h i (mem_range.1 hi)]

lemma pat_inj (m : ℕ) (A A' : ℕ → ℤ) (h : ∀ j < m, pat m A j = pat m A' j) :
    ∀ i < m - 2, A i = A' i := by
  intro i hi
  have := h (i + 1) (by omega)
  simpa [pat, show i + 1 + 1 < m by omega] using this

lemma pat_bounds (m L : ℕ) (A : ℕ → ℤ) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ L) (j : ℕ) :
    -(((m - 2 : ℕ) : ℤ) * L) ≤ pat m A j ∧ pat m A j ≤ L := by
  have hL : (0 : ℤ) ≤ L := by positivity
  unfold pat
  split_ifs with h0 h1
  · exact ⟨by nlinarith [Int.natCast_nonneg (m - 2)], hL⟩
  · exact ⟨by nlinarith [Int.natCast_nonneg (m - 2), (hA (j - 1)).1], (hA _).2⟩
  · have hs : ∑ i ∈ range (m - 2), A i ≤ ((m - 2 : ℕ) : ℤ) * L := by
      have := sum_le_card_nsmul (range (m - 2)) A (L : ℤ) (fun i _ => (hA i).2)
      simpa using this
    have hs0 : 0 ≤ ∑ i ∈ range (m - 2), A i := sum_nonneg fun i _ => (hA i).1
    constructor <;> linarith

/-! ### The coefficient pattern of the middle phases -/

/-- Middle vertex `0` carries phase `ρ^{-(m-1) v x}`, the others `ρ^{v x}`. -/
def cf (m : ℕ) (j : ℕ) : ℤ := if j = 0 then 1 - m else 1

lemma sum_cf_mul (m : ℕ) (hm : 0 < m) (a : Fin m → ℤ) :
    ∑ j : Fin m, cf m j * a j = ∑ j, a j - m * a ⟨0, hm⟩ := by
  have : ∀ j : Fin m, cf m j * a j = a j - if j = ⟨0, hm⟩ then (m : ℤ) * a ⟨0, hm⟩ else 0 := by
    intro j
    by_cases hj : j = ⟨0, hm⟩
    · subst hj; simp [cf]; ring
    · have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [cf, this, hj]
  simp_rw [this, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]

/-- `|∑_j a_j - m a_0| ≤ (m-1)L` for `a ∈ [0,L]^m`. -/
lemma cf_sum_bounds (m L : ℕ) (hm : 0 < m) (a : Fin m → ℤ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ L) :
    -(((m - 1 : ℕ) : ℤ) * L) ≤ ∑ j, a j - m * a ⟨0, hm⟩ ∧
      ∑ j, a j - m * a ⟨0, hm⟩ ≤ ((m - 1 : ℕ) : ℤ) * L := by
  have hsplit := (add_sum_erase univ a (mem_univ (⟨0, hm⟩ : Fin m)))
  have hcard : (univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hup : ∑ j ∈ univ.erase (⟨0, hm⟩ : Fin m), a j ≤ ((m - 1 : ℕ) : ℤ) * L := by
    have := sum_le_card_nsmul (univ.erase (⟨0, hm⟩ : Fin m)) a (L : ℤ) (fun i _ => (ha i).2)
    simpa [hcard] using this
  have hlo : 0 ≤ ∑ j ∈ univ.erase (⟨0, hm⟩ : Fin m), a j := sum_nonneg fun i _ => (ha i).1
  have hmc : ((m - 1 : ℕ) : ℤ) = m - 1 := by push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; ring
  rw [← hsplit]
  have h0 := ha ⟨0, hm⟩
  rw [hmc] at hup ⊢
  have : ((m : ℤ) - 1) * a ⟨0, hm⟩ ≤ ((m : ℤ) - 1) * L :=
    mul_le_mul_of_nonneg_left h0.2 (by have : (1 : ℤ) ≤ m := (by exact_mod_cast hm); linarith)
  have : 0 ≤ ((m : ℤ) - 1) * a ⟨0, hm⟩ :=
    mul_nonneg (by have : (1 : ℤ) ≤ m := (by exact_mod_cast hm); linarith) h0.1
  constructor <;> nlinarith

/-! ### The core contraction identity -/

section Core

variable {F : Type*} [Field F]

/-- After the hub sums are pinned, the contraction is the indicator of consistency. -/
theorem core (m L : ℕ) (hm : 3 ≤ m) (G : Finset ℕ) (hG : ∀ x ∈ G, x ≤ L)
    (hsol : ∀ u : Fin m → ℕ, (∀ j, u j ∈ G) → (∑ j : Fin m, u j) = m * u ⟨0, by omega⟩ →
      ∀ j, u j = u ⟨0, by omega⟩)
    (ρ : F) (hρ : ρ ≠ 0) (w : Fin (2 * ((m - 1) * L) + 1) → F)
    (hw : ∀ k : ℤ, -(((m - 1) * L : ℕ) : ℤ) ≤ k → k ≤ ((m - 1) * L : ℕ) →
      ∑ τ : Fin (2 * ((m - 1) * L) + 1), w τ * ρ ^ (k * (τ : ℤ)) = if k = 0 then 1 else 0)
    (A A' : ℕ → ℤ) (u v : Fin m → ℕ) (hu : ∀ j, u j ∈ G) (hv : ∀ j, v j ∈ G) :
    (∑ τ : Fin (2 * ((m - 1) * L) + 1), ∑ σ : Fin (2 * ((m - 1) * L) + L + 1),
      w τ * ∏ j : Fin m,
        ((if (τ : ℤ) + pat m A j - ((σ : ℤ) - L + pat m A' j) = u j then (1 : F) else 0) *
          ρ ^ (cf m j * v j * ((τ : ℤ) + pat m A j)))) =
    if (∀ i < m - 2, A i = A' i) ∧ (∀ j, u j = u ⟨0, by omega⟩) ∧ (∀ j, v j = v ⟨0, by omega⟩)
    then 1 else 0 := by
  classical
  have hm0 : 0 < m := by omega
  set j0 : Fin m := ⟨0, hm0⟩ with hj0
  have hprod : ∀ (τ : Fin (2 * ((m - 1) * L) + 1)) (σ : Fin (2 * ((m - 1) * L) + L + 1)),
      (∏ j : Fin m,
        ((if (τ : ℤ) + pat m A j - ((σ : ℤ) - L + pat m A' j) = u j then (1 : F) else 0) *
          ρ ^ (cf m j * v j * ((τ : ℤ) + pat m A j)))) =
      (if ∀ j : Fin m, (τ : ℤ) + pat m A j - ((σ : ℤ) - L + pat m A' j) = u j then (1 : F)
        else 0) * ρ ^ (∑ j : Fin m, cf m j * v j * ((τ : ℤ) + pat m A j)) := by
    intro τ σ
    rw [prod_mul_distrib, prod_boole, prod_zpow₀ ρ hρ]
    simp only [mem_univ, true_implies]
  simp_rw [hprod]
  by_cases hP : (∀ i < m - 2, A i = A' i) ∧ (∀ j, u j = u j0)
  · obtain ⟨hA, hu0⟩ := hP
    have hpat : ∀ j : ℕ, pat m A j = pat m A' j := pat_congr m A A' hA
    have hu0L : u j0 ≤ L := hG _ (hu j0)
    have hinner : ∀ τ : Fin (2 * ((m - 1) * L) + 1),
        (∑ σ : Fin (2 * ((m - 1) * L) + L + 1), w τ *
          ((if ∀ j : Fin m, (τ : ℤ) + pat m A j - ((σ : ℤ) - L + pat m A' j) = u j then (1 : F)
            else 0) * ρ ^ (∑ j : Fin m, cf m j * v j * ((τ : ℤ) + pat m A j)))) =
          w τ * ρ ^ (∑ j : Fin m, cf m j * v j * ((τ : ℤ) + pat m A j)) := by
      intro τ
      have hτ := τ.isLt
      let σ0 : Fin (2 * ((m - 1) * L) + L + 1) := ⟨τ + L - u j0, by omega⟩
      have hcond : ∀ σ : Fin (2 * ((m - 1) * L) + L + 1),
          (∀ j : Fin m, (τ : ℤ) + pat m A j - ((σ : ℤ) - L + pat m A' j) = u j) ↔ σ = σ0 := by
        intro σ
        constructor
        · intro h
          have h0 := h j0
          rw [hpat] at h0
          apply Fin.ext
          show (σ : ℕ) = τ + L - u j0
          omega
        · intro h j
          rw [hpat, hu0 j, h]
          show (τ : ℤ) + pat m A' j - (((τ + L - u j0 : ℕ) : ℤ) - L + pat m A' j) = u j0
          push_cast [Nat.cast_sub (show u j0 ≤ τ + L by omega)]
          ring
      simp_rw [hcond]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ,
        ite_true]
    trans (∑ τ : Fin (2 * ((m - 1) * L) + 1), w τ * ρ ^ (∑ j : Fin m, cf m j * v j * ((τ : ℤ) + pat m A j)))
    · exact Finset.sum_congr rfl fun τ _ => hinner τ
    -- the exponent is linear in τ
    set k : ℤ := ∑ j, (v j : ℤ) - m * v j0 with hk
    set R : ℤ := ∑ j : Fin m, cf m j * v j * pat m A j with hR
    have hexp : ∀ τ : ℤ, ∑ j : Fin m, cf m j * v j * (τ + pat m A j) = k * τ + R := by
      intro τ
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      rw [sum_cf_mul m hm0 (fun j => (v j : ℤ))]
    simp_rw [hexp, zpow_add₀ hρ, ← mul_assoc, ← sum_mul]
    have hvb : ∀ j, 0 ≤ (v j : ℤ) ∧ (v j : ℤ) ≤ L := fun j =>
      ⟨Int.natCast_nonneg _, by exact_mod_cast hG _ (hv j)⟩
    have hkb := cf_sum_bounds m L hm0 (fun j => (v j : ℤ)) hvb
    have hKc : (((m - 1) * L : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) * L := by push_cast; ring
    rw [hw k (by rw [hKc]; exact hkb.1) (by rw [hKc]; exact hkb.2)]
    by_cases hk0 : k = 0
    · have hsum : (∑ j : Fin m, v j) = m * v j0 := by
        have : (∑ j, (v j : ℤ)) = m * v j0 := by linarith
        exact_mod_cast this
      have hv0 := hsol v hv hsum
      have hR0 : R = 0 := by
        rw [hR]
        have : ∀ j : Fin m, cf m j * v j * pat m A j = v j0 * (cf m j * pat m A j) := by
          intro j; rw [hv0 j]; ring
        simp_rw [this, ← mul_sum]
        rw [sum_cf_mul m hm0 (fun j => pat m A j), sum_pat m (by omega)]
        simp [hj0, pat_zero]
      rw [if_pos hk0, hR0, if_pos ⟨hA, hu0, hv0⟩]
      simp
    · rw [if_neg hk0, zero_mul, if_neg]
      rintro ⟨-, -, hv0⟩
      apply hk0
      rw [hk]
      have : ∑ j, (v j : ℤ) = ∑ _j : Fin m, (v j0 : ℤ) := sum_congr rfl fun j _ => by rw [hv0 j]
      rw [this]
      simp
  · have hcond : ∀ (τ : Fin (2 * ((m - 1) * L) + 1)) (σ : Fin (2 * ((m - 1) * L) + L + 1)),
        ¬ ∀ j : Fin m, (τ : ℤ) + pat m A j - ((σ : ℤ) - L + pat m A' j) = u j := by
      intro τ σ h
      apply hP
      have h0 : (τ : ℤ) - σ + L = u j0 := by
        have := h j0
        rw [show ((j0 : Fin m) : ℕ) = 0 from rfl, pat_zero, pat_zero] at this
        linarith
      have hsum : (∑ j : Fin m, (u j : ℤ)) = m * u j0 := by
        have : ∀ j : Fin m, (u j : ℤ) = ((τ : ℤ) - σ + L) + (pat m A j - pat m A' j) := by
          intro j; have := h j; linarith
        rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_sub_distrib,
          sum_pat m (by omega) A, sum_pat m (by omega) A', sum_const, card_univ,
          Fintype.card_fin]
        simp only [nsmul_eq_mul, sub_self, add_zero]
        rw [h0]
      have hu' := hsol u hu (by exact_mod_cast hsum)
      refine ⟨pat_inj m A A' fun j hj => ?_, hu'⟩
      have h1 := h ⟨j, hj⟩
      have h2 := hu' ⟨j, hj⟩
      simp only at h1
      rw [h2] at h1
      linarith
    simp only [hcond, ite_false, zero_mul, mul_zero, sum_const_zero]
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    exact hP ⟨h1, h2⟩

end Core

/-! ### Local reading of messages and wires -/

section Plumbing

variable (N : Net)

/-- The value of message `i` at a vertex that sees it (`0` otherwise). -/
def _root_.InfoTheory.PaperProofs.HeraldedNetworkCoding.Net.msgVal {q : ℕ} {v : Fin N.nv} (x : N.Out q v) (i : ℕ) : ℕ :=
  if hi : i < N.a then
    if h : v ∈ N.sees ⟨i, hi⟩ then ((x (⟨⟨i, hi⟩, h⟩ : {i : Fin N.a // v ∈ N.sees i}) : Fin q) : ℕ)
    else 0
  else 0

lemma msgVal_of {q : ℕ} {v : Fin N.nv} (x : N.Out q v) (i : N.Seen v) :
    N.msgVal x (i.1 : ℕ) = (x i : ℕ) := by
  unfold Net.msgVal
  split_ifs with h1 h2
  · rfl
  · exact absurd i.2 h2
  · exact absurd i.1.isLt h1

lemma msgVal_lt {q : ℕ} {v : Fin N.nv} (x : N.Out q v) (hq : 0 < q) (i : ℕ) :
    N.msgVal x i < q := by
  unfold Net.msgVal
  split_ifs
  · exact Fin.isLt _
  · exact hq
  · exact hq

/-- The value of wire `e` at an incident vertex, as an integer (`0` otherwise). -/
def _root_.InfoTheory.PaperProofs.HeraldedNetworkCoding.Net.wire {D : ℕ} {v : Fin N.nv} (T : N.Inc v → Fin D) (e : ℕ) : ℤ :=
  if he : e < N.b then
    if h : N.src ⟨e, he⟩ = v ∨ N.dst ⟨e, he⟩ = v then
      ((T (⟨⟨e, he⟩, h⟩ : {e : Fin N.b // N.src e = v ∨ N.dst e = v}) : Fin D) : ℕ)
    else 0
  else 0

/-- Global wire values. -/
def gW {n D : ℕ} (t : Fin n → Fin D) (e : ℕ) : ℤ :=
  if h : e < n then ((t ⟨e, h⟩ : ℕ) : ℤ) else 0

lemma wire_localIn {D : ℕ} (t : Fin N.b → Fin D) (v : Fin N.nv) (e : ℕ) (he : e < N.b)
    (h : N.src ⟨e, he⟩ = v ∨ N.dst ⟨e, he⟩ = v) :
    N.wire (N.localIn t v) e = gW t e := by
  unfold Net.wire gW Net.localIn
  rw [dif_pos he, dif_pos h, dif_pos he]

end Plumbing

section Pin

variable {F : Type*} [Field F]

open scoped Classical in
/-- Summing over all wire assignments against the indicator of one assignment. -/
lemma pin {n D : ℕ} (γ : ℕ → ℤ) (hγ : ∀ e < n, 0 ≤ γ e ∧ γ e < D) (f : (ℕ → ℤ) → F)
    (hf : ∀ W W' : ℕ → ℤ, (∀ e < n, W e = W' e) → f W = f W') :
    (∑ t : Fin n → Fin D, if ∀ e < n, gW t e = γ e then f (gW t) else 0) = f γ := by
  classical
  let t0 : Fin n → Fin D := fun e => ⟨(γ e).toNat, by
    have := hγ e e.isLt
    have := Int.toNat_of_nonneg this.1
    omega⟩
  have ht0 : ∀ e < n, gW t0 e = γ e := by
    intro e he
    simp only [gW, he, dif_pos, t0]
    exact Int.toNat_of_nonneg (hγ e he).1
  have hiff : ∀ t : Fin n → Fin D, (∀ e < n, gW t e = γ e) ↔ t = t0 := by
    intro t
    constructor
    · intro h
      funext e
      apply Fin.ext
      have h1 := h e e.isLt
      have h2 := ht0 e e.isLt
      simp only [gW, e.isLt, dif_pos, Fin.eta] at h1 h2
      omega
    · rintro rfl
      exact ht0
  simp only [hiff]
  rw [sum_ite_eq' univ t0, if_pos (mem_univ _)]
  exact hf _ _ ht0

end Pin

/-! ### The local maps for `Q_m` -/

section QNetMaps

variable {F : Type*} [Field F]

/-- Hub `0`: `∑_τ w_τ 1{x_j = τ + pat_j(a) + K}`. -/
noncomputable def hub0 (m L : ℕ) (w : Fin (2 * ((m - 1) * L) + 1) → F) (A : ℕ → ℤ)
    (X : Fin m → ℤ) : F := by
  classical exact ∑ τ : Fin (2 * ((m - 1) * L) + 1), w τ *
    if ∀ j : Fin m, X j = (τ : ℤ) + pat m A j + ((m - 1) * L : ℕ) then 1 else 0

/-- Hub `1`: `∑_σ 1{y_j = σ - L + pat_j(a') + K}`. -/
noncomputable def hub1 (m L : ℕ) (A : ℕ → ℤ) (Y : Fin m → ℤ) : F := by
  classical exact ∑ σ : Fin (2 * ((m - 1) * L) + L + 1),
    if ∀ j : Fin m, Y j = (σ : ℤ) - L + pat m A j + ((m - 1) * L : ℕ) then 1 else 0

/-- Middle vertex `j`: `1{x_j - y_j = u} ρ^{c_j v (x_j - K)}`. -/
noncomputable def midF (m L : ℕ) (ρ : F) (j : ℕ) (u v : ℕ) (X Y : ℤ) : F := by
  classical exact (if X - Y = u then 1 else 0) * ρ ^ (cf m j * v * (X - ((m - 1) * L : ℕ)))

lemma midF_eval (m L : ℕ) (ρ : F) (j u v : ℕ) (X Y : ℤ) :
    midF m L ρ j u v (X + ((m - 1) * L : ℕ)) (Y + ((m - 1) * L : ℕ)) =
      (if X - Y = u then 1 else 0) * ρ ^ (cf m j * v * X) := by
  unfold midF
  rw [show X + (((m - 1) * L : ℕ) : ℤ) - (Y + ((m - 1) * L : ℕ)) = X - Y by ring,
    show X + (((m - 1) * L : ℕ) : ℤ) - ((m - 1) * L : ℕ) = X by ring]

/-- The `i`-th element of `G` (in increasing order). -/
noncomputable def gv (G : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < G.card then G.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma gv_mem (G : Finset ℕ) (i : ℕ) (h : i < G.card) : gv G i ∈ G := by
  simp only [gv, dif_pos h]
  exact G.orderEmbOfFin_mem rfl _

lemma gv_inj (G : Finset ℕ) {i i' : ℕ} (h : i < G.card) (h' : i' < G.card)
    (he : gv G i = gv G i') : i = i' := by
  simp only [gv, dif_pos h, dif_pos h'] at he
  have := (G.orderEmbOfFin rfl).injective he
  simpa using congrArg Fin.val this

/-- The signed local maps for `Q_m`. -/
noncomputable def Mq (m L : ℕ) (G : Finset ℕ) (ρ : F) (w : Fin (2 * ((m - 1) * L) + 1) → F)
    (v : Fin (QNet m).nv) (x : (QNet m).Out G.card v)
    (T : (QNet m).Inc v → Fin ((3 * m - 2) * L + 1)) (_ : Fin 1) : F :=
  if (v : ℕ) = 0 then
    hub0 m L w (fun i => ((QNet m).msgVal x i : ℤ)) (fun j : Fin m => (QNet m).wire T j)
  else if (v : ℕ) = 1 then
    hub1 m L (fun i => ((QNet m).msgVal x i : ℤ)) (fun j : Fin m => (QNet m).wire T (m + j))
  else
    midF m L ρ ((v : ℕ) - 2) (gv G ((QNet m).msgVal x (m - 2)))
      (gv G ((QNet m).msgVal x (m - 1))) ((QNet m).wire T ((v : ℕ) - 2))
      ((QNet m).wire T (m + ((v : ℕ) - 2)))

lemma src_lt (m j : ℕ) (hj : j < m) :
    (QNet m).src (⟨j, by omega⟩ : Fin (2 * m)) = 0 := by
  show k2mSrc m ⟨j, _⟩ = 0
  simp [k2mSrc, hj]

lemma src_ge (m j : ℕ) (hj : j < m) :
    (QNet m).src (⟨m + j, by omega⟩ : Fin (2 * m)) = 1 := by
  show k2mSrc m ⟨m + j, _⟩ = 1
  simp [k2mSrc]

lemma dst_lt (m : ℕ) (j : Fin m) :
    (QNet m).dst (⟨j, by omega⟩ : Fin (2 * m)) = j.succ.succ := by
  show k2mDst m ⟨j, _⟩ = _
  apply Fin.ext
  simp [k2mDst, Nat.mod_eq_of_lt j.isLt]

lemma dst_ge (m : ℕ) (j : Fin m) :
    (QNet m).dst (⟨m + j, by omega⟩ : Fin (2 * m)) = j.succ.succ := by
  show k2mDst m ⟨m + j, _⟩ = _
  apply Fin.ext
  simp [k2mDst, Nat.mod_eq_of_lt j.isLt]

lemma prod_Mq (m L : ℕ) (G : Finset ℕ) (ρ : F) (w : Fin (2 * ((m - 1) * L) + 1) → F)
    (t : Fin (2 * m) → Fin ((3 * m - 2) * L + 1)) (x : ∀ v, (QNet m).Out G.card v) :
    (∏ v : Fin (QNet m).nv, Mq m L G ρ w v (x v) ((QNet m).localIn t v) 0) =
      hub0 m L w (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ))
          (fun j : Fin m => gW t j) *
        (hub1 m L (fun i => ((QNet m).msgVal (x (1 : Fin (m + 2))) i : ℤ))
            (fun j : Fin m => gW t (m + j)) *
          ∏ j : Fin m, midF m L ρ j (gv G ((QNet m).msgVal (x j.succ.succ) (m - 2)))
            (gv G ((QNet m).msgVal (x j.succ.succ) (m - 1))) (gW t j) (gW t (m + j))) := by
  change (∏ v : Fin (m + 2), Mq m L G ρ w v (x v) ((QNet m).localIn t v) 0) = _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  congr 1
  · simp only [Mq, Fin.val_zero, ite_true]
    congr 1
    funext j
    exact wire_localIn (QNet m) t 0 j (by show (j : ℕ) < 2 * m; omega)
      (Or.inl (src_lt m j j.isLt))
  congr 1
  · rw [Fin.succ_zero_eq_one']
    have h1 : ((1 : Fin (m + 2)) : ℕ) = 1 := Fin.val_one m
    simp only [Mq, h1, one_ne_zero, ite_false, ite_true]
    congr 1
    funext j
    exact wire_localIn (QNet m) t 1 (m + j) (by show m + (j : ℕ) < 2 * m; omega)
      (Or.inl (src_ge m j j.isLt))
  · refine prod_congr rfl fun j _ => ?_
    have hv : ((j.succ.succ : Fin (m + 2)) : ℕ) = (j : ℕ) + 2 := by simp
    simp only [Mq, hv]
    rw [if_neg (by omega), if_neg (by omega), show (j : ℕ) + 2 - 2 = j by omega]
    congr 1
    · exact wire_localIn (QNet m) t j.succ.succ j (by show (j : ℕ) < 2 * m; omega)
        (Or.inr (dst_lt m j))
    · exact wire_localIn (QNet m) t j.succ.succ (m + j) (by show m + (j : ℕ) < 2 * m; omega)
        (Or.inr (dst_ge m j))

/-- Pinned wire values. -/
def Γ (m L : ℕ) (A A' : ℕ → ℤ) (τ σ : ℕ) (e : ℕ) : ℤ :=
  if e < m then (τ : ℤ) + pat m A e + ((m - 1) * L : ℕ)
  else (σ : ℤ) - L + pat m A' (e - m) + ((m - 1) * L : ℕ)

lemma hub_mul (m L : ℕ) (w : Fin (2 * ((m - 1) * L) + 1) → F) (A A' : ℕ → ℤ)
    {n D : ℕ} (t : Fin n → Fin D) (Z : F) :
    hub0 m L w A (fun j : Fin m => gW t j) * (hub1 m L A' (fun j : Fin m => gW t (m + j)) * Z) =
      ∑ τ : Fin (2 * ((m - 1) * L) + 1), ∑ σ : Fin (2 * ((m - 1) * L) + L + 1),
        w τ * (if ∀ e < 2 * m, gW t e = Γ m L A A' τ σ e then Z else 0) := by
  classical
  simp only [hub0, hub1]
  rw [sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hiff : ((∀ j : Fin m, gW t j = (τ : ℤ) + pat m A j + ((m - 1) * L : ℕ)) ∧
      (∀ j : Fin m, gW t (m + j) = (σ : ℤ) - L + pat m A' j + ((m - 1) * L : ℕ))) ↔
      ∀ e < 2 * m, gW t e = Γ m L A A' τ σ e := by
    constructor
    · rintro ⟨ha, hb⟩ e he
      by_cases h : e < m
      · simp only [Γ, h, ite_true]
        exact ha ⟨e, h⟩
      · have := hb ⟨e - m, by omega⟩
        simp only [show m + (e - m) = e by omega] at this
        simp only [Γ, h, ite_false]
        exact this
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := h j (by omega)
        simpa [Γ, j.isLt] using this
      · have := h (m + j) (by omega)
        simpa [Γ] using this
  calc w τ * (if ∀ j : Fin m, gW t j = (τ : ℤ) + pat m A j + ((m - 1) * L : ℕ) then 1 else 0) *
        ((if ∀ j : Fin m, gW t (m + j) = (σ : ℤ) - L + pat m A' j + ((m - 1) * L : ℕ) then 1
          else 0) * Z)
      = w τ * (if ∀ j : Fin m, gW t j = (τ : ℤ) + pat m A j + ((m - 1) * L : ℕ) then
          (if ∀ j : Fin m, gW t (m + j) = (σ : ℤ) - L + pat m A' j + ((m - 1) * L : ℕ) then Z
            else 0) else 0) := by split_ifs <;> ring
    _ = w τ * (if (∀ j : Fin m, gW t j = (τ : ℤ) + pat m A j + ((m - 1) * L : ℕ)) ∧
          (∀ j : Fin m, gW t (m + j) = (σ : ℤ) - L + pat m A' j + ((m - 1) * L : ℕ)) then Z
          else 0) := by rw [ite_and]
    _ = _ := by rw [if_congr hiff rfl rfl]

/-! ### Consistency for `Q_m` -/

lemma mem_sees_iff (m : ℕ) (i : Fin m) (v : Fin (m + 2)) :
    v ∈ (QNet m).sees i ↔
      ((i : ℕ) + 2 < m ∧ ((v : ℕ) = 0 ∨ (v : ℕ) = 1)) ∨ (m ≤ (i : ℕ) + 2 ∧ 2 ≤ (v : ℕ)) := by
  show v ∈ (if (i : ℕ) + 2 < m then ({0, 1} : Finset (Fin (m + 2)))
    else univ.filter (fun v : Fin (m + 2) => 2 ≤ (v : ℕ))) ↔ _
  split_ifs with h
  · simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    constructor
    · intro hv; exact Or.inl ⟨h, hv⟩
    · rintro (⟨-, hv⟩ | ⟨h', -⟩)
      · exact hv
      · omega
  · simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hv; exact Or.inr ⟨by omega, hv⟩
    · rintro (⟨h', -⟩ | ⟨-, hv⟩)
      · exact absurd h' h
      · exact hv

lemma consistent_iff (m q : ℕ) (hm : 3 ≤ m) (x : ∀ v, (QNet m).Out q v) :
    (QNet m).Consistent q x ↔
      (∀ i < m - 2, (QNet m).msgVal (x (0 : Fin (m + 2))) i =
          (QNet m).msgVal (x (1 : Fin (m + 2))) i) ∧
      (∀ j : Fin m, (QNet m).msgVal (x j.succ.succ) (m - 2) =
        (QNet m).msgVal (x (⟨0, by omega⟩ : Fin m).succ.succ) (m - 2)) ∧
      (∀ j : Fin m, (QNet m).msgVal (x j.succ.succ) (m - 1) =
        (QNet m).msgVal (x (⟨0, by omega⟩ : Fin m).succ.succ) (m - 1)) := by
  have seen : ∀ (v : Fin (m + 2)) (i : ℕ) (hi : i < m),
      (i + 2 < m ∧ ((v : ℕ) = 0 ∨ (v : ℕ) = 1)) ∨ (m ≤ i + 2 ∧ 2 ≤ (v : ℕ)) →
        v ∈ (QNet m).sees ⟨i, hi⟩ := fun v i hi h => (mem_sees_iff m ⟨i, hi⟩ v).2 h
  have hj2 : ∀ j : Fin m, 2 ≤ ((j.succ.succ : Fin (m + 2)) : ℕ) := fun j => by simp
  constructor
  · rintro ⟨msg, hmsg⟩
    have key : ∀ (v : Fin (m + 2)) (i : ℕ) (hi : i < m) (h : v ∈ (QNet m).sees ⟨i, hi⟩),
        (QNet m).msgVal (x v) i = (msg ⟨i, hi⟩ : ℕ) := by
      intro v i hi h
      exact (msgVal_of (QNet m) (x v) ⟨⟨i, hi⟩, h⟩).trans (by rw [hmsg v ⟨⟨i, hi⟩, h⟩])
    refine ⟨fun i hi => ?_, fun j => ?_, fun j => ?_⟩
    · rw [key 0 i (by omega) (seen 0 i _ (Or.inl ⟨by omega, Or.inl (by simp)⟩)),
        key 1 i (by omega) (seen 1 i _ (Or.inl ⟨by omega, Or.inr (Fin.val_one m)⟩))]
    · rw [key _ (m - 2) (by omega) (seen _ _ _ (Or.inr ⟨by omega, hj2 j⟩)),
        key _ (m - 2) (by omega) (seen _ _ _ (Or.inr ⟨by omega, hj2 _⟩))]
    · rw [key _ (m - 1) (by omega) (seen _ _ _ (Or.inr ⟨by omega, hj2 j⟩)),
        key _ (m - 1) (by omega) (seen _ _ _ (Or.inr ⟨by omega, hj2 _⟩))]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => if hi : (i : ℕ) + 2 < m then
        x (0 : Fin (m + 2)) ⟨i, seen 0 i i.isLt (Or.inl ⟨hi, Or.inl (by simp)⟩)⟩
      else x (⟨0, by omega⟩ : Fin m).succ.succ
        ⟨i, seen _ i i.isLt (Or.inr ⟨by omega, hj2 _⟩)⟩, fun v i => ?_⟩
    apply Fin.ext
    rw [← msgVal_of (QNet m) (x v) i]
    rcases (mem_sees_iff m i.1 v).1 i.2 with ⟨hi, hv⟩ | ⟨hi, hv⟩
    · dsimp only
      rw [dif_pos hi]
      have h0 : (QNet m).msgVal (x (0 : Fin (m + 2))) i.1 =
          ((x (0 : Fin (m + 2)) ⟨i.1, seen 0 i.1 i.1.isLt (Or.inl ⟨hi, Or.inl (by simp)⟩)⟩ : Fin q) : ℕ) :=
        msgVal_of (QNet m) (x (0 : Fin (m + 2))) ⟨i.1, seen 0 i.1 i.1.isLt (Or.inl ⟨hi, Or.inl (by simp)⟩)⟩
      rw [← h0]
      rcases hv with hv | hv
      · have : v = 0 := Fin.ext (by simpa using hv)
        subst this
        rfl
      · have : v = 1 := Fin.ext (by rw [hv, Fin.val_one])
        subst this
        exact (h1 _ (by omega)).symm
    · dsimp only
      have hi_lt := i.1.isLt
      rw [dif_neg (by omega)]
      have h0 : (QNet m).msgVal (x (⟨0, by omega⟩ : Fin m).succ.succ) i.1 =
          ((x (⟨0, by omega⟩ : Fin m).succ.succ ⟨i.1, seen _ i.1 i.1.isLt (Or.inr ⟨by omega, hj2 _⟩)⟩ : Fin q) : ℕ) :=
        msgVal_of (QNet m) (x (⟨0, by omega⟩ : Fin m).succ.succ) ⟨i.1, seen _ i.1 i.1.isLt (Or.inr ⟨by omega, hj2 _⟩)⟩
      rw [← h0]
      have hidx : (i.1 : ℕ) = m - 2 ∨ (i.1 : ℕ) = m - 1 := by omega
      have hvj : v = (⟨(v : ℕ) - 2, by omega⟩ : Fin m).succ.succ := Fin.ext (by simp; omega)
      rcases hidx with h | h
      · rw [h]
        exact (congrArg (fun u => (QNet m).msgVal (x u) (m - 2)) hvj).trans (h2 _)
      · rw [h]
        exact (congrArg (fun u => (QNet m).msgVal (x u) (m - 1)) hvj).trans (h3 _)

end QNetMaps

/-! ### The signed restriction -/

theorem qnet_signed (F : Type*) [Field F] (m L : ℕ) (hm : 3 ≤ m) (G : Finset ℕ)
    (hG : ∀ x ∈ G, x ≤ L)
    (hsol : ∀ u : Fin m → ℕ, (∀ j, u j ∈ G) → (∑ j : Fin m, u j) = m * u ⟨0, by omega⟩ →
      ∀ j, u j = u ⟨0, by omega⟩)
    (ρ : F) (hρ : ρ ≠ 0) (hord : ∀ k : ℕ, 0 < k → k ≤ 2 * (m - 1) * L → ρ ^ k ≠ 1) :
    Nonempty ((QNet m).Signed F G.card ((3 * m - 2) * L + 1) 1) := by
  classical
  obtain ⟨w, hw⟩ := exists_weights ρ hρ ((m - 1) * L)
    (fun k hk hk' => hord k hk (by rw [mul_assoc]; exact hk'))
  refine ⟨⟨Mq m L G ρ w, fun x => ?_⟩⟩
  have hq : 0 < G.card :=
    Fin.pos (x (0 : Fin (m + 2)) ⟨⟨0, by dsimp [QNet]; omega⟩, (mem_sees_iff m ⟨0, by omega⟩ 0).2
      (Or.inl ⟨by simp; omega, Or.inl (by simp)⟩)⟩)
  have hcardL : G.card ≤ L + 1 := by
    have : G ⊆ range (L + 1) := fun y hy => mem_range.2 (Nat.lt_succ_of_le (hG y hy))
    simpa using card_le_card this
  have hAb : ∀ (v : Fin (m + 2)) (i : ℕ),
      0 ≤ (((QNet m).msgVal (x v) i : ℕ) : ℤ) ∧ (((QNet m).msgVal (x v) i : ℕ) : ℤ) ≤ L := by
    intro v i
    have := msgVal_lt (QNet m) (x v) hq i
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (by omega : (QNet m).msgVal (x v) i ≤ L)⟩
  have hmem : ∀ (v : Fin (m + 2)) (i : ℕ), gv G ((QNet m).msgVal (x v) i) ∈ G :=
    fun v i => gv_mem G _ (msgVal_lt (QNet m) (x v) hq i)
  have hcore := core m L hm G hG hsol ρ hρ w hw
    (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ))
    (fun i => ((QNet m).msgVal (x (1 : Fin (m + 2))) i : ℤ))
    (fun j => gv G ((QNet m).msgVal (x j.succ.succ) (m - 2)))
    (fun j => gv G ((QNet m).msgVal (x j.succ.succ) (m - 1)))
    (fun j => hmem _ _) (fun j => hmem _ _)
  -- evaluate the contraction
  have hval : (∑ t : Fin (2 * m) → Fin ((3 * m - 2) * L + 1), ∑ s : Fin 1,
      ∏ v : Fin (QNet m).nv, Mq m L G ρ w v (x v) ((QNet m).localIn t v) s) =
      ∑ τ : Fin (2 * ((m - 1) * L) + 1), ∑ σ : Fin (2 * ((m - 1) * L) + L + 1),
        w τ * ∏ j : Fin m,
          ((if (τ : ℤ) + pat m (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ)) j -
              ((σ : ℤ) - L + pat m (fun i => ((QNet m).msgVal (x (1 : Fin (m + 2))) i : ℤ)) j) =
              (gv G ((QNet m).msgVal (x j.succ.succ) (m - 2)) : ℕ) then (1 : F) else 0) *
            ρ ^ (cf m j * (gv G ((QNet m).msgVal (x j.succ.succ) (m - 1)) : ℕ) *
              ((τ : ℤ) + pat m (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ)) j))) := by
    simp only [Fin.sum_univ_one]
    simp only [prod_Mq m L G ρ w _ x, hub_mul]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_sum]
    congr 1
    rw [pin (Γ m L _ _ τ σ) ?_ (fun W => ∏ j : Fin m,
        midF m L ρ j (gv G ((QNet m).msgVal (x j.succ.succ) (m - 2)))
          (gv G ((QNet m).msgVal (x j.succ.succ) (m - 1))) (W j) (W (m + j))) ?_]
    · refine prod_congr rfl fun j _ => ?_
      have hj1 : Γ m L (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ))
          (fun i => ((QNet m).msgVal (x (1 : Fin (m + 2))) i : ℤ)) τ σ j =
          ((τ : ℤ) + pat m (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ)) j) +
            ((m - 1) * L : ℕ) := by
        simp [Γ, j.isLt]
      have hj2 : Γ m L (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ))
          (fun i => ((QNet m).msgVal (x (1 : Fin (m + 2))) i : ℤ)) τ σ (m + j) =
          ((σ : ℤ) - L + pat m (fun i => ((QNet m).msgVal (x (1 : Fin (m + 2))) i : ℤ)) j) +
            ((m - 1) * L : ℕ) := by
        simp [Γ]
      rw [hj1, hj2, midF_eval]
    · intro e he
      have hτ := τ.isLt
      have hσ := σ.isLt
      have hb0 := pat_bounds m L _ (hAb 0) e
      have hb1 := pat_bounds m L _ (hAb 1) (e - m)
      have hm2 : (((m - 2 : ℕ) : ℤ)) = m - 2 := by push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; ring
      have hm1 : (((m - 1) * L : ℕ) : ℤ) = ((m : ℤ) - 1) * L := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
      have hD : (((3 * m - 2) * L + 1 : ℕ) : ℤ) = (3 * (m : ℤ) - 2) * L + 1 := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]; ring
      have hτ' : ((τ : ℕ) : ℤ) ≤ 2 * (((m : ℤ) - 1) * L) := by
        have : (τ : ℕ) ≤ 2 * ((m - 1) * L) := by omega
        have := (Nat.cast_le (α := ℤ)).2 this
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
        linarith
      have hσ' : ((σ : ℕ) : ℤ) ≤ 2 * (((m : ℤ) - 1) * L) + L := by
        have : (σ : ℕ) ≤ 2 * ((m - 1) * L) + L := by omega
        have := (Nat.cast_le (α := ℤ)).2 this
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
        linarith
      rw [hm2] at hb0 hb1
      rw [hD]
      have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg _
      have hτ0 : (0 : ℤ) ≤ ((τ : ℕ) : ℤ) := Int.natCast_nonneg _
      have hσ0 : (0 : ℤ) ≤ ((σ : ℕ) : ℤ) := Int.natCast_nonneg _
      unfold Γ
      split_ifs with h
      · rw [hm1]; constructor <;> nlinarith
      · rw [hm1]; constructor <;> nlinarith
    · intro W W' h
      refine prod_congr rfl fun j _ => ?_
      rw [h j (by omega), h (m + j) (by omega)]
  have hiff : ((∀ i < m - 2, (fun i => ((QNet m).msgVal (x (0 : Fin (m + 2))) i : ℤ)) i =
        (fun i => ((QNet m).msgVal (x (1 : Fin (m + 2))) i : ℤ)) i) ∧
      (∀ j : Fin m, (fun j : Fin m => gv G ((QNet m).msgVal (x j.succ.succ) (m - 2))) j =
        (fun j : Fin m => gv G ((QNet m).msgVal (x j.succ.succ) (m - 2))) ⟨0, by omega⟩) ∧
      (∀ j : Fin m, (fun j : Fin m => gv G ((QNet m).msgVal (x j.succ.succ) (m - 1))) j =
        (fun j : Fin m => gv G ((QNet m).msgVal (x j.succ.succ) (m - 1))) ⟨0, by omega⟩)) ↔
      (QNet m).Consistent G.card x := by
    rw [consistent_iff m G.card hm x]
    have hl : ∀ (v : Fin (m + 2)) (i : ℕ), (QNet m).msgVal (x v) i < G.card :=
      fun v i => msgVal_lt (QNet m) (x v) hq i
    refine and_congr (forall₂_congr fun i _ => by simp) (and_congr ?_ ?_)
    · exact forall_congr' fun j => ⟨fun h => gv_inj G (hl _ _) (hl _ _) h,
        fun h => congrArg (gv G) h⟩
    · exact forall_congr' fun j => ⟨fun h => gv_inj G (hl _ _) (hl _ _) h,
        fun h => congrArg (gv G) h⟩
  change _ = ∑ t : Fin (2 * m) → Fin ((3 * m - 2) * L + 1), ∑ s : Fin 1,
      ∏ v : Fin (QNet m).nv, Mq m L G ρ w v (x v) ((QNet m).localIn t v) s
  rw [hval, hcore]
  by_cases hc : (QNet m).Consistent G.card x
  · rw [if_pos hc, if_pos (hiff.2 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Signed
