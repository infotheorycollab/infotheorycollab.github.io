import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic

/-!
# Basic Definitions for Binary $k$-Server PIR Codes

Formalizes Definition 1 (binary $k$-server PIR generator matrix, $\Npir(s, k)$, $\rpir(s, k)$),
the equivalence between span and sum formulations over $\mathbb{F}_2$, the exact even-server
identity $\rpir(s, 2t) = \rpir(s, 2t - 1) + 1$, and quadratic-ceiling helpers.
-/

open Finset BigOperators

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-- Column `j` of a binary matrix `G : Matrix (Fin s) (Fin n) (ZMod 2)`. -/
def colVec {s n : ℕ} (G : Matrix (Fin s) (Fin n) (ZMod 2)) (j : Fin n) : Fin s → ZMod 2 :=
  fun i => G i j

/-- A binary `s × n` matrix `G` is a `k`-server PIR generator matrix if every message bit `i`
admits `k` pairwise disjoint recovery sets `R_0, ..., R_{k-1} ⊆ Fin n` whose columns sum to
`e_i`. -/
def IsPirCode (s n k : ℕ) (G : Matrix (Fin s) (Fin n) (ZMod 2)) : Prop :=
  ∀ i : Fin s, ∃ R : Fin k → Finset (Fin n),
    Pairwise (fun a b => Disjoint (R a) (R b)) ∧
    ∀ a : Fin k, ∑ j ∈ R a, colVec G j = Pi.single i 1

/-- Over `ZMod 2`, `v` lies in the span of `{f j | j ∈ S}` iff `v` is the sum of `f j` over some
subset `T ⊆ S`. -/
lemma mem_span_image_iff_exists_subset_sum {α β : Type*} [DecidableEq α] [AddCommGroup β]
    [Module (ZMod 2) β] (f : α → β) (S : Finset α) (v : β) :
    v ∈ Submodule.span (ZMod 2) (f '' (S : Set α)) ↔ ∃ T ⊆ S, ∑ j ∈ T, f j = v := by
  constructor
  · intro hv
    rw [Finsupp.mem_span_image_iff_linearCombination] at hv
    rcases hv with ⟨c, hc, hcv⟩
    refine ⟨S.filter (fun j => c j = 1), Finset.filter_subset _ _, ?_⟩
    rw [← hcv, Finsupp.linearCombination_apply]
    have hsupp : c.support ⊆ S := fun x hx => hc (Finset.mem_coe.mpr hx)
    rw [Finsupp.sum_of_support_subset c hsupp (fun i a => a • f i) (fun _ _ => by simp)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcases : c j = 0 ∨ c j = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c j)
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨T, hTS, rfl⟩
    refine Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨j, hTS hj, rfl⟩

/-- Equivalence between the span formulation of Definition 1 and `IsPirCode`. -/
theorem isPirCode_iff_span (s n k : ℕ) (G : Matrix (Fin s) (Fin n) (ZMod 2)) :
    IsPirCode s n k G ↔
      ∀ i : Fin s, ∃ R : Fin k → Finset (Fin n),
        Pairwise (fun a b => Disjoint (R a) (R b)) ∧
        ∀ a : Fin k, Pi.single i (1 : ZMod 2) ∈
          Submodule.span (ZMod 2) (colVec G '' (R a : Set (Fin n))) := by
  constructor
  · intro h i
    rcases h i with ⟨R, hdisj, hsum⟩
    refine ⟨R, hdisj, fun a => ?_⟩
    rw [mem_span_image_iff_exists_subset_sum]
    exact ⟨R a, Subset.rfl, hsum a⟩
  · intro h i
    rcases h i with ⟨R, hdisj, hspan⟩
    have hsub : ∀ a, ∃ T ⊆ R a, ∑ j ∈ T, colVec G j = Pi.single i 1 := fun a =>
      (mem_span_image_iff_exists_subset_sum _ _ _).mp (hspan a)
    choose R' hR'sub hR'sum using hsub
    refine ⟨R', ?_, hR'sum⟩
    intro a b hab
    exact (hdisj hab).mono (hR'sub a) (hR'sub b)

/-- Replication gives a trivial `k`-server PIR code of length `k * s`. -/
lemma exists_pirCode (s k : ℕ) :
    ∃ n, ∃ G : Matrix (Fin s) (Fin n) (ZMod 2), IsPirCode s n k G := by
  refine ⟨k * s, Matrix.of (fun i j => if j.val % s = i.val then 1 else 0), ?_⟩
  intro i
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  let idx : Fin k → Fin (k * s) := fun a =>
    ⟨a.val * s + i.val, by
      calc a.val * s + i.val < a.val * s + s := Nat.add_lt_add_left i.isLt _
        _ = (a.val + 1) * s := by ring
        _ ≤ k * s := Nat.mul_le_mul_right s a.isLt⟩
  refine ⟨fun a => {idx a}, ?_, ?_⟩
  · intro a b hab
    rw [Finset.disjoint_singleton]
    intro heq
    apply hab
    have hval : a.val * s + i.val = b.val * s + i.val := congrArg Fin.val heq
    have hmul : a.val * s = b.val * s := Nat.add_right_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs hmul)
  · intro a
    ext ℓ
    simp only [Finset.sum_singleton, colVec, Matrix.of_apply, Pi.single_apply, idx]
    have hmod : (a.val * s + i.val) % s = i.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    rw [hmod]
    by_cases h : ℓ = i
    · subst h; simp
    · have hne : i.val ≠ ℓ.val := fun heq => h (Fin.ext heq.symm)
      simp [h, hne]

/-- Minimum block length `N_PIR(s, k)` of a binary `k`-server PIR code of dimension `s`. -/
noncomputable def N_pir (s k : ℕ) : ℕ :=
  @Nat.find (fun n => ∃ G : Matrix (Fin s) (Fin n) (ZMod 2), IsPirCode s n k G)
    (Classical.decPred _) (exists_pirCode s k)

/-- Minimum redundancy `r_PIR(s, k) = N_PIR(s, k) - s`. -/
noncomputable def r_pir (s k : ℕ) : ℕ :=
  N_pir s k - s

lemma N_pir_spec (s k : ℕ) :
    ∃ G : Matrix (Fin s) (Fin (N_pir s k)) (ZMod 2), IsPirCode s (N_pir s k) k G :=
  @Nat.find_spec (fun n => ∃ G : Matrix (Fin s) (Fin n) (ZMod 2), IsPirCode s n k G)
    (Classical.decPred _) (exists_pirCode s k)

lemma N_pir_le_of_pirCode {s n k : ℕ} (G : Matrix (Fin s) (Fin n) (ZMod 2))
    (hG : IsPirCode s n k G) : N_pir s k ≤ n :=
  @Nat.find_min' (fun n => ∃ G : Matrix (Fin s) (Fin n) (ZMod 2), IsPirCode s n k G)
    (Classical.decPred _) (exists_pirCode s k) n ⟨G, hG⟩

lemma r_pir_le_of_pirCode {s n k : ℕ} (G : Matrix (Fin s) (Fin n) (ZMod 2))
    (hG : IsPirCode s n k G) : r_pir s k ≤ n - s :=
  Nat.sub_le_sub_right (N_pir_le_of_pirCode G hG) s

/-- Any `k`-PIR code with `k ≥ 1` has full row rank, hence `s ≤ n`. -/
lemma le_length_of_pirCode {s n k : ℕ} (hk : 1 ≤ k) (G : Matrix (Fin s) (Fin n) (ZMod 2))
    (hG : IsPirCode s n k G) : s ≤ n := by
  have hsurj : Function.Surjective (Matrix.mulVecLin G) := by
    intro v
    have hex : ∀ i : Fin s, ∃ w : Fin n → ZMod 2, G.mulVec w = Pi.single i 1 := by
      intro i
      rcases hG i with ⟨R, _, hsum⟩
      let a0 : Fin k := ⟨0, hk⟩
      refine ⟨fun j => if j ∈ R a0 then 1 else 0, ?_⟩
      ext ℓ
      have h := congrFun (hsum a0) ℓ
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, colVec] at h ⊢
      rw [← h]
      calc ∑ x : Fin n, G ℓ x * (if x ∈ R a0 then 1 else 0)
          = ∑ x : Fin n, if x ∈ R a0 then G ℓ x else 0 :=
            Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        _ = ∑ c ∈ R a0, G ℓ c := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    choose w hw using hex
    refine ⟨∑ i : Fin s, v i • w i, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]
    ext ℓ
    simp [hw, Finset.sum_apply, Pi.single_apply]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_fin_fun] using hle

lemma s_le_N_pir {s k : ℕ} (hk : 1 ≤ k) : s ≤ N_pir s k := by
  rcases N_pir_spec s k with ⟨G, hG⟩
  exact le_length_of_pirCode hk G hG

/-- Appending the overall column sum to an odd-`k` PIR code produces a `(k + 1)`-PIR code. -/
lemma append_overall_parity {s n k : ℕ} (hk : Odd k)
    (G : Matrix (Fin s) (Fin n) (ZMod 2)) (hG : IsPirCode s n k G) :
    ∃ G' : Matrix (Fin s) (Fin (n + 1)) (ZMod 2), IsPirCode s (n + 1) (k + 1) G' := by
  let G' : Matrix (Fin s) (Fin (n + 1)) (ZMod 2) :=
    Matrix.of fun i j =>
      if h : j.val < n then G i ⟨j.val, h⟩ else ∑ t : Fin n, G i t
  refine ⟨G', ?_⟩
  intro i
  rcases hG i with ⟨R, hdisj, hsum⟩
  let castFin : Fin n ↪ Fin (n + 1) :=
    ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let lastIdx : Fin (n + 1) := Fin.last n
  let unionR : Finset (Fin n) := Finset.univ.biUnion R
  let Rlast : Finset (Fin (n + 1)) :=
    insert lastIdx ((Finset.univ \ unionR).map castFin)
  let R' : Fin (k + 1) → Finset (Fin (n + 1)) := fun a =>
    if h : a.val < k then (R ⟨a.val, h⟩).map castFin else Rlast
  refine ⟨R', ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [R', ha, hb, ↓reduceDIte]
      rw [Finset.disjoint_map]
      exact hdisj (by intro h; apply hab; exact Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [R', ha, hb, ↓reduceDIte, Rlast]
      rw [Finset.disjoint_insert_right]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_map, not_exists, not_and]
        intro x _ hx
        have hlt := x.isLt
        have hval := congrArg Fin.val hx
        simp [castFin, lastIdx] at hval
        omega
      · rw [Finset.disjoint_map]
        rw [Finset.disjoint_left]
        intro x hx hmem
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, unionR, Finset.mem_biUnion] at hmem
        exact hmem ⟨⟨a.val, ha⟩, hx⟩
    · simp only [R', ha, hb, ↓reduceDIte, Rlast]
      rw [Finset.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_map, not_exists, not_and]
        intro x _ hx
        have hlt := x.isLt
        have hval := congrArg Fin.val hx
        simp [castFin, lastIdx] at hval
        omega
      · rw [Finset.disjoint_map]
        rw [Finset.disjoint_right]
        intro x hx hmem
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, unionR, Finset.mem_biUnion] at hmem
        exact hmem ⟨⟨b.val, hb⟩, hx⟩
    · exfalso; apply hab; exact Fin.ext (by omega)
  · intro a
    by_cases ha : a.val < k
    · simp only [R', ha, ↓reduceDIte, Finset.sum_map]
      have heq : ∀ j : Fin n, colVec G' (castFin j) = colVec G j := by
        intro j; ext ℓ
        simp [colVec, G', castFin, j.isLt]
      simp_rw [heq]
      exact hsum ⟨a.val, ha⟩
    · simp only [R', ha, ↓reduceDIte, Rlast]
      have hnotmem : lastIdx ∉ (Finset.univ \ unionR).map castFin := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro x _ hx
        have hval := congrArg Fin.val hx
        simp [castFin, lastIdx] at hval
        omega
      rw [Finset.sum_insert hnotmem, Finset.sum_map]
      have heq : ∀ j : Fin n, colVec G' (castFin j) = colVec G j := by
        intro j; ext ℓ
        simp [colVec, G', castFin, j.isLt]
      simp_rw [heq]
      have hlast : colVec G' lastIdx = ∑ j : Fin n, colVec G j := by
        ext ℓ; simp [colVec, G', lastIdx]
      rw [hlast]
      have hpart : ∑ j : Fin n, colVec G j =
          (∑ j ∈ unionR, colVec G j) + (∑ j ∈ Finset.univ \ unionR, colVec G j) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hunion : ∑ j ∈ unionR, colVec G j = (k : ZMod 2) • Pi.single (M := fun _ => ZMod 2) i 1 := by
        rw [Finset.sum_biUnion (fun a _ b _ hab => hdisj hab)]
        simp_rw [hsum]
        ext ℓ
        simp [Finset.sum_apply, Finset.sum_const, nsmul_eq_mul]
      have hk2 : (k : ZMod 2) = 1 := by
        rcases hk with ⟨m, rfl⟩
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [Nat.cast_add, Nat.cast_mul, h2]
      ext ℓ
      have hp := congrFun hpart ℓ
      have hu := congrFun hunion ℓ
      simp only [Pi.add_apply, Pi.smul_apply, hk2, one_smul] at hp hu ⊢
      rw [hp, hu]
      have hchar2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
      have : ((Pi.single (M := fun _ => ZMod 2) i 1) ℓ + (∑ j ∈ Finset.univ \ unionR, colVec G j) ℓ) +
          (∑ j ∈ Finset.univ \ unionR, colVec G j) ℓ = (Pi.single (M := fun _ => ZMod 2) i 1) ℓ := by
        rw [add_assoc, hchar2, add_zero]
      exact this

/-- Puncturing one column from a `(k + 1)`-PIR code yields a `k`-PIR code of length `n - 1`. -/
lemma puncture_one_column {s n k : ℕ} (hs : 1 ≤ s) (G : Matrix (Fin s) (Fin n) (ZMod 2))
    (hG : IsPirCode s n (k + 1) G) :
    1 ≤ n ∧ ∃ G' : Matrix (Fin s) (Fin (n - 1)) (ZMod 2), IsPirCode s (n - 1) k G' := by
  have hn : 1 ≤ n := le_trans hs (le_length_of_pirCode (by omega) G hG)
  refine ⟨hn, ?_⟩
  let castFin : Fin (n - 1) → Fin n := fun j => ⟨j.val, by omega⟩
  let G' : Matrix (Fin s) (Fin (n - 1)) (ZMod 2) := Matrix.of fun i j => G i (castFin j)
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  refine ⟨G', ?_⟩
  intro i
  rcases hG i with ⟨R, hdisj, hsum⟩
  -- At most one recovery set contains `lastIdx`.
  have hex_avoid : ∃ f : Fin k ↪ Fin (k + 1), ∀ a : Fin k, lastIdx ∉ R (f a) := by
    by_cases hhit : ∃ a0 : Fin (k + 1), lastIdx ∈ R a0
    · rcases hhit with ⟨a0, ha0⟩
      refine ⟨Fin.succAboveEmb a0, fun a => ?_⟩
      intro hmem
      have hne : a0 ≠ a0.succAbove a := (Fin.succAbove_ne a0 a).symm
      exact Finset.disjoint_left.mp (hdisj hne) ha0 hmem
    · push Not at hhit
      exact ⟨⟨Fin.castSucc, Fin.castSucc_injective k⟩, fun a => hhit _⟩
  rcases hex_avoid with ⟨f, hf⟩
  let R' : Fin k → Finset (Fin (n - 1)) := fun a =>
    Finset.univ.filter (fun j => castFin j ∈ R (f a))
  refine ⟨R', ?_, ?_⟩
  · intro a b hab
    rw [Finset.disjoint_left]
    intro j hja hjb
    simp only [R', Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
    exact Finset.disjoint_left.mp (hdisj (f.injective.ne hab)) hja hjb
  · intro a
    have hbij : ∑ j ∈ R' a, colVec G' j = ∑ j ∈ R (f a), colVec G j := by
      refine Finset.sum_nbij castFin ?_ ?_ ?_ ?_
      · intro j hj
        simp only [R', Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj
      · intro j1 _ j2 _ h
        exact Fin.ext (by simpa [castFin] using congrArg Fin.val h)
      · intro y hy
        have hyne : y ≠ lastIdx := fun heq => hf a (heq ▸ hy)
        have hlt : y.val < n - 1 := by
          have := y.isLt
          have hne : y.val ≠ n - 1 := fun h => hyne (Fin.ext h)
          omega
        refine ⟨⟨y.val, hlt⟩, ?_, Fin.ext rfl⟩
        simpa [R', castFin] using hy
      · intro j _; ext ℓ; simp [colVec, G']
    rw [hbij, hsum (f a)]

/-- Exact even-server identity (Eq. (3) in the paper):
`r_PIR(s, 2t) = r_PIR(s, 2t - 1) + 1` for all `s, t ≥ 1`. -/
theorem even_server_identity {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    N_pir s (2 * t) = N_pir s (2 * t - 1) + 1 ∧
    r_pir s (2 * t) = r_pir s (2 * t - 1) + 1 := by
  have hk_eq : 2 * t = (2 * t - 1) + 1 := by omega
  have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
  have hup : N_pir s (2 * t) ≤ N_pir s (2 * t - 1) + 1 := by
    rcases N_pir_spec s (2 * t - 1) with ⟨G, hG⟩
    rcases append_overall_parity hodd G hG with ⟨G', hG'⟩
    rw [hk_eq]
    exact N_pir_le_of_pirCode G' hG'
  have hlo : N_pir s (2 * t - 1) + 1 ≤ N_pir s (2 * t) := by
    rcases N_pir_spec s (2 * t) with ⟨G, hG⟩
    have hG' : IsPirCode s (N_pir s (2 * t)) ((2 * t - 1) + 1) G := by rwa [← hk_eq]
    rcases puncture_one_column hs G hG' with ⟨hn, G', hG''⟩
    have hle := N_pir_le_of_pirCode G' hG''
    omega
  have hN : N_pir s (2 * t) = N_pir s (2 * t - 1) + 1 := le_antisymm hup hlo
  have hsle : s ≤ N_pir s (2 * t - 1) := s_le_N_pir (by omega)
  refine ⟨hN, ?_⟩
  unfold r_pir
  omega

/-- Quadratic-to-ceiling helper: if `c ≤ r * (r - 1)` for `r ≥ 1`, then
`⌈√(c + 1/4) + 1/2⌉₊ ≤ r`. -/
lemma nat_ceil_sqrt_le_of_mul_pred {c r : ℕ} (hr : 1 ≤ r) (h : c ≤ r * (r - 1)) :
    Nat.ceil (Real.sqrt ((c : ℝ) + 1 / 4) + 1 / 2) ≤ r := by
  rw [Nat.ceil_le]
  have hreal : (c : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 1) := by
    have h1 : ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
    rw [← h1]
    exact_mod_cast h
  have hsq : (c : ℝ) + 1 / 4 ≤ ((r : ℝ) - 1 / 2) ^ 2 := by nlinarith
  have hr_half : (0 : ℝ) ≤ (r : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hsqrt : Real.sqrt ((c : ℝ) + 1 / 4) ≤ (r : ℝ) - 1 / 2 := by
    calc Real.sqrt ((c : ℝ) + 1 / 4)
        ≤ Real.sqrt (((r : ℝ) - 1 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (r : ℝ) - 1 / 2 := Real.sqrt_sq hr_half
  linarith

end InfoTheory.PaperProofs.LiftedAffinePirCodes
