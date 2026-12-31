import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-!
# Lemma 1 (`lem:exact-locality`): Exact Locality Below `d / 2`

Formalizes `lem:exact-locality` from Section IV-C (`sec:thm5`):
for a binary CSS code `(H_X, H_Z)` with `H_X H_Zᵀ = 0` and `X`-distance `d_X`,
if `|y| < d_X / 2` (i.e., `2 * |y| < d_X`) and `w ∈ y + row(H_X)` has minimum Hamming weight
`|w| = |y|_R ≤ |y|`, then every `G_check`-connected component `P_j` of `y + w` individually
satisfies `P_j ∈ row(H_X)` and `supp(P_j) ∩ supp(y) ≠ ∅`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality

/-- Support of a binary vector `v : Fin n → ZMod 2`. -/
def binSupp {n : ℕ} (v : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ 0

/-- Hamming weight of a binary vector `v : Fin n → ZMod 2`. -/
def binWeight {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (binSupp v).card

/-- Row space of a binary matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
def rowSpace {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range H)

/-- The check-adjacency graph `G_check` on `Fin n` induced by a check matrix `H_Z`:
two distinct qubits `q, q'` are adjacent iff they share a `Z`-check. -/
def checkGraph {mZ n : ℕ} (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)) : SimpleGraph (Fin n) where
  Adj q q' := q ≠ q' ∧ ∃ c : Fin mZ, HZ c q ≠ 0 ∧ HZ c q' ≠ 0
  symm := ⟨fun _ _ ⟨hne, c, h1, h2⟩ => ⟨hne.symm, c, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Restriction of a binary vector `v` to a subset `S : Finset (Fin n)`. -/
def restrictVec {n : ℕ} (v : Fin n → ZMod 2) (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then v i else 0

lemma binSupp_restrictVec {n : ℕ} (v : Fin n → ZMod 2) (S : Finset (Fin n)) :
    binSupp (restrictVec v S) = binSupp v ∩ S := by
  ext i
  simp only [binSupp, restrictVec, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  by_cases hi : i ∈ S <;> simp [hi]

lemma binWeight_restrictVec_le {n : ℕ} (v : Fin n → ZMod 2) (S : Finset (Fin n)) :
    binWeight (restrictVec v S) ≤ binWeight v := by
  unfold binWeight
  rw [binSupp_restrictVec]
  exact Finset.card_le_card Finset.inter_subset_left

lemma binWeight_add_le {n : ℕ} (u v : Fin n → ZMod 2) :
    binWeight (u + v) ≤ binWeight u + binWeight v := by
  unfold binWeight
  have hsub : binSupp (u + v) ⊆ binSupp u ∪ binSupp v := by
    intro i hi
    simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
    simp only [Finset.mem_union, binSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A `G_check`-isolated subset `S` of `supp(u)` (no `G_check`-edge leaves `S` into `supp(u) \ S`)
preserves zero `H_Z`-syndrome: if `H_Z u = 0`, then `H_Z (u|_S) = 0`. -/
lemma mulVec_restrict_eq_zero_of_isolated {mZ n : ℕ}
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2))
    {u : Fin n → ZMod 2} (hu : HZ *ᵥ u = 0)
    {S : Finset (Fin n)} (_hS : S ⊆ binSupp u)
    (hiso : ∀ q ∈ S, ∀ q' ∈ binSupp u, (checkGraph HZ).Adj q q' → q' ∈ S) :
    HZ *ᵥ restrictVec u S = 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  by_cases hex : ∃ q ∈ S, HZ c q ≠ 0
  · obtain ⟨q0, hq0S, hcq0⟩ := hex
    have hmatch : ∀ j : Fin n, HZ c j * restrictVec u S j = HZ c j * u j := by
      intro j
      by_cases hjS : j ∈ S
      · simp [restrictVec, hjS]
      · simp only [restrictVec, hjS, ↓reduceIte, mul_zero]
        by_cases hcj : HZ c j = 0
        · simp [hcj]
        · by_cases huj : u j = 0
          · simp [huj]
          · exfalso
            have hj_supp : j ∈ binSupp u := by simp [binSupp, huj]
            have hne : q0 ≠ j := fun h => hjS (h ▸ hq0S)
            exact hjS (hiso q0 hq0S j hj_supp ⟨hne, c, hcq0, hcj⟩)
    simp_rw [hmatch]
    exact congrFun hu c
  · push Not at hex
    apply Finset.sum_eq_zero
    intro j _
    by_cases hjS : j ∈ S
    · simp [hex j hjS]
    · simp [restrictVec, hjS]

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- **Lemma 1 (`lem:exact-locality`, Exact Locality Below `d / 2`):**
For any CSS code `(H_X, H_Z)` with `H_X H_Zᵀ = 0` and `X`-distance `d_X` (every vector in
`ker(H_Z) \ row(H_X)` has weight `≥ d_X`), if `2 * |y| < d_X` and `w ∈ y + row(H_X)` has
minimum Hamming weight among `y + row(H_X)`, then for every nonempty `G_check`-isolated
subset `S ⊆ supp(y + w)` (in particular, every `G_check`-connected component `P_j = (y + w)|_S`
of `y + w`):
1. `P_j ∈ row(H_X)`, and
2. `supp(P_j) ∩ supp(y) ≠ ∅`. -/
theorem lem_exact_locality {mX mZ n dX : ℕ}
    (HX : Matrix (Fin mX) (Fin n) (ZMod 2))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (hcss : ∀ s ∈ rowSpace HX, HZ *ᵥ s = 0)
    (hdist : ∀ v : Fin n → ZMod 2, HZ *ᵥ v = 0 → v ∉ rowSpace HX → dX ≤ binWeight v)
    {y w : Fin n → ZMod 2}
    (hy_small : 2 * binWeight y < dX)
    (hw_coset : y + w ∈ rowSpace HX)
    (hw_min : ∀ s ∈ rowSpace HX, binWeight w ≤ binWeight (w + s))
    {S : Finset (Fin n)} (hSne : S.Nonempty) (hSsub : S ⊆ binSupp (y + w))
    (hSiso : ∀ q ∈ S, ∀ q' ∈ binSupp (y + w), (checkGraph HZ).Adj q q' → q' ∈ S) :
    restrictVec (y + w) S ∈ rowSpace HX ∧
    (binSupp (restrictVec (y + w) S) ∩ binSupp y).Nonempty := by
  set P := restrictVec (y + w) S
  have hw_le_y : binWeight w ≤ binWeight y := by
    have h1 := hw_min (y + w) hw_coset
    have hwy : w + (y + w) = y := by
      ext i; simp only [Pi.add_apply]; rw [add_comm (y i) (w i), ← add_assoc, zmod2_add_self, zero_add]
    simpa [hwy] using h1
  have hHZ_yw : HZ *ᵥ (y + w) = 0 := hcss (y + w) hw_coset
  have hHZ_P : HZ *ᵥ P = 0 := mulVec_restrict_eq_zero_of_isolated HZ hHZ_yw hSsub hSiso
  have hP_wt : binWeight P < dX := by
    calc binWeight P ≤ binWeight (y + w) := binWeight_restrictVec_le (y + w) S
      _ ≤ binWeight y + binWeight w := binWeight_add_le y w
      _ ≤ binWeight y + binWeight y := Nat.add_le_add_left hw_le_y _
      _ = 2 * binWeight y := by omega
      _ < dX := hy_small
  have hP_mem : P ∈ rowSpace HX := by
    by_contra hnot
    exact (not_le_of_gt hP_wt) (hdist P hHZ_P hnot)
  refine ⟨hP_mem, ?_⟩
  by_contra hdisj
  rw [Finset.not_nonempty_iff_eq_empty] at hdisj
  have hP_supp : binSupp P = S := by
    rw [binSupp_restrictVec, Finset.inter_eq_right.mpr hSsub]
  -- If `S ∩ supp(y) = ∅`, then on `S`, `y = 0`, so `w = y + w = P ≠ 0` on `S`,
  -- hence `w + P` vanishes on `S` and agrees with `w` outside `S`, strictly reducing weight.
  have hsub_w : binSupp (w + P) ⊆ binSupp w \ S := by
    intro i hi
    simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
    rw [Finset.mem_sdiff]
    by_cases hiS : i ∈ S
    · exfalso
      have hy0 : y i = 0 := by
        by_contra hne
        have hmem : i ∈ binSupp P ∩ binSupp y := by
          rw [hP_supp]; exact Finset.mem_inter.mpr ⟨hiS, by simp [binSupp, hne]⟩
        rw [hdisj] at hmem
        exact Finset.notMem_empty i hmem
      have hPi : P i = w i := by simp [P, restrictVec, hiS, hy0]
      rw [hPi, zmod2_add_self] at hi
      exact hi rfl
    · refine ⟨?_, hiS⟩
      have hPi : P i = 0 := by simp [P, restrictVec, hiS]
      rw [hPi, add_zero] at hi
      simp [binSupp, hi]
  have hS_in_w : S ⊆ binSupp w := by
    intro i hiS
    have hi_yw : (y + w) i ≠ 0 := (Finset.mem_filter.mp (hSsub hiS)).2
    have hy0 : y i = 0 := by
      by_contra hne
      have hmem : i ∈ binSupp P ∩ binSupp y := by
        rw [hP_supp]; exact Finset.mem_inter.mpr ⟨hiS, by simp [binSupp, hne]⟩
      rw [hdisj] at hmem
      exact Finset.notMem_empty i hmem
    simp only [Pi.add_apply, hy0, zero_add] at hi_yw
    simp [binSupp, hi_yw]
  have hlt : binWeight (w + P) < binWeight w := by
    unfold binWeight
    calc (binSupp (w + P)).card ≤ (binSupp w \ S).card := Finset.card_le_card hsub_w
      _ = (binSupp w).card - S.card := Finset.card_sdiff_of_subset hS_in_w
      _ < (binSupp w).card := Nat.sub_lt (lt_of_lt_of_le hSne.card_pos (Finset.card_le_card hS_in_w))
          hSne.card_pos
  exact (not_le_of_gt hlt) (hw_min P hP_mem)

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality
