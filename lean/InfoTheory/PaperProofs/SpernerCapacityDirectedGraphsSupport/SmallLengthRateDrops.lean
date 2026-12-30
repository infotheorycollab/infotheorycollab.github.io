import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FixedLengthMask
import Mathlib.Data.Fin.SuccPred

/-! Frequency estimates for optimal fixed-length codebooks, used in Step 2 of
Theorem 5. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory

/-- The average fraction of coordinates occupied by a vertex in a fixed codebook. -/
def codebookVertexFrequency {V : Type*} {k : ℕ} (C : Finset (Fin k → V)) (v : V) : ℝ :=
  (∑ i : Fin k, ((C.filter (fun x => x i = v)).card : ℝ)) / ((k : ℝ) * (C.card : ℝ))

/-- For a nonempty codebook of positive length the vertex frequencies sum to one. -/
theorem sum_codebookVertexFrequency {V : Type*} [Fintype V] {k : ℕ} (hk : 0 < k)
    (C : Finset (Fin k → V)) (hC : C.Nonempty) : ∑ v : V, codebookVertexFrequency C v = 1 := by
  unfold codebookVertexFrequency
  rw [← Finset.sum_div, Finset.sum_comm]
  have hsum (i : Fin k) : ∑ v : V, ((C.filter (fun x => x i = v)).card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun x : Fin k → V => x i)
      (s := C) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_self (by positivity [hC.card_pos] : (k : ℝ) * (C.card : ℝ) ≠ 0)]

/-- Fixing one coordinate leaves a code of one shorter length after deletion. -/
theorem codebook_coordinate_fiber_card_le {V : Type*} [Fintype V] (D : DiGraph V) {k : ℕ}
    (C : Finset (Fin (k + 1) → V)) (hC : IsSpernerCode D (k + 1) C) (i : Fin (k + 1)) (v : V) :
    (C.filter (fun x => x i = v)).card ≤ spernerMaxCode D k := by
  let A := C.filter (fun x => x i = v)
  let erase (x : Fin (k + 1) → V) (j : Fin k) := x (i.succAbove j)
  have hinj : Set.InjOn erase A := by
    intro x hx y hy heq
    funext j
    by_cases hji : j = i
    · subst j
      exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hji
      exact congrFun heq a
  have himage : IsSpernerCode D k (A.image erase) := by
    rintro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj⟩ := hC a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (fun h => hxy (congrArg erase h))
    have hji : j ≠ i := by
      intro heq
      subst j
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at hj
      exact D.irrefl v hj
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hji
    exact ⟨a', hj⟩
  have hcard : (A.image erase).card = A.card := Finset.card_image_of_injOn hinj
  change A.card ≤ _
  rw [← hcard]
  by_cases hk : k = 0
  · subst k
    simp only [spernerMaxCode, if_pos rfl]
    exact Finset.card_le_one.mpr fun x _ y _ => funext fun j => Fin.elim0 j
  · unfold spernerMaxCode
    rw [if_neg hk]
    have hsup := Finset.le_sup (f := fun B : Finset (Fin k → V) =>
      if IsSpernerCode D k B then B.card else 0) (Finset.mem_univ (A.image erase))
    rwa [if_pos himage] at hsup

/-- Under a fixed optimal codebook of length `k + 1`, each frequency is at most
`W_k / W_{k+1}`. -/
theorem codebookVertexFrequency_le_rate_ratio {V : Type*} [Fintype V] (D : DiGraph V) {k : ℕ}
    (C : Finset (Fin (k + 1) → V)) (hC : IsSpernerCode D (k + 1) C) (hCne : C.Nonempty)
    (hCmax : C.card = spernerMaxCode D (k + 1)) (v : V) :
    codebookVertexFrequency C v ≤ (spernerMaxCode D k : ℝ) / (spernerMaxCode D (k + 1) : ℝ) := by
  have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hCR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
  unfold codebookVertexFrequency
  rw [← hCmax]
  calc
    _ ≤ (∑ _ : Fin (k + 1), (spernerMaxCode D k : ℝ)) / (((k + 1 : ℕ) : ℝ) * (C.card : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum fun i _ => by exact_mod_cast codebook_coordinate_fiber_card_le D C hC i v
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hkR.ne', hCR.ne']

/-- The mean mask size and the direct count of coordinate occurrences define the
same vertex frequency. -/
theorem codebookVertexFrequency_eq_mask {V : Type*} {k : ℕ} (hk : 0 < k)
    (C : Finset (Fin k → V)) (hC : C.Nonempty) (v : V) :
    let mask (x : Fin k → V) := Finset.univ.filter (fun i : Fin k => x i = v)
    let c (S : Finset (Fin k)) := ((C.filter (fun x => mask x = S)).card : ℝ)
    codebookVertexFrequency C v = (∑ S, c S / (C.card : ℝ) * (S.card : ℝ)) / (k : ℝ) := by
  intro mask c
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hCR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  have hRow (x : Fin k → V) : ((mask x).card : ℝ) = ∑ i : Fin k, if x i = v then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [mask]
  have hCol (i : Fin k) : ((C.filter (fun x => x i = v)).card : ℝ) =
      ∑ x ∈ C, if x i = v then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  have hDouble : (∑ i : Fin k, ((C.filter (fun x => x i = v)).card : ℝ)) =
      ∑ x ∈ C, ((mask x).card : ℝ) := by
    simp only [hCol, hRow]
    rw [Finset.sum_comm]
  have hGroup : ∑ x ∈ C, ((mask x).card : ℝ) = ∑ S, c S * (S.card : ℝ) := by
    calc
      _ = ∑ S : Finset (Fin k), ∑ x ∈ C.filter (fun x => mask x = S), ((mask x).card : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := mask) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S _
        rw [show (∑ x ∈ C.filter (fun x => mask x = S), ((mask x).card : ℝ)) =
          ∑ _x ∈ C.filter (fun x => mask x = S), (S.card : ℝ) from
            Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
          Finset.sum_const, nsmul_eq_mul]
  unfold codebookVertexFrequency
  rw [hDouble, hGroup, mul_comm (k : ℝ) (C.card : ℝ), ← div_div]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
