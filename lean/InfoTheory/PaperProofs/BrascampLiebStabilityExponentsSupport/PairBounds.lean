import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CoordinateData

/-! # The constant `K_*` and the separation of the blocks

`σ` is the least total weight of the sets that contain one block and miss another. It always
satisfies `1/σ ≤ K_* ≤ (r-1)/σ`, and both ends are attained. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open Finset

section Sep
variable {J : Type*} [Fintype J] {r : ℕ} (A : J → BlockSet r) (c : J → ℝ)

/-- Total weight of the sets containing `i` and missing `k`. -/
def sepWeight (i k : Fin r) : ℝ := ∑ j, if i ∈ A j ∧ k ∉ A j then c j else 0

theorem offDiag_nonempty' (hr : 2 ≤ r) : (univ.offDiag : Finset (Fin r × Fin r)).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩

/-- The separation `σ`. -/
def separation (hr : 2 ≤ r) : ℝ :=
  (univ.offDiag : Finset (Fin r × Fin r)).inf' (offDiag_nonempty' hr) fun p => sepWeight A c p.1 p.2

theorem separation_le (hr : 2 ≤ r) {i k : Fin r} (h : i ≠ k) :
    separation A c hr ≤ sepWeight A c i k :=
  Finset.inf'_le (fun p : Fin r × Fin r => sepWeight A c p.1 p.2) (b := (i, k)) (by simp [h])

theorem separation_attained (hr : 2 ≤ r) :
    ∃ i k : Fin r, i ≠ k ∧ separation A c hr = sepWeight A c i k := by
  obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_inf' (offDiag_nonempty' hr)
    fun p : Fin r × Fin r => sepWeight A c p.1 p.2
  exact ⟨p.1, p.2, by simpa using hp, h⟩

variable {A c}

theorem sum_mem_eq_one (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (k : Fin r) :
    ∑ j, (if k ∈ A j then c j else 0) = 1 := by
  rw [← Finset.sum_filter]; exact hbal k

theorem one_add_sepWeight_le (hc : ∀ j, 0 < c j) (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1)
    {S : BlockSet r} {i k : Fin r} (hi : i ∈ S) (hk : k ∈ S) :
    1 + sepWeight A c i k ≤ touchingWeight A c S := by
  rw [← sum_mem_eq_one hbal k, sepWeight, ← Finset.sum_add_distrib, touchingWeight]
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hc j
  by_cases h1 : k ∈ A j
  · have h2 : hit S (A j) = 1 := if_pos ⟨k, Finset.mem_inter.mpr ⟨hk, h1⟩⟩
    simp [h1, h2]
  · by_cases h3 : i ∈ A j
    · have h2 : hit S (A j) = 1 := if_pos ⟨i, Finset.mem_inter.mpr ⟨hi, h3⟩⟩
      simp [h1, h2, h3]
    · have h2 : 0 ≤ hit S (A j) := by unfold hit; split_ifs <;> norm_num
      simp only [h1, h3, if_false, false_and, add_zero]
      exact mul_nonneg h0.le h2

theorem touchingWeight_pair (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (i k : Fin r) :
    touchingWeight A c {i, k} = 1 + sepWeight A c i k := by
  rw [← sum_mem_eq_one hbal k, sepWeight, ← Finset.sum_add_distrib, touchingWeight]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (({i, k} : BlockSet r) ∩ A j).Nonempty ↔ i ∈ A j ∨ k ∈ A j := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_insert.mp h1 with rfl | h1
      · exact Or.inl h2
      · rw [Finset.mem_singleton] at h1; subst h1; exact Or.inr h2
    · rintro (h | h)
      · exact ⟨i, by simp [h]⟩
      · exact ⟨k, by simp [h]⟩
  unfold hit
  by_cases h1 : k ∈ A j <;> by_cases h2 : i ∈ A j <;> simp [h, h1, h2]

/-- **Comparison with the pairwise bounds.** `0 < σ` and `1/σ ≤ K_* ≤ (r-1)/σ`. -/
theorem commutingConstant_bounds (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (hinj : Function.Injective (incident A)) :
    0 < separation A c hr ∧ 1 / separation A c hr ≤ commutingConstant A c hr ∧
      commutingConstant A c hr ≤ ((r : ℝ) - 1) / separation A c hr := by
  obtain ⟨i, k, hik, he⟩ := separation_attained A c hr
  have hcard : ({i, k} : BlockSet r).card = 2 := Finset.card_pair hik
  have hpos : 0 < separation A c hr := by
    have := touchingWeight_gt_one A c hc hbal hinj (S := {i, k}) hcard.ge
    rw [touchingWeight_pair hbal, ← he] at this
    linarith
  refine ⟨hpos, ?_, ?_⟩
  · have h := le_commutingConstant A c hr (S := {i, k}) hcard.ge
    unfold coverageRatio at h
    rw [touchingWeight_pair hbal, ← he, hcard] at h
    convert h using 1
    norm_num
  · obtain ⟨S, hS, h⟩ := commutingConstant_attained A c hr
    rw [← h]
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
    have h1 := one_add_sepWeight_le hc hbal ha hb
    have h2 := separation_le A c hr hab
    have h3 : (S.card : ℝ) ≤ r := by
      exact_mod_cast (show S.card ≤ r by simpa using Finset.card_le_univ S)
    have h4 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    unfold coverageRatio
    exact div_le_div₀ (by linarith) (by linarith) hpos (by linarith)

end Sep

/-- The comparison for a geometric datum with at least two blocks. -/
theorem Datum.IsGeom.Kstar_bounds {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
    {D : Datum ι V H} (hG : D.IsGeom) (hr : 2 ≤ D.r) :
    0 < separation D.blk D.c hr ∧ 1 / separation D.blk D.c hr ≤ D.Kstar hr ∧
      D.Kstar hr ≤ ((D.r : ℝ) - 1) / separation D.blk D.c hr :=
  commutingConstant_bounds hr D.cpos (Datum.balance hG.resolve) Datum.incident_injective

/-- The upper end is attained: for Loomis–Whitney, `σ = 1/(r-1)` and `K_* = (r-1)² = (r-1)/σ`. -/
theorem loomisWhitney_separation {r : ℕ} (hr : 2 ≤ r) :
    separation (fun j : Fin r => (univ.erase j : BlockSet r)) (fun _ => 1 / ((r : ℝ) - 1)) hr =
      1 / ((r : ℝ) - 1) ∧
    commutingConstant (fun j : Fin r => (univ.erase j : BlockSet r))
      (fun _ => 1 / ((r : ℝ) - 1)) hr = ((r : ℝ) - 1) ^ 2 := by
  refine ⟨?_, commutingConstant_loomisWhitney hr⟩
  obtain ⟨i, k, hik, he⟩ := separation_attained
    (fun j : Fin r => (univ.erase j : BlockSet r)) (fun _ => 1 / ((r : ℝ) - 1)) hr
  rw [he, sepWeight, Finset.sum_eq_single k]
  · simp [hik]
  · intro j _ hj
    simp [hj.symm]
  · simp

/-! ### The lower end -/

section Pair
variable {r : ℕ} (hr : 2 ≤ r) (η : ℝ)

/-- All singletons, and the pair formed by the first two blocks. -/
def pairIncidence : Fin r ⊕ Unit → BlockSet r
  | Sum.inl i => {i}
  | Sum.inr _ => {⟨0, by omega⟩, ⟨1, by omega⟩}

/-- Weight `η` on the first two singletons, `1` on the others, `1 - η` on the pair. -/
def pairWeight : Fin r ⊕ Unit → ℝ
  | Sum.inl i => if i.1 < 2 then η else 1
  | Sum.inr _ => 1 - η

theorem mem_pairIncidence_inr (i : Fin r) (u : Unit) :
    i ∈ pairIncidence hr (Sum.inr u) ↔ i.1 < 2 := by
  simp only [pairIncidence, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

variable {η} (h0 : 0 < η) (h1 : η < 1)
include h0 h1

theorem pairWeight_pos (j : Fin r ⊕ Unit) : 0 < pairWeight η j := by
  rcases j with i | u
  · simp only [pairWeight]; split_ifs <;> linarith
  · simp only [pairWeight]; linarith

omit h0 h1 in
theorem pair_balanced (i : Fin r) :
    ∑ j ∈ incident (pairIncidence hr) i, pairWeight η j = 1 := by
  unfold incident
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_eq_single i]
  · simp only [mem_pairIncidence_inr, Finset.univ_unique, Finset.sum_singleton, pairWeight]
    simp only [pairIncidence, Finset.mem_singleton, if_true]
    split_ifs <;> ring
  · intro k _ hk
    simp [pairIncidence, hk.symm]
  · simp

omit h0 h1 in
theorem pair_injective : Function.Injective (incident (pairIncidence hr)) := by
  intro i k h
  have h2 : (Sum.inl i : Fin r ⊕ Unit) ∈ incident (pairIncidence hr) k := by
    rw [← h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩
  have h3 : k = i := Finset.mem_singleton.mp (Finset.mem_filter.mp h2).2
  exact h3.symm

theorem pair_touching_ge {S : BlockSet r} (hS : 2 ≤ S.card) :
    1 + η * ((S.card : ℝ) - 1) ≤ touchingWeight (pairIncidence hr) (pairWeight η) S := by
  have e : touchingWeight (pairIncidence hr) (pairWeight η) S =
      ∑ i ∈ S, (if i.1 < 2 then η else 1) +
        (1 - η) * hit S (pairIncidence hr (Sum.inr ())) := by
    unfold touchingWeight
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
      rw [Finset.sum_eq_zero (s := univ.filter fun i => i ∉ S)]
      · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [pairIncidence, pairWeight, hit_singleton, if_pos hi, mul_one]
      · intro i hi
        simp only [pairIncidence, hit_singleton, if_neg (Finset.mem_filter.mp hi).2, mul_zero]
    · simp [pairWeight]
  have hge : ∀ i : Fin r, η ≤ if i.1 < 2 then η else 1 := fun i => by split_ifs <;> linarith
  have hh : 0 ≤ hit S (pairIncidence hr (Sum.inr ())) := by unfold hit; split_ifs <;> norm_num
  rw [e]
  by_cases hex : ∃ a ∈ S, ¬ a.1 < 2
  · obtain ⟨a, ha, ha2⟩ := hex
    rw [← Finset.add_sum_erase S _ ha, if_neg ha2]
    have h3 := Finset.card_nsmul_le_sum (S.erase a) (fun i => if i.1 < 2 then η else 1) η
      fun i _ => hge i
    rw [Finset.card_erase_of_mem ha, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at h3
    have h4 := mul_nonneg (show 0 ≤ 1 - η by linarith) hh
    linarith
  · push Not at hex
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have h3 : hit S (pairIncidence hr (Sum.inr ())) = 1 :=
      if_pos ⟨a, Finset.mem_inter.mpr ⟨ha, (mem_pairIncidence_inr hr a ()).mpr (hex a ha)⟩⟩
    have h4 := Finset.card_nsmul_le_sum S (fun i => if i.1 < 2 then η else 1) η fun i _ => hge i
    rw [nsmul_eq_mul] at h4
    rw [h3]
    linarith

/-- The lower end is attained: here `σ = η` and `K_* = 1/η = 1/σ`, for every number `r` of
blocks, while `(r-1)/σ` is `r - 1` times larger. -/
theorem pair_constant :
    separation (pairIncidence hr) (pairWeight η) hr = η ∧
      commutingConstant (pairIncidence hr) (pairWeight η) hr = 1 / η := by
  have hb := commutingConstant_bounds hr (pairWeight_pos h0 h1) (pair_balanced hr (η := η))
    (pair_injective hr)
  have hle : commutingConstant (pairIncidence hr) (pairWeight η) hr ≤ 1 / η := by
    obtain ⟨S, hS, h⟩ := commutingConstant_attained (pairIncidence hr) (pairWeight η) hr
    have h2 := pair_touching_ge hr h0 h1 hS
    have h3 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    have h4 : 0 < η * ((S.card : ℝ) - 1) := mul_pos h0 (by linarith)
    rw [← h, coverageRatio, div_le_div_iff₀ (by linarith) h0]
    linarith
  have hsep : separation (pairIncidence hr) (pairWeight η) hr ≤ η := by
    let a : Fin r := ⟨0, by omega⟩
    let b : Fin r := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    refine (separation_le _ _ hr hab).trans (le_of_eq ?_)
    rw [sepWeight, Fintype.sum_sum_type, Finset.sum_eq_single a]
    · have h5 : ¬ (a ∈ pairIncidence hr (Sum.inr ()) ∧ b ∉ pairIncidence hr (Sum.inr ())) := by
        rw [mem_pairIncidence_inr, mem_pairIncidence_inr]; simp [a, b]
      have h6 : a ∈ pairIncidence hr (Sum.inl a) ∧ b ∉ pairIncidence hr (Sum.inl a) := by
        simp [pairIncidence, hab.symm]
      rw [if_pos h6, Finset.univ_unique, Finset.sum_singleton, if_neg h5]
      simp [pairWeight, a]
    · intro i _ hi
      simp [pairIncidence, hi.symm]
    · simp
  have h7 : 1 / η ≤ 1 / separation (pairIncidence hr) (pairWeight η) hr :=
    one_div_le_one_div_of_le hb.1 hsep
  have hK : commutingConstant (pairIncidence hr) (pairWeight η) hr = 1 / η :=
    le_antisymm hle (h7.trans hb.2.1)
  refine ⟨le_antisymm hsep ?_, hK⟩
  have h8 := hb.2.1
  rw [hK] at h8
  exact (one_div_le_one_div hb.1 h0).mp h8

/-- The pair family as an actual datum on `ℝ^r`: `D(X ‖ E) ≤ δ(X)/η`, with equality for a family
of laws. -/
theorem pair_sharp
    (hBL : GeometricBrascampLieb (Fin r ⊕ Unit) (EuclideanSpace ℝ (Fin r))
      (fun j => EuclideanSpace ℝ (pairIncidence hr j))) :
    (∀ μ, IsAdm μ → (coordDatum (pairIncidence hr) (pairWeight η) (pairWeight_pos h0 h1)).klE μ ≤
      ENNReal.ofReal
        (1 / η * (coordDatum (pairIncidence hr) (pairWeight η) (pairWeight_pos h0 h1)).deficit μ)) ∧
    ∃ X : ℝ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin r)), ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      IsAdm (X t) ∧
      0 < (coordDatum (pairIncidence hr) (pairWeight η) (pairWeight_pos h0 h1)).deficit (X t) ∧
      (coordDatum (pairIncidence hr) (pairWeight η) (pairWeight_pos h0 h1)).klE (X t) =
        ENNReal.ofReal (1 / η *
          (coordDatum (pairIncidence hr) (pairWeight η) (pairWeight_pos h0 h1)).deficit (X t)) := by
  have h := coord_sharp (pairIncidence hr) (pairWeight η) (pairWeight_pos h0 h1) hBL
    (pair_balanced hr) (pair_injective hr) hr
  rw [(pair_constant hr h0 h1).2] at h
  exact h

end Pair

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
