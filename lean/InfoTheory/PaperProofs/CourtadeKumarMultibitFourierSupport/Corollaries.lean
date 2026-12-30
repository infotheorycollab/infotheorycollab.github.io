import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.LevelOne

/-!
# Corollaries 1 and 2

* Corollary 1: the average pairwise Hamming distance of a code `C ⊆ {0,1}^n` with `M` words
  satisfies `d̄(C) ≥ (n-1)/2 - 2^{n-3}/M`, with equality exactly for subcubes of codimension
  two or three.
* Corollary 2: the high-noise coefficient `B(f) = ∑_u W(A_u)/a(A_u)` of a quantizer with at
  most `K` cells satisfies `B(f) ≤ 1 + K/4`; for three bits `B ≤ 3` with equality exactly for
  tilings by codimension-three subcubes, and for two bits `B ≤ 2` with equality exactly for
  tilings by codimension-two subcubes.
-/

open scoped BigOperators
open Real InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

theorem card_cube (n : ℕ) : (Fintype.card (Cube n) : ℝ) = 2 ^ n := by
  simp [Cube]

theorem avg_ind_mul {n : ℕ} (A : Finset (Cube n)) (g : Cube n → ℝ) :
    avg (fun x => ind A x * g x) = (∑ x ∈ A, g x) / 2 ^ n := by
  unfold avg ind
  rw [card_cube]
  congr 1
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem centroid_eq_sum {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) (i : Fin n) :
    centroid A i = (∑ x ∈ A, sgn (x i)) / A.card := by
  unfold centroid coef
  rw [avg_ind_mul, mass_eq_card]
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  have : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  field_simp

/-! ### Lemmas 3 and 4 in the printed form -/

/-- **Lemma 2.** `W(A) ≤ a/2` (i.e. `a v ≤ 1/2`), with equality iff `A` is a subcube of
codimension one or two. -/
theorem lemma3 {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) :
    W A ≤ mass A / 2 ∧ (W A = mass A / 2 ↔
      ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 1 ∨ I.card = 2) ∧ A = subcube I σ) := by
  refine ⟨W_le_half A, fwy_eq hA, ?_⟩
  rintro ⟨I, σ, hI, rfl⟩
  rw [W_subcube, mass_subcube]
  rcases hI with h | h <;> rw [h] <;> norm_num

/-- **Lemma 3** (variable-threshold stop-loss), printed form `a(v-1) ≤ E[(|S| - (v+1)/2)₊]`. -/
theorem lemma4 {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) :
    mass A * (∑ i, centroid A i ^ 2 - 1) ≤
      avg (fun x => max (|rsum (centroid A) x| - (∑ i, centroid A i ^ 2 + 1) / 2) 0) := by
  have h := stoploss hA (t := (∑ i, centroid A i ^ 2 + 1) / 2) (by positivity)
  have e : mass A * (∑ i, centroid A i ^ 2 - 1) =
      2 * (mass A * (∑ i, centroid A i ^ 2 - (∑ i, centroid A i ^ 2 + 1) / 2)) := by ring
  rw [e]; linarith

/-! ### Corollary 1 -/

/-- Hamming distance: the number of coordinates in which `x` and `y` differ. -/
def hdist {n : ℕ} (x y : Cube n) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

/-- Average Hamming distance between two independent uniform words of `C`. -/
noncomputable def avgDist {n : ℕ} (C : Finset (Cube n)) : ℝ :=
  (∑ x ∈ C, ∑ y ∈ C, (hdist x y : ℝ)) / (C.card : ℝ) ^ 2

theorem ne_indicator (a b : Fin 2) : (if a ≠ b then (1 : ℝ) else 0) = (1 - sgn a * sgn b) / 2 := by
  fin_cases a <;> fin_cases b <;> simp [sgn] <;> norm_num

theorem sum_pair_sgn {n : ℕ} (C : Finset (Cube n)) (i : Fin n) :
    ∑ x ∈ C, ∑ y ∈ C, (1 - sgn (x i) * sgn (y i)) / 2 =
      ((C.card : ℝ) ^ 2 - (∑ x ∈ C, sgn (x i)) ^ 2) / 2 := by
  have h1 : ∀ x y : Cube n, (1 - sgn (x i) * sgn (y i)) / 2 =
      1 / 2 - 1 / 2 * (sgn (x i) * sgn (y i)) := fun _ _ => by ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [sq (∑ x ∈ C, sgn (x i)), Finset.sum_mul]
  ring

theorem avgDist_eq {n : ℕ} {C : Finset (Cube n)} (hC : C.Nonempty) :
    avgDist C = ((n : ℝ) - ∑ i, centroid C i ^ 2) / 2 := by
  have hM : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hd : ∀ x y : Cube n, (hdist x y : ℝ) = ∑ i, (1 - sgn (x i) * sgn (y i)) / 2 := by
    intro x y
    unfold hdist
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => ne_indicator (x i) (y i)
  calc avgDist C
      = (∑ x ∈ C, ∑ y ∈ C, ∑ i, (1 - sgn (x i) * sgn (y i)) / 2) / (C.card : ℝ) ^ 2 := by
        unfold avgDist; simp_rw [hd]
    _ = (∑ i, ∑ x ∈ C, ∑ y ∈ C, (1 - sgn (x i) * sgn (y i)) / 2) / (C.card : ℝ) ^ 2 := by
        congr 1
        calc (∑ x ∈ C, ∑ y ∈ C, ∑ i, (1 - sgn (x i) * sgn (y i)) / 2)
            = ∑ x ∈ C, ∑ i, ∑ y ∈ C, (1 - sgn (x i) * sgn (y i)) / 2 :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ i, ∑ x ∈ C, ∑ y ∈ C, (1 - sgn (x i) * sgn (y i)) / 2 := Finset.sum_comm
    _ = (∑ i, ((C.card : ℝ) ^ 2 - (∑ x ∈ C, sgn (x i)) ^ 2) / 2) / (C.card : ℝ) ^ 2 := by
        simp_rw [sum_pair_sgn]
    _ = ((n : ℝ) - ∑ i, centroid C i ^ 2) / 2 := by
        have hn : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
        rw [hn, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [centroid_eq_sum hC, div_pow]
        first | (field_simp; done) | (field_simp; ring)

/-- **Corollary 1 (average distance).** -/
theorem avg_distance (hFH : FangHuangMajorant) {n : ℕ} {C : Finset (Cube n)}
    (hC : C.Nonempty) :
    ((n : ℝ) - 1) / 2 - 2 ^ n / (8 * C.card) ≤ avgDist C ∧
      (avgDist C = ((n : ℝ) - 1) / 2 - 2 ^ n / (8 * C.card) ↔
        ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 2 ∨ I.card = 3) ∧ C = subcube I σ) := by
  obtain ⟨hle, hiff⟩ := levelone hFH hC
  have hW := W_eq_mass_sq_mul hC
  have hsq : 0 < mass C ^ 2 := by have := mass_pos hC; positivity
  have hMpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have e : mass C ^ 2 + mass C / 4 = mass C ^ 2 * (1 + 2 ^ n / (4 * C.card)) := by
    rw [mass_eq_card]; first | (field_simp; done) | (field_simp; ring)
  rw [hW, e] at hle hiff
  have hv := le_of_mul_le_mul_left hle hsq
  rw [avgDist_eq hC]
  have e2 : ((n : ℝ) - 1) / 2 - 2 ^ n / (8 * C.card) =
      ((n : ℝ) - (1 + 2 ^ n / (4 * C.card))) / 2 := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e2]
  refine ⟨by linarith, ?_⟩
  rw [← hiff]
  constructor
  · intro h
    have : ∑ i, centroid C i ^ 2 = 1 + 2 ^ n / (4 * C.card) := by linarith
    rw [this]
  · intro h
    have := mul_left_cancel₀ hsq.ne' h
    rw [this]

/-! ### Corollary 2 -/

/-- The cell `A_u = f⁻¹(u)`. -/
def cell {n K : ℕ} (f : Cube n → Fin K) (u : Fin K) : Finset (Cube n) :=
  Finset.univ.filter (fun x => f x = u)

/-- The high-noise coefficient `B(f) = ∑_u a_u ‖c(A_u)‖² = ∑_u W(A_u)/a(A_u)`. -/
noncomputable def Bcoef {n K : ℕ} (f : Cube n → Fin K) : ℝ :=
  ∑ u, W (cell f u) / mass (cell f u)

theorem sum_mass_cell {n K : ℕ} (f : Cube n → Fin K) : ∑ u, mass (cell f u) = 1 := by
  have h := avg_sum (fun x (u : Fin K) => ind (cell f u) x)
  unfold mass
  rw [← h]
  have : ∀ x : Cube n, ∑ u, ind (cell f u) x = 1 := by
    intro x
    unfold ind cell
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  simp_rw [this]; exact avg_const 1

theorem W_div_mass_le {n : ℕ} (hFH : FangHuangMajorant) (A : Finset (Cube n)) :
    W A / mass A ≤ mass A + 1 / 4 := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst h; rw [W_empty, mass_empty]; norm_num
  · have ha := mass_pos h
    rw [div_le_iff₀ ha]
    have := (levelone hFH h).1
    nlinarith

theorem W_div_mass_le_half {n : ℕ} (A : Finset (Cube n)) : W A / mass A ≤ 1 / 2 := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst h; rw [W_empty, mass_empty]; norm_num
  · rw [div_le_iff₀ (mass_pos h)]; have := W_le_half A; linarith

/-- **Corollary 2, general bound.** -/
theorem Bcoef_le (hFH : FangHuangMajorant) {n K : ℕ} (f : Cube n → Fin K) :
    Bcoef f ≤ 1 + K / 4 := by
  unfold Bcoef
  calc ∑ u, W (cell f u) / mass (cell f u) ≤ ∑ u, (mass (cell f u) + 1 / 4) :=
        Finset.sum_le_sum fun u _ => W_div_mass_le hFH _
    _ = 1 + K / 4 := by
        rw [Finset.sum_add_distrib, sum_mass_cell, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring

theorem eq_of_sum_eq_of_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∑ i ∈ s, f i = ∑ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  have := (Finset.sum_eq_sum_iff_of_le hle).mp heq
  exact this

/-- Masses at least `b` summing to `K b` are all equal to `b`. -/
theorem all_eq_of_ge {K : ℕ} (m : Fin K → ℝ) (b : ℝ) (hge : ∀ u, b ≤ m u)
    (hsum : ∑ u, m u = K * b) : ∀ u, m u = b := by
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => b) (g := m)
    (fun u _ => hge u)).mp (by rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul])
  exact fun u => (h u (Finset.mem_univ u)).symm

/-- **Corollary 2, three bits.** `B(f) ≤ 3`, with equality iff every cell is a codimension-three
subcube. -/
theorem Bcoef_three (hFH : FangHuangMajorant) {n : ℕ} (f : Cube n → Fin 8) :
    Bcoef f ≤ 3 ∧ (Bcoef f = 3 ↔
      ∀ u, ∃ (I : Finset (Fin n)) (σ : Cube n), I.card = 3 ∧ cell f u = subcube I σ) := by
  have hle := Bcoef_le hFH f
  norm_num at hle
  refine ⟨hle, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hterm : ∀ u ∈ Finset.univ, W (cell f u) / mass (cell f u) = mass (cell f u) + 1 / 4 := by
      apply eq_of_sum_eq_of_le _ _ _ (fun u _ => W_div_mass_le hFH _)
      unfold Bcoef at h
      rw [h, Finset.sum_add_distrib, sum_mass_cell]; norm_num
    have hne : ∀ u, (cell f u).Nonempty := by
      intro u
      by_contra hu
      rw [Finset.not_nonempty_iff_eq_empty] at hu
      have := hterm u (Finset.mem_univ u)
      rw [hu, W_empty, mass_empty] at this; norm_num at this
    have hsub : ∀ u, ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 2 ∨ I.card = 3) ∧
        cell f u = subcube I σ := by
      intro u
      have ha := mass_pos (hne u)
      have := hterm u (Finset.mem_univ u)
      rw [div_eq_iff ha.ne'] at this
      exact (levelone hFH (hne u)).2.mp (by rw [this]; ring)
    have hge : ∀ u, 1 / 8 ≤ mass (cell f u) := by
      intro u
      obtain ⟨I, σ, hI, hc⟩ := hsub u
      rw [hc, mass_subcube]; rcases hI with h | h <;> rw [h] <;> norm_num
    have hall := all_eq_of_ge (fun u => mass (cell f u)) (1 / 8) hge
      (by rw [sum_mass_cell]; norm_num)
    intro u
    obtain ⟨I, σ, hI, hc⟩ := hsub u
    refine ⟨I, σ, ?_, hc⟩
    have := hall u
    rw [hc, mass_subcube] at this
    rcases hI with h | h
    · rw [h] at this; norm_num at this
    · exact h
  · unfold Bcoef
    have : ∀ u, W (cell f u) / mass (cell f u) = 3 / 8 := by
      intro u
      obtain ⟨I, σ, hI, hc⟩ := h u
      rw [hc, W_subcube, mass_subcube, hI]; norm_num
    simp_rw [this]; norm_num

/-- **Corollary 2, two bits.** `B(f) ≤ 2`, with equality iff every cell is a codimension-two
subcube. -/
theorem Bcoef_two {n : ℕ} (f : Cube n → Fin 4) :
    Bcoef f ≤ 2 ∧ (Bcoef f = 2 ↔
      ∀ u, ∃ (I : Finset (Fin n)) (σ : Cube n), I.card = 2 ∧ cell f u = subcube I σ) := by
  have hle : Bcoef f ≤ 2 := by
    unfold Bcoef
    calc ∑ u, W (cell f u) / mass (cell f u) ≤ ∑ _u : Fin 4, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun u _ => W_div_mass_le_half _
      _ = 2 := by norm_num
  refine ⟨hle, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hterm : ∀ u ∈ Finset.univ, W (cell f u) / mass (cell f u) = 1 / 2 := by
      apply eq_of_sum_eq_of_le _ _ (fun _ => 1 / 2) (fun u _ => W_div_mass_le_half _)
      unfold Bcoef at h; rw [h]; norm_num
    have hne : ∀ u, (cell f u).Nonempty := by
      intro u
      by_contra hu
      rw [Finset.not_nonempty_iff_eq_empty] at hu
      have := hterm u (Finset.mem_univ u)
      rw [hu, W_empty, mass_empty] at this; norm_num at this
    have hsub : ∀ u, ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 1 ∨ I.card = 2) ∧
        cell f u = subcube I σ := by
      intro u
      have ha := mass_pos (hne u)
      have := hterm u (Finset.mem_univ u)
      rw [div_eq_iff ha.ne'] at this
      exact fwy_eq (hne u) (by rw [this]; ring)
    have hge : ∀ u, 1 / 4 ≤ mass (cell f u) := by
      intro u
      obtain ⟨I, σ, hI, hc⟩ := hsub u
      rw [hc, mass_subcube]; rcases hI with h | h <;> rw [h] <;> norm_num
    have hall := all_eq_of_ge (fun u => mass (cell f u)) (1 / 4) hge
      (by rw [sum_mass_cell]; norm_num)
    intro u
    obtain ⟨I, σ, hI, hc⟩ := hsub u
    refine ⟨I, σ, ?_, hc⟩
    have := hall u
    rw [hc, mass_subcube] at this
    rcases hI with h | h
    · rw [h] at this; norm_num at this
    · exact h
  · unfold Bcoef
    have : ∀ u, W (cell f u) / mass (cell f u) = 1 / 2 := by
      intro u
      obtain ⟨I, σ, hI, hc⟩ := h u
      rw [hc, W_subcube, mass_subcube, hI]; norm_num
    simp_rw [this]; norm_num

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
