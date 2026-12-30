import Mathlib

/-! Breadth-first layers in a bipartite incidence system `A : L → Finset R` (checks `L`,
coordinates `R`), and the two-sided growth bounds used for the Moore converse, the violator
count and the switching argument. -/

open Finset

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R] (A : L → Finset R)

/-- The coordinates met by a set of checks. -/
noncomputable def nbhd (U : Finset L) : Finset R := U.biUnion A

theorem mem_nbhd {U : Finset L} {v : R} : v ∈ nbhd A U ↔ ∃ c ∈ U, v ∈ A c := by simp [nbhd]

theorem nbhd_mono {U V : Finset L} (h : U ⊆ V) : nbhd A U ⊆ nbhd A V :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem nbhd_insert (c : L) (U : Finset L) : nbhd A (insert c U) = A c ∪ nbhd A U := by
  simp [nbhd]

theorem nbhd_union (U V : Finset L) : nbhd A (U ∪ V) = nbhd A U ∪ nbhd A V := by
  ext v; simp only [mem_nbhd, Finset.mem_union]
  constructor
  · rintro ⟨c, h | h, hv⟩
    · exact Or.inl ⟨c, h, hv⟩
    · exact Or.inr ⟨c, h, hv⟩
  · rintro (⟨c, h, hv⟩ | ⟨c, h, hv⟩)
    · exact ⟨c, Or.inl h, hv⟩
    · exact ⟨c, Or.inr h, hv⟩

/-- Number of checks through a coordinate. -/
noncomputable def deg (v : R) : ℕ := (univ.filter (fun c => v ∈ A c)).card

/-- Every nonempty set of at most `h` checks covers more than `r` coordinates per check.
For checks of degree `r + 1` this says that at most `h` checks never contain a cycle. -/
def Sparse (r h : ℕ) : Prop :=
  ∀ U : Finset L, U.Nonempty → U.card ≤ h → r * U.card + 1 ≤ (nbhd A U).card

/-- Checks within `i` steps of the root (`B`, `N₀`). -/
noncomputable def W (B : Finset L) (N₀ : Finset R) : ℕ → Finset L
  | 0 => B
  | i + 1 => W B N₀ i ∪ univ.filter (fun c => ¬ Disjoint (A c) (nbhd A (W B N₀ i) ∪ N₀))

/-- Coordinates reached from the root through `W i`. -/
noncomputable def Nb (B : Finset L) (N₀ : Finset R) (i : ℕ) : Finset R :=
  nbhd A (W A B N₀ i) ∪ N₀

variable {A} {B : Finset L} {N₀ : Finset R}

theorem mem_W_succ {i : ℕ} {c : L} :
    c ∈ W A B N₀ (i + 1) ↔ c ∈ W A B N₀ i ∨ ∃ v ∈ A c, v ∈ Nb A B N₀ i := by
  simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.not_disjoint_iff, Nb]

theorem W_subset_succ (i : ℕ) : W A B N₀ i ⊆ W A B N₀ (i + 1) := fun _ h => mem_W_succ.mpr (Or.inl h)

theorem W_mono : Monotone (W A B N₀) := monotone_nat_of_le_succ W_subset_succ

theorem Nb_mono : Monotone (Nb A B N₀) := fun _ _ h =>
  Finset.union_subset_union (nbhd_mono A (W_mono h)) (Finset.Subset.refl _)

theorem subset_Nb {i : ℕ} {c : L} (h : c ∈ W A B N₀ i) : A c ⊆ Nb A B N₀ i := fun _ hv =>
  Finset.mem_union_left _ ((mem_nbhd A).mpr ⟨c, h, hv⟩)

theorem N₀_subset_Nb (i : ℕ) : N₀ ⊆ Nb A B N₀ i := Finset.subset_union_right

/-- Coordinates of a check outside `W i` avoid the previous neighbourhood. -/
theorem disjoint_prev {i : ℕ} {c : L} (h : c ∉ W A B N₀ (i + 1)) {v : R} (hv : v ∈ A c) :
    v ∉ Nb A B N₀ i := fun hN => h (mem_W_succ.mpr (Or.inr ⟨v, hv, hN⟩))

/-! ### Connected check sets -/

/-- Check sets built from the root one adjacent check at a time. -/
inductive Conn (A : L → Finset R) (B : Finset L) (N₀ : Finset R) : Finset L → Prop
  | base : Conn A B N₀ B
  | step {U : Finset L} (c : L) : Conn A B N₀ U → (∃ v ∈ A c, v ∈ nbhd A U ∪ N₀) →
      Conn A B N₀ (insert c U)

theorem Conn.base_subset {U : Finset L} (h : Conn A B N₀ U) : B ⊆ U := by
  induction h with
  | base => exact Finset.Subset.refl _
  | step c _ _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem Conn.union {U V : Finset L} (hU : Conn A B N₀ U) (hV : Conn A B N₀ V) :
    Conn A B N₀ (U ∪ V) := by
  induction hV with
  | base => rwa [Finset.union_eq_left.mpr hU.base_subset]
  | step c _ h ih =>
    rw [Finset.union_insert]
    obtain ⟨v, hv, hv'⟩ := h
    refine Conn.step c ih ⟨v, hv, ?_⟩
    exact Finset.union_subset_union (nbhd_mono A Finset.subset_union_right)
      (Finset.Subset.refl _) hv'

variable {r : ℕ}

theorem Conn.card_le (hA : ∀ c, (A c).card ≤ r + 1) (hB : nbhd A B ⊆ N₀)
    (hN : N₀.card = r * B.card + 1) {U : Finset L} (h : Conn A B N₀ U) :
    (nbhd A U ∪ N₀).card ≤ r * U.card + 1 := by
  induction h with
  | base => rw [Finset.union_eq_right.mpr hB, hN]
  | @step U c _ hv ih =>
    by_cases hc : c ∈ U
    · rwa [Finset.insert_eq_of_mem hc]
    · obtain ⟨v, hv, hv'⟩ := hv
      rw [Finset.card_insert_of_notMem hc, nbhd_insert, Finset.union_assoc]
      have h1 := Finset.card_union_add_card_inter (A c) (nbhd A U ∪ N₀)
      have h2 : 0 < (A c ∩ (nbhd A U ∪ N₀)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hv'⟩⟩
      have h3 := hA c
      rw [Nat.mul_succ]; omega

/-- With sparsity, a new check meets a connected set in at most one coordinate. -/
theorem Conn.inter_le_one (hA : ∀ c, (A c).card ≤ r + 1) (hB : nbhd A B ⊆ N₀)
    (hN : N₀.card = r * B.card + 1) {J : ℕ} (hS : Sparse A r J) {U : Finset L}
    (h : Conn A B N₀ U) (hJ : U.card + 1 ≤ J) {c : L} (hc : c ∉ U) {v v' : R} (hv : v ∈ A c)
    (hv' : v' ∈ A c) (h1 : v ∈ nbhd A U ∪ N₀) (h2 : v' ∈ nbhd A U ∪ N₀) : v = v' := by
  by_contra hne
  have a := h.card_le hA hB hN
  have b := hS (insert c U) ⟨c, by simp⟩ (by rw [Finset.card_insert_of_notMem hc]; exact hJ)
  rw [Finset.card_insert_of_notMem hc, nbhd_insert] at b
  have h3 := Finset.card_union_add_card_inter (A c) (nbhd A U ∪ N₀)
  have h4 : ({v, v'} : Finset R) ⊆ A c ∩ (nbhd A U ∪ N₀) := by
    intro w hw
    rcases (by simpa using hw : w = v ∨ w = v') with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hv, h1⟩
    · exact Finset.mem_inter.mpr ⟨hv', h2⟩
  have h5 := Finset.card_le_card h4
  rw [Finset.card_pair hne] at h5
  have h6 : (A c ∪ nbhd A U).card ≤ (A c ∪ (nbhd A U ∪ N₀)).card :=
    Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)
  have h7 := hA c
  rw [Nat.mul_succ] at b; omega

/-- Every reached coordinate is reached by a connected set of at most `|B| + i` checks. -/
theorem exists_conn (i : ℕ) : ∀ v ∈ Nb A B N₀ i, ∃ P ⊆ W A B N₀ i, Conn A B N₀ P ∧
    P.card ≤ B.card + i ∧ v ∈ nbhd A P ∪ N₀ := by
  induction i with
  | zero => exact fun v hv => ⟨B, by simp [W], Conn.base, by simp, hv⟩
  | succ i ih =>
    intro v hv
    by_cases hv' : v ∈ Nb A B N₀ i
    · obtain ⟨P, h1, h2, h3, h4⟩ := ih v hv'
      exact ⟨P, h1.trans (W_subset_succ i), h2, by omega, h4⟩
    · rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp h
        rcases mem_W_succ.mp hc with h' | ⟨w, hw, hw'⟩
        · exact absurd (subset_Nb h' hvc) hv'
        · obtain ⟨P, h1, h2, h3, h4⟩ := ih w hw'
          refine ⟨insert c P, Finset.insert_subset hc (h1.trans (W_subset_succ i)),
            Conn.step c h2 ⟨w, hw, h4⟩, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
          rw [nbhd_insert]; simp [hvc]
      · exact absurd (N₀_subset_Nb i h) hv'

theorem exists_conn₂ (i : ℕ) {v v' : R} (hv : v ∈ Nb A B N₀ i) (hv' : v' ∈ Nb A B N₀ i) :
    ∃ P ⊆ W A B N₀ i, Conn A B N₀ P ∧ P.card ≤ B.card + 2 * i ∧ v ∈ nbhd A P ∪ N₀ ∧
      v' ∈ nbhd A P ∪ N₀ := by
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_conn i v hv
  obtain ⟨Q, g1, g2, g3, g4⟩ := exists_conn i v' hv'
  refine ⟨P ∪ Q, Finset.union_subset h1 g1, h2.union g2, ?_, ?_, ?_⟩
  · have a := Finset.card_union_add_card_inter P Q
    have b := Finset.card_le_card (Finset.subset_inter h2.base_subset g2.base_subset)
    omega
  · exact Finset.union_subset_union (nbhd_mono A Finset.subset_union_left)
      (Finset.Subset.refl _) h4
  · exact Finset.union_subset_union (nbhd_mono A Finset.subset_union_right)
      (Finset.Subset.refl _) g4

section Lower

variable (hA : ∀ c, (A c).card = r + 1) (hB : nbhd A B ⊆ N₀) (hN : N₀.card = r * B.card + 1)
  {J : ℕ} (hS : Sparse A r J)

include hA hB hN hS

/-- A new check meets the reached coordinates in at most one point. -/
theorem new_inter {i : ℕ} (hi : B.card + 2 * i + 1 ≤ J) {c : L} (hc : c ∉ W A B N₀ i) {v v' : R}
    (hv : v ∈ A c) (hv' : v' ∈ A c) (h1 : v ∈ Nb A B N₀ i) (h2 : v' ∈ Nb A B N₀ i) : v = v' := by
  obtain ⟨P, g1, g2, g3, g4, g5⟩ := exists_conn₂ i h1 h2
  exact g2.inter_le_one (fun c => (hA c).le) hB hN hS (by omega) (fun h => hc (g1 h)) hv hv' g4 g5

/-- Two new checks share no new coordinate. -/
theorem new_disjoint {i : ℕ} (hi : B.card + 2 * i + 2 ≤ J) {c c' : L} (hcc : c ≠ c')
    (hc : c ∉ W A B N₀ i) (hc' : c' ∉ W A B N₀ i) (hs : c ∈ W A B N₀ (i + 1))
    (hs' : c' ∈ W A B N₀ (i + 1)) {y : R} (hy : y ∈ A c) (hy' : y ∈ A c') : y ∈ Nb A B N₀ i := by
  by_contra hyN
  obtain ⟨v, hv, hvN⟩ := (mem_W_succ.mp hs).resolve_left hc
  obtain ⟨v', hv', hvN'⟩ := (mem_W_succ.mp hs').resolve_left hc'
  obtain ⟨P, g1, g2, g3, g4, g5⟩ := exists_conn₂ i hvN hvN'
  have hP := Conn.step c g2 ⟨v, hv, g4⟩
  have hsub : nbhd A P ∪ N₀ ⊆ nbhd A (insert c P) ∪ N₀ :=
    Finset.union_subset_union (nbhd_mono A (Finset.subset_insert _ _)) (Finset.Subset.refl _)
  have := hP.inter_le_one (fun c => (hA c).le) hB hN hS
    ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans (by omega)) (c := c')
    (by rw [Finset.mem_insert]; exact fun h => h.elim (fun e => hcc e.symm) (fun h => hc' (g1 h)))
    hv' hy' (hsub g5) (Finset.mem_union_left _ ((mem_nbhd A).mpr ⟨c, by simp, hy⟩))
  exact hyN (this ▸ hvN')

variable {τ : ℕ} (hτ : ∀ v, 0 < deg A v → τ ≤ deg A v) (hpos : ∀ v ∈ N₀, 0 < deg A v)

/-- New coordinates are at least `r` times the new checks. -/
theorem coords_ge {i : ℕ} (hi : B.card + 2 * i + 2 ≤ J) :
    r * (W A B N₀ (i + 1) \ W A B N₀ i).card ≤ (Nb A B N₀ (i + 1) \ Nb A B N₀ i).card := by
  have hdis : ∀ c ∈ W A B N₀ (i + 1) \ W A B N₀ i, ∀ c' ∈ W A B N₀ (i + 1) \ W A B N₀ i, c ≠ c' →
      Disjoint (A c \ Nb A B N₀ i) (A c' \ Nb A B N₀ i) := by
    intro c hc c' hc' hne
    rw [Finset.mem_sdiff] at hc hc'
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [Finset.mem_sdiff] at hy hy'
    exact hy.2 (new_disjoint hA hB hN hS hi hne hc.2 hc'.2 hc.1 hc'.1 hy.1 hy'.1)
  have hsub : (W A B N₀ (i + 1) \ W A B N₀ i).biUnion (fun c => A c \ Nb A B N₀ i) ⊆
      Nb A B N₀ (i + 1) \ Nb A B N₀ i := by
    intro y hy
    obtain ⟨c, hc, hy⟩ := Finset.mem_biUnion.mp hy
    rw [Finset.mem_sdiff] at hc hy ⊢
    exact ⟨subset_Nb hc.1 hy.1, hy.2⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hdis, mul_comm, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun c hc => ?_
  rw [Finset.mem_sdiff] at hc
  have h1 := Finset.card_sdiff_add_card_inter (A c) (Nb A B N₀ i)
  have h2 : (A c ∩ Nb A B N₀ i).card ≤ 1 := Finset.card_le_one.mpr fun v hv v' hv' => by
    rw [Finset.mem_inter] at hv hv'
    exact new_inter hA hB hN hS (by omega) hc.2 hv.1 hv'.1 hv.2 hv'.2
  have := hA c
  omega

include hτ in
/-- Double count of new checks against a set `X` of reached coordinates. -/
theorem checks_ge {i : ℕ} (hi : B.card + 2 * i + 1 ≤ J) (X : Finset R) (hX : X ⊆ Nb A B N₀ i)
    (hX0 : ∀ v ∈ X, 0 < deg A v) (m : ℕ)
    (hm : ∀ v ∈ X, ((W A B N₀ i).filter (fun c => v ∈ A c)).card ≤ m) :
    (τ - m) * X.card ≤ (W A B N₀ (i + 1) \ W A B N₀ i).card := by
  have h1 : ∀ v ∈ X, τ - m ≤ ((W A B N₀ (i + 1) \ W A B N₀ i).filter (fun c => v ∈ A c)).card := by
    intro v hv
    have a := hτ v (hX0 v hv)
    have b := hm v hv
    have c : univ.filter (fun c => v ∈ A c) ⊆ (W A B N₀ i).filter (fun c => v ∈ A c) ∪
        (W A B N₀ (i + 1) \ W A B N₀ i).filter (fun c => v ∈ A c) := by
      intro c hc
      have hvc : v ∈ A c := by simpa using hc
      by_cases hcW : c ∈ W A B N₀ i
      · simp [hcW, hvc]
      · have := mem_W_succ.mpr (Or.inr ⟨v, hvc, hX hv⟩)
        simp [hcW, hvc, this]
    have d := (Finset.card_le_card c).trans (Finset.card_union_le _ _)
    unfold deg at a; omega
  rw [mul_comm, ← smul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ _ h1).trans ?_
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← Finset.card_filter]
  rw [Finset.mem_sdiff] at hc
  exact Finset.card_le_one.mpr fun v hv v' hv' => by
    rw [Finset.mem_filter] at hv hv'
    exact new_inter hA hB hN hS hi hc.2 hv.2 hv'.2 (hX hv.1) (hX hv'.1)

include hτ hpos in
/-- Growth of the check layers. -/
theorem layer_checks (i : ℕ) (hi : B.card + 2 * i + 1 ≤ J) :
    (τ - B.card) * N₀.card * (r * (τ - 1)) ^ i ≤ (W A B N₀ (i + 1) \ W A B N₀ i).card := by
  induction i with
  | zero =>
    rw [pow_zero, mul_one]
    refine checks_ge hA hB hN hS hτ hi N₀ (N₀_subset_Nb 0) hpos _ fun v _ => ?_
    exact Finset.card_le_card (Finset.filter_subset _ _)
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := coords_ge hA hB hN hS (i := i) (by omega)
    have h3 := checks_ge hA hB hN hS hτ hi (Nb A B N₀ (i + 1) \ Nb A B N₀ i)
      Finset.sdiff_subset (fun v hv => by
        rw [Finset.mem_sdiff] at hv
        rcases Finset.mem_union.mp hv.1 with h | h
        · obtain ⟨c, _, hvc⟩ := (mem_nbhd A).mp h
          exact Finset.card_pos.mpr ⟨c, by simpa using hvc⟩
        · exact absurd (N₀_subset_Nb i h) hv.2) 1 (fun v hv => by
        rw [Finset.mem_sdiff] at hv
        refine Finset.card_le_one.mpr fun c hc c' hc' => ?_
        rw [Finset.mem_filter] at hc hc'
        by_contra hne
        exact hv.2 (new_disjoint hA hB hN hS (by omega) hne
          (fun h => hv.2 (subset_Nb h hc.2)) (fun h => hv.2 (subset_Nb h hc'.2)) hc.1 hc'.1
          hc.2 hc'.2))
    calc (τ - B.card) * N₀.card * (r * (τ - 1)) ^ (i + 1)
        = (τ - 1) * (r * ((τ - B.card) * N₀.card * (r * (τ - 1)) ^ i)) := by ring
      _ ≤ (τ - 1) * (r * (W A B N₀ (i + 1) \ W A B N₀ i).card) := by gcongr
      _ ≤ (τ - 1) * (Nb A B N₀ (i + 1) \ Nb A B N₀ i).card := by gcongr
      _ ≤ _ := h3

include hτ hpos in
/-- Lower bound on the number of reached checks. -/
theorem checks_total (s : ℕ) (hs : B.card + 2 * s ≤ J + 1) :
    B.card + ∑ i ∈ range s, (τ - B.card) * N₀.card * (r * (τ - 1)) ^ i ≤ (W A B N₀ s).card := by
  induction s with
  | zero => simp [W]
  | succ s ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := ih (by omega)
    have h2 := layer_checks hA hB hN hS hτ hpos s (by omega)
    have h3 := Finset.card_sdiff_add_card_eq_card (W_subset_succ (A := A) (B := B) (N₀ := N₀) s)
    omega

include hτ hpos in
/-- Lower bound on the number of reached coordinates. -/
theorem coords_total (s : ℕ) (hs : B.card + 2 * s ≤ J) :
    N₀.card + ∑ i ∈ range s, r * ((τ - B.card) * N₀.card * (r * (τ - 1)) ^ i) ≤
      (Nb A B N₀ s).card := by
  induction s with
  | zero => simpa using Finset.card_le_card (N₀_subset_Nb (A := A) (B := B) (N₀ := N₀) 0)
  | succ s ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := ih (by omega)
    have h2 := layer_checks hA hB hN hS hτ hpos s (by omega)
    have h3 := coords_ge hA hB hN hS (i := s) (by omega)
    have h4 := Finset.card_sdiff_add_card_eq_card
      (Nb_mono (A := A) (B := B) (N₀ := N₀) (Nat.le_succ s))
    have h5 := Nat.mul_le_mul_left r h2
    simp only [Nat.succ_eq_add_one] at h4
    omega

end Lower

/-! ### Upper bounds on balls for degrees at least `t` with total excess `b` -/

section Upper

/-- Total excess of the coordinate degrees over `t` on a set. -/
noncomputable def excess (A : L → Finset R) (t : ℕ) (X : Finset R) : ℕ := ∑ v ∈ X, (deg A v - t)

variable {t : ℕ} (hA : ∀ c, (A c).card = r + 1) (ht : ∀ v, t ≤ deg A v)

theorem excess_mono {X Y : Finset R} (h : X ⊆ Y) : excess A t X ≤ excess A t Y :=
  Finset.sum_le_sum_of_subset h

theorem excess_sdiff {X Y : Finset R} (h : X ⊆ Y) :
    excess A t (Y \ X) + excess A t X = excess A t Y := Finset.sum_sdiff h

include hA in
theorem coords_le (i : ℕ) :
    (Nb A B N₀ (i + 1) \ Nb A B N₀ i).card ≤ r * (W A B N₀ (i + 1) \ W A B N₀ i).card := by
  have hsub : Nb A B N₀ (i + 1) \ Nb A B N₀ i ⊆
      (W A B N₀ (i + 1) \ W A B N₀ i).biUnion (fun c => A c \ Nb A B N₀ i) := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    rcases Finset.mem_union.mp hy.1 with h | h
    · obtain ⟨c, hc, hyc⟩ := (mem_nbhd A).mp h
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc, fun h' => hy.2 (subset_Nb h' hyc)⟩,
        Finset.mem_sdiff.mpr ⟨hyc, hy.2⟩⟩
    · exact absurd (N₀_subset_Nb i h) hy.2
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun c hc => ?_
  rw [Finset.mem_sdiff] at hc
  obtain ⟨v, hv, hvN⟩ := (mem_W_succ.mp hc.1).resolve_left hc.2
  have h1 := Finset.card_sdiff_add_card_inter (A c) (Nb A B N₀ i)
  have h2 : 0 < (A c ∩ Nb A B N₀ i).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hvN⟩⟩
  have := hA c
  omega

include ht in
/-- New checks are counted by the residual degrees of a set `X` that every new check meets. -/
theorem checks_le (i : ℕ) (X : Finset R) (m : ℕ)
    (hX : ∀ c ∈ W A B N₀ (i + 1) \ W A B N₀ i, ∃ v ∈ X, v ∈ A c)
    (hm : ∀ v ∈ X, m ≤ ((W A B N₀ i).filter (fun c => v ∈ A c)).card) (hmt : m ≤ t) :
    (W A B N₀ (i + 1) \ W A B N₀ i).card ≤ (t - m) * X.card + excess A t X := by
  have hsub : W A B N₀ (i + 1) \ W A B N₀ i ⊆
      X.biUnion (fun v => (W A B N₀ (i + 1) \ W A B N₀ i).filter (fun c => v ∈ A c)) := by
    intro c hc
    obtain ⟨v, hv, hvc⟩ := hX c hc
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hc, hvc⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [excess, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have h1 := hm v hv
  have h2 : Disjoint ((W A B N₀ i).filter (fun c => v ∈ A c))
      ((W A B N₀ (i + 1) \ W A B N₀ i).filter (fun c => v ∈ A c)) := by
    rw [Finset.disjoint_left]; intro c hc hc'
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hc hc'
    exact hc'.1.2 hc.1
  have h3 : ((W A B N₀ i).filter (fun c => v ∈ A c) ∪
      (W A B N₀ (i + 1) \ W A B N₀ i).filter (fun c => v ∈ A c)).card ≤ deg A v :=
    Finset.card_le_card fun c hc => by
      simp only [Finset.mem_union, Finset.mem_filter] at hc
      simpa using hc.elim (·.2) (·.2)
  rw [Finset.card_union_of_disjoint h2] at h3
  have := ht v
  omega

theorem layer_meets (i : ℕ) : ∀ c ∈ W A B N₀ (i + 2) \ W A B N₀ (i + 1),
    ∃ v ∈ Nb A B N₀ (i + 1) \ Nb A B N₀ i, v ∈ A c := by
  intro c hc
  rw [Finset.mem_sdiff] at hc
  obtain ⟨v, hv, hvN⟩ := (mem_W_succ.mp hc.1).resolve_left hc.2
  exact ⟨v, Finset.mem_sdiff.mpr ⟨hvN, disjoint_prev hc.2 hv⟩, hv⟩

theorem layer_used (i : ℕ) : ∀ v ∈ Nb A B N₀ (i + 1) \ Nb A B N₀ i,
    1 ≤ ((W A B N₀ (i + 1)).filter (fun c => v ∈ A c)).card := by
  intro v hv
  rw [Finset.mem_sdiff] at hv
  rcases Finset.mem_union.mp hv.1 with h | h
  · obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp h
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hvc⟩⟩
  · exact absurd (N₀_subset_Nb i h) hv.2

include hA ht in
/-- Edges incident to coordinates within odd distance `2h - 1` of a check `x`. -/
theorem ball_check (hr : 1 ≤ r) (ht2 : 2 ≤ t) (x : L) (h : ℕ) :
    ∑ v ∈ Nb A {x} (A x) h, deg A v ≤
      (r + 1) * (t + excess A t univ) * ∑ i ∈ range (h + 1), (r * (t - 1)) ^ i := by
  set q := r * (t - 1) with hq
  have hq1 : 1 ≤ q := Nat.mul_pos hr (by omega)
  have hrt : r * t ≤ (r + 1) * q := by
    have h1 : t ≤ (r + 1) * (t - 1) := by
      have := Nat.mul_le_mul_right (t - 1) (show 2 ≤ r + 1 by omega); omega
    calc r * t ≤ r * ((r + 1) * (t - 1)) := Nat.mul_le_mul_left r h1
      _ = (r + 1) * q := by rw [hq]; ring
  have hdeg : ∀ X : Finset R, ∑ v ∈ X, deg A v = t * X.card + excess A t X := fun X => by
    rw [excess, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by have := ht v; omega
  have h0 : Nb A {x} (A x) 0 = A x := by simp [Nb, W, nbhd]
  -- main induction on layers
  have key : ∀ i, t * (Nb A {x} (A x) (i + 1) \ Nb A {x} (A x) i).card +
      (r + 1) * excess A t (Nb A {x} (A x) (i + 1) \ Nb A {x} (A x) i) ≤
      (r + 1) * (t + excess A t (Nb A {x} (A x) (i + 1))) * q ^ (i + 1) := by
    -- one step from a bound on the previous layer
    have step : ∀ (i : ℕ) (X : Finset R) (P : ℕ),
        (∀ c ∈ W A {x} (A x) (i + 1) \ W A {x} (A x) i, ∃ v ∈ X, v ∈ A c) →
        (∀ v ∈ X, 1 ≤ ((W A {x} (A x) i).filter (fun c => v ∈ A c)).card) →
        t * X.card + (r + 1) * excess A t X ≤ (r + 1) * (t + excess A t (Nb A {x} (A x) i)) * P →
        1 ≤ P →
        t * (Nb A {x} (A x) (i + 1) \ Nb A {x} (A x) i).card +
          (r + 1) * excess A t (Nb A {x} (A x) (i + 1) \ Nb A {x} (A x) i) ≤
          (r + 1) * (t + excess A t (Nb A {x} (A x) (i + 1))) * (P * q) := by
      intro i X P hX hm hP hP1
      have a := coords_le (A := A) (B := {x}) (N₀ := A x) hA i
      have b := checks_le (A := A) (B := {x}) (N₀ := A x) ht i X 1 hX hm (by omega)
      have c := excess_sdiff (A := A) (t := t)
        (Nb_mono (A := A) (B := {x}) (N₀ := A x) (Nat.le_succ i))
      simp only [Nat.succ_eq_add_one] at c
      generalize (Nb A {x} (A x) (i + 1) \ Nb A {x} (A x) i).card = f' at *
      generalize (W A {x} (A x) (i + 1) \ W A {x} (A x) i).card = w at *
      generalize excess A t (Nb A {x} (A x) (i + 1) \ Nb A {x} (A x) i) = e' at *
      generalize excess A t (Nb A {x} (A x) (i + 1)) = E' at *
      generalize excess A t (Nb A {x} (A x) i) = E at *
      generalize excess A t X = e at *
      generalize X.card = f at *
      subst c
      have h1 : t * f' ≤ q * (t * f + (r + 1) * e) := calc
        t * f' ≤ t * (r * ((t - 1) * f + e)) := by gcongr; exact a.trans (by gcongr)
        _ = q * (t * f) + (r * t) * e := by rw [hq]; ring
        _ ≤ q * (t * f) + ((r + 1) * q) * e := by gcongr
        _ = _ := by ring
      have hPq : 1 ≤ P * q := Nat.mul_pos hP1 hq1
      calc t * f' + (r + 1) * e' ≤ q * ((r + 1) * (t + E) * P) + (r + 1) * e' * (P * q) := by
            apply Nat.add_le_add
            · exact h1.trans (by gcongr)
            · exact Nat.le_mul_of_pos_right _ hPq
        _ = _ := by ring
    intro i
    induction i with
    | zero =>
      have := step 0 (A x) 1 (fun c hc => by
          rw [Finset.mem_sdiff] at hc
          obtain ⟨v, hv, hvN⟩ := (mem_W_succ.mp hc.1).resolve_left hc.2
          exact ⟨v, h0 ▸ hvN, hv⟩)
        (fun v hv => Finset.card_pos.mpr ⟨x, by simp [W, hv]⟩)
        (by rw [h0, hA x]; apply le_of_eq; ring) le_rfl
      simpa using this
    | succ i ih =>
      have := step (i + 1) _ (q ^ (i + 1)) (layer_meets i) (layer_used i) ih
        (Nat.one_le_pow _ _ hq1)
      rwa [← pow_succ] at this
  induction h with
  | zero =>
    rw [hdeg, h0, hA x]
    have : excess A t (A x) ≤ excess A t univ := excess_mono (Finset.subset_univ _)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    nlinarith
  | succ h ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 := Finset.sum_sdiff (f := deg A)
      (Nb_mono (A := A) (B := {x}) (N₀ := A x) (Nat.le_succ h))
    simp only [Nat.succ_eq_add_one] at h1
    rw [← h1, add_comm]
    refine Nat.add_le_add ih ?_
    rw [hdeg]
    have h2 : excess A t (Nb A {x} (A x) (h + 1)) ≤ excess A t univ :=
      excess_mono (Finset.subset_univ _)
    calc _ ≤ _ := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos r)) _
      _ ≤ _ := key h
      _ ≤ _ := by gcongr

include hA ht in
/-- Checks within odd distance `2h - 1` of a coordinate `y`. -/
theorem ball_coord (hr : 1 ≤ r) (ht2 : 2 ≤ t) (y : R) (h : ℕ) :
    (W A ∅ {y} h).card ≤ (t + excess A t univ) * ∑ i ∈ range h, (r * (t - 1)) ^ i := by
  set q := r * (t - 1) with hq
  have hq1 : 1 ≤ q := Nat.mul_pos hr (by omega)
  have h0 : Nb A ∅ {y} 0 = {y} := by simp [Nb, W, nbhd]
  have key : ∀ i, (W A ∅ {y} (i + 1) \ W A ∅ {y} i).card ≤
      (t + excess A t (Nb A ∅ {y} i)) * q ^ i := by
    intro i
    induction i with
    | zero =>
      have := checks_le (A := A) (B := ∅) (N₀ := {y}) ht 0 {y} 0 (fun c hc => by
          rw [Finset.mem_sdiff] at hc
          obtain ⟨v, hv, hvN⟩ := (mem_W_succ.mp hc.1).resolve_left hc.2
          exact ⟨v, h0 ▸ hvN, hv⟩) (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
      simpa [h0] using this
    | succ i ih =>
      have a := coords_le (A := A) (B := ∅) (N₀ := {y}) hA i
      have b := checks_le (A := A) (B := ∅) (N₀ := {y}) ht (i + 1) _ 1 (layer_meets i)
        (layer_used i) (by omega)
      have c := excess_sdiff (A := A) (t := t)
        (Nb_mono (A := A) (B := ∅) (N₀ := {y}) (Nat.le_succ i))
      simp only [Nat.succ_eq_add_one] at c
      rw [show i + 1 + 1 = i + 2 from rfl]
      have hPq : 1 ≤ q ^ (i + 1) := Nat.one_le_pow _ _ hq1
      rw [← c]
      calc _ ≤ _ := b
        _ ≤ (t - 1) * (r * ((t + excess A t (Nb A ∅ {y} i)) * q ^ i)) +
            excess A t (Nb A ∅ {y} (i + 1) \ Nb A ∅ {y} i) * q ^ (i + 1) := by
          apply Nat.add_le_add
          · gcongr; exact a.trans (by gcongr)
          · exact Nat.le_mul_of_pos_right _ hPq
        _ = _ := by rw [hq]; ring
  induction h with
  | zero => simp [W]
  | succ h ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h3 := Finset.card_sdiff_add_card_eq_card (W_subset_succ (A := A) (B := ∅) (N₀ := {y}) h)
    have h2 : excess A t (Nb A ∅ {y} h) ≤ excess A t univ := excess_mono (Finset.subset_univ _)
    have h4 : (W A ∅ {y} (h + 1) \ W A ∅ {y} h).card ≤ (t + excess A t univ) * q ^ h :=
      (key h).trans (by gcongr)
    omega

end Upper

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
