import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.SubtreeEquiv
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.CitedInputs
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.DepthBound

/-!
# Theorem 4: Small-N and Infinite-Family Rate-Three Separations

Formalizes **Theorem 4** (`thm:sep`) and all disjoint-path certificates in Appendix A:
- `dagN3`, `dagN5`, `dagN6`, `dagN10` and their exact iff solvability characterizations over
  arbitrary finite fields `F` (`q ≥ 3`, `q ≥ 4`, `q ≥ 5`, `q ≥ 7`).
- `dagMq5 q hq` for every integer `q ≥ 4` on `q + 4` subtrees with `N = q(q+1)/2 - 2` sinks,
  and its exact iff solvability characterization (`q' ≥ q + 1`).
- Deductions for `qMin N 3` vs `qMin N 2` (using `FragouliSoljaninRate2Input` and the
  universal Jaggi upper bound `qMin N h ≤ nextPrimePower N`, imported/connected in the
  entry module).
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators

/-! ### Algebraic Helpers for Two-Parent Span Extraction -/

lemma mem_span_pair {F : Type*} [Field F] {u v w : Fin 3 → F}
    (h : w ∈ Submodule.span F ({u, v} : Set (Fin 3 → F))) :
    ∃ a b : F, w = a • u + b • v := by
  rw [Submodule.mem_span_pair] at h
  rcases h with ⟨a, b, hab⟩
  exact ⟨a, b, hab.symm⟩

lemma span_image_pair {α : Type*} [DecidableEq α] {F : Type*} [Field F] (f : α → (Fin 3 → F)) (p q : α) :
    Submodule.span F (f '' (({p, q} : Finset α) : Set α)) =
      Submodule.span F ({f p, f q} : Set (Fin 3 → F)) := by
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨p, Or.inl rfl, rfl⟩
    · exact ⟨q, Or.inr rfl, rfl⟩

lemma sink_det_ne_zero {N : ℕ} {Γ : SubtreeDAG N 3} {F : Type*} [Field F]
    (A : NormalizedSubtreeAssignment Γ F) (j : Fin N) :
    Matrix.det (Matrix.of ![A.vec (Γ.sinks j 0), A.vec (Γ.sinks j 1), A.vec (Γ.sinks j 2)]) ≠ 0 := by
  have hli := A.sinkIndep j
  have heq : (fun k : Fin 3 => A.vec (Γ.sinks j k)) =
      ![A.vec (Γ.sinks j 0), A.vec (Γ.sinks j 1), A.vec (Γ.sinks j 2)] := by
    ext k i
    fin_cases k <;> rfl
  rw [heq] at hli
  exact (linearIndependent_fin3_iff_det_ne_zero _ _ _).mp hli

lemma linearIndependent_of_det_ne_zero_fin3 {F : Type*} [Field F] (f : Fin 3 → (Fin 3 → F))
    (h : Matrix.det (Matrix.of ![f 0, f 1, f 2]) ≠ 0) :
    LinearIndependent F f := by
  have heq : f = ![f 0, f 1, f 2] := by
    ext k i
    fin_cases k <;> rfl
  rw [heq]
  exact (linearIndependent_fin3_iff_det_ne_zero _ _ _).mpr h

lemma det_of_eq {F : Type*} [Field F] {a b c a' b' c' : Fin 3 → F}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (h : a' 0 * (b' 1 * c' 2 - b' 2 * c' 1) -
         a' 1 * (b' 0 * c' 2 - b' 2 * c' 0) +
         a' 2 * (b' 0 * c' 1 - b' 1 * c' 0) ≠ 0) :
    Matrix.det (Matrix.of ![a, b, c]) ≠ 0 := by
  rw [ha, hb, hc, det3_eq]; exact h

lemma list_disjoint_vec3 {α : Type*} (L0 L1 L2 : List α)
    (h01 : ∀ x ∈ L0, x ∉ L1) (h02 : ∀ x ∈ L0, x ∉ L2) (h12 : ∀ x ∈ L1, x ∉ L2) :
    ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → List.Disjoint (![L0, L1, L2] k₁) (![L0, L1, L2] k₂) := by
  intro k₁ k₂ hne x hx₁ hx₂
  fin_cases k₁ <;> fin_cases k₂
  · exact hne rfl
  · exact h01 x hx₁ hx₂
  · exact h02 x hx₁ hx₂
  · exact h01 x hx₂ hx₁
  · exact hne rfl
  · exact h12 x hx₁ hx₂
  · exact h02 x hx₂ hx₁
  · exact h12 x hx₂ hx₁
  · exact hne rfl

lemma path_vec3 {N : ℕ} {Γ : SubtreeDAG N 3} {t0 t1 t2 : Fin Γ.n} {L0 L1 L2 : List (Fin Γ.n)}
    (h0 : VertexPathFromS Γ t0 L0) (h1 : VertexPathFromS Γ t1 L1) (h2 : VertexPathFromS Γ t2 L2) :
    ∀ k : Fin 3, VertexPathFromS Γ (![t0, t1, t2] k) (![L0, L1, L2] k) := by
  intro k; fin_cases k
  · exact h0
  · exact h1
  · exact h2

lemma fin3_std0 {F : Type*} [Field F] : (Pi.single (0 : Fin 3) (1 : F) : Fin 3 → F) = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp

lemma fin3_std1 {F : Type*} [Field F] : (Pi.single (1 : Fin 3) (1 : F) : Fin 3 → F) = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp

lemma fin3_std2 {F : Type*} [Field F] : (Pi.single (2 : Fin 3) (1 : F) : Fin 3 → F) = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp

/-! ### 1. Network `𝒩_3` (6 subtrees, 3 sinks) -/

abbrev dagN3 : SubtreeDAG 3 3 where
  n := 6
  hn := by omega
  parents := ![∅, ∅, ∅, {1, 2}, {0, 2}, {3, 4}]
  parents_lt := by
    intro i p hp
    fin_cases i <;> simp_all <;> omega
  parents_source := by
    intro i hi
    fin_cases i <;> simp_all
  parents_nonempty := by
    intro i hi
    fin_cases i <;> simp_all
  sinks := ![ ![0, 1, 5], ![0, 3, 5], ![1, 4, 5] ]

lemma dagN3_disjoint (j : Fin 3) : HasVertexDisjointPaths dagN3 (dagN3.sinkSet j) 3 := by
  fin_cases j
  · refine ⟨![0, 1, 5], ![ [0], [1], [2, 3, 5] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 0 (by decide)
      · exact .source 1 (by decide)
      · exact .step (.step (.source 2 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![0, 3, 5], ![ [0], [1, 3], [2, 4, 5] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 0 (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.step (.source 2 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![1, 4, 5], ![ [1], [0, 4], [2, 3, 5] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 1 (by decide)
      · exact .step (.source 0 (by decide)) (by decide)
      · exact .step (.step (.source 2 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all

theorem dagN3_solvable_iff (F : Type*) [Field F] [Fintype F] :
    Nonempty (NormalizedSubtreeAssignment dagN3 F) ↔ 3 ≤ Fintype.card F := by
  classical
  constructor
  · rintro ⟨A⟩
    have hv0 : A.vec 0 = ![1, 0, 0] := by simpa [fin3_std0] using A.source_std 0
    have hv1 : A.vec 1 = ![0, 1, 0] := by simpa [fin3_std1] using A.source_std 1
    have hv2 : A.vec 2 = ![0, 0, 1] := by simpa [fin3_std2] using A.source_std 2
    have h3 : A.vec 3 ∈ Submodule.span F ({A.vec 1, A.vec 2} : Set _) := by
      simpa [dagN3, span_image_pair] using A.localSpan 3 (by decide)
    have h4 : A.vec 4 ∈ Submodule.span F ({A.vec 0, A.vec 2} : Set _) := by
      simpa [dagN3, span_image_pair] using A.localSpan 4 (by decide)
    have h5 : A.vec 5 ∈ Submodule.span F ({A.vec 3, A.vec 4} : Set _) := by
      simpa [dagN3, span_image_pair] using A.localSpan 5 (by decide)
    rcases mem_span_pair h3 with ⟨a, b, hv3⟩
    rcases mem_span_pair h4 with ⟨c, d, hv4⟩
    rcases mem_span_pair h5 with ⟨x, y, hv5⟩
    have d0 := sink_det_ne_zero A 0
    have d1 := sink_det_ne_zero A 1
    have d2 := sink_det_ne_zero A 2
    simp only [dagN3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, det3_eq, hv5, hv4, hv3, hv0, hv1, hv2,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at d0 d1 d2
    have hd0 : x * b + y * d ≠ 0 := by
      convert d0 using 1; ring
    have hd1 : y * a * d ≠ 0 := by
      convert d1 using 1; ring
    have hd2 : -(x * b * c) ≠ 0 := by
      convert d2 using 1; ring
    have hx : x ≠ 0 := fun h => hd2 (by simp [h])
    have hb : b ≠ 0 := fun h => hd2 (by simp [h])
    have hy : y ≠ 0 := fun h => hd1 (by simp [h])
    have hd : d ≠ 0 := fun h => hd1 (by simp [h])
    -- Now 0, x*b, and -(y*d) are distinct? Even simpler: x*b ≠ 0, y*d ≠ 0, x*b ≠ -(y*d)
    by_contra hlt
    have hcard : Fintype.card F = 2 := by
      have h2 := Fintype.one_lt_card (α := F)
      omega
    -- In a 2-element field, every nonzero element equals 1
    have heq1 : ∀ z : F, z ≠ 0 → z = 1 := by
      intro z hz
      by_contra hz1
      have h3 : 3 ≤ Fintype.card F := by
        have : ({0, 1, z} : Finset F).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hz1]
          · simp [zero_ne_one, hz.symm]
        exact this ▸ Finset.card_le_univ _
      omega
    have hxb : x * b = 1 := heq1 _ (mul_ne_zero hx hb)
    have hyd : y * d = 1 := heq1 _ (mul_ne_zero hy hd)
    have h11 : (1 : F) + 1 = 0 := by
      by_contra hne
      have := heq1 (1 + 1) hne
      exact one_ne_zero (add_left_cancel (this.trans (add_zero 1).symm))
    rw [hxb, hyd] at hd0
    exact hd0 h11
  · intro hcard
    -- Pick y ∈ F \ {0, -1}
    have hex : ∃ y : F, y ≠ 0 ∧ y ≠ -1 := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset F) ⊆ {0, -1} := by
        intro z _
        by_cases hz : z = 0
        · simp [hz]
        · simp [hno z hz]
      have hle := Finset.card_le_card hsub
      have h2 : ({0, -1} : Finset F).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ] at hle
      omega
    rcases hex with ⟨y, hy0, hym1⟩
    have hy1 : (1 : F) + y ≠ 0 := by
      intro h
      exact hym1 (eq_neg_of_add_eq_zero_right h)
    let v : Fin 6 → (Fin 3 → F) := fun i => match i with
      | 0 => ![1, 0, 0]
      | 1 => ![0, 1, 0]
      | 2 => ![0, 0, 1]
      | 3 => ![0, 1, 1]
      | 4 => ![1, 0, 1]
      | 5 => ![y, 1, 1 + y]
    refine ⟨⟨⟨v, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro i
      fin_cases i <;> intro h0
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 2)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
    · intro i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simp at hi
      · change v 3 ∈ Submodule.span F (v '' (({1, 2} : Finset (Fin 6)) : Set _))
        rw [span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · change v 4 ∈ Submodule.span F (v '' (({0, 2} : Finset (Fin 6)) : Set _))
        rw [span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · change v 5 ∈ Submodule.span F (v '' (({3, 4} : Finset (Fin 6)) : Set _))
        rw [span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, y, ?_⟩; ext k; fin_cases k <;> simp [v]
    · intro j
      apply linearIndependent_of_det_ne_zero_fin3
      fin_cases j
      · change Matrix.det (Matrix.of ![v 0, v 1, v 5]) ≠ 0
        rw [det3_eq]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        convert hy1 using 1; ring
      · change Matrix.det (Matrix.of ![v 0, v 3, v 5]) ≠ 0
        rw [det3_eq]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        convert hy0 using 1; ring
      · change Matrix.det (Matrix.of ![v 1, v 4, v 5]) ≠ 0
        rw [det3_eq]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        convert neg_ne_zero.mpr (one_ne_zero (α := F)) using 1; ring
    · intro k
      fin_cases k <;> simp [v, fin3_std0, fin3_std1, fin3_std2]

/-! ### 2. Network `𝒩_5` (7 subtrees, 5 sinks) -/

abbrev dagN5 : SubtreeDAG 5 3 where
  n := 7
  hn := by omega
  parents := ![∅, ∅, ∅, {1, 2}, {0, 2}, {1, 4}, {0, 5}]
  parents_lt := by
    intro i p hp
    fin_cases i <;> simp_all <;> omega
  parents_source := by
    intro i hi
    fin_cases i <;> simp_all
  parents_nonempty := by
    intro i hi
    fin_cases i <;> simp_all
  sinks := ![ ![1, 3, 5], ![4, 5, 6], ![0, 3, 6], ![2, 3, 6], ![3, 4, 6] ]

lemma dagN5_disjoint (j : Fin 5) : HasVertexDisjointPaths dagN5 (dagN5.sinkSet j) 3 := by
  fin_cases j
  · refine ⟨![1, 3, 5], ![ [1], [2, 3], [0, 4, 5] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 1 (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![4, 5, 6], ![ [2, 4], [1, 5], [0, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .step (.source 2 (by decide)) (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.source 0 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![0, 3, 6], ![ [0], [2, 3], [1, 5, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 0 (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
      · exact .step (.step (.source 1 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![2, 3, 6], ![ [2], [1, 3], [0, 4, 5, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 2 (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.step (.step (.source 0 (by decide)) (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![3, 4, 6], ![ [1, 3], [2, 4], [0, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
      · exact .step (.source 0 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all

theorem dagN5_solvable_iff (F : Type*) [Field F] [Fintype F] :
    Nonempty (NormalizedSubtreeAssignment dagN5 F) ↔ 4 ≤ Fintype.card F := by
  classical
  constructor
  · rintro ⟨A⟩
    have hv0 : A.vec 0 = ![1, 0, 0] := by simpa [fin3_std0] using A.source_std 0
    have hv1 : A.vec 1 = ![0, 1, 0] := by simpa [fin3_std1] using A.source_std 1
    have hv2 : A.vec 2 = ![0, 0, 1] := by simpa [fin3_std2] using A.source_std 2
    rcases mem_span_pair (by simpa [dagN5, span_image_pair] using A.localSpan 3 (by decide)) with ⟨a, b, hv3⟩
    rcases mem_span_pair (by simpa [dagN5, span_image_pair] using A.localSpan 4 (by decide)) with ⟨c, d, hv4⟩
    rcases mem_span_pair (by simpa [dagN5, span_image_pair] using A.localSpan 5 (by decide)) with ⟨y, x, hv5⟩
    rcases mem_span_pair (by simpa [dagN5, span_image_pair] using A.localSpan 6 (by decide)) with ⟨w, u, hv6⟩
    have d0 : Matrix.det (Matrix.of ![A.vec 1, A.vec 3, A.vec 5]) ≠ 0 := sink_det_ne_zero A 0
    have d1 : Matrix.det (Matrix.of ![A.vec 4, A.vec 5, A.vec 6]) ≠ 0 := sink_det_ne_zero A 1
    have d2 : Matrix.det (Matrix.of ![A.vec 0, A.vec 3, A.vec 6]) ≠ 0 := sink_det_ne_zero A 2
    have d3 : Matrix.det (Matrix.of ![A.vec 2, A.vec 3, A.vec 6]) ≠ 0 := sink_det_ne_zero A 3
    have d4 : Matrix.det (Matrix.of ![A.vec 3, A.vec 4, A.vec 6]) ≠ 0 := sink_det_ne_zero A 4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, det3_eq, hv6, hv5, hv4, hv3, hv0,
      hv1, hv2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at d0 d1 d2 d3 d4
    have hd0 : b * x * c ≠ 0 := by convert d0 using 1; ring
    have hd1 : -(w * y * d) ≠ 0 := by convert d1 using 1; ring
    have hd2 : u * (a * x * d - b * y) ≠ 0 := by convert d2 using 1; ring
    have hd3 : -(a * (u * x * c + w)) ≠ 0 := by convert d3 using 1; ring
    have hd4 : c * b * u * y + a * d * w ≠ 0 := by convert d4 using 1; ring
    have ha : a ≠ 0 := fun h => hd3 (by simp [h])
    have hb : b ≠ 0 := fun h => hd0 (by simp [h])
    have hc : c ≠ 0 := fun h => hd0 (by simp [h])
    have hd : d ≠ 0 := fun h => hd1 (by simp [h])
    have hx : x ≠ 0 := fun h => hd0 (by simp [h])
    have hy : y ≠ 0 := fun h => hd1 (by simp [h])
    have hu : u ≠ 0 := fun h => hd2 (by simp [h])
    have hw : w ≠ 0 := fun h => hd1 (by simp [h])
    -- α = a*x*d/(b*y), β = -c*b*u*y/(a*d*w), α*β = -u*x*c/w
    let α : F := a * x * d / (b * y)
    let β : F := -(c * b * u * y) / (a * d * w)
    have hα0 : α ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha hx) hd) (mul_ne_zero hb hy)
    have hβ0 : β ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hb) hu) hy))
      (mul_ne_zero (mul_ne_zero ha hd) hw)
    have hα1 : α ≠ 1 := by
      intro h
      have : a * x * d = b * y := (div_eq_one_iff_eq (mul_ne_zero hb hy)).mp h
      exact hd2 (by rw [this, sub_self, mul_zero])
    have hβ1 : β ≠ 1 := by
      intro h
      have : -(c * b * u * y) = a * d * w :=
        (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero ha hd) hw)).mp h
      exact hd4 (by linear_combination -this)
    have hαβ : α * β = -(u * x * c) / w := by
      dsimp only [α, β]
      field_simp
    have hαβ1 : α * β ≠ 1 := by
      intro h
      rw [hαβ] at h
      have : -(u * x * c) = w := (div_eq_one_iff_eq hw).mp h
      exact hd3 (by rw [show u * x * c + w = 0 by linear_combination -this]; simp)
    -- If α = β then 0, 1, α, α^2 are 4 distinct elements; if α ≠ β then 0, 1, α, β are 4 distinct elements!
    by_cases hαβ_eq : α = β
    · have h4 : ({0, 1, α, α * α} : Finset F).card = 4 := by
        have hα2_0 : α * α ≠ 0 := mul_ne_zero hα0 hα0
        have hα2_1 : α * α ≠ 1 := hαβ_eq ▸ hαβ1
        have hα2_α : α * α ≠ α := fun h => hα1 (mul_right_cancel₀ hα0 (h.trans (one_mul α).symm))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hα2_α.symm]
        · simp [hα1.symm, hα2_1.symm]
        · simp [zero_ne_one, hα0.symm, hα2_0.symm]
      exact h4 ▸ Finset.card_le_univ _
    · have h4 : ({0, 1, α, β} : Finset F).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hαβ_eq]
        · simp [hα1.symm, hβ1.symm]
        · simp [zero_ne_one, hα0.symm, hβ0.symm]
      exact h4 ▸ Finset.card_le_univ _
  · intro hcard
    -- Pick a generator g of Fˣ; since |Fˣ| = q - 1 ≥ 3, g ≠ 1 and g^2 ≠ 1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hg1 : (g : F) ≠ 1 := by
      intro h
      have : g = 1 := Units.ext h
      rw [this, orderOf_one] at hord
      omega
    have hg2 : (g : F) * (g : F) ≠ 1 := by
      intro h
      have hsq : g ^ 2 = 1 := Units.ext (by simpa [sq] using h)
      have hdvd := orderOf_dvd_of_pow_eq_one hsq
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    have hg0 : (g : F) ≠ 0 := g.ne_zero
    -- Set a=b=c=d=x=u=1, y=g⁻¹, w=-g⁻² so α = g, β = g, αβ = g^2
    let y : F := (g : F)⁻¹
    let w : F := -((g : F) * (g : F))⁻¹
    let v : Fin 7 → (Fin 3 → F) := fun i => match i with
      | 0 => ![1, 0, 0]
      | 1 => ![0, 1, 0]
      | 2 => ![0, 0, 1]
      | 3 => ![0, 1, 1]
      | 4 => ![1, 0, 1]
      | 5 => ![1, y, 1]
      | 6 => ![1 + w, y, 1]
    refine ⟨⟨⟨v, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro i
      fin_cases i <;> intro h0
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 2)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 2)
    · intro i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simp at hi
      · have hp : dagN5.parents ⟨3, by decide⟩ = {1, 2} := by ext x; fin_cases x <;> simp [dagN5]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN5.parents ⟨4, by decide⟩ = {0, 2} := by ext x; fin_cases x <;> simp [dagN5]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN5.parents ⟨5, by decide⟩ = {1, 4} := by ext x; fin_cases x <;> simp [dagN5]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨y, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN5.parents ⟨6, by decide⟩ = {0, 5} := by ext x; fin_cases x <;> simp [dagN5]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨w, 1, ?_⟩; ext k; fin_cases k <;> simp [v, add_comm]
    · intro j
      apply linearIndependent_of_det_ne_zero_fin3
      fin_cases j
      · exact det_of_eq (a' := ![0, 1, 0]) (b' := ![0, 1, 1]) (c' := ![1, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert one_ne_zero (α := F) using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 1]) (b' := ![1, y, 1]) (c' := ![1 + w, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hwy : -(w * y) ≠ 0 := by dsimp only [w, y]; simp [hg0]
          convert hwy using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 0]) (b' := ![0, 1, 1]) (c' := ![1 + w, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have h1y : (1 : F) - y ≠ 0 := by
            intro h; exact hg1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
          convert h1y using 1; ring)
      · exact det_of_eq (a' := ![0, 0, 1]) (b' := ![0, 1, 1]) (c' := ![1 + w, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have h1w : -((1 : F) + w) ≠ 0 := by
            intro h
            have : (1 : F) + w = 0 := neg_eq_zero.mp h
            dsimp only [w] at this
            have hinv : ((g : F) * (g : F))⁻¹ = 1 := by linear_combination -this
            exact hg2 (inv_eq_one.mp hinv)
          convert h1w using 1; ring)
      · exact det_of_eq (a' := ![0, 1, 1]) (b' := ![1, 0, 1]) (c' := ![1 + w, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hyw : y + w ≠ 0 := by
            intro h
            dsimp only [y, w] at h
            have : ((g : F) * (g : F))⁻¹ = (g : F)⁻¹ := by linear_combination -h
            have hmul : (g : F) * (g : F) = (g : F) := inv_injective this
            exact hg1 (mul_right_cancel₀ hg0 (hmul.trans (one_mul _).symm))
          convert hyw using 1; ring)
    · intro k
      fin_cases k <;> simp [v, fin3_std0, fin3_std1, fin3_std2]

/-! ### 3. Network `𝒩_6` (7 subtrees, 6 sinks) -/

abbrev dagN6 : SubtreeDAG 6 3 where
  n := 7
  hn := by omega
  parents := ![∅, ∅, ∅, {0, 2}, {1, 3}, {0, 4}, {3, 5}]
  parents_lt := by
    intro i p hp
    fin_cases i <;> simp_all <;> omega
  parents_source := by
    intro i hi
    fin_cases i <;> simp_all
  parents_nonempty := by
    intro i hi
    fin_cases i <;> simp_all
  sinks := ![ ![1, 2, 5], ![1, 2, 6], ![0, 1, 6], ![2, 4, 6], ![2, 5, 6], ![1, 4, 6] ]

lemma dagN6_disjoint (j : Fin 6) : HasVertexDisjointPaths dagN6 (dagN6.sinkSet j) 3 := by
  fin_cases j
  · refine ⟨![1, 2, 5], ![ [1], [2], [0, 5] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 1 (by decide)
      · exact .source 2 (by decide)
      · exact .step (.source 0 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![1, 2, 6], ![ [1], [2], [0, 3, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 1 (by decide)
      · exact .source 2 (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![0, 1, 6], ![ [0], [1], [2, 3, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 0 (by decide)
      · exact .source 1 (by decide)
      · exact .step (.step (.source 2 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![2, 4, 6], ![ [2], [1, 4], [0, 3, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 2 (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![2, 5, 6], ![ [2], [1, 4, 5], [0, 3, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 2 (by decide)
      · exact .step (.step (.source 1 (by decide)) (by decide)) (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![1, 4, 6], ![ [1], [2, 3, 4], [0, 5, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 1 (by decide)
      · exact .step (.step (.source 2 (by decide)) (by decide)) (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all

theorem dagN6_solvable_iff (F : Type*) [Field F] [Fintype F] :
    Nonempty (NormalizedSubtreeAssignment dagN6 F) ↔ 5 ≤ Fintype.card F := by
  classical
  constructor
  · rintro ⟨A⟩
    have hv0 : A.vec 0 = ![1, 0, 0] := by simpa [fin3_std0] using A.source_std 0
    have hv1 : A.vec 1 = ![0, 1, 0] := by simpa [fin3_std1] using A.source_std 1
    have hv2 : A.vec 2 = ![0, 0, 1] := by simpa [fin3_std2] using A.source_std 2
    rcases mem_span_pair (by simpa [dagN6, span_image_pair] using A.localSpan 3 (by decide)) with ⟨a, b, hv3⟩
    rcases mem_span_pair (by simpa [dagN6, span_image_pair] using A.localSpan 4 (by decide)) with ⟨c, d, hv4⟩
    rcases mem_span_pair (by simpa [dagN6, span_image_pair] using A.localSpan 5 (by decide)) with ⟨x, y, hv5⟩
    rcases mem_span_pair (by simpa [dagN6, span_image_pair] using A.localSpan 6 (by decide)) with ⟨u, w, hv6⟩
    have d0 : Matrix.det (Matrix.of ![A.vec 1, A.vec 2, A.vec 5]) ≠ 0 := sink_det_ne_zero A 0
    have d1 : Matrix.det (Matrix.of ![A.vec 1, A.vec 2, A.vec 6]) ≠ 0 := sink_det_ne_zero A 1
    have d2 : Matrix.det (Matrix.of ![A.vec 0, A.vec 1, A.vec 6]) ≠ 0 := sink_det_ne_zero A 2
    have d3 : Matrix.det (Matrix.of ![A.vec 2, A.vec 4, A.vec 6]) ≠ 0 := sink_det_ne_zero A 3
    have d4 : Matrix.det (Matrix.of ![A.vec 2, A.vec 5, A.vec 6]) ≠ 0 := sink_det_ne_zero A 4
    have d5 : Matrix.det (Matrix.of ![A.vec 1, A.vec 4, A.vec 6]) ≠ 0 := sink_det_ne_zero A 5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, det3_eq, hv6, hv5, hv4, hv3, hv0,
      hv1, hv2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at d0 d1 d2 d3 d4 d5
    have hd4 : -(u * y * c * a) ≠ 0 := by convert d4 using 1; ring
    have hd5 : d * b * w * x ≠ 0 := by convert d5 using 1; ring
    have hd2 : b * (u + w * y * d) ≠ 0 := by convert d2 using 1; ring
    have hd3 : -(c * (u * a + w * x)) ≠ 0 := by convert d3 using 1; ring
    have hd0 : x + y * d * a ≠ 0 := by convert d0 using 1; ring
    have hd1 : u * a + w * (x + y * d * a) ≠ 0 := by convert d1 using 1; ring
    have ha : a ≠ 0 := fun h => hd4 (by simp [h])
    have hb : b ≠ 0 := fun h => hd5 (by simp [h])
    have hc : c ≠ 0 := fun h => hd4 (by simp [h])
    have hd : d ≠ 0 := fun h => hd5 (by simp [h])
    have hx : x ≠ 0 := fun h => hd5 (by simp [h])
    have hy : y ≠ 0 := fun h => hd4 (by simp [h])
    have hu : u ≠ 0 := fun h => hd4 (by simp [h])
    have hw : w ≠ 0 := fun h => hd5 (by simp [h])
    let X : F := w * x / (u * a)
    let Y : F := w * y * d / u
    have hX0 : X ≠ 0 := div_ne_zero (mul_ne_zero hw hx) (mul_ne_zero hu ha)
    have hY0 : Y ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hw hy) hd) hu
    have hXm1 : X ≠ -1 := by
      intro h
      have : w * x = -(u * a) := by
        have := (div_eq_iff (mul_ne_zero hu ha)).mp h
        linear_combination this
      exact hd3 (by rw [show u * a + w * x = 0 by linear_combination this]; simp)
    have hYm1 : Y ≠ -1 := by
      intro h
      have : w * y * d = -u := by
        have := (div_eq_iff hu).mp h
        linear_combination this
      exact hd2 (by rw [show u + w * y * d = 0 by linear_combination this]; simp)
    have hXY0 : X + Y ≠ 0 := by
      intro h
      have hsum : X + Y = w * (x + y * d * a) / (u * a) := by dsimp only [X, Y]; field_simp
      rw [hsum] at h
      have hnum : w * (x + y * d * a) = 0 := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero hu ha)
      exact hd0 ((mul_eq_zero.mp hnum).resolve_left hw)
    have hXYm1 : X + Y ≠ -1 := by
      intro h
      have hsum : X + Y = w * (x + y * d * a) / (u * a) := by dsimp only [X, Y]; field_simp
      rw [hsum] at h
      have : w * (x + y * d * a) = -(u * a) := by
        have := (div_eq_iff (mul_ne_zero hu ha)).mp h
        linear_combination this
      exact hd1 (by linear_combination this)
    -- Show |F| ≥ 5:
    by_contra hlt
    have hle4 : Fintype.card F ≤ 4 := by omega
    by_cases h0m1 : (-1 : F) = 1
    · -- Characteristic 2: -1 = 1, so X, Y ∈ F \ {0, 1}, and X ≠ Y (since X + Y ≠ 0 and 2 = 0)
      have h2 : (2 : F) = 0 := by linear_combination -h0m1
      have hXY_ne : X ≠ Y := by
        intro h
        apply hXY0
        rw [h, ← two_mul, h2, zero_mul]
      -- Now {0, 1, X, Y, X+Y} has 5 distinct elements!
      have hX1 : X ≠ 1 := h0m1 ▸ hXm1
      have hY1 : Y ≠ 1 := h0m1 ▸ hYm1
      have hXY1 : X + Y ≠ 1 := h0m1 ▸ hXYm1
      have hXY_X : X + Y ≠ X := fun h => hY0 (add_left_cancel (h.trans (add_zero X).symm))
      have hXY_Y : X + Y ≠ Y := fun h => hX0 (add_right_cancel (h.trans (zero_add Y).symm))
      have h5 : ({0, 1, X, Y, X + Y} : Finset F).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hXY_Y.symm]
        · simp [hXY_ne, hXY_X.symm]
        · simp [hX1.symm, hY1.symm, hXY1.symm]
        · simp [zero_ne_one, hX0.symm, hY0.symm, hXY0.symm]
      have := h5 ▸ Finset.card_le_univ ({0, 1, X, Y, X + Y} : Finset F)
      omega
    · -- Characteristic ≠ 2: 0, -1, 1 are 3 distinct elements; and X ∉ {0, -1}.
      -- If |F| ≤ 4, since 0, -1, X are distinct, either |F| = 3 (forcing X = Y = 1 and X+Y = 2 = -1!)
      -- or |F| = 4 (impossible since 4 is a power of 2, char = 2!).
      have hcard3 : Fintype.card F = 3 := by
        have h3 : ({0, -1, X} : Finset F).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hXm1.symm]
          · simp [neg_eq_zero.not.mpr one_ne_zero, hX0.symm]
        have hge3 : 3 ≤ Fintype.card F := h3 ▸ Finset.card_le_univ _
        have hne4 : Fintype.card F ≠ 4 := by
          intro h4
          rcases CharP.exists F with ⟨p, hp⟩
          have : CharP F p := hp
          rcases FiniteField.card F p with ⟨n, hp_prime, hcard_eq⟩
          have hp2 : p = 2 := by
            have hdvd : p ∣ 4 := by
              rw [← h4, hcard_eq]
              exact dvd_pow_self p n.2.ne'
            have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
            have hge2 := hp_prime.two_le
            interval_cases p
            · rfl
            · omega
            · exact absurd hp_prime (by decide)
          have h2zero : (2 : F) = 0 := by
            have := CharP.cast_eq_zero F p
            simpa [hp2] using this
          exact h0m1 (by linear_combination -h2zero)
        omega
      -- In |F| = 3, F = {0, -1, 1}, so X = 1 and Y = 1, hence 1 + 1 = -1 contradicts hXYm1
      have hF : (Finset.univ : Finset F) = {0, -1, 1} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, hcard3]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h0m1]
        · simp [neg_eq_zero.not.mpr one_ne_zero, zero_ne_one]
      have hX1 : X = 1 := by
        have : X ∈ ({0, -1, 1} : Finset F) := hF ▸ Finset.mem_univ X
        simp [hX0, hXm1] at this
        exact this
      have hY1 : Y = 1 := by
        have : Y ∈ ({0, -1, 1} : Finset F) := hF ▸ Finset.mem_univ Y
        simp [hY0, hYm1] at this
        exact this
      have h2m1 : (1 : F) + 1 = -1 := by
        have : (1 : F) + 1 ∈ ({0, -1, 1} : Finset F) := hF ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact absurd (by linear_combination -h : (-1 : F) = 1) h0m1
        · exact h
        · exact absurd (add_left_cancel (h.trans (add_zero 1).symm)) one_ne_zero
      rw [hX1, hY1] at hXYm1
      exact hXYm1 h2m1
  · intro hcard
    -- Pick X ∈ F \ {0, -1} and Y ∈ F \ {0, -1, -X, -1-X}
    have hexX : ∃ X : F, X ≠ 0 ∧ X ≠ -1 := by
      by_contra hno; push Not at hno
      have hle : Fintype.card F ≤ ({0, -1} : Finset F).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card fun z _ => ?_
        by_cases hz : z = 0
        · simp [hz]
        · simp [hno z hz]
      have : ({0, -1} : Finset F).card ≤ 2 := Finset.card_le_two
      omega
    rcases hexX with ⟨X, hX0, hXm1⟩
    have hexY : ∃ Y : F, Y ≠ 0 ∧ Y ≠ -1 ∧ Y ≠ -X ∧ Y ≠ -1 - X := by
      by_contra hno; push Not at hno
      have hle : Fintype.card F ≤ ({0, -1, -X, -1 - X} : Finset F).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card fun z _ => ?_
        by_cases h1 : z = 0; · simp [h1]
        by_cases h2 : z = -1; · simp [h2]
        by_cases h3 : z = -X; · simp [h3]
        simp [hno z h1 h2 h3]
      have h4 : ({0, -1, -X, -1 - X} : Finset F).card ≤ 4 := by
        calc ({0, -1, -X, -1 - X} : Finset F).card
            ≤ ({-1, -X, -1 - X} : Finset F).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({-X, -1 - X} : Finset F).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
          _ = 4 := rfl
      omega
    rcases hexY with ⟨Y, hY0, hYm1, hYnX, hYn1X⟩
    -- Set a=b=c=d=u=w=1, x=X, y=Y
    let v : Fin 7 → (Fin 3 → F) := fun i => match i with
      | 0 => ![1, 0, 0]
      | 1 => ![0, 1, 0]
      | 2 => ![0, 0, 1]
      | 3 => ![1, 0, 1]
      | 4 => ![1, 1, 1]
      | 5 => ![X + Y, Y, Y]
      | 6 => ![1 + X + Y, Y, 1 + Y]
    refine ⟨⟨⟨v, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro i
      fin_cases i <;> intro h0
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 2)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 0)
      · exact hY0 (congr_fun h0 1)
      · exact hY0 (congr_fun h0 1)
    · intro i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simp at hi
      · have hp : dagN6.parents ⟨3, by decide⟩ = {0, 2} := by ext x; fin_cases x <;> simp [dagN6]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN6.parents ⟨4, by decide⟩ = {1, 3} := by ext x; fin_cases x <;> simp [dagN6]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN6.parents ⟨5, by decide⟩ = {0, 4} := by ext x; fin_cases x <;> simp [dagN6]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨X, Y, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN6.parents ⟨6, by decide⟩ = {3, 5} := by ext x; fin_cases x <;> simp [dagN6]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v, add_assoc]
    · intro j
      apply linearIndependent_of_det_ne_zero_fin3
      fin_cases j
      · exact det_of_eq (a' := ![0, 1, 0]) (b' := ![0, 0, 1]) (c' := ![X + Y, Y, Y]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have : X + Y ≠ 0 := fun h => hYnX (eq_neg_of_add_eq_zero_right h)
          convert this using 1; ring)
      · exact det_of_eq (a' := ![0, 1, 0]) (b' := ![0, 0, 1]) (c' := ![1 + X + Y, Y, 1 + Y]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have : 1 + X + Y ≠ 0 := fun h => hYn1X (by linear_combination h)
          convert this using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 0]) (b' := ![0, 1, 0]) (c' := ![1 + X + Y, Y, 1 + Y]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have : 1 + Y ≠ 0 := fun h => hYm1 (eq_neg_of_add_eq_zero_right h)
          convert this using 1; ring)
      · exact det_of_eq (a' := ![0, 0, 1]) (b' := ![1, 1, 1]) (c' := ![1 + X + Y, Y, 1 + Y]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have : -(1 + X) ≠ 0 := fun h => hXm1 (by linear_combination neg_eq_zero.mp h)
          convert this using 1; ring)
      · exact det_of_eq (a' := ![0, 0, 1]) (b' := ![X + Y, Y, Y]) (c' := ![1 + X + Y, Y, 1 + Y]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have : -Y ≠ 0 := neg_ne_zero.mpr hY0
          convert this using 1; ring)
      · exact det_of_eq (a' := ![0, 1, 0]) (b' := ![1, 1, 1]) (c' := ![1 + X + Y, Y, 1 + Y]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert hX0 using 1; ring)
    · intro k
      fin_cases k <;> simp [v, fin3_std0, fin3_std1, fin3_std2]

/-! ### 4. Network `𝒩_10` (8 subtrees, 10 sinks) -/

abbrev dagN10 : SubtreeDAG 10 3 where
  n := 8
  hn := by omega
  parents := ![∅, ∅, ∅, {0, 2}, {1, 2}, {0, 4}, {1, 3}, {2, 5}]
  parents_lt := by
    intro i p hp
    fin_cases i <;> simp_all <;> omega
  parents_source := by
    intro i hi
    fin_cases i <;> simp_all
  parents_nonempty := by
    intro i hi
    fin_cases i <;> simp_all
  sinks := ![ ![4, 5, 6], ![3, 4, 7], ![3, 5, 6], ![0, 6, 7], ![4, 6, 7],
              ![0, 1, 7], ![1, 6, 7], ![5, 6, 7], ![0, 3, 7], ![1, 4, 6] ]

lemma dagN10_disjoint (j : Fin 10) : HasVertexDisjointPaths dagN10 (dagN10.sinkSet j) 3 := by
  fin_cases j
  · refine ⟨![4, 5, 6], ![ [1, 4], [0, 5], [2, 3, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.source 0 (by decide)) (by decide)
      · exact .step (.step (.source 2 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![3, 4, 7], ![ [0, 3], [1, 4], [2, 7] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .step (.source 0 (by decide)) (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![3, 5, 6], ![ [2, 3], [0, 5], [1, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .step (.source 2 (by decide)) (by decide)
      · exact .step (.source 0 (by decide)) (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![0, 6, 7], ![ [0], [1, 6], [2, 7] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 0 (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![4, 6, 7], ![ [1, 4], [0, 3, 6], [2, 7] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![0, 1, 7], ![ [0], [1], [2, 7] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 0 (by decide)
      · exact .source 1 (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![1, 6, 7], ![ [1], [0, 3, 6], [2, 7] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 1 (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![5, 6, 7], ![ [0, 5], [1, 6], [2, 7] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .step (.source 0 (by decide)) (by decide)
      · exact .step (.source 1 (by decide)) (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![0, 3, 7], ![ [0], [2, 3], [1, 4, 5, 7] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 0 (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
      · exact .step (.step (.step (.source 1 (by decide)) (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · refine ⟨![1, 4, 6], ![ [1], [2, 4], [0, 3, 6] ], ?_, ?_, ?_⟩
    · intro i; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by fin_cases i <;> rfl⟩
    · intro i; fin_cases i
      · exact .source 1 (by decide)
      · exact .step (.source 2 (by decide)) (by decide)
      · exact .step (.step (.source 0 (by decide)) (by decide)) (by decide)
    · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> simp_all

theorem dagN10_solvable_iff (F : Type*) [Field F] [Fintype F] :
    Nonempty (NormalizedSubtreeAssignment dagN10 F) ↔ 7 ≤ Fintype.card F := by
  classical
  constructor
  · rintro ⟨A⟩
    have hv0 : A.vec 0 = ![1, 0, 0] := by simpa [fin3_std0] using A.source_std 0
    have hv1 : A.vec 1 = ![0, 1, 0] := by simpa [fin3_std1] using A.source_std 1
    have hv2 : A.vec 2 = ![0, 0, 1] := by simpa [fin3_std2] using A.source_std 2
    rcases mem_span_pair (by simpa [dagN10, span_image_pair] using A.localSpan 3 (by decide)) with ⟨a3, c3, hv3⟩
    rcases mem_span_pair (by simpa [dagN10, span_image_pair] using A.localSpan 4 (by decide)) with ⟨b4, c4, hv4⟩
    rcases mem_span_pair (by simpa [dagN10, span_image_pair] using A.localSpan 5 (by decide)) with ⟨α5, β5, hv5⟩
    rcases mem_span_pair (by simpa [dagN10, span_image_pair] using A.localSpan 6 (by decide)) with ⟨α6, β6, hv6⟩
    rcases mem_span_pair (by simpa [dagN10, span_image_pair] using A.localSpan 7 (by decide)) with ⟨δ, γ, hv7⟩
    have d0 : Matrix.det (Matrix.of ![A.vec 4, A.vec 5, A.vec 6]) ≠ 0 := sink_det_ne_zero A 0
    have d1 : Matrix.det (Matrix.of ![A.vec 3, A.vec 4, A.vec 7]) ≠ 0 := sink_det_ne_zero A 1
    have d2 : Matrix.det (Matrix.of ![A.vec 3, A.vec 5, A.vec 6]) ≠ 0 := sink_det_ne_zero A 2
    have d3 : Matrix.det (Matrix.of ![A.vec 0, A.vec 6, A.vec 7]) ≠ 0 := sink_det_ne_zero A 3
    have d4 : Matrix.det (Matrix.of ![A.vec 4, A.vec 6, A.vec 7]) ≠ 0 := sink_det_ne_zero A 4
    have d5 : Matrix.det (Matrix.of ![A.vec 0, A.vec 1, A.vec 7]) ≠ 0 := sink_det_ne_zero A 5
    have d6 : Matrix.det (Matrix.of ![A.vec 1, A.vec 6, A.vec 7]) ≠ 0 := sink_det_ne_zero A 6
    have d7 : Matrix.det (Matrix.of ![A.vec 5, A.vec 6, A.vec 7]) ≠ 0 := sink_det_ne_zero A 7
    have d8 : Matrix.det (Matrix.of ![A.vec 0, A.vec 3, A.vec 7]) ≠ 0 := sink_det_ne_zero A 8
    have d9 : Matrix.det (Matrix.of ![A.vec 1, A.vec 4, A.vec 6]) ≠ 0 := sink_det_ne_zero A 9
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, det3_eq, hv7, hv6, hv5, hv4, hv3,
      hv0, hv1, hv2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
    have hd9 : β6 * a3 * c4 ≠ 0 := by convert d9 using 1; ring
    have hd8 : -(γ * c3 * β5 * b4) ≠ 0 := by convert d8 using 1; ring
    have ha3 : a3 ≠ 0 := fun h => hd9 (by simp [h])
    have hc3 : c3 ≠ 0 := fun h => hd8 (by simp [h])
    have hb4 : b4 ≠ 0 := fun h => hd8 (by simp [h])
    have hc4 : c4 ≠ 0 := fun h => hd9 (by simp [h])
    have hβ5 : β5 ≠ 0 := fun h => hd8 (by simp [h])
    have hβ6 : β6 ≠ 0 := fun h => hd9 (by simp [h])
    have hγ : γ ≠ 0 := fun h => hd8 (by simp [h])
    -- Normalized parameters x, y, z matching (eq:n10-norm):
    let x : F := α5 * c3 / (β5 * c4 * a3)
    let y : F := α6 * c4 / (β6 * c3 * b4)
    let z : F := (γ * β5 * c4 + δ) / (γ * β5 * c4)
    have hden5 : β5 * c4 * a3 ≠ 0 := mul_ne_zero (mul_ne_zero hβ5 hc4) ha3
    have hden6 : β6 * c3 * b4 ≠ 0 := mul_ne_zero (mul_ne_zero hβ6 hc3) hb4
    have hden7 : γ * β5 * c4 ≠ 0 := mul_ne_zero (mul_ne_zero hγ hβ5) hc4
    have hx0 : x ≠ 0 := by
      intro h
      have hα5 : α5 = 0 := by
        have := (div_eq_zero_iff.mp h).resolve_right hden5
        exact (mul_eq_zero.mp this).resolve_right hc3
      exact d0 (by rw [hα5]; ring)
    have hy0 : y ≠ 0 := by
      intro h
      have hα6 : α6 = 0 := by
        have := (div_eq_zero_iff.mp h).resolve_right hden6
        exact (mul_eq_zero.mp this).resolve_right hc4
      exact d2 (by rw [hα6]; ring)
    have hx1 : x ≠ 1 := by
      intro h
      have heq : α5 * c3 = β5 * c4 * a3 := (div_eq_one_iff_eq hden5).mp h
      exact d2 (by linear_combination α6 * heq)
    have hy1 : y ≠ 1 := by
      intro h
      have heq : α6 * c4 = β6 * c3 * b4 := (div_eq_one_iff_eq hden6).mp h
      exact d0 (by linear_combination α5 * heq)
    have hxy1 : x * y ≠ 1 := by
      intro h
      have hprod : x * y = (α5 * α6) / (β5 * β6 * a3 * b4) := by dsimp only [x, y]; field_simp
      rw [hprod] at h
      have heq : α5 * α6 = β5 * β6 * a3 * b4 :=
        (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ5 hβ6) ha3) hb4)).mp h
      exact d7 (by linear_combination δ * heq)
    have hz0' : z ≠ 0 := by
      intro h
      have hnum : γ * β5 * c4 + δ = 0 := (div_eq_zero_iff.mp h).resolve_right hden7
      exact d5 (by linear_combination hnum)
    have hz1 : z ≠ 1 := by
      intro h
      have heq : γ * β5 * c4 + δ = γ * β5 * c4 := (div_eq_one_iff_eq hden7).mp h
      have hδ : δ = 0 := by linear_combination heq
      exact d7 (by rw [hδ]; ring)
    have hzx : z ≠ x := by
      intro h
      have hsub : z - x = 0 := sub_eq_zero.mpr h
      have hfrac : z - x = (γ * β5 * c4 * a3 + δ * a3 - γ * α5 * c3) / (γ * β5 * c4 * a3) := by
        dsimp only [z, x]; field_simp
      rw [hfrac] at hsub
      have hnum : γ * β5 * c4 * a3 + δ * a3 - γ * α5 * c3 = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (mul_ne_zero hden7 ha3)
      exact d6 (by linear_combination -β6 * hnum)
    have hzy : z ≠ y⁻¹ := by
      intro h
      have hmul : y * z = 1 := by rw [h, mul_inv_cancel₀ hy0]
      have hsub : y * z - 1 = 0 := sub_eq_zero.mpr hmul
      have hfrac : y * z - 1 = (α6 * (γ * β5 * c4 + δ) - β6 * c3 * b4 * γ * β5) /
          (β6 * c3 * b4 * γ * β5) := by
        dsimp only [y, z]; field_simp
      rw [hfrac] at hsub
      have hnum : α6 * (γ * β5 * c4 + δ) - β6 * c3 * b4 * γ * β5 = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (mul_ne_zero (mul_ne_zero hden6 hγ) hβ5)
      exact d3 (by linear_combination hnum)
    have hzx1 : z ≠ x + 1 := by
      intro h
      have hsub : z - x - 1 = 0 := by linear_combination h
      have hfrac : z - x - 1 = (δ * a3 - γ * α5 * c3) / (γ * β5 * c4 * a3) := by
        dsimp only [z, x]; field_simp; ring
      rw [hfrac] at hsub
      have hnum : δ * a3 - γ * α5 * c3 = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (mul_ne_zero hden7 ha3)
      exact d1 (by linear_combination b4 * hnum)
    have hzxy : z ≠ x + 1 - x * y := by
      intro h
      have hsub : x + 1 - x * y - z = 0 := by linear_combination -h
      have hfrac : x + 1 - x * y - z =
          (γ * α5 * c3 * β6 * b4 - γ * α5 * α6 * c4 - δ * β6 * a3 * b4) /
          (γ * β5 * c4 * β6 * a3 * b4) := by
        dsimp only [x, y, z]; field_simp; ring
      rw [hfrac] at hsub
      have hnum : γ * α5 * c3 * β6 * b4 - γ * α5 * α6 * c4 - δ * β6 * a3 * b4 = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hden7 hβ6) ha3) hb4)
      exact d4 (by linear_combination hnum)
    -- Now {0, 1, x, y⁻¹} are 4 distinct elements, and z is a 5th element, so |F| ≥ 5!
    have hyinv0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
    have hyinv1 : y⁻¹ ≠ 1 := fun h => hy1 (inv_eq_one.mp h)
    have hyinvx : y⁻¹ ≠ x := fun h => hxy1 (by rw [← h, inv_mul_cancel₀ hy0])
    have h5 : ({0, 1, x, y⁻¹, z} : Finset F).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy.symm]
      · simp [hyinvx.symm, hzx.symm]
      · simp [hx1.symm, hyinv1.symm, hz1.symm]
      · simp [zero_ne_one, hx0.symm, hyinv0.symm, hz0'.symm]
    have hge5 : 5 ≤ Fintype.card F := h5 ▸ Finset.card_le_univ _
    -- Since |F| is a prime power and |F| ≥ 5, we only need to rule out |F| = 5 and |F| = 6!
    by_contra hlt
    have hle6 : Fintype.card F ≤ 6 := by omega
    have hne6 : Fintype.card F ≠ 6 := by
      intro h6
      rcases CharP.exists F with ⟨p, hp⟩
      have : CharP F p := hp
      rcases FiniteField.card F p with ⟨n, hp_prime, hcard_eq⟩
      have hdvd : p ∣ 6 := by rw [← h6, hcard_eq]; exact dvd_pow_self p n.2.ne'
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hge2 := hp_prime.two_le
      have hpow : p ^ (n : ℕ) = 6 := hcard_eq.symm.trans h6
      set m : ℕ := (n : ℕ)
      interval_cases p
      · -- p = 2: 2^m = 6 impossible
        have : m ≤ 3 := by
          by_contra hgt; have : 2 ^ 3 < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        interval_cases m <;> omega
      · -- p = 3: 3^m = 6 impossible
        have : m ≤ 2 := by
          by_contra hgt; have : 3 ^ 2 < 3 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        interval_cases m <;> omega
      · exact absurd hp_prime (by decide)
      · omega
      · exact absurd hp_prime (by decide)
    have hcard5 : Fintype.card F = 5 := by omega
    -- In |F| = 5, F = {0, 1, x, y⁻¹, z}. Consider x + 1 and x + 1 - x*y!
    have hF5 : (Finset.univ : Finset F) = {0, 1, x, y⁻¹, z} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard5, h5]
    -- x + 1 ∈ {0, 1, x, y⁻¹, z}, and x + 1 ≠ 1 (since x ≠ 0), x + 1 ≠ x (since 1 ≠ 0), x + 1 ≠ z (hzx1).
    -- So x + 1 = 0 OR x + 1 = y⁻¹!
    have hx1_mem : x + 1 ∈ ({0, 1, x, y⁻¹, z} : Finset F) := hF5 ▸ Finset.mem_univ _
    have hx1_ne1 : x + 1 ≠ 1 := fun h => hx0 (add_right_cancel (h.trans (zero_add 1).symm))
    have hx1_nex : x + 1 ≠ x := fun h => one_ne_zero (add_left_cancel (h.trans (add_zero x).symm))
    simp only [Finset.mem_insert, Finset.mem_singleton, hx1_ne1, hx1_nex, hzx1.symm, false_or,
      or_false] at hx1_mem
    -- Also x + 1 - x*y ∈ {0, 1, x, y⁻¹, z} and ≠ 1, ≠ x, ≠ z:
    have hxy_mem : x + 1 - x * y ∈ ({0, 1, x, y⁻¹, z} : Finset F) := hF5 ▸ Finset.mem_univ _
    have hxy_ne1 : x + 1 - x * y ≠ 1 := by
      intro h
      have : x * (1 - y) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hx0 h1
      · exact hy1 (sub_eq_zero.mp h2).symm
    have hxy_nex : x + 1 - x * y ≠ x := by
      intro h
      have : x * y = 1 := by linear_combination -h
      exact hxy1 this
    simp only [Finset.mem_insert, Finset.mem_singleton, hxy_ne1, hxy_nex, hzxy.symm, false_or,
      or_false] at hxy_mem
    rcases hx1_mem with hx_m1 | hx1_yinv
    · -- Case x = -1: then x + 1 - x*y = y, so y ∈ {0, y⁻¹}, hence y = y⁻¹ so y^2 = 1 -> y = -1 = x -> x*y = 1!
      have hx_eq : x = -1 := eq_neg_of_add_eq_zero_left hx_m1
      rw [hx_eq] at hxy_mem
      have hsimp : (-1 : F) + 1 - (-1) * y = y := by ring
      rw [hsimp] at hxy_mem
      rcases hxy_mem with hy_z | hy_inv
      · exact hy0 hy_z
      · have hsq : y * y = 1 := by
          calc y * y = y⁻¹ * y := by rw [← hy_inv]
            _ = 1 := inv_mul_cancel₀ hy0
        have : (y - 1) * (y + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hy1 (sub_eq_zero.mp h1)
        · have hy_m1 : y = -1 := eq_neg_of_add_eq_zero_left h2
          exact hxy1 (by rw [hx_eq, hy_m1]; ring)
    · -- Case x + 1 = y⁻¹: then x + 1 - x*y ≠ y⁻¹ (since x*y ≠ 0), so x + 1 - x*y = 0!
      rcases hxy_mem with hzero | heq_yinv
      · -- x + 1 = x*y, and y⁻¹ = x + 1 => (x + 1)^2 = x => x^2 + x + 1 = 0
        have hsq : (x + 1) ^ 2 = x := by
          have hy_eq : y = (x + 1)⁻¹ := by rw [hx1_yinv, inv_inv]
          have hx1_ne0 : x + 1 ≠ 0 := hx1_yinv ▸ hyinv0
          have : x + 1 = x * (x + 1)⁻¹ := by rw [← hy_eq]; linear_combination hzero
          calc (x + 1) ^ 2 = (x + 1) * (x + 1) := sq _
            _ = x * (x + 1)⁻¹ * (x + 1) := by rw [← this]
            _ = x := by field_simp
        -- In |F| = 5, char F = 5, so (2x + 1)^2 = 4x^2 + 4x + 1 = -3 = 2, wait: x^2 + x + 1 = 0 has no root in F_5!
        -- Even simpler: over any field of card 5, every a ≠ 0 satisfies a^4 = 1!
        -- If x^2 + x + 1 = 0, then x^3 = 1 (since (x - 1)(x^2 + x + 1) = 0), and x^4 = 1 (Fermat), so x = 1!
        have hx3 : x ^ 3 = 1 := by
          have : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by ring
          have h0 : x ^ 2 + x + 1 = 0 := by linear_combination hsq
          have : x ^ 3 - 1 = 0 := by rw [← this, h0, mul_zero]
          exact sub_eq_zero.mp this
        have hx4 : x ^ 4 = 1 := by
          have hu : (Units.mk0 x hx0) ^ (Fintype.card Fˣ) = 1 := pow_card_eq_one
          have hcu : Fintype.card Fˣ = 4 := by rw [Fintype.card_units, hcard5]
          rw [hcu] at hu
          exact congr_arg Units.val hu
        have : x = 1 := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * x ^ 3 := by rw [hx3]
            _ = x ^ 4 := by ring
            _ = 1 := hx4
        exact hx1 this
      · -- x + 1 - x*y = y⁻¹ = x + 1 => x*y = 0, contradiction
        rw [← hx1_yinv] at heq_yinv
        have : x * y = 0 := by linear_combination -heq_yinv
        exact mul_ne_zero hx0 hy0 this
  · intro hcard
    -- Pick x ∈ F \ {0, 1}, y ∈ F \ {0, 1, x⁻¹}, z ∈ F \ {0, 1, x, x+1, y⁻¹, x+1-xy}
    have hex_x : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
      by_contra hno; push Not at hno
      have hle : Fintype.card F ≤ ({0, 1} : Finset F).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card fun a _ => ?_
        by_cases h : a = 0
        · simp [h]
        · simp [hno a h]
      have : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      omega
    rcases hex_x with ⟨x, hx0, hx1⟩
    have hex_y : ∃ y : F, y ≠ 0 ∧ y ≠ 1 ∧ y ≠ x⁻¹ := by
      by_contra hno; push Not at hno
      have hle : Fintype.card F ≤ ({0, 1, x⁻¹} : Finset F).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card fun a _ => ?_
        by_cases h1 : a = 0; · simp [h1]
        by_cases h2 : a = 1; · simp [h2]
        simp [hno a h1 h2]
      have h3 : ({0, 1, x⁻¹} : Finset F).card ≤ 3 := by
        calc ({0, 1, x⁻¹} : Finset F).card ≤ ({1, x⁻¹} : Finset F).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
      omega
    rcases hex_y with ⟨y, hy0, hy1, hyxinv⟩
    have hxy1 : x * y ≠ 1 := fun h => hyxinv (eq_inv_of_mul_eq_one_right h)
    have hex_z : ∃ z : F, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ x ∧ z ≠ x + 1 ∧ z ≠ y⁻¹ ∧ z ≠ x + 1 - x * y := by
      let S : Finset F := {0, 1, x, x + 1, y⁻¹, x + 1 - x * y}
      have hScard : S.card ≤ 6 := by
        dsimp only [S]
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
        refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
        refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
        exact Nat.succ_le_succ Finset.card_le_two
      have hne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset F) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      rcases hne with ⟨z, hz⟩
      rw [Finset.mem_sdiff] at hz
      have hzS := hz.2
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hzS
      exact ⟨z, hzS.1, hzS.2.1, hzS.2.2.1, hzS.2.2.2.1, hzS.2.2.2.2.1, hzS.2.2.2.2.2⟩
    rcases hex_z with ⟨z, hz0, hz1, hzx, hzx1, hzy, hzxy⟩
    let v : Fin 8 → (Fin 3 → F) := fun i => match i with
      | 0 => ![1, 0, 0]
      | 1 => ![0, 1, 0]
      | 2 => ![0, 0, 1]
      | 3 => ![1, 0, 1]
      | 4 => ![0, 1, 1]
      | 5 => ![x, 1, 1]
      | 6 => ![1, y, 1]
      | 7 => ![x, 1, z]
    refine ⟨⟨⟨v, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro i
      fin_cases i <;> intro h0
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 2)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
    · intro i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simp at hi
      · have hp : dagN10.parents ⟨3, by decide⟩ = {0, 2} := by ext x; fin_cases x <;> simp [dagN10]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN10.parents ⟨4, by decide⟩ = {1, 2} := by ext x; fin_cases x <;> simp [dagN10]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN10.parents ⟨5, by decide⟩ = {0, 4} := by ext x; fin_cases x <;> simp [dagN10]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨x, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN10.parents ⟨6, by decide⟩ = {1, 3} := by ext x; fin_cases x <;> simp [dagN10]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨y, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
      · have hp : dagN10.parents ⟨7, by decide⟩ = {2, 5} := by ext x; fin_cases x <;> simp [dagN10]
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨z - 1, 1, ?_⟩; ext k; fin_cases k <;> simp [v]
    · intro j
      apply linearIndependent_of_det_ne_zero_fin3
      fin_cases j
      · exact det_of_eq (a' := ![0, 1, 1]) (b' := ![x, 1, 1]) (c' := ![1, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert mul_ne_zero hx0 (sub_ne_zero.mpr hy1) using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 1]) (b' := ![0, 1, 1]) (c' := ![x, 1, z]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert sub_ne_zero.mpr hzx1 using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 1]) (b' := ![x, 1, 1]) (c' := ![1, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert mul_ne_zero hy0 (sub_ne_zero.mpr hx1) using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 0]) (b' := ![1, y, 1]) (c' := ![x, 1, z]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have : y * z - 1 ≠ 0 := by
            intro h; apply hzy
            exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h)
          convert this using 1; ring)
      · exact det_of_eq (a' := ![0, 1, 1]) (b' := ![1, y, 1]) (c' := ![x, 1, z]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert sub_ne_zero.mpr hzxy.symm using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 0]) (b' := ![0, 1, 0]) (c' := ![x, 1, z]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert hz0 using 1; ring)
      · exact det_of_eq (a' := ![0, 1, 0]) (b' := ![1, y, 1]) (c' := ![x, 1, z]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert sub_ne_zero.mpr hzx.symm using 1; ring)
      · exact det_of_eq (a' := ![x, 1, 1]) (b' := ![1, y, 1]) (c' := ![x, 1, z]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert mul_ne_zero (sub_ne_zero.mpr hz1) (sub_ne_zero.mpr hxy1) using 1; ring)
      · exact det_of_eq (a' := ![1, 0, 0]) (b' := ![1, 0, 1]) (c' := ![x, 1, z]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert neg_ne_zero.mpr (one_ne_zero (α := F)) using 1; ring)
      · exact det_of_eq (a' := ![0, 1, 0]) (b' := ![0, 1, 1]) (c' := ![1, y, 1]) rfl rfl rfl (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert one_ne_zero (α := F) using 1; ring)
    · intro k
      fin_cases k <;> simp [v, fin3_std0, fin3_std1, fin3_std2]

/-! ### 5. Infinite Family `ℳ_q^{(5)}` (`q ≥ 4`, `q + 4` subtrees, `q(q+1)/2 - 2` sinks) -/

section InfiniteFamily

/-- The list of all sink triples of `ℳ_q^{(5)}` for `m = q - 3 ≥ 1` (so `n = 7 + m = q + 4`). -/
def mq5SinkList (m : ℕ) (hm : 1 ≤ m) : List (Fin 3 → Fin (7 + m)) :=
  let v0 : Fin (7 + m) := ⟨0, by omega⟩
  let v1 : Fin (7 + m) := ⟨1, by omega⟩
  let v3 : Fin (7 + m) := ⟨3, by omega⟩
  let v4 : Fin (7 + m) := ⟨4, by omega⟩
  let v5 : Fin (7 + m) := ⟨5, by omega⟩
  let v6 : Fin (7 + m) := ⟨6, by omega⟩
  let wm : Fin (7 + m) := ⟨6 + m, by omega⟩
  let wi : Fin m → Fin (7 + m) := fun i => ⟨7 + i.val, by omega⟩
  -- (i) 4 setup sinks
  [ ![v4, v5, v6], ![v3, v5, v6], ![v1, v4, v6], ![v0, v3, wm] ] ++
  -- (ii) 4m chain sinks
  (List.finRange m).flatMap (fun i =>
    [ ![v0, v1, wi i], ![v5, v6, wi i], ![v1, v6, wi i], ![v0, v6, wi i] ]) ++
  -- (iii) m(m-1)/2 pairwise sinks (0, w_i, w_j) for i < j
  (List.finRange m).flatMap (fun i =>
    ((List.finRange m).filter (fun j => i.val < j.val)).map (fun j => ![v0, wi i, wi j]))

lemma mq5SinkList_length (m : ℕ) (hm : 1 ≤ m) :
    (mq5SinkList m hm).length = 4 + 4 * m + m * (m - 1) / 2 := by
  unfold mq5SinkList
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.length_map, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
  -- Show ∑_{i < m} |{j < m | i < j}| = m * (m - 1) / 2
  have hsum : ((List.finRange m).map (fun i : Fin m =>
      ((List.finRange m).filter (fun j : Fin m => i.val < j.val)).length)).sum =
      m * (m - 1) / 2 := by
    have h1 : ∀ i : Fin m,
        ((List.finRange m).filter (fun j : Fin m => i.val < j.val)).length = m - 1 - i.val := by
      intro i
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      have hset : ((List.finRange m).filter (fun j : Fin m => i.val < j.val)).toFinset =
          Finset.univ.filter (fun j : Fin m => i.val < j.val) := by
        ext j; simp
      rw [hset]
      have hbij : (Finset.univ.filter (fun j : Fin m => i.val < j.val)).card =
          (Finset.range (m - 1 - i.val)).card := by
        refine Finset.card_bij (fun j _ => j.val - (i.val + 1)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact Fin.ext (by omega)
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨i.val + 1 + k, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    simp_rw [h1]
    clear h1 hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Function.comp_def, Fin.val_succ]
      have heq : (fun x : Fin k => k - (x.val + 1)) = (fun x : Fin k => k - 1 - x.val) := by
        ext x; omega
      rw [heq, ih]
      have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => rfl
        | succ r => simp only [Nat.add_sub_cancel]; ring
      have hdiv : (k * (k - 1) + 2 * k) / 2 = k * (k - 1) / 2 + k :=
        Nat.add_mul_div_left _ _ (by decide)
      rw [hmul, hdiv]
      omega
  rw [hsum]; ring

/-- Parents of `ℳ_q^{(5)}` on `q + 4` vertices (`q ≥ 4`). -/
def mq5Parents (q : ℕ) (hq : 4 ≤ q) (i : Fin (q + 4)) : Finset (Fin (q + 4)) :=
  if h3 : i.val = 3 then {⟨0, by omega⟩, ⟨2, by omega⟩}
  else if h4 : i.val = 4 then {⟨1, by omega⟩, ⟨2, by omega⟩}
  else if h5 : i.val = 5 then {⟨0, by omega⟩, ⟨4, by omega⟩}
  else if h6 : i.val = 6 then {⟨1, by omega⟩, ⟨3, by omega⟩}
  else if h7 : i.val = 7 then {⟨2, by omega⟩, ⟨5, by omega⟩}
  else if h8 : 8 ≤ i.val then {⟨2, by omega⟩, ⟨i.val - 1, by omega⟩}
  else ∅

/-- The subtree DAG `ℳ_q^{(5)}` for any integer `q ≥ 4` (`m = q - 3 ≥ 1`). -/
abbrev dagMq5 (q : ℕ) (hq : 4 ≤ q) : SubtreeDAG (q * (q + 1) / 2 - 2) 3 where
  n := q + 4
  hn := by omega
  parents := mq5Parents q hq
  parents_lt := by
    intro i p hp
    unfold mq5Parents at hp
    split_ifs at hp <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hp
    all_goals rcases hp with rfl | rfl <;> exact Fin.lt_def.mpr (by dsimp only; omega)
  parents_source := by
    intro i hi
    unfold mq5Parents
    split_ifs <;> try omega
    rfl
  parents_nonempty := by
    intro i hi
    unfold mq5Parents
    split_ifs <;> first | exact Finset.insert_nonempty _ _ | omega
  sinks := fun j k =>
    let L := mq5SinkList (q - 3) (by omega)
    have hlen : L.length = q * (q + 1) / 2 - 2 := by
      rw [mq5SinkList_length (q - 3) (by omega)]
      have hqeq : q * (q + 1) = (q - 3) * (q - 4) + 8 * (q - 3) + 12 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq
        have h1 : d + 4 - 3 = d + 1 := by omega
        have h2 : d + 4 - 4 = d := by omega
        rw [h1, h2]; ring
      have hdiv : q * (q + 1) / 2 = (q - 3) * (q - 4) / 2 + 4 * (q - 3) + 6 := by
        rw [hqeq]
        have : (q - 3) * (q - 4) + 8 * (q - 3) + 12 = (q - 3) * (q - 4) + 2 * (4 * (q - 3) + 6) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        omega
      have hsub : q - 3 - 1 = q - 4 := by omega
      rw [hsub]
      omega
    let x := (L[j.val]'(by omega)) k
    ⟨x.val, by omega⟩

/-- Chain path `[1, 4, 5, 7, ..., 7 + i]` in `dagMq5 q hq` for `i < q - 3`. -/
def mq5ChainPath (q : ℕ) (hq : 4 ≤ q) : ∀ (i : ℕ), i < q - 3 → List (Fin (q + 4))
  | 0, hi => [⟨1, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩]
  | i + 1, hi => mq5ChainPath q hq i (by omega) ++ [⟨7 + (i + 1), by omega⟩]

lemma mq5_mem_parents (q : ℕ) (hq : 4 ≤ q) (u v : Fin (q + 4)) :
    u ∈ (dagMq5 q hq).parents v ↔
      (v.val = 3 ∧ (u.val = 0 ∨ u.val = 2)) ∨
      (v.val = 4 ∧ (u.val = 1 ∨ u.val = 2)) ∨
      (v.val = 5 ∧ (u.val = 0 ∨ u.val = 4)) ∨
      (v.val = 6 ∧ (u.val = 1 ∨ u.val = 3)) ∨
      (v.val = 7 ∧ (u.val = 2 ∨ u.val = 5)) ∨
      (8 ≤ v.val ∧ (u.val = 2 ∨ u.val = v.val - 1)) := by
  change u ∈ mq5Parents q hq v ↔ _
  unfold mq5Parents
  split_ifs with h3 h4 h5 h6 h7 h8 <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, Fin.ext_iff]
  · constructor
    · intro h; exact Or.inl ⟨h3, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | exact h | omega
  · constructor
    · intro h; exact Or.inr (Or.inl ⟨h4, h⟩)
    · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | exact h | omega
  · constructor
    · intro h; exact Or.inr (Or.inr (Or.inl ⟨h5, h⟩))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | exact h | omega
  · constructor
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, h⟩)))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | exact h | omega
  · constructor
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, h⟩))))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> first | exact h | omega
  · constructor
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h8, h⟩))))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> first | exact h | omega
  · constructor
    · intro h; exact False.elim h
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega

lemma mq5ChainPath_valid (q : ℕ) (hq : 4 ≤ q) (i : ℕ) (hi : i < q - 3) :
    VertexPathFromS (dagMq5 q hq) (⟨7 + i, by omega⟩ : Fin (q + 4)) (mq5ChainPath q hq i hi) := by
  induction i with
  | zero =>
    have h14 : (⟨1, by omega⟩ : Fin (q + 4)) ∈ (dagMq5 q hq).parents (⟨4, by omega⟩ : Fin (q + 4)) :=
      (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have h45 : (⟨4, by omega⟩ : Fin (q + 4)) ∈ (dagMq5 q hq).parents (⟨5, by omega⟩ : Fin (q + 4)) :=
      (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
    have h57 : (⟨5, by omega⟩ : Fin (q + 4)) ∈ (dagMq5 q hq).parents (⟨7, by omega⟩ : Fin (q + 4)) :=
      (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))))
    exact .step (.step (.step (.source (⟨1, by omega⟩ : Fin (q + 4)) (by simp)) h14) h45) h57
  | succ k ih =>
    have hstep : (⟨7 + k, by omega⟩ : Fin (q + 4)) ∈ (dagMq5 q hq).parents (⟨7 + (k + 1), by omega⟩ : Fin (q + 4)) :=
      (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩)))))
    exact .step (ih (by omega)) hstep

lemma mq5ChainPath_mem (q : ℕ) (hq : 4 ≤ q) (i : ℕ) (hi : i < q - 3) (x : Fin (q + 4))
    (hx : x ∈ mq5ChainPath q hq i hi) :
    x.val = 1 ∨ x.val = 4 ∨ x.val = 5 ∨ (7 ≤ x.val ∧ x.val ≤ 7 + i) := by
  induction i with
  | zero =>
    simp only [mq5ChainPath, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  | succ k ih =>
    simp only [mq5ChainPath, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rcases ih (by omega) hx with h | h | h | ⟨h1, h2⟩ <;> omega
    · dsimp only; omega

lemma dagMq5_disjoint (q : ℕ) (hq : 4 ≤ q) (j : Fin (q * (q + 1) / 2 - 2)) :
    HasVertexDisjointPaths (dagMq5 q hq) ((dagMq5 q hq).sinkSet j) 3 := by
  set m := q - 3 with hm_def
  have hm : 1 ≤ m := by omega
  set L := mq5SinkList m hm
  have hlen : L.length = q * (q + 1) / 2 - 2 := by
    rw [mq5SinkList_length m hm]
    have hqeq : q * (q + 1) = (q - 3) * (q - 4) + 2 * (4 * (q - 3) + 6) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq
      have h1 : d + 4 - 3 = d + 1 := by omega
      have h2 : d + 4 - 4 = d := by omega
      rw [h1, h2]; ring
    have hdiv : q * (q + 1) / 2 = (q - 3) * (q - 4) / 2 + 4 * (q - 3) + 6 := by
      rw [hqeq, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega
    have hsub : m - 1 = q - 4 := by omega
    rw [hsub, hm_def]; omega
  -- Extract the triple t = L[j] and case-split on membership in mq5SinkList
  let t : Fin 3 → Fin (7 + m) := L[j.val]'(by omega)
  have ht_mem : t ∈ mq5SinkList m hm := List.getElem_mem _
  have hmem_sink : ∀ k : Fin 3, (⟨(t k).val, by omega⟩ : Fin (q + 4)) ∈ (dagMq5 q hq).sinkSet j := by
    intro k
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  let u0 : Fin (q + 4) := ⟨0, by omega⟩
  let u1 : Fin (q + 4) := ⟨1, by omega⟩
  let u2 : Fin (q + 4) := ⟨2, by omega⟩
  let u3 : Fin (q + 4) := ⟨3, by omega⟩
  let u4 : Fin (q + 4) := ⟨4, by omega⟩
  let u5 : Fin (q + 4) := ⟨5, by omega⟩
  let u6 : Fin (q + 4) := ⟨6, by omega⟩
  let uw : Fin m → Fin (q + 4) := fun i => ⟨7 + i.val, by omega⟩
  -- Helper edge facts
  have e03 : u0 ∈ (dagMq5 q hq).parents u3 :=
    (mq5_mem_parents q hq _ _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have e23 : u2 ∈ (dagMq5 q hq).parents u3 :=
    (mq5_mem_parents q hq _ _).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have e14 : u1 ∈ (dagMq5 q hq).parents u4 :=
    (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have e24 : u2 ∈ (dagMq5 q hq).parents u4 :=
    (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have e05 : u0 ∈ (dagMq5 q hq).parents u5 :=
    (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
  have e16 : u1 ∈ (dagMq5 q hq).parents u6 :=
    (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
  have e36 : u3 ∈ (dagMq5 q hq).parents u6 :=
    (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
  have e2w : ∀ i : Fin m, u2 ∈ (dagMq5 q hq).parents (uw i) := by
    intro i
    by_cases hi0 : i.val = 0
    · exact (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by change 7 + i.val = 7; omega, Or.inl rfl⟩)))))
    · exact (mq5_mem_parents q hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by change 8 ≤ 7 + i.val; omega, Or.inl rfl⟩)))))
  have s0 : VertexPathFromS (dagMq5 q hq) u0 [u0] := VertexPathFromS.source (Γ := dagMq5 q hq) u0 (by simp [u0])
  have s1 : VertexPathFromS (dagMq5 q hq) u1 [u1] := VertexPathFromS.source (Γ := dagMq5 q hq) u1 (by simp [u1])
  have s2 : VertexPathFromS (dagMq5 q hq) u2 [u2] := VertexPathFromS.source (Γ := dagMq5 q hq) u2 (by simp [u2])
  -- Unfold ht_mem into the 9 explicit cases
  unfold mq5SinkList at ht_mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht_mem
  rcases ht_mem with ((ht | ht | ht | ht) | ⟨i, ht | ht | ht | ht⟩) | ⟨i, j', hij', ht⟩
  · -- (4, 5, 6): (1→4), (0→5), (2→3→6)
    refine ⟨![u4, u5, u6], ![ [u1, u4], [u0, u5], [u2, u3, u6] ], ?_,
      path_vec3 (.step s1 e14) (.step s0 e05) (.step (.step s2 e23) e36),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u4] using hmem_sink 0
      · simpa [ht, u5] using hmem_sink 1
      · simpa [ht, u6] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1, u4, u5] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, u3, u4, u6] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, u3, u5, u6] at h1 h2; omega
  · -- (3, 5, 6): (2→3), (0→5), (1→6)
    refine ⟨![u3, u5, u6], ![ [u2, u3], [u0, u5], [u1, u6] ], ?_,
      path_vec3 (.step s2 e23) (.step s0 e05) (.step s1 e16),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u3] using hmem_sink 0
      · simpa [ht, u5] using hmem_sink 1
      · simpa [ht, u6] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, u3, u5] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, u3, u6] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1, u5, u6] at h1 h2; omega
  · -- (1, 4, 6): (1), (2→4), (0→3→6)
    refine ⟨![u1, u4, u6], ![ [u1], [u2, u4], [u0, u3, u6] ], ?_,
      path_vec3 s1 (.step s2 e24) (.step (.step s0 e03) e36),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u1] using hmem_sink 0
      · simpa [ht, u4] using hmem_sink 1
      · simpa [ht, u6] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, u4] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1, u3, u6] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, u3, u4, u6] at h1 h2; omega
  · -- (0, 3, w_{m-1}): (0), (2→3), chainPath(m-1)
    let uwm : Fin (q + 4) := ⟨7 + (m - 1), by omega⟩
    refine ⟨![u0, u3, uwm], ![ [u0], [u2, u3], mq5ChainPath q hq (m - 1) (by omega) ], ?_,
      path_vec3 s0 (.step s2 e23) (mq5ChainPath_valid q hq (m - 1) (by omega)),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u0] using hmem_sink 0
      · simpa [ht, u3] using hmem_sink 1
      · have h2 := hmem_sink 2
        simp only [ht, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        convert h2 using 1; ext; simp [uwm]; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, u3] at h1 h2; omega
    · intro x h1 h2
      have hx0 : x.val = 0 := congr_arg Fin.val (List.mem_singleton.mp h1)
      have hch := mq5ChainPath_mem q hq (m - 1) (by omega) x h2; omega
    · intro x h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u2, u3] at h1
      have hch := mq5ChainPath_mem q hq (m - 1) (by omega) x h2; omega
  · -- (0, 1, w_i): (0), (1), (2→w_i)
    refine ⟨![u0, u1, uw i], ![ [u0], [u1], [u2, uw i] ], ?_,
      path_vec3 s0 s1 (.step s2 (e2w i)),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u0] using hmem_sink 0
      · simpa [ht, u1] using hmem_sink 1
      · simpa [ht, uw] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, uw] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, uw] at h1 h2; omega
  · -- (5, 6, w_i): (0→5), (1→6), (2→w_i)
    refine ⟨![u5, u6, uw i], ![ [u0, u5], [u1, u6], [u2, uw i] ], ?_,
      path_vec3 (.step s0 e05) (.step s1 e16) (.step s2 (e2w i)),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u5] using hmem_sink 0
      · simpa [ht, u6] using hmem_sink 1
      · simpa [ht, uw] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1, u5, u6] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, u5, uw] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, u6, uw] at h1 h2; omega
  · -- (1, 6, w_i): (1), (0→3→6), (2→w_i)
    refine ⟨![u1, u6, uw i], ![ [u1], [u0, u3, u6], [u2, uw i] ], ?_,
      path_vec3 s1 (.step (.step s0 e03) e36) (.step s2 (e2w i)),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u1] using hmem_sink 0
      · simpa [ht, u6] using hmem_sink 1
      · simpa [ht, uw] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1, u3, u6] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, uw] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, u3, u6, uw] at h1 h2; omega
  · -- (0, 6, w_i): (0), (1→6), (2→w_i)
    refine ⟨![u0, u6, uw i], ![ [u0], [u1, u6], [u2, uw i] ], ?_,
      path_vec3 s0 (.step s1 e16) (.step s2 (e2w i)),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u0] using hmem_sink 0
      · simpa [ht, u6] using hmem_sink 1
      · simpa [ht, uw] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1, u6] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, uw] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, u6, uw] at h1 h2; omega
  · -- (0, w_i, w_{j'}) with i < j': (0), chainPath(i), (2→w_{j'})
    refine ⟨![u0, uw i, uw j'], ![ [u0], mq5ChainPath q hq i.val (by omega), [u2, uw j'] ], ?_,
      path_vec3 s0 (mq5ChainPath_valid q hq i.val (by omega)) (.step s2 (e2w j')),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [← ht, u0] using hmem_sink 0
      · simpa [← ht, uw] using hmem_sink 1
      · simpa [← ht, uw] using hmem_sink 2
    · intro x h1 h2
      have hx0 : x.val = 0 := congr_arg Fin.val (List.mem_singleton.mp h1)
      have hch := mq5ChainPath_mem q hq i.val (by omega) x h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, uw] at h1 h2; omega
    · intro x h1 h2
      have hch := mq5ChainPath_mem q hq i.val (by omega) x h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u2, uw] at h2; omega

theorem dagMq5_solvable_iff (q : ℕ) (hq : 4 ≤ q) (F : Type*) [Field F] [Fintype F] :
    Nonempty (NormalizedSubtreeAssignment (dagMq5 q hq) F) ↔ q + 1 ≤ Fintype.card F := by
  classical
  set m := q - 3 with hm_def
  have hm : 1 ≤ m := by omega
  have hlen : (mq5SinkList m hm).length = q * (q + 1) / 2 - 2 := by
    rw [mq5SinkList_length m hm]
    have hqeq : q * (q + 1) = (q - 3) * (q - 4) + 2 * (4 * (q - 3) + 6) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq
      have h1 : d + 4 - 3 = d + 1 := by omega
      have h2 : d + 4 - 4 = d := by omega
      rw [h1, h2]; ring
    have hdiv : q * (q + 1) / 2 = (q - 3) * (q - 4) / 2 + 4 * (q - 3) + 6 := by
      rw [hqeq, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega
    have hsub : m - 1 = q - 4 := by omega
    rw [hsub, hm_def]; omega
  -- Helper: any triple t ∈ mq5SinkList m hm appears as a sink of dagMq5 q hq
  have hsink_of_mem : ∀ (A : NormalizedSubtreeAssignment (dagMq5 q hq) F)
      (t : Fin 3 → Fin (7 + m)), t ∈ mq5SinkList m hm →
      Matrix.det (Matrix.of ![A.vec (⟨(t 0).val, by omega⟩ : Fin (q + 4)),
        A.vec (⟨(t 1).val, by omega⟩ : Fin (q + 4)),
        A.vec (⟨(t 2).val, by omega⟩ : Fin (q + 4))]) ≠ 0 := by
    intro A t ht
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ht
    let j : Fin (q * (q + 1) / 2 - 2) := ⟨idx, by omega⟩
    have hd := sink_det_ne_zero A j
    have heq : ∀ k : Fin 3, (dagMq5 q hq).sinks j k = (⟨(t k).val, by omega⟩ : Fin (q + 4)) := by
      intro k
      ext
      change (((mq5SinkList (q - 3) (by omega))[idx]'(by omega)) k).val = (t k).val
      have hidx_eq' : (mq5SinkList (q - 3) (by omega))[idx]'(by omega) = t := hidx_eq
      rw [hidx_eq']
    rw [heq 0, heq 1, heq 2] at hd
    exact hd
  constructor
  · rintro ⟨A⟩
    let v0 : Fin (q + 4) := ⟨0, by omega⟩
    let v1 : Fin (q + 4) := ⟨1, by omega⟩
    let v2 : Fin (q + 4) := ⟨2, by omega⟩
    let v3 : Fin (q + 4) := ⟨3, by omega⟩
    let v4 : Fin (q + 4) := ⟨4, by omega⟩
    let v5 : Fin (q + 4) := ⟨5, by omega⟩
    let v6 : Fin (q + 4) := ⟨6, by omega⟩
    let wi : Fin m → Fin (q + 4) := fun i => ⟨7 + i.val, by omega⟩
    have hv0 : A.vec v0 = ![1, 0, 0] := by simpa [v0, fin3_std0] using A.source_std 0
    have hv1 : A.vec v1 = ![0, 1, 0] := by simpa [v1, fin3_std1] using A.source_std 1
    have hv2 : A.vec v2 = ![0, 0, 1] := by simpa [v2, fin3_std2] using A.source_std 2
    have hpar_eq : ∀ (v u1 u2 : Fin (q + 4)),
        (dagMq5 q hq).parents v = {u1, u2} →
        (h_le : 3 ≤ v.val) →
        ∃ a b : F, A.vec v = a • A.vec u1 + b • A.vec u2 := by
      intro v u1 u2 hpeq hv3
      have hsp := A.localSpan v hv3
      rw [hpeq, span_image_pair] at hsp
      exact mem_span_pair hsp
    have hp3 : (dagMq5 q hq).parents v3 = {v0, v2} := by
      ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp only [v3, v0, v2]; omega
    have hp4 : (dagMq5 q hq).parents v4 = {v1, v2} := by
      ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp only [v4, v1, v2]; omega
    have hp5 : (dagMq5 q hq).parents v5 = {v0, v4} := by
      ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp only [v5, v0, v4]; omega
    have hp6 : (dagMq5 q hq).parents v6 = {v1, v3} := by
      ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp only [v6, v1, v3]; omega
    rcases hpar_eq v3 v0 v2 hp3 (by simp [v3]) with ⟨a3, c3, hv3⟩
    rcases hpar_eq v4 v1 v2 hp4 (by simp [v4]) with ⟨b4, c4, hv4⟩
    rcases hpar_eq v5 v0 v4 hp5 (by simp [v5]) with ⟨α5, β5, hv5⟩
    rcases hpar_eq v6 v1 v3 hp6 (by simp [v6]) with ⟨α6, β6, hv6⟩
    -- Induction along the chain: ∀ i < m, ∃ γ δ, A.vec (7 + i) = γ • A.vec v5 + δ • A.vec v2
    have hstep0 : ∃ δ0 γ0 : F, A.vec (wi ⟨0, hm⟩) = δ0 • A.vec v2 + γ0 • A.vec v5 := by
      apply hpar_eq (wi ⟨0, hm⟩) v2 v5 _ (by simp [wi])
      ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp only [wi, v2, v5]; omega
    have hstep_succ : ∀ (i : ℕ) (hi : i + 1 < m),
        ∃ a b : F, A.vec (wi ⟨i + 1, hi⟩) = a • A.vec v2 + b • A.vec (wi ⟨i, by omega⟩) := by
      intro i hi
      apply hpar_eq (wi ⟨i + 1, hi⟩) v2 (wi ⟨i, by omega⟩) _ (by dsimp only [wi]; omega)
      ext u; rw [mq5_mem_parents]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp only [wi, v2]; omega
    -- Build sequences γ, δ : Fin m → F with A.vec (wi i) = γ i • A.vec v5 + δ i • A.vec v2
    -- and ∀ i, i + 1 < m → ∃ b, γ (i+1) = b * γ i
    have hchain : ∃ (γ δ : Fin m → F),
        (∀ i : Fin m, A.vec (wi i) = γ i • A.vec v5 + δ i • A.vec v2) ∧
        (∀ i : ℕ, ∀ hi : i + 1 < m, ∃ b : F, γ ⟨i + 1, hi⟩ = b * γ ⟨i, by omega⟩) := by
      choose δ0 γ0 h0 using hstep0
      choose a_step b_step hsucc using hstep_succ
      let recBuild : ℕ → F × F := fun i =>
        Nat.rec (γ0, δ0)
          (fun k prev => if hk : k + 1 < m then (b_step k hk * prev.1, a_step k hk + b_step k hk * prev.2) else prev) i
      refine ⟨fun i => (recBuild i.val).1, fun i => (recBuild i.val).2, ?_, ?_⟩
      · intro ⟨i, hi⟩
        induction i with
        | zero =>
          change A.vec (wi ⟨0, hi⟩) = γ0 • A.vec v5 + δ0 • A.vec v2
          rw [h0, add_comm]
        | succ k ih =>
          have hrec : recBuild (k + 1) = (b_step k hi * (recBuild k).1, a_step k hi + b_step k hi * (recBuild k).2) := by
            simp only [recBuild, dif_pos hi]
          change A.vec (wi ⟨k + 1, hi⟩) = (recBuild (k + 1)).1 • A.vec v5 + (recBuild (k + 1)).2 • A.vec v2
          rw [hrec]
          dsimp only
          rw [hsucc k hi, ih (by omega)]
          ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · intro i hi
        refine ⟨b_step i hi, ?_⟩
        simp only [recBuild, dif_pos hi]
    rcases hchain with ⟨γ, δ, hwi, hγ_step⟩
    -- Extract determinants of the setup sinks (4,5,6), (3,5,6), (1,4,6), (0,3,w_{m-1})
    have d_456 : Matrix.det (Matrix.of ![A.vec v4, A.vec v5, A.vec v6]) ≠ 0 :=
      hsink_of_mem A ![⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (by simp [mq5SinkList])
    have d_356 : Matrix.det (Matrix.of ![A.vec v3, A.vec v5, A.vec v6]) ≠ 0 :=
      hsink_of_mem A ![⟨3, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (by simp [mq5SinkList])
    have d_146 : Matrix.det (Matrix.of ![A.vec v1, A.vec v4, A.vec v6]) ≠ 0 :=
      hsink_of_mem A ![⟨1, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (by simp [mq5SinkList])
    have d_03wm : Matrix.det (Matrix.of ![A.vec v0, A.vec v3, A.vec (⟨6 + m, by omega⟩ : Fin (q + 4))]) ≠ 0 :=
      hsink_of_mem A ![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨6 + m, by omega⟩] (by simp [mq5SinkList])
    have hwm_eq : (⟨6 + m, by omega⟩ : Fin (q + 4)) = wi ⟨m - 1, by omega⟩ := by
      ext; simp [wi]; omega
    rw [hwm_eq] at d_03wm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, det3_eq, hwi, hv6, hv5, hv4, hv3, hv0, hv1, hv2,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at d_456 d_356 d_146 d_03wm
    have hd146 : β6 * a3 * c4 ≠ 0 := by convert d_146 using 1; ring
    have hd03wm : -(γ ⟨m - 1, by omega⟩ * c3 * β5 * b4) ≠ 0 := by convert d_03wm using 1; ring
    have ha3 : a3 ≠ 0 := fun h => hd146 (by simp [h])
    have hc3 : c3 ≠ 0 := fun h => hd03wm (by simp [h])
    have hb4 : b4 ≠ 0 := fun h => hd03wm (by simp [h])
    have hc4 : c4 ≠ 0 := fun h => hd146 (by simp [h])
    have hβ5 : β5 ≠ 0 := fun h => hd03wm (by simp [h])
    have hβ6 : β6 ≠ 0 := fun h => hd146 (by simp [h])
    have hγm : γ ⟨m - 1, by omega⟩ ≠ 0 := fun h => hd03wm (by simp [h])
    -- Hence γ i ≠ 0 for all i : Fin m!
    have hγ_ne : ∀ i : Fin m, γ i ≠ 0 := by
      intro ⟨i, hi⟩ hzero
      have hprop : ∀ k : ℕ, ∀ hk : i + k < m, γ ⟨i + k, hk⟩ = 0 := by
        intro k
        induction k with
        | zero => intro hk; exact hzero
        | succ k ih =>
          intro hk
          rcases hγ_step (i + k) hk with ⟨b, hb⟩
          have hidx : (⟨i + (k + 1), hk⟩ : Fin m) = ⟨i + k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx, hb, ih (by omega), mul_zero]
      have := hprop (m - 1 - i) (by omega)
      have heq : (⟨i + (m - 1 - i), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_sub_one_of_lt hi))
      rw [heq] at this
      exact hγm this
    -- Define normalized x, y, and z i
    let x : F := α5 * c3 / (β5 * c4 * a3)
    let y : F := α6 * c4 / (β6 * c3 * b4)
    let z : Fin m → F := fun i => (γ i * β5 * c4 + δ i) / (γ i * β5 * c4)
    have hden5 : β5 * c4 * a3 ≠ 0 := mul_ne_zero (mul_ne_zero hβ5 hc4) ha3
    have hden6 : β6 * c3 * b4 ≠ 0 := mul_ne_zero (mul_ne_zero hβ6 hc3) hb4
    have hden_i : ∀ i : Fin m, γ i * β5 * c4 ≠ 0 :=
      fun i => mul_ne_zero (mul_ne_zero (hγ_ne i) hβ5) hc4
    have hx0 : x ≠ 0 := by
      intro h
      have hα5 : α5 = 0 := ((mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hden5)).resolve_right hc3)
      exact d_456 (by rw [hα5]; ring)
    have hy0 : y ≠ 0 := by
      intro h
      have hα6 : α6 = 0 := ((mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hden6)).resolve_right hc4)
      exact d_356 (by rw [hα6]; ring)
    have hx1 : x ≠ 1 := by
      intro h
      have heq : α5 * c3 = β5 * c4 * a3 := (div_eq_one_iff_eq hden5).mp h
      exact d_356 (by linear_combination α6 * heq)
    have hy1 : y ≠ 1 := by
      intro h
      have heq : α6 * c4 = β6 * c3 * b4 := (div_eq_one_iff_eq hden6).mp h
      exact d_456 (by linear_combination α5 * heq)
    -- Chain sinks for each i : Fin m
    have hz_props : ∀ i : Fin m, z i ≠ 0 ∧ z i ≠ 1 ∧ z i ≠ x ∧ z i ≠ y⁻¹ ∧ x * y ≠ 1 := by
      intro i
      have d01 : Matrix.det (Matrix.of ![A.vec v0, A.vec v1, A.vec (wi i)]) ≠ 0 :=
        hsink_of_mem A ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨7 + i.val, by omega⟩] (by
          unfold mq5SinkList; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_cons, List.not_mem_nil, or_false]
          left; right; exact ⟨i, Or.inl rfl⟩)
      have d56 : Matrix.det (Matrix.of ![A.vec v5, A.vec v6, A.vec (wi i)]) ≠ 0 :=
        hsink_of_mem A ![⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7 + i.val, by omega⟩] (by
          unfold mq5SinkList; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_cons, List.not_mem_nil, or_false]
          left; right; exact ⟨i, Or.inr (Or.inl rfl)⟩)
      have d16 : Matrix.det (Matrix.of ![A.vec v1, A.vec v6, A.vec (wi i)]) ≠ 0 :=
        hsink_of_mem A ![⟨1, by omega⟩, ⟨6, by omega⟩, ⟨7 + i.val, by omega⟩] (by
          unfold mq5SinkList; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_cons, List.not_mem_nil, or_false]
          left; right; exact ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
      have d06 : Matrix.det (Matrix.of ![A.vec v0, A.vec v6, A.vec (wi i)]) ≠ 0 :=
        hsink_of_mem A ![⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7 + i.val, by omega⟩] (by
          unfold mq5SinkList; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_cons, List.not_mem_nil, or_false]
          left; right; exact ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, det3_eq, hwi, hv6, hv5, hv4, hv3, hv0, hv1, hv2,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at d01 d56 d16 d06
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have hnum : γ i * β5 * c4 + δ i = 0 := (div_eq_zero_iff.mp h).resolve_right (hden_i i)
        exact d01 (by linear_combination hnum)
      · intro h
        have heq : γ i * β5 * c4 + δ i = γ i * β5 * c4 := (div_eq_one_iff_eq (hden_i i)).mp h
        have hδ : δ i = 0 := by linear_combination heq
        exact d56 (by rw [hδ]; ring)
      · intro h
        have hsub : z i - x = 0 := sub_eq_zero.mpr h
        have hfrac : z i - x = (γ i * β5 * c4 * a3 + δ i * a3 - γ i * α5 * c3) /
            (γ i * β5 * c4 * a3) := by
          have hgi := hγ_ne i; dsimp only [z, x]; field_simp
        rw [hfrac] at hsub
        have hnum := (div_eq_zero_iff.mp hsub).resolve_right (mul_ne_zero (hden_i i) ha3)
        exact d16 (by linear_combination -β6 * hnum)
      · intro h
        have hsub : y * z i - 1 = 0 := sub_eq_zero.mpr (by rw [h, mul_inv_cancel₀ hy0])
        have hfrac : y * z i - 1 = (α6 * (γ i * β5 * c4 + δ i) - β6 * c3 * b4 * γ i * β5) /
            (β6 * c3 * b4 * γ i * β5) := by
          have hgi := hγ_ne i; dsimp only [y, z]; field_simp
        rw [hfrac] at hsub
        have hnum := (div_eq_zero_iff.mp hsub).resolve_right (mul_ne_zero (mul_ne_zero hden6 (hγ_ne i)) hβ5)
        exact d06 (by linear_combination hnum)
      · intro h
        have hprod : x * y = (α5 * α6) / (β5 * β6 * a3 * b4) := by dsimp only [x, y]; field_simp
        rw [hprod] at h
        have heq := (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ5 hβ6) ha3) hb4)).mp h
        exact d56 (by linear_combination (δ i) * heq)
    have hxy1 : x * y ≠ 1 := (hz_props ⟨0, hm⟩).2.2.2.2
    -- Pairwise sinks (0, w_i, w_j) force z injective!
    have hz_inj : Function.Injective z := by
      intro i j' hij
      by_contra hne
      have hlt_or : i.val < j'.val ∨ j'.val < i.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      have hdet_ne : ∀ a b : Fin m, a.val < b.val → z a ≠ z b := by
        intro a b hab hz_eq
        have dab : Matrix.det (Matrix.of ![A.vec v0, A.vec (wi a), A.vec (wi b)]) ≠ 0 :=
          hsink_of_mem A ![⟨0, by omega⟩, ⟨7 + a.val, by omega⟩, ⟨7 + b.val, by omega⟩] (by
            unfold mq5SinkList
            simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
              List.mem_filter, decide_eq_true_eq]
            right
            exact ⟨a, b, hab, rfl⟩)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, det3_eq, hwi, hv5, hv4, hv0, hv1, hv2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at dab
        have hsub : z b - z a = 0 := sub_eq_zero.mpr hz_eq.symm
        have hfrac : z b - z a = (γ a * δ b - γ b * δ a) / (γ a * γ b * β5 * c4) := by
          have hga := hγ_ne a; have hgb := hγ_ne b
          dsimp only [z]; field_simp; ring
        rw [hfrac] at hsub
        have hnum := (div_eq_zero_iff.mp hsub).resolve_right
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (hγ_ne a) (hγ_ne b)) hβ5) hc4)
        exact dab (by linear_combination β5 * b4 * hnum)
      rcases hlt_or with h | h
      · exact hdet_ne i j' h hij
      · exact hdet_ne j' i h hij.symm
    -- Disjoint sets {0, 1, x, y⁻¹} (size 4) and univ.image z (size m) give 4 + m = q + 1 ≤ |F|
    let S4 : Finset F := {0, 1, x, y⁻¹}
    have hS4 : S4.card = 4 := by
      have hyinv0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
      have hyinv1 : y⁻¹ ≠ 1 := fun h => hy1 (inv_eq_one.mp h)
      have hyinvx : y⁻¹ ≠ x := fun h => hxy1 (by rw [← h, inv_mul_cancel₀ hy0])
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyinvx.symm]
      · simp [hx1.symm, hyinv1.symm]
      · simp [zero_ne_one, hx0.symm, hyinv0.symm]
    have hdisj : Disjoint S4 (Finset.univ.image z) := by
      rw [Finset.disjoint_left]
      intro a haS haZ
      rcases Finset.mem_image.mp haZ with ⟨i, _, rfl⟩
      have hp := hz_props i
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at haS
      rcases haS with h | h | h | h
      · exact hp.1 h
      · exact hp.2.1 h
      · exact hp.2.2.1 h
      · exact hp.2.2.2.1 h
    have hunion_card : (S4 ∪ Finset.univ.image z).card = 4 + m := by
      rw [Finset.card_union_of_disjoint hdisj, hS4, Finset.card_image_of_injective _ hz_inj,
        Finset.card_fin]
    have hle := Finset.card_le_univ (S4 ∪ Finset.univ.image z)
    rw [hunion_card] at hle
    omega
  · intro hcard
    -- Pick x ∈ F \ {0, 1}, y ∈ F \ {0, 1, x⁻¹}, and m distinct elements z : Fin m → F \ {0, 1, x, y⁻¹}
    have hex_x : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
      by_contra hno; push Not at hno
      have hle : Fintype.card F ≤ ({0, 1} : Finset F).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card fun a _ => ?_
        by_cases h : a = 0
        · simp [h]
        · simp [hno a h]
      have : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      omega
    rcases hex_x with ⟨x, hx0, hx1⟩
    have hex_y : ∃ y : F, y ≠ 0 ∧ y ≠ 1 ∧ y ≠ x⁻¹ := by
      by_contra hno; push Not at hno
      have hle : Fintype.card F ≤ ({0, 1, x⁻¹} : Finset F).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card fun a _ => ?_
        by_cases h1 : a = 0; · simp [h1]
        by_cases h2 : a = 1; · simp [h2]
        simp [hno a h1 h2]
      have h3 : ({0, 1, x⁻¹} : Finset F).card ≤ 3 := by
        calc ({0, 1, x⁻¹} : Finset F).card ≤ ({1, x⁻¹} : Finset F).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
      omega
    rcases hex_y with ⟨y, hy0, hy1, hyxinv⟩
    have hxy1 : x * y ≠ 1 := fun h => hyxinv (eq_inv_of_mul_eq_one_right h)
    let S4 : Finset F := {0, 1, x, y⁻¹}
    have hS4_le : S4.card ≤ 4 := by
      dsimp only [S4]
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
      exact Nat.succ_le_succ Finset.card_le_two
    have hrem : m ≤ (Finset.univ \ S4).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let eT : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    let z : Fin m → F := fun i => (eT i).1
    have hz_inj : Function.Injective z := fun i j h => eT.injective (Subtype.ext h)
    have hz_av : ∀ i : Fin m, z i ∉ S4 := fun i => (Finset.mem_sdiff.mp (hTsub (eT i).2)).2
    have hz_props : ∀ i : Fin m, z i ≠ 0 ∧ z i ≠ 1 ∧ z i ≠ x ∧ z i ≠ y⁻¹ := by
      intro i
      have h := hz_av i
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    let v : Fin (q + 4) → (Fin 3 → F) := fun i =>
      if i.val = 0 then ![1, 0, 0]
      else if i.val = 1 then ![0, 1, 0]
      else if i.val = 2 then ![0, 0, 1]
      else if i.val = 3 then ![1, 0, 1]
      else if i.val = 4 then ![0, 1, 1]
      else if i.val = 5 then ![x, 1, 1]
      else if i.val = 6 then ![1, y, 1]
      else if hi : i.val - 7 < m then ![x, 1, z ⟨i.val - 7, hi⟩]
      else ![1, 0, 0]
    refine ⟨⟨⟨v, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro i h0
      dsimp only [v] at h0
      split_ifs at h0
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 2)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 0)
      · exact one_ne_zero (congr_fun h0 1)
      · exact one_ne_zero (congr_fun h0 0)
    · intro i hi
      have hval_ne0 : i.val ≠ 0 := by omega
      have hval_ne1 : i.val ≠ 1 := by omega
      have hval_ne2 : i.val ≠ 2 := by omega
      have hv_eval : ∀ k : ℕ, (hk : k < q + 4) →
          (k = 0 → v ⟨k, hk⟩ = ![1, 0, 0]) ∧
          (k = 1 → v ⟨k, hk⟩ = ![0, 1, 0]) ∧
          (k = 2 → v ⟨k, hk⟩ = ![0, 0, 1]) ∧
          (k = 3 → v ⟨k, hk⟩ = ![1, 0, 1]) ∧
          (k = 4 → v ⟨k, hk⟩ = ![0, 1, 1]) ∧
          (k = 5 → v ⟨k, hk⟩ = ![x, 1, 1]) ∧
          (k = 6 → v ⟨k, hk⟩ = ![1, y, 1]) := fun k hk => by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        all_goals dsimp only [v]; subst h; simp
      by_cases h3 : i.val = 3
      · have hp : (dagMq5 q hq).parents i = {(⟨0, by omega⟩ : Fin (q + 4)), (⟨2, by omega⟩ : Fin (q + 4))} := by
          ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        have hvi : v i = ![1, 0, 1] := by dsimp only [v]; rw [if_neg hval_ne0, if_neg hval_ne1, if_neg hval_ne2, if_pos h3]
        rw [hvi, (hv_eval 0 (by omega)).1 rfl, (hv_eval 2 (by omega)).2.2.1 rfl]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp
      by_cases h4 : i.val = 4
      · have hp : (dagMq5 q hq).parents i = {(⟨1, by omega⟩ : Fin (q + 4)), (⟨2, by omega⟩ : Fin (q + 4))} := by
          ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        have hvi : v i = ![0, 1, 1] := by dsimp only [v]; rw [if_neg hval_ne0, if_neg hval_ne1, if_neg hval_ne2, if_neg h3, if_pos h4]
        rw [hvi, (hv_eval 1 (by omega)).2.1 rfl, (hv_eval 2 (by omega)).2.2.1 rfl]
        refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp
      by_cases h5 : i.val = 5
      · have hp : (dagMq5 q hq).parents i = {(⟨0, by omega⟩ : Fin (q + 4)), (⟨4, by omega⟩ : Fin (q + 4))} := by
          ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        have hvi : v i = ![x, 1, 1] := by dsimp only [v]; rw [if_neg hval_ne0, if_neg hval_ne1, if_neg hval_ne2, if_neg h3, if_neg h4, if_pos h5]
        rw [hvi, (hv_eval 0 (by omega)).1 rfl, (hv_eval 4 (by omega)).2.2.2.2.1 rfl]
        refine ⟨x, 1, ?_⟩; ext k; fin_cases k <;> simp
      by_cases h6 : i.val = 6
      · have hp : (dagMq5 q hq).parents i = {(⟨1, by omega⟩ : Fin (q + 4)), (⟨3, by omega⟩ : Fin (q + 4))} := by
          ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        have hvi : v i = ![1, y, 1] := by dsimp only [v]; rw [if_neg hval_ne0, if_neg hval_ne1, if_neg hval_ne2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
        rw [hvi, (hv_eval 1 (by omega)).2.1 rfl, (hv_eval 3 (by omega)).2.2.2.1 rfl]
        refine ⟨y, 1, ?_⟩; ext k; fin_cases k <;> simp
      by_cases h7 : i.val = 7
      · have hp : (dagMq5 q hq).parents i = {(⟨2, by omega⟩ : Fin (q + 4)), (⟨5, by omega⟩ : Fin (q + 4))} := by
          ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        have hvi : v i = ![x, 1, z ⟨0, hm⟩] := by
          dsimp only [v]
          have h0lt : i.val - 7 < m := by omega
          rw [if_neg hval_ne0, if_neg hval_ne1, if_neg hval_ne2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, dif_pos h0lt]
          congr 2; ext; simp [h7]
        rw [hvi, (hv_eval 2 (by omega)).2.2.1 rfl, (hv_eval 5 (by omega)).2.2.2.2.2.1 rfl]
        refine ⟨z ⟨0, hm⟩ - 1, 1, ?_⟩; ext k; fin_cases k <;> simp
      · have hi_lt_q : i.val < q + 4 := i.isLt
        have h8 : 8 ≤ i.val := by omega
        have hi_lt : i.val - 7 < m := by omega
        have hp : (dagMq5 q hq).parents i = {(⟨2, by omega⟩ : Fin (q + 4)), (⟨i.val - 1, by omega⟩ : Fin (q + 4))} := by
          ext u; rw [mq5_mem_parents]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hp, span_image_pair, Submodule.mem_span_pair]
        refine ⟨z ⟨i.val - 7, hi_lt⟩ - z ⟨i.val - 1 - 7, by omega⟩, 1, ?_⟩
        have hne_prev : ¬ (i.val - 1 = 0) ∧ ¬ (i.val - 1 = 1) ∧ ¬ (i.val - 1 = 2) ∧
            ¬ (i.val - 1 = 3) ∧ ¬ (i.val - 1 = 4) ∧ ¬ (i.val - 1 = 5) ∧ ¬ (i.val - 1 = 6) := by omega
        have hvi : v i = ![x, 1, z ⟨i.val - 7, hi_lt⟩] := by
          dsimp only [v]
          simp only [hval_ne0, hval_ne1, hval_ne2, h3, h4, h5, h6, ↓reduceIte, dif_pos hi_lt]
        have hvprev : v (⟨i.val - 1, by omega⟩ : Fin (q + 4)) = ![x, 1, z ⟨i.val - 1 - 7, by omega⟩] := by
          dsimp only [v]
          simp only [hne_prev.1, hne_prev.2.1, hne_prev.2.2.1, hne_prev.2.2.2.1,
            hne_prev.2.2.2.2.1, hne_prev.2.2.2.2.2.1, hne_prev.2.2.2.2.2.2, ↓reduceIte,
            dif_pos (by omega : i.val - 1 - 7 < m)]
        rw [hvi, hvprev, (hv_eval 2 (by omega)).2.2.1 rfl]
        ext k; fin_cases k <;> simp
    · intro j
      apply linearIndependent_of_det_ne_zero_fin3
      let t : Fin 3 → Fin (7 + m) := (mq5SinkList m hm)[j.val]'(by omega)
      have ht_mem : t ∈ mq5SinkList m hm := List.getElem_mem _
      have hsink_v : ∀ k : Fin 3, (dagMq5 q hq).sinks j k = (⟨(t k).val, by omega⟩ : Fin (q + 4)) := fun _ => rfl
      rw [hsink_v 0, hsink_v 1, hsink_v 2]
      have hv0 : v (⟨0, by omega⟩ : Fin (q + 4)) = ![1, 0, 0] := by simp [v]
      have hv1 : v (⟨1, by omega⟩ : Fin (q + 4)) = ![0, 1, 0] := by simp [v]
      have hv3 : v (⟨3, by omega⟩ : Fin (q + 4)) = ![1, 0, 1] := by simp [v]
      have hv4 : v (⟨4, by omega⟩ : Fin (q + 4)) = ![0, 1, 1] := by simp [v]
      have hv5 : v (⟨5, by omega⟩ : Fin (q + 4)) = ![x, 1, 1] := by simp [v]
      have hv6 : v (⟨6, by omega⟩ : Fin (q + 4)) = ![1, y, 1] := by simp [v]
      have hv_wi : ∀ i : Fin m, v (⟨7 + i.val, by omega⟩ : Fin (q + 4)) = ![x, 1, z i] := by
        intro i
        have hne : ¬ (7 + i.val = 0) ∧ ¬ (7 + i.val = 1) ∧ ¬ (7 + i.val = 2) ∧
            ¬ (7 + i.val = 3) ∧ ¬ (7 + i.val = 4) ∧ ¬ (7 + i.val = 5) ∧ ¬ (7 + i.val = 6) := by omega
        dsimp only [v]
        simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
          hne.2.2.2.2.2.2, ↓reduceIte, Nat.add_sub_cancel_left, dif_pos i.isLt]
      unfold mq5SinkList at ht_mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht_mem
      have hv_of : ∀ (a b : Fin (q + 4)) (w : Fin 3 → F), a.val = b.val → v b = w → v a = w :=
        fun a b w h hv => (Fin.ext h) ▸ hv
      rcases ht_mem with ((ht | ht | ht | ht) | ⟨i, ht | ht | ht | ht⟩) | ⟨i, j', hij', ht⟩
      · -- (4, 5, 6)
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv4) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv5) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv6) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert mul_ne_zero hx0 (sub_ne_zero.mpr hy1) using 1; ring)
      · -- (3, 5, 6)
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv3) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv5) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv6) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert mul_ne_zero hy0 (sub_ne_zero.mpr hx1) using 1; ring)
      · -- (1, 4, 6)
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv1) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv4) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv6) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert one_ne_zero (α := F) using 1; ring)
      · -- (0, 3, w_{m-1})
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv0) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv3)
          (hv_of _ _ _ (by dsimp only; rw [ht]; change 6 + m = 7 + (m - 1); omega) (hv_wi ⟨m - 1, by omega⟩)) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert neg_ne_zero.mpr (one_ne_zero (α := F)) using 1; ring)
      · -- (0, 1, w_i)
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv0) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv1) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) (hv_wi i)) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert (hz_props i).1 using 1; ring)
      · -- (5, 6, w_i)
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv5) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv6) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) (hv_wi i)) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert mul_ne_zero (sub_ne_zero.mpr (hz_props i).2.1) (sub_ne_zero.mpr hxy1) using 1; ring)
      · -- (1, 6, w_i)
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv1) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv6) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) (hv_wi i)) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          convert sub_ne_zero.mpr (hz_props i).2.2.1.symm using 1; ring)
      · -- (0, 6, w_i)
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv0) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) hv6) (hv_of _ _ _ (by dsimp only; rw [ht]; rfl) (hv_wi i)) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have : y * z i - 1 ≠ 0 := fun h => (hz_props i).2.2.2 (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h))
          convert this using 1; ring)
      · -- (0, w_i, w_{j'})
        exact det_of_eq (hv_of _ _ _ (by dsimp only; rw [← ht]; rfl) hv0) (hv_of _ _ _ (by dsimp only; rw [← ht]; rfl) (hv_wi i)) (hv_of _ _ _ (by dsimp only; rw [← ht]; rfl) (hv_wi j')) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hne : z j' ≠ z i := fun h => by have := hz_inj h; omega
          convert sub_ne_zero.mpr hne using 1; ring)
    · intro k
      fin_cases k <;> simp [v, fin3_std0, fin3_std1, fin3_std2]

end InfiniteFamily

/-! ### 6. Main Statement: Theorem 4 (`thm:sep`) -/

/-- Helper: if a subtree DAG `Γ` with `N` sinks and rate `3` satisfies the vertex-disjoint
paths condition at every sink and is solvable over `F` only when `M ≤ |F|`, then
`nextPrimePower M ≤ qMin N 3` (and in particular `M ≤ qMin N 3`). -/
lemma nextPrimePower_le_qMin_of_dag {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (Γ : SubtreeDAG N 3)
    (hdisj : ∀ j : Fin N, HasVertexDisjointPaths Γ (Γ.sinkSet j) 3)
    (hlb : ∀ (F : Type) [Field F] [Fintype F],
      Nonempty (NormalizedSubtreeAssignment Γ F) → M ≤ Fintype.card F) :
    nextPrimePower M ≤ qMin N 3 := by
  let 𝒩 := splitNetwork Γ hdisj
  have hiff := lemma1_part2 hN Γ hdisj
  have hbdd : BddAbove { q : ℕ | ∃ 𝒩' : MulticastNetwork N 3, qMinNet 𝒩' = q } := by
    refine ⟨nextPrimePower (max N 1), ?_⟩
    rintro _ ⟨𝒩', rfl⟩
    have hne_pp : { q : ℕ | IsPrimePow q ∧ max N 1 ≤ q }.Nonempty := by
      obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max N 1)
      exact ⟨p, hp.isPrimePow, hle⟩
    obtain ⟨hq_pp, hNq⟩ := Nat.sInf_mem hne_pp
    have hNq' : max N 1 ≤ nextPrimePower (max N 1) := hNq
    rcases hq_pp with ⟨p, k, hp_prime, hk_pos, hpk⟩
    have : Fact (Nat.Prime p) := ⟨Nat.prime_iff.mpr hp_prime⟩
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
    have hcard_gf : Fintype.card (GaloisField p k) = nextPrimePower (max N 1) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), hpk]; rfl
    apply Nat.sInf_le
    refine ⟨GaloisField p k, inferInstance, inferInstance, hcard_gf, ?_⟩
    exact jaggi_universal_bound.{0} (by omega) 𝒩' (GaloisField p k) (by rw [hcard_gf]; omega)
  have hle_qMin : qMinNet 𝒩 ≤ qMin N 3 := le_csSup hbdd ⟨𝒩, rfl⟩
  have hne_solv : { q : ℕ | IsSolvableOverFieldSize 𝒩 q }.Nonempty := by
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max N 2)
    have : Fact (Nat.Prime p) := ⟨hp⟩
    refine ⟨p, ZMod p, inferInstance, inferInstance, ZMod.card p, ?_⟩
    exact jaggi_universal_bound.{0} (by omega) 𝒩 (ZMod p) (by rw [ZMod.card]; omega)
  have hmem := Nat.sInf_mem hne_solv
  rcases hmem with ⟨F, hF, hFin, hcard, hsolv⟩
  have hcard' : Fintype.card F = qMinNet 𝒩 := hcard
  have hM_le : M ≤ qMinNet 𝒩 := by
    rw [← hcard']
    exact hlb F ((hiff F).mp hsolv)
  have hpp : IsPrimePow (qMinNet 𝒩) := by
    rw [← hcard']
    rcases CharP.exists F with ⟨p, hp⟩
    have : CharP F p := hp
    rcases FiniteField.card F p with ⟨n, hp_prime, hcard_eq⟩
    exact ⟨p, n, hp_prime.prime, n.pos, hcard_eq.symm⟩
  have hpp_le : nextPrimePower M ≤ qMinNet 𝒩 := Nat.sInf_le ⟨hpp, hM_le⟩
  exact le_trans hpp_le hle_qMin

lemma nextPrimePower_eq_of_prime {p : ℕ} (hp : Nat.Prime p) : nextPrimePower p = p :=
  le_antisymm (Nat.sInf_le ⟨hp.isPrimePow, le_refl p⟩)
    (le_csInf ⟨p, hp.isPrimePow, le_refl p⟩ fun _ h => h.2)

lemma nextPrimePower_four : nextPrimePower 4 = 4 := by
  have h4pp : IsPrimePow 4 := ⟨2, 2, Nat.prime_two.prime, by omega, by decide⟩
  exact le_antisymm (Nat.sInf_le ⟨h4pp, le_refl 4⟩)
    (le_csInf ⟨4, h4pp, le_refl 4⟩ fun _ h => h.2)

/-- **Theorem 4** (`thm:sep`): Strict separation between rate-3 and rate-2 multicast field-size
thresholds at `N = 3, 5, 6, 10` and for the infinite family `N = q(q+1)/2 - 2` for every prime
power `q ≥ 4`. -/
theorem theorem4_separations (hFS : FragouliSoljaninRate2Input) :
    (qMin 3 3 = 3 ∧ qMin 3 2 = 2) ∧
    (4 ≤ qMin 5 3 ∧ qMin 5 3 ≤ 5 ∧ qMin 5 2 = 3) ∧
    (5 ≤ qMin 6 3 ∧ qMin 6 3 ≤ 7 ∧ qMin 6 2 = 3) ∧
    (7 ≤ qMin 10 3 ∧ qMin 10 3 ≤ 11 ∧ qMin 10 2 = 4) ∧
    (∀ q : ℕ, 4 ≤ q → IsPrimePow q →
      let N := q * (q + 1) / 2 - 2
      q < nextPrimePower (q + 1) ∧ nextPrimePower (q + 1) ≤ qMin N 3 ∧ qMin N 2 = q) := by
  have hvals := fragouli_soljanin_values hFS
  have h3_lb : 3 ≤ qMin 3 3 := by
    have := nextPrimePower_le_qMin_of_dag (by omega) (by omega) dagN3 dagN3_disjoint
      (fun F _ _ h => (dagN3_solvable_iff F).mp h)
    rwa [nextPrimePower_eq_of_prime (by decide)] at this
  have h3_ub : qMin 3 3 ≤ 3 := by
    have := qMin_le_nextPrimePower (N := 3) (h := 3) (by omega) (by omega)
    rwa [nextPrimePower_eq_of_prime (by decide)] at this
  have h5_lb : 4 ≤ qMin 5 3 := by
    have := nextPrimePower_le_qMin_of_dag (by omega) (by omega) dagN5 dagN5_disjoint
      (fun F _ _ h => (dagN5_solvable_iff F).mp h)
    rwa [nextPrimePower_four] at this
  have h5_ub : qMin 5 3 ≤ 5 := by
    have := qMin_le_nextPrimePower (N := 5) (h := 3) (by omega) (by omega)
    rwa [nextPrimePower_eq_of_prime (by decide)] at this
  have h6_lb : 5 ≤ qMin 6 3 := by
    have := nextPrimePower_le_qMin_of_dag (by omega) (by omega) dagN6 dagN6_disjoint
      (fun F _ _ h => (dagN6_solvable_iff F).mp h)
    rwa [nextPrimePower_eq_of_prime (by decide)] at this
  have h6_ub : qMin 6 3 ≤ 7 := by
    have h6_le : nextPrimePower 6 ≤ 7 := Nat.sInf_le ⟨(by decide : Nat.Prime 7).isPrimePow, by omega⟩
    exact le_trans (qMin_le_nextPrimePower (N := 6) (h := 3) (by omega) (by omega)) h6_le
  have h10_lb : 7 ≤ qMin 10 3 := by
    have := nextPrimePower_le_qMin_of_dag (by omega) (by omega) dagN10 dagN10_disjoint
      (fun F _ _ h => (dagN10_solvable_iff F).mp h)
    rwa [nextPrimePower_eq_of_prime (by decide)] at this
  have h10_ub : qMin 10 3 ≤ 11 := by
    have h10_le : nextPrimePower 10 ≤ 11 := Nat.sInf_le ⟨(by decide : Nat.Prime 11).isPrimePow, by omega⟩
    exact le_trans (qMin_le_nextPrimePower (N := 10) (h := 3) (by omega) (by omega)) h10_le
  refine ⟨⟨by omega, hvals.1⟩, ⟨h5_lb, h5_ub, hvals.2.1⟩, ⟨h6_lb, h6_ub, hvals.2.2.1⟩,
    ⟨h10_lb, h10_ub, hvals.2.2.2.1⟩, ?_⟩
  intro q hq hq_pp
  refine ⟨?_, ?_, hvals.2.2.2.2 q hq hq_pp⟩
  · have hne : { r : ℕ | IsPrimePow r ∧ q + 1 ≤ r }.Nonempty := by
      obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (q + 1)
      exact ⟨p, hp.isPrimePow, hle⟩
    have hge : q + 1 ≤ nextPrimePower (q + 1) := (Nat.sInf_mem hne).2
    omega
  · have hNpos : 1 ≤ q * (q + 1) / 2 - 2 := by
      have : 20 ≤ q * (q + 1) := by nlinarith
      omega
    exact nextPrimePower_le_qMin_of_dag hNpos (by omega) (dagMq5 q hq) (dagMq5_disjoint q hq)
      (fun F _ _ h => (dagMq5_solvable_iff q hq F).mp h)

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
