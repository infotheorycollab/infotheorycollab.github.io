import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Drift

/-! Lemma 6, first part: the batch-causal bilinear form is controlled by a dyadic sum. The recursive
partition of the ordered active set into dyadic intervals is an induction that splits at the median. -/

open MeasureTheory Real Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- Euclidean norm of the restriction of `x` to `A`. -/
def restrictNorm (A : Finset (Fin p)) (x : Fin p → ℝ) : ℝ := √(∑ j ∈ A, x j ^ 2)

theorem restrictNorm_nonneg (A : Finset (Fin p)) (x : Fin p → ℝ) : 0 ≤ restrictNorm A x := sqrt_nonneg _

theorem restrictNorm_sq (A : Finset (Fin p)) (x : Fin p → ℝ) : restrictNorm A x ^ 2 = ∑ j ∈ A, x j ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem restrictNorm_mono {A B : Finset (Fin p)} (h : A ⊆ B) (x : Fin p → ℝ) :
    restrictNorm A x ≤ restrictNorm B x :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)

/-- `Σ_{j ∈ I, u ∈ J} G_{ju} x_j y_u`. -/
def blockForm (X : Matrix (Fin n) (Fin p) ℝ) (I J : Finset (Fin p)) (x y : Fin p → ℝ) : ℝ :=
  ∑ j ∈ I, ∑ u ∈ J, gramMatrix X j u * x j * y u

/-- `Σ_{j,u ∈ A, r(u) < r(j)} G_{ju} x_j y_u`. -/
def causalForm (X : Matrix (Fin n) (Fin p) ℝ) (r : Fin p → ℕ) (A : Finset (Fin p)) (x y : Fin p → ℝ) : ℝ :=
  ∑ j ∈ A, ∑ u ∈ A, if r u < r j then gramMatrix X j u * x j * y u else 0

theorem gram_form_sum (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin p → ℝ) :
    ⟪designApply X u, designApply X v⟫ / n = ∑ j, ∑ l, gramMatrix X j l * u j * v l := by
  rw [← sum_mul_columnScore, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have h : columnScore X (designApply X v) j = ∑ l, (∑ i, X i j * X i l) * v l := by
    unfold columnScore designApply
    simp only [Matrix.mulVec, dotProduct, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  rw [h, mul_sum, sum_div]
  refine sum_congr rfl fun l _ => ?_
  have hg : gramMatrix X j l = (1/(n:ℝ)) * ∑ i, X i j * X i l := by
    simp [gramMatrix, Matrix.mul_apply, Matrix.smul_apply]
  rw [hg]; ring

/-- Off-diagonal block bound for vectors supported on `P` and `Q`. -/
theorem blockForm_le {X : Matrix (Fin n) (Fin p) ℝ} {P Q I J : Finset (Fin p)} {x y : Fin p → ℝ} {δ : ℝ}
    (hx : ∀ j ∉ P, x j = 0) (hy : ∀ j ∉ Q, y j = 0) (hd : Disjoint I J)
    (hG : ‖gramBlock X ((I ∩ P) ∪ (J ∩ Q)) ((I ∩ P) ∪ (J ∩ Q)) - 1‖ ≤ δ) :
    |blockForm X I J x y| ≤ δ * restrictNorm I x * restrictNorm J y := by
  let u : Fin p → ℝ := fun j => if j ∈ I then x j else 0
  let v : Fin p → ℝ := fun j => if j ∈ J then y j else 0
  have hu : ∀ j ∉ (I ∩ P) ∪ (J ∩ Q), u j = 0 := fun j hj => by
    by_cases h1 : j ∈ I
    · have h2 : j ∉ P := fun h2 => hj (mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h2⟩))
      simp [u, hx j h2]
    · simp [u, h1]
  have hv : ∀ j ∉ (I ∩ P) ∪ (J ∩ Q), v j = 0 := fun j hj => by
    by_cases h1 : j ∈ J
    · have h2 : j ∉ Q := fun h2 => hj (mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h2⟩))
      simp [v, hy j h2]
    · simp [v, h1]
  have h := gram_form_le hG hu hv
  have hdot : u ⬝ᵥ v = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases h1 : j ∈ I
    · simp [v, disjoint_left.mp hd h1]
    · simp [u, h1]
  have hun : vecNorm u = restrictNorm I x := by
    unfold restrictNorm
    rw [← sqrt_sq (vecNorm_nonneg u), vecNorm_sq]
    congr 1
    rw [← sum_subset (subset_univ I) fun j _ hj => by simp [u, hj]]
    exact sum_congr rfl fun j hj => by simp [u, hj]
  have hvn : vecNorm v = restrictNorm J y := by
    unfold restrictNorm
    rw [← sqrt_sq (vecNorm_nonneg v), vecNorm_sq]
    congr 1
    rw [← sum_subset (subset_univ J) fun j _ hj => by simp [v, hj]]
    exact sum_congr rfl fun j hj => by simp [v, hj]
  have hform : ⟪designApply X u, designApply X v⟫ / n = blockForm X I J x y := by
    rw [gram_form_sum]
    unfold blockForm
    rw [← sum_subset (subset_univ I) fun j _ hj => by simp [u, hj]]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_subset (subset_univ J) fun l _ hl => by simp [v, hl]]
    exact sum_congr rfl fun l hl => by simp [u, v, hj, hl]
  rwa [hdot, sub_zero, hun, hvn, hform] at h

/-- Median split of a finite set along a rank function. -/
theorem median_split (r : Fin p → ℕ) (A : Finset (Fin p)) (m : ℕ) (hA : A.card ≤ 2*m) :
    ∃ Lo Hi : Finset (Fin p), Lo ∪ Hi = A ∧ Disjoint Lo Hi ∧ Lo.card ≤ m ∧ Hi.card ≤ m ∧
      ∀ l ∈ Lo, ∀ h ∈ Hi, r l ≤ r h := by
  classical
  -- take a lower set of the prescribed size, by induction on the size
  have key : ∀ s ≤ A.card, ∃ Lo ⊆ A, Lo.card = s ∧ ∀ l ∈ Lo, ∀ h ∈ A \ Lo, r l ≤ r h := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨∅, empty_subset _, card_empty, by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨Lo, h1, h2, h3⟩ := ih (by omega)
      have hne : (A \ Lo).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset h1]; omega
      obtain ⟨a, ha, hmin⟩ := exists_min_image (A \ Lo) r hne
      obtain ⟨haA, haL⟩ := Finset.mem_sdiff.mp ha
      refine ⟨insert a Lo, insert_subset haA h1, by rw [card_insert_of_notMem haL, h2], ?_⟩
      intro l hl h hh
      obtain ⟨hh1, hh2⟩ := Finset.mem_sdiff.mp hh
      have hh3 : h ∈ A \ Lo := Finset.mem_sdiff.mpr ⟨hh1, fun h' => hh2 (mem_insert_of_mem h')⟩
      rcases mem_insert.mp hl with rfl | hl
      · exact hmin h hh3
      · exact h3 l hl h hh3
  obtain ⟨Lo, h1, h2, h3⟩ := key (min m A.card) (min_le_right _ _)
  refine ⟨Lo, A \ Lo, union_sdiff_of_subset h1, disjoint_sdiff, ?_, ?_, h3⟩
  · rw [h2]; exact min_le_left _ _
  · rw [card_sdiff_of_subset h1, h2]; omega

/-- The cross term between the two halves is a difference of two off-diagonal blocks: ties can only
occur in the single batch that straddles the split. -/
theorem cross_form (X : Matrix (Fin n) (Fin p) ℝ) (r : Fin p → ℕ) {Lo Hi : Finset (Fin p)}
    (h : ∀ l ∈ Lo, ∀ h ∈ Hi, r l ≤ r h) (x y : Fin p → ℝ) :
    ∑ j ∈ Hi, ∑ u ∈ Lo, (if r u < r j then gramMatrix X j u * x j * y u else 0) =
      blockForm X Hi Lo x y -
        blockForm X (Hi.filter fun j => r j = Lo.sup r) (Lo.filter fun u => r u = Lo.sup r) x y := by
  unfold blockForm
  rw [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_filter]
  by_cases h1 : r j = Lo.sup r
  · rw [if_pos h1, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    have h2 := h u hu j hj
    by_cases h3 : r u = Lo.sup r
    · rw [if_neg (by omega), if_pos h3, sub_self]
    · rw [if_pos (by omega), if_neg h3, sub_zero]
  · rw [if_neg h1, sub_zero]
    refine sum_congr rfl fun u hu => ?_
    have h2 := h u hu j hj
    rw [if_pos]
    refine lt_of_le_of_ne h2 fun h3 => h1 (le_antisymm ?_ ?_)
    · rw [← h3]; exact le_sup (f := r) hu
    · exact Finset.sup_le fun l hl => h l hl j hj

theorem causalForm_split (X : Matrix (Fin n) (Fin p) ℝ) (r : Fin p → ℕ) {Lo Hi : Finset (Fin p)}
    (hd : Disjoint Lo Hi) (h : ∀ l ∈ Lo, ∀ h ∈ Hi, r l ≤ r h) (x y : Fin p → ℝ) :
    causalForm X r (Lo ∪ Hi) x y = causalForm X r Lo x y + causalForm X r Hi x y +
      ∑ j ∈ Hi, ∑ u ∈ Lo, (if r u < r j then gramMatrix X j u * x j * y u else 0) := by
  unfold causalForm
  rw [sum_union hd]
  simp only [sum_union hd, sum_add_distrib]
  have h0 : ∑ j ∈ Lo, ∑ u ∈ Hi, (if r u < r j then gramMatrix X j u * x j * y u else 0) = 0 :=
    sum_eq_zero fun j hj => sum_eq_zero fun u hu => if_neg (not_lt.mpr (h j hj u hu))
  rw [h0]; ring

/-- Dyadic bound of the causal form: `|Σ_{r(u)<r(j)} G_{ju} x_j y_u| ≤ (Σ_{i<m} 2 d(2^{i+1})) ‖x‖ ‖y‖`. -/
theorem causalForm_le {X : Matrix (Fin n) (Fin p) ℝ} (r : Fin p → ℕ) {P Q : Finset (Fin p)} {k : ℕ}
    {d : ℕ → ℝ} {x y : Fin p → ℝ} (hx : ∀ j ∉ P, x j = 0) (hy : ∀ j ∉ Q, y j = 0)
    (hG : ∀ s, 1 ≤ s → s ≤ k → ∀ U ⊆ P ∪ Q, U.card ≤ s → ‖gramBlock X U U - 1‖ ≤ d s) (m : ℕ)
    (hm : 2^m ≤ k) (A : Finset (Fin p)) (hA : A.card ≤ 2^m) :
    |causalForm X r A x y| ≤ (∑ i ∈ range m, 2 * d (2^(i+1))) * (restrictNorm A x * restrictNorm A y) := by
  induction m generalizing A with
  | zero =>
    rw [pow_zero] at hA
    have h0 : causalForm X r A x y = 0 := by
      refine sum_eq_zero fun j hj => sum_eq_zero fun u hu => if_neg ?_
      rw [card_le_one.mp hA u hu j hj]; exact lt_irrefl _
    simp [h0]
  | succ m ih =>
    have hm' : 2^m ≤ k := (Nat.pow_le_pow_right two_pos (Nat.le_succ m)).trans hm
    obtain ⟨Lo, Hi, hU, hd, hLo, hHi, hrank⟩ := median_split r A (2^m) (by rw [pow_succ'] at hA; exact hA)
    subst hU
    have h1 := ih hm' Lo hLo
    have h2 := ih hm' Hi hHi
    set c := ∑ i ∈ range m, 2 * d (2^(i+1)) with hc
    have hone : 1 ≤ 2^(m+1) := Nat.one_le_two_pow
    -- both blocks use the radius of size `2^{m+1}`
    have hblock (I J : Finset (Fin p)) (hI : I ⊆ Hi) (hJ : J ⊆ Lo) :
        |blockForm X I J x y| ≤ d (2^(m+1)) * (restrictNorm Hi x * restrictNorm Lo y) := by
      have hdIJ : Disjoint I J := disjoint_of_subset_left hI (disjoint_of_subset_right hJ hd.symm)
      have hcard : ((I ∩ P) ∪ (J ∩ Q)).card ≤ 2^(m+1) := by
        refine (card_union_le _ _).trans ?_
        have h3 := card_le_card ((inter_subset_left (s₁ := I) (s₂ := P)).trans hI)
        have h4 := card_le_card ((inter_subset_left (s₁ := J) (s₂ := Q)).trans hJ)
        rw [pow_succ']; omega
      have hb := hG (2^(m+1)) hone hm ((I ∩ P) ∪ (J ∩ Q))
        (union_subset_union inter_subset_right inter_subset_right) hcard
      have hd0 : 0 ≤ d (2^(m+1)) := (norm_nonneg _).trans hb
      refine (blockForm_le hx hy hdIJ hb).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hd0
      exact mul_le_mul (restrictNorm_mono hI x) (restrictNorm_mono hJ y) (restrictNorm_nonneg _ _)
        (restrictNorm_nonneg _ _)
    have h3 := hblock Hi Lo (Subset.refl _) (Subset.refl _)
    have h4 := hblock (Hi.filter fun j => r j = Lo.sup r) (Lo.filter fun u => r u = Lo.sup r)
      (filter_subset _ _) (filter_subset _ _)
    rw [causalForm_split X r hd hrank, cross_form X r hrank, sum_range_succ, ← hc]
    have hd0 : 0 ≤ d (2^(m+1)) :=
      (norm_nonneg _).trans (hG (2^(m+1)) hone hm ∅ (empty_subset _) (by simp))
    have hc0 : 0 ≤ c := by
      refine sum_nonneg fun i hi => mul_nonneg two_pos.le ?_
      have hi' : i + 1 ≤ m := mem_range.mp hi
      exact (norm_nonneg _).trans (hG (2^(i+1)) Nat.one_le_two_pow
        ((Nat.pow_le_pow_right two_pos hi').trans hm') ∅ (empty_subset _) (by simp))
    -- the two halves combine by Cauchy-Schwarz
    have hNx := restrictNorm_nonneg (Lo ∪ Hi) x
    have hNy := restrictNorm_nonneg (Lo ∪ Hi) y
    have hxs : restrictNorm (Lo ∪ Hi) x ^ 2 = restrictNorm Lo x ^ 2 + restrictNorm Hi x ^ 2 := by
      rw [restrictNorm_sq, restrictNorm_sq, restrictNorm_sq, sum_union hd]
    have hys : restrictNorm (Lo ∪ Hi) y ^ 2 = restrictNorm Lo y ^ 2 + restrictNorm Hi y ^ 2 := by
      rw [restrictNorm_sq, restrictNorm_sq, restrictNorm_sq, sum_union hd]
    have hcs : restrictNorm Lo x * restrictNorm Lo y + restrictNorm Hi x * restrictNorm Hi y ≤
        restrictNorm (Lo ∪ Hi) x * restrictNorm (Lo ∪ Hi) y := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hNx hNy) |>.2
      rw [mul_pow, hxs, hys]
      nlinarith [sq_nonneg (restrictNorm Lo x * restrictNorm Hi y - restrictNorm Hi x * restrictNorm Lo y)]
    have hcross : restrictNorm Hi x * restrictNorm Lo y ≤ restrictNorm (Lo ∪ Hi) x * restrictNorm (Lo ∪ Hi) y :=
      mul_le_mul (restrictNorm_mono subset_union_right x) (restrictNorm_mono subset_union_left y)
        (restrictNorm_nonneg _ _) hNx
    have t1 := mul_le_mul_of_nonneg_left hcs hc0
    have t2 := mul_le_mul_of_nonneg_left hcross hd0
    calc _ ≤ |causalForm X r Lo x y + causalForm X r Hi x y| +
          |blockForm X Hi Lo x y - blockForm X (Hi.filter fun j => r j = Lo.sup r)
            (Lo.filter fun u => r u = Lo.sup r) x y| := abs_add_le _ _
      _ ≤ (|causalForm X r Lo x y| + |causalForm X r Hi x y|) + (|blockForm X Hi Lo x y| +
          |blockForm X (Hi.filter fun j => r j = Lo.sup r) (Lo.filter fun u => r u = Lo.sup r) x y|) :=
          add_le_add (abs_add_le _ _) (abs_sub _ _)
      _ ≤ _ := by linarith

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
