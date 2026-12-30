import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.SliceLocal

/-! The conditional law of the unseen coordinates, as an actual law on a smaller slice, and
its one-site, two-site and swap-energy formulas as sums over the ambient slice. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Sum of `f` over all states which agree with `S` outside `U`. -/
noncomputable def fib (U : Finset ι) (S : SliceOn ι k) (f : SliceOn ι k → ℝ) : ℝ :=
  ∑ S', if S'.val \ U = S.val \ U then f S' else 0

theorem mem_iff_of_agree {U S S' : Finset ι} (h : S' \ U = S \ U) {x : ι} (hx : x ∉ U) :
    x ∈ S' ↔ x ∈ S := by
  have := congrArg (x ∈ ·) h
  simpa [hx] using this

theorem card_inter_of_agree {U : Finset ι} {S S' : SliceOn ι k} (h : S'.val \ U = S.val \ U) :
    (S'.val ∩ U).card = (S.val ∩ U).card := by
  have h1 := Finset.card_sdiff_add_card_inter S'.val U
  have h2 := Finset.card_sdiff_add_card_inter S.val U
  rw [S'.property] at h1
  rw [S.property] at h2
  rw [h] at h1
  omega

/-- The full state obtained from the revealed part of `S` and an unseen configuration. -/
def glue (U : Finset ι) (S : SliceOn ι k) (t : SliceOn U (S.val ∩ U).card) : SliceOn ι k :=
  ⟨(S.val \ U) ∪ t.val.map (Function.Embedding.subtype _), by
    rw [Finset.card_union_of_disjoint, Finset.card_map, t.property]
    · have := Finset.card_sdiff_add_card_inter S.val U
      rw [S.property] at this
      exact this
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_sdiff] at hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'
      exact hx.2 y.property⟩

theorem mem_glue {U : Finset ι} {S : SliceOn ι k} {t : SliceOn U (S.val ∩ U).card} {x : ι} :
    x ∈ (glue U S t).val ↔ (x ∈ S.val ∧ x ∉ U) ∨ ∃ h : x ∈ U, (⟨x, h⟩ : U) ∈ t.val := by
  simp [glue]

theorem mem_glue_coe {U : Finset ι} {S : SliceOn ι k} {t : SliceOn U (S.val ∩ U).card} (i : U) :
    (i : ι) ∈ (glue U S t).val ↔ i ∈ t.val := by
  rw [mem_glue]; simp

theorem glue_sdiff (U : Finset ι) (S : SliceOn ι k) (t : SliceOn U (S.val ∩ U).card) :
    (glue U S t).val \ U = S.val \ U := by
  ext x
  rw [Finset.mem_sdiff, mem_glue, Finset.mem_sdiff]
  constructor
  · rintro ⟨h | ⟨h, _⟩, hx⟩
    · exact h
    · exact (hx h).elim
  · exact fun h => ⟨Or.inl h, h.2⟩

theorem sliceSwap_glue {U : Finset ι} {S : SliceOn ι k} (i j : U)
    (t : SliceOn U (S.val ∩ U).card) :
    sliceSwap (i : ι) j (glue U S t) = glue U S (sliceSwap i j t) := by
  apply Subtype.ext
  ext x
  have h1 : x ∈ (sliceSwap (i : ι) j (glue U S t)).val ↔
      Equiv.swap (i : ι) j x ∈ (glue U S t).val := by
    change x ∈ (glue U S t).val.map (Equiv.swap (i : ι) j).toEmbedding ↔ _
    simp [Finset.mem_map_equiv]
  rw [h1]
  by_cases hx : x ∈ U
  · have h2 : Equiv.swap (i : ι) j x = ((Equiv.swap i j ⟨x, hx⟩ : U) : ι) := by
      simp only [Equiv.swap_apply_def, Subtype.ext_iff]
      split_ifs <;> rfl
    have h3 : x ∈ (glue U S (sliceSwap i j t)).val ↔ (⟨x, hx⟩ : U) ∈ (sliceSwap i j t).val :=
      mem_glue_coe (⟨x, hx⟩ : U)
    rw [h2, mem_glue_coe, h3]
    change _ ↔ (⟨x, hx⟩ : U) ∈ t.val.map (Equiv.swap i j).toEmbedding
    simp [Finset.mem_map_equiv]
  · have hi : x ≠ i := fun h => hx (h ▸ i.property)
    have hj : x ≠ j := fun h => hx (h ▸ j.property)
    rw [Equiv.swap_apply_of_ne_of_ne hi hj, mem_glue, mem_glue]
    simp [hx]

/-- Reindexing of the class of states agreeing with `S` outside `U`. -/
theorem sum_glue (U : Finset ι) (S : SliceOn ι k) (f : SliceOn ι k → ℝ) :
    ∑ t, f (glue U S t) = fib U S f := by
  unfold fib
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun t _ => glue U S t)
    (fun S' hS' => (⟨S'.val.subtype (· ∈ U), by
      have h := card_inter_of_agree (Finset.mem_filter.mp hS').2
      rw [← h, Finset.card_subtype, Finset.filter_mem_eq_inter]⟩ : SliceOn U (S.val ∩ U).card))
    ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, glue_sdiff U S t⟩
  · intro S' _
    exact Finset.mem_univ _
  · intro t _
    apply Subtype.ext
    ext x
    rw [Finset.mem_subtype, mem_glue_coe]
  · intro S' hS'
    apply Subtype.ext
    ext x
    have h := (Finset.mem_filter.mp hS').2
    rw [mem_glue]
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, mem_iff_of_agree h hx]
  · intro t _
    rfl

/-- The probability weight of the revealed history. -/
noncomputable def histMass (P : ProbDist (SliceOn ι k)) (U : Finset ι) (S : SliceOn ι k) : ℝ :=
  fib U S P.pmf

theorem fib_nonneg {U : Finset ι} {S : SliceOn ι k} {f : SliceOn ι k → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ fib U S f :=
  Finset.sum_nonneg fun s _ => by split_ifs; exacts [h s, le_rfl]

theorem le_histMass (P : ProbDist (SliceOn ι k)) (U : Finset ι) (S : SliceOn ι k) :
    P.pmf S ≤ histMass P U S := by
  unfold histMass fib
  have := Finset.single_le_sum (f := fun S' : SliceOn ι k =>
    if S'.val \ U = S.val \ U then P.pmf S' else 0)
    (fun s _ => by split_ifs; exacts [P.nonneg s, le_rfl]) (Finset.mem_univ S)
  simpa using this

theorem histMass_pos {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s) (U : Finset ι)
    (S : SliceOn ι k) : 0 < histMass P U S := (hP S).trans_le (le_histMass P U S)

theorem fib_congr_class {U : Finset ι} {S S' : SliceOn ι k} (h : S'.val \ U = S.val \ U)
    (f : SliceOn ι k → ℝ) : fib U S' f = fib U S f := by
  unfold fib; rw [h]

theorem histMass_congr {P : ProbDist (SliceOn ι k)} {U : Finset ι} {S S' : SliceOn ι k}
    (h : S'.val \ U = S.val \ U) : histMass P U S' = histMass P U S := fib_congr_class h _

/-- The conditional law of the unseen sites `U` given the values of `S` outside `U`. -/
noncomputable def condLaw (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) (U : Finset ι)
    (S : SliceOn ι k) : ProbDist (SliceOn U (S.val ∩ U).card) where
  pmf t := P.pmf (glue U S t) / histMass P U S
  nonneg t := div_nonneg (P.nonneg _) (histMass_pos hP U S).le
  sum_one := by
    rw [← Finset.sum_div, sum_glue]
    exact div_self (histMass_pos hP U S).ne'

section formulas
variable {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s) (U : Finset ι) (S : SliceOn ι k)

theorem condLaw_pos (t) : 0 < (condLaw P hP U S).pmf t :=
  div_pos (hP _) (histMass_pos hP U S)

theorem siteMass_condLaw (i : U) : siteMass (condLaw P hP U S) i =
    fib U S (fun S' => if (i : ι) ∈ S'.val then P.pmf S' else 0) / histMass P U S := by
  rw [← sum_glue, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mem_glue_coe]
  split_ifs
  · rfl
  · simp

theorem siteCov_condLaw (i j : U) : siteCov (condLaw P hP U S) i j =
    fib U S (fun S' => if (i : ι) ∈ S'.val ∧ (j : ι) ∈ S'.val then P.pmf S' else 0) /
      histMass P U S - siteMass (condLaw P hP U S) i * siteMass (condLaw P hP U S) j := by
  rw [siteCov, ← sum_glue, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mem_glue_coe]
  split_ifs
  · rfl
  · simp

theorem klNats_condLaw_swapped (i j : U) :
    klNats (condLaw P hP U S) (swapped (condLaw P hP U S) i j) =
      fib U S (fun S' => P.pmf S' * log (P.pmf S' / P.pmf (sliceSwap (i : ι) j S'))) /
        histMass P U S := by
  rw [← sum_glue, Finset.sum_div, klNats]
  refine Finset.sum_congr rfl fun t _ => ?_
  change P.pmf _ / _ * log (P.pmf _ / _ / (P.pmf (glue U S (sliceSwap i j t)) / _)) = _
  rw [div_div_div_cancel_right₀ (histMass_pos hP U S).ne', sliceSwap_glue]
  ring

end formulas

/-- Averaging over a class before averaging over states changes nothing. -/
theorem sum_mul_classAverage {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s) (U : Finset ι)
    (φ : SliceOn ι k → ℝ) :
    ∑ S, P.pmf S * (fib U S (fun S' => P.pmf S' * φ S') / histMass P U S) =
      ∑ S, P.pmf S * φ S := by
  have h1 (S : SliceOn ι k) : P.pmf S * (fib U S (fun S' => P.pmf S' * φ S') / histMass P U S) =
      ∑ S', if S'.val \ U = S.val \ U then P.pmf S * (P.pmf S' * φ S') / histMass P U S' else 0 := by
    unfold fib
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    split_ifs with h
    · rw [histMass_congr h]; ring
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S' _ => ?_
  have h2 (S : SliceOn ι k) : (if S'.val \ U = S.val \ U then
      P.pmf S * (P.pmf S' * φ S') / histMass P U S' else 0) =
      (if S.val \ U = S'.val \ U then P.pmf S else 0) *
        ((P.pmf S' * φ S') / histMass P U S') := by
    by_cases h : S'.val \ U = S.val \ U
    · simp only [h, if_true]; ring
    · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
  simp_rw [h2, ← Finset.sum_mul]
  change histMass P U S' * _ = _
  rw [mul_div_cancel₀ _ (histMass_pos hP U S').ne']

/-! ### Slices with a forced configuration -/

theorem siteMass_forced_zero (P : ProbDist (SliceOn ι 0)) (i : ι) : siteMass P i = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  have := Finset.card_eq_zero.mp s.property
  simp [this]

theorem siteMass_forced_card (P : ProbDist (SliceOn ι (Fintype.card ι))) (i : ι) :
    siteMass P i = 1 := by
  rw [← P.sum_one]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := (Finset.card_eq_iff_eq_univ _).mp s.property
  simp [this]

theorem siteMass_forced (P : ProbDist (SliceOn ι k)) (h : k = 0 ∨ k = Fintype.card ι) (i : ι) :
    siteMass P i = (k : ℝ) / Fintype.card ι := by
  rcases h with h | h
  · subst h; rw [siteMass_forced_zero]; simp
  · subst h
    haveI : Nonempty ι := ⟨i⟩
    rw [siteMass_forced_card, div_self]
    exact_mod_cast Fintype.card_ne_zero

theorem marginalKL_forced (P : ProbDist (SliceOn ι k)) (h : k = 0 ∨ k = Fintype.card ι) :
    marginalKL P = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [siteMass_forced P h]
  unfold binaryKL
  have hz (a : ℝ) : a * log (a / a) = 0 := by by_cases ha : a = 0 <;> simp [ha]
  rw [hz, hz, add_zero]

theorem marginalVar_forced (P : ProbDist (SliceOn ι k)) (h : k = 0 ∨ k = Fintype.card ι) :
    marginalVar P = 0 := by
  unfold marginalVar
  simp [siteMass_forced P h]

theorem slice_le_card (P : ProbDist (SliceOn ι k)) : k ≤ Fintype.card ι := by
  by_contra h
  haveI : IsEmpty (SliceOn ι k) :=
    ⟨fun s => h (s.property ▸ Finset.card_le_univ s.val)⟩
  simpa using P.sum_one

theorem swapEnergy_nonneg (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    0 ≤ swapEnergy P := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by positivity)
  rw [klNats_eq]
  exact mul_nonneg (log_nonneg (by norm_num)) (InfoTheory.Bridge.klDivergence_nonneg _ _
    (fun s h => ((hP (sliceSwap i j s)).ne' h).elim))

/-- Lemma 3, second inequality, including the forced slices. -/
theorem marginalKL_le_two_swapEnergy' (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    marginalKL P ≤ 2 * swapEnergy P := by
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [marginalKL_forced P (Or.inl h)]; linarith [swapEnergy_nonneg P hP]
  rcases (slice_le_card P).eq_or_lt with h' | h'
  · rw [marginalKL_forced P (Or.inr h')]; linarith [swapEnergy_nonneg P hP]
  exact marginalKL_le_two_swapEnergy h h' P hP

theorem marginalKL_nonneg' (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    0 ≤ marginalKL P := by
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [marginalKL_forced P (Or.inl h)]
  rcases (slice_le_card P).eq_or_lt with h' | h'
  · rw [marginalKL_forced P (Or.inr h')]
  exact marginalKL_nonneg h h' P hP

theorem marginalVar_le' (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    2 * marginalVar P ≤ marginalKL P / Fintype.card ι := by
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [marginalKL_forced P (Or.inl h), marginalVar_forced P (Or.inl h)]; simp
  rcases (slice_le_card P).eq_or_lt with h' | h'
  · rw [marginalKL_forced P (Or.inr h'), marginalVar_forced P (Or.inr h')]; simp
  exact marginalVar_le h h' P hP

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
