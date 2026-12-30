import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.TensorOp

/-! The greedy decomposition of a dense set of tables into global cylinder slices. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

noncomputable section

/-- Real indicator of a finite set. -/
def ind {α : Type*} [DecidableEq α] (A : Finset α) (a : α) : ℝ := if a ∈ A then 1 else 0

/-- Uniform probability of a finite set. -/
def density {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) : ℝ := mean (ind A)

section Density

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem ind_nonneg (A : Finset α) (a : α) : 0 ≤ ind A a := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (A : Finset α) (a : α) : ind A a ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem density_eq (A : Finset α) : density A = (A.card : ℝ) / Fintype.card α := by
  simp [density, mean, ind]

theorem density_nonneg (A : Finset α) : 0 ≤ density A := mean_nonneg (ind_nonneg A)

theorem density_le_one [Nonempty α] (A : Finset α) : density A ≤ 1 := by
  have h := mean_mono (ind_le_one A)
  rwa [mean_const] at h

theorem density_mono {A A' : Finset α} (h : A ⊆ A') : density A ≤ density A' := by
  rw [density_eq, density_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (Nat.cast_nonneg _)

theorem density_pos {A : Finset α} (h : A.Nonempty) : 0 < density A := by
  have : Nonempty α := ⟨h.choose⟩
  rw [density_eq]
  exact div_pos (Nat.cast_pos.mpr h.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

theorem nonempty_of_density_pos {A : Finset α} (h : 0 < density A) : A.Nonempty := by
  by_contra hA
  rw [Finset.not_nonempty_iff_eq_empty.mp hA, density_eq] at h
  simp at h

theorem density_union {A A' : Finset α} (h : Disjoint A A') :
    density (A ∪ A') = density A + density A' := by
  simp only [density_eq, Finset.card_union_of_disjoint h, Nat.cast_add, add_div]

theorem density_biUnion {σ : Type*} (s : Finset σ) (P : σ → Finset α)
    (h : (s : Set σ).PairwiseDisjoint P) :
    density (s.biUnion P) = ∑ i ∈ s, density (P i) := by
  simp only [density_eq, Finset.card_biUnion h, Nat.cast_sum, Finset.sum_div]

end Density

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω] [DecidableEq Ω]

/-- The free part of a table outside the fixed coordinates `J`. -/
def freePart (J : Finset n) (u : n → Ω) : {i // i ∉ J} → Ω := fun i => u i

/-- Glue the fixed coordinates of `s` on `J` with a free table. -/
def glue (J : Finset n) (s : n → Ω) (v : {i // i ∉ J} → Ω) : n → Ω :=
  fun i => if h : i ∈ J then s i else v ⟨i, h⟩

/-- Replace the coordinates in `T` of `u` by those of `t`. -/
def fixOn {m : Type*} [DecidableEq m] (T : Finset m) (t u : m → Ω) : m → Ω :=
  fun i => if i ∈ T then t i else u i

theorem freePart_glue (J : Finset n) (s : n → Ω) (v : {i // i ∉ J} → Ω) :
    freePart J (glue J s v) = v := by
  funext i
  simp [freePart, glue, i.2]

theorem glue_freePart (J : Finset n) (s u : n → Ω) : glue J s (freePart J u) = fixOn J s u := by
  funext i
  unfold glue freePart fixOn
  split_ifs <;> rfl

/-- Average over full tables by first drawing the fixed and then the free coordinates. -/
theorem mean_split (J : Finset n) (φ : (n → Ω) → ℝ) :
    mean φ = mean (fun a : {i // i ∈ J} → Ω => mean (fun v : {i // i ∉ J} → Ω =>
      φ ((Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Ω)).symm (a, v)))) := by
  rw [← mean_equiv (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Ω)).symm φ, mean_prod_type]

theorem mean_freePart [Nonempty Ω] (J : Finset n) (φ : ({i // i ∉ J} → Ω) → ℝ) :
    mean (fun u : n → Ω => φ (freePart J u)) = mean φ := by
  rw [mean_split J]
  have h (a : {i // i ∈ J} → Ω) (v : {i // i ∉ J} → Ω) :
      freePart J ((Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Ω)).symm (a, v)) = v := by
    funext i
    simp [freePart, Equiv.piEquivPiSubtypeProd, i.2]
  simp only [h, mean_const]

/-- A cylinder slice `{u : u_J = s_J, u_{J^c} ∈ E}`. Only the coordinates of `s` in `J` are used. -/
structure Slice (n Ω : Type*) where
  J : Finset n
  s : n → Ω
  E : Finset ({i // i ∉ J} → Ω)

namespace Slice

/-- The set of tables in the slice. -/
def carrier (P : Slice n Ω) : Finset (n → Ω) :=
  Finset.univ.filter (fun u => (∀ i ∈ P.J, u i = P.s i) ∧ freePart P.J u ∈ P.E)

theorem mem_carrier (P : Slice n Ω) (u : n → Ω) :
    u ∈ P.carrier ↔ (∀ i ∈ P.J, u i = P.s i) ∧ freePart P.J u ∈ P.E := by
  simp [carrier]

/-- Free-space density of the slice. -/
def freeDensity (P : Slice n Ω) : ℝ := density P.E

/-- `2`-globalness of the free part: fixing further coordinates `T` raises the conditional
probability by at most `2^{|T|}`. -/
def IsGlobal (P : Slice n Ω) : Prop :=
  ∀ (T : Finset {i // i ∉ P.J}) (t : {i // i ∉ P.J} → Ω),
    mean (fun v => ind P.E (fixOn T t v)) ≤ 2 ^ T.card * P.freeDensity

/-- Density of the slice normalized to mean one. -/
def normalized (P : Slice n Ω) : (n → Ω) → ℝ := fun u => ind P.carrier u / density P.carrier

theorem density_fiber (J : Finset n) (s : n → Ω) [Nonempty Ω] :
    mean (fun a : {i // i ∈ J} → Ω => if a = fun i : {i // i ∈ J} => s i then (1 : ℝ) else 0) =
      ((Fintype.card Ω : ℝ) ^ J.card)⁻¹ := by
  simp [mean, Fintype.card_fun]

theorem mean_mul_carrier [Nonempty Ω] (P : Slice n Ω) (φ : ({i // i ∉ P.J} → Ω) → ℝ) :
    mean (fun u => φ (freePart P.J u) * ind P.carrier u) =
      ((Fintype.card Ω : ℝ) ^ P.J.card)⁻¹ * mean (fun v => φ v * ind P.E v) := by
  rw [mean_split P.J, ← density_fiber P.J P.s, ← mean_mul_right]
  congr 1
  funext a
  rw [← mean_mul_left]
  congr 1
  funext v
  have hf : freePart P.J
      ((Equiv.piEquivPiSubtypeProd (· ∈ P.J) (fun _ => Ω)).symm (a, v)) = v := by
    funext i
    simp [freePart, Equiv.piEquivPiSubtypeProd, i.2]
  have hs : (∀ i ∈ P.J, (Equiv.piEquivPiSubtypeProd (· ∈ P.J) (fun _ => Ω)).symm (a, v) i =
      P.s i) ↔ a = fun i : {i // i ∈ P.J} => P.s i := by
    constructor
    · intro h
      funext i
      have := h i i.2
      simpa [Equiv.piEquivPiSubtypeProd, i.2] using this
    · intro h i hi
      simp [Equiv.piEquivPiSubtypeProd, hi, h]
  simp only [ind, mem_carrier, hf, hs]
  by_cases h1 : a = fun i : {i // i ∈ P.J} => P.s i <;> by_cases h2 : v ∈ P.E <;> simp [h1, h2]

theorem density_carrier [Nonempty Ω] (P : Slice n Ω) :
    density P.carrier = ((Fintype.card Ω : ℝ) ^ P.J.card)⁻¹ * P.freeDensity := by
  have h := mean_mul_carrier P (fun _ => 1)
  simp only [one_mul] at h
  exact h

end Slice

/-- The properties of the extracted pieces, with budget `B`. -/
structure GoodSlice (B : ℕ) (P : Slice n Ω) : Prop where
  nonempty : P.carrier.Nonempty
  card_le : P.J.card ≤ B
  density_ge : (2 : ℝ) ^ P.J.card / 2 ^ B ≤ P.freeDensity
  global : P.IsGlobal

section Good

variable [Nonempty Ω] {B : ℕ} {P : Slice n Ω}

theorem GoodSlice.freeDensity_ge (h : GoodSlice B P) : ((2 : ℝ) ^ B)⁻¹ ≤ P.freeDensity := by
  refine le_trans ?_ h.density_ge
  rw [← one_div]
  exact div_le_div_of_nonneg_right (one_le_pow₀ one_le_two) (by positivity)

theorem GoodSlice.freeDensity_pos (h : GoodSlice B P) : 0 < P.freeDensity :=
  lt_of_lt_of_le (by positivity) h.freeDensity_ge

theorem GoodSlice.density_pos (h : GoodSlice B P) : 0 < density P.carrier :=
  InfoTheory.PaperProofs.BooleanExternalIcSeparation.density_pos h.nonempty

/-- Lemma 2(d): the normalized piece has mean one. -/
theorem GoodSlice.mean_normalized (h : GoodSlice B P) : mean P.normalized = 1 := by
  have h1 : P.normalized = fun u => ind P.carrier u * (density P.carrier)⁻¹ := by
    funext u
    rw [Slice.normalized, div_eq_mul_inv]
  rw [h1, mean_mul_right]
  exact mul_inv_cancel₀ h.density_pos.ne'

/-- Lemma 2(d): the exact squared norm of the normalized piece. -/
theorem GoodSlice.normSq_normalized (h : GoodSlice B P) :
    normSq P.normalized = (Fintype.card Ω : ℝ) ^ P.J.card / P.freeDensity := by
  have h1 : normSq P.normalized = (density P.carrier)⁻¹ := by
    have h2 (u : n → Ω) : P.normalized u * P.normalized u =
        ind P.carrier u * ((density P.carrier)⁻¹ * (density P.carrier)⁻¹) := by
      unfold Slice.normalized ind
      split_ifs <;> ring
    simp only [normSq, l2Inner, h2, mean_mul_right]
    change density P.carrier * _ = _
    rw [← mul_assoc, mul_inv_cancel₀ h.density_pos.ne', one_mul]
  rw [h1, Slice.density_carrier, mul_inv, inv_inv, div_eq_mul_inv]

/-- Lemma 2(d): the squared norm is at most `2^H` with `H = (q+2)B`. -/
theorem GoodSlice.normSq_le (h : GoodSlice B P) (q : ℕ) (hΩ : Fintype.card Ω = 2 ^ (q + 1)) :
    normSq P.normalized ≤ 2 ^ ((q + 2) * B) := by
  rw [h.normSq_normalized, div_le_iff₀ h.freeDensity_pos, hΩ]
  have h1 : (((2 ^ (q + 1) : ℕ) : ℝ)) ^ P.J.card ≤ (2 : ℝ) ^ ((q + 1) * B) := by
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ h.card_le)
  refine h1.trans ?_
  calc (2 : ℝ) ^ ((q + 1) * B) = 2 ^ ((q + 2) * B) * (2 ^ B)⁻¹ := by
        rw [show (q + 2) * B = (q + 1) * B + B by ring, pow_add]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.freeDensity_ge (by positivity)

end Good

section Greedy

variable [Nonempty Ω]

/-- Conditional probability of `R` after fixing `J` to `s`. -/
def condDensity (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) : ℝ :=
  mean (fun u => ind R (fixOn J s u))

/-- The greedy score `2^{-|J|} Pr[U ∈ R | U_J = s_J]`. -/
def score (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) : ℝ :=
  (2 ^ J.card)⁻¹ * condDensity R J s

theorem condDensity_le_one (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) :
    condDensity R J s ≤ 1 := by
  have h := mean_mono (fun u => ind_le_one R (fixOn J s u))
  rwa [mean_const] at h

/-- The free parts of the tables of `R` that agree with `s` on `J`. -/
def cutFree (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) : Finset ({i // i ∉ J} → Ω) :=
  Finset.univ.filter (fun v => glue J s v ∈ R)

theorem ind_cutFree (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) (v : {i // i ∉ J} → Ω) :
    ind (cutFree R J s) v = ind R (glue J s v) := by
  simp [ind, cutFree]

/-- The slice obtained by restricting `R` to the cylinder `u_J = s_J`. -/
def cutSlice (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) : Slice n Ω where
  J := J
  s := s
  E := cutFree R J s

theorem cutSlice_carrier (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) :
    (cutSlice R J s).carrier = R.filter (fun u => ∀ i ∈ J, u i = s i) := by
  ext u
  simp only [Slice.mem_carrier, cutSlice, cutFree, Finset.mem_filter, Finset.mem_univ, true_and,
    glue_freePart]
  constructor
  · rintro ⟨h1, h2⟩
    have : fixOn J s u = u := by
      funext i
      unfold fixOn
      split_ifs with hi
      · exact (h1 i hi).symm
      · rfl
    exact ⟨this ▸ h2, h1⟩
  · rintro ⟨h1, h2⟩
    have : fixOn J s u = u := by
      funext i
      unfold fixOn
      split_ifs with hi
      · exact (h2 i hi).symm
      · rfl
    exact ⟨h2, this.symm ▸ h1⟩

theorem cutSlice_freeDensity (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω) :
    (cutSlice R J s).freeDensity = condDensity R J s := by
  change mean (ind (cutFree R J s)) = mean (fun u => ind R (fixOn J s u))
  rw [← mean_freePart J (ind (cutFree R J s))]
  congr 1
  funext u
  rw [ind_cutFree, glue_freePart]

theorem cutSlice_restrict (R : Finset (n → Ω)) (J : Finset n) (s : n → Ω)
    (T : Finset {i // i ∉ J}) (t : {i // i ∉ J} → Ω) :
    mean (fun v => ind (cutFree R J s) (fixOn T t v)) =
      condDensity R (J ∪ T.map (Function.Embedding.subtype _)) (glue J s t) := by
  unfold condDensity
  rw [← mean_freePart J (fun v => ind (cutFree R J s) (fixOn T t v))]
  congr 1
  funext u
  have h : glue J s (fixOn T t (freePart J u)) =
      fixOn (J ∪ T.map (Function.Embedding.subtype _)) (glue J s t) u := by
    funext i
    by_cases hi : i ∈ J
    · simp [glue, fixOn, hi]
    · simp [glue, fixOn, hi, freePart]
  rw [ind_cutFree, h]

/-- One greedy step: a maximal score cylinder of a set of density at least `2^{-B}`. -/
theorem exists_good_cut (B : ℕ) (R : Finset (n → Ω)) (hR : ((2 : ℝ) ^ B)⁻¹ ≤ density R) :
    ∃ P : Slice n Ω, GoodSlice B P ∧ P.carrier ⊆ R := by
  obtain ⟨⟨J, s⟩, hmax⟩ := Finite.exists_max (fun x : Finset n × (n → Ω) => score R x.1 x.2)
  have hmax' (J' : Finset n) (s' : n → Ω) : score R J' s' ≤ score R J s := hmax (J', s')
  have h0 : score R ∅ s = density R := by
    have h1 (u : n → Ω) : fixOn ∅ s u = u := by
      funext i
      simp [fixOn]
    simp only [score, condDensity, h1, Finset.card_empty, pow_zero, inv_one, one_mul]
    rfl
  have hge : ((2 : ℝ) ^ B)⁻¹ ≤ (2 ^ J.card)⁻¹ * condDensity R J s :=
    hR.trans (h0 ▸ hmax' ∅ s)
  have hJpos : (0 : ℝ) < 2 ^ J.card := by positivity
  have hd : (2 : ℝ) ^ J.card / 2 ^ B ≤ condDensity R J s := by
    rw [div_eq_mul_inv]
    calc _ ≤ (2 : ℝ) ^ J.card * ((2 ^ J.card)⁻¹ * condDensity R J s) :=
          mul_le_mul_of_nonneg_left hge hJpos.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hJpos.ne', one_mul]
  have hJ : J.card ≤ B := by
    have h1 : (2 : ℝ) ^ J.card / 2 ^ B ≤ 1 := hd.trans (condDensity_le_one R J s)
    rw [div_le_one (by positivity)] at h1
    exact (pow_le_pow_iff_right₀ one_lt_two).mp h1
  have hpos : 0 < (cutSlice R J s).freeDensity := by
    rw [cutSlice_freeDensity]
    exact lt_of_lt_of_le (by positivity) hd
  refine ⟨cutSlice R J s, ⟨?_, hJ, ?_, ?_⟩, ?_⟩
  · apply nonempty_of_density_pos
    rw [Slice.density_carrier]
    have : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  · rw [cutSlice_freeDensity]
    exact hd
  · intro T t
    change Finset {i // i ∉ J} at T
    change {i // i ∉ J} → Ω at t
    rw [cutSlice_freeDensity]
    change mean (fun v => ind (cutFree R J s) (fixOn T t v)) ≤ _
    rw [cutSlice_restrict]
    have h1 := hmax' (J ∪ T.map (Function.Embedding.subtype _)) (glue J s t)
    have hdisj : Disjoint J (T.map (Function.Embedding.subtype _)) := by
      rw [Finset.disjoint_left]
      intro i hi hT
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hT
      exact j.2 hi
    unfold score at h1
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, pow_add, mul_inv, mul_assoc] at h1
    have h2 := le_of_mul_le_mul_left h1 (inv_pos.mpr hJpos)
    have hT : (0 : ℝ) < 2 ^ T.card := by positivity
    rwa [inv_mul_le_iff₀ hT] at h2
  · rw [cutSlice_carrier]
    exact Finset.filter_subset _ _

theorem exists_slice_list (B : ℕ) (R : Finset (n → Ω)) :
    ∃ ps : List (Slice n Ω),
      ps.Pairwise (fun P Q => Disjoint P.carrier Q.carrier) ∧
      (∀ P ∈ ps, GoodSlice B P ∧ P.carrier ⊆ R) ∧
      ∃ Rem : Finset (n → Ω), Rem ⊆ R ∧ (∀ P ∈ ps, Disjoint Rem P.carrier) ∧
        (∀ u ∈ R, u ∈ Rem ∨ ∃ P ∈ ps, u ∈ P.carrier) ∧ density Rem < ((2 : ℝ) ^ B)⁻¹ := by
  induction h : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    by_cases hR : ((2 : ℝ) ^ B)⁻¹ ≤ density R
    · obtain ⟨P, hP, hPR⟩ := exists_good_cut B R hR
      have hlt : (R \ P.carrier).card < m := by
        rw [← h]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hPR hP.nonempty)
      obtain ⟨ps, hpair, hgood, Rem, hRem, hdisj, hcov, hsmall⟩ := ih _ hlt _ rfl
      refine ⟨P :: ps, ?_, ?_, Rem, hRem.trans Finset.sdiff_subset, ?_, ?_, hsmall⟩
      · refine List.pairwise_cons.mpr ⟨fun Q hQ => ?_, hpair⟩
        exact Finset.disjoint_of_subset_right (hgood Q hQ).2 Finset.disjoint_sdiff
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact ⟨hP, hPR⟩
        · exact ⟨(hgood Q hQ).1, (hgood Q hQ).2.trans Finset.sdiff_subset⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact Finset.disjoint_of_subset_left hRem Finset.sdiff_disjoint
        · exact hdisj Q hQ
      · intro u hu
        by_cases huP : u ∈ P.carrier
        · exact Or.inr ⟨P, List.mem_cons_self, huP⟩
        · rcases hcov u (Finset.mem_sdiff.mpr ⟨hu, huP⟩) with h1 | ⟨Q, hQ, hu⟩
          · exact Or.inl h1
          · exact Or.inr ⟨Q, List.mem_cons_of_mem _ hQ, hu⟩
    · exact ⟨[], List.Pairwise.nil, by simp, R, subset_rfl, by simp, fun u hu => Or.inl hu,
        not_le.mp hR⟩

/-- A decomposition of `A` into good slices and a small remainder. -/
structure SliceDecomposition (B : ℕ) (A : Finset (n → Ω)) where
  L : ℕ
  piece : Fin L → Slice n Ω
  rem : Finset (n → Ω)
  good : ∀ ℓ, GoodSlice B (piece ℓ)
  disjoint : Pairwise (fun ℓ ℓ' => Disjoint (piece ℓ).carrier (piece ℓ').carrier)
  rem_disjoint : ∀ ℓ, Disjoint rem (piece ℓ).carrier
  union : A = rem ∪ Finset.univ.biUnion (fun ℓ => (piece ℓ).carrier)

/-- Lemma 2: every set of tables of density at least `2^{-D-8}` splits into slices with the
stated properties and a remainder of relative density less than `2^{-8}`. -/
theorem greedy_slices (D : ℕ) (A : Finset (n → Ω)) (hA : ((2 : ℝ) ^ (D + 8))⁻¹ ≤ density A) :
    ∃ dec : SliceDecomposition (D + 16) A, density dec.rem / density A < 1 / 2 ^ 8 := by
  obtain ⟨ps, hpair, hgood, Rem, hRem, hdisj, hcov, hsmall⟩ := exists_slice_list (D + 16) A
  have hget (ℓ : Fin ps.length) := hgood (ps.get ℓ) (List.get_mem ps ℓ)
  refine ⟨⟨ps.length, ps.get, Rem, fun ℓ => (hget ℓ).1, ?_, fun ℓ => hdisj _ (List.get_mem ps ℓ),
    ?_⟩, ?_⟩
  · intro ℓ ℓ' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact List.pairwise_iff_get.mp hpair ℓ ℓ' h
    · exact (List.pairwise_iff_get.mp hpair ℓ' ℓ h).symm
  · ext u
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hu
      rcases hcov u hu with h | ⟨P, hP, h⟩
      · exact Or.inl h
      · obtain ⟨ℓ, rfl⟩ := List.get_of_mem hP
        exact Or.inr ⟨ℓ, h⟩
    · rintro (h | ⟨ℓ, h⟩)
      · exact hRem h
      · exact (hget ℓ).2 h
  · have hApos : 0 < density A := lt_of_lt_of_le (by positivity) hA
    change density Rem / density A < _
    rw [div_lt_iff₀ hApos]
    refine lt_of_lt_of_le hsmall ?_
    calc ((2 : ℝ) ^ (D + 16))⁻¹ = 1 / 2 ^ 8 * (2 ^ (D + 8))⁻¹ := by
          rw [show D + 16 = 8 + (D + 8) by ring, pow_add, mul_inv, one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)

end Greedy

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
