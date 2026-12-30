import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.LiftedLaw
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.NonHit
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Protocol

/-! Transfer of the prediction error from the null law to the planted law: the discard bound and
the lower bound on the hit probability. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

section Local

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

open Classical in
/-- The slice containing the table `U` in the greedy decomposition of `A`, if `A` is heavy and `U`
is not in the remainder. It depends only on `A` and `U`. -/
def sliceAt (D : ℕ) (A : Finset (n → Ω)) (U : n → Ω) : Option (Slice n Ω) :=
  if h : ((2 : ℝ) ^ (D + 8))⁻¹ ≤ density A then
    if h' : ∃ ℓ, U ∈ ((greedy_slices D A h).choose.piece ℓ).carrier then
      some ((greedy_slices D A h).choose.piece h'.choose) else none
  else none

theorem sliceAt_some {D : ℕ} {A : Finset (n → Ω)} {U : n → Ω} {P : Slice n Ω}
    (h : sliceAt D A U = some P) :
    GoodSlice (D + 16) P ∧ P.carrier ⊆ A ∧ U ∈ P.carrier ∧
      ∀ U' ∈ P.carrier, sliceAt D A U' = some P := by
  unfold sliceAt at h
  split_ifs at h with h1 h2
  set dec := (greedy_slices D A h1).choose with hdec
  have hP : dec.piece h2.choose = P := Option.some.inj h
  have hsub : (dec.piece h2.choose).carrier ⊆ A := by
    intro u hu
    rw [dec.union]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hu⟩)
  refine ⟨hP ▸ dec.good _, hP ▸ hsub, hP ▸ h2.choose_spec, fun U' hU' => ?_⟩
  rw [← hP] at hU'
  have h3 : ∃ ℓ, U' ∈ (dec.piece ℓ).carrier := ⟨_, hU'⟩
  unfold sliceAt
  rw [dite_eq_left h1, dite_eq_left (show ∃ ℓ, U' ∈
    ((greedy_slices D A h1).choose.piece ℓ).carrier from h3)]
  have h4 : h3.choose = h2.choose := by
    by_contra hne
    exact Finset.disjoint_left.mp (dec.disjoint hne) h3.choose_spec hU'
  change some (dec.piece h3.choose) = some P
  rw [h4, hP]

open Classical in
/-- Tables of `A` that are discarded by the local decomposition. -/
def discardSet (D : ℕ) (A : Finset (n → Ω)) : Finset (n → Ω) :=
  A.filter (fun U => sliceAt D A U = none)

theorem density_discardSet_lt (D : ℕ) (A : Finset (n → Ω))
    (hA : ((2 : ℝ) ^ (D + 8))⁻¹ ≤ density A) :
    density (discardSet D A) < density A / 256 := by
  have hpos : 0 < density A := lt_of_lt_of_le (by positivity) hA
  have hspec := (greedy_slices D A hA).choose_spec
  set dec := (greedy_slices D A hA).choose with hdec
  have hsub : discardSet D A ⊆ dec.rem := by
    intro U hU
    obtain ⟨hUA, hnone⟩ := Finset.mem_filter.mp hU
    rw [dec.union] at hUA
    rcases Finset.mem_union.mp hUA with h | h
    · exact h
    · exfalso
      obtain ⟨ℓ, _, hℓ⟩ := Finset.mem_biUnion.mp h
      unfold sliceAt at hnone
      rw [dite_eq_left hA, dite_eq_left (show ∃ ℓ, U ∈
        ((greedy_slices D A hA).choose.piece ℓ).carrier from ⟨ℓ, hℓ⟩)] at hnone
      exact Option.some_ne_none _ hnone
  refine (density_mono hsub).trans_lt ?_
  rw [div_lt_iff₀ hpos] at hspec
  norm_num at hspec ⊢
  linarith

end Local

/-- A protocol without randomness. -/
structure DetProtocol (X Y : Type*) (D : ℕ) where
  owner : (t : ℕ) → Hist t → Bool
  alice : X → (t : ℕ) → Hist t → Bool
  bob : Y → (t : ℕ) → Hist t → Bool
  out : Hist D → Bool

namespace DetProtocol

variable {X Y : Type*} {D : ℕ}

/-- The next bit. -/
def next (τ : DetProtocol X Y D) (x : X) (y : Y) (t : ℕ) (T : Hist t) : Bool :=
  if τ.owner t T then τ.alice x t T else τ.bob y t T

/-- The transcript. -/
def run (τ : DetProtocol X Y D) (x : X) (y : Y) : Hist D := histRun (τ.next x y) D

/-- Alice's messages are consistent with the transcript `T`. -/
def ConsA (τ : DetProtocol X Y D) (T : Hist D) (x : X) : Prop :=
  ∀ (t : ℕ) (h : t < D), τ.owner t (takeBits T t h.le) = true →
    τ.alice x t (takeBits T t h.le) = T ⟨t, h⟩

/-- Bob's messages are consistent with the transcript `T`. -/
def ConsB (τ : DetProtocol X Y D) (T : Hist D) (y : Y) : Prop :=
  ∀ (t : ℕ) (h : t < D), τ.owner t (takeBits T t h.le) = false →
    τ.bob y t (takeBits T t h.le) = T ⟨t, h⟩

/-- The rectangle property. -/
theorem run_eq_iff (τ : DetProtocol X Y D) (T : Hist D) (x : X) (y : Y) :
    τ.run x y = T ↔ τ.ConsA T x ∧ τ.ConsB T y := by
  unfold run ConsA ConsB
  rw [histRun_eq_iff]
  constructor
  · intro h
    refine ⟨fun t ht ho => ?_, fun t ht ho => ?_⟩
    · have := h t ht
      rwa [next, ite_eq_left ho] at this
    · have := h t ht
      rwa [next, ho, ite_eq_right Bool.false_ne_true] at this
  · rintro ⟨hA, hB⟩ t ht
    unfold next
    split_ifs with ho
    · exact hA t ht ho
    · exact hB t ht (by simpa using ho)

end DetProtocol

section Predictor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]
variable {X Y : Type} [Fintype X] [Fintype Y] {D : ℕ}

open Classical in
/-- Alice's side of the rectangle of table pairs producing transcript `T` on inputs `x, y`. -/
def rectA (τ : DetProtocol (X × Table n ι) (Y × Table n ι) D) (x : X) (T : Hist D) :
    Finset (Table n ι) := Finset.univ.filter (fun U => τ.ConsA T (x, U))

open Classical in
/-- Bob's side of the rectangle of table pairs producing transcript `T` on inputs `x, y`. -/
def rectB (τ : DetProtocol (X × Table n ι) (Y × Table n ι) D) (y : Y) (T : Hist D) :
    Finset (Table n ι) := Finset.univ.filter (fun W => τ.ConsB T (y, W))

variable (τ : DetProtocol (X × Table n ι) (Y × Table n ι) D)

theorem run_eq_iff_rect (x : X) (y : Y) (U W : Table n ι) (T : Hist D) :
    τ.run (x, U) (y, W) = T ↔ U ∈ rectA τ x T ∧ W ∈ rectB τ y T := by
  rw [DetProtocol.run_eq_iff]
  simp [rectA, rectB]

/-- The slice Alice computes from her input, her table and the transcript. -/
def sliceA (x : X) (T : Hist D) (U : Table n ι) : Option (Slice n (GadgetInput ι)) :=
  sliceAt D (rectA τ x T) U

/-- The slice Bob computes from his input, his table and the transcript. -/
def sliceB (y : Y) (T : Hist D) (W : Table n ι) : Option (Slice n (GadgetInput ι)) :=
  sliceAt D (rectB τ y T) W

/-- The run is discarded: the transcript is light or one table lies in a remainder. -/
def IsDiscard (x : X) (y : Y) (U W : Table n ι) : Prop :=
  sliceA τ x (τ.run (x, U) (y, W)) U = none ∨ sliceB τ y (τ.run (x, U) (y, W)) W = none

/-- The run is undiscarded and its pair of slices hits the valid set. -/
def RunHit (V : X → Y → Finset n) (x : X) (y : Y) (U W : Table n ι) : Prop :=
  ∃ P Q, sliceA τ x (τ.run (x, U) (y, W)) U = some P ∧
    sliceB τ y (τ.run (x, U) (y, W)) W = some Q ∧ IsHit (D + 16) (V x y) P Q

open Classical in
/-- Null probability of an event about the two tables. -/
def nullProb (E : Table n ι → Table n ι → Prop) : ℝ :=
  nullMean (fun U W => if E U W then (1 : ℝ) else 0)

theorem nullMean_mono {φ ψ : Table n ι → Table n ι → ℝ} (h : ∀ U W, φ U W ≤ ψ U W) :
    nullMean φ ≤ nullMean ψ := mean_mono fun U => mean_mono fun W => h U W

theorem nullMean_sum {σ : Type*} (s : Finset σ) (φ : σ → Table n ι → Table n ι → ℝ) :
    nullMean (fun U W => ∑ i ∈ s, φ i U W) = ∑ i ∈ s, nullMean (φ i) := by
  simp only [nullMean, mean_sum]

theorem nullMean_add (φ ψ : Table n ι → Table n ι → ℝ) :
    nullMean (fun U W => φ U W + ψ U W) = nullMean φ + nullMean ψ := by
  simp only [nullMean, mean_add]

theorem nullMean_ind (A A' : Finset (Table n ι)) :
    nullMean (fun U W => ind A U * ind A' W) = density A * density A' := by
  rw [nullMean_mul]
  rfl

theorem nullMean_one : nullMean (fun _ _ : Table n ι => (1 : ℝ)) = 1 := by
  simp only [nullMean, mean_const]

/-- The transcript rectangles partition the table pairs. -/
theorem sum_rect_density (x : X) (y : Y) :
    (∑ T : Hist D, density (rectA τ x T) * density (rectB τ y T)) = 1 := by
  simp only [← nullMean_ind]
  rw [← nullMean_sum, ← nullMean_one (n := n) (ι := ι)]
  congr 1
  funext U W
  rw [Finset.sum_eq_single (τ.run (x, U) (y, W))]
  · obtain ⟨h1, h2⟩ := (run_eq_iff_rect τ x y U W _).mp rfl
    simp [ind, h1, h2]
  · intro T _ hT
    have h := mt (run_eq_iff_rect τ x y U W T).mpr (Ne.symm hT)
    unfold ind
    by_cases h1 : U ∈ rectA τ x T <;> by_cases h2 : W ∈ rectB τ y T
    · exact absurd ⟨h1, h2⟩ h
    all_goals simp [h1, h2]
  · simp

/-- Lemma 5(a): for every original input the null discard probability is below `3/256`. -/
theorem discard_lt (x : X) (y : Y) : nullProb (IsDiscard τ x y) < 3 / 256 := by
  classical
  let a : Hist D → ℝ := fun T => density (rectA τ x T)
  let b : Hist D → ℝ := fun T => density (rectB τ y T)
  let term : Hist D → ℝ := fun T => nullMean (fun U W => ind (rectA τ x T) U *
    ind (rectB τ y T) W * if sliceA τ x T U = none ∨ sliceB τ y T W = none then 1 else 0)
  have hdecomp : nullProb (IsDiscard τ x y) = ∑ T, term T := by
    simp only [term]
    rw [← nullMean_sum]
    unfold nullProb
    congr 1
    funext U W
    rw [Finset.sum_eq_single (τ.run (x, U) (y, W))]
    · obtain ⟨h1, h2⟩ := (run_eq_iff_rect τ x y U W _).mp rfl
      simp only [ind, h1, h2, ↓reduceIte, one_mul]
      by_cases hd : IsDiscard τ x y U W
      · rw [ite_eq_left hd]
        exact (ite_eq_left (show sliceA τ x (τ.run (x, U) (y, W)) U = none ∨
          sliceB τ y (τ.run (x, U) (y, W)) W = none from hd)).symm
      · rw [ite_eq_right hd]
        exact (ite_eq_right (show ¬ (sliceA τ x (τ.run (x, U) (y, W)) U = none ∨
          sliceB τ y (τ.run (x, U) (y, W)) W = none) from hd)).symm
    · intro T _ hT
      have h := mt (run_eq_iff_rect τ x y U W T).mpr (Ne.symm hT)
      unfold ind
      by_cases h1 : U ∈ rectA τ x T <;> by_cases h2 : W ∈ rectB τ y T
      · exact absurd ⟨h1, h2⟩ h
      all_goals simp [h1, h2]
    · simp
  have ha0 (T : Hist D) : 0 ≤ a T := density_nonneg _
  have hb0 (T : Hist D) : 0 ≤ b T := density_nonneg _
  have ha1 (T : Hist D) : a T ≤ 1 := density_le_one _
  have hb1 (T : Hist D) : b T ≤ 1 := density_le_one _
  have hterm (T : Hist D) : term T < ((2 : ℝ) ^ (D + 8))⁻¹ + 2 / 256 * (a T * b T) := by
    by_cases hheavy : ((2 : ℝ) ^ (D + 8))⁻¹ ≤ a T ∧ ((2 : ℝ) ^ (D + 8))⁻¹ ≤ b T
    · obtain ⟨hA, hB⟩ := hheavy
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ (D + 8))⁻¹ := by positivity
      have h1 : term T ≤ density (discardSet D (rectA τ x T)) * b T +
          a T * density (discardSet D (rectB τ y T)) := by
        simp only [term, a, b, ← nullMean_ind]
        rw [← nullMean_add]
        refine nullMean_mono fun U W => ?_
        have hAd : ind (discardSet D (rectA τ x T)) U =
            ind (rectA τ x T) U * if sliceA τ x T U = none then 1 else 0 := by
          unfold ind discardSet sliceA
          by_cases h1 : U ∈ rectA τ x T <;> simp [h1]
        have hBd : ind (discardSet D (rectB τ y T)) W =
            ind (rectB τ y T) W * if sliceB τ y T W = none then 1 else 0 := by
          unfold ind discardSet sliceB
          by_cases h1 : W ∈ rectB τ y T <;> simp [h1]
        rw [hAd, hBd]
        have hnn := mul_nonneg (ind_nonneg (rectA τ x T) U) (ind_nonneg (rectB τ y T) W)
        by_cases h1 : sliceA τ x T U = none <;> by_cases h2 : sliceB τ y T W = none <;>
          simp only [h1, h2, or_true, true_or, or_self, ↓reduceIte, mul_one, mul_zero, zero_mul,
            add_zero, zero_add, le_refl] <;> linarith
      have h2 := density_discardSet_lt D (rectA τ x T) hA
      have h3 := density_discardSet_lt D (rectB τ y T) hB
      have hapos : 0 < a T := hpos.trans_le hA
      have hbpos : 0 < b T := hpos.trans_le hB
      have h4 := mul_lt_mul_of_pos_right h2 hbpos
      have h5 := mul_lt_mul_of_pos_left h3 hapos
      have e1 : density (rectA τ x T) / 256 * b T = 1 / 256 * (a T * b T) := by
        simp only [a]
        ring
      have e2 : a T * (density (rectB τ y T) / 256) = 1 / 256 * (a T * b T) := by
        simp only [b]
        ring
      rw [e1] at h4
      rw [e2] at h5
      linarith
    · have h1 : term T ≤ a T * b T := by
        simp only [term, a, b, ← nullMean_ind]
        refine nullMean_mono fun U W => ?_
        have hnn := mul_nonneg (ind_nonneg (rectA τ x T) U) (ind_nonneg (rectB τ y T) W)
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]
          exact hnn
      have h2 : a T * b T < ((2 : ℝ) ^ (D + 8))⁻¹ := by
        rcases not_and_or.mp hheavy with h | h
        · exact (mul_le_of_le_one_right (ha0 T) (hb1 T)).trans_lt (not_le.mp h)
        · exact (mul_le_of_le_one_left (hb0 T) (ha1 T)).trans_lt (not_le.mp h)
      have h3 := mul_nonneg (ha0 T) (hb0 T)
      linarith
  rw [hdecomp]
  refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun T _ => hterm T).trans_le
    (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rect_density, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, pow_add]
  push_cast
  field_simp
  norm_num

/-- The bit that disagrees with a Boolean prediction. -/
def wrongBit (b : Bool) : ZMod 2 := if b then 0 else 1

theorem wrongBit_spec (b : Bool) : b ≠ decide (wrongBit b = 1) := by
  cases b <;> simp [wrongBit]

/-- Conditional planted error of the predictor on the original input `(x, y)`. -/
def condError (V : Finset n) (x : X) (y : Y) : ℝ :=
  ∑ z : ZMod 2, 1 / 2 * nullMean (fun U W => plantedLikelihood V U W z *
    if τ.out (τ.run (x, U) (y, W)) ≠ decide (z = 1) then 1 else 0)

theorem slice_pair_mass {B : ℕ} {P Q : Slice n (GadgetInput ι)} (hP : GoodSlice B P)
    (hQ : GoodSlice B Q) (L : Table n ι → Table n ι → ℝ) :
    nullMean (fun U W => P.normalized U * Q.normalized W * L U W) =
      nullMean (fun U W => ind P.carrier U * ind Q.carrier W * L U W) /
        (density P.carrier * density Q.carrier) := by
  have h : (fun U W : Table n ι => P.normalized U * Q.normalized W * L U W) = fun U W =>
      (density P.carrier * density Q.carrier)⁻¹ *
        (ind P.carrier U * ind Q.carrier W * L U W) := by
    funext U W
    have h1 := hP.density_pos.ne'
    have h2 := hQ.density_pos.ne'
    simp only [Slice.normalized]
    field_simp
  rw [h]
  simp only [nullMean, mean_mul_left]
  rw [div_eq_inv_mul]

/-- Undiscarded non-hit runs contribute at least `15/32` of their null probability to the
conditional planted error. -/
theorem condError_ge {C₀ : ℝ} (hC₀ : 0 < C₀) (hlevel : LevelConstant C₀)
    (hq : 2 ≤ Fintype.card ι)
    (hspec : 64 * C₀ * ((D + 16 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2))
    (V : X → Y → Finset n) (x : X) (y : Y) :
    15 / 32 * (1 - nullProb (IsDiscard τ x y) - nullProb (RunHit τ V x y)) ≤
      condError τ (V x y) x y := by
  classical
  let NonHit : Table n ι → Table n ι → Prop := fun U W =>
    ∃ P Q, sliceA τ x (τ.run (x, U) (y, W)) U = some P ∧
      sliceB τ y (τ.run (x, U) (y, W)) W = some Q ∧ ¬ IsHit (D + 16) (V x y) P Q
  have hpart : 1 - nullProb (IsDiscard τ x y) - nullProb (RunHit τ V x y) ≤ nullProb NonHit := by
    have h1 : (1 : ℝ) ≤ nullProb (IsDiscard τ x y) + nullProb (RunHit τ V x y) +
        nullProb NonHit := by
      unfold nullProb
      rw [← nullMean_add, ← nullMean_add]
      refine (nullMean_one (n := n) (ι := ι)).symm.le.trans (nullMean_mono fun U W => ?_)
      have hz (E : Prop) [Decidable E] : (0 : ℝ) ≤ if E then 1 else 0 := by
        split_ifs <;> norm_num
      by_cases hd : IsDiscard τ x y U W
      · rw [ite_eq_left hd]
        have := hz (RunHit τ V x y U W)
        have := hz (NonHit U W)
        linarith
      · obtain ⟨hA, hB⟩ := not_or.mp hd
        obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp hA
        obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp hB
        have := hz (IsDiscard τ x y U W)
        by_cases hh : IsHit (D + 16) (V x y) P Q
        · have h2 : RunHit τ V x y U W := ⟨P, Q, hP, hQ, hh⟩
          rw [ite_eq_left h2]
          have := hz (NonHit U W)
          linarith
        · have h2 : NonHit U W := ⟨P, Q, hP, hQ, hh⟩
          rw [ite_eq_left h2]
          have := hz (RunHit τ V x y U W)
          linarith
    linarith
  refine (mul_le_mul_of_nonneg_left hpart (by norm_num)).trans ?_
  -- group the table pairs by transcript and pair of slices
  let N := Table n ι × Table n ι
  let κ : N → Hist D × Option (Slice n (GadgetInput ι)) × Option (Slice n (GadgetInput ι)) :=
    fun p => (τ.run (x, p.1) (y, p.2), sliceA τ x (τ.run (x, p.1) (y, p.2)) p.1,
      sliceB τ y (τ.run (x, p.1) (y, p.2)) p.2)
  let g : N → ℝ := fun p => ∑ z : ZMod 2, 1 / 2 * (plantedLikelihood (V x y) p.1 p.2 z *
    if τ.out (τ.run (x, p.1) (y, p.2)) ≠ decide (z = 1) then 1 else 0)
  let h : N → ℝ := fun p => 15 / 32 * if NonHit p.1 p.2 then 1 else 0
  have hL0 := plantedLikelihood_nonneg (ι := ι) (V x y)
  have hg0 (p : N) : 0 ≤ g p := by
    refine Finset.sum_nonneg fun z _ => mul_nonneg (by norm_num) (mul_nonneg (hL0 _ _ _) ?_)
    split_ifs <;> norm_num
  have hleft : 15 / 32 * nullProb NonHit = mean h := by
    unfold nullProb nullMean
    rw [← mean_prod_type (fun p : N => if NonHit p.1 p.2 then (1 : ℝ) else 0), ← mean_mul_left]
  have hright : condError τ (V x y) x y = mean g := by
    unfold condError nullMean
    simp only [g, mean_sum, mean_mul_left]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mean_prod_type]
  rw [hleft, hright]
  unfold mean
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image κ) (g := κ)
      (fun p hp => Finset.mem_image_of_mem κ hp) h,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image κ) (g := κ)
      (fun p hp => Finset.mem_image_of_mem κ hp) g]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨p₀, _, hp₀⟩ := Finset.mem_image.mp hk
  by_cases hnon : NonHit p₀.1 p₀.2
  · obtain ⟨P, Q, hP, hQ, hh⟩ := hnon
    set T := τ.run (x, p₀.1) (y, p₀.2) with hT
    have hk' : k = (T, some P, some Q) := by
      rw [← hp₀]
      simp only [κ, ← hT, hP, hQ]
    obtain ⟨hPg, hPsub, _, hPall⟩ := sliceAt_some hP
    obtain ⟨hQg, hQsub, _, hQall⟩ := sliceAt_some hQ
    have hfib (p : N) : κ p = k ↔ p.1 ∈ P.carrier ∧ p.2 ∈ Q.carrier := by
      rw [hk']
      constructor
      · intro hκ
        have h1 := congrArg Prod.fst hκ
        have h2 := congrArg (fun q => q.2.1) hκ
        have h3 := congrArg (fun q => q.2.2) hκ
        simp only [κ] at h1 h2 h3
        exact ⟨(sliceAt_some h2).2.2.1, (sliceAt_some h3).2.2.1⟩
      · rintro ⟨h1, h2⟩
        have hr : τ.run (x, p.1) (y, p.2) = T :=
          (run_eq_iff_rect τ x y _ _ T).mpr ⟨hPsub h1, hQsub h2⟩
        simp only [κ, hr]
        exact congrArg (Prod.mk T) (Prod.ext (hPall _ h1) (hQall _ h2))
    let z₀ := wrongBit (τ.out T)
    have hcard : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
    have hmass := abs_lt.mp (nonhit_bound hC₀ hlevel hq D hspec hPg hQg (V x y) hh z₀)
    rw [slice_pair_mass hPg hQg] at hmass
    have hdpos := mul_pos hPg.density_pos hQg.density_pos
    have hlow : 15 / 16 * (density P.carrier * density Q.carrier) ≤
        nullMean (fun U W => ind P.carrier U * ind Q.carrier W *
          plantedLikelihood (V x y) U W z₀) := by
      have h1 : 15 / 16 ≤ nullMean (fun U W => ind P.carrier U * ind Q.carrier W *
          plantedLikelihood (V x y) U W z₀) / (density P.carrier * density Q.carrier) := by
        linarith [hmass.1]
      rwa [le_div_iff₀ hdpos] at h1
    have hind (p : N) (φ : ℝ) : (if κ p = k then φ else 0) =
        ind P.carrier p.1 * ind Q.carrier p.2 * φ := by
      unfold ind
      by_cases h1 : p.1 ∈ P.carrier <;> by_cases h2 : p.2 ∈ Q.carrier <;>
        simp [hfib p, h1, h2]
    have hhsum : (∑ p with κ p = k, h p) ≤
        15 / 32 * ((density P.carrier * density Q.carrier) * Fintype.card N) := by
      have h1 : (∑ p with κ p = k, h p) ≤ ∑ p with κ p = k, (15 / 32 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        simp only [h]
        split_ifs <;> norm_num
      refine h1.trans (le_of_eq ?_)
      rw [← nullMean_ind]
      unfold nullMean
      rw [← mean_prod_type (fun p : N => ind P.carrier p.1 * ind Q.carrier p.2), mean,
        div_mul_cancel₀ _ hcard.ne', Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hind]
      ring
    have hgsum : 1 / 2 * (nullMean (fun U W => ind P.carrier U * ind Q.carrier W *
        plantedLikelihood (V x y) U W z₀) * Fintype.card N) ≤ ∑ p with κ p = k, g p := by
      unfold nullMean
      rw [← mean_prod_type (fun p : N => ind P.carrier p.1 * ind Q.carrier p.2 *
        plantedLikelihood (V x y) p.1 p.2 z₀), mean, div_mul_cancel₀ _ hcard.ne', Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← hind p, mul_ite, mul_zero]
      split_ifs with hκ
      · have hr : τ.run (x, p.1) (y, p.2) = T := by
          have := congrArg Prod.fst (hκ.trans hk')
          exact this
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun z : ZMod 2 =>
          1 / 2 * (plantedLikelihood (V x y) p.1 p.2 z *
            if τ.out (τ.run (x, p.1) (y, p.2)) ≠ decide (z = 1) then (1 : ℝ) else 0))
          (fun z _ => mul_nonneg (by norm_num) (mul_nonneg (hL0 _ _ _) (by
            split_ifs <;> norm_num))) (Finset.mem_univ z₀))
        simp only [hr]
        rw [ite_eq_left (wrongBit_spec (τ.out T)), mul_one]
      · exact le_rfl
    refine hhsum.trans (le_trans ?_ hgsum)
    have h2 := mul_le_mul_of_nonneg_right hlow hcard.le
    linarith
  · have hzero : (∑ p with κ p = k, h p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hκ : κ p = κ p₀ := (Finset.mem_filter.mp hp).2.trans hp₀.symm
      have hn : ¬ NonHit p.1 p.2 := by
        rintro ⟨P, Q, hP, hQ, hh⟩
        apply hnon
        have h2 := congrArg (fun q => q.2.1) hκ
        have h3 := congrArg (fun q => q.2.2) hκ
        exact ⟨P, Q, h2.symm.trans hP, h3.symm.trans hQ, hh⟩
      simp only [h, ite_eq_right hn, mul_zero]
    rw [hzero]
    exact Finset.sum_nonneg fun p _ => hg0 p

/-- The error of the predictor under the planted law. -/
theorem det_error_eq [LinearOrder n] (η : ProbDist (X × Y)) (V : X → Y → Finset n)
    (hV : ∀ x y, (V x y).Nonempty) :
    (∑ p, (plantedLaw η V).pmf p *
      if τ.out (τ.run p.1 p.2) ≠ liftedFunction V hV p then 1 else 0) =
      ∑ xy : X × Y, η.pmf xy * condError τ (V xy.1 xy.2) xy.1 xy.2 := by
  rw [plantedLaw_sum η V (fun p =>
    if τ.out (τ.run p.1 p.2) ≠ liftedFunction V hV p then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun xy _ => congrArg (η.pmf xy * ·) ?_
  refine Finset.sum_congr rfl fun z _ => congrArg (1 / 2 * ·) (congrArg nullMean ?_)
  funext U W
  by_cases hL : plantedLikelihood (V xy.1 xy.2) U W z = 0
  · rw [hL, zero_mul, zero_mul]
  · rw [liftedFunction_of_likelihood_ne_zero V hV xy.1 xy.2 hL]

/-- Lemma 5(b): a predictor of planted error at most `1/3` hits with null probability more than
`1/4`. -/
theorem hit_gt [LinearOrder n] {C₀ : ℝ} (hC₀ : 0 < C₀) (hlevel : LevelConstant C₀)
    (hq : 2 ≤ Fintype.card ι)
    (hspec : 64 * C₀ * ((D + 16 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2))
    (η : ProbDist (X × Y)) (V : X → Y → Finset n) (hV : ∀ x y, (V x y).Nonempty)
    (herr : (∑ p, (plantedLaw η V).pmf p *
      if τ.out (τ.run p.1 p.2) ≠ liftedFunction V hV p then 1 else 0) ≤ 1 / 3) :
    1 / 4 < ∑ xy : X × Y, η.pmf xy * nullProb (RunHit τ V xy.1 xy.2) := by
  rw [det_error_eq] at herr
  have h1 : (∑ xy : X × Y, η.pmf xy * (15 / 32 * (1 - 3 / 256 -
      nullProb (RunHit τ V xy.1 xy.2)))) ≤ 1 / 3 := by
    refine le_trans (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left ?_ (η.nonneg xy)) herr
    refine le_trans ?_ (condError_ge τ hC₀ hlevel hq hspec V xy.1 xy.2)
    have := (discard_lt τ xy.1 xy.2).le
    linarith
  have h2 : (∑ xy : X × Y, η.pmf xy * (15 / 32 * (1 - 3 / 256 -
      nullProb (RunHit τ V xy.1 xy.2)))) = 15 / 32 * (1 - 3 / 256 -
        ∑ xy : X × Y, η.pmf xy * nullProb (RunHit τ V xy.1 xy.2)) := by
    have h3 (xy : X × Y) : η.pmf xy * (15 / 32 * (1 - 3 / 256 -
        nullProb (RunHit τ V xy.1 xy.2))) = 15 / 32 * (1 - 3 / 256) * η.pmf xy -
          15 / 32 * (η.pmf xy * nullProb (RunHit τ V xy.1 xy.2)) := by ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, η.sum_one]
    ring
  have h4 := (scalar_small_error 16 64 le_rfl (by norm_num)).2
  rw [h2] at h1
  linarith

end Predictor

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
