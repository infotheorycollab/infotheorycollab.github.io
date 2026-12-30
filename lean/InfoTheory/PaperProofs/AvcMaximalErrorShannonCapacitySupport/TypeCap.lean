import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.PermBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Slice words extracted from the composition-restricted capacity -/

open scoped BigOperators
open Classical Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X : Type*} [Fintype X]

/-- Exponentials beat polynomials, along the naturals. -/
lemma eventually_poly_le_exp (C : ℝ) (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 1) ^ d ≤ Real.exp (κ * n) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop d hκ).def
    (c := 1 / ((|C| + 1) * Real.exp κ)) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_nonneg _), mul_add,
    mul_one, Real.exp_add] at hn
  have h1 : (|C| + 1) * ((n : ℝ) + 1) ^ d ≤ Real.exp (κ * n) := by
    calc (|C| + 1) * ((n : ℝ) + 1) ^ d ≤ (|C| + 1) *
          (1 / ((|C| + 1) * Real.exp κ) * (Real.exp (κ * n) * Real.exp κ)) := by gcongr
      _ = Real.exp (κ * n) := by field_simp
  refine le_trans ?_ h1
  have : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
  gcongr

lemma ballIndep_bddAbove (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) :
    BddAbove { m : ℕ | ∃ C : Finset (Fin k → X),
      IsIndepSet (strongPower G k) C ∧ (∀ x ∈ C, x ∈ typeBall P δ k) ∧ C.card = m } :=
  ⟨Fintype.card (Fin k → X), by rintro _ ⟨C, _, _, rfl⟩; exact Finset.card_le_univ C⟩

lemma exists_ballIndep (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) :
    ∃ C : Finset (Fin k → X), IsIndepSet (strongPower G k) C ∧ (∀ x ∈ C, x ∈ typeBall P δ k) ∧
      C.card = ballIndep G P δ k := by
  have hne : { m : ℕ | ∃ C : Finset (Fin k → X), IsIndepSet (strongPower G k) C ∧
      (∀ x ∈ C, x ∈ typeBall P δ k) ∧ C.card = m }.Nonempty :=
    ⟨0, ∅, by simp [IsIndepSet], by simp, rfl⟩
  exact Nat.sSup_mem hne (ballIndep_bddAbove G P δ k)

lemma card_le_ballIndep {G : SimpleGraph X} {P : ProbDist X} {δ : ℝ} {k : ℕ}
    {C : Finset (Fin k → X)} (h1 : IsIndepSet (strongPower G k) C)
    (h2 : ∀ x ∈ C, x ∈ typeBall P δ k) : C.card ≤ ballIndep G P δ k :=
  le_csSup (ballIndep_bddAbove G P δ k) ⟨C, h1, h2, rfl⟩

lemma ballIndep_le_card (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) :
    ballIndep G P δ k ≤ Fintype.card X ^ k := by
  obtain ⟨C, _, _, h⟩ := exists_ballIndep G P δ k
  rw [← h]
  simpa using Finset.card_le_univ C

/-- Normalised exponent of the restricted independence number. -/
noncomputable def ballRate (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) : ℝ :=
  log2 (ballIndep G P δ k : ℝ) / (k : ℝ)

lemma log2_natCast_nonneg (n : ℕ) : 0 ≤ log2 (n : ℝ) :=
  div_nonneg (Real.log_natCast_nonneg n) (Real.log_nonneg one_le_two)

lemma ballRate_nonneg (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) :
    0 ≤ ballRate G P δ k := div_nonneg (log2_natCast_nonneg _) (Nat.cast_nonneg k)

lemma ballRate_le (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) :
    ballRate G P δ k ≤ log2 (Fintype.card X : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [ballRate] using log2_natCast_nonneg (Fintype.card X)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos (ballIndep G P δ k) with h | h
  · simpa [ballRate, h, log2] using log2_natCast_nonneg (Fintype.card X)
  · unfold ballRate log2
    rw [div_le_iff₀ hk', div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hl.le
    calc Real.log (ballIndep G P δ k) ≤ Real.log ((Fintype.card X : ℝ) ^ k) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast ballIndep_le_card G P δ k)
      _ = _ := by rw [Real.log_pow, mul_comm]

lemma ballRate_bdd (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (ballRate G P δ) :=
  isBoundedUnder_of ⟨_, ballRate_le G P δ⟩

lemma ballRate_cobdd (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (ballRate G P δ) :=
  isCoboundedUnder_le_of_le atTop (x := 0) (ballRate_nonneg G P δ)

lemma limsup_ballRate_nonneg (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) :
    0 ≤ limsup (ballRate G P δ) atTop :=
  le_limsup_of_le (ballRate_bdd G P δ) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact (ballRate_nonneg G P δ n).trans hn

lemma typeCapacity_le_limsup (G : SimpleGraph X) (P : ProbDist X) {δ : ℝ} (hδ : 0 < δ) :
    typeCapacity G P ≤ limsup (ballRate G P δ) atTop :=
  ciInf_le (f := fun δ : { δ : ℝ // 0 < δ } => limsup (ballRate G P δ) atTop)
    ⟨0, by rintro _ ⟨δ, rfl⟩; exact limsup_ballRate_nonneg G P δ⟩ ⟨δ, hδ⟩

lemma typeCapacity_nonneg (G : SimpleGraph X) (P : ProbDist X) : 0 ≤ typeCapacity G P := by
  have : Nonempty { δ : ℝ // 0 < δ } := ⟨⟨1, one_pos⟩⟩
  exact le_ciInf fun δ => limsup_ballRate_nonneg G P δ

/-- An independent set of one exact type. -/
lemma exists_seed (G : SimpleGraph X) (P : ProbDist X) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < typeCapacity G P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (hk : 0 < k) (R₁ : ℝ) (P' : ProbDist X) (A : Finset (Fin k → X)), R < R₁ ∧
      ∑ x, |P'.pmf x - P.pmf x| ≤ δ ∧ (∀ x ∈ A, empiricalType hk x = P') ∧
      IsIndepSet (strongPower G k) A ∧ (2 : ℝ) ^ ((k : ℝ) * R₁) ≤ A.card := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨R', h1, h2⟩ := exists_between hR
  set R₁ := (R + R') / 2 with hR₁
  have hfreq := frequently_lt_of_lt_limsup (ballRate_cobdd G P δ)
    (h2.trans_le (typeCapacity_le_limsup G P hδ))
  have hpoly := eventually_poly_le_exp 1 (Fintype.card X) (κ := (R' - R₁) * Real.log 2)
    (mul_pos (by rw [hR₁]; linarith) hl)
  obtain ⟨k, hk1, hk2, hk⟩ := (hfreq.and_eventually (hpoly.and (eventually_gt_atTop 0))).exists
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C, hC1, hC2, hC3⟩ := exists_ballIndep G P δ k
  have hCpos : 0 < C.card := by
    rw [hC3]
    by_contra h
    have h0 : ballIndep G P δ k = 0 := by omega
    rw [ballRate, h0] at hk1
    simp [log2] at hk1
    linarith
  have hCbig : (2 : ℝ) ^ ((k : ℝ) * R') ≤ C.card := by
    rw [ballRate, lt_div_iff₀ hk', log2, lt_div_iff₀ hl, ← hC3] at hk1
    rw [Real.rpow_def_of_pos two_pos, ← Real.le_log_iff_exp_le (by exact_mod_cast hCpos)]
    nlinarith
  -- pigeonhole over the types
  have hmaps : ∀ x ∈ C, empiricalType hk x ∈ typesSet X hk := fun x _ => by simp [typesSet]
  have hTne : (typesSet X hk).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hCpos
    exact ⟨_, hmaps x hx⟩
  have hTcard : ((typesSet X hk).card : ℝ) ≤ ((k : ℝ) + 1) ^ Fintype.card X := by
    exact_mod_cast card_typesSet_le X hk
  have hTpos : (0 : ℝ) < (typesSet X hk).card := by exact_mod_cast Finset.card_pos.mpr hTne
  obtain ⟨P', _, hP'⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne
    (b := (C.card : ℝ) / (typesSet X hk).card) (by rw [nsmul_eq_mul]; field_simp; exact le_rfl)
  set A := C.filter fun x => empiricalType hk x = P' with hA
  have hAbig : (2 : ℝ) ^ ((k : ℝ) * R₁) ≤ A.card := by
    refine le_trans ?_ hP'
    rw [le_div_iff₀ hTpos]
    calc (2 : ℝ) ^ ((k : ℝ) * R₁) * (typesSet X hk).card
        ≤ (2 : ℝ) ^ ((k : ℝ) * R₁) * Real.exp ((R' - R₁) * Real.log 2 * k) := by
          gcongr
          exact hTcard.trans (by simpa using hk2)
      _ = (2 : ℝ) ^ ((k : ℝ) * R') := by
          rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
          congr 1; ring
      _ ≤ _ := hCbig
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAbig
    exact_mod_cast this
  refine ⟨k, hk, R₁, P', A, by rw [hR₁]; linarith, ?_, fun x hx => (Finset.mem_filter.mp hx).2,
    fun u hu v hv => hC1 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1, hAbig⟩
  obtain ⟨x, hx⟩ := hAne
  have := hC2 x (Finset.mem_filter.mp hx).1
  rw [← (Finset.mem_filter.mp hx).2]
  exact this

/-- Concatenation of `r` words of length `k`. -/
def concat {r k : ℕ} (a : Fin r → Fin k → X) : Fin (r * k) → X :=
  fun i => a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

lemma empiricalType_concat {r k : ℕ} (hk : 0 < k) (hrk : 0 < r * k) (a : Fin r → Fin k → X)
    {P : ProbDist X} (h : ∀ j, empiricalType hk (a j) = P) :
    empiricalType hrk (concat a) = P := by
  have hr : 0 < r := Nat.pos_of_mul_pos_right hrk
  have hcount : ∀ x, (typeCount (concat a) x : ℝ) = ∑ j, (typeCount (a j) x : ℝ) := by
    intro x
    have h1 : (typeCount (concat a) x : ℝ) =
        ∑ i : Fin (r * k), if concat a i = x then (1 : ℝ) else 0 := by
      rw [typeCount_eq_filter, Finset.card_filter]; push_cast; rfl
    have h2 : ∀ j, (typeCount (a j) x : ℝ) = ∑ i : Fin k, if a j i = x then (1 : ℝ) else 0 := by
      intro j; rw [typeCount_eq_filter, Finset.card_filter]; push_cast; rfl
    rw [h1, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [concat, Equiv.symm_apply_apply]
  have hpmf : ∀ x, (empiricalType hrk (concat a)).pmf x = P.pmf x := by
    intro x
    change (typeCount (concat a) x : ℝ) / ((r * k : ℕ) : ℝ) = _
    have h3 : ∀ j, (typeCount (a j) x : ℝ) = k * P.pmf x := by
      intro j
      rw [← h j]
      change _ = (k : ℝ) * ((typeCount (a j) x : ℝ) / (k : ℝ))
      field_simp
    rw [hcount, Finset.sum_congr rfl fun j _ => h3 j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : (r : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  cases hE : empiricalType hrk (concat a)
  cases P
  congr
  funext x
  have := hpmf x
  rw [hE] at this
  exact this

/-- Many equal-type words, pairwise separated at some coordinate, for arbitrarily long blocks. -/
theorem exists_slice_words (G : SimpleGraph X) (P : ProbDist X) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < typeCapacity G P) {δ : ℝ} (hδ : 0 < δ) (m₀ : ℕ) :
    ∃ (m : ℕ) (hm : 0 < m) (w : Fin ⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊ → Fin m → X) (P' : ProbDist X),
      m₀ ≤ m ∧ ∑ x, |P'.pmf x - P.pmf x| ≤ δ ∧ (∀ a, empiricalType hm (w a) = P') ∧
      ∀ a a', a ≠ a' → ∃ i, w a i ≠ w a' i ∧ ¬ G.Adj (w a i) (w a' i) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨k, hk, R₁, P', A, h1, h2, h3, h4, h5⟩ := exists_seed G P hR0 hR hδ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨r, hr1, hr2, hr0⟩ := ((eventually_poly_le_exp 2 0
    (κ := (R₁ - R) * Real.log 2) (mul_pos (by linarith) hl)).and
      ((eventually_ge_atTop m₀).and (eventually_gt_atTop 0))).exists
  have hrk : 0 < r * k := Nat.mul_pos hr0 hk
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hcard : ⌈(2 : ℝ) ^ (((r * k : ℕ) : ℝ) * R)⌉₊ ≤ Fintype.card (Fin r → A) := by
    rw [Nat.ceil_le]
    have hbase : (2 : ℝ) ^ (((r * k : ℕ) : ℝ) * R₁) ≤ (A.card : ℝ) ^ r := by
      calc (2 : ℝ) ^ (((r * k : ℕ) : ℝ) * R₁) = ((2 : ℝ) ^ ((k : ℝ) * R₁)) ^ r := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; push_cast; congr 1; ring
        _ ≤ _ := by gcongr
    have : (2 : ℝ) ^ (((r * k : ℕ) : ℝ) * R) ≤ (2 : ℝ) ^ (((r * k : ℕ) : ℝ) * R₁) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
    simpa using this.trans hbase
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin ⌈(2 : ℝ) ^ (((r * k : ℕ) : ℝ) * R)⌉₊) (β := Fin r → A) (by simpa using hcard)
  refine ⟨r * k, hrk, fun a => concat fun j => (e a j : Fin k → X), P',
    hr2.trans (Nat.le_mul_of_pos_right _ hk), h2,
    fun a => empiricalType_concat hk hrk _ fun j => h3 _ (e a j).2, fun a a' hne => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (e.injective.ne hne)
  have hj' : (e a j : Fin k → X) ≠ e a' j := fun h => hj (Subtype.ext h)
  have hnadj := h4 _ (e a j).2 _ (e a' j).2
  have : ¬ ∀ i, (e a j : Fin k → X) i = (e a' j : Fin k → X) i ∨
      G.Adj ((e a j : Fin k → X) i) ((e a' j : Fin k → X) i) := fun h => hnadj ⟨hj', h⟩
  push Not at this
  obtain ⟨i, hi1, hi2⟩ := this
  exact ⟨finProdFinEquiv (j, i), by simpa [concat] using hi1, by simpa [concat] using hi2⟩

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
