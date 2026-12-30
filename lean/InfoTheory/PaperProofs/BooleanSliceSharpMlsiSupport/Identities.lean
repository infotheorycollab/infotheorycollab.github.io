import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Reveal

/-! Lemma 5(a) and 5(c): the KL chain rule and the telescoping variance identity. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Conditional expectation of a function of the state, given the values of `S` outside `U`. -/
noncomputable def condExp (P : ProbDist (SliceOn ι k)) (U : Finset ι) (S : SliceOn ι k)
    (φ : SliceOn ι k → ℝ) : ℝ :=
  fib U S (fun S' => P.pmf S' * φ S') / histMass P U S

theorem condExp_avg (P : ProbDist (SliceOn ι k)) (U V : Finset ι) (S : SliceOn ι k)
    (φ : ι → SliceOn ι k → ℝ) (c : ℝ) :
    condExp P U S (fun S' => (∑ i ∈ V, φ i S') / c) = (∑ i ∈ V, condExp P U S (φ i)) / c := by
  unfold condExp fib
  rw [← Finset.sum_div, Finset.sum_comm, div_right_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S' _ => ?_
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · simp

section
variable {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s) (U : Finset ι) (S : SliceOn ι k)

theorem siteMass_condLaw' (i : U) : siteMass (condLaw P hP U S) i = cx P U S i :=
  siteMass_condLaw hP U S i

theorem siteCov_condLaw' (i j : U) : siteCov (condLaw P hP U S) i j =
    cxx P U S i j - cx P U S i * cx P U S j := by
  rw [siteCov_condLaw, siteMass_condLaw', siteMass_condLaw']; rfl

theorem marginalKL_condLaw : marginalKL (condLaw P hP U S) =
    ∑ i ∈ U, binaryKL (cx P U S i) (((S.val ∩ U).card : ℝ) / U.card) := by
  unfold marginalKL
  simp_rw [siteMass_condLaw', Fintype.card_coe]
  exact Finset.sum_coe_sort U fun i => binaryKL (cx P U S i) (((S.val ∩ U).card : ℝ) / U.card)

theorem marginalVar_condLaw : marginalVar (condLaw P hP U S) =
    (∑ i ∈ U, (cx P U S i - ((S.val ∩ U).card : ℝ) / U.card) ^ 2) / U.card := by
  unfold marginalVar
  simp_rw [siteMass_condLaw', Fintype.card_coe]
  rw [Finset.sum_coe_sort U fun i => (cx P U S i - ((S.val ∩ U).card : ℝ) / U.card) ^ 2]

include hP in
theorem sum_cx : ∑ i ∈ U, cx P U S i = (S.val ∩ U).card := by
  rw [← sum_siteMass (condLaw P hP U S)]
  simp_rw [siteMass_condLaw']
  exact (Finset.sum_coe_sort U fun i => cx P U S i).symm

theorem covEnergy_condLaw : covEnergy (condLaw P hP U S) =
    (∑ i ∈ U, ∑ j ∈ U.erase i, (cxx P U S i j - cx P U S i * cx P U S j +
      cx P U S i * (1 - cx P U S i) / ((U.card : ℝ) - 1)) ^ 2 /
        (cx P U S i * (1 - cx P U S i))) / ((U.card : ℝ) * ((U.card : ℝ) - 1)) := by
  unfold covEnergy arrayCovEnergy
  simp_rw [siteCov_condLaw', siteMass_condLaw', Fintype.card_coe]
  congr 1
  let f : ι → ι → ℝ := fun i j => (cxx P U S i j - cx P U S i * cx P U S j +
      cx P U S i * (1 - cx P U S i) / ((U.card : ℝ) - 1)) ^ 2 / (cx P U S i * (1 - cx P U S i))
  change ∑ i : U, ∑ j ∈ univ.erase i, f i j = ∑ i ∈ U, ∑ j ∈ U.erase i, f i j
  rw [← Finset.sum_coe_sort U fun i => ∑ j ∈ U.erase i, f i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub i.property,
    Finset.sum_coe_sort U fun j => f i j]

end

/-! ### The chain rule -/

/-- Logarithm of the conditional likelihood of the state relative to the uniform slice. -/
noncomputable def condLogLik (P : ProbDist (SliceOn ι k)) (U : Finset ι) (S : SliceOn ι k) : ℝ :=
  log (P.pmf S * U.card.choose (S.val ∩ U).card / histMass P U S)

theorem card_inter_erase_mem {S : Finset ι} {U : Finset ι} {i : ι} (hi : i ∈ U) (hS : i ∈ S) :
    (S ∩ U.erase i).card + 1 = (S ∩ U).card := by
  have : S ∩ U.erase i = (S ∩ U).erase i := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  rw [this]
  exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hS, hi⟩)

theorem card_inter_erase_notMem {S : Finset ι} {U : Finset ι} {i : ι} (hS : i ∉ S) :
    (S ∩ U.erase i).card = (S ∩ U).card := by
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, fun hx => hS (hx ▸ h.1), h.2⟩

section
variable {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s) {U : Finset ι} (S : SliceOn ι k)
include hP

theorem condExp_logLik_step {m : ℕ} (hU : U.card = m + 1) {i : ι} (hi : i ∈ U) :
    condExp P U S (fun S' => condLogLik P U S' - condLogLik P (U.erase i) S') =
      binaryKL (cx P U S i) (((S.val ∩ U).card : ℝ) / U.card) := by
  set r := (S.val ∩ U).card with hr
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hUe : (U.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hU]; rfl
  have hZ := histMass_pos hP U S
  have hrm : r ≤ m + 1 := hU ▸ Finset.card_le_card Finset.inter_subset_right
  have h := classAverage_two hP (U := U) (S := S) (i := i)
    (fun S' => condLogLik P U S' - condLogLik P (U.erase i) S')
    (log (cx P U S i / ((r : ℝ) / U.card)))
    (log ((1 - cx P U S i) / (1 - (r : ℝ) / U.card))) ?_ ?_
  · exact h
  · intro S' hag hiS
    have hc : 0 < cx P U S i := by
      have := histMass_pos hP (U.erase i) S'
      rw [histMass_erase_mem hP hi hag hiS] at this
      exact pos_of_mul_pos_left this hZ.le
    have h1 := card_inter_erase_mem hi hiS
    rw [card_inter_of_agree hag, ← hr] at h1
    obtain ⟨r', hr'⟩ : ∃ r', (S'.val ∩ U.erase i).card = r' := ⟨_, rfl⟩
    rw [hr'] at h1
    have hch := Nat.add_one_mul_choose_eq m r'
    have hch' : ((m : ℝ) + 1) * m.choose r' = (m + 1).choose r * r := by
      rw [← h1]; exact_mod_cast hch
    have c1 : (0 : ℝ) < m.choose r' := by exact_mod_cast Nat.choose_pos (by omega)
    have c2 : (0 : ℝ) < (m + 1).choose r := by exact_mod_cast Nat.choose_pos hrm
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hPS := hP S'
    unfold condLogLik
    rw [histMass_erase_mem hP hi hag hiS, histMass_congr hag, card_inter_of_agree hag, ← hr, hr',
      hU, hUe, ← log_div (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
    linear_combination (-(1 : ℝ)) * hch'
  · intro S' hag hiS
    have hc : 0 < 1 - cx P U S i := by
      have := histMass_pos hP (U.erase i) S'
      rw [histMass_erase_notMem hP hi hag hiS] at this
      exact pos_of_mul_pos_left this hZ.le
    have h1 : (S'.val ∩ U.erase i).card = r := by
      rw [card_inter_erase_notMem hiS, card_inter_of_agree hag]
    have hrm' : r ≤ m := by
      rw [← h1, ← hUe]; exact Finset.card_le_card Finset.inter_subset_right
    have hch := Nat.choose_mul_succ_eq m r
    have hch' : (m.choose r : ℝ) * ((m : ℝ) + 1) = (m + 1).choose r * ((m : ℝ) + 1 - r) := by
      have h2 := congrArg (Nat.cast : ℕ → ℝ) hch
      push_cast [Nat.cast_sub hrm] at h2
      exact h2
    have c1 : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos hrm'
    have c2 : (0 : ℝ) < (m + 1).choose r := by exact_mod_cast Nat.choose_pos hrm
    have hr0 : (0 : ℝ) < (m : ℝ) + 1 - r := by
      have : (r : ℝ) ≤ m := by exact_mod_cast hrm'
      linarith
    have hPS := hP S'
    unfold condLogLik
    rw [histMass_erase_notMem hP hi hag hiS, histMass_congr hag, card_inter_of_agree hag, ← hr, h1,
      hU, hUe, ← log_div (by positivity) (by positivity)]
    congr 1
    push_cast
    rw [one_sub_div hm1.ne']
    field_simp
    linear_combination (-(1 : ℝ)) * hch'

omit hP in
theorem stageExp_condExp (hP : ∀ s, 0 < P.pmf s) (m : ℕ) (Φ : Finset ι → SliceOn ι k → ℝ) :
    stageExp P m (fun U S => condExp P U S (Φ U)) = stageExp P m Φ :=
  stageExp_classAverage hP m Φ

theorem stage_logLik_step {m : ℕ} (hm : m < Fintype.card ι) :
    stageExp P (m + 1) (condLogLik P) - stageExp P m (condLogLik P) =
      stageExp P (m + 1) fun U S => marginalKL (condLaw P hP U S) / ((m : ℝ) + 1) := by
  rw [stageExp_succ P hm, ← stageExp_sub, ← stageExp_condExp hP (m + 1)]
  refine stageExp_congr P _ fun U hU S => ?_
  have e : (fun S' => condLogLik P U S' - (∑ i ∈ U, condLogLik P (U.erase i) S') / ((m : ℝ) + 1)) =
      fun S' => (∑ i ∈ U, (condLogLik P U S' - condLogLik P (U.erase i) S')) / ((m : ℝ) + 1) := by
    funext S'
    rw [Finset.sum_sub_distrib, Finset.sum_const, hU, nsmul_eq_mul]
    push_cast
    field_simp
  rw [e, condExp_avg, marginalKL_condLaw]
  congr 1
  exact Finset.sum_congr rfl fun i hi => condExp_logLik_step hP S hU hi

theorem stage_logLik_zero : stageExp P 0 (condLogLik P) = 0 := by
  have h : stageExp P 0 (condLogLik P) = stageExp P 0 (fun _ _ => 0) := by
    refine stageExp_congr P 0 fun U hU S => ?_
    rw [Finset.card_eq_zero] at hU
    subst hU
    have : histMass P ∅ S = P.pmf S := by
      unfold histMass fib
      simp only [Finset.sdiff_empty]
      rw [Finset.sum_eq_single S]
      · simp
      · intro b _ hb
        rw [if_neg fun h => hb (Subtype.ext h)]
      · simp
    simp [condLogLik, this, (hP S).ne']
  rw [h]; simp [stageExp]

omit hP in
theorem stageExp_card (Φ : Finset ι → SliceOn ι k → ℝ) :
    stageExp P (Fintype.card ι) Φ = ∑ S, P.pmf S * Φ univ S := by
  unfold stageExp
  rw [show Fintype.card ι = (univ : Finset ι).card from rfl, Finset.powersetCard_self]
  simp

omit hP in
theorem histMass_univ (S : SliceOn ι k) : histMass P univ S = 1 := by
  unfold histMass fib
  have (s : SliceOn ι k) : s.val \ univ = ∅ := by ext; simp
  simp [this, P.sum_one]

theorem card_sliceOn : Fintype.card (SliceOn ι k) = (Fintype.card ι).choose k := by
  have _ := hP
  rw [Fintype.card_finset_len]

theorem stage_logLik_card [Nonempty (SliceOn ι k)] :
    stageExp P (Fintype.card ι) (condLogLik P) = klNats P uniformSlice := by
  rw [stageExp_card, klNats]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [condLogLik, histMass_univ, Finset.inter_univ, S.property, Finset.card_univ, div_one]
  have : (uniformSlice : ProbDist (SliceOn ι k)).pmf S =
      1 / ((Fintype.card ι).choose k : ℝ) := by
    rw [← card_sliceOn hP]; rfl
  rw [this, div_div_eq_mul_div, div_one]

/-- Lemma 5(a), with the vanishing first stage included. -/
theorem kl_chain_rule_range [Nonempty (SliceOn ι k)] :
    klNats P uniformSlice = ∑ m ∈ range (Fintype.card ι),
      stageExp P (m + 1) fun U S => marginalKL (condLaw P hP U S) / ((m : ℝ) + 1) := by
  rw [← stage_logLik_card hP, ← sub_zero (stageExp P _ _), ← stage_logLik_zero hP,
    ← Finset.sum_range_sub fun m => stageExp P m (condLogLik P)]
  exact Finset.sum_congr rfl fun m hm => stage_logLik_step hP (Finset.mem_range.mp hm)

theorem marginalKL_condLaw_one (hU : U.card = 1) : marginalKL (condLaw P hP U S) = 0 := by
  apply marginalKL_forced
  rw [Fintype.card_coe, hU]
  have : (S.val ∩ U).card ≤ 1 := hU ▸ Finset.card_le_card Finset.inter_subset_right
  omega

theorem marginalVar_condLaw_one (hU : U.card = 1) : marginalVar (condLaw P hP U S) = 0 := by
  apply marginalVar_forced
  rw [Fintype.card_coe, hU]
  have : (S.val ∩ U).card ≤ 1 := hU ▸ Finset.card_le_card Finset.inter_subset_right
  omega

/-- Lemma 5(a): the KL chain rule along random-order revelation. -/
theorem kl_chain_rule [Nonempty (SliceOn ι k)] (hn : 1 ≤ Fintype.card ι) :
    klNats P uniformSlice = ∑ m ∈ Icc 2 (Fintype.card ι),
      stageExp P m fun U S => marginalKL (condLaw P hP U S) / m := by
  rw [kl_chain_rule_range hP]
  obtain ⟨n, hn'⟩ := Nat.exists_eq_add_of_le' hn
  rw [hn', Finset.sum_range_succ']
  have h0 : (stageExp P (0 + 1) fun U S =>
      marginalKL (condLaw P hP U S) / (((0 : ℕ) : ℝ) + 1)) = 0 := by
    rw [stageExp_congr P (0 + 1) (Ψ := fun _ _ => 0) fun U hU S => by
      rw [marginalKL_condLaw_one hP S hU, zero_div]]
    simp [stageExp]
  rw [h0, add_zero]
  have hgen (f : ℕ → ℝ) (n : ℕ) : ∑ m ∈ range n, f (m + 2) = ∑ m ∈ Icc 2 (n + 1), f m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact (Finset.sum_Icc_succ_top (by omega) f).symm
  rw [← hgen]
  refine Finset.sum_congr rfl fun m _ => stageExp_congr P _ fun U _ S => ?_
  congr 1
  push_cast
  ring

/-! ### The variance recursion -/

omit hP in
theorem variance_step_algebra {x y c r m : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h0 : x = 0 → c = 0) (h1 : x = 1 → c = y) :
    x * (c / x - (r - 1) / m) ^ 2 + (1 - x) * ((y - c) / (1 - x) - r / m) ^ 2 =
      ((y - r / (m + 1)) + (x - r / (m + 1)) / m) ^ 2 +
        (c - x * y + x * (1 - x) / m) ^ 2 / (x * (1 - x)) := by
  have hm1 : m + 1 ≠ 0 := by linarith
  rcases hx.eq_or_lt with h | h
  · rw [h0 h.symm, ← h]
    field_simp
    ring
  rcases hx1.eq_or_lt with h' | h'
  · rw [h1 h', h']
    simp only [sub_self, zero_mul, add_zero, mul_zero, zero_div, div_zero, div_one, one_mul]
    field_simp
    ring
  · have h2 : 1 - x ≠ 0 := by linarith
    have h3 := h.ne'
    field_simp
    ring

theorem condExp_var_step {m : ℕ} (hm : 1 ≤ m) (hU : U.card = m + 1) {i : ι} (hi : i ∈ U) :
    condExp P U S (fun S' => marginalVar (condLaw P hP (U.erase i) S')) =
      (∑ j ∈ U.erase i, (((cx P U S j - ((S.val ∩ U).card : ℝ) / ((m : ℝ) + 1)) +
        (cx P U S i - ((S.val ∩ U).card : ℝ) / ((m : ℝ) + 1)) / m) ^ 2 +
        (cxx P U S i j - cx P U S i * cx P U S j + cx P U S i * (1 - cx P U S i) / m) ^ 2 /
          (cx P U S i * (1 - cx P U S i)))) / m := by
  set r := (S.val ∩ U).card with hr
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hUe : (U.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hU]; rfl
  have h := classAverage_two hP (U := U) (S := S) (i := i)
    (fun S' => marginalVar (condLaw P hP (U.erase i) S'))
    ((∑ j ∈ U.erase i, (cxx P U S i j / cx P U S i - ((r : ℝ) - 1) / m) ^ 2) / m)
    ((∑ j ∈ U.erase i, ((cx P U S j - cxx P U S i j) / (1 - cx P U S i) - (r : ℝ) / m) ^ 2) / m)
    ?_ ?_
  · refine h.trans ?_
    rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine variance_step_algebra hm0 (cx_nonneg hP i) (cx_le_one hP i) (fun h0 => ?_)
      (cxx_eq_of_cx_eq_one hP i j)
    have := cxx_le hP (U := U) (S := S) i j
    linarith
  · intro S' hag hiS
    have h1 := card_inter_erase_mem hi hiS
    rw [card_inter_of_agree hag, ← hr] at h1
    have h2 : ((S'.val ∩ U.erase i).card : ℝ) = (r : ℝ) - 1 := by rw [← h1]; push_cast; ring
    rw [marginalVar_condLaw, hUe, h2]
    simp_rw [cx_erase_mem hP hi hag hiS]
  · intro S' hag hiS
    have h1 : (S'.val ∩ U.erase i).card = r := by
      rw [card_inter_erase_notMem hiS, card_inter_of_agree hag]
    rw [marginalVar_condLaw, hUe, h1]
    simp_rw [cx_erase_notMem hP hi hag hiS]

omit hP [Fintype ι] in
theorem centered_square_sum (b : ι → ℝ) (hb : ∑ i ∈ U, b i = 0) {m : ℕ} (hm : 1 ≤ m)
    (hU : U.card = m + 1) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, (b j + b i / m) ^ 2 =
      ((m : ℝ) - 1 / m) * ∑ i ∈ U, b i ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h1 (i : ι) (hi : i ∈ U) : ∑ j ∈ U.erase i, (b j + b i / m) ^ 2 =
      ∑ j ∈ U, b j ^ 2 + ((m : ℝ) + 1) * (b i / m) ^ 2 - (b i + b i / m) ^ 2 := by
    rw [Finset.sum_erase_eq_sub hi]
    have : ∑ j ∈ U, (b j + b i / m) ^ 2 =
        ∑ j ∈ U, b j ^ 2 + (2 * (b i / m)) * ∑ j ∈ U, b j + ((m : ℝ) + 1) * (b i / m) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have e : ((m : ℝ) + 1) * (b i / m) ^ 2 = ∑ _j ∈ U, (b i / m) ^ 2 := by
        rw [Finset.sum_const, hU, nsmul_eq_mul]; push_cast; ring
      rw [e, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hb]; ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ i, ∑ j ∈ U, b j ^ 2 + ((m : ℝ) + 1) * (b i / m) ^ 2 - (b i + b i / m) ^ 2 =
      ∑ j ∈ U, b j ^ 2 - (1 + 1 / (m : ℝ)) * b i ^ 2 := fun i => by field_simp; ring
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hU, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Lemma 5(c), one step: `E[B_m | F_{m+1}] = (1 - 1/m²) B_{m+1} + T_{m+1}`. -/
theorem condExp_marginalVar {m : ℕ} (hm : 1 ≤ m) (hU : U.card = m + 1) :
    condExp P U S (fun S' =>
      (∑ i ∈ U, marginalVar (condLaw P hP (U.erase i) S')) / ((m : ℝ) + 1)) =
      (1 - 1 / (m : ℝ) ^ 2) * marginalVar (condLaw P hP U S) + covEnergy (condLaw P hP U S) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [condExp_avg, Finset.sum_congr rfl fun i hi => condExp_var_step hP S hm hU hi,
    ← Finset.sum_div]
  simp_rw [Finset.sum_add_distrib]
  rw [centered_square_sum (fun i => cx P U S i - ((S.val ∩ U).card : ℝ) / ((m : ℝ) + 1)) ?_ hm hU,
    marginalVar_condLaw, covEnergy_condLaw, hU]
  · push_cast
    rw [add_sub_cancel_right]
    generalize ∑ i ∈ U, (cx P U S i - ((S.val ∩ U).card : ℝ) / ((m : ℝ) + 1)) ^ 2 = Q
    generalize ∑ i ∈ U, ∑ j ∈ U.erase i, (cxx P U S i j - cx P U S i * cx P U S j +
      cx P U S i * (1 - cx P U S i) / (m : ℝ)) ^ 2 / (cx P U S i * (1 - cx P U S i)) = R
    field_simp
  · rw [Finset.sum_sub_distrib, sum_cx hP U S, Finset.sum_const, hU, nsmul_eq_mul]
    push_cast
    field_simp
    ring

theorem stage_cov_eq {m : ℕ} (hm : 1 ≤ m) (hmn : m < Fintype.card ι) :
    (stageExp P (m + 1) fun U S => covEnergy (condLaw P hP U S)) =
      (stageExp P m fun U S => marginalVar (condLaw P hP U S)) -
        (stageExp P (m + 1) fun U S => marginalVar (condLaw P hP U S)) +
        (stageExp P (m + 1) fun U S => marginalVar (condLaw P hP U S)) / (m : ℝ) ^ 2 := by
  have h : (stageExp P m fun U S => marginalVar (condLaw P hP U S)) =
      stageExp P (m + 1) fun U S =>
        (1 - 1 / (m : ℝ) ^ 2) * marginalVar (condLaw P hP U S) + covEnergy (condLaw P hP U S) := by
    rw [stageExp_succ P hmn, ← stageExp_condExp hP (m + 1)]
    exact stageExp_congr P _ fun U hU S => condExp_marginalVar hP S hm hU
  rw [h, stageExp_add, stageExp_const_mul]
  ring

/-- Lemma 5(c), the telescoped equality. -/
theorem sum_stage_cov (hn : 1 ≤ Fintype.card ι) :
    ∑ m ∈ Icc 2 (Fintype.card ι), (stageExp P m fun U S => covEnergy (condLaw P hP U S)) =
      -marginalVar P + ∑ m ∈ Icc 2 (Fintype.card ι),
        (stageExp P m fun U S => marginalVar (condLaw P hP U S)) / ((m : ℝ) - 1) ^ 2 := by
  let b : ℕ → ℝ := fun m => stageExp P m fun U S => marginalVar (condLaw P hP U S)
  have hgen (n : ℕ) (hn1 : 1 ≤ n) (hnn : n ≤ Fintype.card ι) :
      ∑ m ∈ Icc 2 n, (stageExp P m fun U S => covEnergy (condLaw P hP U S)) =
        b 1 - b n + ∑ m ∈ Icc 2 n, b m / ((m : ℝ) - 1) ^ 2 := by
    induction n, hn1 using Nat.le_induction with
    | base => simp
    | succ n hn1 ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih (by omega),
        stage_cov_eq hP hn1 (by omega)]
      push_cast
      rw [add_sub_cancel_right]
      ring
  have h1 : b 1 = 0 := by
    change stageExp P 1 _ = 0
    rw [stageExp_congr P 1 (Ψ := fun _ _ => 0) fun U hU S => marginalVar_condLaw_one hP S hU]
    simp [stageExp]
  have hu : b (Fintype.card ι) = marginalVar P := by
    change stageExp P _ _ = _
    rw [stageExp_card]
    have (S : SliceOn ι k) : marginalVar (condLaw P hP univ S) = marginalVar P := by
      have hcx (i : ι) : cx P univ S i = siteMass P i := by
        rw [cx, histMass_univ, div_one]
        unfold fib siteMass
        have (s : SliceOn ι k) : s.val \ univ = ∅ := by ext; simp
        simp [this]
      rw [marginalVar_condLaw, marginalVar]
      simp_rw [hcx, Finset.inter_univ, S.property, Finset.card_univ]
    simp_rw [this, ← Finset.sum_mul, P.sum_one, one_mul]
  rw [hgen _ hn le_rfl, h1, hu, zero_sub]

end

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
