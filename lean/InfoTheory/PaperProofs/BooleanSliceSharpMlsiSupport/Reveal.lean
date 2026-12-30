import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.CondLaw

/-! Random-order revelation: expectations at stage `m`, the KL chain rule, and the exact
variance recursion. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Expectation at stage `m`: the unseen set is a uniformly random `m`-set, independent of the
state drawn from `P`. -/
noncomputable def stageExp (P : ProbDist (SliceOn ι k)) (m : ℕ)
    (Φ : Finset ι → SliceOn ι k → ℝ) : ℝ :=
  (∑ U ∈ powersetCard m univ, ∑ S, P.pmf S * Φ U S) / (Fintype.card ι).choose m

theorem stageExp_mono (P : ProbDist (SliceOn ι k)) (m : ℕ) {Φ Ψ : Finset ι → SliceOn ι k → ℝ}
    (h : ∀ U, U.card = m → ∀ S, Φ U S ≤ Ψ U S) : stageExp P m Φ ≤ stageExp P m Ψ := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (h U (Finset.mem_powersetCard.mp hU).2 S) (P.nonneg S))
    (Nat.cast_nonneg _)

theorem stageExp_congr (P : ProbDist (SliceOn ι k)) (m : ℕ) {Φ Ψ : Finset ι → SliceOn ι k → ℝ}
    (h : ∀ U, U.card = m → ∀ S, Φ U S = Ψ U S) : stageExp P m Φ = stageExp P m Ψ :=
  le_antisymm (stageExp_mono P m fun U hU S => (h U hU S).le)
    (stageExp_mono P m fun U hU S => (h U hU S).ge)

theorem stageExp_add (P : ProbDist (SliceOn ι k)) (m : ℕ) (Φ Ψ : Finset ι → SliceOn ι k → ℝ) :
    stageExp P m (fun U S => Φ U S + Ψ U S) = stageExp P m Φ + stageExp P m Ψ := by
  simp only [stageExp, mul_add, Finset.sum_add_distrib, add_div]

theorem stageExp_const_mul (P : ProbDist (SliceOn ι k)) (m : ℕ) (c : ℝ)
    (Φ : Finset ι → SliceOn ι k → ℝ) :
    stageExp P m (fun U S => c * Φ U S) = c * stageExp P m Φ := by
  simp only [stageExp, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem stageExp_sub (P : ProbDist (SliceOn ι k)) (m : ℕ) (Φ Ψ : Finset ι → SliceOn ι k → ℝ) :
    stageExp P m (fun U S => Φ U S - Ψ U S) = stageExp P m Φ - stageExp P m Ψ := by
  simp only [stageExp, mul_sub, Finset.sum_sub_distrib, sub_div]

theorem stageExp_nonneg (P : ProbDist (SliceOn ι k)) (m : ℕ) {Φ : Finset ι → SliceOn ι k → ℝ}
    (h : ∀ U, U.card = m → ∀ S, 0 ≤ Φ U S) : 0 ≤ stageExp P m Φ :=
  div_nonneg (Finset.sum_nonneg fun U hU => Finset.sum_nonneg fun S _ =>
    mul_nonneg (P.nonneg S) (h U (Finset.mem_powersetCard.mp hU).2 S)) (Nat.cast_nonneg _)

/-- Double counting of pairs (set, element) under removal of the element. -/
theorem sum_powersetCard_erase {m : ℕ} (hm : m < Fintype.card ι) (G : Finset ι → ℝ) :
    ∑ U ∈ powersetCard (m + 1) (univ : Finset ι), ∑ i ∈ U, G (U.erase i) =
      ((Fintype.card ι : ℝ) - m) * ∑ V ∈ powersetCard m (univ : Finset ι), G V := by
  have h1 : ((Fintype.card ι : ℝ) - m) * ∑ V ∈ powersetCard m (univ : Finset ι), G V =
      ∑ V ∈ powersetCard m (univ : Finset ι), ∑ _i ∈ Vᶜ, G V := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, (Finset.mem_powersetCard.mp hV).2,
      Nat.cast_sub hm.le]
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun (p : Sigma fun _ : Finset ι => ι) _ => ⟨p.1.erase p.2, p.2⟩)
    (fun (p : Sigma fun _ : Finset ι => ι) _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl, Finset.mem_erase] at h ⊢
    refine ⟨?_, by simp⟩
    rw [Finset.card_erase_of_mem h.2, h.1, Nat.add_sub_cancel]
  · rintro ⟨V, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at h ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem h.2, h.1], Finset.mem_insert_self _ _⟩
  · rintro ⟨U, i⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨V, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_compl] at h
    simp [Finset.erase_insert h.2]
  · rintro ⟨U, i⟩ _
    rfl

/-- A uniformly random element of a uniformly random `(m+1)`-set may be removed to produce a
uniformly random `m`-set. -/
theorem stageExp_succ (P : ProbDist (SliceOn ι k)) {m : ℕ} (hm : m < Fintype.card ι)
    (Φ : Finset ι → SliceOn ι k → ℝ) :
    stageExp P m Φ =
      stageExp P (m + 1) fun U S => (∑ i ∈ U, Φ (U.erase i) S) / ((m : ℝ) + 1) := by
  have hdc := sum_powersetCard_erase hm fun V => ∑ S, P.pmf S * Φ V S
  have hch : ((Fintype.card ι).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
      (Fintype.card ι).choose m * ((Fintype.card ι : ℝ) - m) := by
    have := Nat.choose_succ_right_eq (Fintype.card ι) m
    have h2 := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast [Nat.cast_sub hm.le] at h2
    exact h2
  have hc0 : ((Fintype.card ι).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm.le).ne'
  have hc1 : ((Fintype.card ι).choose (m + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hsub : ((Fintype.card ι : ℝ) - m) ≠ 0 := by
    have : (m : ℝ) < Fintype.card ι := by exact_mod_cast hm
    linarith
  have e : ∑ U ∈ powersetCard (m + 1) (univ : Finset ι),
      ∑ S, P.pmf S * ((∑ i ∈ U, Φ (U.erase i) S) / ((m : ℝ) + 1)) =
      (∑ U ∈ powersetCard (m + 1) (univ : Finset ι), ∑ i ∈ U, ∑ S, P.pmf S * Φ (U.erase i) S) /
        ((m : ℝ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
    ring
  unfold stageExp
  rw [e, hdc, div_div, mul_comm ((m : ℝ) + 1), hch, mul_comm (((Fintype.card ι).choose m : ℝ)),
    mul_div_mul_left _ _ hsub]

theorem stageExp_classAverage {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s) (m : ℕ)
    (Φ : Finset ι → SliceOn ι k → ℝ) :
    stageExp P m (fun U S => fib U S (fun S' => P.pmf S' * Φ U S') / histMass P U S) =
      stageExp P m Φ := by
  unfold stageExp
  congr 1
  exact Finset.sum_congr rfl fun U _ => sum_mul_classAverage hP U _

/-! ### Conditioning on one more site -/

section step
variable {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s) {U : Finset ι} {S : SliceOn ι k}

/-- Conditional probability that the unseen site `i` is occupied. -/
noncomputable def cx (P : ProbDist (SliceOn ι k)) (U : Finset ι) (S : SliceOn ι k) (i : ι) : ℝ :=
  fib U S (fun S' => if i ∈ S'.val then P.pmf S' else 0) / histMass P U S

/-- Conditional probability that the unseen sites `i` and `j` are both occupied. -/
noncomputable def cxx (P : ProbDist (SliceOn ι k)) (U : Finset ι) (S : SliceOn ι k) (i j : ι) : ℝ :=
  fib U S (fun S' => if i ∈ S'.val ∧ j ∈ S'.val then P.pmf S' else 0) / histMass P U S

theorem agree_erase_iff {S S' S'' : SliceOn ι k} {i : ι} (hi : i ∈ U)
    (h : S'.val \ U = S.val \ U) :
    S''.val \ U.erase i = S'.val \ U.erase i ↔
      S''.val \ U = S.val \ U ∧ (i ∈ S''.val ↔ i ∈ S'.val) := by
  constructor
  · intro h1
    refine ⟨?_, mem_iff_of_agree h1 (Finset.notMem_erase i U)⟩
    rw [← h]
    ext x
    simp only [Finset.mem_sdiff]
    constructor <;> rintro ⟨hx, hxU⟩
    · exact ⟨(mem_iff_of_agree h1 (fun h2 => hxU (Finset.mem_of_mem_erase h2))).mp hx, hxU⟩
    · exact ⟨(mem_iff_of_agree h1 (fun h2 => hxU (Finset.mem_of_mem_erase h2))).mpr hx, hxU⟩
  · rintro ⟨h1, h2⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, not_and, ne_eq]
    by_cases hx : x = i
    · subst hx; simp [h2]
    · by_cases hxU : x ∈ U
      · simp [hx, hxU]
      · simp [hxU, mem_iff_of_agree h1 hxU, mem_iff_of_agree h hxU]

theorem fib_erase_mem {S' : SliceOn ι k} {i : ι} (hi : i ∈ U) (h : S'.val \ U = S.val \ U)
    (hS' : i ∈ S'.val) (f : SliceOn ι k → ℝ) :
    fib (U.erase i) S' f = fib U S fun s => if i ∈ s.val then f s else 0 := by
  unfold fib
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [agree_erase_iff hi h, hS', iff_true]
  split_ifs <;> simp_all

theorem fib_erase_notMem {S' : SliceOn ι k} {i : ι} (hi : i ∈ U) (h : S'.val \ U = S.val \ U)
    (hS' : i ∉ S'.val) (f : SliceOn ι k → ℝ) :
    fib (U.erase i) S' f = fib U S f - fib U S fun s => if i ∈ s.val then f s else 0 := by
  unfold fib
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [agree_erase_iff hi h, hS', iff_false]
  split_ifs <;> simp_all

include hP

theorem cx_mul (i : ι) : cx P U S i * histMass P U S =
    fib U S (fun S' => if i ∈ S'.val then P.pmf S' else 0) :=
  div_mul_cancel₀ _ (histMass_pos hP U S).ne'

theorem cxx_mul (i j : ι) : cxx P U S i j * histMass P U S =
    fib U S (fun S' => if i ∈ S'.val ∧ j ∈ S'.val then P.pmf S' else 0) :=
  div_mul_cancel₀ _ (histMass_pos hP U S).ne'

theorem cx_nonneg (i : ι) : 0 ≤ cx P U S i :=
  div_nonneg (fib_nonneg fun s => by split_ifs; exacts [P.nonneg s, le_rfl])
    (histMass_pos hP U S).le

theorem cx_le_one (i : ι) : cx P U S i ≤ 1 := by
  rw [cx, div_le_one (histMass_pos hP U S), histMass]
  unfold fib
  refine Finset.sum_le_sum fun s _ => ?_
  have := P.nonneg s
  by_cases h1 : s.val \ U = S.val \ U <;> by_cases h2 : i ∈ s.val <;> simp [h1, h2, this]

theorem cxx_le (i j : ι) : 0 ≤ cxx P U S i j ∧ cxx P U S i j ≤ cx P U S i := by
  constructor
  · exact div_nonneg (fib_nonneg fun s => by split_ifs; exacts [P.nonneg s, le_rfl])
      (histMass_pos hP U S).le
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) (histMass_pos hP U S).le
    by_cases h1 : s.val \ U = S.val \ U <;> by_cases h2 : i ∈ s.val <;> by_cases h3 : j ∈ s.val <;>
      simp [h1, h2, h3, P.nonneg s]

/-- If `i` is certainly occupied then the pair probability is the one-site probability. -/
theorem cxx_eq_of_cx_eq_one (i j : ι) (h : cx P U S i = 1) : cxx P U S i j = cx P U S j := by
  have h0 := (histMass_pos hP U S).ne'
  have h1 : fib U S (fun s => if i ∈ s.val then P.pmf s else 0) = fib U S P.pmf := by
    have := cx_mul hP (U := U) (S := S) i
    rw [h, one_mul] at this
    exact this.symm
  have h2 : ∀ s : SliceOn ι k, s.val \ U = S.val \ U → i ∈ s.val := by
    intro s hs
    by_contra hi
    have h3 : fib U S (fun s => if i ∈ s.val then P.pmf s else 0) < fib U S P.pmf := by
      refine Finset.sum_lt_sum (fun t _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
      · have := P.nonneg t
        by_cases h1 : t.val \ U = S.val \ U <;> by_cases h2 : i ∈ t.val <;> simp [h1, h2, this]
      · simp [hs, hi, hP s]
    exact absurd h1 h3.ne
  unfold cxx cx
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.val \ U = S.val \ U
  · simp [hs, h2 s hs]
  · simp [hs]

theorem histMass_erase_mem {S' : SliceOn ι k} {i : ι} (hi : i ∈ U) (h : S'.val \ U = S.val \ U)
    (hS' : i ∈ S'.val) : histMass P (U.erase i) S' = cx P U S i * histMass P U S := by
  rw [histMass, fib_erase_mem hi h hS', cx_mul hP]

theorem histMass_erase_notMem {S' : SliceOn ι k} {i : ι} (hi : i ∈ U)
    (h : S'.val \ U = S.val \ U) (hS' : i ∉ S'.val) :
    histMass P (U.erase i) S' = (1 - cx P U S i) * histMass P U S := by
  rw [histMass, fib_erase_notMem hi h hS', ← cx_mul hP, histMass]; ring

theorem cx_erase_mem {S' : SliceOn ι k} {i : ι} (hi : i ∈ U) (h : S'.val \ U = S.val \ U)
    (hS' : i ∈ S'.val) (j : ι) :
    cx P (U.erase i) S' j = cxx P U S i j / cx P U S i := by
  have h0 := (histMass_pos hP U S).ne'
  rw [cx, histMass_erase_mem hP hi h hS', fib_erase_mem hi h hS']
  have : (fib U S fun s => if i ∈ s.val then (if j ∈ s.val then P.pmf s else 0) else 0) =
      cxx P U S i j * histMass P U S := by
    rw [cxx_mul hP]
    exact congrArg _ (funext fun s => by split_ifs <;> simp_all)
  rw [this, mul_div_mul_right _ _ h0]

theorem cx_erase_notMem {S' : SliceOn ι k} {i : ι} (hi : i ∈ U) (h : S'.val \ U = S.val \ U)
    (hS' : i ∉ S'.val) (j : ι) :
    cx P (U.erase i) S' j = (cx P U S j - cxx P U S i j) / (1 - cx P U S i) := by
  have h0 := (histMass_pos hP U S).ne'
  rw [cx, histMass_erase_notMem hP hi h hS', fib_erase_notMem hi h hS']
  have : (fib U S fun s => if i ∈ s.val then (if j ∈ s.val then P.pmf s else 0) else 0) =
      cxx P U S i j * histMass P U S := by
    rw [cxx_mul hP]
    exact congrArg _ (funext fun s => by split_ifs <;> simp_all)
  rw [this, ← cx_mul hP, ← sub_mul, mul_div_mul_right _ _ h0]

/-- A class average of a function taking one value on `i ∈ S'` and another on `i ∉ S'`. -/
theorem classAverage_two {i : ι} (φ : SliceOn ι k → ℝ) (a b : ℝ)
    (ha : ∀ S' : SliceOn ι k, S'.val \ U = S.val \ U → i ∈ S'.val → φ S' = a)
    (hb : ∀ S' : SliceOn ι k, S'.val \ U = S.val \ U → i ∉ S'.val → φ S' = b) :
    fib U S (fun S' => P.pmf S' * φ S') / histMass P U S =
      cx P U S i * a + (1 - cx P U S i) * b := by
  have h0 := (histMass_pos hP U S).ne'
  rw [div_eq_iff h0]
  have e : fib U S (fun S' => P.pmf S' * φ S') =
      fib U S (fun S' => if i ∈ S'.val then P.pmf S' else 0) * (a - b) + fib U S P.pmf * b := by
    unfold fib
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : s.val \ U = S.val \ U
    · by_cases h2 : i ∈ s.val
      · simp only [h1, h2, if_true, ha s h1 h2]; ring
      · simp only [h1, h2, if_true, if_false, hb s h1 h2]; ring
    · simp [h1]
  rw [e, ← cx_mul hP]
  change _ + histMass P U S * b = _
  ring

end step

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
