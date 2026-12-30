import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Tail
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.InnerCode

/-!
# Converse

A jammer may randomise its state letters independently, so a code with maximal error at most `ε`
has error at most `ε` on every product of rows taken from the row hulls.  If `ε < 1/2`, equal-type
codewords are pairwise separated (else two of them could be given the same output law), and their
number is at most `2^{n(I(P,V)+γ)}` for every row selection `V`.
-/

open scoped BigOperators Topology
open Classical Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

lemma mem_rowHull_iff {W : AVC S X Y} {x : X} {v : Y → ℝ} (hv : v ∈ rowHull W x) :
    ∃ q : S → ℝ, (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 ∧ ∀ y, v y = ∑ s, q s * (W s).trans x y := by
  have hsub : rowHull W x ⊆
      { v | ∃ q : S → ℝ, (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 ∧ ∀ y, v y = ∑ s, q s * (W s).trans x y } := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨fun s' => if s' = s then 1 else 0, fun s' => by dsimp only; split_ifs <;> norm_num,
        by simp, fun y => by simp⟩
    · rintro v ⟨q, h0, h1, h2⟩ v' ⟨q', h0', h1', h2'⟩ a b ha hb hab
      refine ⟨fun s => a * q s + b * q' s, fun s =>
        add_nonneg (mul_nonneg ha (h0 s)) (mul_nonneg hb (h0' s)), ?_, fun y => ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1']; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h2', add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  exact hsub hv

/-- Letterwise randomisation of the states does not increase the maximal error. -/
lemma error_mixture (W : AVC S X Y) {n M : ℕ} {enc : Fin M → Fin n → X}
    {dec : (Fin n → Y) → Fin M} {ε : ℝ} (m : Fin M)
    (h : ∀ s, avcMsgStateError W n M enc dec m s ≤ ε) (v : Fin n → Y → ℝ)
    (hv : ∀ i, v i ∈ rowHull W (enc m i)) :
    ∑ y : Fin n → Y, (if dec y ≠ m then ∏ i, v i (y i) else 0) ≤ ε := by
  choose q hq0 hq1 hq using fun i => mem_rowHull_iff (hv i)
  have hprod : ∀ y : Fin n → Y, ∏ i, v i (y i) =
      ∑ s : Fin n → S, (∏ i, q i (s i)) * ∏ i, (W (s i)).trans (enc m i) (y i) := by
    intro y
    simp only [hq]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.prod_mul_distrib
  have hq1' : ∑ s : Fin n → S, ∏ i, q i (s i) = 1 := by
    rw [← Fintype.prod_sum]; simp [hq1]
  calc ∑ y : Fin n → Y, (if dec y ≠ m then ∏ i, v i (y i) else 0)
      = ∑ s : Fin n → S, (∏ i, q i (s i)) * avcMsgStateError W n M enc dec m s := by
        simp only [avcMsgStateError, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hd : dec y = m
        · simp [hd]
        · simp [hd, hprod]
    _ ≤ ∑ s : Fin n → S, (∏ i, q i (s i)) * ε :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s)
          (Finset.prod_nonneg fun i _ => hq0 i _)
    _ = ε := by rw [← Finset.sum_mul, hq1', one_mul]

/-- Codewords of a code with error below one half are pairwise separated. -/
lemma codewords_separated (W : AVC S X Y) {n M : ℕ} {enc : Fin M → Fin n → X}
    {dec : (Fin n → Y) → Fin M} {ε : ℝ} (hε : ε < 1 / 2)
    (h : ∀ m s, avcMsgStateError W n M enc dec m s ≤ ε) [Nonempty S] {m m' : Fin M} (hne : m ≠ m') :
    ∃ i, enc m i ≠ enc m' i ∧ ¬ (hullGraph W).Adj (enc m i) (enc m' i) := by
  by_contra hcon
  push Not at hcon
  have hcommon : ∀ i, ∃ v, v ∈ rowHull W (enc m i) ∧ v ∈ rowHull W (enc m' i) := by
    intro i
    by_cases he : enc m i = enc m' i
    · exact ⟨_, row_mem_rowHull W (Classical.arbitrary S) _, he ▸ row_mem_rowHull W _ _⟩
    · obtain ⟨v, hv⟩ := (hcon i he).2
      exact ⟨v, hv.1, hv.2⟩
  choose v hv hv' using hcommon
  have h1 := error_mixture W m (h m) v hv
  have h2 := error_mixture W m' (h m') v hv'
  have hsum : ∑ y : Fin n → Y, ∏ i, v i (y i) = 1 := by
    rw [← Fintype.prod_sum]
    simp [(rowHull_prob (hv _)).2]
  have h3 : ∑ y : Fin n → Y, ∏ i, v i (y i) ≤
      ∑ y : Fin n → Y, (if dec y ≠ m then ∏ i, v i (y i) else 0) +
      ∑ y : Fin n → Y, (if dec y ≠ m' then ∏ i, v i (y i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 : 0 ≤ ∏ i, v i (y i) := Finset.prod_nonneg fun i _ => (rowHull_prob (hv i)).1 _
    by_cases hd : dec y = m
    · have : dec y ≠ m' := fun h => hne (hd.symm.trans h)
      simp [hd, hne]
    · simp only [ne_eq, hd, not_false_eq_true, ite_true]
      split_ifs <;> linarith
  linarith

/-- Shifting all entries changes the information little, uniformly. -/
lemma infoNat_shift_le (P : ProbDist X) {V : X → Y → ℝ} (h0 : ∀ x y, 0 ≤ V x y)
    (h1 : ∀ x y, V x y ≤ 1) {e κ : ℝ}
    (hshift : ∀ v ∈ Set.Icc (0 : ℝ) 1, |Real.negMulLog (v + e) - Real.negMulLog v| ≤ κ) :
    infoNat P (fun x y => V x y + e) ≤ infoNat P V + 2 * (Fintype.card Y : ℝ) * κ := by
  have hQ : ∀ y, ∑ x, P.pmf x * (V x y + e) = ∑ x, P.pmf x * V x y + e := fun y => by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  have hQ0 : ∀ y, 0 ≤ ∑ x, P.pmf x * V x y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h0 x y)
  have hQ1 : ∀ y, ∑ x, P.pmf x * V x y ≤ 1 := fun y => by
    rw [← P.sum_one]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (P.nonneg x) (h1 x y)
  have e1 : ∑ y, Real.negMulLog (∑ x, P.pmf x * (V x y + e)) ≤
      ∑ y, Real.negMulLog (∑ x, P.pmf x * V x y) + (Fintype.card Y : ℝ) * κ := by
    have : (Fintype.card Y : ℝ) * κ = ∑ _y : Y, κ := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [hQ]
    linarith [(abs_le.mp (hshift _ ⟨hQ0 y, hQ1 y⟩)).2]
  have e2 : ∑ x, P.pmf x * ∑ y, Real.negMulLog (V x y) - (Fintype.card Y : ℝ) * κ ≤
      ∑ x, P.pmf x * ∑ y, Real.negMulLog (V x y + e) := by
    have : (Fintype.card Y : ℝ) * κ = ∑ x, P.pmf x * ∑ _y : Y, κ := by
      rw [← Finset.sum_mul, P.sum_one, one_mul]; simp
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (P.nonneg x)
    linarith [(abs_le.mp (hshift _ ⟨h0 x y, h1 x y⟩)).1]
  unfold infoNat
  linarith

/-- Strong converse for equal-type words over one memoryless channel, with uniform constants. -/
theorem equal_type_converse (X Y : Type*) [Fintype X] [Fintype Y] {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n) (M : ℕ) (A : Finset (Fin M))
      (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M) (P : ProbDist X) (V : X → Y → ℝ)
      (ε : ℝ), (∀ x y, 0 ≤ V x y) → (∀ x, ∑ y, V x y = 1) →
      (∀ m ∈ A, empiricalType hn (enc m) = P) →
      (∀ m ∈ A, ∑ y : Fin n → Y, (if dec y ≠ m then ∏ i, V (enc m i) (y i) else 0) ≤ ε) →
      (A.card : ℝ) * (1 - ε - Real.exp (-(c * n))) ≤ Real.exp (n * (infoNat P V + γ)) := by
  set y₀ : ℝ := (Fintype.card Y : ℝ) with hy₀
  have hy0 : 0 ≤ y₀ := Nat.cast_nonneg _
  set κ := min 1 (γ / (5 * y₀ + 1)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκγ : (5 * y₀ + 1) * κ ≤ γ := by
    have : κ ≤ γ / (5 * y₀ + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨e, he0, he1, heκ, hshift⟩ := exists_shift hκ0
  set c₀ := Real.log 2 - Real.log e with hc₀
  have hloge : Real.log e ≤ 0 := Real.log_nonpos he0.le he1
  have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc₀0 : 1 / 2 ≤ c₀ := by linarith
  have hc₀pos : 0 < c₀ := by linarith
  have hec : e * c₀ ≤ 2 * κ := by
    have h0 := (abs_le.mp (hshift 0 ⟨le_rfl, zero_le_one⟩)).2
    rw [zero_add, Real.negMulLog_zero, sub_zero, Real.negMulLog] at h0
    rw [hc₀]; nlinarith [mul_le_mul_of_nonneg_left hl2' he0.le]
  refine ⟨κ ^ 2 / (16 * c₀ ^ 2), by positivity,
    fun n hn M A enc dec P V ε hV0 hV1 htype herr => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hVle : ∀ x y, V x y ≤ 1 := fun x y => by
    rw [← hV1 x]; exact Finset.single_le_sum (fun y _ => hV0 x y) (Finset.mem_univ y)
  set U : X → Y → ℝ := fun x y => V x y + e with hU
  set Q : Y → ℝ := fun y => ∑ x, P.pmf x * U x y with hQ
  have hQeq : ∀ y, Q y = ∑ x, P.pmf x * V x y + e := fun y => by
    simp only [hQ, hU, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  have hQle : ∀ y, ∑ x, P.pmf x * V x y ≤ 1 := fun y => by
    rw [← P.sum_one]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (P.nonneg x) (hVle x y)
  have hQge : ∀ y, 0 ≤ ∑ x, P.pmf x * V x y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hV0 x y)
  have hUe : ∀ x y, e ≤ U x y := fun x y => by simp only [hU]; linarith [hV0 x y]
  have hU2 : ∀ x y, U x y ≤ 2 := fun x y => by simp only [hU]; linarith [hVle x y]
  have hQe : ∀ y, e ≤ Q y := fun y => by rw [hQeq]; linarith [hQge y]
  have hQ2 : ∀ y, Q y ≤ 2 := fun y => by rw [hQeq]; linarith [hQle y]
  have hUpos : ∀ x y, 0 < U x y := fun x y => he0.trans_le (hUe x y)
  have hQpos : ∀ y, 0 < Q y := fun y => he0.trans_le (hQe y)
  set f : X → Y → ℝ := fun x y => Real.log (U x y) - Real.log (Q y) with hf
  have hfc : ∀ x y, |f x y| ≤ c₀ := fun x y => by
    have a1 := Real.log_le_log he0 (hUe x y)
    have a2 := Real.log_le_log (hUpos x y) (hU2 x y)
    have a3 := Real.log_le_log he0 (hQe y)
    have a4 := Real.log_le_log (hQpos y) (hQ2 y)
    rw [abs_le]; simp only [hf, hc₀]; constructor <;> linarith
  -- mean of the score
  have hmean : ∑ x, P.pmf x * ∑ y, V x y * f x y ≤ infoNat P V + 4 * y₀ * κ := by
    have h1 : ∑ x, P.pmf x * ∑ y, V x y * f x y =
        infoNat P U - ∑ x, ∑ y, P.pmf x * (e * f x y) := by
      rw [infoNat_eq_score, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hf, hU, hQ]; ring
    have h2 : -(2 * y₀ * κ) ≤ ∑ x, ∑ y, P.pmf x * (e * f x y) := by
      have h3 : -(2 * y₀ * κ) = ∑ x, ∑ _y : Y, P.pmf x * (-(2 * κ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← Finset.mul_sum, ← Finset.sum_mul, P.sum_one]; ring
      rw [h3]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (P.nonneg x)
      have := mul_le_mul_of_nonneg_left (abs_le.mp (hfc x y)).1 he0.le
      linarith
    have h4 := infoNat_shift_le P hV0 hVle hshift
    rw [h1]
    change infoNat P U ≤ _ at h4
    linarith
  set I₀ := infoNat P V + 4 * y₀ * κ with hI₀
  set T := (n : ℝ) * I₀ + κ * n with hT
  have hPU : ∀ y : Fin n → Y, 0 ≤ ∏ i, Q (y i) := fun y => Finset.prod_nonneg fun i _ => (hQpos _).le
  -- one message
  have hone : ∀ m ∈ A, 1 - ε - Real.exp (-(κ ^ 2 / (16 * c₀ ^ 2) * n)) ≤
      Real.exp T * ∑ y : Fin n → Y, (if dec y = m then ∏ i, Q (y i) else 0) := by
    intro m hm
    have hVp : ∀ y : Fin n → Y, 0 ≤ ∏ i, V (enc m i) (y i) := fun y =>
      Finset.prod_nonneg fun i _ => hV0 _ _
    have hVs : ∑ y : Fin n → Y, ∏ i, V (enc m i) (y i) = 1 := by
      rw [← Fintype.prod_sum (fun i o => V (enc m i) o)]; simp [hV1]
    have htail := prod_tail (fun i y => V (enc m i) y) (fun i y => -f (enc m i) y)
      (fun i y => hV0 _ _) (fun i => hV1 _) hc₀pos (fun i y => by rw [abs_neg]; exact hfc _ _)
      hκ0 (by linarith) (A := -((n : ℝ) * I₀)) (by
        have h1 := sum_letters_eq hn (enc m) fun x => ∑ y, V x y * f x y
        rw [htype m hm] at h1
        have h2 : ∑ i, ∑ b, V (enc m i) b * -f (enc m i) b = -∑ i, ∑ b, V (enc m i) b * f (enc m i) b := by
          simp only [mul_neg, Finset.sum_neg_distrib]
        rw [h2, h1]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hmean hn'.le))
    rw [Fintype.card_fin] at htail
    have hpt : ∀ y : Fin n → Y, ∏ i, V (enc m i) (y i) ≤
        (if dec y ≠ m then ∏ i, V (enc m i) (y i) else 0) +
        (if ∑ i, -f (enc m i) (y i) ≤ -((n : ℝ) * I₀) - κ * n then
          ∏ i, V (enc m i) (y i) else 0) +
        Real.exp T * (if dec y = m then ∏ i, Q (y i) else 0) := by
      intro y
      by_cases hd : dec y = m
      · by_cases hs : ∑ i, -f (enc m i) (y i) ≤ -((n : ℝ) * I₀) - κ * n
        · simp only [hd, hs, ne_eq, not_true, ite_false, ite_true, zero_add]
          linarith [mul_nonneg (Real.exp_nonneg T) (hPU y)]
        · simp only [hd, hs, ne_eq, not_true, ite_false, ite_true, zero_add]
          rw [Finset.sum_neg_distrib] at hs
          have hs' : ∑ i, f (enc m i) (y i) ≤ T := by rw [hT]; linarith [not_le.mp hs]
          calc ∏ i, V (enc m i) (y i) ≤ ∏ i, (Real.exp (f (enc m i) (y i)) * Q (y i)) := by
                refine Finset.prod_le_prod₀ (fun i _ => hV0 _ _) fun i _ => ?_
                have : Real.exp (f (enc m i) (y i)) * Q (y i) = U (enc m i) (y i) := by
                  simp only [hf]
                  rw [Real.exp_sub, Real.exp_log (hUpos _ _), Real.exp_log (hQpos _)]
                  field_simp [(hQpos (y i)).ne']
                rw [this]; simp only [hU]; linarith
            _ = Real.exp (∑ i, f (enc m i) (y i)) * ∏ i, Q (y i) := by
                rw [Finset.prod_mul_distrib, Real.exp_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs') (hPU y)
      · simp only [hd, ne_eq, not_false_eq_true, ite_true, ite_false, mul_zero, add_zero]
        split_ifs <;> linarith [hVp y]
    have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
    rw [hVs, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have := herr m hm
    have e1 : κ ^ 2 / (16 * c₀ ^ 2) * n = κ ^ 2 * n / (16 * c₀ ^ 2) := by ring
    rw [e1]
    linarith
  have hQsum : ∑ y : Fin n → Y, ∏ i, Q (y i) ≤ Real.exp (n * (y₀ * κ)) := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) o => Q o), Real.exp_nat_mul]
    have : ∑ o, Q o ≤ Real.exp (y₀ * κ) := by
      have h1 : ∑ o, Q o = 1 + y₀ * e := by
        simp only [hQeq, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hV1, mul_one, P.sum_one]
        simp [hy₀]
      rw [h1]
      have : y₀ * e ≤ y₀ * κ := by gcongr
      linarith [Real.add_one_le_exp (y₀ * κ)]
    calc _ = (∑ o, Q o) ^ n := by simp
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => (hQpos o).le) this n
  calc (A.card : ℝ) * (1 - ε - Real.exp (-(κ ^ 2 / (16 * c₀ ^ 2) * n)))
      = ∑ _m ∈ A, (1 - ε - Real.exp (-(κ ^ 2 / (16 * c₀ ^ 2) * n))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ A, Real.exp T * ∑ y : Fin n → Y, (if dec y = m then ∏ i, Q (y i) else 0) :=
        Finset.sum_le_sum hone
    _ = Real.exp T * ∑ y : Fin n → Y, ∑ m ∈ A, (if dec y = m then ∏ i, Q (y i) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ Real.exp T * ∑ y : Fin n → Y, ∏ i, Q (y i) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (Real.exp_nonneg _)
        rw [Finset.sum_ite_eq]
        split_ifs; exacts [le_rfl, hPU y]
    _ ≤ Real.exp T * Real.exp (n * (y₀ * κ)) := by gcongr
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : (n : ℝ) * ((5 * y₀ + 1) * κ) ≤ n * γ := by gcongr
        rw [hT, hI₀]; nlinarith

/-- Codes of length `n` with maximal error at most `ε` and at least `2^{nR}/2` messages. -/
def HasCode (W : AVC S X Y) (ε R : ℝ) (n : ℕ) : Prop :=
  ∃ (M : ℕ) (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
    (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ M ∧ ∀ m s, avcMsgStateError W n M enc dec m s ≤ ε

/-- Largest group of equal-type codewords. -/
lemma exists_type_group [Nonempty X] {n M : ℕ} (hn : 0 < n) (enc : Fin M → Fin n → X) :
    ∃ (P : ProbDist X) (A : Finset (Fin M)), (∀ m ∈ A, empiricalType hn (enc m) = P) ∧
      (M : ℝ) ≤ A.card * ((n : ℝ) + 1) ^ Fintype.card X := by
  have hmaps : ∀ m ∈ (Finset.univ : Finset (Fin M)), empiricalType hn (enc m) ∈ typesSet X hn :=
    fun m _ => by simp [typesSet]
  have hTne : (typesSet X hn).Nonempty :=
    ⟨empiricalType hn fun _ => Classical.arbitrary X, by simp [typesSet]⟩
  have hTpos : (0 : ℝ) < (typesSet X hn).card := by exact_mod_cast Finset.card_pos.mpr hTne
  have hTcard : ((typesSet X hn).card : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card X := by
    exact_mod_cast card_typesSet_le X hn
  obtain ⟨P, _, hP⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne
    (b := (M : ℝ) / (typesSet X hn).card) (by rw [nsmul_eq_mul]; simp; field_simp; exact le_rfl)
  refine ⟨P, Finset.univ.filter fun m => empiricalType hn (enc m) = P, fun m hm => (Finset.mem_filter.mp hm).2, ?_⟩
  rw [div_le_iff₀ hTpos] at hP
  exact hP.trans (by gcongr)

/-- **Converse**, with attainment: rates supported infinitely often at error `ε < 1/2` are bounded
by the Csiszár–Körner value of one input law. -/
theorem converse [Nonempty S] [Nonempty X] (W : AVC S X Y) {ε R : ℝ} (hε : ε < 1 / 2)
    (hR0 : 0 ≤ R) (h : ∀ R' < R, ∃ᶠ n in atTop, HasCode W ε R' n) :
    ∃ P : ProbDist X, R ≤ ckValue W P := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep : ∀ j : ℕ, ∃ (n : ℕ) (hn : 0 < n) (M : ℕ) (enc : Fin M → Fin n → X)
      (dec : (Fin n → Y) → Fin M) (P : ProbDist X) (A : Finset (Fin M)), j ≤ n ∧
      (∀ m s, avcMsgStateError W n M enc dec m s ≤ ε) ∧
      (∀ m ∈ A, empiricalType hn (enc m) = P) ∧
      (2 : ℝ) ^ ((n : ℝ) * (R - 1 / ((j : ℝ) + 1))) / 2 ≤
        A.card * ((n : ℝ) + 1) ^ Fintype.card X := by
    intro j
    obtain ⟨n, hc, hn⟩ := ((h (R - 1 / ((j : ℝ) + 1)) (by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith)).and_eventually (eventually_ge_atTop (j + 1))).exists
    obtain ⟨M, enc, dec, hM, herr⟩ := hc
    have hn0 : 0 < n := by omega
    obtain ⟨P, A, hA1, hA2⟩ := exists_type_group hn0 enc
    exact ⟨n, hn0, M, enc, dec, P, A, by omega, herr, hA1, hM.trans hA2⟩
  choose n hn M enc dec Pt A hjn herr htype hcard using hstep
  obtain ⟨p, hp, φ, hφ, hlim⟩ := (isCompact_stdSimplex ℝ X).tendsto_subseq
    (x := fun j => (Pt j).pmf) (fun j => ⟨(Pt j).nonneg, (Pt j).sum_one⟩)
  let P : ProbDist X := ⟨p, hp.1, hp.2⟩
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hnt : Tendsto (fun j => n (φ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => hjn (φ j)) hφt
  -- size of the groups
  have hbig : ∀ γ > 0, ∀ᶠ j in atTop,
      Real.exp (n (φ j) * (R * Real.log 2 - γ)) ≤ (A (φ j)).card := by
    intro γ hγ
    have e1 := hnt.eventually (eventually_poly_le_exp 2 (Fintype.card X) (half_pos hγ))
    have e2 : ∀ᶠ j in atTop, Real.log 2 / (((φ j : ℕ) : ℝ) + 1) ≤ γ / 2 := by
      have : ∀ᶠ k : ℕ in atTop, Real.log 2 / ((k : ℝ) + 1) ≤ γ / 2 := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * Real.log 2 / γ)]
          with k hk
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hγ] at hk
        nlinarith
      exact hφt.eventually this
    filter_upwards [e1, e2] with j h1 h2
    set N := n (φ j)
    have hc := hcard (φ j)
    have hpoly : (0 : ℝ) < ((N : ℝ) + 1) ^ Fintype.card X := by positivity
    have h3 : Real.exp (N * (R * Real.log 2 - γ / 2)) ≤
        (2 : ℝ) ^ ((N : ℝ) * (R - 1 / (((φ j : ℕ) : ℝ) + 1))) := by
      rw [Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.mpr ?_
      have h4 : (N : ℝ) * (Real.log 2 / (((φ j : ℕ) : ℝ) + 1)) ≤ N * (γ / 2) := by gcongr
      calc (N : ℝ) * (R * Real.log 2 - γ / 2) ≤
            N * (R * Real.log 2) - N * (Real.log 2 / (((φ j : ℕ) : ℝ) + 1)) := by linarith
        _ = _ := by ring
    refine le_of_mul_le_mul_right ?_ hpoly
    refine le_trans ?_ hc
    rw [le_div_iff₀ two_pos]
    calc Real.exp (N * (R * Real.log 2 - γ)) * ((N : ℝ) + 1) ^ Fintype.card X * 2
        = Real.exp (N * (R * Real.log 2 - γ)) * (2 * ((N : ℝ) + 1) ^ Fintype.card X) := by ring
      _ ≤ Real.exp (N * (R * Real.log 2 - γ)) * Real.exp (γ / 2 * N) := by gcongr
      _ = Real.exp (N * (R * Real.log 2 - γ / 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h3
  refine ⟨P, le_min ?_ ?_⟩
  · -- information bound
    have hinfo : ∀ V : X → Y → ℝ, (∀ x, V x ∈ rowHull W x) → R * Real.log 2 ≤ infoNat P V := by
      intro V hV
      have hcont : Continuous fun q : X → ℝ =>
          ∑ y, Real.negMulLog (∑ x, q x * V x y) - ∑ x, q x * ∑ y, Real.negMulLog (V x y) := by
        refine Continuous.sub ?_ (continuous_finsetSum _ fun x _ =>
          (continuous_apply x).mul continuous_const)
        exact continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp
          (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)
      have hconv : Tendsto (fun j => infoNat (Pt (φ j)) V) atTop (𝓝 (infoNat P V)) :=
        (hcont.tendsto p).comp hlim
      refine le_of_forall_pos_le_add fun γ' hγ' => ?_
      set γ := γ' / 3 with hγdef
      have hγ : 0 < γ := by positivity
      obtain ⟨c, hc0, hc⟩ := equal_type_converse X Y hγ
      have e1 := hnt.eventually (eventually_poly_le_exp 4 0 hc0)
      have e2 := hnt.eventually (eventually_poly_le_exp 4 0 hγ)
      have hev : ∀ᶠ j in atTop, R * Real.log 2 ≤ infoNat (Pt (φ j)) V + 3 * γ := by
        filter_upwards [e1, e2, hbig γ hγ] with j h1 h2 h3
        set N := n (φ j)
        have hN : (0 : ℝ) < N := by exact_mod_cast hn (φ j)
        rw [pow_zero, mul_one] at h1 h2
        have h4 := hc N (hn (φ j)) _ (A (φ j)) (enc (φ j)) (dec (φ j)) (Pt (φ j)) V ε
          (fun x => (rowHull_prob (hV x)).1) (fun x => (rowHull_prob (hV x)).2) (htype (φ j))
          (fun m _ => error_mixture W m (herr (φ j) m) (fun i => V (enc (φ j) m i)) fun i => hV _)
        have h5 : Real.exp (-(c * N)) ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using h1
        have h6 : Real.exp (N * (R * Real.log 2 - γ)) * (1 / 4) ≤
            Real.exp (N * (infoNat (Pt (φ j)) V + γ)) := by
          refine le_trans ?_ h4
          exact mul_le_mul h3 (by linarith) (by norm_num) (Nat.cast_nonneg _)
        have h7 : Real.exp (N * (R * Real.log 2 - γ)) ≤
            Real.exp (N * (infoNat (Pt (φ j)) V + 2 * γ)) := by
          calc _ ≤ 4 * Real.exp (N * (infoNat (Pt (φ j)) V + γ)) := by linarith
            _ ≤ Real.exp (γ * N) * Real.exp (N * (infoNat (Pt (φ j)) V + γ)) := by gcongr
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
        have h8 := le_of_mul_le_mul_left (Real.exp_le_exp.mp h7) hN
        linarith
      have := ge_of_tendsto (hconv.add_const (3 * γ)) hev
      rw [hγdef] at this
      linarith
    refine le_csInf ⟨_, ⟨fun x y => (W (Classical.arbitrary S)).trans x y,
      (W (Classical.arbitrary S)).nonneg, (W (Classical.arbitrary S)).sum_one⟩,
      fun x => row_mem_rowHull W _ x, rfl⟩ ?_
    rintro _ ⟨V, hV, rfl⟩
    have := hinfo V.trans hV
    rw [← mutualInfo_joint_mul_log] at this
    exact le_of_mul_le_mul_right this hl
  · -- graph bound
    haveI : Nonempty { δ : ℝ // 0 < δ } := ⟨⟨1, one_pos⟩⟩
    refine le_ciInf fun δ => ?_
    change R ≤ limsup (ballRate (hullGraph W) P δ) atTop
    have hclose : ∀ᶠ j in atTop, ∑ x, |(Pt (φ j)).pmf x - p x| ≤ δ := by
      have hcont : Continuous fun q : X → ℝ => ∑ x, |q x - p x| := by fun_prop
      have := (hcont.tendsto p).comp hlim
      simp only [sub_self, abs_zero, Finset.sum_const_zero] at this
      exact (this.eventually (gt_mem_nhds δ.2)).mono fun j hj => le_of_lt hj
    refine le_of_forall_pos_le_add fun γ' hγ' => ?_
    have hγ : 0 < γ' * Real.log 2 := mul_pos hγ' hl
    have hfreq : ∃ᶠ k in atTop, R - γ' ≤ ballRate (hullGraph W) P δ k := by
      refine hnt.frequently (Eventually.frequently ?_)
      filter_upwards [hclose, hbig _ hγ] with j h1 h2
      set N := n (φ j)
      have hN : (0 : ℝ) < N := by exact_mod_cast hn (φ j)
      have hinj : Set.InjOn (enc (φ j)) (A (φ j)) := by
        intro m _ m' _ he
        by_contra hne
        obtain ⟨i, hi, _⟩ := codewords_separated W hε (herr (φ j)) hne
        exact hi (congrFun he i)
      have hle := card_le_ballIndep (G := hullGraph W) (P := P) (δ := (δ : ℝ))
        (C := (A (φ j)).image (enc (φ j))) (by
          intro u hu v hv hadj
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp hv
          have hne : m ≠ m' := fun h => hadj.1 (by rw [h])
          obtain ⟨i, hi1, hi2⟩ := codewords_separated W hε (herr (φ j)) hne
          rcases hadj.2 i with h | h
          exacts [hi1 h, hi2 h]) (by
          intro u hu
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
          have := htype (φ j) m hm
          change ∑ a, |(empiricalType (hn (φ j)) (enc (φ j) m)).pmf a - p a| ≤ δ
          rw [this]; exact h1)
      rw [Finset.card_image_of_injOn hinj] at hle
      have h3 : Real.exp (N * (R * Real.log 2 - γ' * Real.log 2)) ≤
          (ballIndep (hullGraph W) P δ N : ℝ) := h2.trans (by exact_mod_cast hle)
      have h4 := Real.log_le_log (Real.exp_pos _) h3
      rw [Real.log_exp] at h4
      change _ ≤ log2 _ / (N : ℝ)
      rw [le_div_iff₀ hN, log2, le_div_iff₀ hl]
      linarith
    have := le_limsup_of_frequently_le hfreq (ballRate_bdd _ _ _)
    linarith

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
