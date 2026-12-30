import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Flip
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Count
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Fair

/-! # Lemma 4, Step 5: `E_U 𝒩 ≤ 2`. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ} {m : ℕ}

/-- A canonical history with mask `a`. -/
def histM (a : Fin m → Bool) : Fin m → Option Bool := fun i => if a i then none else some false

theorem Lc_histM (g : Fin m → Option Bool) (j : ℕ) : Lc j (histM (mask g)) = Lc j g :=
  Lc_congr fun s _ => by unfold histM mask; cases g s <;> simp [ell]

theorem maskLen_ge (a : Fin m → Bool) : m ≤ maskLen a := by
  unfold maskLen
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => by split_ifs <;> omega

/-- The test, read off the output when the mask is known. -/
theorem testE_iff {k : ℕ} (hk : 2 * k ≤ m) (α : Fin k → Bool) (x : Fin m → Bool)
    (g : Fin m → Option Bool) :
    testE α x ((out x g).take m) ↔ ∀ i, 1 ≤ i → i < k →
      (out x g)[Lc i (ext (m := m) α)]? = (out x g)[Lc i (histM (mask g))]? := by
  unfold testE
  refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun hik => ?_
  have h1 : Lc i (ext (m := m) α) < m := by have := Lc_le_two_mul i (ext (m := m) α); omega
  rw [List.getElem?_take_of_lt h1, Lc_histM, out_get_genuine x g ⟨i, by omega⟩,
    getElem_ofFn_eq x (show i < m by omega)]

/-- For one mask `α`, the fair-input probability that `α` never meets the true history and passes
the test is at most `2^{-(k-1)}`. -/
theorem prob_alpha (hp : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 * k ≤ m) (hk1 : 1 ≤ k)
    (α : Fin k → Bool) :
    ∑ x : Fin m → Bool, ∑ h : Fin m → Option Bool,
      (if nonmeet α h ∧ testE α x ((out x h).take m) then (2 : ℝ)⁻¹ ^ m * hw p h else 0) ≤
      (2 : ℝ)⁻¹ ^ (k - 1) := by
  rw [sum_by_mask]
  have per : ∀ a : Fin m → Bool,
      ∑ x : Fin m → Bool, ∑ h : Fin m → Option Bool, (if mask h = a then
        (if nonmeet α h ∧ testE α x ((out x h).take m) then (2 : ℝ)⁻¹ ^ m * hw p h else 0) else 0) ≤
      (2 : ℝ)⁻¹ ^ (k - 1) * ∑ x : Fin m → Bool, ∑ h : Fin m → Option Bool,
        (if mask h = a then (2 : ℝ)⁻¹ ^ m * hw p h else 0) := by
    intro a
    set P : ℕ → ℕ := fun i => Lc (i + 1) (histM a)
    set R : ℕ → ℕ := fun i => Lc (i + 1) (ext (m := m) α)
    set G : List Bool → ℝ := fun y =>
      if ∀ i ∈ range (k - 1), y[P i]? = y[R i]? then 1 else 0
    have hrw : ∀ x h, (if mask h = a then
        (if nonmeet α h ∧ testE α x ((out x h).take m) then (2 : ℝ)⁻¹ ^ m * hw p h else 0) else 0) =
        (if nonmeet α (histM a) then (2 : ℝ)⁻¹ ^ m * maskHW p a else 0) *
          (if mask h = a then G (out x h) else 0) := by
      intro x h
      by_cases hm : mask h = a
      · have hn : nonmeet α h ↔ nonmeet α (histM a) := by
          unfold nonmeet; rw [← hm]; simp only [Lc_histM]
        have ht : testE α x ((out x h).take m) ↔ ∀ i ∈ range (k - 1),
            (out x h)[P i]? = (out x h)[R i]? := by
          rw [testE_iff hk, hm]
          constructor
          · intro H i hi; rw [mem_range] at hi; exact (H (i + 1) (by omega) (by omega)).symm
          · intro H i h1 h2
            have := H (i - 1) (mem_range.2 (by omega))
            simp only [P, R, show i - 1 + 1 = i by omega] at this
            exact this.symm
        rw [if_pos hm, if_pos hm, hw_eq_maskHW, hm]
        simp only [G, hn, ht]
        split_ifs <;> simp_all
      · rw [if_neg hm, if_neg hm, mul_zero]
    simp_rw [hrw, ← mul_sum]
    rw [sum_mask_out a G]
    by_cases hn : nonmeet α (histM a)
    · rw [if_pos hn]
      -- the count
      have hL : m ≤ maskLen a := maskLen_ge a
      have hPlt : ∀ i < k - 1, P i < maskLen a := fun i hi => by
        have := Lc_le_two_mul (i + 1) (histM a); simp only [P]; omega
      have hRlt : ∀ i < k - 1, R i < maskLen a := fun i hi => by
        have := Lc_le_two_mul (i + 1) (ext (m := m) α); simp only [R]; omega
      have hcnt : ∀ T : ℕ → ℕ, (∀ i < k - 1, (T i = P i ∨ T i = R i) ∧ P i ≠ R i ∧
          P i < maskLen a ∧ R i < maskLen a) → (∀ i < k - 1, ∀ j < i, P j ≠ T i ∧ R j ≠ T i) →
          sumLen (maskLen a) G = (2 : ℝ)⁻¹ ^ (k - 1) * sumLen (maskLen a) (fun _ => 1) := by
        intro T h1 h2
        have := sum_eqInd P R T (k - 1) h1 h2
        rw [sumLen_const, mul_one, inv_pow, ← div_eq_inv_mul, ← this]
        unfold sumLen
        refine sum_congr rfl fun y _ => ?_
        simp only [G, eqInd, gv]
        split_ifs with H
        · exact (prod_eq_one fun i hi => if_pos (H i hi)).symm
        · simp only [not_forall] at H
          obtain ⟨i, hi, hne⟩ := H
          exact (prod_eq_zero hi (if_neg hne)).symm
      have hne : ∀ i < k - 1, P i ≠ R i := fun i hi e =>
        hn (i + 1) (by omega) (by omega) (by simp only [P, R] at e; exact e.symm)
      have hmonoP : ∀ j i, j < i → i < k - 1 → P j < P i := fun j i hji hi =>
        Lc_strictMono (histM a) (by omega) (by omega)
      have hmonoR : ∀ j i, j < i → i < k - 1 → R j < R i := fun j i hji hi =>
        Lc_strictMono (ext (m := m) α) (by omega) (by omega)
      have hsum1 : sumLen (maskLen a) (fun _ => (1 : ℝ)) = ∑ x : Fin m → Bool,
          ∑ h : Fin m → Option Bool, (if mask h = a then (1 : ℝ) else 0) := by
        rw [← sum_mask_out a (fun _ => 1)]
      have hfinal : sumLen (maskLen a) G = (2 : ℝ)⁻¹ ^ (k - 1) * sumLen (maskLen a) (fun _ => 1) := by
        rcases lt_or_gt_of_ne (hn 1 le_rfl hk1) with h1 | h1
        · -- `α` is behind
          have hs := const_sign (by omega) (fun j a1 a2 => hn j a1 a2) h1
          refine hcnt P (fun i hi => ⟨Or.inl rfl, hne i hi, hPlt i hi, hRlt i hi⟩)
            fun i hi j hj => ⟨(hmonoP j i hj hi).ne, ?_⟩
          have := hs (i + 1) (by omega) (by omega)
          have := hmonoR j i hj hi
          simp only [P, R] at *; omega
        · have hs := const_sign (g := histM a) (g' := ext (m := m) α) (by omega)
            (fun j a1 a2 e => hn j a1 a2 e.symm) h1
          refine hcnt R (fun i hi => ⟨Or.inr rfl, hne i hi, hPlt i hi, hRlt i hi⟩)
            fun i hi j hj => ⟨?_, (hmonoR j i hj hi).ne⟩
          have := hs (i + 1) (by omega) (by omega)
          have := hmonoP j i hj hi
          simp only [P, R] at *; omega
      rw [hfinal, hsum1]
      refine le_of_eq ?_
      simp only [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
      by_cases hm : mask h = a
      · rw [if_pos hm, if_pos hm, hw_eq_maskHW, hm]; ring
      · rw [if_neg hm, if_neg hm]; ring
    · rw [if_neg hn, zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun h _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (hw_nonneg hp hp1 h)
        · exact le_rfl)
  refine (sum_le_sum fun a _ => per a).trans (le_of_eq ?_)
  rw [← mul_sum, ← sum_by_mask]
  simp only [← mul_sum, sum_hw, mul_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h2 : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination (2 : ℝ)⁻¹ ^ (k - 1) * h2

/-- **Step 5**: `E_U 𝒩 ≤ 2`. -/
theorem exp_calN (hp : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 * k ≤ m) (hk1 : 1 ≤ k) :
    ∑ x : Fin m → Bool, ∑ h : Fin m → Option Bool,
      (2 : ℝ)⁻¹ ^ m * hw p h * calN k x ((out x h).take m) h ≤ 2 := by
  have e1 : ∀ x : Fin m → Bool, ∑ h : Fin m → Option Bool,
      (2 : ℝ)⁻¹ ^ m * hw p h * calN k x ((out x h).take m) h =
      ∑ α : Fin k → Bool, ∑ h : Fin m → Option Bool,
        (if nonmeet α h ∧ testE α x ((out x h).take m) then (2 : ℝ)⁻¹ ^ m * hw p h else 0) := by
    intro x
    simp only [calN, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => sum_congr rfl fun h _ => ?_
    split_ifs <;> simp
  simp only [e1]
  rw [sum_comm]
  refine (sum_le_sum fun α _ => prob_alpha hp hp1 hk hk1 α).trans (le_of_eq ?_)
  calc ∑ _α : Fin k → Bool, (2 : ℝ)⁻¹ ^ (k - 1) = 2 := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [show k' + 1 - 1 = k' by omega, pow_succ, inv_pow]
        field_simp

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
