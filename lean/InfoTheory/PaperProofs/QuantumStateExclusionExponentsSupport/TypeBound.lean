module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Tensor

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real
variable {J : Type} {n : ℕ}

def mass (P : J → ℝ) (i : Fin n → J) := ∏ k, P (i k)

def supported (q P : J → ℝ) := ∀ j, 0 < q j → 0 < P j

variable [Fintype J]

def law (q : J → ℝ) := (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

def divergence (q P : J → ℝ) := ∑ j, q j * (log (q j) - log (P j))

/-- The positive part of R-L. A sampled zero eigenvalue means L is infinite. -/
def penalty (q eigen : J → ℝ) (R : ℝ) : ℝ := by
  classical
  exact if supported q eigen then max 0 (R + ∑ j, q j * log (eigen j)) else 0

def F (P eigen : J → ℝ) (R : ℝ) :=
  sInf ((fun q => divergence q P + penalty q eigen R) '' {q | law q ∧ supported q P})

theorem divergence_nonneg {P q : J → ℝ} (hP : law P) (hq : law q) (hs : supported q P) :
    0 ≤ divergence q P := by
  have h j : q j - P j ≤ q j * (log (q j) - log (P j)) := by
    rcases (hq.1 j).eq_or_lt with he|he
    · simpa [← he] using hP.1 j
    have hx := hs j he
    have hk := log_le_sub_one_of_pos (div_pos hx he)
    rw [log_div hx.ne' he.ne'] at hk
    have hv := mul_le_mul_of_nonneg_left hk he.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ he.ne'] at hv
    linarith
  simpa [divergence, sum_sub_distrib, hP.2, hq.2] using
    (sum_le_sum (s := univ) fun j _ => h j)

theorem F_le {P q : J → ℝ} (hP : law P) (hq : law q) (hs : supported q P)
    (eigen : J → ℝ) (R : ℝ) :
    F P eigen R ≤ divergence q P + penalty q eigen R := by
  unfold F
  refine csInf_le ?_ ⟨q, ⟨hq, hs⟩, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨u, ⟨hu, hk⟩, rfl⟩
  apply add_nonneg (divergence_nonneg hP hu hk)
  unfold penalty
  split
  · exact le_max_left _ _
  · exact le_rfl

variable [DecidableEq J]

def bins (i : Fin n → J) (j : J) : Fin (n+1) :=
  ⟨#{k | i k = j}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp))⟩

def freq (i : Fin n → J) (j : J) : ℝ := (bins i j).val / (n : ℝ)

theorem freq_sum (hn : 0 < n) (i : Fin n → J) (f : J → ℝ) :
    (n : ℝ) * (∑ j, freq i j * f j) = ∑ k, f (i k) := by
  rw [← sum_fiberwise_of_maps_to (g := i) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, freq, mul_div_cancel₀ _ (by positivity)]
  simp only [bins, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun k hk => congrArg f (mem_filter.mp hk).2.symm

theorem freq_law (hn : 0 < n) (i : Fin n → J) : law (freq i) := by
  refine ⟨fun j => by unfold freq; positivity, ?_⟩
  have h := freq_sum hn i (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (by positivity : (n : ℝ) ≠ 0) (h.trans (mul_one _).symm))

omit [Fintype J] in
theorem freq_pos (hn : 0 < n) (i : Fin n → J) (j : J) :
    0 < freq i j ↔ ∃ k, i k = j := by
  rw [freq, div_pos_iff_of_pos_right (by positivity)]
  simp [bins, card_pos, Finset.Nonempty]

omit [Fintype J] [DecidableEq J] in
theorem mass_nonneg {P : J → ℝ} (hp : ∀ j, 0 ≤ P j) (i : Fin n → J) :
    0 ≤ mass P i := prod_nonneg fun _ _ => hp _

omit [Fintype J] in
theorem mass_pos_iff (hn : 0 < n) (i : Fin n → J) {P : J → ℝ} (hp : ∀ j, 0 ≤ P j) :
    0 < mass P i ↔ supported (freq i) P := by
  constructor
  · intro h j hj
    obtain ⟨k,rfl⟩ := (freq_pos hn i j).mp hj
    exact (hp _).lt_of_ne fun hz => h.ne' (prod_eq_zero (mem_univ k) hz.symm)
  · intro h
    exact prod_pos fun k _ => h _ ((freq_pos hn i _).mpr ⟨k,rfl⟩)

theorem mass_exp (hn : 0 < n) (i : Fin n → J) {P : J → ℝ}
    (hp : supported (freq i) P) :
    mass P i = exp (n * ∑ j, freq i j * log (P j)) := by
  have hk k := hp (i k) ((freq_pos hn i _).mpr ⟨k,rfl⟩)
  rw [freq_sum hn i (fun j => log (P j)), mass, ← Real.log_prod
    (f := fun k => P (i k)) (fun k _ => (hk k).ne'), Real.exp_log (prod_pos fun k _ => hk _)]

theorem change_mass (hn : 0 < n) (i : Fin n → J) {P : J → ℝ}
    (hp : supported (freq i) P) :
    mass P i = mass (freq i) i * exp (-n * divergence (freq i) P) := by
  rw [mass_exp hn i hp, mass_exp hn i (show supported (freq i) (freq i) from fun _ h => h),
    ← exp_add]
  unfold divergence
  simp_rw [mul_sub, sum_sub_distrib]
  congr 1
  ring

theorem penalty_bound (hn : 0 < n) (i : Fin n → J) {eigen : J → ℝ}
    (hl : ∀ j, 0 ≤ eigen j) (R : ℝ) :
    (1 + exp (n*R) * mass eigen i)⁻¹ ≤ exp (-n * penalty (freq i) eigen R) := by
  have hz := mass_nonneg hl i
  have hone : (1 + exp (n*R) * mass eigen i)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  unfold penalty
  split
  next hs =>
    rcases le_total (R + ∑ j, freq i j * log (eigen j)) 0 with h|h
    · simpa [max_eq_left h] using hone
    rw [max_eq_right h, neg_mul, exp_neg, mul_add, exp_add, ← mass_exp hn i hs]
    exact inv_anti₀ (by rw [mass_exp hn i hs]; positivity)
      (le_add_of_nonneg_left zero_le_one)
  next => simpa using hone

theorem word_bound (hn : 0 < n) (i : Fin n → J) {P eigen : J → ℝ}
    (hp : law P) (hl : ∀ j, 0 ≤ eigen j) (R : ℝ) :
    mass P i / (1 + exp (n*R) * mass eigen i) ≤
      mass (freq i) i * exp (-n * F P eigen R) := by
  have hq := freq_law hn i
  have hm := mass_nonneg hq.1 i
  rcases (mass_nonneg hp.1 i).eq_or_lt with h|h
  · rw [← h, zero_div]; positivity
  have hs := (mass_pos_iff hn i hp.1).mp h
  rw [div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left (penalty_bound hn i hl R) h.le).trans
  rw [change_mass hn i hs, mul_assoc, ← exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (F_le hp hq hs eigen R) (by simp))) hm

theorem type_bound (hn : 0 < n) {P eigen : J → ℝ}
    (hp : law P) (hl : ∀ j, 0 ≤ eigen j) (R : ℝ) :
    ∑ i : Fin n → J, mass P i / (1 + exp (n*R) * mass eigen i) ≤
      (n + 1 : ℝ) ^ Fintype.card J * exp (-n * F P eigen R) := by
  apply (sum_le_sum (s := univ) fun i _ => word_bound hn i hp hl R).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [← sum_fiberwise_of_maps_to (g := bins (J := J) (n := n)) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _ : J → Fin (n+1), (1 : ℝ) := by
      refine sum_le_sum fun b _ => ?_
      by_cases he : ∃ i, bins i = b
      · obtain ⟨i,rfl⟩ := he
        have hq := freq_law hn i
        have h k (hk : k ∈ univ.filter (fun k => bins k = bins i)) :
            mass (freq k) k = mass (freq i) k := by
          have hf : freq k = freq i := by
            funext j
            rw [freq, (mem_filter.mp hk).2, freq]
          rw [hf]
        rw [sum_congr rfl h]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ =>
          mass_nonneg hq.1 k)).trans_eq ((Fintype.sum_pow (freq i) n).symm.trans
            (by rw [hq.2, one_pow]))
      · have hz : univ.filter (fun i => bins i = b) = ∅ := by
          ext i; simp [show bins i ≠ b from fun h => he ⟨i,h⟩]
        simp [hz]
    _ = _ := by simp

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
