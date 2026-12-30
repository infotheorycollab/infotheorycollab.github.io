import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Uniform
import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.LogBounds

/-! Proposition 2: radial laws beat every one-coordinate tilt on three small slices. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-- The reference `k`-set. -/
def refSet (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

/-- The radial coordinate `|S ∩ S₀|`. -/
def radius (n k : ℕ) (S : Finset (Fin n)) : ℕ := (S ∩ refSet n k).card

/-- Number of `k`-sets in the shell of radius `a`. -/
def shellCount (n k a : ℕ) : ℕ :=
  ∑ A ∈ powersetCard k (univ : Finset (Fin n)), if radius n k A = a then 1 else 0

/-- Number of ordered exchanges from the shell of radius `a` to the shell of radius `b`. -/
def exchangeCount (n k a b : ℕ) : ℕ :=
  ∑ A ∈ powersetCard k (univ : Finset (Fin n)), ∑ i ∈ A, ∑ j ∈ Aᶜ,
    if radius n k A = a ∧ radius n k (insert j (A.erase i)) = b then 1 else 0

theorem radius_mem {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k) :
    radius n k A ∈ range (k + 1) := by
  rw [Finset.mem_range, radius]
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := refSet n k))
  omega

section
variable {n k : ℕ}

theorem sum_slice_eq (g : Finset (Fin n) → ℝ) :
    ∑ S : Slice n k, g S.val = ∑ A ∈ powersetCard k univ, g A :=
  (Finset.sum_subtype (powersetCard k univ) (by simp [Finset.mem_powersetCard]) g).symm

theorem sum_radius (f : ℕ → ℝ) : ∑ S : Slice n k, f (radius n k S.val) =
    ∑ a ∈ range (k + 1), (shellCount n k a : ℝ) * f a := by
  rw [sum_slice_eq fun A => f (radius n k A)]
  unfold shellCount
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  have h := radius_mem (Finset.mem_powersetCard.mp hA).2
  rw [Finset.sum_eq_single (radius n k A)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h'; exact (h' h).elim

theorem sum_comm_exchange (R : Finset ℕ) (G : ℕ → Finset (Fin n) → Fin n → Fin n → ℝ) :
    ∑ a ∈ R, ∑ A ∈ powersetCard k (univ : Finset (Fin n)), ∑ i ∈ A, ∑ j ∈ Aᶜ, G a A i j =
      ∑ A ∈ powersetCard k (univ : Finset (Fin n)), ∑ i ∈ A, ∑ j ∈ Aᶜ, ∑ a ∈ R, G a A i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem sum_exchange (F : ℕ → ℕ → ℝ) :
    ∑ S : Slice n k, ∑ i ∈ S.val, ∑ j ∈ S.valᶜ,
      F (radius n k S.val) (radius n k (sliceSwap i j S).val) =
    ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), (exchangeCount n k a b : ℝ) * F a b := by
  have e0 : ∑ S : Slice n k, ∑ i ∈ S.val, ∑ j ∈ S.valᶜ,
      F (radius n k S.val) (radius n k (sliceSwap i j S).val) =
      ∑ A ∈ powersetCard k univ, ∑ i ∈ A, ∑ j ∈ Aᶜ,
        F (radius n k A) (radius n k (insert j (A.erase i))) := by
    rw [← sum_slice_eq fun A => ∑ i ∈ A, ∑ j ∈ Aᶜ,
        F (radius n k A) (radius n k (insert j (A.erase i)))]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun j hj => ?_
    rw [sliceSwap_val S hi (Finset.mem_compl.mp hj)]
  rw [e0]
  have e1 (a b : ℕ) : (exchangeCount n k a b : ℝ) * F a b =
      ∑ A ∈ powersetCard k (univ : Finset (Fin n)), ∑ i ∈ A, ∑ j ∈ Aᶜ,
        if radius n k A = a ∧ radius n k (insert j (A.erase i)) = b then F a b else 0 := by
    unfold exchangeCount
    push_cast
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  simp_rw [e1, sum_comm_exchange]
  refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => ?_
  have hAc := (Finset.mem_powersetCard.mp hA).2
  have h1 := radius_mem hAc
  have h2 : radius n k (insert j (A.erase i)) ∈ range (k + 1) := by
    refine radius_mem ?_
    rw [Finset.card_insert_of_notMem fun h => Finset.mem_compl.mp hj (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hi, hAc]
  rw [Finset.sum_eq_single (radius n k A), Finset.sum_eq_single (radius n k (insert j (A.erase i)))]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h'; exact (h' h2).elim
  · intro a _ ha; simp [Ne.symm ha]
  · intro h'; exact (h' h1).elim

/-- The radial law `ν(S) ∝ w_{|S ∩ S₀|}` is positive, is not uniform, and has `I/D < β`. -/
def RadialWitness (n k : ℕ) (w : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ _ : Nonempty (Slice n k), ∃ P : ProbDist (Slice n k),
    (∀ S, P.pmf S = w (radius n k S.val) / ∑ S' : Slice n k, w (radius n k S'.val)) ∧
    (∀ S, 0 < P.pmf S) ∧ P ≠ uniformSlice ∧ swapEnergy P / klNats P uniformSlice < β

theorem RadialWitness.bound {w : ℕ → ℝ} {β : ℝ} (hn : 0 < n)
    (h : RadialWitness n k w β) : n * mlsiConstant n k < β := by
  obtain ⟨_, P, -, hP, hne, hlt⟩ := h
  rw [mul_mlsiConstant hn]
  exact (rescaledMlsi_le P hP hne).trans_lt hlt

/-- An explicit comparison of shell sums certifies a radial witness. -/
theorem radial_witness (hn : 0 < n) (hkn : k ≤ n) (w : ℕ → ℝ) (hw : ∀ a, 0 < w a) {Z β : ℝ}
    (hZ : Z = ∑ a ∈ range (k + 1), (shellCount n k a : ℝ) * w a) (hβ : 0 < β)
    (hnum : (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), (exchangeCount n k a b : ℝ) *
        ((w b - w a) * (log (w b) - log (w a)))) / (2 * n) <
      β * ∑ a ∈ range (k + 1), (shellCount n k a : ℝ) *
        (w a * log (w a * (n.choose k : ℝ) / Z))) :
    RadialWitness n k w β := by
  haveI := slice_nonempty hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hZ' : Z = ∑ S : Slice n k, w (radius n k S.val) := by rw [hZ, sum_radius]
  have hZ0 : 0 < Z := by
    rw [hZ']; exact Finset.sum_pos (fun S _ => hw _) Finset.univ_nonempty
  let P : ProbDist (Slice n k) :=
    { pmf := fun S => w (radius n k S.val) / Z
      nonneg := fun S => (div_pos (hw _) hZ0).le
      sum_one := by rw [← Finset.sum_div, ← hZ', div_self hZ0.ne'] }
  have hP (S : Slice n k) : 0 < P.pmf S := div_pos (hw _) hZ0
  have hH : klNats P uniformSlice = (∑ a ∈ range (k + 1), (shellCount n k a : ℝ) *
      (w a * log (w a * (n.choose k : ℝ) / Z))) / Z := by
    rw [← sum_radius fun a => w a * log (w a * (n.choose k : ℝ) / Z), Finset.sum_div, klNats]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [uniformSlice_pmf, card_sliceOn hP, Fintype.card_fin]
    change w _ / Z * log (w _ / Z / (1 / _)) = _
    rw [show w (radius n k S.val) / Z / (1 / (n.choose k : ℝ)) =
      w (radius n k S.val) * (n.choose k : ℝ) / Z by rw [div_div_eq_mul_div, div_one]; ring]
    ring
  have hI : swapEnergy P = (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
      (exchangeCount n k a b : ℝ) * ((w b - w a) * (log (w b) - log (w a)))) / (2 * n) / Z := by
    have h1 := swapEnergy_eq_exchange P hP
    rw [Fintype.card_fin] at h1
    have h2 : 2 * (n : ℝ) * swapEnergy P = (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        (exchangeCount n k a b : ℝ) * ((w b - w a) * (log (w b) - log (w a)))) / Z := by
      rw [h1, ← sum_exchange fun a b => (w b - w a) * (log (w b) - log (w a))]
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      change (w _ / Z - w _ / Z) * (log (w _ / Z) - log (w _ / Z)) = _
      rw [log_div (hw _).ne' hZ0.ne', log_div (hw _).ne' hZ0.ne']
      ring
    rw [div_right_comm, ← h2]; field_simp
  have hlt : swapEnergy P < β * klNats P uniformSlice := by
    rw [hH, hI, mul_div_assoc']; exact div_lt_div_of_pos_right hnum hZ0
  have hH0 : 0 < klNats P uniformSlice :=
    pos_of_mul_pos_right ((swapEnergy_nonneg P hP).trans_lt hlt) hβ.le
  have hne : P ≠ uniformSlice := by
    intro h
    rw [h] at hH0
    refine hH0.ne' (Finset.sum_eq_zero fun S _ => ?_)
    rw [div_self (uniformSlice_pos S).ne', log_one, mul_zero]
  exact ⟨slice_nonempty hkn, P, fun S => by rw [← hZ'], hP, hne, (div_lt_iff₀ hH0).mpr hlt⟩

end

/-- Weight vector `(w₀, w₁, w₂, w₃)`, extended by one. -/
def weights (w₀ w₁ w₂ w₃ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | 1 => w₁
  | 2 => w₂
  | 3 => w₃
  | _ => 1

theorem weights_pos {w₀ w₁ w₂ w₃ : ℝ} (h0 : 0 < w₀) (h1 : 0 < w₁) (h2 : 0 < w₂) (h3 : 0 < w₃) :
    ∀ a, 0 < weights w₀ w₁ w₂ w₃ a
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | _ + 4 => one_pos

/-- Proposition 2 for `(n,k) = (4,2)`. -/
theorem separation_42 : RadialWitness 4 2 (weights 1 2 5 1) 1.989381 ∧
    (4 : ℕ) * mlsiConstant 4 2 < 1.989381 ∧
    (1.989381 : ℝ) < 2 ∧ dictatorConstant (1 / 2) = 2 := by
  refine ⟨?w, RadialWitness.bound (by norm_num) ?w, by norm_num,
    dictatorConstant_half⟩
  refine radial_witness (by norm_num) (by norm_num) (weights 1 2 5 1)
    (weights_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rfl (by norm_num) ?_
  have m0 : shellCount 4 2 0 = 1 := by decide +kernel
  have m1 : shellCount 4 2 1 = 4 := by decide +kernel
  have m2 : shellCount 4 2 2 = 1 := by decide +kernel
  have c01 : exchangeCount 4 2 0 1 = 4 := by decide +kernel
  have c10 : exchangeCount 4 2 1 0 = 4 := by decide +kernel
  have c12 : exchangeCount 4 2 1 2 = 4 := by decide +kernel
  have c21 : exchangeCount 4 2 2 1 = 4 := by decide +kernel
  have c02 : exchangeCount 4 2 0 2 = 0 := by decide +kernel
  have c20 : exchangeCount 4 2 2 0 = 0 := by decide +kernel
  have hch : Nat.choose 4 2 = 6 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, c01, c10, c12, c21, c02, c20,
    weights, hch]
  norm_num
  have l1 : log (3 / 7) = log 3 - log 7 := log_div (by norm_num) (by norm_num)
  have l2 : log (6 / 7) = log 2 + log 3 - log 7 := by
    rw [log_div (by norm_num) (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
      log_mul (by norm_num) (by norm_num)]
  have l3 : log (15 / 7) = log 3 + log 5 - log 7 := by
    rw [log_div (by norm_num) (by norm_num), show (15 : ℝ) = 3 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num)]
  rw [l1, l2, l3]
  linarith [log_two_bounds.1, log_two_bounds.2, log_three_bounds.1, log_three_bounds.2,
    log_five_bounds.1, log_five_bounds.2, log_seven_bounds.1, log_seven_bounds.2]

/-- Proposition 2 for `(n,k) = (5,2)`. -/
theorem separation_52 : RadialWitness 5 2 (weights 3 7 21 1) 1.981889 ∧
    (5 : ℕ) * mlsiConstant 5 2 < 1.981889 ∧
    (1.981889 : ℝ) < 1.985 ∧ (1.985 : ℝ) ≤ dictatorConstant (2 / 5) := by
  refine ⟨?w, RadialWitness.bound (by norm_num) ?w, by norm_num,
    dictatorConstant_two_fifths⟩
  refine radial_witness (by norm_num) (by norm_num) (weights 3 7 21 1)
    (weights_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rfl (by norm_num) ?_
  have m0 : shellCount 5 2 0 = 3 := by decide +kernel
  have m1 : shellCount 5 2 1 = 6 := by decide +kernel
  have m2 : shellCount 5 2 2 = 1 := by decide +kernel
  have c01 : exchangeCount 5 2 0 1 = 12 := by decide +kernel
  have c10 : exchangeCount 5 2 1 0 = 12 := by decide +kernel
  have c12 : exchangeCount 5 2 1 2 = 6 := by decide +kernel
  have c21 : exchangeCount 5 2 2 1 = 6 := by decide +kernel
  have c02 : exchangeCount 5 2 0 2 = 0 := by decide +kernel
  have c20 : exchangeCount 5 2 2 0 = 0 := by decide +kernel
  have hch : Nat.choose 5 2 = 10 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, c01, c10, c12, c21, c02, c20,
    weights, hch]
  norm_num
  have l0 : log 21 = log 3 + log 7 := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l1 : log (5 / 12) = log 5 - 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  have l2 : log (35 / 36) = log 5 + log 7 - 2 * log 2 - 2 * log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num,
      show (35 : ℝ) = 5 * 7 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    push_cast; ring
  have l3 : log (35 / 12) = log 5 + log 7 - 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      show (35 : ℝ) = 5 * 7 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  rw [l1, l2, l3, l0]
  linarith [log_two_bounds.1, log_two_bounds.2, log_three_bounds.1, log_three_bounds.2,
    log_five_bounds.1, log_five_bounds.2, log_seven_bounds.1, log_seven_bounds.2]

/-- Proposition 2 for `(n,k) = (6,3)`. -/
theorem separation_63 : RadialWitness 6 3 (weights 13 25 53 134) 1.999222 ∧
    (6 : ℕ) * mlsiConstant 6 3 < 1.999222 ∧
    (1.999222 : ℝ) < 2 ∧ dictatorConstant (1 / 2) = 2 := by
  refine ⟨?w, RadialWitness.bound (by norm_num) ?w, by norm_num,
    dictatorConstant_half⟩
  refine radial_witness (by norm_num) (by norm_num) (weights 13 25 53 134)
    (weights_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rfl (by norm_num) ?_
  have m0 : shellCount 6 3 0 = 1 := by decide +kernel
  have m1 : shellCount 6 3 1 = 9 := by decide +kernel
  have m2 : shellCount 6 3 2 = 9 := by decide +kernel
  have m3 : shellCount 6 3 3 = 1 := by decide +kernel
  have c01 : exchangeCount 6 3 0 1 = 9 := by decide +kernel
  have c10 : exchangeCount 6 3 1 0 = 9 := by decide +kernel
  have c12 : exchangeCount 6 3 1 2 = 36 := by decide +kernel
  have c21 : exchangeCount 6 3 2 1 = 36 := by decide +kernel
  have c23 : exchangeCount 6 3 2 3 = 9 := by decide +kernel
  have c32 : exchangeCount 6 3 3 2 = 9 := by decide +kernel
  have c02 : exchangeCount 6 3 0 2 = 0 := by decide +kernel
  have c20 : exchangeCount 6 3 2 0 = 0 := by decide +kernel
  have c03 : exchangeCount 6 3 0 3 = 0 := by decide +kernel
  have c30 : exchangeCount 6 3 3 0 = 0 := by decide +kernel
  have c13 : exchangeCount 6 3 1 3 = 0 := by decide +kernel
  have c31 : exchangeCount 6 3 3 1 = 0 := by decide +kernel
  have hch : Nat.choose 6 3 = 20 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, c01, c10, c12, c21, c23,
    c32, c02, c20, c03, c30, c13, c31, weights, hch]
  norm_num
  have a1 : log 25 = 2 * log 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_pow]; push_cast; ring
  have a2 : log 134 = log 2 + log 67 := by
    rw [show (134 : ℝ) = 2 * 67 by norm_num, log_mul (by norm_num) (by norm_num)]
  have a3 : log 849 = log 3 + log 283 := by
    rw [show (849 : ℝ) = 3 * 283 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l1 : log (260 / 849) = 2 * log 2 + log 5 + log 13 - (log 3 + log 283) := by
    rw [log_div (by norm_num) (by norm_num), a3, show (260 : ℝ) = 2 ^ 2 * 5 * 13 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  have l2 : log (500 / 849) = 2 * log 2 + 3 * log 5 - (log 3 + log 283) := by
    rw [log_div (by norm_num) (by norm_num), a3, show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    push_cast; ring
  have l2' : log (500 / 283) = 2 * log 2 + 3 * log 5 - log 283 := by
    rw [log_div (by norm_num) (by norm_num), show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    push_cast; ring
  have l3 : log (1060 / 849) = 2 * log 2 + log 5 + log 53 - (log 3 + log 283) := by
    rw [log_div (by norm_num) (by norm_num), a3, show (1060 : ℝ) = 2 ^ 2 * 5 * 53 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  have l4 : log (2680 / 849) = 3 * log 2 + log 5 + log 67 - (log 3 + log 283) := by
    rw [log_div (by norm_num) (by norm_num), a3, show (2680 : ℝ) = 2 ^ 3 * 5 * 67 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  rw [l1, l2, l3, l4, a1, a2]
  linarith [log_two_bounds.1, log_two_bounds.2, log_three_bounds.1, log_three_bounds.2,
    log_five_bounds.1, log_five_bounds.2, log_thirteen_bounds.1, log_thirteen_bounds.2,
    log_fiftythree_bounds.1, log_fiftythree_bounds.2, log_sixtyseven_bounds.1,
    log_sixtyseven_bounds.2, log_twoeightythree_bounds.1, log_twoeightythree_bounds.2]

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
