import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.BarrierFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Reed–Solomon barrier
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

/-- Polynomials are eventually below exponentials. -/
lemma ev_poly (C s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ s ≤ 2 ^ (δ * k) := by
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop s
    (mul_pos hδ (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).const_mul_left C
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (h1.bound one_pos)
  filter_upwards [h2] with k hk
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hk
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (le_abs_self _).trans (hk.trans (le_of_eq ?_))
  congr 1; ring

/-- The profile `F_j = (D L)^j (j!)^b 2^{c j (j+1)}` with `L = k`. -/
noncomputable def Fprof (D c b : ℝ) (k j : ℕ) : ℝ :=
  (D * k) ^ j * (j.factorial : ℝ) ^ b * 2 ^ (c * ((j : ℝ) * (j + 1)))

/-- The last ratio `g = F_k / F_{k-1}`. -/
noncomputable def gF (D c b : ℝ) (k : ℕ) : ℝ := D * k * ((k : ℝ) ^ b * 2 ^ (2 * c * k))

section profile
variable {D c b : ℝ}

lemma Fprof_zero (k : ℕ) : Fprof D c b k 0 = 1 := by simp [Fprof]

lemma Fprof_pos (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : 0 < Fprof D c b k j := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold Fprof; positivity

lemma gF_pos (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) : 0 < gF D c b k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold gF; positivity

lemma Fprof_succ (k j : ℕ) : Fprof D c b k (j + 1) =
    D * k * (((j + 1 : ℕ) : ℝ) ^ b * 2 ^ (2 * c * ((j + 1 : ℕ) : ℝ))) * Fprof D c b k j := by
  unfold Fprof
  rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    show c * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) =
      2 * c * ((j + 1 : ℕ) : ℝ) + c * ((j : ℝ) * (j + 1)) by push_cast; ring,
    Real.rpow_add (by norm_num), pow_succ]
  ring

/-- Growth ratios are maximal at the last step. -/
lemma ev_ratio (hc : 0 < c) : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → j ≤ k →
    (j : ℝ) ^ b * 2 ^ (2 * c * j) ≤ (k : ℝ) ^ b * 2 ^ (2 * c * k) := by
  rcases le_or_gt 0 b with hb | hb
  · filter_upwards with k j hj hjk
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have h1 : (j : ℝ) ^ b ≤ (k : ℝ) ^ b := Real.rpow_le_rpow (Nat.cast_nonneg _) hjk' hb
    have h2 : (2 : ℝ) ^ (2 * c * j) ≤ 2 ^ (2 * c * k) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨j0, hj0⟩ := exists_nat_ge (-b / (2 * c * Real.log 2))
    filter_upwards [ev_poly (2 ^ (2 * c * j0)) (-b) (by positivity : 0 < 2 * c)] with k hk j hj hjk
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0' : (0 : ℝ) < j := by linarith
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hk0 : (0 : ℝ) < k := by linarith
    rcases le_or_gt j0 j with h | h
    · have hjj : (j0 : ℝ) ≤ j := by exact_mod_cast h
      have h1 : -b ≤ 2 * c * Real.log 2 * j := by
        have := hj0.trans hjj
        rwa [div_le_iff₀ (by positivity), mul_comm] at this
      have h2 : Real.log k - Real.log j ≤ (k - j) / j := by
        rw [← Real.log_div hk0.ne' hj0'.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h3 : -b * (Real.log k - Real.log j) ≤ 2 * c * Real.log 2 * (k - j) := by
        calc _ ≤ -b * ((k - j) / j) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = -b / j * (k - j) := by ring
          _ ≤ 2 * c * Real.log 2 * (k - j) := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              rwa [div_le_iff₀ hj0']
      rw [Real.rpow_def_of_pos hj0', Real.rpow_def_of_pos hk0,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    · have hjj : (j : ℝ) ≤ j0 := by exact_mod_cast h.le
      have h1 : (j : ℝ) ^ b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hjR hb.le
      have h2 : (2 : ℝ) ^ (2 * c * j) ≤ 2 ^ (2 * c * j0) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
      have h3 : (k : ℝ) ^ b * (k : ℝ) ^ (-b) = 1 := by
        rw [← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero]
      calc _ ≤ 1 * 2 ^ (2 * c * j0) := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = (k : ℝ) ^ b * (2 ^ (2 * c * j0) * (k : ℝ) ^ (-b)) := by
            rw [mul_left_comm, h3]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

lemma Fprof_le_pow (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (j : ℝ) ^ b * 2 ^ (2 * c * j) ≤ (k : ℝ) ^ b * 2 ^ (2 * c * k)) (r : ℕ) (hr : r ≤ k) :
    Fprof D c b k k ≤ gF D c b k ^ r * Fprof D c b k (k - r) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  induction r with
  | zero => simp
  | succ r ih =>
    refine (ih (by omega)).trans ?_
    obtain ⟨j, hj⟩ : ∃ j, k - r = j + 1 := ⟨k - r - 1, by omega⟩
    have hj' : k - (r + 1) = j := by omega
    rw [hj, hj', Fprof_succ, pow_succ]
    have h1 : D * k * (((j + 1 : ℕ) : ℝ) ^ b * 2 ^ (2 * c * ((j + 1 : ℕ) : ℝ))) ≤ gF D c b k :=
      mul_le_mul_of_nonneg_left (h (j + 1) (by omega) (by omega)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
      (Fprof_pos (c := c) (b := b) hD hk j).le) (pow_nonneg (gF_pos (c := c) (b := b) hD hk).le r)
    exact h2.trans (le_of_eq (by ring))

/-- Lower bounds for the profile. -/
lemma ev_lower (hD : 1 ≤ D) (hc : 0 < c) : ∀ᶠ k : ℕ in atTop,
    (∀ j ≤ k, 1 ≤ Fprof D c b k j) ∧
    ∀ j : ℕ, k ≤ 4 * j → 4 * (k : ℝ) * (k ^ 2 + k) < Fprof D c b k j := by
  obtain ⟨j1, hj1⟩ := eventually_atTop.1 (ev_poly 1 |b| hc)
  set j2 := max j1 1 with hj2
  obtain ⟨k1, hk1⟩ := exists_nat_ge (((j2.factorial : ℝ)) ^ |b|)
  filter_upwards [eventually_ge_atTop (4 * j2 + k1 + 16)] with k hk
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast (by omega : 16 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hDk : (k : ℝ) ≤ D * k := by nlinarith
  have hbig : ∀ j, j2 ≤ j → (k : ℝ) ^ j ≤ Fprof D c b k j := by
    intro j hj
    have hj1' : j1 ≤ j := (le_max_left _ _).trans hj
    have hj0 : 1 ≤ j := (le_max_right _ _).trans hj
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    have hf1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hfj : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    have h1 : (j.factorial : ℝ) ^ |b| ≤ 2 ^ (c * ((j : ℝ) * (j + 1))) := by
      calc _ ≤ ((j : ℝ) ^ j) ^ |b| := Real.rpow_le_rpow (by positivity) hfj (abs_nonneg _)
        _ = ((j : ℝ) ^ |b|) ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity), mul_comm]
        _ ≤ (2 ^ (c * j)) ^ j := by
            have := hj1 j hj1'
            rw [one_mul] at this
            gcongr
        _ = 2 ^ (c * j * j) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h2 : 1 ≤ (j.factorial : ℝ) ^ b * (j.factorial : ℝ) ^ |b| := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.one_le_rpow hf1 (by linarith [neg_abs_le b])
    have h3 : 1 ≤ (j.factorial : ℝ) ^ b * 2 ^ (c * ((j : ℝ) * (j + 1))) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    calc (k : ℝ) ^ j ≤ (D * k) ^ j * 1 := by rw [mul_one]; gcongr
      _ ≤ (D * k) ^ j * ((j.factorial : ℝ) ^ b * 2 ^ (c * ((j : ℝ) * (j + 1)))) := by gcongr
      _ = _ := by unfold Fprof; ring
  refine ⟨fun j _ => ?_, fun j hj => ?_⟩
  · rcases le_or_gt j2 j with h | h
    · exact (one_le_pow₀ (by linarith)).trans (hbig j h)
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Fprof_zero]
      · have hf1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
        have hf2 : (j.factorial : ℝ) ≤ j2.factorial := by
          exact_mod_cast Nat.factorial_le h.le
        have hfb : (j.factorial : ℝ) ^ |b| ≤ k := by
          refine (Real.rpow_le_rpow (by positivity) hf2 (abs_nonneg b)).trans (hk1.trans ?_)
          exact_mod_cast (by omega : k1 ≤ k)
        have h2 : 1 ≤ (j.factorial : ℝ) ^ b * (j.factorial : ℝ) ^ |b| := by
          rw [← Real.rpow_add (by linarith)]
          exact Real.one_le_rpow hf1 (by linarith [neg_abs_le b])
        have h3 : (k : ℝ) ≤ (D * k) ^ j :=
          hDk.trans (le_self_pow₀ (by linarith) (by omega))
        have h4 : (1 : ℝ) ≤ 2 ^ (c * ((j : ℝ) * (j + 1))) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hp : (0 : ℝ) < (j.factorial : ℝ) ^ b := by positivity
        calc (1 : ℝ) ≤ (j.factorial : ℝ) ^ b * (j.factorial : ℝ) ^ |b| := h2
          _ ≤ (j.factorial : ℝ) ^ b * (D * k) ^ j := by gcongr; exact hfb.trans h3
          _ = (D * k) ^ j * (j.factorial : ℝ) ^ b * 1 := by ring
          _ ≤ _ := by unfold Fprof; gcongr
  · have h1 := hbig j (by omega)
    have h2 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ j := pow_le_pow_right₀ (by linarith) (by omega)
    refine lt_of_lt_of_le ?_ (h2.trans h1)
    have h3 : 4 * (k : ℝ) * (k ^ 2 + k) = k ^ 2 * (4 * k + 4) := by ring
    have h4 : (k : ℝ) ^ 4 = k ^ 2 * (k * k) := by ring
    rw [h3, h4]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

/-- Size relations between the alphabet, the code and the ambient space. -/
lemma ev_sizes (hD : 1 ≤ D) (hc : 0 < c) (hc4 : c ≤ 1 / 4) : ∀ᶠ k : ℕ in atTop,
    256 * k * gF D c b k ≤ 2 ^ k ∧ (k : ℝ) ^ 2 ≤ 128 * k * gF D c b k ∧
      4 * Fprof D c b k k ≤ (128 * k * gF D c b k) ^ (3 * k / 4) := by
  obtain ⟨k1, hk1⟩ := exists_nat_ge (2 / c)
  filter_upwards [ev_poly (256 * D) (2 + b) (by norm_num : (0 : ℝ) < 1 / 2),
    ev_poly 1 (-b) (by positivity : 0 < c / 8), ev_poly 1 1 (by positivity : 0 < 15 / 8 * c),
    ev_poly D (1 + |b|) (by positivity : 0 < c / 8), eventually_ge_atTop (k1 + 20)]
    with k h1 h2 h3 h4 hk
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast (by omega : 20 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hck : 2 ≤ c * k := by
    have : (k1 : ℝ) ≤ k := by exact_mod_cast (by omega : k1 ≤ k)
    have := hk1.trans this
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hg1 : (2 : ℝ) ^ (15 / 8 * c * k) ≤ gF D c b k := by
    have e1 : (2 : ℝ) ^ (2 * c * k) = 2 ^ (15 / 8 * c * k) * 2 ^ (c / 8 * k) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have e2 : 1 ≤ (k : ℝ) ^ b * 2 ^ (c / 8 * k) := by
      rw [one_mul] at h2
      have : (k : ℝ) ^ b * (k : ℝ) ^ (-b) = 1 := by
        rw [← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero]
      rw [← this]; gcongr
    have e3 : 1 ≤ D * k := by nlinarith
    have hp : (0 : ℝ) < 2 ^ (15 / 8 * c * k) := by positivity
    unfold gF
    rw [e1]
    calc _ = 1 * (1 * (2 : ℝ) ^ (15 / 8 * c * k)) := by ring
      _ ≤ D * k * ((k : ℝ) ^ b * 2 ^ (c / 8 * k) * 2 ^ (15 / 8 * c * k)) := by gcongr
      _ = _ := by ring
  have hg0 : 0 < gF D c b k := gF_pos hD (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (2 : ℝ) ^ (2 * c * k) ≤ 2 ^ (1 / 2 * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr; linarith)
    have e2 : (2 : ℝ) ^ k = 2 ^ (1 / 2 * (k : ℝ)) * 2 ^ (1 / 2 * (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
    have e3 : (k : ℝ) ^ (2 + b) = k ^ 2 * (k : ℝ) ^ b := by
      rw [Real.rpow_add hk0]; norm_num
    rw [e3] at h1
    rw [e2]
    calc _ = 256 * D * (k ^ 2 * (k : ℝ) ^ b) * 2 ^ (2 * c * k) := by unfold gF; ring
      _ ≤ _ := by gcongr
  · rw [Real.rpow_one, one_mul] at h3
    have : (k : ℝ) ≤ gF D c b k := h3.trans hg1
    nlinarith
  · have hd : (3 * k - 3 : ℝ) / 4 ≤ ((3 * k / 4 : ℕ) : ℝ) := by
      have : 3 * k ≤ 4 * (3 * k / 4) + 3 := by omega
      have : (3 * k : ℝ) ≤ 4 * ((3 * k / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    have hF : Fprof D c b k k ≤ (2 ^ (c / 8 * k)) ^ k * 2 ^ (c * ((k : ℝ) * (k + 1))) := by
      have hf1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hfk : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      have e1 : (k.factorial : ℝ) ^ b ≤ ((k : ℝ) ^ |b|) ^ k := by
        calc _ ≤ (k.factorial : ℝ) ^ |b| :=
              Real.rpow_le_rpow_of_exponent_le hf1 (le_abs_self b)
          _ ≤ ((k : ℝ) ^ k) ^ |b| := Real.rpow_le_rpow (by positivity) hfk (abs_nonneg _)
          _ = _ := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le,
              ← Real.rpow_mul hk0.le, mul_comm]
      have e2 : D * k * (k : ℝ) ^ |b| ≤ 2 ^ (c / 8 * k) := by
        refine le_trans (le_of_eq ?_) h4
        rw [Real.rpow_add hk0, Real.rpow_one]; ring
      unfold Fprof
      calc _ ≤ (D * k) ^ k * ((k : ℝ) ^ |b|) ^ k * 2 ^ (c * ((k : ℝ) * (k + 1))) := by gcongr
        _ = (D * k * (k : ℝ) ^ |b|) ^ k * 2 ^ (c * ((k : ℝ) * (k + 1))) := by
            rw [mul_pow (D * (k : ℝ)) ((k : ℝ) ^ |b|)]
        _ ≤ _ := by gcongr
    have hG : (2 : ℝ) ^ (15 / 8 * c * k * ((3 * k - 3) / 4)) ≤
        (128 * k * gF D c b k) ^ (3 * k / 4) := by
      calc _ ≤ (2 : ℝ) ^ (15 / 8 * c * k * ((3 * k / 4 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
        _ = (2 ^ (15 / 8 * c * k)) ^ (3 * k / 4) := by
            rw [← Real.rpow_natCast (2 ^ (15 / 8 * c * k)), ← Real.rpow_mul (by norm_num)]
        _ ≤ _ := by
            gcongr
            exact hg1.trans (le_mul_of_one_le_left hg0.le (by linarith))
    refine le_trans ?_ hG
    calc 4 * Fprof D c b k k ≤ 4 * ((2 ^ (c / 8 * k)) ^ k * 2 ^ (c * ((k : ℝ) * (k + 1)))) := by
          gcongr
      _ = 2 ^ (2 + c / 8 * k * k + c * ((k : ℝ) * (k + 1))) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
            ← Real.rpow_natCast (2 ^ (c / 8 * k)), ← Real.rpow_mul (by norm_num)]
          norm_num; ring
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith [mul_nonneg (sub_nonneg.2 hck) (by linarith : (0 : ℝ) ≤ k - 20)]

/-- The leading factor of the ratio bound. -/
noncomputable def Zb (c b : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ (2 - 2 * b) * 2 ^ ((1 - 4 * c) * k)

lemma tendsto_Zb (h : (0 < c ∧ c < 1 / 4) ∨ (c = 1 / 4 ∧ b < 1)) :
    Tendsto (Zb c b) atTop atTop := by
  rcases h with ⟨-, hc⟩ | ⟨rfl, hb⟩
  · refine tendsto_atTop.2 fun R => ?_
    filter_upwards [ev_poly R (2 * b - 2) (by linarith : 0 < 1 - 4 * c),
      eventually_ge_atTop 1] with k hk hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have : (k : ℝ) ^ (2 - 2 * b) * (k : ℝ) ^ (2 * b - 2) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    calc R = (k : ℝ) ^ (2 - 2 * b) * (R * (k : ℝ) ^ (2 * b - 2)) := by
          rw [mul_left_comm, this, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  · have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 - 2 * b)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine h1.congr fun k => ?_
    simp [Zb]

lemma Zb_mul {k : ℕ} (hk0 : (0 : ℝ) < k) :
    Zb c b k * ((k : ℝ) ^ b * 2 ^ (2 * c * k)) ^ 2 = k ^ 2 * 2 ^ k := by
  have h1 : (k : ℝ) ^ (2 - 2 * b) * ((k : ℝ) ^ b * (k : ℝ) ^ b) = k ^ 2 := by
    rw [← Real.rpow_add hk0, ← Real.rpow_add hk0, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h2 : (2 : ℝ) ^ ((1 - 4 * c) * k) * (2 ^ (2 * c * k) * 2 ^ (2 * c * k)) = 2 ^ k := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
    congr 1; ring
  unfold Zb
  rw [← h1, ← h2]; ring

/-- Any sufficiently long selection has a large `Δ/μ`. -/
lemma X_lower {k m T : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D) (hT0 : 0 < T)
    (hT : (T : ℝ) ≤ 256 * k * gF D c b k) (hm : 2 ≤ m) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hmC : C0 * k * k * 2 ^ k ≤ m) :
    C0 ^ 2 / (2 ^ 23 * D ^ 2) * Zb c b k ≤
      (1 / 2) ^ k * ((m.choose 2 : ℝ) * k ^ 2 / (32 * T ^ 2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hD0 : 0 < D := by linarith
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hP : (C0 * k * k * 2 ^ k) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by
    have h1 : (C0 * k * k * 2 ^ k) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    rw [Nat.cast_choose_two]; nlinarith
  have hZ : Zb c b k = k ^ 2 * 2 ^ k / ((k : ℝ) ^ b * 2 ^ (2 * c * k)) ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact Zb_mul hk0
  calc _ = (1 / 2) ^ k * ((C0 * k * k * 2 ^ k) ^ 2 / 4 * k ^ 2 /
        (32 * (256 * k * gF D c b k) ^ 2)) := by
        rw [hZ, gF, one_div, inv_pow]
        have h1 : (0 : ℝ) < k ^ b * 2 ^ (2 * c * k) := by positivity
        generalize (k : ℝ) ^ b * 2 ^ (2 * c * k) = Y at *
        have h2 : (0 : ℝ) < 2 ^ k := by positivity
        generalize (2 : ℝ) ^ k = N at *
        field_simp
        ring
    _ ≤ _ := by gcongr

end profile

/-- Deterministic form of the barrier, at one length `k`. -/
theorem barrier_core {D c b : ℝ} (hD : 1 ≤ D) {k : ℕ} (hk : 16 ≤ k)
    (hratio : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (j : ℝ) ^ b * 2 ^ (2 * c * j) ≤ (k : ℝ) ^ b * 2 ^ (2 * c * k))
    (hF1 : ∀ j ≤ k, 1 ≤ Fprof D c b k j)
    (hF2 : ∀ j : ℕ, k ≤ 4 * j → 4 * (k : ℝ) * (k ^ 2 + k) < Fprof D c b k j)
    (hs1 : 256 * k * gF D c b k ≤ 2 ^ k) (hs2 : (k : ℝ) ^ 2 ≤ 128 * k * gF D c b k)
    (hs3 : 4 * Fprof D c b k k ≤ (128 * k * gF D c b k) ^ (3 * k / 4)) :
    ∃ A : Finset (Fin k → Fin (2 ^ k)), A.card = ⌊Fprof D c b k k⌋₊ + 1 ∧
      (∀ S : Finset (Fin k), S.Nonempty → ∀ u : Fin k → Fin (2 ^ k),
        ((A.filter fun x => ∀ s ∈ S, x s = u s).card : ℝ) ≤ Fprof D c b k (k - S.card)) ∧
      (∀ G : SimpleGraph (Fin (2 ^ k)),
        (∀ K : Finset (Fin (2 ^ k)), G.IsClique (K : Set (Fin (2 ^ k))) → K.card ≤ 4 * k) →
        ∀ (i : Fin k) (K : Finset (Fin (2 ^ k))), G.IsClique (K : Set (Fin (2 ^ k))) →
          ((A.filter fun x => x i ∈ K).card : ℝ) ≤ Fprof D c b k (k - 1)) ∧
      ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ 256 * k * gF D c b k ∧
        ∀ (m : ℕ) (U : Fin m → Fin k → Fin (2 ^ k)), Function.Injective U → (∀ i, U i ∈ A) →
          (1 / 2 : ℝ) ^ (2 * k) * ((m.choose 2 : ℝ) ^ 2 * k ^ 2 / (32 * T ^ 2) -
            m.choose 2 * k) ≤ deltaJ (1 / 2) U := by
  classical
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := by omega
  set g := gF D c b k with hg
  have hg0 : 0 < g := gF_pos hD hk1
  set d := 3 * k / 4 with hd
  have hd2 : 2 ≤ d := by omega
  have hdk : d ≤ k := by omega
  have hx1 : 1 ≤ 128 * k * g := by nlinarith
  obtain ⟨e0, he1, he2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
  set e := e0 + 1 with he
  set T := 2 ^ e with hT
  have hTR : (T : ℝ) = 2 ^ e := by rw [hT]; push_cast; rfl
  have hT1 : 128 * k * g ≤ T := by rw [hTR]; exact he2.le
  have hT2 : (T : ℝ) ≤ 256 * k * g := by rw [hTR, he, pow_succ]; linarith
  have hT0 : 0 < T := by positivity
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hTn : T ≤ 2 ^ k := by exact_mod_cast hT2.trans hs1
  have hkT : k ^ 2 ≤ T := by exact_mod_cast hs2.trans hT1
  have hkT' : k ≤ 2 ^ e := (Nat.le_self_pow (by norm_num) k).trans hkT
  obtain ⟨W, hWc, hW⟩ := exists_mds (e := e) (k := k) (d := d) (by omega) hkT' hdk
  set P := W.filter fun x => Function.Injective x with hP
  have hPc : T ^ d ≤ 2 * P.card := mds_injective_words hWc hW hd2 hdk hkT
  have hPcR : (T : ℝ) ^ d ≤ 2 * P.card := by exact_mod_cast hPc
  set M := ⌊Fprof D c b k k⌋₊ + 1 with hM
  have hFk := hF1 k le_rfl
  have hM2 : (M : ℝ) ≤ 2 * Fprof D c b k k := by
    have := Nat.floor_le (by linarith : 0 ≤ Fprof D c b k k)
    rw [hM]; push_cast; linarith
  have hMP : M ≤ P.card := by
    have h1 : 4 * Fprof D c b k k ≤ (T : ℝ) ^ d := hs3.trans (by gcongr)
    have : (M : ℝ) ≤ P.card := by linarith
    exact_mod_cast this
  -- choose the subcode
  let I : Finset (Finset (Fin k) × (Fin k → Fin T)) :=
    (Finset.univ.filter fun S : Finset (Fin k) => 1 ≤ S.card ∧ S.card ≤ d) ×ˢ Finset.univ
  let B : Finset (Fin k) × (Fin k → Fin T) → Finset (Fin k → Fin T) := fun a =>
    P.filter fun x => ∀ s ∈ a.1, x s = a.2 s
  let uu : Finset (Fin k) × (Fin k → Fin T) → ℕ := fun a =>
    ⌈Fprof D c b k (k - a.1.card) / (4 * k)⌉₊
  have hImem : ∀ a ∈ I, 1 ≤ a.1.card ∧ a.1.card ≤ d := fun a ha =>
    (Finset.mem_filter.1 (Finset.mem_product.1 ha).1).2
  have hFbig : ∀ a ∈ I, (k : ℝ) ^ 2 + k < Fprof D c b k (k - a.1.card) / (4 * k) := by
    intro a ha
    have := hImem a ha
    rw [lt_div_iff₀ (by positivity)]
    have h := hF2 (k - a.1.card) (by omega)
    linarith
  have huu : ∀ a ∈ I, k ^ 2 + k < uu a := by
    intro a ha
    exact Nat.lt_ceil.2 (by push_cast; exact hFbig a ha)
  obtain ⟨A0, hA0P, hA0c, hA0⟩ := exists_subset_small_inter P hMP I B
    (fun a _ => Finset.filter_subset _ _) uu (fun a ha => by have := huu a ha; omega)
    (by
      intro a ha
      obtain ⟨hr1, hr2⟩ := hImem a ha
      set r := a.1.card with hr
      have hB : ((B a).card : ℝ) ≤ (T : ℝ) ^ (d - r) := by
        have h1 : (B a).card ≤ T ^ (d - r) :=
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ W))).trans
            (mds_fiber hW hdk a.1 hr2 a.2)
        exact_mod_cast h1
      have hF' := Fprof_pos (c := c) (b := b) hD hk1 (k - r)
      have hFr := Fprof_le_pow hD hk1 hratio r (by omega)
      have hTr : 128 * k * g ^ r ≤ (T : ℝ) ^ r := by
        have h1 : (128 * k * g) ^ r ≤ (T : ℝ) ^ r := by gcongr
        refine le_trans ?_ h1
        rw [mul_pow]
        have : (128 * k : ℝ) ≤ (128 * k) ^ r := le_self_pow₀ (by linarith) (by omega)
        gcongr
      have hTd : (T : ℝ) ^ d = T ^ (d - r) * T ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr2]
      have he4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
      have hu : Fprof D c b k (k - r) / (4 * k) ≤ uu a := Nat.le_ceil _
      calc 2 * Real.exp 1 * M * (B a).card ≤
            2 * 4 * (2 * (g ^ r * Fprof D c b k (k - r))) * (T : ℝ) ^ (d - r) := by
              have := hM2.trans (mul_le_mul_of_nonneg_left hFr (by norm_num : (0 : ℝ) ≤ 2))
              gcongr
        _ = Fprof D c b k (k - r) / (4 * k) * (T ^ (d - r) * (128 * k * g ^ r) / 2) := by
              field_simp; ring
        _ ≤ Fprof D c b k (k - r) / (4 * k) * (T ^ (d - r) * T ^ r / 2) := by gcongr
        _ ≤ Fprof D c b k (k - r) / (4 * k) * P.card := by
              rw [← hTd]; gcongr; linarith
        _ ≤ _ := by gcongr)
    (by
      intro a ha
      have h1 : I.card ≤ 2 ^ k * T ^ k := by
        rw [Finset.card_product]
        refine Nat.mul_le_mul ((Finset.card_filter_le _ _).trans ?_) ?_
        · rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have h2 : I.card ≤ 2 ^ (k ^ 2 + k) := by
        refine h1.trans ?_
        rw [pow_add, mul_comm, sq, pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hTn k)
      have h3 : I.card < 2 ^ uu a := h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (huu a ha))
      exact_mod_cast h3)
  have hfib0 : ∀ (S : Finset (Fin k)), 1 ≤ S.card → S.card ≤ d → ∀ u : Fin k → Fin T,
      ((A0.filter fun x => ∀ s ∈ S, x s = u s).card : ℝ) ≤
        Fprof D c b k (k - S.card) / (4 * k) := by
    intro S h1 h2 u
    have ha : (S, u) ∈ I := Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, Finset.mem_univ _⟩
    have h3 := hA0 _ ha
    have h4 : A0 ∩ B (S, u) = A0.filter fun x => ∀ s ∈ S, x s = u s := by
      ext x
      simp only [B, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hA0P h.1, h.2⟩⟩
    rw [h4] at h3
    have h5 : ((A0.filter fun x => ∀ s ∈ S, x s = u s).card : ℝ) + 1 ≤ uu (S, u) := by
      exact_mod_cast h3
    have h6 : (uu (S, u) : ℝ) < Fprof D c b k (k - S.card) / (4 * k) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Fprof_pos hD hk1 _).le (by positivity))
    linarith
  let φ : (Fin k → Fin T) → Fin k → Fin (2 ^ k) := fun x t => Fin.castLE hTn (x t)
  have hφ : Function.Injective φ := fun x y h => funext fun t =>
    Fin.castLE_injective hTn (congrFun h t)
  set A := A0.image φ with hA
  have hfib : ∀ (S : Finset (Fin k)) (bd : ℝ), 0 ≤ bd → (∀ u : Fin k → Fin T,
      ((A0.filter fun x => ∀ s ∈ S, x s = u s).card : ℝ) ≤ bd) → ∀ u : Fin k → Fin (2 ^ k),
      ((A.filter fun x => ∀ s ∈ S, x s = u s).card : ℝ) ≤ bd := by
    intro S bd hbd h u
    rcases (A.filter fun x => ∀ s ∈ S, x s = u s).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
    · rw [h0]; simpa using hbd
    · obtain ⟨hx0A, hx0⟩ := Finset.mem_filter.1 hx0
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hx0A
      have hsub : (A.filter fun x => ∀ s ∈ S, x s = u s) ⊆
          (A0.filter fun x => ∀ s ∈ S, x s = y0 s).image φ := by
        intro x hx
        obtain ⟨hxA, hx⟩ := Finset.mem_filter.1 hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxA
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, fun s hs =>
          Fin.castLE_injective hTn ((hx s hs).trans (hx0 s hs).symm)⟩)
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      exact le_trans (by exact_mod_cast this) (h y0)
  refine ⟨A, ?_, ?_, ?_, T, hT0, hT2, ?_⟩
  · rw [hA, Finset.card_image_of_injective _ hφ, hA0c]
  · intro S hS u
    have hF' := Fprof_pos (c := c) (b := b) hD hk1 (k - S.card)
    refine hfib S _ hF'.le (fun v => ?_) u
    rcases le_or_gt S.card d with h | h
    · refine (hfib0 S hS.card_pos h v).trans (div_le_self hF'.le (by linarith))
    · obtain ⟨S', hS', hS'c⟩ := Finset.exists_subset_card_eq h.le
      have h1 := mds_fiber hW hdk S' hS'c.le v
      rw [hS'c, Nat.sub_self, pow_zero] at h1
      have h2 : (A0.filter fun x => ∀ s ∈ S, x s = v s) ⊆ W.filter fun x => ∀ s ∈ S', x s = v s := by
        intro x hx
        obtain ⟨hxA, hx⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hA0P hxA)).1, fun s hs => hx s (hS' hs)⟩
      have h3 : ((A0.filter fun x => ∀ s ∈ S, x s = v s).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card h2).trans h1
      exact h3.trans (hF1 _ (Nat.sub_le _ _))
  · intro G hG i K hK
    have hF' := Fprof_pos (c := c) (b := b) hD hk1 (k - 1)
    have h1 : ∀ v : Fin (2 ^ k), ((A.filter fun x => x i = v).card : ℝ) ≤
        Fprof D c b k (k - 1) / (4 * k) := by
      intro v
      have h2 := hfib {i} (Fprof D c b k (k - 1) / (4 * k)) (by positivity)
        (fun u => by simpa using hfib0 {i} (by simp) (by simp; omega) u) (fun _ => v)
      simpa using h2
    have h2 : (A.filter fun x => x i ∈ K).card ≤ ∑ v ∈ K, (A.filter fun x => x i = v).card := by
      refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
      intro x hx
      obtain ⟨hxA, hx⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_biUnion.2 ⟨x i, hx, Finset.mem_filter.2 ⟨hxA, rfl⟩⟩
    have h3 : (K.card : ℝ) ≤ 4 * k := by exact_mod_cast hG K hK
    calc _ ≤ ∑ v ∈ K, ((A.filter fun x => x i = v).card : ℝ) := by exact_mod_cast h2
      _ ≤ K.card * (Fprof D c b k (k - 1) / (4 * k)) := by
          rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun v _ => h1 v
      _ ≤ 4 * k * (Fprof D c b k (k - 1) / (4 * k)) := by gcongr
      _ = _ := by field_simp
  · intro m U hUinj hUA
    have hU : ∀ i, ∃ y ∈ A0, φ y = U i := fun i => Finset.mem_image.1 (hUA i)
    choose y hy hyU using hU
    have hyP : ∀ i, y i ∈ W ∧ Function.Injective (y i) := fun i =>
      Finset.mem_filter.1 (hA0P (hy i))
    have h := delta_lower (N := 2 ^ k) (k := k) (d := d)
      ((Finset.univ : Finset (Fin T)).map (Fin.castLEEmb hTn)) (T := T) (by simp) hT0 U
      (fun i t => by
        rw [← hyU i]
        exact Finset.mem_map.2 ⟨y i t, Finset.mem_univ _, rfl⟩)
      (fun i => by
        rw [← hyU i]
        exact (Fin.castLE_injective hTn).comp (hyP i).2)
      (fun i j hij => by
        have hne : y i ≠ y j := fun h => hij (hUinj (by rw [← hyU i, ← hyU j, h]))
        have h1 := hW _ (hyP i).1 _ (hyP j).1 hne
        rw [← hyU i, ← hyU j]
        refine lt_of_le_of_lt (Finset.card_le_card fun t ht => ?_) h1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Fin.castLE_injective hTn (Finset.mem_filter.1 ht).2⟩) (by omega)
    rwa [card_rowPairs_choose] at h

set_option maxHeartbeats 1000000 in
/-- **Theorem 2.** For every profile below the one of Theorem 1 there are codes satisfying all
point- and clique-fiber bounds of that profile, for which no number `m` of rows makes the Janson
or extended Janson exponent a constant fraction of `k m log₂ n`. Here `n = 2^k`. -/
theorem rs_barrier {D c b : ℝ} (hD : 1 ≤ D)
    (hcb : (0 < c ∧ c < 1 / 4) ∨ (c = 1 / 4 ∧ b < 1)) {c0 η : ℝ} (hc0 : 0 < c0) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset (Fin k → Fin (2 ^ k)),
      A.card = ⌊Fprof D c b k k⌋₊ + 1 ∧
      (∀ S : Finset (Fin k), S.Nonempty → ∀ u : Fin k → Fin (2 ^ k),
        ((A.filter fun x => ∀ s ∈ S, x s = u s).card : ℝ) ≤ Fprof D c b k (k - S.card)) ∧
      (∀ G : SimpleGraph (Fin (2 ^ k)),
        (∀ K : Finset (Fin (2 ^ k)), G.IsClique (K : Set (Fin (2 ^ k))) → K.card ≤ 4 * k) →
        ∀ (i : Fin k) (K : Finset (Fin (2 ^ k))), G.IsClique (K : Set (Fin (2 ^ k))) →
          ((A.filter fun x => x i ∈ K).card : ℝ) ≤ Fprof D c b k (k - 1)) ∧
      ∀ (m : ℕ) (U : Fin m → Fin k → Fin (2 ^ k)), Function.Injective U → (∀ i, U i ∈ A) →
        (c0 * k * k * 2 ^ k ≤ m →
          c0 ^ 2 / (2 ^ 23 * D ^ 2) * ((k : ℝ) ^ (2 - 2 * b) * 2 ^ ((1 - 4 * c) * k)) -
            k * (1 / 2) ^ k ≤ deltaJ (1 / 2) U / muJ (1 / 2) k m) ∧
        muJ (1 / 2) k m - deltaJ (1 / 2) U / 2 ≤ η * (k * m * k) ∧
        muJ (1 / 2) k m ^ 2 / (muJ (1 / 2) k m + deltaJ (1 / 2) U) ≤ η * (k * m * k) := by
  have hc : 0 < c := by rcases hcb with h | h <;> [exact h.1; (rw [h.1]; norm_num)]
  have hc4 : c ≤ 1 / 4 := by rcases hcb with h | h <;> [exact h.2.le; exact h.1.le]
  obtain ⟨k2, hk2⟩ := exists_nat_ge (2 / c0)
  filter_upwards [ev_ratio (b := b) hc, ev_lower (b := b) hD hc, ev_sizes (b := b) hD hc hc4,
    (tendsto_Zb hcb).eventually_ge_atTop (2 ^ 22 * D ^ 2 / η ^ 2),
    eventually_ge_atTop (16 + k2)] with k h1 h2 h3 h4 hk
  obtain ⟨A, hA1, hA2, hA3, T, hT0, hT, hA4⟩ :=
    barrier_core hD (by omega) h1 h2.1 h2.2 h3.1 h3.2.1 h3.2.2
  refine ⟨A, hA1, hA2, hA3, fun m U hU hUA => ?_⟩
  have hΔ := hA4 m U hU hUA
  have hΔ0 : 0 ≤ deltaJ (1 / 2) U := deltaJ_nonneg (by norm_num) U
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast (by omega : 16 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hD0 : 0 < D := by linarith
  have hN0 : (0 : ℝ) < 2 ^ k := by positivity
  have hNinv : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  have hkN : (k : ℝ) * (1 / 2) ^ k ≤ 1 := by
    have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    calc _ ≤ 2 ^ k * (1 / 2 : ℝ) ^ k := by gcongr
      _ = 1 := by rw [mul_comm]; exact hNinv
  -- the ratio bound for `m ≥ 2`
  have hrat : 2 ≤ m → 0 < muJ (1 / 2) k m ∧
      (1 / 2 : ℝ) ^ k * ((m.choose 2 : ℝ) * k ^ 2 / (32 * T ^ 2)) - k * (1 / 2) ^ k ≤
        deltaJ (1 / 2) U / muJ (1 / 2) k m := by
    intro hm
    have hP0 : (0 : ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos hm
    have hμ0 : 0 < muJ (1 / 2) k m := by unfold muJ; positivity
    refine ⟨hμ0, ?_⟩
    rw [le_div_iff₀ hμ0]
    refine le_trans (le_of_eq ?_) hΔ
    unfold muJ
    rw [two_mul, pow_add]; ring
  refine ⟨fun hm => ?_, ?_⟩
  · have hm2 : 2 ≤ m := by
      have hkk : (k2 : ℝ) ≤ k := by exact_mod_cast (by omega : k2 ≤ k)
      have h5 : 2 ≤ c0 * k := by
        have := hk2.trans hkk
        rwa [div_le_iff₀ hc0, mul_comm] at this
      have h6 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h7 : (2 : ℝ) ≤ m := by
        refine le_trans ?_ hm
        calc (2 : ℝ) = 2 * 1 * 1 := by norm_num
          _ ≤ c0 * k * k * 2 ^ k := by gcongr; linarith
      exact_mod_cast h7
    have h5 := X_lower (c := c) (b := b) (by omega) hD hT0 hT hm2 hc0.le hm
    have h6 := (hrat hm2).2
    unfold Zb at h5
    linarith
  · rcases Nat.lt_or_ge m 2 with hm | hm
    · have hμ : muJ (1 / 2) k m = 0 := by unfold muJ; rw [Nat.choose_eq_zero_of_lt hm]; simp
      rw [hμ]
      have : 0 ≤ η * ((k : ℝ) * m * k) := by positivity
      constructor
      · linarith
      · simpa using this
    obtain ⟨hμ0, hr⟩ := hrat hm
    set μ := muJ (1 / 2) k m with hμ
    set Δ := deltaJ (1 / 2) U with hΔd
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hsum : 0 < μ + Δ := by linarith
    have hPle : (m.choose 2 : ℝ) ≤ m ^ 2 / 2 := by rw [Nat.cast_choose_two]; nlinarith
    rcases le_or_gt (m : ℝ) (2 * η * k * k * 2 ^ k) with hsmall | hbig
    · have hμle : μ ≤ η * (k * m * k) := by
        rw [hμ]; unfold muJ
        calc (m.choose 2 : ℝ) * (1 / 2) ^ k ≤ m ^ 2 / 2 * (1 / 2) ^ k := by gcongr
          _ = m / 2 * (1 / 2) ^ k * m := by ring
          _ ≤ m / 2 * (1 / 2) ^ k * (2 * η * k * k * 2 ^ k) := by gcongr
          _ = η * (k * m * k) * ((1 / 2) ^ k * 2 ^ k) := by ring
          _ = _ := by rw [hNinv, mul_one]
      refine ⟨by linarith, le_trans ?_ hμle⟩
      rw [div_le_iff₀ hsum]; nlinarith
    · have hext : μ ^ 2 / (μ + Δ) ≤ η * (k * m * k) / 2 := by
        set X := (1 / 2 : ℝ) ^ k * ((m.choose 2 : ℝ) * k ^ 2 / (32 * T ^ 2)) with hX
        have hP0 : (0 : ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos hm
        have hX0 : 0 < X := by positivity
        have h5 : X * μ ≤ μ + Δ := by
          have h6 : X - k * (1 / 2) ^ k ≤ Δ / μ := hr
          rw [le_div_iff₀ hμ0] at h6
          nlinarith
        have h6 : μ ^ 2 / (μ + Δ) ≤ 32 * T ^ 2 / k ^ 2 := by
          rw [div_le_iff₀ hsum]
          have h7 : 32 * (T : ℝ) ^ 2 / k ^ 2 * (X * μ) = μ ^ 2 := by
            rw [hX, hμ]; unfold muJ; field_simp
          rw [← h7]; gcongr
        refine h6.trans ?_
        have hm' : 2 * η * k * k * 2 ^ k ≤ (m : ℝ) := hbig.le
        have h8 := X_lower (c := c) (b := b) (by omega) hD hT0 hT hm (by positivity : 0 ≤ 2 * η)
          (by linarith)
        have hZ : Zb c b k * ((k : ℝ) ^ b * 2 ^ (2 * c * k)) ^ 2 = k ^ 2 * 2 ^ k := Zb_mul hk0
        have hY0 : (0 : ℝ) < k ^ b * 2 ^ (2 * c * k) := by positivity
        have hgle : 2 ^ 22 * gF D c b k ^ 2 ≤ η ^ 2 * (k ^ 4 * 2 ^ k) := by
          have h9 : 2 ^ 22 * D ^ 2 ≤ η ^ 2 * Zb c b k := by
            rwa [div_le_iff₀ (by positivity), mul_comm (Zb c b k)] at h4
          calc _ = 2 ^ 22 * D ^ 2 * (k ^ 2 * ((k : ℝ) ^ b * 2 ^ (2 * c * k)) ^ 2) := by
                unfold gF; ring
            _ ≤ η ^ 2 * Zb c b k * (k ^ 2 * ((k : ℝ) ^ b * 2 ^ (2 * c * k)) ^ 2) := by gcongr
            _ = η ^ 2 * k ^ 2 * (Zb c b k * ((k : ℝ) ^ b * 2 ^ (2 * c * k)) ^ 2) := by ring
            _ = _ := by rw [hZ]; ring
        have hT' : (T : ℝ) ^ 2 ≤ (256 * k * gF D c b k) ^ 2 := by gcongr
        calc 32 * (T : ℝ) ^ 2 / k ^ 2 ≤ 32 * (256 * k * gF D c b k) ^ 2 / k ^ 2 := by gcongr
          _ = 2 ^ 22 * gF D c b k ^ 2 / 2 := by field_simp; ring
          _ ≤ η ^ 2 * (k ^ 4 * 2 ^ k) / 2 := by gcongr
          _ ≤ η * k ^ 2 * (2 * η * k * k * 2 ^ k) / 2 := by
              have : 0 ≤ η ^ 2 * (k ^ 4 * 2 ^ k) := by positivity
              nlinarith
          _ ≤ η * k ^ 2 * m / 2 := by gcongr
          _ = _ := by ring
      constructor
      · have h9 : μ - Δ / 2 ≤ 2 * (μ ^ 2 / (μ + Δ)) := by
          rw [mul_div_assoc', le_div_iff₀ hsum]
          nlinarith [sq_nonneg (μ - Δ), sq_nonneg μ]
        linarith
      · have : 0 ≤ μ ^ 2 / (μ + Δ) := by positivity
        linarith

/-- The lower bound on `Δ/μ` in Theorem 2 diverges. -/
theorem barrier_ratio_tendsto {D c b c0 : ℝ} (hD : 1 ≤ D)
    (hcb : (0 < c ∧ c < 1 / 4) ∨ (c = 1 / 4 ∧ b < 1)) (hc0 : 0 < c0) :
    Tendsto (fun k : ℕ => c0 ^ 2 / (2 ^ 23 * D ^ 2) *
      ((k : ℝ) ^ (2 - 2 * b) * 2 ^ ((1 - 4 * c) * k)) - k * (1 / 2) ^ k) atTop atTop := by
  have hD0 : 0 < D := by linarith
  have h1 := (tendsto_Zb hcb).const_mul_atTop (by positivity : 0 < c0 ^ 2 / (2 ^ 23 * D ^ 2))
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_atTop_add_const_right _ (-1) h1)
  have hkN : (k : ℝ) * (1 / 2) ^ k ≤ 1 := by
    have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    calc _ ≤ 2 ^ k * (1 / 2 : ℝ) ^ k := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  unfold Zb
  linarith

/-- All cliques of `G(n,1/2)` have at most `4 log₂ n` vertices, with high probability. -/
theorem clique_whp : Whp half (fun n G => ∀ K : Finset (Fin n),
    G.IsClique (K : Set (Fin n)) → (K.card : ℝ) ≤ 4 * lg n) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(Real.log 2 * lg n))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_lg.const_mul_atTop (Real.log_pos (by norm_num)))
  refine whp_of_le _ hlim ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  classical
  have hL := one_le_lg hn
  have hhalf : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
  set t := ⌊4 * lg n⌋₊ + 1 with ht
  have ht1 : 4 * lg n < t := by rw [ht]; push_cast; exact Nat.lt_floor_add_one _
  have h1 : GP (Fin n) half (fun G => ¬ ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) →
      (K.card : ℝ) ≤ 4 * lg n) ≤ GP (Fin n) half (fun G =>
        ∃ K ∈ (Finset.univ : Finset (Fin n)).powersetCard t, G.IsClique (K : Set (Fin n))) := by
    refine GP_mono _ fun G hG => ?_
    push Not at hG
    obtain ⟨K, hK, hKc⟩ := hG
    have h2 : t ≤ K.card := by
      rw [ht]
      exact (Nat.floor_lt (by linarith)).2 hKc
    obtain ⟨K', hK', hKc'⟩ := Finset.exists_subset_card_eq h2
    exact ⟨K', Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hKc'⟩,
      hK.subset (by exact_mod_cast hK')⟩
  refine h1.trans ((GP_exists_le _ _ _).trans ?_)
  have h2 : ∀ K ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      GP (Fin n) half (fun G => G.IsClique (K : Set (Fin n))) ≤
        Real.exp (-(Real.log 2 * (t * (t - 1) / 2))) := by
    intro K hK
    have hKc := (Finset.mem_powersetCard.1 hK).2
    rw [GP_eq, hhalf]
    refine (Pr_mono (Q' := fun X => pairsIn K ⊆ X) (by norm_num) (by norm_num) ?_).trans ?_
    · intro X _ hX e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv, huv⟩ := mem_pairsIn.1 he
        exact (graphOf_adj.1 (hX hu hv huv)).1
    · rw [Pr_subset (pairsIn_subset_pairs K), ← Real.rpow_natCast, card_pairsIn, hKc,
        one_div, Real.inv_rpow (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  have h3 : ((n.choose t : ℕ) : ℝ) ≤ Real.exp (Real.log 2 * (t * lg n)) := by
    have : ((n.choose t : ℕ) : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
    refine this.trans (le_of_eq ?_)
    calc (n : ℝ) ^ t = Real.exp (Real.log 2 * lg n) ^ t := by rw [exp_lg (by omega : 0 < n)]
      _ = Real.exp (t * (Real.log 2 * lg n)) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; ring
  calc _ ≤ Real.exp (Real.log 2 * (t * lg n)) * Real.exp (-(Real.log 2 * (t * (t - 1) / 2))) := by
        gcongr
    _ = Real.exp (-(Real.log 2 * (t * ((t - 1) / 2 - lg n)))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_
          (Real.log_nonneg (by norm_num))))
        nlinarith

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
