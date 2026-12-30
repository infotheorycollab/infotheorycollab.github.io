import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Alphabet
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.InfoBound

/-! # Energy, covariance and mutual information of the block alphabet -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open Finset

/-- What the block alphabet needs from its transition `g`: values in `[-1, 1]`, fast tails, and a
lattice sum of the deficit at most `d`. -/
structure IsPulse (g : ℝ → ℝ) (d Kt : ℝ) : Prop where
  pos : 0 < Kt
  bound : ∀ t, |g t| ≤ 1
  lattice : ∀ F : Finset ℤ, ∑ k ∈ F, (1 - g k ^ 2) ≤ d
  left : ∀ t < 0, |g t + 1| ≤ Kt / (1 + |t|) ^ 8
  right : ∀ t, 0 ≤ t → |g t - 1| ≤ Kt / (1 + |t|) ^ 8

/-- Overshoot of the raw block waveform. -/
noncomputable def ovr (L K : ℕ) (Kt : ℝ) : ℝ := K * (Kt * (2 / L) ^ 8)

variable {g : ℝ → ℝ} {d Kt : ℝ} {L K : ℕ}

namespace IsPulse

lemma over_nonneg (h : IsPulse g d Kt) : 0 ≤ ovr L K Kt := by
  have := h.pos; unfold ovr; positivity

lemma abs_raw_le (h : IsPulse g d Kt) (hL : 0 < L) (a : Fin L × (Fin (K + 1) → Bool)) (t : ℝ) :
    |raw g L K a t| ≤ 1 + ovr L K Kt := by
  obtain ⟨v, h1, h2, -⟩ := raw_structure h.bound h.left h.right h.pos.le hL a t
  have h3 : raw g L K a t = v + (raw g L K a t - v) := by ring
  rw [h3]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma sum_deficit_le (h : IsPulse g d Kt) (N θ j : ℕ) :
    ∑ k ∈ range N, (1 - g ((k : ℝ) - (θ + j * L)) ^ 2) ≤ d := by
  have hinj : Set.InjOn (fun k : ℕ => (k : ℤ) - (θ + j * L)) (range N : Finset ℕ) := by
    intro a _ b _ hab
    simp only at hab; omega
  refine le_trans (le_of_eq ?_) (h.lattice ((range N).image fun k : ℕ => (k : ℤ) - (θ + j * L)))
  rw [sum_image hinj]
  refine sum_congr rfl fun k _ => ?_
  push_cast; rfl

end IsPulse

lemma raw_flip (θ : Fin L) (σ : Fin (K + 1) → Bool) (t : ℝ) :
    raw g L K (θ, flipAll σ) t = -raw g L K (θ, σ) t := by
  unfold raw
  simp only [sg_flipAll]
  rw [neg_add, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by ring

lemma sum_raw (t : ℝ) : ∑ a, raw g L K a t = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun θ _ => ?_
  have h := Equiv.sum_comp (flipAll (K := K)) fun σ => raw g L K (θ, σ) t
  simp_rw [raw_flip] at h
  rw [sum_neg_distrib] at h
  linarith

/-- Number of sign words. -/
noncomputable def nσ (K : ℕ) : ℝ := (Fintype.card (Fin (K + 1) → Bool) : ℝ)

lemma nσ_pos : 0 < nσ K := by unfold nσ; exact_mod_cast Fintype.card_pos

lemma card_alphabet : (Fintype.card (Fin L × (Fin (K + 1) → Bool)) : ℝ) = L * nσ K := by
  rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rfl

lemma sum_change {j : ℕ} (hj : j < K) :
    ∑ σ : Fin (K + 1) → Bool, (1 - sg σ j * sg σ (j + 1)) / 2 = nσ K / 2 := by
  rw [← sum_div, sum_sub_distrib, sum_sg_mul (by omega) (by omega), if_neg (by omega)]
  simp [nσ]

/-- Average sampled energy of the raw letters. -/
lemma sum_energy (h : IsPulse g d Kt) (hL : 0 < L) :
    (L * nσ K) * ((K * L : ℕ) * (1 - 2 * ovr L K Kt) - K * d / 2)
      ≤ ∑ a, ∑ k ∈ range (K * L), raw g L K a k ^ 2 := by
  set e := ovr L K Kt with he
  have h1 : ∀ (a : Fin L × (Fin (K + 1) → Bool)) (k : ℕ), 1 - 2 * e
      - ∑ j ∈ range K, (1 - sg a.2 j * sg a.2 (j + 1)) / 2
        * (1 - g ((k : ℝ) - (a.1 + j * L)) ^ 2) ≤ raw g L K a k ^ 2 := fun a k => by
    obtain ⟨v, h2, h3, h4⟩ := raw_structure h.bound h.left h.right h.pos.le hL a (k : ℝ)
    have h5 : |v * (raw g L K a k - v)| ≤ e := by
      rw [abs_mul]
      calc _ ≤ 1 * e := mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
        _ = e := one_mul e
    have h6 := (abs_le.1 h5).1
    nlinarith [sq_nonneg (raw g L K a k - v)]
  have h7 : ∀ a : Fin L × (Fin (K + 1) → Bool), (K * L : ℕ) * (1 - 2 * e)
      - ∑ j ∈ range K, (1 - sg a.2 j * sg a.2 (j + 1)) / 2 * d
      ≤ ∑ k ∈ range (K * L), raw g L K a k ^ 2 := fun a => by
    refine le_trans ?_ (sum_le_sum fun k _ => h1 a k)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
    refine sub_le_sub_left (sum_le_sum fun j hj => ?_) _
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (h.sum_deficit_le _ _ _) ?_
    have hj' := mem_range.1 hj
    rcases sg_cases a.2 (show j < K + 1 by omega) with h | h <;>
    rcases sg_cases a.2 (show j + 1 < K + 1 by omega) with h' | h' <;> rw [h, h'] <;> norm_num
  refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => h7 a)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_alphabet, Fintype.sum_prod_type]
  have h8 : ∀ θ : Fin L, ∑ σ : Fin (K + 1) → Bool, ∑ j ∈ range K,
      (1 - sg σ j * sg σ (j + 1)) / 2 * d = K * (nσ K / 2 * d) := fun θ => by
    rw [sum_comm]
    calc _ = ∑ j ∈ range K, nσ K / 2 * d := sum_congr rfl fun j hj => by
          rw [← sum_mul, sum_change (mem_range.1 hj)]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  simp only [h8 ⟨0, hL⟩]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Correlation of two samples of the raw letters. -/
lemma sum_corr (h : IsPulse g d Kt) (hL : 0 < L) (he : ovr L K Kt ≤ 1) {k l : ℕ}
    (hk : k < K * L) (hl : l < K * L) :
    |∑ a, raw g L K a k * raw g L K a l|
      ≤ (L * nσ K) * (tri L (gap k l) + 3 * Kt * C8 / L) := by
  classical
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set b : ℕ → Fin L → ℝ := fun k θ =>
    ∑ j ∈ range K, Kt / (1 + |(k : ℝ) - (θ + j * L)|) ^ 8 with hb
  have hb0 : ∀ k θ, 0 ≤ b k θ := fun k θ => sum_nonneg fun j _ => by have := h.pos; positivity
  have hbs : ∀ k, ∑ θ, b k θ ≤ Kt * C8 := fun k => by
    have h1 : ∑ θ, b k θ = Kt * ∑ θ : Fin L, ∑ j ∈ range K,
        1 / (1 + |(k : ℝ) - (θ + j * L)|) ^ 8 := by
      rw [mul_sum]
      refine sum_congr rfl fun θ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (sum_offsets_le k) h.pos.le
  have hS : ∑ a : Fin L × (Fin (K + 1) → Bool), sg a.2 (cell L a.1 k) * sg a.2 (cell L a.1 l)
      = nσ K * ((univ.filter fun θ : Fin L => cell L θ k = cell L θ l).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ θ : Fin L, ∑ σ : Fin (K + 1) → Bool, sg σ (cell L θ k) * sg σ (cell L θ l)
        = if cell L θ k = cell L θ l then nσ K else 0 := fun θ =>
      sum_sg_mul (Nat.lt_succ_of_le (cell_le θ.2 hk)) (Nat.lt_succ_of_le (cell_le θ.2 hl))
    simp only [h1]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hterm : ∀ a : Fin L × (Fin (K + 1) → Bool), |raw g L K a k * raw g L K a l
      - sg a.2 (cell L a.1 k) * sg a.2 (cell L a.1 l)| ≤ 2 * b k a.1 + b l a.1 := fun a => by
    have h1 := raw_near_sign h.left h.right h.pos.le a hk
    have h2 := raw_near_sign h.left h.right h.pos.le a hl
    have h3 : |raw g L K a l| ≤ 2 := (h.abs_raw_le hL a l).trans (by linarith)
    have h4 := abs_sg a.2 (Nat.lt_succ_of_le (cell_le a.1.2 hk))
    have e : raw g L K a k * raw g L K a l - sg a.2 (cell L a.1 k) * sg a.2 (cell L a.1 l)
        = raw g L K a l * (raw g L K a k - sg a.2 (cell L a.1 k))
          + sg a.2 (cell L a.1 k) * (raw g L K a l - sg a.2 (cell L a.1 l)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, h4, one_mul]
    exact add_le_add (mul_le_mul h3 h1 (abs_nonneg _) zero_le_two) h2
  have hsplit : ∑ a, raw g L K a k * raw g L K a l
      = ∑ a : Fin L × (Fin (K + 1) → Bool), sg a.2 (cell L a.1 k) * sg a.2 (cell L a.1 l)
        + ∑ a : Fin L × (Fin (K + 1) → Bool), (raw g L K a k * raw g L K a l
          - sg a.2 (cell L a.1 k) * sg a.2 (cell L a.1 l)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hA : |∑ a : Fin L × (Fin (K + 1) → Bool), sg a.2 (cell L a.1 k) * sg a.2 (cell L a.1 l)|
      ≤ nσ K * (L * tri L (gap k l)) := by
    rw [hS, abs_of_nonneg (mul_nonneg nσ_pos.le (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (card_same_cell hL) nσ_pos.le
  have hB : |∑ a : Fin L × (Fin (K + 1) → Bool), (raw g L K a k * raw g L K a l
      - sg a.2 (cell L a.1 k) * sg a.2 (cell L a.1 l))| ≤ nσ K * (3 * (Kt * C8)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hterm a).trans ?_)
    rw [Fintype.sum_prod_type]
    have h1 : ∀ θ : Fin L, ∑ _σ : Fin (K + 1) → Bool, (2 * b k θ + b l θ)
        = nσ K * (2 * b k θ + b l θ) := fun θ => by
      rw [sum_const, card_univ, nsmul_eq_mul]; rfl
    simp only [h1]
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ nσ_pos.le
    linarith [hbs k, hbs l]
  refine (add_le_add hA hB).trans (le_of_eq ?_)
  field_simp

/-- Exchange of letters and samples in the squared overlaps. -/
lemma sum_sq_exchange {A : Type*} [Fintype A] (f : A → ℕ → ℝ) (n : ℕ) :
    ∑ a, ∑ b, (∑ k ∈ range n, f a k * f b k) ^ 2
      = ∑ k ∈ range n, ∑ l ∈ range n, (∑ a, f a k * f a l) ^ 2 := by
  have h1 : ∀ a b, (∑ k ∈ range n, f a k * f b k) ^ 2
      = ∑ k ∈ range n, ∑ l ∈ range n, (f a k * f a l) * (f b k * f b l) := fun a b => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h2 : ∀ k l, (∑ a, f a k * f a l) ^ 2 = ∑ a, ∑ b, (f a k * f a l) * (f b k * f b l) :=
    fun k l => by rw [sq, sum_mul_sum]
  simp_rw [h1, h2]
  calc _ = ∑ a, ∑ k ∈ range n, ∑ b, ∑ l ∈ range n, (f a k * f a l) * (f b k * f b l) :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ k ∈ range n, ∑ a, ∑ b, ∑ l ∈ range n, (f a k * f a l) * (f b k * f b l) := sum_comm
    _ = ∑ k ∈ range n, ∑ a, ∑ l ∈ range n, ∑ b, (f a k * f a l) * (f b k * f b l) :=
        sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_comm

/-- Average squared overlap of two raw letters. -/
lemma sum_overlap (h : IsPulse g d Kt) (hL : 0 < L) (he : ovr L K Kt ≤ 1) :
    ∑ a, ∑ b, (∑ k ∈ range (K * L), raw g L K a k * raw g L K b k) ^ 2
      ≤ (L * nσ K) ^ 2 * ((K * L : ℕ) * ((2 * L ^ 2 + 1) / (3 * L) + 2 * (3 * Kt * C8)
        + K * (3 * Kt * C8) ^ 2 / L)) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set c := 3 * Kt * C8 with hc
  have hc0 : 0 ≤ c := by have := h.pos; have := C8_nonneg; positivity
  set n := K * L with hn
  rw [sum_sq_exchange]
  have h1 : ∀ k ∈ range n, ∀ l ∈ range n, (∑ a, raw g L K a k * raw g L K a l) ^ 2
      ≤ (L * nσ K) ^ 2 * (tri L (gap k l) ^ 2 + 2 * c / L * tri L (gap k l) + c ^ 2 / L ^ 2) := by
    intro k hk l hl
    have h2 := sum_corr h hL he (mem_range.1 hk) (mem_range.1 hl)
    rw [← sq_abs]
    calc _ ≤ ((L * nσ K) * (tri L (gap k l) + c / L)) ^ 2 := by gcongr
      _ = _ := by ring
  refine (sum_le_sum fun k hk => sum_le_sum fun l hl => h1 k hk l hl).trans ?_
  simp_rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp_rw [sum_add_distrib, ← mul_sum]
  have h3 := sum_square_le (n := n) (fun t => sq_nonneg (tri L t))
    (fun t ht => by rw [tri_of_le ht]; ring) hL
  have h4 := sum_square_le (n := n) (fun t => tri_nonneg L t) (fun t ht => tri_of_le ht) hL
  rw [sum_tri_sq hL] at h3
  rw [sum_tri hL] at h4
  have h5 : ∑ _k ∈ range n, ∑ _l ∈ range n, c ^ 2 / (L : ℝ) ^ 2 = n * (K * c ^ 2 / L) := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [hn]; push_cast; field_simp
  rw [h5]
  have h6 : 2 * c / L * ∑ k ∈ range n, ∑ l ∈ range n, tri L (gap k l) ≤ 2 * c / L * (n * L) := by
    gcongr
  have h7 : 2 * c / L * ((n : ℝ) * L) = n * (2 * c) := by field_simp
  rw [h7] at h6
  linarith

/-- The normalized block alphabet at signal-to-noise ratio `ρ`. -/
noncomputable def letter (g : ℝ → ℝ) (L K : ℕ) (Kt ρ : ℝ) (a : Fin L × (Fin (K + 1) → Bool))
    (k : Fin (K * L)) : ℝ :=
  Real.sqrt ρ * ((1 + ovr L K Kt)⁻¹ * raw g L K a (k : ℕ))

lemma letter_energy_le (h : IsPulse g d Kt) (hL : 0 < L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : Fin L × (Fin (K + 1) → Bool)) : en (letter g L K Kt ρ) a ≤ ρ * (K * L : ℕ) := by
  have he := h.over_nonneg (L := L) (K := K)
  have h1 : ∀ k : Fin (K * L), letter g L K Kt ρ a k ^ 2 ≤ ρ := fun k => by
    rw [letter, mul_pow, Real.sq_sqrt hρ]
    have h2 : ((1 + ovr L K Kt)⁻¹ * raw g L K a (k : ℕ)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos (inv_pos.2 (by linarith)),
        inv_mul_le_iff₀ (by linarith), mul_one]
      exact h.abs_raw_le hL a _
    calc _ ≤ ρ * 1 := by gcongr
      _ = ρ := mul_one ρ
  refine (sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Mutual information of the block alphabet.** -/
theorem letter_info (h : IsPulse g d Kt) (hd : 0 ≤ d) (hL : 0 < L) (hK : 0 < K)
    (he : ovr L K Kt ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hE : ρ * (K * L : ℕ) ≤ 1) :
    ρ * (K * L : ℕ) / 2 * (1 - 4 * ovr L K Kt) - ρ * K * d / 4
      - ρ ^ 2 / 4 * ((K * L : ℕ) * ((2 * L ^ 2 + 1) / (3 * L) + 2 * (3 * Kt * C8)
        + K * (3 * Kt * C8) ^ 2 / L)) - (1 + C0) * (ρ * (K * L : ℕ)) ^ 3
      ≤ blockInfo (letter g L K Kt ρ) := by
  classical
  haveI : NeZero L := ⟨hL.ne'⟩
  set e := ovr L K Kt with hedef
  have he0 : 0 ≤ e := h.over_nonneg
  set n := K * L with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.mul_pos hK hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set card : ℝ := L * nσ K with hcard
  have hc0 : 0 < card := mul_pos hLr nσ_pos
  set s := ρ * ((1 + e)⁻¹) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ ρ := by
    have h1 : (1 + e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : ((1 + e)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
    calc s ≤ ρ * 1 := by rw [hs]; gcongr
      _ = ρ := mul_one ρ
  have hs2 : ρ * (1 - 2 * e) ≤ s := by
    rw [hs]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg he0 he0, mul_nonneg he0 (mul_nonneg he0 he0)]
  have hsq : ∀ a k, letter g L K Kt ρ a k ^ 2 = s * raw g L K a (k : ℕ) ^ 2 := fun a k => by
    rw [letter, mul_pow, Real.sq_sqrt hρ.le, hs]; ring
  have hpr : ∀ a b k, letter g L K Kt ρ a k * letter g L K Kt ρ b k
      = s * (raw g L K a (k : ℕ) * raw g L K b (k : ℕ)) := fun a b k => by
    have := Real.mul_self_sqrt hρ.le
    simp only [letter, hs, ← hedef]
    linear_combination ((1 + e)⁻¹) ^ 2 * raw g L K a (k : ℕ) * raw g L K b (k : ℕ) * this
  have hEn : card * (ρ * n * (1 - 4 * e) - ρ * K * d / 2) ≤ ∑ a, en (letter g L K Kt ρ) a := by
    have h1 : ∑ a, en (letter g L K Kt ρ) a
        = s * ∑ a, ∑ k ∈ range n, raw g L K a k ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [en, sum_congr rfl fun k _ => hsq a k, ← mul_sum,
        Fin.sum_univ_eq_sum_range (fun k : ℕ => raw g L K a (k : ℝ) ^ 2)]
    rw [h1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_energy h hL) hs0)
    rw [← hedef, ← hcard, ← hn]
    have h2 : ρ * n * (1 - 4 * e) - ρ * K * d / 2 ≤ s * (n * (1 - 2 * e) - K * d / 2) := by
      have h3 : 0 ≤ (s - ρ * (1 - 2 * e)) * n := mul_nonneg (by linarith) hn0.le
      have h4 : 0 ≤ (ρ - s) * (K * d / 2) := mul_nonneg (by linarith) (by positivity)
      have h5 : 0 ≤ (ρ - s) * (n * e) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    calc _ ≤ card * (s * (n * (1 - 2 * e) - K * d / 2)) := by gcongr
      _ = _ := by ring
  have hOv : ∑ a, ∑ b, ov (letter g L K Kt ρ) a b ^ 2
      ≤ card ^ 2 * (ρ ^ 2 * (n * ((2 * L ^ 2 + 1) / (3 * L) + 2 * (3 * Kt * C8)
        + K * (3 * Kt * C8) ^ 2 / L))) := by
    have h1 : ∑ a, ∑ b, ov (letter g L K Kt ρ) a b ^ 2
        = s ^ 2 * ∑ a, ∑ b, (∑ k ∈ range n, raw g L K a k * raw g L K b k) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [ov, sum_congr rfl fun k _ => hpr a b k, ← mul_sum,
        Fin.sum_univ_eq_sum_range (fun k : ℕ => raw g L K a (k : ℝ) * raw g L K b (k : ℝ))]
      ring
    rw [h1]
    have h2 := sum_overlap h hL he
    have h3 : 0 ≤ ∑ a, ∑ b, (∑ k ∈ range n, raw g L K a k * raw g L K b k) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h4 : s ^ 2 ≤ ρ ^ 2 := by gcongr
    calc _ ≤ ρ ^ 2 * ∑ a, ∑ b, (∑ k ∈ range n, raw g L K a k * raw g L K b k) ^ 2 := by gcongr
      _ ≤ ρ ^ 2 * _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hcen : ∀ k, ∑ a, letter g L K Kt ρ a k = 0 := fun k => by
    simp only [letter]
    rw [← mul_sum, ← mul_sum, sum_raw, mul_zero, mul_zero]
  have main := info_lower hcen (mul_pos hρ hn0) hE (letter_energy_le h hL hρ.le)
  rw [card_alphabet, ← hcard] at main
  have h1 : ρ * n * (1 - 4 * e) - ρ * K * d / 2 ≤ (∑ a, en (letter g L K Kt ρ) a) / card := by
    rw [le_div_iff₀ hc0]; linarith
  have h2 : (∑ a, ∑ b, ov (letter g L K Kt ρ) a b ^ 2) / card ^ 2
      ≤ ρ ^ 2 * (n * ((2 * L ^ 2 + 1) / (3 * L) + 2 * (3 * Kt * C8)
        + K * (3 * Kt * C8) ^ 2 / L)) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
