import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Bernstein
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Triangle

/-! # The block alphabet: random signs with a random offset, joined by bandlimited transitions -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open Finset

/-! ### Signs -/

/-- The `j`-th sign of a word, as a real number (zero beyond the word). -/
def sg {K : ℕ} (σ : Fin (K + 1) → Bool) (j : ℕ) : ℝ :=
  if h : j < K + 1 then cond (σ ⟨j, h⟩) 1 (-1) else 0

section Signs

variable {K : ℕ}

lemma sg_sq (σ : Fin (K + 1) → Bool) {j : ℕ} (h : j < K + 1) : sg σ j ^ 2 = 1 := by
  rw [sg, dif_pos h]; cases σ ⟨j, h⟩ <;> norm_num

lemma sg_cases (σ : Fin (K + 1) → Bool) {j : ℕ} (h : j < K + 1) : sg σ j = 1 ∨ sg σ j = -1 := by
  rw [sg, dif_pos h]; cases σ ⟨j, h⟩ <;> simp

lemma abs_sg (σ : Fin (K + 1) → Bool) {j : ℕ} (h : j < K + 1) : |sg σ j| = 1 := by
  rcases sg_cases σ h with h | h <;> rw [h] <;> norm_num

/-- Flip one sign. -/
def flip1 (i : Fin (K + 1)) : (Fin (K + 1) → Bool) ≃ (Fin (K + 1) → Bool) where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by simp
  right_inv σ := by simp

/-- Flip all signs. -/
def flipAll : (Fin (K + 1) → Bool) ≃ (Fin (K + 1) → Bool) where
  toFun σ := fun i => !σ i
  invFun σ := fun i => !σ i
  left_inv σ := by simp
  right_inv σ := by simp

lemma sg_flipAll (σ : Fin (K + 1) → Bool) (j : ℕ) : sg (flipAll σ) j = -sg σ j := by
  by_cases h : j < K + 1
  · simp only [sg, dif_pos h, flipAll, Equiv.coe_fn_mk]
    cases σ ⟨j, h⟩ <;> simp
  · simp only [sg, dif_neg h, neg_zero]

lemma sum_sg_mul {i j : ℕ} (hi : i < K + 1) (hj : j < K + 1) :
    ∑ σ : Fin (K + 1) → Bool, sg σ i * sg σ j
      = if i = j then (Fintype.card (Fin (K + 1) → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [sum_congr rfl fun σ _ => by rw [← sq, sg_sq σ hi]]; simp
  · have h1 : ∀ σ : Fin (K + 1) → Bool, sg (flip1 ⟨i, hi⟩ σ) i * sg (flip1 ⟨i, hi⟩ σ) j
        = -(sg σ i * sg σ j) := fun σ => by
      have e1 : sg (flip1 ⟨i, hi⟩ σ) i = -sg σ i := by
        simp only [sg, dif_pos hi, flip1, Equiv.coe_fn_mk, Function.update_self]
        cases σ ⟨i, hi⟩ <;> simp
      have e2 : sg (flip1 ⟨i, hi⟩ σ) j = sg σ j := by
        have h0 : flip1 ⟨i, hi⟩ σ ⟨j, hj⟩ = σ ⟨j, hj⟩ :=
          Function.update_of_ne (fun hc => h (congrArg Fin.val hc).symm) _ _
        simp only [sg, dif_pos hj, h0]
      rw [e1, e2]; ring
    have h2 := Equiv.sum_comp (flip1 (⟨i, hi⟩ : Fin (K + 1))) fun σ => sg σ i * sg σ j
    simp_rw [h1] at h2
    rw [sum_neg_distrib] at h2
    linarith

end Signs

/-! ### Lattice sums -/

/-- The constant `2 ∑ (1 + t)^{-8}`. -/
noncomputable def C8 : ℝ := 2 * ∑' t : ℕ, 1 / (1 + (t : ℝ)) ^ 8

lemma summable_inv8 : Summable fun t : ℕ => 1 / (1 + (t : ℝ)) ^ 8 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 8 by norm_num))
  refine h.congr fun t => ?_
  push_cast; rw [add_comm]

lemma C8_nonneg : 0 ≤ C8 := by
  have h : 0 ≤ ∑' t : ℕ, 1 / (1 + (t : ℝ)) ^ 8 := tsum_nonneg fun t => by positivity
  unfold C8; linarith

lemma sum_inv8_le (k N : ℕ) : ∑ n ∈ range N, 1 / (1 + (gap k n : ℝ)) ^ 8 ≤ C8 := by
  have hnn : ∀ t : ℕ, 0 ≤ 1 / (1 + (t : ℝ)) ^ 8 := fun t => by positivity
  have h1 : ∑ n ∈ (range N).filter (· ≤ k), 1 / (1 + (gap k n : ℝ)) ^ 8
      ≤ ∑' t : ℕ, 1 / (1 + (t : ℝ)) ^ 8 := by
    have hinj : Set.InjOn (fun n => k - n) ((range N).filter (· ≤ k) : Finset ℕ) := by
      intro a ha b hb hab
      have := (mem_filter.1 (mem_coe.1 ha)).2; have := (mem_filter.1 (mem_coe.1 hb)).2
      simp only at hab; omega
    calc _ = ∑ n ∈ (range N).filter (· ≤ k), 1 / (1 + ((k - n : ℕ) : ℝ)) ^ 8 :=
          sum_congr rfl fun n hn => by
            have := (mem_filter.1 hn).2
            have : gap k n = k - n := by unfold gap; omega
            rw [this]
      _ = ∑ t ∈ ((range N).filter (· ≤ k)).image (fun n => k - n), 1 / (1 + (t : ℝ)) ^ 8 :=
          (sum_image (f := fun t : ℕ => 1 / (1 + (t : ℝ)) ^ 8) hinj).symm
      _ ≤ _ := summable_inv8.sum_le_tsum _ fun t _ => hnn t
  have h2 : ∑ n ∈ (range N).filter (fun n => ¬ n ≤ k), 1 / (1 + (gap k n : ℝ)) ^ 8
      ≤ ∑' t : ℕ, 1 / (1 + (t : ℝ)) ^ 8 := by
    have hinj : Set.InjOn (fun n => n - k) ((range N).filter (fun n => ¬ n ≤ k) : Finset ℕ) := by
      intro a ha b hb hab
      have := (mem_filter.1 (mem_coe.1 ha)).2; have := (mem_filter.1 (mem_coe.1 hb)).2
      simp only at hab; omega
    calc _ = ∑ n ∈ (range N).filter (fun n => ¬ n ≤ k), 1 / (1 + ((n - k : ℕ) : ℝ)) ^ 8 :=
          sum_congr rfl fun n hn => by
            have := (mem_filter.1 hn).2
            have : gap k n = n - k := by unfold gap; omega
            rw [this]
      _ = ∑ t ∈ ((range N).filter (fun n => ¬ n ≤ k)).image (fun n => n - k),
            1 / (1 + (t : ℝ)) ^ 8 :=
          (sum_image (f := fun t : ℕ => 1 / (1 + (t : ℝ)) ^ 8) hinj).symm
      _ ≤ _ := summable_inv8.sum_le_tsum _ fun t _ => hnn t
  rw [← sum_filter_add_sum_filter_not (range N) (· ≤ k)]
  unfold C8; linarith

lemma abs_sub_eq_gap (k n : ℕ) : |(k : ℝ) - n| = gap k n := by
  rcases le_total k n with h | h
  · have h1 : gap k n = n - k := by unfold gap; omega
    have h2 : (k : ℝ) ≤ n := by exact_mod_cast h
    rw [h1, abs_of_nonpos (by linarith), Nat.cast_sub h]; ring
  · have h1 : gap k n = k - n := by unfold gap; omega
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast h
    rw [h1, abs_of_nonneg (by linarith), Nat.cast_sub h]

/-- Two-dimensional reindexing `(θ, j) ↦ θ + j L`. -/
lemma sum_offsets_le {L K : ℕ} (k : ℕ) :
    ∑ θ : Fin L, ∑ j ∈ range K, 1 / (1 + |(k : ℝ) - (θ + j * L)|) ^ 8 ≤ C8 := by
  classical
  have h1 : ∀ (θ : Fin L) (j : ℕ), 1 / (1 + |(k : ℝ) - (θ + j * L)|) ^ 8
      = 1 / (1 + (gap k (θ + j * L) : ℝ)) ^ 8 := fun θ j => by
    rw [← abs_sub_eq_gap]; push_cast; rfl
  simp_rw [h1]
  rw [← sum_product']
  have hinj : Set.InjOn (fun p : Fin L × ℕ => (p.1 : ℕ) + p.2 * L)
      ((univ : Finset (Fin L)) ×ˢ range K : Finset (Fin L × ℕ)) := by
    rintro ⟨θ, j⟩ - ⟨θ', j'⟩ - h
    simp only at h
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) θ.2
    have h2 : j = j' := by
      have e1 : ((θ : ℕ) + j * L) / L = j := by
        rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt θ.2, zero_add]
      have e2 : ((θ' : ℕ) + j' * L) / L = j' := by
        rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt θ'.2, zero_add]
      rw [← e1, h, e2]
    subst h2
    exact Prod.ext (Fin.ext (by simpa using h)) rfl
  rw [← sum_image (f := fun n : ℕ => 1 / (1 + (gap k n : ℝ)) ^ 8) hinj]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity)
    (sum_inv8_le k (K * L))
  obtain ⟨⟨θ, j⟩, hp, rfl⟩ := mem_image.1 hn
  have hj := mem_range.1 (mem_product.1 hp).2
  have hθ := θ.2
  refine mem_range.2 ?_
  calc (θ : ℕ) + j * L < L + j * L := by omega
    _ = (j + 1) * L := by ring
    _ ≤ K * L := Nat.mul_le_mul_right _ hj

/-! ### Cells -/

/-- Index of the cell containing sample `k`, when the first jump is at `θ`. -/
def cell (L θ k : ℕ) : ℕ := (k + L - θ) / L

lemma lt_cell_iff {L θ k j : ℕ} (hθ : θ < L) : j < cell L θ k ↔ θ + j * L ≤ k := by
  have hL : 0 < L := by omega
  unfold cell
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hL, add_mul, one_mul]
  omega

lemma cell_le {L θ k K : ℕ} (hθ : θ < L) (hk : k < K * L) : cell L θ k ≤ K := by
  by_contra h
  rw [not_le] at h
  have := (lt_cell_iff hθ).1 h
  omega

/-- Two samples share a cell for at most `(L - |k - l|)_+` offsets. -/
lemma card_same_cell {L k l : ℕ} (hL : 0 < L) :
    ((univ.filter fun θ : Fin L => cell L θ k = cell L θ l).card : ℝ) ≤ L * tri L (gap k l) := by
  have main : ∀ k l : ℕ, k ≤ l →
      (univ.filter fun θ : Fin L => cell L θ k = cell L θ l).card ≤ L - (l - k) := by
    intro k l hkl
    rw [← card_range (L - (l - k))]
    refine card_le_card_of_injOn (fun θ : Fin L => (k + L - θ) % L) (fun θ hθ => ?_) ?_
    · have h1 : (k + L - θ) / L = (l + L - θ) / L := (mem_filter.1 (mem_coe.1 hθ)).2
      have hθL := θ.2
      have h2 := Nat.div_add_mod (k + L - θ) L
      have h3 := Nat.div_add_mod (l + L - θ) L
      have h4 := Nat.mod_lt (l + L - θ) hL
      rw [← h1] at h3
      refine mem_coe.2 (mem_range.2 ?_)
      simp only
      generalize L * ((k + L - θ) / L) = q at h2 h3
      omega
    · intro θ _ θ' _ h
      simp only at h
      have h1 := θ.2; have h2 := θ'.2
      apply Fin.ext
      rcases le_total (θ : ℕ) θ' with h3 | h3
      · have h4 := (Nat.modEq_iff_dvd' (n := L) (show k + L - θ' ≤ k + L - θ by omega)).1 h.symm
        have h5 : k + L - θ - (k + L - θ') = θ' - θ := by omega
        rw [h5] at h4
        have := Nat.eq_zero_of_dvd_of_lt h4 (by omega); omega
      · have h4 := (Nat.modEq_iff_dvd' (n := L) (show k + L - θ ≤ k + L - θ' by omega)).1 h
        have h5 : k + L - θ' - (k + L - θ) = θ - θ' := by omega
        rw [h5] at h4
        have := Nat.eq_zero_of_dvd_of_lt h4 (by omega); omega
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have fin : ∀ (n g : ℕ), n ≤ L - g → (n : ℝ) ≤ L * tri L g := fun n g h => by
    unfold tri
    split_ifs with hg
    · have h1 : (n : ℝ) ≤ ((L - g : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub hg.le] at h1
      have : (L : ℝ) * (1 - g / L) = L - g := by field_simp
      rwa [this]
    · have : n = 0 := by omega
      subst this; simp
  rcases le_total k l with h | h
  · have hg : gap k l = l - k := by unfold gap; omega
    rw [hg]; exact fin _ _ (main k l h)
  · have hg : gap k l = k - l := by unfold gap; omega
    have h1 := main l k h
    rw [hg]
    refine fin _ _ ?_
    rwa [filter_congr fun θ _ => eq_comm] at h1

/-! ### The waveform of one letter -/

/-- Unnormalized block waveform with jumps at `θ + j L`, `j < K`. -/
noncomputable def raw (g : ℝ → ℝ) (L K : ℕ) (a : Fin L × (Fin (K + 1) → Bool)) (t : ℝ) : ℝ :=
  sg a.2 0 + ∑ j ∈ range K, (sg a.2 (j + 1) - sg a.2 j) / 2 * (g (t - (a.1 + j * L)) + 1)

section Raw

variable {g : ℝ → ℝ} {L K : ℕ} {Kt : ℝ}

lemma half_jump (σ : Fin (K + 1) → Bool) {j : ℕ} (hj : j < K) :
    |(sg σ (j + 1) - sg σ j) / 2| ≤ 1 := by
  rcases sg_cases σ (show j < K + 1 by omega) with h | h <;>
  rcases sg_cases σ (show j + 1 < K + 1 by omega) with h' | h' <;> rw [h, h'] <;> norm_num

lemma telescope (f : ℕ → ℝ) (c K : ℕ) (hc : c ≤ K) :
    f 0 + ∑ j ∈ range K, (f (j + 1) - f j) / 2 * (if j < c then 2 else 0) = f c := by
  have h1 : ∀ j, (f (j + 1) - f j) / 2 * (if j < c then (2 : ℝ) else 0)
      = if j < c then f (j + 1) - f j else 0 := fun j => by split_ifs <;> ring
  simp_rw [h1]
  rw [← sum_filter]
  have h2 : (range K).filter (· < c) = range c := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [h2, sum_range_sub]; ring

lemma tail_bound (hL : ∀ t < 0, |g t + 1| ≤ Kt / (1 + |t|) ^ 8)
    (hR : ∀ t, 0 ≤ t → |g t - 1| ≤ Kt / (1 + |t|) ^ 8) (t : ℝ) (P : Prop) [Decidable P]
    (hP : P ↔ 0 ≤ t) : |g t + 1 - (if P then 2 else 0)| ≤ Kt / (1 + |t|) ^ 8 := by
  split_ifs with h
  · have := hR t (hP.1 h)
    have e : g t + 1 - 2 = g t - 1 := by ring
    rwa [e]
  · rw [sub_zero]; exact hL t (not_le.1 fun h' => h (hP.2 h'))

/-- At integer samples the waveform is close to the sign of the cell. -/
lemma raw_near_sign (hL : ∀ t < 0, |g t + 1| ≤ Kt / (1 + |t|) ^ 8)
    (hR : ∀ t, 0 ≤ t → |g t - 1| ≤ Kt / (1 + |t|) ^ 8) (hK : 0 ≤ Kt)
    (a : Fin L × (Fin (K + 1) → Bool)) {k : ℕ} (hk : k < K * L) :
    |raw g L K a k - sg a.2 (cell L a.1 k)|
      ≤ ∑ j ∈ range K, Kt / (1 + |(k : ℝ) - (a.1 + j * L)|) ^ 8 := by
  have hc := cell_le a.1.2 hk
  rw [← telescope (sg a.2) _ K hc, raw]
  have e : ∀ x y z : ℝ, x + y - (x + z) = y - z := fun x y z => by ring
  rw [e, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub, abs_mul]
  have h1 := tail_bound hL hR ((k : ℝ) - (a.1 + j * L)) (j < cell L a.1 k) (by
    rw [lt_cell_iff a.1.2, sub_nonneg]; exact_mod_cast Iff.rfl)
  calc _ ≤ 1 * (Kt / (1 + |(k : ℝ) - (a.1 + j * L)|) ^ 8) :=
        mul_le_mul (half_jump a.2 (mem_range.1 hj)) h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- At every time the waveform is close to a value in `[-1, 1]` whose deficit is charged to actual
sign changes. -/
lemma raw_structure (hb : ∀ t, |g t| ≤ 1) (hL : ∀ t < 0, |g t + 1| ≤ Kt / (1 + |t|) ^ 8)
    (hR : ∀ t, 0 ≤ t → |g t - 1| ≤ Kt / (1 + |t|) ^ 8) (hK : 0 ≤ Kt) (hLp : 0 < L)
    (a : Fin L × (Fin (K + 1) → Bool)) (t : ℝ) :
    ∃ v : ℝ, |v| ≤ 1 ∧ |raw g L K a t - v| ≤ K * (Kt * (2 / L) ^ 8) ∧
      1 - v ^ 2 ≤ ∑ j ∈ range K, (1 - sg a.2 j * sg a.2 (j + 1)) / 2
        * (1 - g (t - (a.1 + j * L)) ^ 2) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have hdef : ∀ s, 0 ≤ 1 - g s ^ 2 := fun s => by
    have := (sq_le_one_iff_abs_le_one _).2 (hb s); linarith
  rcases Nat.eq_zero_or_pos K with rfl | hKp
  · refine ⟨sg a.2 0, (abs_sg a.2 (by omega)).le, by simp [raw], ?_⟩
    rw [sg_sq a.2 (by omega)]; simp
  set T : ℕ → ℝ := fun j => a.1 + j * L with hT
  obtain ⟨m, hm, hmin⟩ := exists_min_image (range K) (fun j => |t - T j|)
    (nonempty_range_iff.2 hKp.ne')
  have hmK := mem_range.1 hm
  have hTlt : ∀ i j : ℕ, i < j → T i + L ≤ T j := fun i j hij => by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp only [hT]; nlinarith
  have hbefore : ∀ j ∈ range K, j < m → 0 ≤ t - T j := fun j hj hjm => by
    by_contra hcon
    rw [not_le] at hcon
    have h1 := hmin j hj
    have h2 := hTlt j m hjm
    rw [abs_of_neg hcon, abs_of_neg (by linarith)] at h1
    linarith
  have hafter : ∀ j ∈ range K, m < j → t - T j < 0 := fun j hj hjm => by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := hmin j hj
    have h2 := hTlt m j hjm
    rw [abs_of_nonneg hcon, abs_of_nonneg (by linarith)] at h1
    linarith
  have hfar : ∀ j ∈ range K, j ≠ m → (L : ℝ) / 2 ≤ |t - T j| := fun j hj hne => by
    have h1 := hmin j hj
    have h2 : (L : ℝ) ≤ |t - T j| + |t - T m| := by
      have h3 : (L : ℝ) ≤ |T j - T m| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have := hTlt j m h; rw [abs_of_nonpos (by linarith)]; linarith
        · have := hTlt m j h; rw [abs_of_nonneg (by linarith)]; linarith
      refine h3.trans ?_
      calc |T j - T m| = |(t - T m) - (t - T j)| := by congr 1; ring
        _ ≤ _ := by rw [add_comm]; exact abs_sub _ _
    linarith
  set G := g (t - T m) with hG
  have hGb := abs_le.1 (hb (t - T m))
  set v := sg a.2 m + (sg a.2 (m + 1) - sg a.2 m) / 2 * (G + 1) with hv
  have hs1 := sg_cases a.2 (show m < K + 1 by omega)
  have hs2 := sg_cases a.2 (show m + 1 < K + 1 by omega)
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv, abs_le]
    rcases hs1 with h | h <;> rcases hs2 with h' | h' <;> rw [h, h'] <;>
      constructor <;> linarith [hGb.1, hGb.2]
  · have h1 : raw g L K a t - v = ∑ j ∈ (range K).erase m, (sg a.2 (j + 1) - sg a.2 j) / 2
        * (g (t - T j) + 1 - if j < m then 2 else 0) := by
      have h2 := telescope (sg a.2) m K hmK.le
      have h3 : v = sg a.2 0 + ∑ j ∈ range K, (sg a.2 (j + 1) - sg a.2 j) / 2
          * (if j < m then 2 else 0) + (sg a.2 (m + 1) - sg a.2 m) / 2 * (G + 1) := by
        rw [h2]
      rw [h3, raw]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, sum_erase_eq_sub hm, sum_erase_eq_sub hm]
      simp only [lt_irrefl, if_false, mul_zero, sub_zero]
      ring
    rw [h1]
    have hterm : ∀ j ∈ (range K).erase m, |(sg a.2 (j + 1) - sg a.2 j) / 2
        * (g (t - T j) + 1 - if j < m then 2 else 0)| ≤ Kt * (2 / L) ^ 8 := fun j hj => by
      obtain ⟨hne, hjK⟩ := mem_erase.1 hj
      have h4 := tail_bound hL hR (t - T j) (j < m) (by
        constructor
        · exact hbefore j hjK
        · intro h; by_contra hcon
          exact absurd (hafter j hjK (lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hne))) (not_lt.2 h))
      have h5 : Kt / (1 + |t - T j|) ^ 8 ≤ Kt * (2 / L) ^ 8 := by
        have h6 := hfar j hjK hne
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h7 : (L : ℝ) ≤ 2 * (1 + |t - T j|) := by linarith
        calc Kt * (L : ℝ) ^ 8 ≤ Kt * (2 * (1 + |t - T j|)) ^ 8 := by gcongr
          _ = _ := by ring
      rw [abs_mul]
      calc _ ≤ 1 * (Kt * (2 / L) ^ 8) := mul_le_mul (half_jump a.2 (mem_range.1 hjK))
            (h4.trans h5) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have : (((range K).erase m).card : ℝ) ≤ K := by
      have := card_le_card (erase_subset m (range K)); rw [card_range] at this
      exact_mod_cast this
    gcongr
  · have hnn : ∀ j ∈ range K, 0 ≤ (1 - sg a.2 j * sg a.2 (j + 1)) / 2
        * (1 - g (t - (a.1 + j * L)) ^ 2) := fun j hj => by
      have hj' := mem_range.1 hj
      refine mul_nonneg ?_ (hdef _)
      rcases sg_cases a.2 (show j < K + 1 by omega) with h | h <;>
      rcases sg_cases a.2 (show j + 1 < K + 1 by omega) with h' | h' <;> rw [h, h'] <;> norm_num
    refine le_trans (le_of_eq ?_) (single_le_sum hnn hm)
    have hG' : g (t - (a.1 + m * L)) = G := rfl
    rw [hG', hv]
    rcases hs1 with h | h <;> rcases hs2 with h' | h' <;> rw [h, h'] <;> ring

end Raw

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
