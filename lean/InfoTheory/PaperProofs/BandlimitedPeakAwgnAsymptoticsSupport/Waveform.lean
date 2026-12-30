import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.LetterStats
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Step
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.PaleyWiener
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Splice

/-! # Joining the blocks into one strictly bandlimited waveform -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- A smooth monotone step from `0` to `1` with fast tails. -/
structure IsTaper (w : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  mono : Monotone w
  nonneg : ∀ t, 0 ≤ w t
  le_one : ∀ t, w t ≤ 1
  left : ∀ t ≤ 0, w t ≤ C / (1 + |t|) ^ 8
  right : ∀ t, 0 ≤ t → 1 - w t ≤ C / (1 + |t|) ^ 8

lemma IsBernstein.finset_sum {ι : Type*} {τ : ℝ} (hτ : 0 ≤ τ) (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsBernstein τ (f i)) : IsBernstein τ fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsBernstein.const 0).mono hτ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IsBernstein.shift {τ : ℝ} {g : ℝ → ℝ} (h : IsBernstein τ g) (b : ℝ) :
    IsBernstein τ fun t => g (t - b) := by
  have h1 := h.comp_affine zero_le_one (-b)
  rw [one_mul] at h1
  convert h1 using 2 with t
  ring

/-- A step of arbitrarily small exponential type. -/
lemma exists_taper {κ : ℝ} (hκ : 0 < κ) :
    ∃ (w : ℝ → ℝ) (C : ℝ), IsTaper w C ∧ IsBernstein (κ * Real.pi) w := by
  obtain ⟨w, τ, C, hτ, hC, hB, hm, h0, h1, hl, hr⟩ := exists_step
  have hπ := Real.pi_pos
  set lam := min 1 (κ * Real.pi / τ) with hlam
  have hl0 : 0 < lam := lt_min one_pos (by positivity)
  have hl1 : lam ≤ 1 := min_le_left _ _
  have hlt : lam * τ ≤ κ * Real.pi := by
    calc lam * τ ≤ κ * Real.pi / τ * τ := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have tail : ∀ t : ℝ, C / (1 + |lam * t|) ^ 8 ≤ C / lam ^ 8 / (1 + |t|) ^ 8 := fun t => by
    rw [div_div, abs_mul, abs_of_pos hl0, ← mul_pow]
    have : lam * (1 + |t|) ≤ 1 + lam * |t| := by nlinarith [abs_nonneg t]
    gcongr
  refine ⟨fun t => w (lam * t), C / lam ^ 8, ⟨by positivity, fun s t hst => hm (by gcongr),
    fun t => h0 _, fun t => h1 _, fun t ht => (hl _ (by nlinarith)).trans (tail t),
    fun t ht => (hr _ (by positivity)).trans (tail t)⟩, ?_⟩
  have h2 := (hB.comp_affine hl0.le 0).mono hlt
  simpa using h2

section Wave

variable {g w : ℝ → ℝ} {d Kt C κ : ℝ} {L K G B : ℕ}

/-- Length of a block including its guards. -/
def blk (L K G : ℕ) : ℕ := K * L + 2 * G

/-- Taper of block `m`. -/
noncomputable def slot (w : ℝ → ℝ) (Q : ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  w (t - m * Q) - w (t - (m + 1 : ℕ) * Q)

/-- The transmitted waveform of a word of letters. -/
noncomputable def wave (g w : ℝ → ℝ) (Kt : ℝ) (L K G : ℕ) {B : ℕ}
    (x : Fin B → Fin L × (Fin (K + 1) → Bool)) (t : ℝ) : ℝ :=
  ∑ m : Fin B, slot w (blk L K G) m t
    * ((1 + ovr L K Kt)⁻¹ * raw g L K (x m) (t - (m * (blk L K G : ℕ) + G)))

lemma slot_nonneg (hw : IsTaper w C) (Q m : ℕ) (t : ℝ) : 0 ≤ slot w Q m t := by
  unfold slot
  refine sub_nonneg.2 (hw.mono ?_)
  have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  push_cast; nlinarith

lemma sum_slot (w : ℝ → ℝ) (Q B : ℕ) (t : ℝ) :
    ∑ m : Fin B, slot w Q m t = w t - w (t - B * Q) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => slot w Q m t)]
  have h := Finset.sum_range_sub' (fun m : ℕ => w (t - m * Q)) B
  simp only [slot]
  rw [h]; simp

lemma abs_scaled_le (h : IsPulse g d Kt) (hL : 0 < L) (a : Fin L × (Fin (K + 1) → Bool)) (t : ℝ) :
    |(1 + ovr L K Kt)⁻¹ * raw g L K a t| ≤ 1 := by
  have he := h.over_nonneg (L := L) (K := K)
  rw [abs_mul, abs_of_pos (inv_pos.2 (by linarith)), inv_mul_le_iff₀ (by linarith), mul_one]
  exact h.abs_raw_le hL a _

lemma abs_wave_le (h : IsPulse g d Kt) (hw : IsTaper w C) (hL : 0 < L)
    (x : Fin B → Fin L × (Fin (K + 1) → Bool)) (t : ℝ) :
    |wave g w Kt L K G x t| ≤ w t - w (t - B * (blk L K G : ℕ)) := by
  rw [← sum_slot, wave]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul, abs_of_nonneg (slot_nonneg hw _ _ _)]
  exact mul_le_of_le_one_right (slot_nonneg hw _ _ _) (abs_scaled_le h hL _ _)

lemma abs_wave_le_one (h : IsPulse g d Kt) (hw : IsTaper w C) (hL : 0 < L)
    (x : Fin B → Fin L × (Fin (K + 1) → Bool)) (t : ℝ) : |wave g w Kt L K G x t| ≤ 1 :=
  (abs_wave_le h hw hL x t).trans (by linarith [hw.le_one t, hw.nonneg (t - B * (blk L K G : ℕ))])

lemma raw_bernstein (hκ1 : κ ≤ 1) (hg : IsBernstein ((1 - κ) * Real.pi) g)
    (a : Fin L × (Fin (K + 1) → Bool)) : IsBernstein ((1 - κ) * Real.pi) (raw g L K a) := by
  have hτ : 0 ≤ (1 - κ) * Real.pi := mul_nonneg (by linarith) Real.pi_pos.le
  unfold raw
  exact ((IsBernstein.const _).mono hτ).add (IsBernstein.finset_sum hτ _ fun j _ =>
    ((hg.shift _).add ((IsBernstein.const 1).mono hτ)).const_mul _)

lemma wave_bernstein (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hg : IsBernstein ((1 - κ) * Real.pi) g)
    (hwB : IsBernstein (κ * Real.pi) w) (x : Fin B → Fin L × (Fin (K + 1) → Bool)) :
    IsBernstein Real.pi (wave g w Kt L K G x) := by
  unfold wave
  refine IsBernstein.finset_sum Real.pi_pos.le _ fun m _ => ?_
  have h1 : IsBernstein (κ * Real.pi) (slot w (blk L K G) m) := by
    have h2 := (hwB.shift (m * (blk L K G : ℕ))).add
      ((hwB.shift ((m + 1 : ℕ) * (blk L K G : ℕ))).const_mul (-1))
    convert h2 using 2 with t
    unfold slot; ring
  have h3 := h1.mul (((raw_bernstein hκ1 hg (x m)).shift
    (m * (blk L K G : ℕ) + G)).const_mul (1 + ovr L K Kt)⁻¹)
  have e : κ * Real.pi + (1 - κ) * Real.pi = Real.pi := by ring
  rwa [e] at h3

/-- Outside the slots the waveform is small. -/
lemma abs_wave_tail (h : IsPulse g d Kt) (hw : IsTaper w C) (hL : 0 < L)
    (x : Fin B → Fin L × (Fin (K + 1) → Bool)) {t : ℝ} :
    (t ≤ 0 → |wave g w Kt L K G x t| ≤ C / (1 + |t|) ^ 8) ∧
      (B * (blk L K G : ℕ) ≤ t →
        |wave g w Kt L K G x t| ≤ C / (1 + |t - B * (blk L K G : ℕ)|) ^ 8) := by
  have h1 := abs_wave_le (G := G) h hw hL x t
  refine ⟨fun ht => h1.trans ?_, fun ht => h1.trans ?_⟩
  · linarith [hw.left t ht, hw.nonneg (t - B * (blk L K G : ℕ))]
  · linarith [hw.right (t - B * (blk L K G : ℕ)) (by linarith), hw.le_one t]

lemma tail_pow_le (hC : 0 ≤ C) (t : ℝ) : C / (1 + |t|) ^ 8 ≤ C * (1 + t ^ 2)⁻¹ := by
  rw [div_eq_mul_inv]
  have h1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h2 : 1 + t ^ 2 ≤ (1 + |t|) ^ 8 := by
    calc 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  gcongr

lemma wave_paleyWiener (h : IsPulse g d Kt) (hw : IsTaper w C) (hL : 0 < L) (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hg : IsBernstein ((1 - κ) * Real.pi) g) (hwB : IsBernstein (κ * Real.pi) w)
    (x : Fin B → Fin L × (Fin (K + 1) → Bool)) : IsPaleyWiener (wave g w Kt L K G x) := by
  set Q : ℝ := B * (blk L K G : ℕ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hC := hw.pos
  refine isPaleyWiener_of_decay (wave_bernstein hκ0 hκ1 hg hwB x)
    (B := C + (1 + Q ^ 2) + 2 * (1 + Q ^ 2) * C) fun t => ?_
  have h0 : 0 < 1 + t ^ 2 := by positivity
  rcases le_or_gt t 0 with ht | ht
  · have h1 := ((abs_wave_tail (G := G) h hw hL x).1 ht).trans (tail_pow_le hC.le t)
    have h2 : (1 + t ^ 2) * |wave g w Kt L K G x t| ≤ (1 + t ^ 2) * (C * (1 + t ^ 2)⁻¹) := by gcongr
    have h3 : (1 + t ^ 2) * (C * (1 + t ^ 2)⁻¹) = C := by field_simp
    have : 0 ≤ 2 * (1 + Q ^ 2) * C := by positivity
    nlinarith [sq_nonneg Q]
  · rcases le_or_gt Q t with hq | hq
    · have h1 := ((abs_wave_tail (G := G) h hw hL x).2 hq).trans (tail_pow_le hC.le (t - Q))
      have h4 : 0 < 1 + (t - Q) ^ 2 := by positivity
      have h5 : 1 + t ^ 2 ≤ 2 * (1 + Q ^ 2) * (1 + (t - Q) ^ 2) := by
        nlinarith [sq_nonneg (t - Q - Q), sq_nonneg (Q * (t - Q))]
      have h2 : (1 + t ^ 2) * |wave g w Kt L K G x t|
          ≤ (2 * (1 + Q ^ 2) * (1 + (t - Q) ^ 2)) * (C * (1 + (t - Q) ^ 2)⁻¹) := by gcongr
      have h3 : (2 * (1 + Q ^ 2) * (1 + (t - Q) ^ 2)) * (C * (1 + (t - Q) ^ 2)⁻¹)
          = 2 * (1 + Q ^ 2) * C := by field_simp
      nlinarith [sq_nonneg Q]
    · have h1 := abs_wave_le_one (G := G) h hw hL x t
      have h2 : (1 + t ^ 2) * |wave g w Kt L K G x t| ≤ (1 + Q ^ 2) * 1 := by gcongr
      have : 0 ≤ 2 * (1 + Q ^ 2) * C := by positivity
      linarith

/-- The energy outside the blocks is bounded independently of the word and its length. -/
lemma wave_exterior (h : IsPulse g d Kt) (hw : IsTaper w C) (hL : 0 < L)
    (x : Fin B → Fin L × (Fin (K + 1) → Bool)) (hpw : IsPaleyWiener (wave g w Kt L K G x)) {T : ℝ}
    (hT : B * (blk L K G : ℕ) ≤ T) :
    ∫ t in (Icc 0 T)ᶜ, wave g w Kt L K G x t ^ 2 ≤ 2 * C * Real.pi := by
  set Q : ℝ := B * (blk L K G : ℕ) with hQ
  have hC := hw.pos
  have hi1 : Integrable fun t : ℝ => C * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul C
  have hi2 : Integrable fun t : ℝ => C * (1 + (t - Q) ^ 2)⁻¹ := hi1.comp_sub_right Q
  have e1 : ∫ t : ℝ, C * (1 + t ^ 2)⁻¹ = C * Real.pi := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have e2 : ∫ t : ℝ, C * (1 + (t - Q) ^ 2)⁻¹ = C * Real.pi := by
    rw [integral_sub_right_eq_self (fun t : ℝ => C * (1 + t ^ 2)⁻¹) Q, e1]
  have hpos : ∀ t : ℝ, 0 ≤ C * (1 + t ^ 2)⁻¹ := fun t => by positivity
  calc _ ≤ ∫ t in (Icc 0 T)ᶜ, (C * (1 + t ^ 2)⁻¹ + C * (1 + (t - Q) ^ 2)⁻¹) := by
        refine setIntegral_mono_on hpw.integrable_sq.integrableOn (hi1.add hi2).integrableOn
          measurableSet_Icc.compl fun t ht => ?_
        have h1 : wave g w Kt L K G x t ^ 2 ≤ |wave g w Kt L K G x t| := by
          rw [← sq_abs]
          nlinarith [abs_wave_le_one (G := G) h hw hL x t, abs_nonneg (wave g w Kt L K G x t)]
        refine h1.trans ?_
        rcases le_or_gt t 0 with h0 | h0
        · have := ((abs_wave_tail (G := G) h hw hL x).1 h0).trans (tail_pow_le hC.le t)
          linarith [hpos (t - Q)]
        · have hTt : T < t := by
            by_contra hcon; exact ht ⟨h0.le, not_lt.1 hcon⟩
          have := ((abs_wave_tail (G := G) h hw hL x).2 (by linarith)).trans
            (tail_pow_le hC.le (t - Q))
          linarith [hpos t]
    _ ≤ ∫ t, (C * (1 + t ^ 2)⁻¹ + C * (1 + (t - Q) ^ 2)⁻¹) :=
        setIntegral_le_integral (hi1.add hi2) (Eventually.of_forall fun t =>
          add_nonneg (hpos t) (hpos (t - Q)))
    _ = 2 * C * Real.pi := by rw [integral_add hi1 hi2, e1, e2]; ring

/-- Sampling instants inside the blocks. -/
def inst (L K G B : ℕ) (q : Fin B × Fin (K * L)) : ℤ := q.1 * (blk L K G : ℕ) + G + q.2

lemma inst_injective : Function.Injective (inst L K G B) := by
  rintro ⟨m, k⟩ ⟨m', k'⟩ h
  have hk := k.2; have hk' := k'.2
  have h0 : (m : ℕ) * blk L K G + G + k = m' * blk L K G + G + k' := by
    unfold inst at h; exact_mod_cast h
  have hQ : 0 < blk L K G := by unfold blk; omega
  have hkQ : (k : ℕ) < blk L K G := by unfold blk; omega
  have hkQ' : (k' : ℕ) < blk L K G := by unfold blk; omega
  have e1 : ((k : ℕ) + m * blk L K G) / blk L K G = m := by
    rw [Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hkQ, zero_add]
  have e2 : ((k' : ℕ) + m' * blk L K G) / blk L K G = m' := by
    rw [Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hkQ', zero_add]
  have h1 : (k : ℕ) + m * blk L K G = k' + m' * blk L K G := by omega
  have h2 : (m : ℕ) = m' := by rw [← e1, h1, e2]
  have h3 : (k : ℕ) = k' := by rw [h2] at h1; omega
  exact Prod.ext (Fin.ext h2) (Fin.ext h3)

/-- Interference between blocks at the interior samples. -/
lemma wave_interior (h : IsPulse g d Kt) (hw : IsTaper w C) (hL : 0 < L)
    (x : Fin B → Fin L × (Fin (K + 1) → Bool)) (m : Fin B) (k : Fin (K * L)) :
    |wave g w Kt L K G x (inst L K G B (m, k))
      - (1 + ovr L K Kt)⁻¹ * raw g L K (x m) (k : ℕ)| ≤ 4 * C / (1 + G) ^ 8 := by
  classical
  have hC := hw.pos
  set t : ℝ := ((inst L K G B (m, k) : ℤ) : ℝ) with ht
  have htv : t = m * (blk L K G : ℕ) + G + (k : ℕ) := by rw [ht, inst]; push_cast; rfl
  have hk : ((k : ℕ) : ℝ) + 1 ≤ K * L := by exact_mod_cast k.2
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hbl : ((blk L K G : ℕ) : ℝ) = K * L + 2 * G := by unfold blk; push_cast; ring
  set δ := C / (1 + (G : ℝ)) ^ 8 with hδ
  have h1 : 1 - δ ≤ w (t - m * (blk L K G : ℕ)) := by
    have e : t - m * (blk L K G : ℕ) = G + (k : ℕ) := by rw [htv]; ring
    rw [e]
    have h2 := hw.right ((G : ℝ) + (k : ℕ)) (by positivity)
    have h3 : C / (1 + |(G : ℝ) + (k : ℕ)|) ^ 8 ≤ δ := by
      rw [abs_of_nonneg (by positivity), hδ]; gcongr; linarith
    linarith
  have h2 : w (t - (m + 1 : ℕ) * (blk L K G : ℕ)) ≤ δ := by
    have e : t - (m + 1 : ℕ) * (blk L K G : ℕ) = (k : ℕ) - K * L - G := by
      rw [htv]; push_cast; rw [hbl]; ring
    rw [e]
    have h3 := hw.left ((k : ℕ) - (K : ℝ) * L - G) (by linarith)
    refine h3.trans ?_
    rw [abs_of_nonpos (by linarith), hδ]; gcongr; linarith
  have h3 : 1 - 2 * δ ≤ slot w (blk L K G) m t := by unfold slot; linarith
  have h4 : ∑ m' : Fin B, slot w (blk L K G) m' t ≤ 1 := by
    rw [sum_slot]; linarith [hw.le_one t, hw.nonneg (t - B * (blk L K G : ℕ))]
  have harg : t - (m * (blk L K G : ℕ) + G) = (k : ℕ) := by rw [htv]; ring
  have hsp : wave g w Kt L K G x t - (1 + ovr L K Kt)⁻¹ * raw g L K (x m) (k : ℕ)
      = (slot w (blk L K G) m t - 1) * ((1 + ovr L K Kt)⁻¹ * raw g L K (x m) (k : ℕ))
        + ∑ m' ∈ Finset.univ.erase m, slot w (blk L K G) m' t * ((1 + ovr L K Kt)⁻¹
          * raw g L K (x m') (t - (m' * (blk L K G : ℕ) + G))) := by
    rw [wave, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), harg]; ring
  rw [hsp]
  refine (abs_add_le _ _).trans ?_
  have h5 : slot w (blk L K G) m t ≤ 1 :=
    (Finset.single_le_sum (f := fun m' : Fin B => slot w (blk L K G) m' t)
      (fun m' _ => slot_nonneg hw _ _ _) (Finset.mem_univ m)).trans h4
  have h6 : |(slot w (blk L K G) m t - 1) * ((1 + ovr L K Kt)⁻¹ * raw g L K (x m) (k : ℕ))|
      ≤ 2 * δ := by
    rw [abs_mul, abs_of_nonpos (by linarith)]
    calc _ ≤ -(slot w (blk L K G) m t - 1) * 1 :=
          mul_le_mul_of_nonneg_left (abs_scaled_le h hL _ _) (by linarith)
      _ ≤ _ := by linarith
  have h7 : |∑ m' ∈ Finset.univ.erase m, slot w (blk L K G) m' t * ((1 + ovr L K Kt)⁻¹
      * raw g L K (x m') (t - (m' * (blk L K G : ℕ) + G)))| ≤ 2 * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ m' ∈ Finset.univ.erase m, slot w (blk L K G) m' t :=
          Finset.sum_le_sum fun m' _ => by
            rw [abs_mul, abs_of_nonneg (slot_nonneg hw _ _ _)]
            exact mul_le_of_le_one_right (slot_nonneg hw _ _ _) (abs_scaled_le h hL _ _)
      _ = ∑ m' : Fin B, slot w (blk L K G) m' t - slot w (blk L K G) m t :=
          Finset.sum_erase_eq_sub (Finset.mem_univ m)
      _ ≤ _ := by linarith
  have h8 : 4 * C / (1 + (G : ℝ)) ^ 8 = 2 * δ + 2 * δ := by rw [hδ]; ring
  rw [h8]; exact add_le_add h6 h7

end Wave

/-- **Achievability from one block.** -/
theorem achievable_of_block {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω}
    (hW : IsWhiteNoise W P) {S : ℝ → Set ℝ} (hS : ∀ T, MeasurableSet (S T))
    (hTS : ∀ T, Icc 0 T ⊆ S T) {g w : ℝ → ℝ} {d Kt C κ : ℝ} (h : IsPulse g d Kt)
    (hw : IsTaper w C) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hg : IsBernstein ((1 - κ) * Real.pi) g)
    (hwB : IsBernstein (κ * Real.pi) w) {L K G : ℕ} (hL : 0 < L) (hK : 0 < K) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hrate : R * (blk L K G : ℕ)
      < blockInfo (letter g L K Kt ρ) - 2 * (ρ * (K * L : ℕ)) * (4 * C / (1 + G) ^ 8)) :
    Achievable W P S ρ R := by
  classical
  haveI : Nonempty (Fin L × (Fin (K + 1) → Bool)) := ⟨(⟨0, hL⟩, fun _ => true)⟩
  have hC := hw.pos
  have hπ := Real.pi_pos
  set n := K * L with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.mul_pos hK hL
  set E := ρ * (n : ℝ) with hE
  have hE0 : 0 < E := mul_pos hρ hn0
  have hsE : 0 < Real.sqrt E := Real.sqrt_pos.2 hE0
  set δ := 4 * C / (1 + (G : ℝ)) ^ 8 with hδ
  have hδ0 : 0 < δ := by positivity
  set I := blockInfo (letter g L K Kt ρ) with hI
  set H : ℝ := ((blk L K G : ℕ) : ℝ) with hH
  have hH0 : 0 < H := by
    have : 0 < blk L K G := by unfold blk; have := Nat.mul_pos hK hL; omega
    rw [hH]; exact_mod_cast this
  set η := (I - 2 * E * δ - R * H) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set Ee := 2 * C * Real.pi with hEe
  have hEe0 : 0 < Ee := by positivity
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨V, hV, main⟩ := waveform_code hW (u := letter g L K Kt ρ) (fun a => letter_energy_le h hL hρ.le a) hη0
  set κ₁ := η / (2 * Real.sqrt E) with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  intro ε hε
  set A := V + 3 * Real.exp (H * R) / (2 * η) with hA
  have hA0 : 0 ≤ A := by positivity
  set Bm := 1 + ρ * Ee / κ₁ ^ 2 + 2 * A / ε with hBm
  have hBm1 : 1 ≤ Bm := by
    have h1 : 0 ≤ ρ * Ee / κ₁ ^ 2 := by positivity
    have h2 : 0 ≤ 2 * A / ε := by positivity
    linarith
  refine ⟨H * (Bm + 1) + Ee / ε, fun T hT => ?_⟩
  have hT1 : H * (Bm + 1) ≤ T := by have : 0 ≤ Ee / ε := by positivity
                                    linarith
  have hT2 : Ee ≤ ε * T := by
    have h1 : Ee / ε ≤ T := by have : 0 ≤ H * (Bm + 1) := by positivity
                               linarith
    rwa [div_le_iff₀ hε, mul_comm] at h1
  have hT0 : 0 ≤ T := le_trans (by positivity) hT1
  set B := ⌊T / H⌋₊ with hB
  have hB1 : (B : ℝ) * H ≤ T := by
    have := Nat.floor_le (div_nonneg hT0 hH0.le)
    rwa [← hB, le_div_iff₀ hH0] at this
  have hB2 : T ≤ ((B : ℝ) + 1) * H := by
    have := (Nat.lt_floor_add_one (T / H)).le
    rwa [← hB, div_le_iff₀ hH0] at this
  have hB3 : Bm ≤ B := by
    have h1 : (Bm + 1) * H ≤ ((B : ℝ) + 1) * H := by linarith
    have := le_of_mul_le_mul_right h1 hH0
    linarith
  have hBp : (0 : ℝ) < B := by linarith
  have hB0 : 0 < B := by exact_mod_cast hBp
  set M := ⌈2 * Real.exp (T * R)⌉₊ with hM
  have hM1 : 2 * Real.exp (T * R) ≤ M := Nat.le_ceil _
  have hTR : 1 ≤ Real.exp (T * R) := Real.one_le_exp (by positivity)
  have hM2 : (M : ℝ) ≤ 3 * Real.exp (T * R) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.exp (T * R) by positivity)).le
    linarith
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have hpw : ∀ x : Fin B → Fin L × (Fin (K + 1) → Bool), IsPaleyWiener (wave g w Kt L K G x) :=
    fun x => wave_paleyWiener h hw hL hκ0 hκ1 hg hwB x
  have hext : ∀ x : Fin B → Fin L × (Fin (K + 1) → Bool),
      ∫ t in (Icc 0 T)ᶜ, wave g w Kt L K G x t ^ 2 ≤ Ee := fun x =>
    wave_exterior h hw hL x (hpw x) hB1
  have hint : ∀ x : Fin B → Fin L × (Fin (K + 1) → Bool),
      ∑ m, nd (fun k => Real.sqrt ρ * wave g w Kt L K G x (inst L K G B (m, k))
        - letter g L K Kt ρ (x m) k) + Real.sqrt (ρ * B * Ee)
        ≤ B * (Real.sqrt E * δ + κ₁) := fun x => by
    have h1 : ∀ m, nd (fun k => Real.sqrt ρ * wave g w Kt L K G x (inst L K G B (m, k))
        - letter g L K Kt ρ (x m) k) ≤ Real.sqrt E * δ := fun m => by
      have h2 : ∀ k : Fin (K * L), (Real.sqrt ρ * wave g w Kt L K G x (inst L K G B (m, k))
          - letter g L K Kt ρ (x m) k) ^ 2 ≤ ρ * δ ^ 2 := fun k => by
        rw [letter, ← mul_sub, mul_pow, Real.sq_sqrt hρ.le, ← sq_abs (_ - _)]
        have := wave_interior (G := G) h hw hL x m k
        gcongr
      unfold nd
      have h3 : Real.sqrt E * δ = Real.sqrt (E * δ ^ 2) := by
        rw [Real.sqrt_mul hE0.le, Real.sqrt_sq hδ0.le]
      rw [h3]
      refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hE, hn]; ring
    have h4 : Real.sqrt (ρ * B * Ee) ≤ B * κ₁ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h5 : ρ * Ee / κ₁ ^ 2 ≤ B := by
        have h2 : 0 ≤ 2 * A / ε := by positivity
        linarith
      rw [div_le_iff₀ (by positivity)] at h5
      calc ρ * B * Ee = B * (ρ * Ee) := by ring
        _ ≤ B * (B * κ₁ ^ 2) := by gcongr
        _ = _ := by ring
    have h6 := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin B))) => h1 m
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    linarith
  obtain ⟨M', Cd, hM', hwd, herr⟩ := main (hS T) (fun x => wave g w Kt L K G x) (inst L K G B)
    (hTS T) hρ hB0 hM0 inst_injective hpw (fun x t => abs_wave_le_one h hw hL x t) hext hint
  refine ⟨M', Cd, by linarith, fun m => (herr m).trans (ENNReal.ofReal_le_ofReal ?_), fun m => ?_⟩
  · have e1 : 2 * Real.sqrt (ρ * (K * L : ℕ)) * (Real.sqrt E * δ + κ₁) = 2 * E * δ + η := by
      have h1 : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE0.le
      have h2 : 2 * Real.sqrt E * κ₁ = η := by rw [hκ₁]; field_simp
      have h3 : ρ * ((K * L : ℕ) : ℝ) = E := by rw [hE, hn]
      rw [h3]
      linear_combination 2 * δ * h1 + h2
    have e2 : I - 2 * Real.sqrt (ρ * (K * L : ℕ)) * (Real.sqrt E * δ + κ₁) - η
        = R * H + 2 * η := by rw [e1, hη]; ring
    rw [e2]
    have h1 : (M : ℝ) * Real.exp (-(B * (R * H + 2 * η)))
        ≤ 3 * Real.exp (H * R) / (2 * η) / B := by
      have h2 : Real.exp (T * R) ≤ Real.exp ((B + 1) * H * R) := Real.exp_le_exp.2 (by gcongr)
      have h3 : Real.exp (-(2 * η * B)) ≤ 1 / (2 * η * B) := by
        rw [Real.exp_neg, ← one_div]
        have := Real.add_one_le_exp (2 * η * B)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      calc _ ≤ 3 * Real.exp ((B + 1) * H * R) * Real.exp (-(B * (R * H + 2 * η))) := by
            gcongr; linarith
        _ = 3 * (Real.exp ((B + 1) * H * R) * Real.exp (-(B * (R * H + 2 * η)))) := by ring
        _ = 3 * (Real.exp (H * R) * Real.exp (-(2 * η * B))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ 3 * (Real.exp (H * R) * (1 / (2 * η * B))) := by gcongr
        _ = _ := by field_simp
    have h4 : 2 * (V / B + M * Real.exp (-(B * (R * H + 2 * η)))) ≤ 2 * A / B := by
      have : 2 * A / B = 2 * (V / B + 3 * Real.exp (H * R) / (2 * η) / B) := by rw [hA]; ring
      rw [this]; gcongr
    refine h4.trans ?_
    have h5 : 2 * A / ε ≤ B := by
      have h2 : 0 ≤ ρ * Ee / κ₁ ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ hε] at h5
    rw [div_le_iff₀ hBp]; linarith
  · obtain ⟨x, hx⟩ := hwd m
    rw [Code.exterior, hx]
    exact (hext x).trans hT2

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
