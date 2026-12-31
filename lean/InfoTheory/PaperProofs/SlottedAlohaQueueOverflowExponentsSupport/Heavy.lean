import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.HeavyTest

/-! Theorem 9(1), sign classification in terms of the unique critical
transmission parameter. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
open Filter Topology Real Set

variable {N : ℕ} {γ γc m n w : ℝ}
def rate (N : ℕ) (γ : ℝ) := γ/N*Balance.s N γ

lemma silence_half (hN : 2 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N) :
    γ*Balance.s N γ ≤ 1/2 := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' := hg.1.trans hg.2
  have hd := sub_pos.mpr hg.2
  have hs : 0 < 1-γ/N := sub_pos.mpr ((div_lt_one hn').mpr hg.2)
  have h₁ : (1:ℝ) ∈ Ioo (0:ℝ) N := ⟨one_pos,by linarith⟩
  have hb : -2 ≤ (γ-1)/(N-γ) := by
    rw [le_div_iff₀ hd]
    linarith [hg.2]
  have he := one_add_mul_le_pow hb (N-1)
  rw [show 1+(γ-1)/(N-γ) = (1-1/N)/(1-γ/N) by field_simp; ring,
    div_pow,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at he
  have hle : γ ≤ 1+((N:ℝ)-1)*((γ-1)/(N-γ)) := by
    field_simp
    nlinarith [sq_nonneg (γ-1)]
  have ht : γ*Balance.s N γ ≤ Balance.s N 1 :=
    (le_div_iff₀ (Balance.box hN hg).1).mp (hle.trans he)
  refine ht.trans ?_
  have hu := one_add_mul_le_pow (show -2 ≤ 1/((N:ℝ)-1) by
    linarith [one_div_pos.mpr (show 0 < (N:ℝ)-1 by linarith)]) (N-1)
  have ht' : 0 < 1-1/(N:ℝ) := by rw [sub_pos,div_lt_one hn']; linarith
  have hnn : 0 < (N:ℝ)-1 := by linarith
  rw [show 1+1/((N:ℝ)-1) = (1-1/(N:ℝ))⁻¹ by field_simp; ring,inv_pow,
    Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,mul_one_div_cancel hnn.ne',← one_div,
    le_div_iff₀ (pow_pos ht' _)] at hu
  unfold Balance.s
  linarith

lemma probe_parameters (hN : 2 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N) :
    let n := ((N-1:ℕ):ℝ)
    let m := rate N γ
    let w := RN N γ
    1 ≤ n ∧ 0 < m ∧ m*(n+1) ≤ 1/2 ∧ 0 < w ∧ m*w < 1 := by
  intro n m w
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (by omega : 1 ≤ N-1)
  have hn' : 0 < (N:ℝ) := hg.1.trans hg.2
  obtain ⟨hs,hl⟩ := Balance.box hN hg
  have hm : 0 < m := mul_pos (div_pos hg.1 hn') hs
  have hd := sub_pos.mpr hl
  have hp := sub_pos.mpr ((div_lt_one hn').mpr hg.2)
  have he : m*(n+1) = γ*Balance.s N γ := by
    unfold m n rate
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,sub_add_cancel]
    field_simp
  change 1 ≤ n ∧ 0 < m ∧ _ ∧ 0 < n*Balance.s N γ/(1-Balance.s N γ) ∧
    m*(n*Balance.s N γ/(1-Balance.s N γ)) < 1
  refine ⟨hn,hm,he.le.trans (silence_half hN hg),div_pos (mul_pos (by linarith) hs) hd,?_⟩
  have hu := one_add_mul_sub_le_pow (show -1 ≤ (1-γ/N)⁻¹ by linarith [inv_pos.mpr hp]) (N-1)
  rw [inv_pow,← one_div ((1-γ/N)^(N-1)),le_div_iff₀ (pow_pos hp _)] at hu
  have hi : γ/N ≤ (1-γ/N)⁻¹ - 1 := by
    linarith only [one_sub_inv_le_log_of_pos hp,log_le_sub_one_of_pos hp]
  have hbound : n*m ≤ 1-Balance.s N γ := by
    change (1+n*((1-γ/N)⁻¹-1))*Balance.s N γ ≤ 1 at hu
    unfold m rate
    linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ n*Balance.s N γ by
      exact mul_nonneg (by linarith) hs.le)]
  rw [← mul_div_assoc,div_lt_one hd]
  linarith only [hbound,mul_pos (mul_pos hm (show 0 < n by linarith)) hd]

lemma sign_iff (hN : 2 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N)
    (hc : γc ∈ Ioo (0:ℝ) N) (hc' : wStarN N γc = RN N γc) :
    C2 (N-1:ℕ) (rate N γ) (RN N γ) < 0 ↔ γc < γ := by
  have hz := (Balance.original hN hc).mpr hc'
  have hs := (Balance.box hN hg).1
  have hr : Balance.residual N γ < 0 ↔ γc < γ := by
    have ht : Balance.residual N γ / Balance.s N γ < 0 ↔ Balance.residual N γ < 0 := by
      rw [div_lt_iff₀ hs,zero_mul]
    rw [← ht]
    have he : Balance.residual N γc / Balance.s N γc = 0 := by rw [hz,zero_div]
    rw [← he]
    exact (Balance.anti hN).lt_iff_gt hg hc
  have hn : 0 < ((N-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N-1)
  have hd := sub_pos.mpr (Balance.box hN hg).2
  have hp := hg.1.trans hg.2
  have eq : C2 (N-1:ℕ) (rate N γ) (RN N γ)*(1-Balance.s N γ)^2 =
      ((N-1:ℕ):ℝ)*Balance.residual N γ := by
    unfold C2 RN rate Balance.residual
    rw [show sN N γ = Balance.s N γ by rfl]
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
    field_simp
    ring
  rw [← hr,← mul_lt_mul_iff_left₀ (sq_pos_of_pos hd),zero_mul,eq]
  simpa using (mul_lt_mul_iff_right₀ hn : ((N-1:ℕ):ℝ)*Balance.residual N γ < ((N-1:ℕ):ℝ)*0 ↔ _)

lemma criteria (hn : 1 ≤ n) (hm : 0 < m) (hmn : m*(n+1) ≤ 1/2)
    (hw : 0 < w) (hmw : m*w < 1) :
    0 < slopeAt n w m ∧
    (C2 n m w = 0 → 0 < C3 n m w) ∧
    (C2 n m w < 0 → m*(w+n) < 1) ∧
    (0 ≤ C2 n m w → 1 ≤ w) := by
  have hw₁ (h : 0 ≤ C2 n m w) : 1 < w := by
    by_contra! hle
    unfold C2 at h
    linarith only [h,mul_le_mul_of_nonneg_right hle hw.le,
      mul_le_mul_of_nonneg_right hmn hw.le,mul_le_mul_of_nonneg_right hmn
        (show 0 ≤ n by linarith),hw,hn]
  refine ⟨by unfold slopeAt; linarith,?_,?_,fun h => (hw₁ h).le⟩
  · intro h
    have hw' := hw₁ h.ge
    have hn' : 0 < n := by linarith
    have he : m = 2*(2*(w+n)-(w^2+n))/((n+1)*(n+2*w)) := by
      rw [eq_div_iff (by positivity)]
      unfold C2 at h
      linarith
    rw [he]
    exact thm9_part1_C3_pos hn hw'
  intro h
  have hw' : w < n+2 := by
    by_contra! hu
    unfold C2 at h
    nlinarith [mul_nonneg (mul_pos hm (show 0 < n+1 by linarith)).le
      (show 0 ≤ w+n/2 by linarith),mul_nonneg (sub_nonneg.mpr hu) hw.le]
  linarith [mul_lt_mul_of_pos_left hw' hm]

theorem classification (hN : 2 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N)
    (hc : γc ∈ Ioo (0:ℝ) N) (hc' : wStarN N γc = RN N γc) :
    let n := ((N-1:ℕ):ℝ)
    let m := rate N γ
    ∀ᶠ l in 𝓝[<] m, Params n m l ∧ (∃ a b, Maximal n m l a b) ∧
      ∀ a b, Maximal n m l a b →
        (n*Balance.s N γ*b ≤ a*(1-Balance.s N γ) ↔ γc < γ) := by
  intro n m
  obtain ⟨hn,hm,hmn,hw,hmw⟩ := probe_parameters hN hg
  obtain ⟨hd,hcrit,hlo,hhi⟩ := criteria hn hm hmn hw hmw
  have ht := near_capacity hn hm (hmn.trans_lt (by norm_num : (1/2:ℝ) < 1))
    hw hd hcrit hlo hhi
  filter_upwards [ht] with l h
  refine ⟨h.1,h.2.1,?_⟩
  intro a b hmax
  rw [← sign_iff hN hg hc hc',← h.2.2 a b hmax]
  unfold RN
  rw [show sN N γ = Balance.s N γ by rfl,div_mul_eq_mul_div,div_le_iff₀
    (sub_pos.mpr (Balance.box hN hg).2)]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
