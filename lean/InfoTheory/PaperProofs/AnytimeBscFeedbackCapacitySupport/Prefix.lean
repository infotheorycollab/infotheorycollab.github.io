import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.GlobalSeparation
import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.StreamingCut
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Main

/-! The scalar prefix transform for the anytime feedback converse. -/
namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Filter

private lemma restrict_code {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {n m M : ℕ} (hm : 0 < m) (hle : m ≤ M) (hM : M ≤ 2 * m)
    (enc : FeedbackEncoder M n) (dec : Decoder M n) :
    minAvgErrorProb q n m ≤ 2 * avgErrorProb q enc dec := by
  have hM0 : 0 < M := hm.trans_le hle
  let emb : Fin m → Fin M := Fin.castLE hle
  let e : FeedbackEncoder m n := fun j i y => enc j (emb i) y
  let d : Decoder m n := fun y =>
    if h : (dec y).val < m then ⟨(dec y).val, h⟩ else ⟨0, hm⟩
  let err (i : Fin M) := ∑ y : Fin n → Bool, if dec y ≠ i then bscProb q enc i y else 0
  have herr (i : Fin M) : 0 ≤ err i := by
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact bscProb_nonneg hq0.le (by linarith) enc i y
    · exact le_rfl
  refine (minAvgErrorProb_le hq0.le (by linarith) e d).trans ?_
  unfold avgErrorProb
  rw [← mul_assoc]
  apply mul_le_mul _ _ (by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact bscProb_nonneg hq0.le (by linarith) e i y
    · exact le_rfl) (by positivity)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    exact_mod_cast hM
  · refine le_trans (b := ∑ i : Fin m, err (emb i)) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
      change (if d y ≠ i then bscProb q enc (emb i) y else 0) ≤ _
      split_ifs with hd he
      · exact le_rfl
      · have hh : dec y = emb i := not_not.mp he
        exact False.elim (hd (by simp [d, hh, emb]))
      · exact bscProb_nonneg hq0.le (by linarith) enc _ _
      · exact le_rfl
    · have hinj : Function.Injective emb := fun _ _ h => Fin.ext (congrArg (fun a : Fin M => a.val) h)
      rw [← Finset.sum_image (f := err) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg herr

/-- The prefix bound even allows an achievable rate strictly above the rate under test.
The spare rate absorbs both ceilings in the arrival time. -/
lemma prefix_rate {q R S r α : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hr : 0 < r) (hrR : r < R) (hRC : R < C_bsc q) (hRS : R < S)
    (ha : IsAnytimeAchievable q S α) :
    α ≤ R / (R - r) * E_f_bsc q r := by
  have hR := hr.trans hrR
  have hrC := hrR.trans hRC
  have hr1 := hrC.trans (C_bsc_lt_one hq0 hq1)
  rcases ha with ⟨hS, hα, code, K, hK, hb⟩
  unfold E_f_bsc P_f
  rw [if_neg hr.ne', (exact_bsc_feedback_reliability hq0 hq1 hr hrC).limsup_eq,
    div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hrR), mul_comm R, ← div_le_iff₀ hR]
  apply (bsc_feedback_operational hq0 hq1 hr hrC).2
  intro ε hε
  have hd : 0 < r * S / R - r := sub_pos.mpr ((lt_div_iff₀ hR).mpr (by nlinarith))
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + S) / (r * S / R - r))
  have hlim := (tendsto_log2_linear_div_n (c := (K + 1)⁻¹) (by positivity)).eventually
    (Iic_mem_nhds hε)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1, hlim] with n hn hn1 hel
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbig := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  let m := ⌈(n : ℝ) * r⌉₊
  have hm : (m : ℝ) < (n : ℝ) * r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmn : (m : ℝ) ≤ (n : ℝ) + 1 := by nlinarith
  have htime : (arrivalTime S m : ℝ) ≤ (n : ℝ) * r / R := by
    refine (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg m) hS.le)).le.trans ?_
    rw [← le_sub_iff_add_le, div_le_iff₀ hS]
    rw [sub_mul, show (n : ℝ) * r / R * S = n * (r * S / R) by ring] <;> linarith
  have htn : arrivalTime S m ≤ n :=
    Nat.cast_le.mp (htime.trans ((div_le_iff₀ hR).mpr (by nlinarith)))
  obtain ⟨e, d, _, he⟩ := exists_prefix_block_code hq0.le (by linarith) hS code n m
    ((arrivalTime_le_iff hS).mp htn)
  have hM : msgCount n r ≤ 2 ^ m := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hM' : 2 ^ m ≤ 2 * msgCount n r := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm.le
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one] at hpow
    have hcast : (2 : ℝ) ^ m ≤ 2 * (msgCount n r : ℝ) := by
      linarith [show (2 : ℝ) ^ ((n : ℝ) * r) ≤ (msgCount n r : ℝ) from Nat.le_ceil _]
    exact_mod_cast hcast
  have hsum : avgErrorProb q e d ≤
      (n + 1 : ℝ) * (K + 1) * (2 : ℝ) ^ (-α * (n - (n : ℝ) * r / R)) := by
    refine he.trans ?_
    calc
      _ ≤ ∑ _ : Fin m, K * (2 : ℝ) ^ (-α * (n - (n : ℝ) * r / R)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : arrivalTime S (i.val + 1) ≤ arrivalTime S m :=
          Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr i.isLt) hS.le)
        refine (hb _ _ (by omega) (hi.trans htn)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hK)
        rw [Nat.cast_sub (hi.trans htn)]
        nlinarith [(Nat.cast_le.mpr hi).trans htime]
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hmn (by linarith) hK (by positivity)) (by positivity)
  have hm0 : 0 < msgCount n r := Nat.ceil_pos.mpr (by positivity)
  refine (restrict_code hq0 hq1 hm0 hM hM' e d).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← div_inv_eq_mul (2 * ((n : ℝ) + 1)) (K + 1)]
  change log2 (2 * ((n : ℝ) + 1) / (K + 1)⁻¹) / (n : ℝ) ≤ ε at hel
  have hfac := (div_le_iff₀ hn0).mp hel
  have hp : (0 : ℝ) < 2 * (n + 1 : ℝ) / (K + 1)⁻¹ := by positivity
  apply le_of_not_gt
  intro hgt
  have hlog := log2_lt_log2 (Real.rpow_pos_of_pos (by norm_num) _) hgt
  rw [log2_mul hp.ne' (by positivity), log2_two_rpow, log2_two_rpow] at hlog
  have heq : -(n : ℝ) * (α * (R - r) / R - ε) =
      -α * (n - (n : ℝ) * r / R) + ε * n := by field_simp; ring
  linarith

private lemma sp_support {q r ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) : E0_bsc q ρ - ρ * r ≤ E_sp q r := by
  refine le_csSup ⟨D_bsc q, ?_⟩ ⟨ρ, hρ, rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (sub_le_self _ (mul_nonneg ha hr)).trans (E0_bsc_lt_D_bsc hq0 hq1 ha).le

private lemma bzh_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    E_BZH_bsc q 0 = F3_bsc q := by
  have hp : 0 < 1 - q := by linarith
  have hD : spherePackingExp q 0 = D_bsc q := by
    unfold spherePackingExp D_bsc
    have hinv : h2InvLeft 1 = 1 / 2 := by
      have h := h2InvLeft_eq_of_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
      rwa [binEntropy_half] at h
    rw [sub_zero, hinv]
    unfold klBernBits
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      log2_div (by norm_num) hq0.ne', log2_div (by norm_num) hp.ne',
      log2_div (by norm_num) (by norm_num), log2_mul (by norm_num) (by positivity),
      Real.sqrt_eq_rpow, log2_rpow (by positivity), log2_mul hp.ne' hq0.ne',
      log2_one, log2_two]
    ring
  unfold E_BZH_bsc tangentBound
  refine IsLeast.csInf_eq ⟨⟨0, ⟨by simp, by norm_num⟩, by simp [F3_bsc]⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [zero_div, hD]
  have ht0 : 0 ≤ t := by simpa using ht.1
  change _ ≤ (1 - t) * F3_bsc q + t * D_bsc q
  nlinarith [mul_le_mul_of_nonneg_left (F3_bsc_lt_D_bsc hq0 hq1).le ht0]

private lemma tangent_geometry {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    0 < R_tan_bsc q ∧ R_tan_bsc q < C_bsc q ∧
    E_sp q (R_tan_bsc q) = F3_bsc q - rhoStar_bsc q * R_tan_bsc q ∧
    ∀ r : ℝ, 0 ≤ r → r < C_bsc q →
      E_BZH_bsc q r = if r ≤ R_tan_bsc q then F3_bsc q - rhoStar_bsc q * r
        else E_sp q r := by
  obtain ⟨hp, he⟩ := rhoStar_spec hq0 hq1
  rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith)] at he
  have h1 : 1 < 1 + rhoStar_bsc q := by linarith
  have ht : R_tan_bsc q = RParam q (1 + rhoStar_bsc q) :=
    E0_deriv_eq_RParam hq0 (by linarith) (by linarith)
  obtain ⟨ha, hb, hc⟩ := bsc_transition hq0 hq1 h1 he
  rw [ht]
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [E_sp_eq_spherePackingExp hq0 hq1 ha hb, hc, add_sub_cancel_left]; rfl
  · intro r hr hrC
    rcases hr.eq_or_lt with rfl | h
    · rw [bzh_zero hq0 hq1, if_pos ha.le, mul_zero, sub_zero]
    rw [E_sp_eq_spherePackingExp hq0 hq1 h hrC]
    unfold E_BZH_bsc
    rw [tangentBound_eq_piecewise hq0 hq1 h hrC h1 he, add_sub_cancel_left]; rfl

lemma focus_lower {q R ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (h : ρ * R ≤ E0_bsc q ρ) :
    E0_bsc q ρ ≤ E_focus q R := by
  refine le_csInf ⟨_, 0, le_rfl, hR, rfl⟩ ?_
  rintro _ ⟨r, hr, hrR, rfl⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hrR)]
  linarith [mul_le_mul_of_nonneg_left (sp_support hq0 hq1 hr hρ) hR.le,
    mul_le_mul_of_nonneg_left h hr]

lemma focus_strict {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hR : 0 < R) (hsmall : R < R_0_bsc q) : F3_bsc q < E_focus q R := by
  obtain ⟨hp, he⟩ := rhoStar_spec hq0 hq1
  have hlt : rhoStar_bsc q < F3_bsc q / R :=
    (lt_div_iff₀ hR).mpr (by linarith [(lt_div_iff₀ hp).mp hsmall])
  have h := E0_bsc_strictMono hq0 hq1 hp.le (hp.trans hlt).le hlt
  rw [he] at h
  exact h.trans_le (focus_lower hq0 hq1 hR (hp.trans hlt).le (by rw [div_mul_cancel₀ _ hR.ne']; exact h.le))

private lemma focus_at {q R r : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hr : 0 ≤ r) (hrR : r < R) : E_focus q R ≤ R / (R - r) * E_sp q r := by
  refine csInf_le ⟨0, ?_⟩ ⟨r, hr, hrR, rfl⟩
  rintro _ ⟨u, hu, huR, rfl⟩
  have hu' := sp_support hq0 hq1 hu (le_refl 0)
  rw [E0_bsc_zero hq0 (by linarith), zero_mul, sub_zero] at hu'
  exact mul_nonneg (div_nonneg (hu.trans huR.le) (sub_nonneg.mpr huR.le)) hu'

lemma prefix_bzh {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hR : 0 < R) (hRC : R < C_bsc q) :
    prefixTransform (E_BZH_bsc q) R = min (F3_bsc q) (E_focus q R) := by
  obtain ⟨ht, htC, htsp, hpw⟩ := tangent_geometry hq0 hq1
  obtain ⟨hp, he⟩ := rhoStar_spec hq0 hq1
  have hline (r : ℝ) (hr : 0 ≤ r) : F3_bsc q - rhoStar_bsc q * r ≤ E_sp q r := by
    rw [← he]; exact sp_support hq0 hq1 hr hp.le
  have hlo : ∀ r : ℝ, 0 ≤ r → r < R →
      min (F3_bsc q) (E_focus q R) ≤ R / (R - r) * E_BZH_bsc q r := by
    intro r hr hrR
    rw [hpw r hr (hrR.trans hRC)]
    split_ifs with hrt
    · by_cases h : rhoStar_bsc q * R ≤ F3_bsc q
      · refine (min_le_left _ _).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hrR)]
        linarith [mul_le_mul_of_nonneg_left h hr]
      have htR : R_tan_bsc q < R := by
        have hnn := sp_support hq0 hq1 ht.le (le_refl 0)
        rw [E0_bsc_zero hq0 (by linarith), zero_mul, sub_zero, htsp] at hnn
        by_contra! hle
        exact h (by nlinarith)
      refine (min_le_right _ _).trans ((focus_at hq0 hq1 ht.le htR).trans ?_)
      rw [htsp, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (sub_pos.mpr htR) (sub_pos.mpr hrR)]
      linarith [mul_nonneg hR.le (mul_nonneg (sub_nonneg.mpr hrt)
        (sub_nonneg.mpr (le_of_not_ge h)))]
    · exact (min_le_right _ _).trans (focus_at hq0 hq1 hr hrR)
  have hub (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
      prefixTransform (E_BZH_bsc q) R ≤ R / (R - r) * E_BZH_bsc q r := by
    refine csInf_le ⟨min (F3_bsc q) (E_focus q R), ?_⟩ ⟨r, hr, hrR, rfl⟩
    rintro _ ⟨u, hu, huR, rfl⟩
    exact hlo u hu huR
  refine le_antisymm (le_min ?_ ?_) (le_csInf ⟨_, 0, le_rfl, hR, rfl⟩ ?_)
  · simpa [bzh_zero hq0 hq1, hR.ne'] using hub 0 le_rfl hR
  · refine le_csInf ⟨_, 0, le_rfl, hR, rfl⟩ ?_
    rintro _ ⟨u, hu, huR, rfl⟩
    refine (hub u hu huR).trans (mul_le_mul_of_nonneg_left ?_
      (div_nonneg hR.le (sub_nonneg.mpr huR.le)))
    rw [hpw u hu (huR.trans hRC)]
    split_ifs
    · exact hline u hu
    · exact le_rfl
  · rintro _ ⟨u, hu, huR, rfl⟩
    exact hlo u hu huR

theorem combined_converse {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hR : 0 < R) (hRC : R < C_bsc q) :
    anytimeReliability q R ≤ prefixTransform (E_f_bsc q) R ∧
    prefixTransform (E_f_bsc q) R = min (F3_bsc q) (E_focus q R) ∧
    prefixTransform (E_BZH_bsc q) R = min (F3_bsc q) (E_focus q R) ∧
    (R < R_0_bsc q → F3_bsc q < E_focus q R) ∧
    (R ≤ R_0_bsc q → prefixTransform (E_BZH_bsc q) R = F3_bsc q) := by
  have heq : prefixTransform (E_f_bsc q) R = prefixTransform (E_BZH_bsc q) R := by
    have hpt (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) : E_f_bsc q r = E_BZH_bsc q r := by
      unfold E_f_bsc P_f
      rcases hr.eq_or_lt with rfl | h
      · rw [if_pos rfl, bzh_zero hq0 hq1]
      · rw [if_neg h.ne']
        exact (exact_bsc_feedback_reliability hq0 hq1 h (hrR.trans hRC)).limsup_eq
    unfold prefixTransform
    congr 1
    ext v
    simp only [Set.mem_setOf_eq]
    constructor <;> rintro ⟨r, hr, hrR, hv⟩ <;> exact ⟨r, hr, hrR, by simpa only [hpt r hr hrR] using hv⟩
  have he := prefix_bzh hq0 hq1 hR hRC
  refine ⟨?_, heq.trans he, he, focus_strict hq0 hq1 hR, ?_⟩
  · by_cases hne : {α : ℝ | 0 < α ∧ R < anytimeCapacity q α}.Nonempty
    · refine csSup_le hne ?_
      rintro α ⟨ha, hcap⟩
      have hneS : {S : ℝ | IsAnytimeAchievable q S α}.Nonempty := by
        by_contra h
        unfold anytimeCapacity at hcap
        rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hcap
        linarith
      obtain ⟨S, hS, hRS⟩ := exists_lt_of_lt_csSup hneS hcap
      refine le_csInf ⟨_, 0, le_rfl, hR, rfl⟩ ?_
      rintro _ ⟨r, hr, hrR, rfl⟩
      rcases hr.eq_or_lt with rfl | h
      · rw [sub_zero, div_self hR.ne', one_mul, E_f_bsc, if_pos rfl]
        exact anytime_feedback_converse hq0 hq1 hS
      exact prefix_rate hq0 hq1 h hrR hRC hRS hS
    · unfold anytimeReliability
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, heq, he]
      refine le_min (F3_bsc_pos hq0 hq1).le ?_
      have h0 := E0_bsc_zero hq0 (by linarith)
      exact h0 ▸ focus_lower hq0 hq1 hR (le_refl 0) (by rw [h0, zero_mul])
  · intro hsmall
    obtain ⟨hp, hstar⟩ := rhoStar_spec hq0 hq1
    have h : rhoStar_bsc q * R ≤ E0_bsc q (rhoStar_bsc q) := by
      rw [hstar, mul_comm]; exact (le_div_iff₀ hp).mp hsmall
    rw [he, min_eq_left (hstar ▸ focus_lower hq0 hq1 hR hp.le h)]


/-- A strict rate has slack in the exponent as well, including when the supremum
has no maximizing pair. Perturb the small root instead of differentiating it. -/
lemma wc_open {q R θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hθ : 0 < θ) (hF : θ < F3_bsc q) (hR : 0 < R) (h : R < R_WC_bsc q θ) :
    ∃ t : ℝ, θ < t ∧ t < F3_bsc q ∧ R < R_WC_bsc q t ∧
      ∃ ρ s : ℝ, 0 < ρ ∧ 0 < s ∧ s ≤ min ρ 1 ∧ t < E_cut q ρ s ∧
        (ρ * (1 - lambda2_bsc q t + (lambda2_bsc q t)^2/s) - (lambda2_bsc q t)^2) * R <
          (1 - 2*lambda2_bsc q t)*θ := by
  have hne : ∀ S : Set ℝ, 0 < sSup S → S.Nonempty := by
    intro S hs
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at hs
    exact hs.false
  obtain ⟨_, ⟨ρ, s, hp, hs, hs', hE, rfl⟩, hv⟩ :=
    exists_lt_of_lt_csSup (hne _ (hR.trans h)) h
  let l := lambda2_bsc q θ
  obtain ⟨hl, ha⟩ := lambda2_spec hq0 hq1 hθ (hF.trans (F3_bsc_lt_D_bsc hq0 hq1))
  let t := fun x => -log2 (A_cut q x)
  have he : t l = θ := by unfold t l; rw [ha, log2_two_rpow, neg_neg]
  have hc : ContinuousAt t l :=
    (((A_cut_continuous hq0 (by linarith)).continuousAt.log
      (A_cut_pos hq0 (by linarith) l).ne').div_const _).neg
  let D := fun x : ℝ => ρ * (1 - x + x^2/s) - x^2
  have hd : 0 < D l := by
    have hsp : s ≤ ρ := hs'.trans (min_le_left _ _)
    have hd' : D l = ρ * (1-l) + l^2 * (ρ/s - 1) := by unfold D; field_simp; ring
    rw [hd']
    exact add_pos_of_pos_of_nonneg (mul_pos hp (by linarith [show l < 1/2 from hl.2]))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((one_le_div hs).mpr hsp)))
  let g := fun x : ℝ => (1-2*x)*t x/D x
  have hgc : ContinuousAt g l := by
    unfold g
    apply ContinuousAt.div _ _ hd.ne'
    · exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul hc
    · unfold D; fun_prop
  have hgv : R < g l := by unfold g; rw [he]; exact hv
  have hgood : ∀ᶠ x in nhds l, x < 1/2 ∧ t x < F3_bsc q ∧ t x < E_cut q ρ s ∧ R < g x :=
    (gt_mem_nhds hl.2).and ((hc.eventually (gt_mem_nhds (he.trans_lt hF))).and
      ((hc.eventually (gt_mem_nhds (he.trans_lt hE))).and (hgc.eventually (lt_mem_nhds hgv))))
  have hsl : ∀ᶠ x in nhds l, D x * R < (1-2*x)*θ := by
    apply (show ContinuousAt (fun x => (1-2*x)*θ - D x * R) l by unfold D; fun_prop).eventually
      (lt_mem_nhds (show 0 < (1-2*l)*θ - D l * R by linarith [(lt_div_iff₀ hd).mp hv])) |>.mono
    intro x hx
    exact sub_pos.mp hx
  obtain ⟨x, ⟨⟨hx, hxF, hxE, hxR⟩, hslx⟩, hxl⟩ :=
    (((hgood.and hsl).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi l))).and self_mem_nhdsWithin).exists
  change l < x at hxl
  have hx0 : 0 < x := hl.1.trans hxl
  have ht : θ < t x := by
    rw [← he]
    exact neg_lt_neg (log2_lt_log2 (A_cut_pos hq0 (by linarith) _)
      (A_cut_strictAntiOn_left hq0 hq1 ⟨hl.1.le,hl.2.le⟩ ⟨hx0.le,hx.le⟩ hxl))
  have htx := hθ.trans ht
  have hxD := hxF.trans (F3_bsc_lt_D_bsc hq0 hq1)
  have hxlam : x = lambda2_bsc q (t x) := by
    refine (existsUnique_lambda2 hq0 hq1 htx hxD).unique ⟨⟨hx0,hx⟩, ?_⟩
      (lambda2_spec hq0 hq1 htx hxD)
    unfold t
    rw [neg_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2,
      mul_div_cancel₀ _ log2_pos_denom.ne', Real.exp_log (A_cut_pos hq0 (by linarith) x)]
  have hb : ∀ S : Set ℝ, 0 < sSup S → BddAbove S := by
    intro S hs0
    by_contra hn
    rw [Real.sSup_of_not_bddAbove hn] at hs0
    exact hs0.false
  refine ⟨t x, ht, hxF, hxR.trans_le (le_csSup
    (hb _ (stack_bounds hq0 hq1 htx hxF).2.1) ⟨ρ, s, hp, hs, hs', hxE, ?_⟩), ρ, s, hp, hs, hs', hxE, ?_⟩
  · unfold g D
    conv_rhs => rw [← hxlam]
  · rw [← hxlam]
    exact hslx

lemma bzh_interior {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hR : 0 < R) (hRC : R < C_bsc q) : E_BZH_bsc q R ∈ Set.Ioo 0 (F3_bsc q) := by
  have hsp (r : ℝ) (hr : 0 < r) (hrC : r < C_bsc q) : 0 < E_sp q r := by
    obtain ⟨hz, he⟩ := h2InvLeft_mem (show (0 : ℝ) ≤ 1-r by linarith [C_bsc_lt_one hq0 hq1])
      (by linarith)
    have hzq : q < h2InvLeft (1-r) := by
      by_contra! hh
      have hm := strictMonoOn_binEntropy.monotoneOn hz ⟨hq0.le,hq1.le⟩ hh
      change r < 1 - binEntropy q at hrC
      linarith
    rw [E_sp_eq_spherePackingExp hq0 hq1 hr hrC]
    exact (klBernBits_self hq0 (by linarith)).symm.trans_lt
      (strictMonoOn_klBernBits hq0 hq1 ⟨le_rfl,hq1.le⟩ ⟨hzq.le,hz.2⟩ hzq)
  constructor
  · obtain ⟨ht, htc, he, hpw⟩ := tangent_geometry hq0 hq1
    rw [hpw R hR.le hRC]
    split_ifs with h
    · have := hsp _ ht htc
      rw [he] at this
      nlinarith [(rhoStar_spec hq0 hq1).1]
    exact hsp R hR hRC
  · obtain ⟨a, ha, he⟩ := exists_dual_attaining_tangentBound hq0 hq1 hR hRC
    unfold E_BZH_bsc F3_bsc
    rw [← he]
    rcases ha.eq_or_lt with rfl | h
    · rw [B_func_one]
      have hp : 0 < zeroRateExp q := F3_bsc_pos hq0 hq1
      rw [min_eq_right hp.le]; linarith
    · exact (sub_lt_self _ (mul_pos (sub_pos.mpr h) hR)).trans_le (min_le_left _ _)

/-- The operational implication in Theorem 8, isolated from the stack construction. -/
theorem separation_from_stack {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1/2)
    (hR : 0 < R) (hRC : R < C_bsc q)
    (hstack : ∀ t, 0 < t → t < F3_bsc q → R_WC_bsc q t ≤ anytimeCapacity q t) :
    E_BZH_bsc q R < anytimeReliability q R ∧ E_f_bsc q R ≤ E_BZH_bsc q R := by
  obtain ⟨h0,hF⟩ := bzh_interior hq0 hq1 hR hRC
  have hr : R ≤ R_BZH_bsc q (E_BZH_bsc q R) :=
    le_csSup ⟨C_bsc q, fun _ h => h.2.1.le⟩ ⟨hR.le,hRC,le_rfl⟩
  obtain ⟨t, ht, htf, hv, _⟩ := wc_open hq0 hq1 h0 hF hR
    (hr.trans_lt (R_BZH_lt_R_WC hq0 hq1 h0 hF))
  exact ⟨ht.trans_le (le_csSup (anytimeReliability_bddAbove hq0 hq1 hR)
    ⟨h0.trans ht, hv.trans_le (hstack _ (h0.trans ht) htf)⟩), lem_bzh_bound hq0 hq1 hR hRC⟩


/-- The four strict stack inequalities. The unused fifth inequality follows from l < 1.
Choosing interior points of the three intervals avoids small-δ bookkeeping. -/
lemma choose_stack_parameters {x ρ γ l : ℝ} (hx : 0 < x) (hp : 0 < ρ) (hg : 0 ≤ γ)
    (hl : 0 < l) (hl' : l < 1/2)
    (h : ρ*(1-l)+l^2*γ < (1-2*l)*x) :
    ∃ y a₁ a₂ : ℝ, 0 < y ∧ 0 < a₁ ∧ γ < a₂ ∧
      -x + ρ + l*a₁ < 0 ∧ y - a₁ + ρ + l*a₁ < 0 ∧
      x + γ - a₂ + l*a₂ < 0 ∧ -y + l*a₂ < 0 := by
  have hl1 : 0 < 1-l := by linarith
  have hmid : (x+γ)/(1-l)*l < ((1-l)*x-ρ)/l := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hl1 hl]
    linarith
  obtain ⟨y, hy, hy'⟩ := exists_between hmid
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have hi : (ρ + y)/(1-l) < (x-ρ)/l := by
    rw [div_lt_div_iff₀ hl1 hl]
    linarith [(lt_div_iff₀ hl).mp hy']
  obtain ⟨a₁, ha, ha'⟩ := exists_between hi
  obtain ⟨a₂, hb, hb'⟩ := exists_between ((lt_div_iff₀ hl).mpr hy)
  have hb0 := (div_lt_iff₀ hl1).mp hb
  have ha0 := (div_lt_iff₀ hl1).mp ha
  refine ⟨y, a₁, a₂, hy0, lt_trans (by positivity) ha, ?_, ?_, ?_, ?_, ?_⟩
  · have hbpos : 0 < a₂ := lt_trans (by positivity) hb
    nlinarith
  · linarith [(lt_div_iff₀ hl).mp ha']
  · linarith
  · linarith
  · linarith [(lt_div_iff₀ hl).mp hb']

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
