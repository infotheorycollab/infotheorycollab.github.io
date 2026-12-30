import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Imbalance
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ImbalanceCaps

/-!
# Appendix A (Steps 2–7): Finite Box Certificate Implies Imbalance Exclusion

Replaces the analytic `ImbalanceBoxCover` hypothesis with the purely finite numeric certificate
`ImbalanceBoxCertificate` (certified by `code/certify_imbalance.py` with 1134 boxes and
independently by `code/referee2_imbalance.py` with 1051 boxes), and formally proves in Lean 4
all analytic steps of Appendix A (Steps 2–7):
- Step 2 (`appendixA_step2_supports`): Rescaling to `U ≥ 1.9` forces `2 * radius f < 1` and
  `2 * radius g < 1`, so `f, g` vanish outside `(-1/2, 1/2)`.
- Step 3–4 (`appendixA_step4_tail_bound`): Unit-period cap and deletion bound for `f` and `g`.
- Step 5 (`appendixA_step5_two_term`): Two-term majorization bound `∑ f_k² g_k² ≤ X Y + p min(q, Y)`.
- Step 6 (`appendixA_step6_three_term_saving`): Lowered caps + three-term majorants + completing
  the square, giving `∑ f_k² g_k² ≤ H_two - Δ`.
- Step 7 (`imbalanceBoxCover_of_certificate`): Combining Steps 2–7 with `ImbalanceBoxCertificate`
  proves `ImbalanceBoxCover`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Finset

noncomputable section

/-- A single finite certified box covering ratios `t = V / U ∈ [l, r]` in Appendix A. -/
structure ImbalanceBox where
  l : ℝ
  r : ℝ
  U : ℝ
  ζ_f : ℝ
  B_lo_f : ℝ
  B_hi_f : ℝ
  Q_hi_f : ℝ
  c_hi_f : ℝ
  D_f : ℝ
  ζ_g : ℝ
  B_lo_g : ℝ
  B_hi_g : ℝ
  Q_hi_g : ℝ
  c_hi_g : ℝ
  D_g : ℝ
  useStep6 : Bool

namespace ImbalanceBox

def S (b : ImbalanceBox) : ℝ := (b.U - 1) / 2
def R (b : ImbalanceBox) : ℝ := (b.U * b.r - 1) / 2
def x (b : ImbalanceBox) : ℝ := b.c_hi_f + (b.B_hi_f * b.U + b.Q_hi_f / b.B_lo_f) / 2
def y (b : ImbalanceBox) : ℝ := b.c_hi_g + (b.B_hi_g * (b.U * b.r) + b.Q_hi_g / b.B_lo_g) / 2
def X (b : ImbalanceBox) : ℝ := b.x ^ 2
def Y (b : ImbalanceBox) : ℝ := b.y ^ 2
def p (b : ImbalanceBox) : ℝ := b.S - b.X
def q (b : ImbalanceBox) : ℝ := b.R - b.Y
def H_two (b : ImbalanceBox) : ℝ := b.X * b.Y + b.p * min b.q b.Y
def a (b : ImbalanceBox) : ℝ := (2 * b.x - 3 / 1000) * (2 * (b.y - 3 / 1000) ^ 2 - b.R)
def d (b : ImbalanceBox) : ℝ := (2 * b.y - 3 / 1000) * (2 * (b.x - 3 / 1000) ^ 2 - b.S)
def m (b : ImbalanceBox) : ℝ := b.q - b.D_g
def n (b : ImbalanceBox) : ℝ := b.p - b.D_f
def Δ (b : ImbalanceBox) : ℝ :=
  min ((3 / 1000) * b.a)
    (min ((3 / 1000) * b.d)
      (b.D_f * b.m * b.a * b.B_lo_f / (b.a * b.B_lo_f + b.m) +
       b.D_g * b.n * b.d * b.B_lo_g / (b.d * b.B_lo_g + b.n)))
def H (b : ImbalanceBox) : ℝ := if b.useStep6 then b.H_two - b.Δ else b.H_two

/-- Purely finite numeric validity inequalities for one box in `certify_imbalance.py`. -/
def Valid (b : ImbalanceBox) : Prop :=
  105 / 100 ≤ b.l ∧ b.l ≤ b.r ∧ b.r ≤ 46 / 10 ∧ 19 / 10 ≤ b.U ∧
  0 < b.ζ_f ∧ b.ζ_f < Real.pi ∧ 0 < b.B_lo_f ∧
  b.B_lo_f ≤ B_unit b.ζ_f ∧ B_unit b.ζ_f ≤ b.B_hi_f ∧
  Q_unit b.ζ_f ≤ b.Q_hi_f ∧ Real.cos b.ζ_f ≤ b.c_hi_f ∧
  0 < b.ζ_g ∧ b.ζ_g < Real.pi ∧ 0 < b.B_lo_g ∧
  b.B_lo_g ≤ B_unit b.ζ_g ∧ B_unit b.ζ_g ≤ b.B_hi_g ∧
  Q_unit b.ζ_g ≤ b.Q_hi_g ∧ Real.cos b.ζ_g ≤ b.c_hi_g ∧
  0 < b.p ∧ b.p < b.X ∧ 0 < b.q ∧
  (b.useStep6 = true →
    0 < b.D_f ∧ b.D_f ≤ P2_unit b.ζ_f ^ 2 ∧
    b.D_f ≤ (Q_unit b.ζ_f / B_unit b.ζ_f ^ 2 - 1) / 2 - P1_unit b.ζ_f ^ 2 - P2_unit b.ζ_f ^ 2 ∧
    0 < b.D_g ∧ b.D_g ≤ P2_unit b.ζ_g ^ 2 ∧
    b.D_g ≤ (Q_unit b.ζ_g / B_unit b.ζ_g ^ 2 - 1) / 2 - P1_unit b.ζ_g ^ 2 - P2_unit b.ζ_g ^ 2 ∧
    3 / 1000 < b.x ∧ 3 / 1000 < b.y ∧
    2 * b.D_f < b.p ∧ 2 * b.D_g < b.q ∧
    0 < b.a ∧ 0 < b.d) ∧
  C0_imb * (1 + 2 * b.H) ^ 2 * (1 + b.l ^ 2) < (b.U * b.l) ^ 2

end ImbalanceBox

/-- **Purely finite NUMERIC certificate for Lemma 8** (`code/certify_imbalance.py` /
`code/referee2_imbalance.py`): there exists a finite set of valid boxes covering `[1.05, 4.6]`. -/
structure ImbalanceBoxCertificate : Prop where
  cover : ∃ bs : Finset ImbalanceBox,
    (∀ b ∈ bs, b.Valid) ∧
    ∀ t ∈ Icc (105 / 100 : ℝ) (46 / 10), ∃ b ∈ bs, b.l ≤ t ∧ t ≤ b.r

/-- Helper: if a symmetric decreasing function `f` agrees a.e. with a compactly supported
function `f₁`, then `{x ≥ 0 | f x > 0}` is bounded above. -/
private lemma bddAbove_of_symmDecr_ae_compact {f f₁ : ℝ → ℝ}
    (hf_sd : IsSymmDecr f) (hae : f =ᵐ[volume] f₁) (hcs : HasCompactSupport f₁) :
    BddAbove {x : ℝ | 0 ≤ x ∧ 0 < f x} := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, fun x hx => ?_⟩
  by_contra hgt; push Not at hgt
  have hvol : 0 < volume (Ioo (max R 0) x) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hsub : Ioo (max R 0) x ⊆ {y : ℝ | f y ≠ f₁ y} := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (le_max_right R 0) hy.1.le
    have hfy_pos : 0 < f y := hx.2.trans_le (hf_sd.2 (Set.mem_Ici.mpr hy0) (Set.mem_Ici.mpr hx.1) hy.2.le)
    have hf1_zero : f₁ y = 0 := by
      by_contra hne
      have hmem : y ∈ tsupport f₁ := subset_tsupport f₁ (Function.mem_support.mpr hne)
      have hball := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hball
      linarith [hy.1, le_max_left R 0]
    simp only [Set.mem_setOf_eq]; linarith
  have hzero : volume {y : ℝ | f y ≠ f₁ y} = 0 := ae_iff.mp hae
  exact not_lt_of_ge (hzero ▸ measure_mono hsub) hvol

/-- **Appendix A, Step 2**: For a symmetric decreasing minimizing pair `(f, g)` with
`Phi f g < 1`, `19/10 ≤ U`, and `U ≤ V`, both `f` and `g` vanish outside `(-1/2, 1/2)`. -/
theorem appendixA_step2_supports {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecr f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecr g)
    (hmin : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi f g ≤ Phi f' g')
    (hPhi : Phi f g < 1) (hU_ge : 19 / 10 ≤ l2Sq f) (hUV : l2Sq f ≤ l2Sq g) :
    (∀ x, 1 / 2 ≤ |x| → f x = 0) ∧ (∀ x, 1 / 2 ≤ |x| → g x = 0) := by
  set U := l2Sq f
  set V := l2Sq g
  set M := l2Sq (conv f g)
  set ω := V ^ 2 / (U ^ 2 + V ^ 2)
  have hU : 0 < U := l2Sq_pos_of_isDensity hf hf2
  have hV : 0 < V := l2Sq_pos_of_isDensity hg hg2
  have hM : 0 < M := l2Sq_conv_pos_of_isDensity hf hg hg2
  have hden_pos : 0 < U ^ 2 + V ^ 2 := by positivity
  have hω_pos : 0 < ω := div_pos (sq_pos_of_pos hV) hden_pos
  have h1mω_eq : 1 - ω = U ^ 2 / (U ^ 2 + V ^ 2) := by
    unfold ω; field_simp [hden_pos.ne']; ring
  have h1mω_pos : 0 < 1 - ω := by rw [h1mω_eq]; positivity
  obtain ⟨hEL_f, hEL_g, _, hcs_f, _, hcs_g⟩ := lemma2_a_EL hf hf2 hf_sd.1 hg hg2 hg_sd.1 hmin
  have hbdd_f : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < f x} :=
    bddAbove_of_symmDecr_ae_compact hf_sd hEL_f hcs_f
  have hbdd_g : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < g x} :=
    bddAbove_of_symmDecr_ae_compact hg_sd hEL_g hcs_g
  have hlen_f := support_length_le_of_EL hf hf2 hf_sd hg hg2 hU hM hω_pos h1mω_pos hEL_f hbdd_f
  have hlen_g : 2 * radius g ≤ (1 / M - (1 - ω) / V) / ω := by
    have hEL_g' : ∀ᵐ x ∂volume, g x = (V / (1 - ω)) * max 0 (conv (conv g f) f x / M - (1 - (1 - ω))) := by
      filter_upwards [hEL_g] with x hx; simpa [sub_sub_cancel] using hx
    have hM_comm : l2Sq (conv g f) = M := by rw [conv_comm]
    have h := support_length_le_of_EL hg hg2 hg_sd hf hf2 hV hM h1mω_pos (by linarith) hEL_g' hbdd_g
    simpa [sub_sub_cancel] using h
  -- From `Phi f g < 1`, derive `U / M < √(1 + σ)` where `σ = (U / V)^2 ∈ (0, 1]`.
  set t := V / U
  set σ := (U / V) ^ 2
  have ht_ge : 1 ≤ t := (one_le_div hU).mpr hUV
  have hσ_pos : 0 < σ := by positivity
  have hσ_le : σ ≤ 1 := by
    have h1 : U / V ≤ 1 := (div_le_one hV).mpr hUV
    have h0 : 0 ≤ U / V := div_nonneg hU.le hV.le
    nlinarith
  have hUM_sq : (U / M) ^ 2 < 1 + σ := by
    unfold Phi at hPhi
    have hden_phi : 0 < M ^ 2 * ((U⁻¹) ^ 2 + (V⁻¹) ^ 2) := by positivity
    have hgt1 : 1 < M ^ 2 * ((U⁻¹) ^ 2 + (V⁻¹) ^ 2) := (div_lt_one hden_phi).mp hPhi
    have hid : M ^ 2 * ((U⁻¹) ^ 2 + (V⁻¹) ^ 2) = (1 + σ) / (U / M) ^ 2 := by
      unfold σ; field_simp [hU.ne', hV.ne', hM.ne']
    rw [hid, one_lt_div (by positivity)] at hgt1
    exact hgt1
  have hUM_lt : U / M < Real.sqrt (1 + σ) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg (U / M)) hUM_sq
    rwa [Real.sqrt_sq (div_nonneg hU.le hM.le)] at h1
  have hsqrt_pow : (1 + σ) * Real.sqrt (1 + σ) = (1 + σ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]
    norm_num
  have hnum := appendixA_step2_numeric_bounds hσ_pos hσ_le
  -- Bound `U * (2 * radius f) < 1.83 < 1.9 ≤ U`, so `2 * radius f < 1`
  have hrf_lt : 2 * radius f < 1 := by
    have h1 : U * (2 * radius f) ≤ U * ((1 / M - ω / U) / (1 - ω)) :=
      mul_le_mul_of_nonneg_left hlen_f hU.le
    have hω_σ : ω = 1 / (1 + σ) := by
      unfold ω σ; field_simp [hV.ne', hden_pos.ne']; ring
    have h1mω_σ : 1 - ω = σ / (1 + σ) := by
      rw [hω_σ]; field_simp [show (1 + σ) ≠ 0 by positivity]; ring
    have hrew : U * ((1 / M - ω / U) / (1 - ω)) = ((1 + σ) * (U / M) - 1) / σ := by
      rw [h1mω_σ, hω_σ]; field_simp [hU.ne', hM.ne', hσ_pos.ne', show (1 + σ) ≠ 0 by positivity]
    have hlt_num : ((1 + σ) * (U / M) - 1) / σ < ((1 + σ) ^ (3 / 2 : ℝ) - 1) / σ := by
      rw [← hsqrt_pow]
      exact div_lt_div_of_pos_right (by nlinarith) hσ_pos
    have hU_len : U * (2 * radius f) < 183 / 100 := by linarith [hnum.1]
    nlinarith
  -- Bound `U * (2 * radius g) < 1.83 < 1.9 ≤ U`, so `2 * radius g < 1`
  have hrg_lt : 2 * radius g < 1 := by
    have h1 : U * (2 * radius g) ≤ U * ((1 / M - (1 - ω) / V) / ω) :=
      mul_le_mul_of_nonneg_left hlen_g hU.le
    have hω_σ : ω = 1 / (1 + σ) := by
      unfold ω σ; field_simp [hV.ne', hden_pos.ne']; ring
    have h1mω_σ : 1 - ω = σ / (1 + σ) := by
      rw [hω_σ]; field_simp [show (1 + σ) ≠ 0 by positivity]; ring
    have hσ32 : σ * (U / V) = σ ^ (3 / 2 : ℝ) := by
      have hsq : Real.sqrt σ = U / V := Real.sqrt_sq (div_nonneg hU.le hV.le)
      rw [← hsq, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hσ_pos.le (by norm_num)]
      norm_num
    have hrew : U * ((1 / M - (1 - ω) / V) / ω) = (1 + σ) * (U / M) - σ ^ (3 / 2 : ℝ) := by
      rw [← hσ32, h1mω_σ, hω_σ]
      field_simp [hU.ne', hV.ne', hM.ne', show (1 + σ) ≠ 0 by positivity]
    have hlt_num : (1 + σ) * (U / M) - σ ^ (3 / 2 : ℝ) < (1 + σ) ^ (3 / 2 : ℝ) - σ ^ (3 / 2 : ℝ) := by
      rw [← hsqrt_pow]; nlinarith
    have hU_len : U * (2 * radius g) < 183 / 100 := by linarith [hnum.2]
    nlinarith
  -- Conclude `f x = 0` and `g x = 0` for `|x| ≥ 1/2`
  have hvanish : ∀ {q : ℝ → ℝ}, IsDensity q → IsSymmDecr q →
      BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x} → 2 * radius q < 1 →
      ∀ x, 1 / 2 ≤ |x| → q x = 0 := by
    intro q hq hq_sd hq_bdd hrad x hx
    by_contra hne
    have hpos : 0 < q x := lt_of_le_of_ne (hq.2.1 x) (Ne.symm hne)
    have hpos_abs : 0 < q |x| := by
      rcases le_or_gt 0 x with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_neg h0, hq_sd.1 x]; exact hpos
    have hle : |x| ≤ radius q := le_csSup hq_bdd ⟨abs_nonneg x, hpos_abs⟩
    linarith
  exact ⟨hvanish hf hf_sd hbdd_f hrf_lt, hvanish hg hg_sd hbdd_g hrg_lt⟩

/-- **Appendix A, Step 5 (two-term majorization bound)**:
For nonnegative summable `a, b : ℕ → ℝ` with `a k ≤ X`, `∑' k, a k ≤ S`, `b k ≤ Y`, `∑' k, b k ≤ R`,
and `0 < p < X` (where `p = S - X`), `0 < q` (where `q = R - Y`), we have
`∑' k, a k * b k ≤ X * Y + p * min q Y`. -/
theorem appendixA_step5_two_term {a b : ℕ → ℝ} {X Y S R : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a) (ha_le : ∀ k, a k ≤ X) (ha_tot : ∑' k, a k ≤ S)
    (hb_nn : ∀ k, 0 ≤ b k) (hb_sum : Summable b) (hb_le : ∀ k, b k ≤ Y) (hb_tot : ∑' k, b k ≤ R)
    (hX : 0 < X) (hY : 0 < Y) (hp0 : 0 < S - X) (hpX : S - X < X) (hq0 : 0 < R - Y) :
    ∑' k, a k * b k ≤ X * Y + (S - X) * min (R - Y) Y := by
  set p := S - X
  set q := R - Y
  let A : ℕ → ℝ := fun i => if i = 0 then X else if i = 1 then p else 0
  set k_floor := Nat.floor (R / Y)
  have hk_ge1 : 1 ≤ k_floor := by
    rw [Nat.one_le_floor_iff, one_le_div hY]; linarith
  have hk_le : (k_floor : ℝ) * Y ≤ R := by
    have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ R) hY.le)
    exact (le_div_iff₀ hY).mp this
  have hrem_lt : R - (k_floor : ℝ) * Y < Y := by
    have := Nat.lt_floor_add_one (R / Y)
    have hmul := (div_lt_iff₀ hY).mp this
    linarith
  let B : ℕ → ℝ := fun i =>
    if i < k_floor then Y else if i = k_floor then R - (k_floor : ℝ) * Y else 0
  have hA_nn : ∀ i, 0 ≤ A i := fun i => by dsimp [A]; split_ifs <;> linarith
  have hA_anti : Antitone A := fun i j hij => by dsimp [A]; split_ifs <;> first | omega | linarith
  have hA_supp : ∀ i ≥ 2, A i = 0 := fun i hi => by dsimp [A]; split_ifs <;> first | omega | rfl
  have hA_maj : ∀ T : Finset ℕ, ∑ i ∈ T, a i ≤ ∑ i ∈ range T.card, A i :=
    twoTerm_majorant_valid ha_nn ha_sum ha_le ha_tot
  have hB_nn : ∀ i, 0 ≤ B i := fun i => by
    dsimp [B]; split_ifs <;> linarith
  have hB_anti : Antitone B := by
    intro i j hij
    dsimp [B]
    split_ifs <;> first | omega | linarith
  have hB_supp : ∀ i ≥ k_floor + 1, B i = 0 := fun i hi => by
    dsimp [B]; rw [if_neg (by omega), if_neg (by omega)]
  have hB_maj : ∀ T : Finset ℕ, ∑ i ∈ T, b i ≤ ∑ i ∈ range T.card, B i := by
    intro T
    by_cases hc : T.card ≤ k_floor
    · have hsum_B : ∑ i ∈ range T.card, B i = (T.card : ℝ) * Y := by
        have h1 : ∀ i ∈ range T.card, B i = Y := fun i hi => by
          dsimp [B]; rw [if_pos (lt_of_lt_of_le (mem_range.mp hi) hc)]
        rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]
      rw [hsum_B]
      calc ∑ i ∈ T, b i ≤ ∑ _i ∈ T, Y := sum_le_sum fun i _ => hb_le i
        _ = (T.card : ℝ) * Y := by rw [sum_const, nsmul_eq_mul]
    · push Not at hc
      have hsum_B : ∑ i ∈ range T.card, B i = R := by
        have hsplit : range T.card = range (k_floor + 1) ∪ (range T.card \ range (k_floor + 1)) := by
          ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
        have hdisj : Disjoint (range (k_floor + 1)) (range T.card \ range (k_floor + 1)) :=
          disjoint_sdiff
        rw [hsplit, sum_union hdisj]
        have hzero : ∑ i ∈ range T.card \ range (k_floor + 1), B i = 0 :=
          sum_eq_zero fun i hi => hB_supp i (by rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; omega)
        rw [hzero, add_zero, sum_range_succ]
        have h1 : ∀ i ∈ range k_floor, B i = Y := fun i hi => by
          dsimp [B]; rw [if_pos (Finset.mem_range.mp hi)]
        rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]
        have h2 : B k_floor = R - (k_floor : ℝ) * Y := by
          dsimp [B]; rw [if_neg (lt_irrefl _), if_pos rfl]
        rw [h2]; ring
      rw [hsum_B]
      exact (hb_sum.sum_le_tsum T (fun i _ => hb_nn i)).trans hb_tot
  have hmaj := lemma6_majorization ha_nn hb_nn ha_sum hb_sum
    hA_nn hB_nn hA_anti hB_anti
    ⟨2, hA_supp⟩ ⟨k_floor + 1, hB_supp⟩ hA_maj hB_maj
  -- Evaluate `∑' i, A i * B i = X * B 0 + p * B 1`
  have htsum_eq : ∑' i, A i * B i = X * B 0 + p * B 1 := by
    rw [tsum_eq_sum (s := range 2) (fun i hi => by
      have hi2 : 2 ≤ i := by rw [Finset.mem_range] at hi; omega
      rw [hA_supp i hi2, zero_mul])]
    rw [sum_range_succ, sum_range_one]
    simp [A]
  have hB0 : B 0 = Y := by dsimp [B]; rw [if_pos (by omega)]
  have hB1 : B 1 = min q Y := by
    by_cases h2 : 1 < k_floor
    · have hge2 : (2 : ℝ) ≤ (k_floor : ℝ) := by exact_mod_cast h2
      have hYq : Y ≤ q := by dsimp [q]; nlinarith
      dsimp [B]; rw [if_pos h2, min_eq_right hYq]
    · have hk1 : k_floor = 1 := by omega
      have hqY : q ≤ Y := by
        rw [hk1] at hrem_lt; simp only [Nat.cast_one, one_mul] at hrem_lt
        dsimp [q]; linarith
      dsimp [B]; rw [if_neg h2, if_pos hk1.symm, hk1, Nat.cast_one, one_mul, min_eq_left hqY]
  rw [htsum_eq, hB0, hB1] at hmaj
  exact hmaj

/-- Helper: validity of a three-term majorant `(a₀, S - a₀ - u, u)` for a nonnegative summable
sequence `a` whose largest entry is `a 0 = a₀`, total sum is `≤ S`, and after deleting `0` and
any `k₀`, the remaining sum is `≥ u`. -/
private lemma threeTerm_majorant_valid {a : ℕ → ℝ} {a₀ S u : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a)
    (ha0_eq : a 0 = a₀) (ha_le : ∀ k, a k ≤ a₀) (ha_tot : ∑' k, a k ≤ S)
    (hu_nn : 0 ≤ u) (hu_le_mid : u ≤ S - a₀ - u) (hmid_le_top : S - a₀ - u ≤ a₀)
    (hdel : ∀ k₀ : ℕ, u ≤ ∑' k, if k = 0 ∨ k = k₀ then 0 else a k) :
    let A : ℕ → ℝ := fun i => if i = 0 then a₀ else if i = 1 then S - a₀ - u else if i = 2 then u else 0
    (∀ i, 0 ≤ A i) ∧ Antitone A ∧ (∀ i ≥ 3, A i = 0) ∧
    (∀ T : Finset ℕ, ∑ i ∈ T, a i ≤ ∑ i ∈ range T.card, A i) := by
  intro A
  have ha₀_nn : 0 ≤ a₀ := ha0_eq ▸ ha_nn 0
  refine ⟨fun i => by dsimp [A]; split_ifs <;> linarith, ?_, fun i hi => by dsimp [A]; split_ifs <;> first | omega | rfl, ?_⟩
  · intro i j hij
    dsimp [A]; split_ifs <;> first | omega | linarith
  · intro T
    rcases hc : T.card with _ | _ | _ | c
    · simp [card_eq_zero.mp hc]
    · obtain ⟨k, rfl⟩ := card_eq_one.mp hc
      simp [A, ha_le k]
    · -- `T.card = 2`: `T = {k₁, k₂}` with `k₁ ≠ k₂`.
      obtain ⟨k₁, k₂, hne, rfl⟩ := card_eq_two.mp hc
      have hsum_A : ∑ i ∈ range 2, A i = S - u := by
        rw [sum_range_succ, sum_range_one]; simp [A]; ring
      rw [show 0 + 1 + 1 = 2 by rfl, hsum_A, sum_pair hne]
      -- `a k₁ + a k₂ ≤ a 0 + a k₂` (or `a 0 + a k₁` if `k₂ = 0`)
      have hpair_le : ∃ k₀ : ℕ, k₀ ≠ 0 ∧ a k₁ + a k₂ ≤ a 0 + a k₀ := by
        by_cases h1 : k₁ = 0
        · exact ⟨k₂, by omega, by rw [h1]⟩
        · exact ⟨k₁, h1, by linarith [ha_le k₂, ha0_eq]⟩
      obtain ⟨k₀, hk₀_ne, hle_pair⟩ := hpair_le
      -- `a 0 + a k₀ + ∑'_{k ≠ 0, k ≠ k₀} a k = ∑' k, a k ≤ S`
      have hsplit : a 0 + a k₀ + (∑' k, if k = 0 ∨ k = k₀ then 0 else a k) = ∑' k, a k := by
        have hpair_sum : (∑' k, if k = 0 ∨ k = k₀ then a k else 0) = a 0 + a k₀ := by
          rw [tsum_eq_sum (s := {0, k₀}) (fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact if_neg (not_or.mpr hk))]
          rw [sum_pair hk₀_ne.symm]
          simp
        have hs1 : Summable (fun k => if k = 0 ∨ k = k₀ then a k else 0) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs; exact ha_nn k; exact le_rfl)
            (fun k => by split_ifs; exact le_rfl; exact ha_nn k) ha_sum
        have hs2 : Summable (fun k => if k = 0 ∨ k = k₀ then 0 else a k) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact ha_nn k)
            (fun k => by split_ifs; exact ha_nn k; exact le_rfl) ha_sum
        rw [← hpair_sum, ← hs1.tsum_add hs2]
        refine tsum_congr fun k => by split_ifs <;> ring
      linarith [hdel k₀]
    · -- `T.card ≥ 3`: `∑_{i < c+3} A i = S`
      have hsum_A : ∑ i ∈ range (c + 3), A i = S := by
        have hsplit : range (c + 3) = range 3 ∪ (range (c + 3) \ range 3) := by
          ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
        rw [hsplit, sum_union disjoint_sdiff]
        have hzero : ∑ i ∈ range (c + 3) \ range 3, A i = 0 :=
          sum_eq_zero fun i hi => by
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; dsimp [A]; split_ifs <;> first | omega | rfl
        rw [hzero, add_zero, sum_range_succ, sum_range_succ, sum_range_one]
        simp [A]; ring
      rw [show c + 1 + 1 + 1 = c + 3 by omega, hsum_A]
      exact (ha_sum.sum_le_tsum T (fun i _ => ha_nn i)).trans ha_tot

/-- Helper: Step 3+4 bound for a single density `F` vanishing outside `(-1/2, 1/2)`. -/
private lemma box_cap_and_deletion {F : ℝ → ℝ} {ζ B_lo B_hi Q_hi c_hi W D : ℝ}
    (hF : IsDensity F) (hF2 : HasFiniteL2 F) (hF_sd : IsSymmDecr F)
    (hFsupp : ∀ x, 1 / 2 ≤ |x| → F x = 0) (hFW : l2Sq F ≤ W)
    (hζ0 : 0 < ζ) (hζpi : ζ < Real.pi)
    (hBlo : 0 < B_lo) (hBlo_le : B_lo ≤ B_unit ζ) (hBhi_ge : B_unit ζ ≤ B_hi)
    (hQhi_ge : Q_unit ζ ≤ Q_hi) (hchi_ge : Real.cos ζ ≤ c_hi) :
    let x_cap := c_hi + (B_hi * W + Q_hi / B_lo) / 2
    cosCoeff 1 F 1 ≤ x_cap ∧
    (0 < D → D ≤ P2_unit ζ ^ 2 →
     D ≤ (Q_unit ζ / B_unit ζ ^ 2 - 1) / 2 - P1_unit ζ ^ 2 - P2_unit ζ ^ 2 →
     ∀ k₀ : ℕ,
       (max 0 (Real.sqrt D - Real.sqrt ((x_cap - cosCoeff 1 F 1) / B_lo))) ^ 2 ≤
         ∑' k : ℕ, if k = 0 ∨ k = k₀ then 0 else cosCoeff 1 F (k + 1) ^ 2) := by
  intro x_cap
  have hB_pos : 0 < B_unit ζ := B_unit_pos hζ0 hζpi
  have hQ_nn : 0 ≤ Q_unit ζ := by rw [← l2Sq_psi_unit hζ0 hζpi]; exact l2Sq_nonneg _
  have hW_nn : 0 ≤ W := (l2Sq_nonneg F).trans hFW
  have hpsi_ge : ∀ x, |x| < 1 / 2 → Real.cos (2 * Real.pi * x) - Real.cos ζ ≤ psi_unit ζ x := by
    intro x hx; unfold psi_unit; rw [if_pos hx.le]; exact le_max_right _ _
  have hcap := appendixA_step3_unit_cap hB_pos (psi_unit_nonneg ζ) (psi_unit_hasFiniteL2 hζ0 hζpi)
    hpsi_ge (l2Sq_psi_unit hζ0 hζpi) hF hF2 hFsupp hFW
  have hQ_div : Q_unit ζ / B_unit ζ ≤ Q_hi / B_lo := by
    calc Q_unit ζ / B_unit ζ ≤ Q_hi / B_unit ζ := div_le_div_of_nonneg_right hQhi_ge hB_pos.le
      _ ≤ Q_hi / B_lo := div_le_div_of_nonneg_left (hQ_nn.trans hQhi_ge) hBlo hBlo_le
  have hx_ge : Real.cos ζ + (B_unit ζ * W + Q_unit ζ / B_unit ζ) / 2 ≤ x_cap := by
    dsimp [x_cap]; nlinarith
  have hF1_le : cosCoeff 1 F 1 ≤ x_cap - (B_unit ζ / 2) * l2Sq (fun x => F x - P_unit ζ x) := by
    change cosCoeff 1 F 1 ≤ x_cap - (B_unit ζ / 2) * l2Sq (fun x => F x - psi_unit ζ x / B_unit ζ)
    linarith
  have hF1_le_x : cosCoeff 1 F 1 ≤ x_cap := by
    have := mul_nonneg (half_pos hB_pos).le (l2Sq_nonneg (fun x => F x - P_unit ζ x))
    linarith
  refine ⟨hF1_le_x, fun hD hD1 hD2 k₀ => ?_⟩
  -- Apply Parseval to `h = F - P_unit ζ` and `appendixA_step4_deletion_bound`!
  have hP := P_unit_isDensity hζ0 hζpi
  have hP2 := P_unit_hasFiniteL2 hζ0 hζpi
  let h : ℝ → ℝ := fun x => F x - P_unit ζ x
  have hh1 : Integrable h volume := hF.2.2.1.sub hP.2.2.1
  have hh2 : HasFiniteL2 h := hasFiniteL2_fun_sub hF2 hP2
  have hhe : IsEvenFn h := fun x => by dsimp [h]; rw [hF_sd.1 x, P_unit_even ζ x]
  have hmean : ∫ x, h x = 0 := by
    dsimp [h]; rw [integral_sub hF.2.2.1 hP.2.2.1, hF.2.2.2, hP.2.2.2, sub_self]
  have hhsupp : ∀ x, 1 / 2 ≤ |x| → h x = 0 := fun x hx => by
    dsimp [h]; rw [hFsupp x hx, P_unit_supp hζ0 hζpi hx, sub_self]
  obtain ⟨hh_sum, hh_pars⟩ := parseval_even_zero_mean_unit hh1 hh2 hhe hmean hhsupp
  have hcos_sub : ∀ k, cosCoeff 1 h (k + 1) = cosCoeff 1 F (k + 1) - cosCoeff 1 (P_unit ζ) (k + 1) := by
    intro k; unfold cosCoeff h
    have hiF : Integrable (fun x => F x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / 1)) volume :=
      hF.2.2.1.norm.mono' (hF.1.mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have hiP : Integrable (fun x => P_unit ζ x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / 1)) volume :=
      hP.2.2.1.norm.mono' (hP.1.mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have heq : (fun x => (F x - P_unit ζ x) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / 1)) =
        fun x => F x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / 1) -
                 P_unit ζ x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / 1) := by
      ext x; ring
    rw [heq, integral_sub hiF hiP]
  have hdiff_sum : Summable (fun k : ℕ => (cosCoeff 1 F (k + 1) - cosCoeff 1 (P_unit ζ) (k + 1)) ^ 2) := by
    simpa only [hcos_sub] using hh_sum
  have hdiff_le : ∑' k : ℕ, (cosCoeff 1 F (k + 1) - cosCoeff 1 (P_unit ζ) (k + 1)) ^ 2 ≤
      (x_cap - cosCoeff 1 F 1) / B_lo := by
    have heq : ∑' k : ℕ, (cosCoeff 1 F (k + 1) - cosCoeff 1 (P_unit ζ) (k + 1)) ^ 2 = l2Sq h / 2 := by
      simpa only [hcos_sub] using hh_pars
    rw [heq]
    have h1 : B_unit ζ * (l2Sq h / 2) ≤ x_cap - cosCoeff 1 F 1 := by
      change B_unit ζ * (l2Sq (fun x => F x - P_unit ζ x) / 2) ≤ x_cap - cosCoeff 1 F 1
      linarith
    have h2 : l2Sq h / 2 ≤ (x_cap - cosCoeff 1 F 1) / B_unit ζ :=
      (le_div_iff₀' hB_pos).mpr h1
    exact h2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hF1_le_x) hBlo hBlo_le)
  have hF_sum := (lemma5_a_parseval one_pos hF hF2 hF_sd.1 (by simpa using hFsupp)).1
  obtain ⟨hP_sum, hP_pars⟩ := lemma5_a_parseval one_pos hP hP2 (P_unit_even ζ)
    (fun x hx => P_unit_supp hζ0 hζpi (by linarith))
  rw [one_mul, l2Sq_P_unit hζ0 hζpi] at hP_pars
  -- Show `D ≤ ∑' k, if k = 0 ∨ k = k₀ then 0 else cosCoeff 1 (P_unit ζ) (k + 1) ^ 2`
  have hD_le : D ≤ ∑' k : ℕ, if k = 0 ∨ k = k₀ then 0 else cosCoeff 1 (P_unit ζ) (k + 1) ^ 2 := by
    by_cases hk1 : k₀ = 1
    · -- Deleting `k = 0` (`P_1`) and `k = 1` (`P_2`) leaves `tail - P_1^2 - P_2^2 ≥ D`
      have hsplit : cosCoeff 1 (P_unit ζ) 1 ^ 2 + cosCoeff 1 (P_unit ζ) 2 ^ 2 +
          (∑' k : ℕ, if k = 0 ∨ k = 1 then 0 else cosCoeff 1 (P_unit ζ) (k + 1) ^ 2) =
          ∑' k : ℕ, cosCoeff 1 (P_unit ζ) (k + 1) ^ 2 := by
        have hs1 : Summable (fun k : ℕ => if k = 0 ∨ k = 1 then cosCoeff 1 (P_unit ζ) (k + 1) ^ 2 else 0) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs; exact sq_nonneg _; exact le_rfl)
            (fun k => by split_ifs; exact le_rfl; exact sq_nonneg _) hP_sum
        have hs2 : Summable (fun k : ℕ => if k = 0 ∨ k = 1 then 0 else cosCoeff 1 (P_unit ζ) (k + 1) ^ 2) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact sq_nonneg _)
            (fun k => by split_ifs; exact sq_nonneg _; exact le_rfl) hP_sum
        have h01 : (∑' k : ℕ, if k = 0 ∨ k = 1 then cosCoeff 1 (P_unit ζ) (k + 1) ^ 2 else 0) =
            cosCoeff 1 (P_unit ζ) 1 ^ 2 + cosCoeff 1 (P_unit ζ) 2 ^ 2 := by
          rw [tsum_eq_sum (s := {0, 1}) (fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact if_neg (not_or.mpr hk))]
          rw [sum_pair (by norm_num)]; simp
        rw [← h01, ← hs1.tsum_add hs2]
        refine tsum_congr fun k => by split_ifs <;> ring
      rw [cosCoeff_P_unit_one hζ0 hζpi, cosCoeff_P_unit_two hζ0 hζpi, hP_pars] at hsplit
      rw [hk1]
      linarith
    · -- Otherwise `k = 1` (`P_2`) survives, so the remaining sum is `≥ P_2^2 ≥ D`!
      have hs2 : Summable (fun k : ℕ => if k = 0 ∨ k = k₀ then 0 else cosCoeff 1 (P_unit ζ) (k + 1) ^ 2) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact sq_nonneg _)
          (fun k => by split_ifs; exact sq_nonneg _; exact le_rfl) hP_sum
      have hterm1 : cosCoeff 1 (P_unit ζ) 2 ^ 2 ≤
          ∑' k : ℕ, if k = 0 ∨ k = k₀ then 0 else cosCoeff 1 (P_unit ζ) (k + 1) ^ 2 := by
        have hle := hs2.le_tsum 1 (fun k _ => by split_ifs; exact le_rfl; exact sq_nonneg _)
        simpa [Ne.symm hk1] using hle
      rw [cosCoeff_P_unit_two hζ0 hζpi] at hterm1
      exact hD1.trans hterm1
  exact appendixA_step4_deletion_bound hD (sub_nonneg.mpr hF1_le_x) hBlo
    hF_sum hP_sum hdiff_sum hD_le hdiff_le

set_option maxHeartbeats 600000 in
/-- **Appendix A, Steps 2–7**: Every valid box excludes every symmetric decreasing minimizing
pair `(f, g)` with `t = V / U ∈ [b.l, b.r]` and `Phi f g < 1`. -/
theorem appendixA_box_excludes {b : ImbalanceBox} (hb : b.Valid)
    {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecr f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecr g)
    (hmin : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi f g ≤ Phi f' g')
    (hPhi_lt1 : Phi f g < 1)
    (ht_lo : b.l ≤ l2Sq g / l2Sq f) (ht_hi : l2Sq g / l2Sq f ≤ b.r) :
    C0_imb < Phi f g := by
  obtain ⟨hl_ge, hlr, hr_le, hU_ge,
    hζf0, hζfpi, hBlof, hBlof_le, hBhif_ge, hQhif_ge, hchif_ge,
    hζg0, hζgpi, hBlog, hBlog_le, hBhig_ge, hQhig_ge, hchig_ge,
    hp0, hpX, hq0, hstep6_cond, htest⟩ := hb
  have hU_pos : 0 < l2Sq f := l2Sq_pos_of_isDensity hf hf2
  have hbU_pos : 0 < b.U := by linarith
  -- Rescale `(f, g)` by `s = b.U / l2Sq f > 0` so `l2Sq f' = b.U`
  set s := b.U / l2Sq f
  have hs_pos : 0 < s := div_pos hbU_pos hU_pos
  set f' := dilate s f
  set g' := dilate s g
  have hf'_dens : IsDensity f' := isDensity_dilate hs_pos hf
  have hf'_l2 : HasFiniteL2 f' := hasFiniteL2_dilate hs_pos hf2
  have hf'_sd : IsSymmDecr f' :=
    ⟨fun x => by unfold f' dilate; rw [mul_neg, hf_sd.1],
     fun x hx y hy hxy => mul_le_mul_of_nonneg_left
       (hf_sd.2 (Set.mem_Ici.mpr (mul_nonneg hs_pos.le (Set.mem_Ici.mp hx)))
                (Set.mem_Ici.mpr (mul_nonneg hs_pos.le (Set.mem_Ici.mp hy)))
                (mul_le_mul_of_nonneg_left hxy hs_pos.le)) hs_pos.le⟩
  have hg'_dens : IsDensity g' := isDensity_dilate hs_pos hg
  have hg'_l2 : HasFiniteL2 g' := hasFiniteL2_dilate hs_pos hg2
  have hg'_sd : IsSymmDecr g' :=
    ⟨fun x => by unfold g' dilate; rw [mul_neg, hg_sd.1],
     fun x hx y hy hxy => mul_le_mul_of_nonneg_left
       (hg_sd.2 (Set.mem_Ici.mpr (mul_nonneg hs_pos.le (Set.mem_Ici.mp hx)))
                (Set.mem_Ici.mpr (mul_nonneg hs_pos.le (Set.mem_Ici.mp hy)))
                (mul_le_mul_of_nonneg_left hxy hs_pos.le)) hs_pos.le⟩
  have hf'_sq : l2Sq f' = b.U := by
    unfold f'; rw [l2Sq_dilate hs_pos]; dsimp [s]; exact div_mul_cancel₀ _ hU_pos.ne'
  have hrat_eq : l2Sq g' / l2Sq f' = l2Sq g / l2Sq f := by
    unfold f' g'; rw [l2Sq_dilate hs_pos, l2Sq_dilate hs_pos, mul_div_mul_left _ _ hs_pos.ne']
  have hg'_sq_le : l2Sq g' ≤ b.U * b.r := by
    have : l2Sq g' / b.U ≤ b.r := by rwa [← hf'_sq, hrat_eq]
    exact ((div_le_iff₀ hbU_pos).mp this).trans_eq (mul_comm b.r b.U)
  have hPhi_eq : Phi f' g' = Phi f g := Phi_dilate hs_pos f g
  have hmin' : ∀ p q, IsDensity p → HasFiniteL2 p → IsDensity q → HasFiniteL2 q →
      Phi f' g' ≤ Phi p q := fun p q hp hp2 hq hq2 => by rw [hPhi_eq]; exact hmin p q hp hp2 hq hq2
  -- Step 2: supports fit in `(-1/2, 1/2)`
  have hf'g'_le : l2Sq f' ≤ l2Sq g' := by
    have h1 : (1 : ℝ) ≤ l2Sq g' / l2Sq f' := by rw [hrat_eq]; linarith
    exact (one_le_div (by rw [hf'_sq]; exact hbU_pos)).mp h1
  obtain ⟨hf'_supp, hg'_supp⟩ := appendixA_step2_supports hf'_dens hf'_l2 hf'_sd
    hg'_dens hg'_l2 hg'_sd hmin' (by rwa [hPhi_eq]) (by rw [hf'_sq]; exact hU_ge) hf'g'_le
  -- Fourier Parseval & convolution bound (Lemma 5)
  obtain ⟨hfa_sum, hfa_pars⟩ := lemma5_a_parseval one_pos hf'_dens hf'_l2 hf'_sd.1 (by simpa using hf'_supp)
  obtain ⟨hga_sum, hga_pars⟩ := lemma5_a_parseval one_pos hg'_dens hg'_l2 hg'_sd.1 (by simpa using hg'_supp)
  have hconv_le := lemma5_c_conv_parseval one_pos hf'_dens hf'_l2 hf'_sd.offZero (by simpa using hf'_supp)
    hg'_dens hg'_l2 hg'_sd.offZero (by simpa using hg'_supp)
  rw [one_mul, hf'_sq] at hfa_pars
  rw [one_mul] at hga_pars hconv_le
  -- Step 3 & 4 caps for `f'` and `g'`
  obtain ⟨hf1_le0, hf_del⟩ := box_cap_and_deletion (D := b.D_f) hf'_dens hf'_l2 hf'_sd hf'_supp hf'_sq.le
    hζf0 hζfpi hBlof hBlof_le hBhif_ge hQhif_ge hchif_ge
  obtain ⟨hg1_le0, hg_del⟩ := box_cap_and_deletion (D := b.D_g) hg'_dens hg'_l2 hg'_sd hg'_supp hg'_sq_le
    hζg0 hζgpi hBlog hBlog_le hBhig_ge hQhig_ge hchig_ge
  have hf1_le : cosCoeff 1 f' 1 ≤ b.x := hf1_le0
  have hg1_le : cosCoeff 1 g' 1 ≤ b.y := hg1_le0
  have hfa_tot : ∑' k : ℕ, cosCoeff 1 f' (k + 1) ^ 2 ≤ b.S := hfa_pars.le
  have hf1_nn : 0 ≤ cosCoeff 1 f' 1 :=
    (abs_nonneg _).trans (lemma5_b_bound one_pos hf'_dens hf'_sd.offZero (by simpa using hf'_supp) le_rfl)
  have hg1_nn : 0 ≤ cosCoeff 1 g' 1 :=
    (abs_nonneg _).trans (lemma5_b_bound one_pos hg'_dens hg'_sd.offZero (by simpa using hg'_supp) le_rfl)
  have hfk_le_f1 : ∀ k, cosCoeff 1 f' (k + 1) ^ 2 ≤ cosCoeff 1 f' 1 ^ 2 := fun k => by
    have h := lemma5_b_bound one_pos hf'_dens hf'_sd.offZero (by simpa using hf'_supp) (Nat.succ_pos k)
    rw [← sq_abs (cosCoeff 1 f' (k + 1))]; nlinarith [abs_nonneg (cosCoeff 1 f' (k + 1))]
  have hgk_le_g1 : ∀ k, cosCoeff 1 g' (k + 1) ^ 2 ≤ cosCoeff 1 g' 1 ^ 2 := fun k => by
    have h := lemma5_b_bound one_pos hg'_dens hg'_sd.offZero (by simpa using hg'_supp) (Nat.succ_pos k)
    rw [← sq_abs (cosCoeff 1 g' (k + 1))]; nlinarith [abs_nonneg (cosCoeff 1 g' (k + 1))]
  have hX_pos : 0 < b.X := lt_trans hp0 hpX
  have hY_pos : 0 < b.Y := by
    -- `b.y ≥ hg1_nn ≥ 0`, actually if `b.y = 0` then `b.Y = 0`? Wait: `cosCoeff 1 g' 1` could be 0,
    -- wait: `b.q = b.R - b.Y > 0`; what if `b.y = 0`? Check: `b.x > 0` from `hX_pos` and `hf1_nn ≤ b.x`,
    -- and for `b.y`, `b.B_lo_g > 0`, `b.Q_hi_g ≥ Q_unit > 0`... wait: `b.y ≥ g_1 ≥ 0`, could `b.y = 0`?
    -- No! `g_1 > 0` or `b.y = c_hi_g + (B_hi_g * (U * r) + Q_hi_g / B_lo_g) / 2 ≥ cos ζ + B*U*r/2 + Q/(2B) > cos ζ + ...`
    -- Even simpler: `g_1 = cosCoeff 1 g' 1 ≥ 0` and `∑' k, g_{k+1}^2 = (l2Sq g' - 1)/2 ≥ (1.9 - 1)/2 = 0.45 > 0`,
    -- so NOT all `g_{k+1}` are 0, hence `g_1 > 0`!
    have hg_sum_pos : 0 < ∑' k : ℕ, cosCoeff 1 g' (k + 1) ^ 2 := by
      rw [hga_pars]; linarith [hf'g'_le, hf'_sq]
    have hg1_pos : 0 < cosCoeff 1 g' 1 := by
      by_contra hle; push Not at hle
      have h0 : cosCoeff 1 g' 1 = 0 := le_antisymm hle hg1_nn
      have hall0 : ∀ k, cosCoeff 1 g' (k + 1) ^ 2 = 0 := fun k =>
        le_antisymm (by have := hgk_le_g1 k; rw [h0, zero_pow (by norm_num)] at this; exact this) (sq_nonneg _)
      simp [hall0] at hg_sum_pos
    have hy_pos : 0 < b.y := lt_of_lt_of_le hg1_pos hg1_le
    exact sq_pos_of_pos hy_pos
  have hga_tot : ∑' k : ℕ, cosCoeff 1 g' (k + 1) ^ 2 ≤ b.R := by
    rw [hga_pars]; unfold ImbalanceBox.R; linarith
  -- Bound `∑' k, f_{k+1}² g_{k+1}² ≤ b.H`
  have hsum_le_H : ∑' k : ℕ, cosCoeff 1 f' (k + 1) ^ 2 * cosCoeff 1 g' (k + 1) ^ 2 ≤ b.H := by
    by_cases huse : b.useStep6 = true
    · -- Step 6: three-term refinement
      unfold ImbalanceBox.H; rw [if_pos huse]
      obtain ⟨hDf0, hDf1, hDf2, hDg0, hDg1, hDg2, hx_gt, hy_gt, h2Df, h2Dg, ha_pos, hd_pos⟩ :=
        hstep6_cond huse
      set τ : ℝ := 3 / 1000
      have hτ0 : (0 : ℝ) < τ := by dsimp [τ]; norm_num
      set θ := b.x - cosCoeff 1 f' 1
      set θ' := b.y - cosCoeff 1 g' 1
      have hθ_nn : 0 ≤ θ := sub_nonneg.mpr hf1_le
      have hθ'_nn : 0 ≤ θ' := sub_nonneg.mpr hg1_le
      have h2ym_pos : 0 < 2 * (b.y - τ) ^ 2 - b.R :=
        pos_of_mul_pos_right ha_pos (show 0 ≤ 2 * b.x - τ by linarith only [hx_gt, hτ0])
      have h2xm_pos : 0 < 2 * (b.x - τ) ^ 2 - b.S :=
        pos_of_mul_pos_right hd_pos (show 0 ≤ 2 * b.y - τ by linarith only [hy_gt, hτ0])
      have hq_lt_Y : b.q < b.Y := by
        unfold ImbalanceBox.q ImbalanceBox.Y
        nlinarith only [h2ym_pos, hy_gt, hτ0]
      have hHtwo_eq : b.H_two = b.X * b.Y + b.p * b.q := by
        unfold ImbalanceBox.H_two; rw [min_eq_left hq_lt_Y.le]
      -- Lowered caps `x' = x - min τ θ`, `y' = y - min τ θ'`
      set δ := min τ θ
      set δ' := min τ θ'
      set x' := b.x - δ
      set y' := b.y - δ'
      have hδ_nn : 0 ≤ δ := le_min hτ0.le hθ_nn
      have hδ'_nn : 0 ≤ δ' := le_min hτ0.le hθ'_nn
      have hδ_le_τ : δ ≤ τ := min_le_left _ _
      have hδ'_le_τ : δ' ≤ τ := min_le_left _ _
      have hf1_le_x' : cosCoeff 1 f' 1 ≤ x' := by dsimp [x', δ]; linarith only [min_le_right τ θ]
      have hg1_le_y' : cosCoeff 1 g' 1 ≤ y' := by dsimp [y', δ']; linarith only [min_le_right τ θ']
      have hx'_ge : b.x - τ ≤ x' := by dsimp [x']; linarith only [hδ_le_τ]
      have hy'_ge : b.y - τ ≤ y' := by dsimp [y']; linarith only [hδ'_le_τ]
      have hx'_pos : 0 < x' := by linarith only [hx'_ge, hx_gt, hτ0]
      have hy'_pos : 0 < y' := by linarith only [hy'_ge, hy_gt, hτ0]
      -- Exact algebraic drop: `H2(x, y) - H2(x', y') ≥ a * δ + d * δ'`
      have hdrop : b.a * δ + b.d * δ' ≤
          (b.X * b.Y + b.p * b.q) - (x' ^ 2 * y' ^ 2 + (b.S - x' ^ 2) * (b.R - y' ^ 2)) := by
        have halg : (b.X * b.Y + b.p * b.q) - (x' ^ 2 * y' ^ 2 + (b.S - x' ^ 2) * (b.R - y' ^ 2)) =
            (b.x + x') * δ * (2 * b.y ^ 2 - b.R) + (b.y + y') * δ' * (2 * x' ^ 2 - b.S) := by
          have hX : b.X = b.x ^ 2 := rfl
          have hY : b.Y = b.y ^ 2 := rfl
          have hp : b.p = b.S - b.x ^ 2 := rfl
          have hq : b.q = b.R - b.y ^ 2 := rfl
          rw [hX, hY, hp, hq]
          simp only [x', y']; ring
        rw [halg]
        have h1 : 2 * b.x - τ ≤ b.x + x' := by linarith only [hx'_ge]
        have h2 : 2 * (b.y - τ) ^ 2 - b.R ≤ 2 * b.y ^ 2 - b.R := by nlinarith only [hy_gt, hτ0]
        have h3 : 2 * b.y - τ ≤ b.y + y' := by linarith only [hy'_ge]
        have h4 : 2 * (b.x - τ) ^ 2 - b.S ≤ 2 * x' ^ 2 - b.S := by nlinarith only [hx'_ge, hx_gt, hτ0]
        have ht1 : b.a * δ ≤ (b.x + x') * δ * (2 * b.y ^ 2 - b.R) := by
          have ha_eq : b.a = (2 * b.x - τ) * (2 * (b.y - τ) ^ 2 - b.R) := rfl
          rw [ha_eq]
          have hmul : (2 * b.x - τ) * (2 * (b.y - τ) ^ 2 - b.R) ≤ (b.x + x') * (2 * b.y ^ 2 - b.R) :=
            mul_le_mul h1 h2 h2ym_pos.le (by linarith only [hx_gt, hx'_pos, hτ0])
          nlinarith only [hmul, hδ_nn]
        have ht2 : b.d * δ' ≤ (b.y + y') * δ' * (2 * x' ^ 2 - b.S) := by
          have hd_eq : b.d = (2 * b.y - τ) * (2 * (b.x - τ) ^ 2 - b.S) := rfl
          rw [hd_eq]
          have hmul : (2 * b.y - τ) * (2 * (b.x - τ) ^ 2 - b.S) ≤ (b.y + y') * (2 * x' ^ 2 - b.S) :=
            mul_le_mul h3 h4 h2xm_pos.le (by linarith only [hy_gt, hy'_pos, hτ0])
          nlinarith only [hmul, hδ'_nn]
        linarith only [ht1, ht2]
      by_cases hbig : τ ≤ θ ∨ τ ≤ θ'
      · -- Case 1: large gap, two-term bound at `(x', y')` already saves `≥ min(τ a, τ d) ≥ Δ`
        have hx'_le_x : x' ≤ b.x := by dsimp [x']; linarith only [hδ_nn]
        have hy'_le_y : y' ≤ b.y := by dsimp [y']; linarith only [hδ'_nn]
        have htwo' := appendixA_step5_two_term
          (fun _ => sq_nonneg _) hfa_sum
          (fun k => (hfk_le_f1 k).trans (by nlinarith only [hf1_le_x', hf1_nn])) hfa_tot
          (fun _ => sq_nonneg _) hga_sum
          (fun k => (hgk_le_g1 k).trans (by nlinarith only [hg1_le_y', hg1_nn])) hga_tot
          (sq_pos_of_pos hx'_pos) (sq_pos_of_pos hy'_pos)
          (by unfold ImbalanceBox.p ImbalanceBox.X at hp0; nlinarith only [hp0, hx'_le_x, hx'_pos])
          (by nlinarith only [h2xm_pos, hx'_ge, hx_gt, hτ0])
          (by unfold ImbalanceBox.q ImbalanceBox.Y at hq0; nlinarith only [hq0, hy'_le_y, hy'_pos])
        have hmin_eq : min (b.R - y' ^ 2) (y' ^ 2) = b.R - y' ^ 2 :=
          min_eq_left (by nlinarith only [h2ym_pos, hy'_ge, hy_gt, hτ0])
        rw [hmin_eq] at htwo'
        have hsave_ge : b.Δ ≤ b.a * δ + b.d * δ' := by
          rcases hbig with h1 | h2
          · have hδ_eq : δ = τ := min_eq_left h1
            have hΔ_le : b.Δ ≤ τ * b.a := min_le_left _ _
            rw [hδ_eq]; nlinarith only [hΔ_le, hd_pos, hδ'_nn]
          · have hδ'_eq : δ' = τ := min_eq_left h2
            have hΔ_le : b.Δ ≤ τ * b.d := (min_le_right _ _).trans (min_le_left _ _)
            rw [hδ'_eq]; nlinarith only [hΔ_le, ha_pos, hδ_nn]
        rw [hHtwo_eq]; linarith only [htwo', hdrop, hsave_ge]
      · -- Case 2: `θ < τ ∧ θ' < τ`, so `x' = f_1` and `y' = g_1`; apply three-term majorants!
        push Not at hbig
        have hδ_eq : δ = θ := min_eq_right hbig.1.le
        have hδ'_eq : δ' = θ' := min_eq_right hbig.2.le
        have hx'_eq : x' = cosCoeff 1 f' 1 := by dsimp [x']; rw [hδ_eq]; dsimp [θ]; ring
        have hy'_eq : y' = cosCoeff 1 g' 1 := by dsimp [y']; rw [hδ'_eq]; dsimp [θ']; ring
        set u := (max 0 (Real.sqrt b.D_f - Real.sqrt (θ / b.B_lo_f))) ^ 2
        set v := (max 0 (Real.sqrt b.D_g - Real.sqrt (θ' / b.B_lo_g))) ^ 2
        have hu_nn : 0 ≤ u := sq_nonneg _
        have hv_nn : 0 ≤ v := sq_nonneg _
        have hu_le_Df : u ≤ b.D_f := by
          dsimp [u]
          have h1 : max 0 (Real.sqrt b.D_f - Real.sqrt (θ / b.B_lo_f)) ≤ Real.sqrt b.D_f :=
            max_le (Real.sqrt_nonneg _) (by linarith only [Real.sqrt_nonneg (θ / b.B_lo_f)])
          calc (max 0 (Real.sqrt b.D_f - Real.sqrt (θ / b.B_lo_f))) ^ 2
              ≤ Real.sqrt b.D_f ^ 2 := by nlinarith only [h1, le_max_left (0 : ℝ) (Real.sqrt b.D_f - Real.sqrt (θ / b.B_lo_f))]
            _ = b.D_f := Real.sq_sqrt hDf0.le
        have hv_le_Dg : v ≤ b.D_g := by
          dsimp [v]
          have h1 : max 0 (Real.sqrt b.D_g - Real.sqrt (θ' / b.B_lo_g)) ≤ Real.sqrt b.D_g :=
            max_le (Real.sqrt_nonneg _) (by linarith only [Real.sqrt_nonneg (θ' / b.B_lo_g)])
          calc (max 0 (Real.sqrt b.D_g - Real.sqrt (θ' / b.B_lo_g))) ^ 2
              ≤ Real.sqrt b.D_g ^ 2 := by nlinarith only [h1, le_max_left (0 : ℝ) (Real.sqrt b.D_g - Real.sqrt (θ' / b.B_lo_g))]
            _ = b.D_g := Real.sq_sqrt hDg0.le
        have hA3 := threeTerm_majorant_valid (fun _ => sq_nonneg _) hfa_sum
          rfl hfk_le_f1 hfa_tot hu_nn
          (by unfold ImbalanceBox.p ImbalanceBox.X at h2Df; nlinarith only [h2Df, hu_le_Df, hf1_le, hf1_nn])
          (by rw [← hx'_eq]; nlinarith only [h2xm_pos, hx'_ge, hx_gt, hτ0, hu_nn])
          (hf_del hDf0 hDf1 hDf2)
        have hB3 := threeTerm_majorant_valid (fun _ => sq_nonneg _) hga_sum
          rfl hgk_le_g1 hga_tot hv_nn
          (by unfold ImbalanceBox.q ImbalanceBox.Y at h2Dg; nlinarith only [h2Dg, hv_le_Dg, hg1_le, hg1_nn])
          (by rw [← hy'_eq]; nlinarith only [h2ym_pos, hy'_ge, hy_gt, hτ0, hv_nn])
          (hg_del hDg0 hDg1 hDg2)
        have hmaj3 := lemma6_majorization (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
          hfa_sum hga_sum hA3.1 hB3.1 hA3.2.1 hB3.2.1
          ⟨3, hA3.2.2.1⟩ ⟨3, hB3.2.2.1⟩ hA3.2.2.2 hB3.2.2.2
        have htsum3 : (∑' i : ℕ,
            (if i = 0 then cosCoeff 1 f' 1 ^ 2 else if i = 1 then b.S - cosCoeff 1 f' 1 ^ 2 - u else if i = 2 then u else 0) *
            (if i = 0 then cosCoeff 1 g' 1 ^ 2 else if i = 1 then b.R - cosCoeff 1 g' 1 ^ 2 - v else if i = 2 then v else 0)) =
            x' ^ 2 * y' ^ 2 + (b.S - x' ^ 2) * (b.R - y' ^ 2) -
            ((b.R - y' ^ 2) * u + (b.S - x' ^ 2) * v - 2 * u * v) := by
          rw [tsum_eq_sum (s := range 3) (fun i hi => by
            have hi3 : 3 ≤ i := by rw [Finset.mem_range] at hi; omega
            have h0 : (if i = 0 then cosCoeff 1 f' 1 ^ 2 else if i = 1 then b.S - cosCoeff 1 f' 1 ^ 2 - u else if i = 2 then u else 0) = 0 := by
              split_ifs <;> first | omega | rfl
            rw [h0, zero_mul])]
          rw [sum_range_succ, sum_range_succ, sum_range_one]
          simp only [hx'_eq, hy'_eq]; norm_num; ring
        rw [htsum3] at hmaj3
        -- Lower bound the extra saving by `m * u + n * v`
        have hextra : b.m * u + b.n * v ≤ (b.R - y' ^ 2) * u + (b.S - x' ^ 2) * v - 2 * u * v := by
          have hm_le : b.m ≤ b.R - y' ^ 2 - v := by
            unfold ImbalanceBox.m ImbalanceBox.q ImbalanceBox.Y
            nlinarith only [hy'_eq, hg1_le, hg1_nn, hv_le_Dg]
          have hn_le : b.n ≤ b.S - x' ^ 2 - u := by
            unfold ImbalanceBox.n ImbalanceBox.p ImbalanceBox.X
            nlinarith only [hx'_eq, hf1_le, hf1_nn, hu_le_Df]
          nlinarith only [hm_le, hn_le, hu_nn, hv_nn]
        have hcs_f := appendixA_step6_complete_square (m := b.m) ha_pos (by unfold ImbalanceBox.m; linarith only [h2Dg, hDg0]) hDf0 hBlof hθ_nn
        have hcs_g := appendixA_step6_complete_square (m := b.n) hd_pos (by unfold ImbalanceBox.n; linarith only [h2Df, hDf0]) hDg0 hBlog hθ'_nn
        have hΔ_le : b.Δ ≤
            b.D_f * b.m * b.a * b.B_lo_f / (b.a * b.B_lo_f + b.m) +
            b.D_g * b.n * b.d * b.B_lo_g / (b.d * b.B_lo_g + b.n) :=
          (min_le_right _ _).trans (min_le_right _ _)
        rw [hδ_eq, hδ'_eq] at hdrop
        rw [hHtwo_eq]; linarith only [hmaj3, hextra, hcs_f, hcs_g, hdrop, hΔ_le]
    · -- Step 5: two-term majorization bound
      have hfalse : b.useStep6 = false := Bool.eq_false_iff.mpr huse
      unfold ImbalanceBox.H; rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact appendixA_step5_two_term
        (fun _ => sq_nonneg _) hfa_sum
        (fun k => (hfk_le_f1 k).trans (by unfold ImbalanceBox.X; nlinarith only [hf1_le, hf1_nn])) hfa_tot
        (fun _ => sq_nonneg _) hga_sum
        (fun k => (hgk_le_g1 k).trans (by unfold ImbalanceBox.Y; nlinarith only [hg1_le, hg1_nn])) hga_tot
        hX_pos hY_pos hp0 hpX hq0
  -- Step 7: apply `appendixA_step7_box_exclusion` to `(f', g')`
  have hM_le : l2Sq (conv f' g') ≤ 1 + 2 * b.H := by linarith
  have hres := appendixA_step7_box_exclusion (l := b.l) hf'_dens hf'_l2 hg'_dens hg'_l2
    (by linarith only [hl_ge]) (by rwa [hrat_eq]) hM_le (by rwa [hf'_sq])
  rwa [hPhi_eq] at hres

/-- **Main Bridge for Handover Item 1**:
The purely finite numeric box certificate `ImbalanceBoxCertificate` implies `ImbalanceBoxCover`
via Appendix A Steps 2–7. -/
theorem imbalanceBoxCover_of_certificate (cert_box : ImbalanceBoxCertificate) :
    ImbalanceBoxCover := by
  refine ⟨fun {f g} hf hf2 hf_sd hg hg2 hg_sd hmin ht_lo ht_hi => ?_⟩
  by_cases hPhi1 : Phi f g < 1
  · obtain ⟨bs, hbs_valid, hbs_cov⟩ := cert_box.cover
    obtain ⟨b, hb_mem, hbl, hbr⟩ := hbs_cov (l2Sq g / l2Sq f) ⟨ht_lo, ht_hi⟩
    exact appendixA_box_excludes (hbs_valid b hb_mem) hf hf2 hf_sd hg hg2 hg_sd hmin hPhi1 hbl hbr
  · push Not at hPhi1
    unfold C0_imb; linarith

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
