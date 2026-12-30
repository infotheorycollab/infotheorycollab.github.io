import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Defs
import InfoTheory.External.ProbabilityApproximation.FiniteProduct

/-!
# The transition count is binomial, and quantiles of the information density
-/

open scoped BigOperators Real
open Finset InfoTheory.Known.MarkovSource MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-! ### Gaussian tail -/

lemma pdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := sq_nonneg (x - 0)
    simp only [NNReal.coe_one, mul_one]
    linarith
  have h2 : (Real.sqrt (2 * π * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    simp only [NNReal.coe_one, mul_one]
    linarith [Real.two_le_pi]
  exact mul_le_one₀ h2 (Real.exp_pos _).le h1

lemma pdf_ge {R x : ℝ} (hx : |x| ≤ R) : gaussianPDFReal 0 1 R ≤ gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal, gaussianPDFReal]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  simp only [NNReal.coe_one, mul_one, sub_zero]
  linarith

lemma Q_sub {a b : ℝ} (hab : a ≤ b) : Q a - Q b = ∫ x in a..b, gaussianPDFReal 0 1 x := by
  have h1 : (gaussianReal 0 1).real (Set.Ioi a) =
      (gaussianReal 0 1).real (Set.Ioc a b) + (gaussianReal 0 1).real (Set.Ioi b) := by
    have hd : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
      Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'
    have h := measureReal_union (μ := gaussianReal 0 1) hd measurableSet_Ioi
    rwa [Set.Ioc_union_Ioi_eq_Ioi hab] at h
  rw [Q, Q, h1, add_sub_cancel_right, intervalIntegral.integral_of_le hab, measureReal_def,
    gaussianReal_apply_eq_integral _ (by norm_num), ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x

lemma pdf_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (gaussianPDFReal 0 1) volume a b :=
  (integrable_gaussianPDFReal 0 1).intervalIntegrable

lemma Q_sub_le {a b : ℝ} (hab : a ≤ b) : Q a - Q b ≤ b - a := by
  rw [Q_sub hab]
  calc ∫ x in a..b, gaussianPDFReal 0 1 x ≤ ∫ _x in a..b, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hab (pdf_intervalIntegrable a b) (by simp)
          fun x _ => pdf_le_one x
    _ = b - a := by simp

lemma Q_sub_ge {a b R : ℝ} (hab : a ≤ b) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    gaussianPDFReal 0 1 R * (b - a) ≤ Q a - Q b := by
  rw [Q_sub hab]
  calc gaussianPDFReal 0 1 R * (b - a) = ∫ _x in a..b, gaussianPDFReal 0 1 R := by
        simp [mul_comm]
    _ ≤ _ := intervalIntegral.integral_mono_on hab (by simp) (pdf_intervalIntegrable a b)
        fun x hx => pdf_ge (abs_le.2 ⟨by linarith [(abs_le.1 ha).1, hx.1],
          by linarith [(abs_le.1 hb).2, hx.2]⟩)

lemma Q_antitone : Antitone Q := fun _ _ h =>
  measureReal_mono (Set.Ioi_subset_Ioi h)

lemma Q_continuous : Continuous Q := by
  have : LipschitzWith 1 Q := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total a b with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (Q_antitone h)), abs_sub_comm, abs_of_nonneg (by linarith)]
      exact Q_sub_le h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Q_antitone h)), abs_of_nonneg (by linarith)]
      exact Q_sub_le h
  exact this.continuous

lemma Q_eq (z : ℝ) : Q z = 1 - cdf (gaussianReal 0 1) z := by
  rw [cdf_eq_real, Q, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

lemma Qset_nonempty {ε : ℝ} (h : 0 < ε) : {z | Q z ≤ ε}.Nonempty := by
  have := (tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
  obtain ⟨z, hz⟩ := this.exists
  exact ⟨z, by change Q z ≤ ε; rw [Q_eq]; linarith⟩

lemma Qset_bdd {ε : ℝ} (h : ε < 1) : BddBelow {z | Q z ≤ ε} := by
  have := (tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds (show 0 < 1 - ε by linarith))
  obtain ⟨z, hz⟩ := this.exists
  refine ⟨z, fun w (hw : Q w ≤ ε) => ?_⟩
  by_contra hc
  have h1 := Q_antitone (not_le.1 hc).le
  rw [Q_eq z] at h1
  linarith

/-- **`Q⁻¹` is the inverse of the Gaussian tail.** -/
theorem Q_Qinv {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : Q (Qinv ε) = ε := by
  have hcl : IsClosed {z | Q z ≤ ε} := isClosed_le Q_continuous continuous_const
  have hm : Q (Qinv ε) ≤ ε := hcl.csInf_mem (Qset_nonempty h0) (Qset_bdd h1)
  refine le_antisymm hm (not_lt.1 fun hlt => ?_)
  have hδ : 0 < (ε - Q (Qinv ε)) := by linarith
  have h2 := Q_sub_le (show Qinv ε - (ε - Q (Qinv ε)) ≤ Qinv ε by linarith)
  have h3 : Qinv ε ≤ Qinv ε - (ε - Q (Qinv ε)) :=
    csInf_le (Qset_bdd h1) (show Q _ ≤ ε by linarith)
  linarith

/-- `Q⁻¹` is the unique such point. -/
theorem Qinv_unique {z : ℝ} (h0 : 0 < Q z) (h1 : Q z < 1) : Qinv (Q z) = z := by
  have h := Q_Qinv h0 h1
  rcases lt_trichotomy (Qinv (Q z)) z with hlt | heq | hgt
  · have := Q_sub_ge hlt.le (le_max_left _ |z|) (le_max_right |Qinv (Q z)| _)
    have h2 := mul_pos (gaussianPDFReal_pos 0 1 (max |Qinv (Q z)| |z|) (by norm_num)) (sub_pos.2 hlt)
    linarith
  · exact heq
  · have := Q_sub_ge hgt.le (le_max_left _ |Qinv (Q z)|) (le_max_right |z| _)
    have h2 := mul_pos (gaussianPDFReal_pos 0 1 (max |z| |Qinv (Q z)|) (by norm_num)) (sub_pos.2 hgt)
    linarith

lemma Qinv_anti {ε ε' : ℝ} (h0 : 0 < ε) (h : ε ≤ ε') (h1 : ε' < 1) : Qinv ε' ≤ Qinv ε :=
  csInf_le_csInf (Qset_bdd h1) (Qset_nonempty h0) fun _ hz => le_trans hz h

/-- Uniform bound for `Q⁻¹` on `[ε₀, 1-ε₀]`. -/
noncomputable def Zb (ε₀ : ℝ) : ℝ := max |Qinv ε₀| |Qinv (1 - ε₀)|

lemma Zb_nonneg (ε₀ : ℝ) : 0 ≤ Zb ε₀ := (abs_nonneg _).trans (le_max_left _ _)

lemma abs_Qinv_le {ε₀ ε : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ ε) (h2 : ε ≤ 1 - ε₀) :
    |Qinv ε| ≤ Zb ε₀ := by
  have a := Qinv_anti h0 h1 (by linarith)
  have b := Qinv_anti (by linarith) h2 (by linarith : 1 - ε₀ < 1)
  refine abs_le.2 ⟨?_, ?_⟩
  · have := neg_abs_le (Qinv (1 - ε₀))
    have := le_max_right |Qinv ε₀| |Qinv (1 - ε₀)|
    unfold Zb; linarith
  · have := le_abs_self (Qinv ε₀)
    have := le_max_left |Qinv ε₀| |Qinv (1 - ε₀)|
    unfold Zb; linarith

/-! ### The transition count is binomial -/

/-- `F(X^{n+1})` is a sum of `n` independent `Bern(p)` flips. -/
theorem sum_trans (p : ℝ) : ∀ {n : ℕ} (g : ℕ → ℝ),
    ∑ x : Word (n + 1), bsmsPmf p (n + 1) x * g (trans x) =
      ∑ e : Word n, (∏ i, if e i then p else 1 - p) * g (∑ i, if e i then 1 else 0)
  | 0, g => by simp [bsmsPmf]
  | n + 1, g => by
      rw [sum_word_succ, sum_comm]
      have h1 : ∀ t : Word (n + 1), ∑ b : Bool, bsmsPmf p (n + 2) (Fin.cons b t) *
          g (trans (Fin.cons b t : Word (n + 2))) =
          bsmsPmf p (n + 1) t * ((1 - p) * g (trans t) + p * g (1 + trans t)) := by
        intro t
        simp only [bsmsPmf, Fin.tail_cons, Fin.cons_zero, Fin.cons_one, trans_cons]
        cases t 0 <;> simp <;> ring
      simp_rw [h1]
      rw [sum_trans p (fun k => (1 - p) * g k + p * g (1 + k))]
      conv_rhs => rw [sum_word_succ]
      rw [Fintype.sum_bool, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp
      ring

/-- Tail of the information density under `P_n`. -/
noncomputable def tail (p : ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  ∑ x : Word n, if b < info p n x then bsmsPmf p n x else 0

noncomputable def mu (p : ℝ) (n : ℕ) : ℝ := Real.log 2 + ((n : ℝ) - 1) * Real.binEntropy p
noncomputable def sig (p : ℝ) (n : ℕ) : ℝ := Real.sqrt (((n : ℝ) - 1) * V p)

lemma binEntropy_slope {p : ℝ} (hp0 : 0 < p) (hp : p < 1) :
    Real.binEntropy p = -Real.log (1 - p) + slope p * p := by
  rw [slope, Real.log_div (by linarith) hp0.ne', Real.binEntropy, Real.log_inv, Real.log_inv]
  ring

/-- **Berry–Esseen for the information density.** -/
theorem tail_berryEsseen {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∃ B₀ > 0, ∀ n : ℕ, 2 ≤ n → ∀ ξ : ℝ,
      |tail p n (mu p n + sig p n * ξ) - Q ξ| ≤ B₀ / Real.sqrt ((n : ℝ) - 1) := by
  have h1p : 0 < 1 - p := by linarith
  let P : ProbDist Bool := ⟨fun b => if b then p else 1 - p, fun b => by split_ifs <;> linarith,
    by simp⟩
  let f : Bool → ℝ := fun b => p - if b then 1 else 0
  have hmean : ∑ b, P.pmf b * f b = 0 := by simp [P, f]; ring
  have hvar : ∑ b, P.pmf b * f b ^ 2 = p * (1 - p) := by simp [P, f]; ring
  set v := p * (1 - p) with hv
  have hv0 : 0 < v := by positivity
  set ρ₃ := ∑ b, P.pmf b * |f b| ^ 3 with hρ
  have hρ0 : 0 < ρ₃ := by
    simp only [hρ, P, f, Fintype.sum_bool]
    have : 0 < |p - 1| := abs_pos.2 (by linarith)
    have : 0 < |p| := abs_pos.2 hp0.ne'
    simp
    positivity
  refine ⟨30 * ρ₃ / (v * Real.sqrt v), by positivity, fun n hn ξ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  have h := InfoTheory.External.ProbabilityApproximation.finite_product_left_cdf_bound P f hmean m hm
    (by rw [hvar]; exact hv0) (-ξ)
  simp only [hvar] at h
  rw [← hρ] at h
  have ha := slope_pos hp0 hp
  have hsv : Real.sqrt (m * v) = Real.sqrt m * Real.sqrt v := Real.sqrt_mul hmR.le _
  have hσ : 0 < Real.sqrt (m * v) := Real.sqrt_pos.2 (by positivity)
  have hsig : sig p (m + 1) = slope p * Real.sqrt (m * v) := by
    rw [sig, hcast, V, show (m : ℝ) * (p * (1 - p) * Real.log ((1 - p) / p) ^ 2) =
      (slope p) ^ 2 * (m * v) by rw [slope, hv]; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq ha.le]
  have hT : tail p (m + 1) (mu p (m + 1) + sig p (m + 1) * ξ) =
      ∑ w : Fin m → Bool, if (∑ k, f (w k)) / Real.sqrt (m * v) < -ξ then
        (InfoTheory.Bridge.iidDist P m).pmf w else 0 := by
    have e1 : tail p (m + 1) (mu p (m + 1) + sig p (m + 1) * ξ) =
        ∑ x : Word (m + 1), bsmsPmf p (m + 1) x *
          (fun k : ℕ => if (m : ℝ) * p + Real.sqrt (m * v) * ξ < k then (1 : ℝ) else 0) (trans x) := by
      refine sum_congr rfl fun x _ => ?_
      have : (mu p (m + 1) + sig p (m + 1) * ξ < info p (m + 1) x) ↔
          ((m : ℝ) * p + Real.sqrt (m * v) * ξ < trans x) := by
        rw [info_eq hp0 (by linarith) (Nat.succ_pos m), mu, hcast, hsig,
          binEntropy_slope hp0 (by linarith)]
        constructor
        · intro h
          have : slope p * ((m : ℝ) * p + Real.sqrt (m * v) * ξ) < slope p * trans x := by
            nlinarith
          exact lt_of_mul_lt_mul_left this ha.le
        · intro h
          have := mul_lt_mul_of_pos_left h ha
          nlinarith
      simp only [this, mul_ite, mul_one, mul_zero]
    rw [e1]
    refine (sum_trans p (fun k : ℕ =>
      if (m : ℝ) * p + Real.sqrt (m * v) * ξ < k then (1 : ℝ) else 0)).trans ?_
    refine sum_congr rfl fun e _ => ?_
    have hs : ∑ k, f (e k) = m * p - ((∑ i, if e i then 1 else 0 : ℕ) : ℝ) := by
      simp only [f, sum_sub_distrib]
      push_cast
      simp
    have : (∑ k, f (e k)) / Real.sqrt (m * v) < -ξ ↔
        (m : ℝ) * p + Real.sqrt (m * v) * ξ < ((∑ i, if e i then 1 else 0 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hσ, hs]
      constructor <;> intro h <;> nlinarith
    simp only [this, mul_ite, mul_one, mul_zero]
    rfl
  have hQ : (gaussianReal 0 1).real (Set.Iio (-ξ)) = Q ξ := by
    have hmap := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at hmap
    rw [Q]
    conv_rhs => rw [← hmap]
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hT, ← hQ]
  refine h.trans (le_of_eq ?_)
  rw [hcast, hsv]
  have s1 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hmR.le
  have s2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
  have s3 : 0 < Real.sqrt m := Real.sqrt_pos.2 hmR
  have s4 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
  rw [show (Real.sqrt m * Real.sqrt v) ^ 3 = (Real.sqrt m ^ 2) * Real.sqrt m *
    ((Real.sqrt v ^ 2) * Real.sqrt v) by ring, s1, s2]
  field_simp

/-- **Score quantiles**, uniformly for `ε ∈ [ε₀, 1-ε₀]`. -/
theorem score_quantiles {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {ε₀ : ℝ} (hε : 0 < ε₀) {κ : ℝ}
    (hκ : 0 ≤ κ) : ∃ β : ℝ, 0 ≤ β ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ ε, ε₀ ≤ ε → ε ≤ 1 - ε₀ →
      tail p n (mu p n + sig p n * Qinv ε + β) ≤ ε - κ / Real.sqrt n ∧
      ε + κ / Real.sqrt n ≤ tail p n (mu p n + sig p n * Qinv ε - β) := by
  obtain ⟨B₀, hB0, hBE⟩ := tail_berryEsseen hp0 hp
  set φ := gaussianPDFReal 0 1 (Zb ε₀ + 1) with hφ
  have hφ0 : 0 < φ := gaussianPDFReal_pos 0 1 _ (by norm_num)
  have hV := V_pos hp0 hp
  have hsV : 0 < Real.sqrt (V p) := Real.sqrt_pos.2 hV
  set β := Real.sqrt (V p) * (κ + B₀) / φ with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (β ^ 2 / V p + 2)
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans (by have : 0 ≤ β ^ 2 / V p := by positivity
                                       linarith) hN
    exact_mod_cast this
  refine ⟨β, hβ0.le, N, hN2, fun n hn ε h1 h2 => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ n := le_trans (by exact_mod_cast hN2) hnR
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsm : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.2 hm
  have hσ : sig p n = Real.sqrt ((n : ℝ) - 1) * Real.sqrt (V p) := Real.sqrt_mul hm.le _
  have hσ0 : 0 < sig p n := by rw [hσ]; positivity
  have hδ1 : β / sig p n ≤ 1 := by
    rw [div_le_one hσ0, sig]
    refine Real.le_sqrt_of_sq_le ?_
    have : β ^ 2 / V p ≤ (n : ℝ) - 1 := by linarith
    rwa [div_le_iff₀ hV] at this
  have hδ0 : 0 < β / sig p n := by positivity
  have hz := abs_Qinv_le hε h1 h2
  have hQ : Q (Qinv ε) = ε := Q_Qinv (by linarith) (by linarith)
  have hgain : φ * (β / sig p n) = (κ + B₀) / Real.sqrt ((n : ℝ) - 1) := by
    rw [hσ, hβ]; field_simp
  have hκn : κ / Real.sqrt n ≤ κ / Real.sqrt ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_left hκ hsm (Real.sqrt_le_sqrt (by linarith))
  have hz1 := abs_le.1 hz
  constructor
  · have h := (abs_le.1 (hBE n (by omega) (Qinv ε + β / sig p n))).2
    have e : mu p n + sig p n * (Qinv ε + β / sig p n) = mu p n + sig p n * Qinv ε + β := by
      field_simp; ring
    rw [e] at h
    have g := Q_sub_ge (a := Qinv ε) (b := Qinv ε + β / sig p n) (R := Zb ε₀ + 1) (by linarith)
      (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hφ, add_sub_cancel_left, hgain, hQ, add_div] at g
    linarith
  · have h := (abs_le.1 (hBE n (by omega) (Qinv ε - β / sig p n))).1
    have e : mu p n + sig p n * (Qinv ε - β / sig p n) = mu p n + sig p n * Qinv ε - β := by
      field_simp; ring
    rw [e] at h
    have g := Q_sub_ge (a := Qinv ε - β / sig p n) (b := Qinv ε) (R := Zb ε₀ + 1) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    rw [← hφ, sub_sub_cancel, hgain, hQ, add_div] at g
    linarith

/-- Replacing `μ_n + σ_n z` by `n h(p) + √(nV) z` costs a bounded amount. -/
theorem centre_shift {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    |mu p n + sig p n * z - n * Real.binEntropy p - Real.sqrt (n * V p) * z| ≤
      Real.log 2 + Real.sqrt (V p) * |z| := by
  have hV := (V_pos hp0 hp).le
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ Real.binEntropy p := Real.binEntropy_nonneg hp0.le (by linarith)
  have h1 : Real.binEntropy p ≤ Real.log 2 := Real.binEntropy_le_log_two
  have s : Real.sqrt n - Real.sqrt ((n : ℝ) - 1) ≤ 1 := by
    have a := Real.sqrt_nonneg ((n : ℝ) - 1)
    have : Real.sqrt n ≤ Real.sqrt ((n : ℝ) - 1) + 1 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)]
    linarith
  have s0 : 0 ≤ Real.sqrt n - Real.sqrt ((n : ℝ) - 1) :=
    sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  have e : mu p n + sig p n * z - n * Real.binEntropy p - Real.sqrt (n * V p) * z =
      (Real.log 2 - Real.binEntropy p) -
        (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) * Real.sqrt (V p) * z := by
    rw [mu, sig, Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_mul, abs_mul, abs_of_nonneg s0, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) * Real.sqrt (V p) ≤ 1 * Real.sqrt (V p) :=
      mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg _)
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg z)

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
