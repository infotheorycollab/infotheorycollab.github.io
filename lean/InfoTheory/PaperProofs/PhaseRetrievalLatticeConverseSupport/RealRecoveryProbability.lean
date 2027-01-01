import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealObservedBeta
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecovery
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealTypicality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-! The probabilistic exclusion step in real Gaussian phase retrieval. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule Set
open scoped RealInnerProductSpace ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- A fixed integer vector tested against the observed real amplitudes. -/
noncomputable def weightedIntegerQuery {m : ℕ} (z : EuclideanSpace ℝ (Fin m))
    (v : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => z i * (v i : ℝ))

theorem measurable_weightedIntegerQuery {m : ℕ} (v : Fin m → ℤ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) => weightedIntegerQuery z v) := by
  let F := EuclideanSpace ℝ (Fin m)
  have hTo : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → F) := by fun_prop
  have hFrom : Measurable (WithLp.ofLp : F → Fin m → ℝ) := by fun_prop
  change Measurable (WithLp.toLp 2 ∘ fun z : F => fun j => z j * (v j : ℝ))
  exact hTo.comp (Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp hFrom).mul_const _)

/-- The distance lower bound for a nonzero shifted query, after passing to the observed line. -/
theorem weighted_query_line_distance_ge {m : ℕ} (hm : 1 ≤ m)
    (z : EuclideanSpace ℝ (Fin m)) (v : Fin m → ℤ)
    (hv0 : v ⟨0, by omega⟩ = 0) {j : Fin m} (hmax : ∀ i, |v i| ≤ |v j|)
    (hj : 0 < |v j|) (hz : ∀ i, ((m : ℝ)^2)⁻¹ ≤ |z i|) :
    (2 : ℝ)⁻¹ * ((m : ℝ)^2)⁻¹ * (|v j| : ℝ) ≤
      Metric.infDist (weightedIntegerQuery z v) (ℝ ∙ z : Submodule ℝ (EuclideanSpace ℝ (Fin m))) := by
  let i0 : Fin m := ⟨0, by omega⟩
  have hv : ∀ c : ℤ, v ≠ c • (fun _ => (1 : ℤ)) := by
    intro c he
    have h0 := congrFun he i0
    change v i0 = c * 1 at h0
    rw [hv0, mul_one] at h0
    have hvj := congrFun he j
    change v j = c * 1 at hvj
    rw [← h0, zero_mul] at hvj
    simp [hvj] at hj
  have H := real_shifted_distance_ge hm (fun _ => (1 : ℤ)) v (fun _ => Or.inl rfl) hv
    (z : Fin m → ℝ) hz
  refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 ?_
  intro q hq
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
  have H' := H.2.2 j c (by simpa only [one_mul, hv0, sub_zero] using hmax)
  have hnorm : ‖weightedIntegerQuery z v - c • z‖ =
      Real.sqrt (realEnergy (fun i : Fin m => z i * ((v i : ℝ) - c))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (z i * (v i : ℝ) - c * z i) ^ 2 = _
    ring
  rw [dist_eq_norm, hnorm]
  simpa only [one_mul, hv0, sub_zero] using H'

set_option maxHeartbeats 1000000 in
/-- Uniform conditional projection bound for one shifted query on the real minimum-amplitude event. -/
theorem real_weighted_query_projection_tail {m n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) (hn : 2 ≤ n) (hm : n + 1 < m)
    (v : Fin m → ℤ) (hv0 : v ⟨0, by omega⟩ = 0) {j : Fin m} (hmax : ∀ i, |v i| ≤ |v j|)
    {H t : ℝ} (hH : 0 < H) (hHv : H ≤ (|v j| : ℝ)) (ht : 0 < t) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let F := EuclideanSpace ℝ (Fin m)
    let ρ : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let y (p : E × (Fin m → E)) := (p.1, (Real.sqrt (n + 1))⁻¹ • realSensingMap p.2 p.1)
    let K (p : E × (Fin m → E)) := ((realSensingMap p.2).toLinearMap.range)ᗮ
    let S := {q : E × F | ∀ i, ((m : ℝ)^2)⁻¹ ≤ |q.2 i|}
    let k := m - 1 - n
    ((μ.prod ρ).restrict (y ⁻¹' S)) {p | ‖(K p).starProjection (weightedIntegerQuery (y p).2 v)‖ ≤ t} ≤
      ENNReal.ofReal ((Real.sqrt (Real.exp 1 * m / k) * (2 * (m : ℝ)^2 * t / H)) ^ k) := by
  intro E F ρ y K S k
  let w (q : E × F) := weightedIntegerQuery q.2 v
  let κ := (μ.prod ρ).map y
  let r (q : E × F) := Metric.infDist (w q) (ℝ ∙ q.2 : Submodule ℝ F)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk : 0 < k := by dsimp [k]; omega
  have hw : Measurable w := (measurable_weightedIntegerQuery v).comp measurable_snd
  have hS : MeasurableSet S := by
    let G (i : Fin m) := {q : E × F | ((m : ℝ)^2)⁻¹ ≤ |q.2 i|}
    have heq : S = ⋂ i, G i := by ext q; simp [S,G]
    rw [heq]
    have hcoord (i : Fin m) : Measurable (fun q : E × F => (q.2 : EuclideanSpace ℝ (Fin m)) i) := by
      dsimp [F]
      fun_prop
    exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (by
      simpa only [Real.norm_eq_abs] using (hcoord i).norm))
  have hnz (q : E × F) (hq : q ∈ S) : q.2 ≠ 0 := by
    intro hq0
    have H₀ := hq ⟨0, by omega⟩
    rw [hq0] at H₀
    change ((m : ℝ)^2)⁻¹ ≤ |(0 : ℝ)| at H₀
    rw [abs_zero] at H₀
    exact (not_le_of_gt (by positivity : 0 < (((m : ℝ)^2)⁻¹))) H₀
  have hr (q : E × F) (hq : q ∈ S) : (2 : ℝ)⁻¹ * ((m : ℝ)^2)⁻¹ * H ≤ r q := by
    have hj : 0 < |v j| := by exact_mod_cast hH.trans_le hHv
    exact (mul_le_mul_of_nonneg_left hHv (by positivity)).trans
      (weighted_query_line_distance_ge (by omega) q.2 v hv0 hmax hj hq)
  have hgood (q : E × F) (hq : q ∈ S) : q.2 ≠ 0 ∧ 0 < r q :=
    ⟨hnz q hq, lt_of_lt_of_le (by positivity) (hr q hq)⟩
  have hy : Measurable y := by
    have ha : Measurable (fun p : E × (Fin m → E) => realSensingMap p.2 p.1) := by
      dsimp [E, F, realSensingMap]; fun_prop
    have hc : Measurable (fun _ : E × (Fin m → E) => (Real.sqrt (n + 1))⁻¹) := measurable_const
    exact measurable_fst.prodMk (hc.smul ha)
  have : IsProbabilityMeasure κ := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
  have H₀ := real_gaussian_observed_projection_tail μ hμ hn hm w hw ht S hS hgood
  refine H₀.trans ?_
  let C := ENNReal.ofReal ((Real.sqrt (Real.exp 1 * m / k) * (2 * (m : ℝ)^2 * t / H)) ^ k)
  change (∫⁻ q in S, ENNReal.ofReal ((Real.sqrt (Real.exp 1 * ((m : ℝ) - 1) / k) * (t / r q)) ^ k) ∂κ) ≤ C
  calc
    _ ≤ ∫⁻ _ in S, C ∂κ := by
      apply setLIntegral_mono' hS
      intro q hq
      apply ENNReal.ofReal_le_ofReal
      have hqpos := (hgood q hq).2
      apply pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg ht.le hqpos.le))
      have hbase : Real.sqrt (Real.exp 1 * ((m : ℝ) - 1) / k) ≤ Real.sqrt (Real.exp 1 * m / k) := by
        apply Real.sqrt_le_sqrt
        have hkR : (0 : ℝ) < k := by positivity
        apply (div_le_div_iff_of_pos_right hkR).mpr
        gcongr
        linarith
      have hratio : t / r q ≤ 2 * (m : ℝ)^2 * t / H := by
        calc
          _ ≤ t / ((2 : ℝ)⁻¹ * ((m : ℝ)^2)⁻¹ * H) :=
            div_le_div_of_nonneg_left ht.le (by positivity) (hr q hq)
          _ = _ := by field_simp [hH.ne', hmR.ne']
      exact mul_le_mul hbase hratio (div_nonneg ht.le hqpos.le) (Real.sqrt_nonneg _)
    _ = C * κ S := setLIntegral_const S C
    _ ≤ C := by simpa using mul_le_mul_of_nonneg_left (prob_le_one (μ := κ) (s := S)) (show 0 ≤ C from bot_le)

/-- A finite cover of shifted integer queries with first coordinate zero and coordinate radius `b`. -/
noncomputable def shiftedIntegerBox (m b : ℕ) : Finset (Fin (m + 1) → ℤ) := by
  classical
  exact (Finset.univ : Finset (Fin m → Fin (2 * b))).image
    (fun a => Fin.cons 0 (fun i => ((a i).val : ℤ) - (b : ℤ)))

theorem shiftedIntegerBox_card_le (m b : ℕ) : (shiftedIntegerBox m b).card ≤ (2 * b)^m := by
  classical
  unfold shiftedIntegerBox
  exact Finset.card_image_le.trans_eq (by simp)

theorem mem_shiftedIntegerBox {m b : ℕ} (hb : 0 < b) {v : Fin (m + 1) → ℤ}
    (hv0 : v 0 = 0) (hv : ∀ i, |v i| < (b : ℤ)) : v ∈ shiftedIntegerBox m b := by
  classical
  let enc (i : Fin m) : Fin (2 * b) :=
    ⟨(v i.succ + (b : ℤ)).toNat, by
      have hi := abs_lt.mp (hv i.succ)
      apply (Int.toNat_lt_of_ne_zero (by omega)).mpr
      exact_mod_cast (show v i.succ + (b : ℤ) < 2 * (b : ℤ) by omega)⟩
  unfold shiftedIntegerBox
  refine Finset.mem_image.mpr ⟨enc, Finset.mem_univ _, ?_⟩
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [Fin.cons_zero] using hv0.symm
  · rw [Fin.cons_succ]
    have h := (abs_lt.mp (hv i.succ)).1
    change ((v i.succ + (b : ℤ)).toNat : ℤ) - b = v i.succ
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- A positive integer belongs to the dyadic shell indexed by its base-two logarithm. -/
theorem exists_integer_dyadic_shell {h : ℕ} (hh : 1 ≤ h) :
    ∃ j : ℕ, 2 ^ j ≤ h ∧ h < 2 * 2 ^ j := by
  refine ⟨Nat.log 2 h, Nat.pow_log_le_self 2 (by omega), ?_⟩
  simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (b := 2) (by omega) h

/-- Conversion of the real Beta projection constant to the dyadic-shell normalization. -/
theorem real_shell_projection_factor_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {T N H : ℝ} (hT : 0 ≤ T) (hN : 0 < N) (hH : 0 < H) :
    Real.sqrt (Real.exp 1 * m / k) * (2 * (m : ℝ)^2 * (2 * T / N) / H) ≤
      7 * (m : ℝ) ^ (5 / 2 : ℝ) * T / (N * H) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 4 * Real.sqrt (Real.exp 1) ≤ 7 := by
    have H₀ : Real.sqrt (Real.exp 1) ≤ 7 / 4 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, Real.exp_one_lt_three.le.trans (by norm_num)⟩
    linarith
  have hroot : Real.sqrt (Real.exp 1 * m / k) ≤ Real.sqrt (Real.exp 1) * Real.sqrt m := by
    rw [← Real.sqrt_mul (Real.exp_pos _).le]
    apply Real.sqrt_le_sqrt
    exact div_le_self (by positivity) hkR
  have hpow : (m : ℝ)^2 * Real.sqrt m = (m : ℝ) ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hmR]
    norm_num
  calc
    _ ≤ (Real.sqrt (Real.exp 1) * Real.sqrt m) * (2 * (m : ℝ)^2 * (2 * T / N) / H) :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = (4 * Real.sqrt (Real.exp 1)) * ((m : ℝ)^2 * Real.sqrt m) * T / (N * H) := by ring
    _ ≤ _ := by rw [hpow]; gcongr

set_option maxHeartbeats 1800000 in
/-- The actual shifted-vector probability in the real recovery argument, summed over dyadic shells. -/
theorem real_shifted_query_union_tail {n k J : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ n + 1)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) {T N : ℝ} (hT : 1 ≤ T) (hN : 0 < N)
    (hJ : (2 : ℝ)^J ≤ 2 * T) (hJnext : 2 * T < (2 : ℝ)^(J + 1))
    (hNk : ((n + k + 1 : ℕ) : ℝ) ^ (10 * (n + k + 1)) * T ^ (n + k) ≤ N ^ k) :
    let d := n + 1
    let m := n + k + 1
    let E := EuclideanSpace ℝ (Fin d)
    let F := EuclideanSpace ℝ (Fin m)
    let ρ : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let y (p : E × (Fin m → E)) := (p.1, (Real.sqrt d)⁻¹ • realSensingMap p.2 p.1)
    let K (p : E × (Fin m → E)) := ((realSensingMap p.2).toLinearMap.range)ᗮ
    let S := {q : E × F | ∀ i, ((m : ℝ)^2)⁻¹ ≤ |q.2 i|}
    let σ := (μ.prod ρ).restrict (y ⁻¹' S)
    σ {p | ∃ v : Fin m → ℤ, v 0 = 0 ∧ (∃ i, v i ≠ 0) ∧
      (∀ i, |(v i : ℝ)| ≤ 2 * T) ∧ ‖(K p).starProjection (weightedIntegerQuery (y p).2 v)‖ ≤ 2 * T / N} ≤
      ENNReal.ofReal (((m : ℝ)^m)⁻¹) := by
  classical
  intro d m E F ρ y K S σ
  let C (j : ℕ) := (shiftedIntegerBox (n + k) (2 * 2^j)).filter fun v => ∃ i, 2^j ≤ (v i).natAbs
  let Q (v : Fin m → ℤ) := {p : E × (Fin m → E) | ‖(K p).starProjection (weightedIntegerQuery (y p).2 v)‖ ≤ 2 * T / N}
  let B (j : ℕ) := ⋃ v ∈ C j, Q v
  let W := {p : E × (Fin m → E) | ∃ v : Fin m → ℤ, v 0 = 0 ∧ (∃ i, v i ≠ 0) ∧
      (∀ i, |(v i : ℝ)| ≤ 2 * T) ∧ p ∈ Q v}
  let R (j : ℕ) : ℝ := (7 * (m : ℝ) ^ (5 / 2 : ℝ) * T / (N * (2 : ℝ) ^ j)) ^ k
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hlt : n + 1 < m := by dsimp [m]; omega
  have hmk : m - 1 - n = k := by dsimp [m]; omega
  have hm1 : m - 1 = n + k := by rfl
  have hmax (v : Fin m → ℤ) : ∃ iMax : Fin m, ∀ i, |v i| ≤ |v iMax| := by
    obtain ⟨iMax, _, h⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m => |v i|) Finset.univ_nonempty
    exact ⟨iMax, fun i => h i (Finset.mem_univ i)⟩
  have hbox0 {v : Fin m → ℤ} {j : ℕ} (hv : v ∈ C j) : v 0 = 0 := by
    have hv' := (Finset.mem_filter.mp hv).1
    unfold shiftedIntegerBox at hv'
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv'
    exact Fin.cons_zero _ _
  have hProb (j : ℕ) {v : Fin m → ℤ} (hv : v ∈ C j) : σ (Q v) ≤ ENNReal.ofReal (R j) := by
    obtain ⟨iMax, hiMax⟩ := hmax v
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
    have hiInt : ((2^j : ℕ) : ℤ) ≤ |v i| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hi
    have hHv : (2 : ℝ)^j ≤ (|v iMax| : ℝ) := by exact_mod_cast hiInt.trans (hiMax i)
    have H := real_weighted_query_projection_tail μ hμ hn hlt v (hbox0 hv) hiMax
      (H := (2 : ℝ)^j) (t := 2 * T / N) (by positivity) hHv (by positivity)
    rw [hmk] at H
    have H' : σ (Q v) ≤ ENNReal.ofReal
        ((Real.sqrt (Real.exp 1 * m / k) * (2 * (m : ℝ)^2 * (2 * T / N) / (2 : ℝ)^j)) ^ k) := by
      simpa only [σ, Q, S, y, K, ρ, E, F, d, Nat.cast_add, Nat.cast_one] using H
    exact H'.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) (real_shell_projection_factor_le hm hk (zero_le_one.trans hT) hN (by positivity)) k))
  have hCard (j : ℕ) : (C j).card ≤ (4 * 2 ^ j) ^ (n + k) := by
    refine (Finset.card_filter_le _ _).trans ?_
    have H := shiftedIntegerBox_card_le (n + k) (2 * 2 ^ j)
    simpa only [← mul_assoc, show (2 : ℕ) * 2 = 4 by rfl] using H
  have hB (j : ℕ) : σ (B j) ≤ ENNReal.ofReal ((4 * (2 : ℝ)^j) ^ (m - 1) * R j) := by
    refine (measure_biUnion_finset_le (μ := σ) (C j) Q).trans ?_
    calc
      _ ≤ ∑ _v ∈ C j, ENNReal.ofReal (R j) := Finset.sum_le_sum fun _ hv => hProb j hv
      _ = ((C j).card : ℝ≥0∞) * ENNReal.ofReal (R j) := by simp [nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((4 * (2 : ℝ)^j)^(m - 1) * R j) := by
        rw [← ENNReal.ofReal_natCast (C j).card, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by dsimp [R]; positivity)
        rw [hm1]
        exact_mod_cast hCard j
  have hsub : W ⊆ ⋃ j ∈ Finset.range (J + 1), B j := by
    rintro p ⟨v, hv0, ⟨i, hi⟩, hv, hp⟩
    obtain ⟨iMax, hiMax⟩ := hmax v
    let h := (v iMax).natAbs
    have hpositive : 1 ≤ h := by
      have hh : (1 : ℤ) ≤ |v iMax| := (Int.one_le_abs hi).trans (hiMax i)
      rw [← Int.natCast_natAbs] at hh
      exact_mod_cast hh
    obtain ⟨j, hj, hj'⟩ := exists_integer_dyadic_shell hpositive
    have hcast : (h : ℝ) = |(v iMax : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
      exact Int.cast_abs
    have hJ' : j < J + 1 := by
      have hjR : (2 : ℝ)^j ≤ (h : ℝ) := by exact_mod_cast hj
      rw [hcast] at hjR
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((hjR.trans (hv iMax)).trans_lt hJnext)
    have hCube : v ∈ shiftedIntegerBox (n + k) (2 * 2^j) := by
      apply mem_shiftedIntegerBox (by positivity) hv0
      intro x
      have hUpper : |v iMax| < ((2 * 2^j : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (v iMax).natAbs < 2 * 2^j from hj')
      exact (hiMax x).trans_lt hUpper
    have hvC : v ∈ C j := Finset.mem_filter.mpr ⟨hCube, ⟨iMax, hj⟩⟩
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hJ',
      Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvC, hp⟩⟩⟩⟩
  change σ W ≤ _
  calc
    _ ≤ σ (⋃ j ∈ Finset.range (J + 1), B j) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (J + 1), σ (B j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (J + 1), ENNReal.ofReal ((4 * (2 : ℝ)^j) ^ (m - 1) * R j) :=
      Finset.sum_le_sum fun j _ => hB j
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (J + 1), (4 * (2 : ℝ)^j) ^ (m - 1) * R j) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => by dsimp [R]; positivity)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hm' : (n + 1) + k = m := by dsimp [m]; omega
      have hNk' : (((n + 1) + k : ℕ) : ℝ) ^ (10 * ((n + 1) + k)) * T ^ ((n + 1) + k - 1) ≤ N ^ k := by
        rw [hm', hm1]
        exact hNk
      have H := real_dyadic_shell_sum_le (d := n + 1) (k := k) (by omega) hk hkd hT hN hJ hNk'
      simpa only [R, hm'] using H

/-- Sign convention for real measurements, including a positive sign at zero. -/
noncomputable def realMeasurementSigns {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℤ :=
  if z i < 0 then -1 else 1

theorem realMeasurementSigns_eq {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    realMeasurementSigns z i = 1 ∨ realMeasurementSigns z i = -1 := by
  unfold realMeasurementSigns
  split <;> simp

theorem sign_mul_measurement {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    z i * (realMeasurementSigns z i : ℝ) = |z i| := by
  unfold realMeasurementSigns
  split_ifs with h
  · rw [abs_of_neg h]
    norm_num
  · rw [abs_of_nonneg (le_of_not_gt h)]
    norm_num

/-- A spurious integer query can be shifted to first coordinate zero without changing the projection. -/
theorem exists_real_shifted_integer_query {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m))
    (u : Fin m → ℤ) (hu : ∀ c : ℤ, u ≠ c • realMeasurementSigns z) {T : ℝ}
    (huT : ‖WithLp.toLp 2 (fun i => (u i : ℝ))‖ ≤ T)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hzV : z ∈ V) :
    ∃ v : Fin m → ℤ, v ⟨0, by omega⟩ = 0 ∧ (∃ i, v i ≠ 0) ∧
      (∀ i, |(v i : ℝ)| ≤ 2 * T) ∧
      Vᗮ.starProjection (weightedIntegerQuery z v) =
        Vᗮ.starProjection (WithLp.toLp 2 (fun i => |z i| * (u i : ℝ))) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let s := realMeasurementSigns z
  let v (i : Fin m) := s i * u i - s i0 * u i0
  have hs (i : Fin m) : s i = 1 ∨ s i = -1 := realMeasurementSigns_eq z i
  have habss (i : Fin m) : |(s i : ℝ)| = 1 := by rcases hs i with h | h <;> simp [h]
  refine ⟨v, sub_self _, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hu (s i0 * u i0)
    funext i
    have hi : s i * u i = s i0 * u i0 := sub_eq_zero.mp (h i)
    change u i = (s i0 * u i0) * s i
    rcases hs i with he | he
    · simpa [he] using hi
    · rw [he] at hi ⊢
      linarith
  · have hcoord (i : Fin m) : |(u i : ℝ)| ≤ T := by
      exact (PiLp.norm_apply_le (WithLp.toLp 2 (fun j => (u j : ℝ))) i).trans huT
    intro i
    change |((s i * u i - s i0 * u i0 : ℤ) : ℝ)| ≤ 2 * T
    push_cast
    calc
      _ ≤ |(s i : ℝ) * u i| + |(s i0 : ℝ) * u i0| := abs_sub _ _
      _ = |(u i : ℝ)| + |(u i0 : ℝ)| := by simp only [abs_mul, habss, one_mul]
      _ ≤ _ := by linarith [hcoord i, hcoord i0]
  · have hw : weightedIntegerQuery z v =
        WithLp.toLp 2 (fun i => |z i| * (u i : ℝ)) - (s i0 * u i0 : ℝ) • z := by
      ext i
      change z i * ((v i : ℤ) : ℝ) = |z i| * (u i : ℝ) - ((s i0 : ℝ) * u i0) * z i
      dsimp [v]
      push_cast
      rw [← sign_mul_measurement z i]
      ring
    rw [hw, map_sub, map_smul, Submodule.starProjection_orthogonal_apply_eq_zero hzV, smul_zero, sub_zero]

/-- A real radius at least one admits a last intersecting base-two shell. -/
theorem exists_real_dyadic_last_shell {T : ℝ} (hT : 1 ≤ T) :
    ∃ J : ℕ, (2 : ℝ)^J ≤ 2 * T ∧ 2 * T < (2 : ℝ)^(J + 1) := by
  have hfloor : (1 : ℕ) ≤ ⌊2 * T⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * T)).mpr
    exact_mod_cast (show (1 : ℝ) ≤ 2 * T by linarith)
  obtain ⟨J, hJ, hJ'⟩ := exists_integer_dyadic_shell hfloor
  refine ⟨J, ?_, ?_⟩
  · exact (show (2 : ℝ)^J ≤ (⌊2 * T⌋₊ : ℕ) by exact_mod_cast hJ).trans (Nat.floor_le (by linarith))
  · have hsucc : ⌊2 * T⌋₊ + 1 ≤ 2 * 2^J := Nat.succ_le_of_lt hJ'
    calc
      _ < (⌊2 * T⌋₊ : ℕ) + (1 : ℝ) := Nat.lt_floor_add_one _
      _ ≤ (2 : ℝ) * 2^J := by exact_mod_cast hsucc
      _ = _ := by rw [pow_succ']

set_option maxHeartbeats 1400000 in
/-- The spurious-vector event from real phase retrieval is rare on the minimum-amplitude event. -/
theorem real_spurious_short_vector_tail {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ n + 1)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) {T N : ℝ} (hT : 1 ≤ T) (hN : 0 < N)
    (hNk : ((n + k + 1 : ℕ) : ℝ) ^ (10 * (n + k + 1)) * T ^ (n + k) ≤ N ^ k) :
    let d := n + 1
    let m := n + k + 1
    let E := EuclideanSpace ℝ (Fin d)
    let F := EuclideanSpace ℝ (Fin m)
    let ρ : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let y (p : E × (Fin m → E)) := (p.1, (Real.sqrt d)⁻¹ • realSensingMap p.2 p.1)
    let V (p : E × (Fin m → E)) := (realSensingMap p.2).toLinearMap.range
    let S := {q : E × F | ∀ i, ((m : ℝ)^2)⁻¹ ≤ |q.2 i|}
    let σ := (μ.prod ρ).restrict (y ⁻¹' S)
    σ {p | ∃ u : Fin m → ℤ, (∀ c : ℤ, u ≠ c • realMeasurementSigns (y p).2) ∧
      ‖WithLp.toLp 2 (fun i => (u i : ℝ))‖ ≤ T ∧
      ‖(V p)ᗮ.starProjection (WithLp.toLp 2 (fun i => |(y p).2 i| * (u i : ℝ)))‖ ≤ 2 * T / N} ≤
      ENNReal.ofReal (((m : ℝ)^m)⁻¹) := by
  intro d m E F ρ y V S σ
  obtain ⟨J, hJ, hJ'⟩ := exists_real_dyadic_last_shell hT
  refine le_trans (measure_mono ?_) (real_shifted_query_union_tail hn hk hkd μ hμ hT hN hJ hJ' hNk)
  rintro p ⟨u, hu, huT, hp⟩
  have hzV : (y p).2 ∈ V p := Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  obtain ⟨v, hv0, hvne, hNorm, hProj⟩ :=
    exists_real_shifted_integer_query (by dsimp [m]; omega) (y p).2 u hu huT (V p) hzV
  exact ⟨v, hv0, hvne, hNorm, by rwa [hProj]⟩

private theorem stdGaussian_ae_ne_zero_euclidean {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), x ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := stdGaussian E
  let f (x : E) := ‖x‖ ^ 2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hnorm : μ.map f = gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
    simpa [E, μ, f] using stdGaussian_map_norm_sq (E := E) (by simpa [E] using hd)
  have hzero : (μ.map f) {0} = 0 := by
    rw [hnorm, gammaMeasure]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  rw [Measure.map_apply hf (measurableSet_singleton 0)] at hzero
  have hsubset : {x : E | ¬ x ≠ 0} ⊆ f ⁻¹' {0} := by
    intro x hx
    change ¬ x ≠ 0 at hx
    simp [not_not.mp hx, f]
  exact ae_iff.mpr (measure_mono_null hsubset hzero)

set_option maxHeartbeats 1200000 in
/-- Simultaneous real typicality and exclusion of all spurious short vectors fail with probability at most `101/m`. -/
theorem real_recovery_good_event_tail {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ n + 1)
    {T N : ℝ} (hT : 1 ≤ T) (hN : 0 < N)
    (hNk : ((n + k + 1 : ℕ) : ℝ) ^ (10 * (n + k + 1)) * T ^ (n + k) ≤ N ^ k) :
    let d := n + 1
    let m := n + k + 1
    let E := EuclideanSpace ℝ (Fin d)
    let F := EuclideanSpace ℝ (Fin m)
    let P := (stdGaussian E).prod (Measure.pi fun _ : Fin m => stdGaussian E)
    let z (p : E × (Fin m → E)) : F := (Real.sqrt d)⁻¹ • realSensingMap p.2 p.1
    let V (p : E × (Fin m → E)) := (realSensingMap p.2).toLinearMap.range
    let G := {p : E × (Fin m → E) |
      (Real.sqrt d / 2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 * Real.sqrt d) ∧
      (∀ i, ((m : ℝ)^2)⁻¹ ≤ |z p i| ∧ |z p i| ≤ m) ∧
      (∀ (i : Fin m) (j : Fin d), |p.2 i j| ≤ m) ∧
      (∀ w : E, ‖w‖ = 1 → ((m : ℝ)^3)⁻¹ ≤ ‖realSensingMap p.2 w‖)}
    let B := {p : E × (Fin m → E) | ∃ u : Fin m → ℤ,
      (∀ c : ℤ, u ≠ c • realMeasurementSigns (z p)) ∧
      ‖WithLp.toLp 2 (fun i => (u i : ℝ))‖ ≤ T ∧
      ‖(V p)ᗮ.starProjection (WithLp.toLp 2 (fun i => |z p i| * (u i : ℝ)))‖ ≤ 2 * T / N}
    P (Gᶜ ∪ B) ≤ ENNReal.ofReal (101 / (m : ℝ)) := by
  classical
  intro d m E F P z V G B
  let S := {p : E × (Fin m → E) | ∀ i, ((m : ℝ)^2)⁻¹ ≤ |z p i|}
  have hzCoord (p : E × (Fin m → E)) (i : Fin m) :
      z p i = ⟪p.2 i, p.1⟫ / Real.sqrt d := by
    change (Real.sqrt d)⁻¹ * ⟪p.2 i, p.1⟫ = _
    rw [div_eq_mul_inv, mul_comm]
  have hS : MeasurableSet S := by
    let S' (i : Fin m) := {p : E × (Fin m → E) | ((m : ℝ)^2)⁻¹ ≤ |z p i|}
    have he : S = ⋂ i, S' i := by ext p; simp [S, S']
    rw [he]
    refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
    have hcoord : Measurable (fun p : E × (Fin m → E) => ⟪p.2 i, p.1⟫ / Real.sqrt d) := by
      dsimp [E]
      fun_prop
    simpa only [hzCoord, Real.norm_eq_abs] using hcoord.norm
  have hBS : P (B ∩ S) ≤ ENNReal.ofReal (((m : ℝ)^m)⁻¹) := by
    rw [← Measure.restrict_apply' hS]
    exact real_spurious_short_vector_tail hn hk hkd (stdGaussian E)
      (stdGaussian_ae_ne_zero_euclidean (by omega)) hT hN hNk
  have hG : P (Gᶜ) ≤ ENNReal.ofReal (100 / (m : ℝ)) := by
    have H := real_gaussian_typicality_tail (n := n) (m := m)
      (by dsimp [m]; omega) (by dsimp [m]; omega)
    convert H using 2
    ext p
    change (¬((Real.sqrt d / 2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 * Real.sqrt d) ∧
      (∀ i, ((m : ℝ)^2)⁻¹ ≤ |z p i| ∧ |z p i| ≤ m) ∧
      (∀ (i : Fin m) (j : Fin d), |p.2 i j| ≤ m) ∧
      (∀ w : E, ‖w‖ = 1 → ((m : ℝ)^3)⁻¹ ≤ ‖realSensingMap p.2 w‖))) ↔ _
    simp only [hzCoord, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_and_or,
      not_forall, not_le, exists_prop, d]
    constructor
    · rintro (hsignal | hreading | hentry | hsing)
      · exact Or.inl (Or.inl hsignal)
      · exact Or.inl (Or.inr hreading)
      · exact Or.inr (Or.inl hentry)
      · exact Or.inr (Or.inr hsing)
    · rintro ((hsignal | hreading) | hentry | hsing)
      · exact Or.inl hsignal
      · exact Or.inr (Or.inl hreading)
      · exact Or.inr (Or.inr (Or.inl hentry))
      · exact Or.inr (Or.inr (Or.inr hsing))
  have hsub : Gᶜ ∪ B ⊆ Gᶜ ∪ (B ∩ S) := by
    intro p hp
    by_cases hpG : p ∈ G
    · exact Or.inr ⟨hp.resolve_left (not_not.mpr hpG), fun i => (hpG.2.1 i).1⟩
    · exact Or.inl hpG
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hinv : ((m : ℝ)^m)⁻¹ ≤ (m : ℝ)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    simpa only [pow_one] using pow_le_pow_right₀ hmR hm
  calc
    _ ≤ P (Gᶜ ∪ (B ∩ S)) := measure_mono hsub
    _ ≤ P (Gᶜ) + P (B ∩ S) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (100 / (m : ℝ)) + ENNReal.ofReal ((m : ℝ)⁻¹) :=
      add_le_add hG (hBS.trans (ENNReal.ofReal_le_ofReal hinv))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
