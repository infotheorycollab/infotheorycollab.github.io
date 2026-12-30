import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Poisson
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Probability.Distributions.Binomial

/-! Finite-block enclosures of the limit, and the fixed-horizon converse reduction. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

theorem hb_eq : hb = binEntropy := by
  ext v; rw [hb, binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem hb_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (h1 : b ≤ 1/2) : hb a ≤ hb b := by
  rw [hb_eq]
  exact binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h

theorem hb_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ hb a := by
  rw [hb_eq]; exact binEntropy_nonneg h0 h1

theorem rdef_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ rdef x := by
  unfold rdef
  have := add_one_le_exp (-x)
  rw [sub_nonneg, div_le_one hx]; linarith

theorem rdef_le_one {x : ℝ} (hx : 0 < x) : rdef x ≤ 1 := by
  unfold rdef
  have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have := div_nonneg (sub_nonneg.mpr this) hx.le
  linarith

theorem rdef_le_self {x : ℝ} (hx : 0 < x) : rdef x ≤ x := by
  unfold rdef
  have h1 : exp (-x) ≤ 1 / (1 + x) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp x])
  have h2 : 1 - x ≤ (1 - exp (-x)) / x := by
    rw [le_div_iff₀ hx]
    have h3 : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hx 3]
    nlinarith
  linarith

/-- Entropy of the binomial law. -/
def Hbin (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), negMulLog (n.choose k * p ^ k * (1 - p) ^ (n - k))

theorem bern_total (p : I) (n k : ℕ) : pr (iid (bern p) n) (fun t => ∑ i, t i) k =
    (binomial n p).real {k} := by
  induction n generalizing k with
  | zero =>
    rw [binomial_real_singleton]
    rcases k with _ | k <;> simp [pr]
  | succ n ih =>
    have e1 : pr (iid (bern p) (1 + n)) (fun t => ∑ i, t i) k =
        ∫ a, pr (iid (bern p) n) (fun t => a + ∑ i, t i) k ∂(bern p) := by
      rw [← iid_append, pr_map]
      have e2 : (fun z : (Fin 1 → ℕ) × (Fin n → ℕ) => ∑ i, Fin.append z.1 z.2 i) =
          fun z => z.1 0 + ∑ i, z.2 i := by
        ext1 z; rw [Fin.sum_univ_add]; simp
      rw [e2, pr_mix (κ := iid (bern p) 1) (μ := iid (bern p) n)
        (fun (v : Fin 1 → ℕ) t => v 0 + ∑ i, t i) k]
      nth_rw 3 [← (measurePreserving_eval (fun _ : Fin 1 => bern p) 0).map_eq]
      rw [integral_map .of_discrete .of_discrete]
      rfl
    have e3 : pr (iid (bern p) (n + 1)) (fun t => ∑ i, t i) k =
        pr (iid (bern p) (1 + n)) (fun t => ∑ i, t i) k := by
      rw [show n + 1 = 1 + n from Nat.add_comm _ _]
    rw [e3, e1, bern_integral]
    have e4 : pr (iid (bern p) n) (fun t => 0 + ∑ i, t i) k = (binomial n p).real {k} := by
      simp only [zero_add]; exact ih k
    rw [e4]
    rcases k with _ | k
    · have e5 : pr (iid (bern p) n) (fun t => 1 + ∑ i, t i) 0 = 0 := by
        have : (fun t : Fin n → ℕ => 1 + ∑ i, t i) ⁻¹' {0} = ∅ := by ext; simp
        rw [pr, this]; simp
      rw [e5, binomial_real_singleton, binomial_real_singleton]
      simp; ring
    · have e5 : pr (iid (bern p) n) (fun t => 1 + ∑ i, t i) (k + 1) = (binomial n p).real {k} := by
        rw [← ih k, pr, pr]
        congr 1
        ext t; simp; omega
      rw [e5, binomial_real_singleton, binomial_real_singleton, binomial_real_singleton,
        Nat.choose_succ_succ]
      push_cast
      rcases Nat.lt_or_ge k n with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
        rw [show k + d + 1 - k = d + 1 by omega, show k + d + 1 - (k + 1) = d by omega]
        simp only [Nat.succ_eq_add_one]
        ring
      · have h1 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h1, show n - k = 0 by omega]
        simp; ring

theorem HK_bern (p : I) (n : ℕ) : HK (bern p) n = Hbin n p := by
  unfold HK ent Hbin
  simp_rw [bern_total, binomial_real_singleton]
  refine tsum_eq_sum fun k hk => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
  simp

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- The mean of the Poisson law whose cells are nonempty with probability `p`. -/
theorem pois_param {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 < -log (1 - p) ∧ p ≤ -log (1 - p) ∧ 1 - exp (-(-log (1 - p))) = p ∧
      rdef (-log (1 - p)) = 1 - p / (-log (1 - p)) ∧ rdef (-log (1 - p)) ≤ p := by
  have hq : 0 < 1 - p := by linarith
  have h2 : p ≤ -log (1 - p) := by have := log_le_sub_one_of_pos hq; linarith
  have h3 : 1 - exp (-(-log (1 - p))) = p := by rw [neg_neg, exp_log hq]; ring
  have h4 : 0 < -log (1 - p) := h0.trans_le h2
  have h5 : rdef (-log (1 - p)) = 1 - p / (-log (1 - p)) := by rw [rdef, h3]
  refine ⟨h4, h2, h3, h5, ?_⟩
  have h6 : -log (1 - p) * (1 - p) ≤ p := by
    have := one_sub_inv_le_log_of_pos hq
    have h7 : -log (1 - p) ≤ (1 - p)⁻¹ - 1 := by linarith
    calc -log (1 - p) * (1 - p) ≤ ((1 - p)⁻¹ - 1) * (1 - p) :=
          mul_le_mul_of_nonneg_right h7 hq.le
      _ = p := by field_simp; ring
  rw [h5]
  have : 1 - p ≤ p / (-log (1 - p)) := by rw [le_div_iff₀ h4]; linarith
  linarith

theorem C_le_pois {r : ℝ≥0} (hr : 0 < r) :
    C α (occ (poissonMeasure r)) ≤ cap α (poissonMeasure r) + r * hb (rdef r) := by
  refine cap_le_of_J (bern_integrable _ _) (c := r) r.2 fun n hn => ?_
  refine csSup_le (J_nonempty _) ?_
  rintro _ ⟨P, hP, rfl⟩
  have h1 := pois_lower hr n P
  have h2 := info_le_J (pois_integrable r) P
  have h3 := J_le_cap (α := α) (pois_integrable r) n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h4 := HK_le (pois_integrable r) n (m := n * r) (by positivity) (by rw [pois_mean])
  linarith

/-- The finite-block enclosure of `ℓ`. -/
theorem finite_block (p : I) (h0 : 0 < (p:ℝ)) (h1 : (p:ℝ) < 1) {n : ℕ} (hn : 0 < n) :
    (J α (bern p) n - Hbin n p) / (n * -log (1 - p)) - hb (rdef (-log (1 - p))) ≤ ell α ∧
      ell α ≤ J α (bern p) n / (n * p) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨b1, b2⟩ := block_sandwich (α := α) (bern_integrable p _) hn
  constructor
  · obtain ⟨g1, g2, g3, g4, g5⟩ := pois_param h0 h1
    let r : ℝ≥0 := ⟨-log (1 - p), g1.le⟩
    have hr : 0 < r := g1
    have e : occ (poissonMeasure r) = p := Subtype.ext (by rw [pois_occ]; exact g3)
    have c1 := C_le_pois (α := α) hr
    have c2 := pois_cap_le (α := α) hr
    rw [e] at c1
    have hrr : (r:ℝ) = -log (1 - p) := rfl
    rw [hrr] at c1 c2
    rw [HK_bern] at b1
    unfold C at c1
    rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hn' g1)]
    have := mul_le_mul_of_nonneg_left (c1.trans (add_le_add_left c2 _)) hn'.le
    nlinarith
  · refine (ell_le h0).trans ?_
    rw [div_le_div_iff₀ h0 (mul_pos hn' h0)]
    unfold C
    nlinarith [mul_le_mul_of_nonneg_right b2 h0.le]

/-- Width of the enclosure at `p = 1/m`, `n = m²`. -/
theorem finite_width {m : ℕ} (hm : 2 ≤ m) (p : I) (hp : (p:ℝ) = 1 / m) :
    J α (bern p) (m ^ 2) / ((m ^ 2 : ℕ) * p) -
      ((J α (bern p) (m ^ 2) - Hbin (m ^ 2) p) / ((m ^ 2 : ℕ) * -log (1 - p)) -
        hb (rdef (-log (1 - p)))) ≤
      log (Fintype.card α) / m + hb (1 / m) + log (exp 1 * (m + 1)) / m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have h0 : 0 < (p:ℝ) := by rw [hp]; positivity
  have hhalf : (p:ℝ) ≤ 1/2 := by rw [hp]; exact one_div_le_one_div_of_le (by norm_num) hm'
  have h1 : (p:ℝ) < 1 := by linarith
  obtain ⟨g1, g2, g3, g4, g5⟩ := pois_param h0 h1
  set L := -log (1 - (p:ℝ)) with hL
  have hB : 0 ≤ log (Fintype.card α : ℝ) := log_natCast_nonneg _
  have a1 : hb (rdef L) ≤ hb (1 / m) := by
    rw [← hp]; exact hb_mono (rdef_nonneg g1) g5 hhalf
  have hnp : ((m ^ 2 : ℕ) : ℝ) * p = m := by rw [hp]; push_cast; field_simp
  have hN : (0:ℝ) < (m ^ 2 : ℕ) := by positivity
  have a2 : Hbin (m ^ 2) p ≤ log (exp 1 * (m + 1)) := by
    rw [← HK_bern]
    exact HK_le (bern_integrable p _) _ hm0 (by rw [bern_mean, hnp])
  have hl : 0 ≤ log (exp 1 * (m + 1)) := log_nonneg (by
    have := add_one_le_exp (1:ℝ); nlinarith)
  have a3 : Hbin (m ^ 2) p / ((m ^ 2 : ℕ) * L) ≤ log (exp 1 * (m + 1)) / m := by
    rw [div_le_div_iff₀ (mul_pos hN g1) hm0]
    have : (m:ℝ) ≤ (m ^ 2 : ℕ) * L := by rw [← hnp]; exact mul_le_mul_of_nonneg_left g2 hN.le
    calc Hbin (m ^ 2) p * m ≤ log (exp 1 * (m + 1)) * m := mul_le_mul_of_nonneg_right a2 hm0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left this hl
  have a4 : J α (bern p) (m ^ 2) ≤ m * log (Fintype.card α) := by
    have := J_le (α := α) (bern_integrable p (fun k => (k:ℝ))) (m ^ 2)
    rwa [bern_mean, hnp] at this
  have a5 : J α (bern p) (m ^ 2) / ((m ^ 2 : ℕ) * p) - J α (bern p) (m ^ 2) / ((m ^ 2 : ℕ) * L) =
      J α (bern p) (m ^ 2) / m * rdef L := by
    rw [g4, hnp]
    have : (m:ℝ) / ((m ^ 2 : ℕ) * L) = p / L := by
      rw [← hnp]; field_simp
    have h2 : J α (bern p) (m ^ 2) / ((m ^ 2 : ℕ) * L) = J α (bern p) (m ^ 2) / m * (p / L) := by
      rw [← this]; field_simp
    rw [h2]; ring
  have a6 : J α (bern p) (m ^ 2) / m * rdef L ≤ log (Fintype.card α) / m := by
    have h3 : J α (bern p) (m ^ 2) / m ≤ log (Fintype.card α) := by
      rw [div_le_iff₀ hm0]; linarith
    calc _ ≤ log (Fintype.card α) * (1 / m) :=
          mul_le_mul h3 (g5.trans_eq hp) (rdef_nonneg g1) hB
      _ = _ := by ring
  rw [sub_div]
  linarith

/-- A bound on the mutual information of a Poisson-copy channel with total mean `t`, uniform in the
number of cells and the prior, bounds `t ℓ`. -/
theorem horizon {t : ℝ≥0} (ht : 0 < t) {U : ℝ}
    (h : ∀ (n : ℕ), 0 < n → ∀ (P : Measure (Fin n → α)), IsProbabilityMeasure P →
      info P (iid (poissonMeasure (t / n)) n) copies ≤ U) : t * ell α ≤ U := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have key (n : ℕ) (hn : 0 < n) : t * (1 - rdef (t / n)) * ell α ≤ U + t * hb (rdef (t / n)) := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hr : 0 < t / (n:ℝ≥0) := div_pos ht (by exact_mod_cast hn)
    have hrr : ((t / (n:ℝ≥0) : ℝ≥0) : ℝ) = t / n := by push_cast; rfl
    have e1 : (n:ℝ) * (t / n) = t := by field_simp
    have hJ : J α (bern (occ (poissonMeasure (t / n)))) n ≤ U + t * hb (rdef (t / n)) := by
      refine csSup_le (J_nonempty _) ?_
      rintro _ ⟨P, hP, rfl⟩
      have h1 := pois_lower hr n P
      rw [hrr, e1] at h1
      linarith [h n hn P hP]
    have hp := pois_occ_pos hr
    have h2 := ell_le (α := α) hp
    rw [le_div_iff₀ hp] at h2
    have h3 := (block_sandwich (α := α) (bern_integrable (occ (poissonMeasure (t / n))) _) hn).2
    have h4 : (n:ℝ) * (occ (poissonMeasure (t / n)) : ℝ) = t * (1 - rdef (t / n)) := by
      rw [pois_occ, hrr, rdef]; field_simp; ring
    have h5 := mul_le_mul_of_nonneg_left h2 hn'.le
    unfold C at h5
    rw [← h4]
    nlinarith
  have h0 : Tendsto (fun n : ℕ => (t:ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hr0 : Tendsto (fun n : ℕ => rdef (t / n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn using
        rdef_nonneg (div_pos ht' (by exact_mod_cast hn))
    · filter_upwards [eventually_gt_atTop 0] with n hn using
        rdef_le_self (div_pos ht' (by exact_mod_cast hn))
  have hb0 : Tendsto (fun n : ℕ => hb (rdef (t / n))) atTop (𝓝 0) := by
    have := (binEntropy_continuous.tendsto 0).comp hr0
    rw [binEntropy_zero] at this
    rwa [hb_eq]
  have l1 : Tendsto (fun n : ℕ => t * (1 - rdef (t / n)) * ell α) atTop (𝓝 (t * ell α)) := by
    simpa using ((hr0.const_sub 1).const_mul (t:ℝ)).mul_const (ell α)
  have l2 : Tendsto (fun n : ℕ => U + t * hb (rdef (t / n))) atTop (𝓝 U) := by
    simpa using (hb0.const_mul (t:ℝ)).const_add U
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using key n hn

end InfoTheory.PaperProofs.QaryDeletion
end
