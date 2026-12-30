import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Omit
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Link
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Tail
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Family
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.FiniteSupport
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Threshold

/-!
# Exact capacity and support transition of geometric sticky channels

Statements printed in the paper.  Run lengths are indexed from zero (`r` stands for a run of length
`r + 1`).  `cap (log (m-1)) p` is the per-run capacity `sup_P (I(R;S) + log(m-1)) / E R` in nats for
an alphabet of size `m`; for `m = 2` it is `log 2` times the catalogued binary capacity
(`capacity_eq`).  No published theorem is assumed.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

/-- `κ_m = log(m-1)`. -/
noncomputable def kap (m : ℕ) : ℝ := Real.log ((m : ℝ) - 1)

lemma kap_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ kap m := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.log_nonneg (by linarith)

lemma exp_kap {m : ℕ} (hm : 2 ≤ m) : Real.exp (kap m) = (m : ℝ) - 1 := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.exp_log (by linarith)

lemma exp_neg_kap {m : ℕ} (hm : 2 ≤ m) : Real.exp (-kap m) = 1 / ((m : ℝ) - 1) := by
  rw [Real.exp_neg, exp_kap hm, one_div]

lemma kap_two : kap 2 = 0 := by unfold kap; norm_num

/-- **Attainment, uniqueness, optimality conditions and mass bounds.** -/
theorem foundations {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ∃ P : PosIntDist, IsOpt (kap m) p P ∧ (∀ P', IsOpt (kap m) p P' → P' = P) ∧
      (∀ r : ℕ, D (W p r) (out p P) ≤ ENNReal.ofReal (cap (kap m) p * ((r + 1 : ℕ) : ℝ) - kap m)) ∧
      (∀ r : ℕ, P.pmf r ≠ 0 →
        D (W p r) (out p P) = ENNReal.ofReal (cap (kap m) p * ((r + 1 : ℕ) : ℝ) - kap m)) ∧
      (∀ r : ℕ, P.pmf r ≤ Real.exp (kap m - cap (kap m) p * ((r + 1 : ℕ) : ℝ))) ∧
      0 < P.pmf 0 := by
  obtain ⟨P, hP⟩ := exists_opt h0 h1 (cap_pos h0 h1 (kap_nonneg hm))
  exact ⟨P, hP, fun P' h' => opt_unique h0 h1 h' hP, kkt_le h0 h1 hP, fun r hr => kkt_eq h0 h1 hP hr,
    fun r => opt_mass_le h0 h1 hP r, lt_of_lt_of_le (Real.exp_pos _) (opt_one_ge h0 h1 hP)⟩

/-- **Moment representation of the dual output.** -/
theorem moment_representation {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s : ℕ, ∫ x, x ^ s ∂μ = Real.exp (gfun p s - s * Real.binEntropy p)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 → 0 < ∫ x in Set.Iio δ, x ∂μ) ∧
      ∀ M ρ : ℝ, ∀ s : ℕ, ∑ r ∈ range (s + 1),
        (M / (1 - p) * ∫ x, ρ * x * ((ρ * x - p) / (1 - p)) ^ r ∂μ) * W p r s =
          M * Real.exp (gfun p (s + 1) - ((s + 1 : ℕ) : ℝ) * Real.binEntropy p) * ρ ^ (s + 1) := by
  obtain ⟨μ, H⟩ := dualData h0 h1
  exact ⟨μ, H.prob, H.supp, H.mom, fun δ d0 d1 => near_zero h0 h1 H d0 d1,
    fun M ρ s => H.Bin_out h1 M ρ s⟩

/-- **Exact capacity and support transition, for every alphabet size `m ≥ 2`.** -/
theorem phase_transition {m : ℕ} (hm : 2 ≤ m) :
    ∃ ps : ℝ, 0 < ps ∧ ps < 1 / 2 ∧ Psi ps = 1 / ((m : ℝ) - 1) ∧
      ∀ p : ℝ, 0 < p → p < 1 → ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧
        HasSum (fun s : ℕ => ((m : ℝ) - 1) *
          Real.exp (gfun p (s + 1) - ((s + 1 : ℕ) : ℝ) * Real.binEntropy p) * ρ ^ (s + 1)) 1 ∧
        cap (kap m) p ≤ -Real.log ρ / (1 - p) ∧
        ∃ P : PosIntDist, IsOpt (kap m) p P ∧ (∀ P', IsOpt (kap m) p P' → P' = P) ∧
          (p ≤ ps → cap (kap m) p = -Real.log ρ / (1 - p) ∧ (∀ r, 0 < P.pmf r) ∧
            (∀ s, out p P s = ((m : ℝ) - 1) *
              Real.exp (gfun p (s + 1) - ((s + 1 : ℕ) : ℝ) * Real.binEntropy p) * ρ ^ (s + 1)) ∧
            ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) ∧
              (∀ s : ℕ, ∫ x, x ^ s ∂μ = Real.exp (gfun p s - s * Real.binEntropy p)) ∧
              ∀ r, P.pmf r = ((m : ℝ) - 1) / (1 - p) *
                ∫ x, ρ * x * ((ρ * x - p) / (1 - p)) ^ r ∂μ) ∧
          (ps < p → cap (kap m) p < -Real.log ρ / (1 - p) ∧ {r | P.pmf r = 0}.Infinite) := by
  obtain ⟨ps, a1, a2, a3, a4⟩ := exists_threshold (kap m)
  refine ⟨ps, a1, a2, by rw [a3, exp_neg_kap hm], fun p h0 h1 => ?_⟩
  obtain ⟨ρ, ⟨⟨r0, r1⟩, hQ⟩, -⟩ := exists_unique_root h0 h1 (kap m)
  obtain ⟨P, hP, hu, -⟩ := foundations hm h0 h1
  refine ⟨ρ, ⟨r0, r1⟩, ?_, dual_upper h0 h1 r0 hQ, P, hP, hu, fun hp => ?_, fun hp => ?_⟩
  · have := hQ
    unfold Qd bfun at this
    rwa [exp_kap hm] at this
  · have hp2 : p < 1 / 2 := by linarith
    have h2 := (root_ge_iff h0 hp2 r0 r1 hQ).2 ((a4 p h0 hp2).2 hp)
    obtain ⟨hc, P', hP', hpos, hout, -⟩ := exact_capacity h0 h1 r0 r1 hQ h2
    obtain rfl := hu P' hP'
    obtain ⟨μ, H⟩ := dualData h0 h1
    have hB : P'.pmf = Bin p μ (Real.exp (kap m)) ρ := tri_inj h1 fun s => by
      rw [H.Bin_out h1]; exact hout s
    refine ⟨hc, hpos, fun s => ?_, μ, H.prob, H.supp, H.mom, fun r => ?_⟩
    · rw [hout s, Qd, exp_kap hm]; rfl
    · rw [hB, Bin, exp_kap hm]
  · have h2 : ρ < 2 * p := by
      rcases le_or_gt (1 / 2) p with h | h
      · linarith
      · by_contra hle
        have := (a4 p h0 h).1 ((root_ge_iff h0 h r0 r1 hQ).1 (not_lt.1 hle))
        linarith
    exact ⟨strict_loose h0 h1 (kap_nonneg hm) r0 hQ h2,
      infinite_omission h0 h1 (kap_nonneg hm) r0 r1 hQ h2 hP⟩

/-- **Binary corollary, in bits, for the entropy-difference definition of the capacity.** -/
theorem binary_exact_capacity : ∃ ps : ℝ, 0 < ps ∧ ps < 1 / 2 ∧ Psi ps = 1 ∧
    ∀ p : ℝ, 0 < p → p ≤ ps → ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧
      HasSum (fun s : ℕ =>
        Real.exp (gfun p (s + 1) - ((s + 1 : ℕ) : ℝ) * Real.binEntropy p) * ρ ^ (s + 1)) 1 ∧
      geometricDuplicationCapacity p = -Real.log ρ / ((1 - p) * Real.log 2) := by
  obtain ⟨ps, a1, a2, a3, a4⟩ := phase_transition (m := 2) le_rfl
  refine ⟨ps, a1, a2, by rw [a3]; norm_num, fun p h0 hp => ?_⟩
  have h1 : p < 1 := by linarith
  obtain ⟨ρ, hρ, hs, -, P, -, -, h2, -⟩ := a4 p h0 h1
  refine ⟨ρ, hρ, ?_, ?_⟩
  · refine hs.congr_fun fun s => ?_
    push_cast; ring
  · have := (h2 hp).1
    rw [kap_two] at this
    rw [capacity_eq h0 h1, this, div_div]

/-- The binary capacity is below one nat for every `p`. -/
lemma cap_zero_lt_one {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : cap 0 p < 1 := by
  set p' := min p (1 / 10) with hp'
  have a0 : 0 < p' := lt_min h0 (by norm_num)
  have a1 : p' ≤ 1 / 10 := min_le_right _ _
  obtain ⟨ρ, ⟨⟨r0, r1⟩, hQ⟩, -⟩ := exists_unique_root a0 (by linarith : p' < 1) 0
  have hg := (hasSum_geometric_of_lt_one r0.le r1).mul_left ρ
  have hle : 1 ≤ ρ * (1 - ρ)⁻¹ := by
    refine hasSum_le (fun s => ?_) hQ hg
    have := mul_le_mul_of_nonneg_right (ebfun_le a0 (by linarith : p' < 1) (s + 1))
      (pow_nonneg r0.le (s + 1))
    unfold Qd
    rw [Real.exp_zero]
    calc 1 * Real.exp (bfun p' (s + 1)) * ρ ^ (s + 1)
        = Real.exp (bfun p' (s + 1)) * ρ ^ (s + 1) := by ring
      _ ≤ 1 * ρ ^ (s + 1) := this
      _ = ρ * ρ ^ s := by ring
  have hρ : 1 / 2 ≤ ρ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)] at hle; linarith
  have h2 := dual_upper a0 (by linarith : p' < 1) r0 hQ
  have h3 : -Real.log ρ ≤ Real.log 2 := by
    have := Real.log_le_log (by norm_num) hρ
    rw [one_div, Real.log_inv] at this; linarith
  have h4 : -Real.log ρ / (1 - p') < 1 := by
    rw [div_lt_one (by linarith)]
    have := Real.log_two_lt_d9
    linarith
  exact ((cap_antitone a0 (min_le_left _ _) h1).trans h2).trans_lt h4

/-- **The binary optimal input has infinite support for every `p`.** -/
theorem binary_infinite_support {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {P : PosIntDist}
    (hP : IsOpt 0 p P) : (Function.support P.pmf).Infinite :=
  opt_infinite h0 h1 hP (cap_zero_lt_one h0 h1)

/-- **Finitely supported run-length laws suffice.** -/
theorem finite_support_capacity {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    cap (kap m) p =
      sSup {x | ∃ P : PosIntDist, (Function.support P.pmf).Finite ∧ x = rate (kap m) p P} :=
  cap_finite_support h0 h1 (kap_nonneg hm)

/-- **Capacity at a fixed output mean.**  For every output mean `t` at least the mean of the family
member with parameter `2p`, the largest information at that mean is the value of the family bound,
and it is attained by a law with full support. -/
theorem fixed_output_mean {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) {t : ℝ} (ht : nu p (2 * p) ≤ t) :
    ∃ ρ, 2 * p ≤ ρ ∧ ρ < 1 ∧ nu p ρ = t ∧
      (∀ ρ', 0 < ρ' → ρ' < 1 →
        Real.log (Zf p ρ) - t * Real.log ρ ≤ Real.log (Zf p ρ') - t * Real.log ρ') ∧
      (∃ P : PosIntDist, meanRunLen P / (1 - p) = t ∧ (∀ r, 0 < P.pmf r) ∧
        (∀ s, out p P s = Yl p ρ s) ∧
        (info p P).toReal = Real.log (Zf p ρ) - t * Real.log ρ) ∧
      ∀ P : PosIntDist, meanRunLen P / (1 - p) = t →
        (info p P).toReal ≤ Real.log (Zf p ρ) - t * Real.log ρ := by
  have h1' : p < 1 := by linarith
  obtain ⟨ρ, a, a1, rfl⟩ := nu_surj_from h0 h1' (by linarith : 0 < 2 * p) (by linarith) ht
  have a0 : 0 < ρ := by linarith
  obtain ⟨P, b1, b2, b3, b4, -⟩ := fixed_mean_exact h0 h1' a1 a
  exact ⟨ρ, a, a1, rfl, fun ρ' c0 c1 => family_gibbs h0 h1' a0 a1 c0 c1, ⟨P, b3, b1, b2, b4⟩,
    fun P' hP' => by rw [← hP']; exact family_bound h0 h1' a0 a1 P'⟩

/-- **The analytical upper bound is tight exactly up to the threshold.** -/
theorem analytical_bound {m : ℕ} (hm : 2 ≤ m) {ps : ℝ} (hs0 : 0 < ps) (hs1 : ps < 1 / 2)
    (hs : Psi ps = 1 / ((m : ℝ) - 1)) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    famSI (kap m) p = famB (kap m) p ∧ cap (kap m) p ≤ famB (kap m) p ∧
      (famB (kap m) p = cap (kap m) p ↔ p ≤ ps) ∧
      ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ HasSum (Qd (bfun p) ((m : ℝ) - 1) ρ) 1 ∧
        famB (kap m) p ≤ -Real.log ρ / (1 - p) ∧
        (1 / (1 - p) ≤ nu p ρ → famB (kap m) p = -Real.log ρ / (1 - p)) ∧
        (p ≤ ps → 1 / (1 - p) ≤ nu p ρ) := by
  obtain ⟨ρ, ⟨⟨r0, r1⟩, hQ⟩, -⟩ := exists_unique_root h0 h1 (kap m)
  obtain ⟨b1, b2, b3, b4, b5⟩ := famB_spec h0 h1 (kap_nonneg hm) r0 r1 hQ
  have key : 2 * p ≤ ρ ↔ p ≤ ps := by
    rcases le_or_gt (1 / 2) p with h | h
    · exact ⟨fun h2 => by linarith, fun h2 => by linarith⟩
    · rw [root_ge_iff h0 h r0 r1 hQ, exp_neg_kap hm, ← hs]
      constructor
      · intro h2
        by_contra hlt
        push_neg at hlt
        exact absurd h2 (not_le.2 (Psi_strictMono hs0 hlt h))
      · intro h2
        rcases h2.eq_or_lt with rfl | h2
        · exact le_rfl
        · exact (Psi_strictMono h0 h2 hs1).le
  refine ⟨famSI_eq h0 h1 _, b1, ⟨fun h => ?_, fun h => b4 (key.2 h)⟩, ρ, ⟨r0, r1⟩,
    by rw [← exp_kap hm]; exact hQ, b2, b3, fun h => root_admissible h0 h1 r1 (key.2 h)⟩
  by_contra hlt
  exact (b5 (not_le.1 fun h2 => hlt (key.1 h2))).ne' h

/-- **Bounds and asymptotics for the threshold.** -/
theorem threshold_size {ps : ℕ → ℝ}
    (h : ∀ m, 2 ≤ m → 0 < ps m ∧ ps m < 1 / 2 ∧ Psi (ps m) = 1 / ((m : ℝ) - 1)) :
    (∀ m : ℕ, 2 ≤ m → 1 / (2 * (m : ℝ)) ≤ ps m ∧
      ps m ≤ Real.exp (Real.binEntropy (ps m) / (1 - ps m)) / (2 * ((m : ℝ) - 1)) ∧
      ps m ≤ 2 / ((m : ℝ) - 1)) ∧
    Tendsto (fun m : ℕ => (m : ℝ) * ps m) atTop (𝓝 (1 / 2)) :=
  ⟨fun m hm => threshold_bounds (by exact_mod_cast (by omega : 1 < m)) (h m hm).1 (h m hm).2.1
    (h m hm).2.2, threshold_asymptotics h⟩

/-- **Zero mass at run length two**, from a finite certificate on each cell `[a k, a (k+1)]`. -/
theorem zero_mass_cover {n : ℕ} {a : ℕ → ℝ} (h0 : 0 < a 0) (hmono : Monotone a) (h1 : a n < 1)
    (hcert : ∀ k < n, ∃ (P₀ : PosIntDist) (U L M Ds : ℝ), 0 < P₀.pmf 0 ∧ cap 0 (a k) ≤ U ∧
      L ≤ rate 0 (a (k + 1)) P₀ ∧ 1 ≤ M ∧
      (∀ p ∈ Set.Icc (a k) (a (k + 1)), ∀ s, 1 ≤ s → W p 1 s / out p P₀ s ≤ M) ∧ 0 ≤ Ds ∧
      (∀ p ∈ Set.Icc (a k) (a (k + 1)), D (W p 1) (out p P₀) ≤ ENNReal.ofReal Ds) ∧
      M * (meanRunLen P₀ * (U - L)) ≤ 1 ∧
      Ds + 2 * √(M * (meanRunLen P₀ * (U - L))) < 2 * L) (hn : 0 < n) :
    ∀ p ∈ Set.Icc (a 0) (a n), ∀ P, IsOpt 0 p P → P.pmf 1 = 0 := by
  intro p hp P hP
  obtain ⟨k, hk, hpk⟩ : ∃ k < n, p ∈ Set.Icc (a k) (a (k + 1)) := by
    clear hcert h1
    induction n with
    | zero => omega
    | succ n ih =>
      rcases le_total (a n) p with h | h
      · exact ⟨n, by omega, h, hp.2⟩
      · rcases Nat.eq_zero_or_pos n with rfl | hn'
        · exact ⟨0, by omega, hp.1, h.trans (hmono (by omega))⟩
        · obtain ⟨k, hk, h2⟩ := ih hn' ⟨hp.1, h⟩
          exact ⟨k, by omega, h2⟩
  obtain ⟨P₀, U, L, M, Ds, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hcert k hk
  exact zero_mass_criterion (h0.trans_le (hmono (Nat.zero_le k))) ((hmono (by omega)).trans_lt h1) 1
    b1 b2 b3 b4 b5 b6 b7 b8 (by push_cast; linarith) p hpk P hP

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open Lean InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity in
run_cmd do
  for result in [
      ``dupRate_eq, ``capacity_eq, ``golden, ``info_antitone, ``rate_antitone, ``cap_antitone,
      ``exists_opt, ``opt_unique, ``kkt_le, ``kkt_eq, ``opt_mass_le, ``opt_one_ge, ``opt_infinite,
      ``cap_lower, ``foundations, ``cr_identity, ``bfun_row, ``row_entropy_bound,
      ``gfun_diff_nonneg, ``bfun_cm, ``hausdorff, ``dualData, ``near_zero, ``moment_representation,
      ``exists_unique_root, ``dual_upper, ``exact_capacity, ``Psi_strictMono, ``exists_threshold,
      ``cap_gt_log, ``strict_loose, ``infinite_omission, ``phase_transition,
      ``binary_exact_capacity,
      ``cap_zero_lt_one, ``binary_infinite_support, ``DualData.lower, ``DualData.row_le,
      ``DualData.row_div, ``DualData.shifted_pos, ``Bin_neg, ``root_ge_iff, ``divergence_transfer, ``deficit_div, ``zero_mass_criterion,
      ``tail_duality_upper, ``tail_duality_lower, ``zero_mass_cover,
      ``family_gibbs, ``family_bound, ``family_output_iff, ``fixed_mean_exact, ``nu_surj, ``famSI_eq,
      ``famB_spec, ``root_admissible, ``info_lsc, ``cap_finite_support, ``finite_support_capacity,
      ``fixed_output_mean, ``analytical_bound, ``threshold_bounds, ``threshold_asymptotics,
      ``threshold_size, ``short_run_condition
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
