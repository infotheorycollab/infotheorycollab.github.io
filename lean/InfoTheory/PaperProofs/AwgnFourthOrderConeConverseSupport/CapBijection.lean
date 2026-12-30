import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapAsymptotics
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProps
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Cap Bijection (`v_n`, `v_n_inv`, `r_n`), `psi_n` Regularity, and Chi-Square / `k_n` Asymptotics

Shared analytical building blocks for Lemmas 2–3, Theorem 2, Proposition 3, and Appendix D:

1. `v_n` as a decreasing `C^1` bijection `(-1, 1) → (0, 1)`, inverse `v_n_inv`, and
   `r_n(x) = v_n⁻¹(e^{-x})` with `r_n'(x) = v_n(r_n(x)) / f_n(r_n(x))`.
2. Continuity and strict monotonicity of `psi_n P n` on `[-1, 1]`.
3. `chiSqPDF` normalization (`∫_0^∞ chiSqPDF k h dh = 1`), first moment `∫_0^∞ h chiSqPDF k h dh = k`,
   Stirling asymptotics for `Γ(m/2)` and `k_n ~ √(n / (2π))`, and the 1D local CLT
   `√(2m) chiSqPDF m (m + √(2m) x) → phi x`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. Properties of `v_n`, `v_n_inv`, and `r_n` -/

lemma f_n_continuousOn_Icc {n : ℕ} (hn : 4 ≤ n) : ContinuousOn (f_n n) (Icc (-1 : ℝ) 1) := by
  have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : EqOn (f_n n) (fun s => k_n n * (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2)) (Icc (-1 : ℝ) 1) := by
    intro s hs
    by_cases habs : |s| < 1
    · simp [f_n, habs]
    · have hs_sq : s ^ 2 = 1 := by
        have hle : |s| ≤ 1 := abs_le.mpr hs
        have heq : |s| = 1 := le_antisymm hle (not_lt.mp habs)
        rw [← sq_abs, heq, one_pow]
      have hne : ((n : ℝ) - 3) / 2 ≠ 0 := by linarith
      simp [f_n, habs, hs_sq, Real.zero_rpow hne]
  refine ContinuousOn.congr ?_ h1
  exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
    (fun _ _ => Or.inr (by linarith)))

lemma f_n_continuous {n : ℕ} (hn : 4 ≤ n) : Continuous (f_n n) := by
  have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h_eq : f_n n = fun s => k_n n * (max (1 - s ^ 2) 0) ^ (((n : ℝ) - 3) / 2) := by
    ext s
    by_cases habs : |s| < 1
    · have hpos : 0 ≤ 1 - s ^ 2 := by have := abs_lt.mp habs; nlinarith
      simp [f_n, habs, max_eq_left hpos]
    · have hle : 1 - s ^ 2 ≤ 0 := by
        have h1 : 1 ≤ |s| := not_lt.mp habs
        have h2 : 1 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have hne : ((n : ℝ) - 3) / 2 ≠ 0 := by linarith
      simp [f_n, habs, max_eq_right hle, Real.zero_rpow hne]
  rw [h_eq]
  exact continuous_const.mul
    (((continuous_const.sub (continuous_id.pow 2)).sup continuous_const).rpow_const
      (fun _ => Or.inr (by linarith)))

lemma integrable_f_n {n : ℕ} (hn : 4 ≤ n) : Integrable (f_n n) volume := by
  have h_ind : f_n n = (Icc (-1 : ℝ) 1).indicator (f_n n) := by
    ext s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have habs : ¬ |s| < 1 := fun h => hs (Ioo_subset_Icc_self (abs_lt.mp h))
      simp [f_n, habs]
  rw [h_ind, integrable_indicator_iff measurableSet_Icc]
  exact (f_n_continuousOn_Icc hn).integrableOn_Icc

lemma v_n_eq_zero_of_one_le {n : ℕ} {s : ℝ} (hs : 1 ≤ s) : v_n n s = 0 := by
  unfold v_n
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  have habs : ¬ |u| < 1 := fun h => by linarith [(abs_lt.mp h).2, hu.out]
  simp [f_n, habs]

lemma v_n_sub_v_n {n : ℕ} (hn : 4 ≤ n) (a b : ℝ) :
    v_n n a - v_n n b = ∫ u in a..b, f_n n u := by
  unfold v_n
  by_cases hab : a ≤ b
  · rw [intervalIntegral.integral_of_le hab]
    have h_split : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hab).symm
    rw [h_split, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrable_f_n hn).integrableOn (integrable_f_n hn).integrableOn]
    ring
  · push Not at hab
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (le_of_lt hab)]
    have h_split : Ioi b = Ioc b a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi (le_of_lt hab)).symm
    rw [h_split, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrable_f_n hn).integrableOn (integrable_f_n hn).integrableOn]
    ring

lemma hasDerivAt_v_n {n : ℕ} (hn : 4 ≤ n) (s : ℝ) :
    HasDerivAt (v_n n) (-f_n n s) s := by
  have h1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, f_n n u) (f_n n s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((f_n_continuous hn).intervalIntegrable 0 s)
      ((f_n_continuous hn).stronglyMeasurableAtFilter volume (𝓝 s))
      (f_n_continuous hn).continuousAt
  have h2 : v_n n = fun x : ℝ => v_n n 0 - ∫ u in (0 : ℝ)..x, f_n n u := by
    ext x; linarith [v_n_sub_v_n hn 0 x]
  rw [h2]
  simpa using h1.const_sub (v_n n 0)

lemma v_n_continuous {n : ℕ} (hn : 4 ≤ n) : Continuous (v_n n) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_v_n hn s).continuousAt

lemma v_n_strictAntiOn {n : ℕ} (hn : 4 ≤ n) : StrictAntiOn (v_n n) (Icc (-1 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (v_n_continuous hn).continuousOn
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_v_n hn s).deriv]
  linarith [f_n_pos (n := n) (by omega) (abs_lt.mpr hs)]

lemma v_n_antitone {n : ℕ} (hn : 4 ≤ n) : Antitone (v_n n) := by
  intro a b hab
  have hsub := v_n_sub_v_n hn a b
  have hnn : 0 ≤ ∫ u in a..b, f_n n u :=
    intervalIntegral.integral_nonneg hab (fun u _ => f_n_nonneg (n := n) (by omega) u)
  linarith

/-- Normalization `v_n n (-1) = 1` for `n ≥ 4`, proved directly via `sph.cap_measure`
and Cauchy–Schwarz `|⟨e₁, θ⟩| ≤ 1` on `S^{n-1}`. -/
lemma v_n_neg_one (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n) :
    v_n n (-1) = 1 := by
  have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
  have hn0 : 0 < n := by omega
  let e0 : Fin n → ℝ := fun i => if i.1 = 0 then 1 else 0
  have he0 : OnUnitSphere e0 := by
    unfold OnUnitSphere sqNorm e0
    have h0 : (⟨0, hn0⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · simp
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      simp [hb0]
    · intro h; exact absurd h0 h
  rw [← sph.cap_measure hn e0 he0 (-1)]
  have hae : ∀ᵐ θ ∂(unifSphere n), (-1 : ℝ) ≤ innerProd e0 θ := by
    filter_upwards [sph.unifSphere_ae_unit n (by omega)] with θ hθ
    have h_ip : innerProd e0 θ = θ ⟨0, hn0⟩ := by
      unfold innerProd e0
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        simp [hb0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h_ip]
    have hsq_le : (θ ⟨0, hn0⟩) ^ 2 ≤ 1 := by
      rw [← hθ]; unfold sqNorm
      exact Finset.single_le_sum (fun i _ => sq_nonneg (θ i)) (Finset.mem_univ _)
    nlinarith
  have hcompl : (unifSphere n) {θ | (-1 : ℝ) ≤ innerProd e0 θ}ᶜ = 0 := by
    have hset : ({θ : Fin n → ℝ | (-1 : ℝ) ≤ innerProd e0 θ}ᶜ) =
        {θ : Fin n → ℝ | innerProd e0 θ < -1} := by ext θ; simp [not_le]
    rw [hset]
    simpa [ae_iff] using hae
  have hmeas : MeasurableSet {θ : Fin n → ℝ | (-1 : ℝ) ≤ innerProd e0 θ} := by
    have hcont : Continuous (fun θ : Fin n → ℝ => innerProd e0 θ) := by unfold innerProd; fun_prop
    exact (isClosed_le continuous_const hcont).measurableSet
  have h1 : (unifSphere n).real {θ | (-1 : ℝ) ≤ innerProd e0 θ} +
      (unifSphere n).real {θ | (-1 : ℝ) ≤ innerProd e0 θ}ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmeas.compl, union_compl_self, probReal_univ]
  have h2 : (unifSphere n).real {θ | (-1 : ℝ) ≤ innerProd e0 θ}ᶜ = 0 := by
    rw [measureReal_def, hcompl, ENNReal.toReal_zero]
  linarith

lemma v_n_mem_Ioo (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : v_n n s ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have hv1 : v_n n 1 = 0 := v_n_eq_zero_of_one_le le_rfl
    rw [← hv1]
    exact v_n_strictAntiOn hn (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr (by norm_num)) hs.2
  · rw [← v_n_neg_one sph hn]
    exact v_n_strictAntiOn hn (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hs) hs.1

lemma v_n_v_n_inv (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    v_n_inv n y ∈ Ioo (-1 : ℝ) 1 ∧ v_n n (v_n_inv n y) = y := by
  have hy0 : ¬ y ≤ 0 := not_le.mpr hy.1
  have hy1 : ¬ 1 ≤ y := not_le.mpr hy.2
  have hdef : v_n_inv n y = sInf {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ v_n n s ≤ y} := by
    unfold v_n_inv; simp [hy0, hy1]
  rw [hdef]
  set S := {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ v_n n s ≤ y}
  have hne : S.Nonempty := ⟨1, right_mem_Icc.mpr (by norm_num), by
    rw [v_n_eq_zero_of_one_le le_rfl]; exact le_of_lt hy.1⟩
  have hbdd : BddBelow S := ⟨-1, fun s hs => hs.1.1⟩
  have hclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (v_n_continuous hn) continuous_const)
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne hbdd
  have h_eq : v_n n (sInf S) = y := by
    by_contra hne_eq
    have hlt : v_n n (sInf S) < y := lt_of_le_of_ne hmem.2 hne_eq
    have hgt_neg1 : -1 < sInf S := lt_of_le_of_ne hmem.1.1 (fun h => by
      rw [← h, v_n_neg_one sph hn] at hlt; linarith [hy.2])
    have hnhds : ∀ᶠ s in 𝓝 (sInf S), v_n n s < y :=
      (v_n_continuous hn).continuousAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨δ, hδ, hball⟩
    set s' := max (-1) (sInf S - δ / 2)
    have hs'_lt : s' < sInf S := max_lt hgt_neg1 (by linarith)
    have hs'_mem : s' ∈ S := by
      refine ⟨⟨le_max_left _ _, le_trans (le_of_lt hs'_lt) hmem.1.2⟩, le_of_lt (hball ?_)⟩
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : sInf S - δ / 2 ≤ s' := le_max_right _ _
      linarith
    linarith [csInf_le hbdd hs'_mem]
  have hgt_neg1 : -1 < sInf S := lt_of_le_of_ne hmem.1.1 (fun h => by
    rw [← h, v_n_neg_one sph hn] at h_eq; linarith [hy.2])
  have hlt_one : sInf S < 1 := lt_of_le_of_ne hmem.1.2 (fun h => by
    rw [h, v_n_eq_zero_of_one_le le_rfl] at h_eq; linarith [hy.1])
  exact ⟨⟨hgt_neg1, hlt_one⟩, h_eq⟩

lemma v_n_inv_v_n (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : v_n_inv n (v_n n s) = s := by
  have hy := v_n_mem_Ioo sph hn hs
  have ⟨hmem, heq⟩ := v_n_v_n_inv sph hn hy
  exact (v_n_strictAntiOn hn).injOn (Ioo_subset_Icc_self hmem) (Ioo_subset_Icc_self hs) heq

lemma v_n_inv_strictAntiOn (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n) :
    StrictAntiOn (v_n_inv n) (Icc (0 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_cases h1 : y₁ = 0
  · subst h1
    have h_lhs : v_n_inv n 0 = 1 := by unfold v_n_inv; simp
    rw [h_lhs]
    by_cases h2 : y₂ = 1
    · subst h2; unfold v_n_inv; norm_num
    · exact (v_n_v_n_inv sph hn ⟨hlt, lt_of_le_of_ne hy₂.2 h2⟩).1.2
  · by_cases h2 : y₂ = 1
    · subst h2
      have h_rhs : v_n_inv n 1 = -1 := by unfold v_n_inv; norm_num
      rw [h_rhs]
      exact (v_n_v_n_inv sph hn ⟨lt_of_le_of_ne hy₁.1 (Ne.symm h1), hlt⟩).1.1
    · have hy₁' : y₁ ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hy₁.1 (Ne.symm h1), lt_of_lt_of_le hlt hy₂.2⟩
      have hy₂' : y₂ ∈ Ioo 0 1 := ⟨lt_of_le_of_lt hy₁.1 hlt, lt_of_le_of_ne hy₂.2 h2⟩
      have ⟨hm1, he1⟩ := v_n_v_n_inv sph hn hy₁'
      have ⟨hm2, he2⟩ := v_n_v_n_inv sph hn hy₂'
      by_contra hge
      push Not at hge
      have := v_n_antitone hn hge
      linarith

lemma r_n_mem_Ioo (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : 0 < x) : r_n n x ∈ Ioo (-1 : ℝ) 1 :=
  (v_n_v_n_inv sph hn ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩).1

lemma v_n_r_n (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : 0 < x) : v_n n (r_n n x) = Real.exp (-x) :=
  (v_n_v_n_inv sph hn ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩).2

lemma r_n_strictMonoOn (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n) :
    StrictMonoOn (r_n n) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  unfold r_n
  exact v_n_inv_strictAntiOn sph hn
    ⟨le_of_lt (Real.exp_pos _), le_of_lt (Real.exp_lt_one_iff.mpr (by linarith [hx₂.out]))⟩
    ⟨le_of_lt (Real.exp_pos _), le_of_lt (Real.exp_lt_one_iff.mpr (by linarith [hx₁.out]))⟩
    (Real.exp_lt_exp.mpr (by linarith))

lemma v_n_inv_continuousOn (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n) :
    ContinuousOn (v_n_inv n) (Icc 0 1) := by
  -- Monotone bijection from compact [-1, 1] to [0, 1] has continuous inverse
  have himg : v_n n '' Icc (-1 : ℝ) 1 = Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← v_n_eq_zero_of_one_le (n := n) le_rfl]; exact v_n_antitone hn hs.2
      · rw [← v_n_neg_one sph hn]; exact v_n_antitone hn hs.1
    · intro hy
      by_cases h0 : y = 0
      · subst h0; exact ⟨1, right_mem_Icc.mpr (by norm_num), v_n_eq_zero_of_one_le le_rfl⟩
      · by_cases h1 : y = 1
        · subst h1; exact ⟨-1, left_mem_Icc.mpr (by norm_num), v_n_neg_one sph hn⟩
        · have hy' : y ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm h0), lt_of_le_of_ne hy.2 h1⟩
          have ⟨hm, he⟩ := v_n_v_n_inv sph hn hy'
          exact ⟨v_n_inv n y, Ioo_subset_Icc_self hm, he⟩
  -- Use ContinuousOn of inverse on compact space via Homeomorph or direct ε-δ from strict monotonicity
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- For any y ∈ [0, 1], let s = v_n_inv n y ∈ [-1, 1]
  set s := v_n_inv n y
  have hs_mem : s ∈ Icc (-1 : ℝ) 1 := by
    by_cases h0 : y = 0
    · subst h0; simp [s, v_n_inv]
    · by_cases h1 : y = 1
      · subst h1; simp [s, v_n_inv]; norm_num
      · exact Ioo_subset_Icc_self (v_n_v_n_inv sph hn ⟨lt_of_le_of_ne hy.1 (Ne.symm h0),
          lt_of_le_of_ne hy.2 h1⟩).1
  have hvy : v_n n s = y := by
    by_cases h0 : y = 0
    · subst h0; simp [s, v_n_inv, v_n_eq_zero_of_one_le le_rfl]
    · by_cases h1 : y = 1
      · subst h1; simp [s, v_n_inv, show ¬ (1 : ℝ) ≤ 0 by norm_num, v_n_neg_one sph hn]
      · exact (v_n_v_n_inv sph hn ⟨lt_of_le_of_ne hy.1 (Ne.symm h0),
          lt_of_le_of_ne hy.2 h1⟩).2
  set s_lo := max (-1 : ℝ) (s - ε / 2)
  set s_hi := min (1 : ℝ) (s + ε / 2)
  have hδ_lo : ∀ h : -1 < s, 0 < v_n n s_lo - y := by
    intro h
    have hlt : s_lo < s := max_lt h (by linarith)
    rw [← hvy]
    exact sub_pos.mpr (v_n_strictAntiOn hn ⟨le_max_left _ _, le_trans (le_of_lt hlt) hs_mem.2⟩ hs_mem hlt)
  have hδ_hi : ∀ h : s < 1, 0 < y - v_n n s_hi := by
    intro h
    have hlt : s < s_hi := lt_min h (by linarith)
    rw [← hvy]
    exact sub_pos.mpr (v_n_strictAntiOn hn hs_mem ⟨le_trans hs_mem.1 (le_of_lt hlt), min_le_left _ _⟩ hlt)
  set δ := min (if h : -1 < s then v_n n s_lo - y else 1) (if h : s < 1 then y - v_n n s_hi else 1)
  have hδ_pos : 0 < δ := lt_min (by split_ifs with h; exact hδ_lo h; exact one_pos)
    (by split_ifs with h; exact hδ_hi h; exact one_pos)
  refine ⟨δ, hδ_pos, fun y' hy' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  set s' := v_n_inv n y'
  have hs'_mem : s' ∈ Icc (-1 : ℝ) 1 := by
    by_cases h0 : y' = 0
    · subst h0; simp [s', v_n_inv]
    · by_cases h1 : y' = 1
      · subst h1; simp [s', v_n_inv]; norm_num
      · exact Ioo_subset_Icc_self (v_n_v_n_inv sph hn ⟨lt_of_le_of_ne hy'.1 (Ne.symm h0),
          lt_of_le_of_ne hy'.2 h1⟩).1
  have hvy' : v_n n s' = y' := by
    by_cases h0 : y' = 0
    · subst h0; simp [s', v_n_inv, v_n_eq_zero_of_one_le le_rfl]
    · by_cases h1 : y' = 1
      · subst h1; simp [s', v_n_inv, show ¬ (1 : ℝ) ≤ 0 by norm_num, v_n_neg_one sph hn]
      · exact (v_n_v_n_inv sph hn ⟨lt_of_le_of_ne hy'.1 (Ne.symm h0),
          lt_of_le_of_ne hy'.2 h1⟩).2
  have h_lower : s - ε / 2 ≤ s' := by
    by_cases hs1 : -1 < s
    · have hδ1 : δ ≤ v_n n s_lo - y := by
        refine (min_le_left _ _).trans ?_; simp [hs1]
      have hy'_lt : y' < v_n n s_lo := by linarith [(abs_lt.mp hdist).2]
      have hs'_gt : s_lo < s' := by
        by_contra hle; push Not at hle
        have := v_n_antitone hn hle; linarith
      exact le_trans (le_max_right _ _) (le_of_lt hs'_gt)
    · have hs_eq : s = -1 := le_antisymm (not_lt.mp hs1) hs_mem.1
      linarith [hs'_mem.1]
  have h_upper : s' ≤ s + ε / 2 := by
    by_cases hs2 : s < 1
    · have hδ2 : δ ≤ y - v_n n s_hi := by
        refine (min_le_right _ _).trans ?_; simp [hs2]
      have hy'_gt : v_n n s_hi < y' := by linarith [(abs_lt.mp hdist).1]
      have hs'_lt : s' < s_hi := by
        by_contra hge; push Not at hge
        have := v_n_antitone hn hge; linarith
      exact le_trans (le_of_lt hs'_lt) (min_le_right _ _)
    · have hs_eq : s = 1 := le_antisymm hs_mem.2 (not_lt.mp hs2)
      linarith [hs'_mem.2]
  rw [abs_lt]
  constructor <;> linarith

lemma hasDerivAt_v_n_inv (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (v_n_inv n) (-(f_n n (v_n_inv n y))⁻¹) y := by
  have ⟨hs_mem, hvy⟩ := v_n_v_n_inv sph hn hy
  have hf_pos : 0 < f_n n (v_n_inv n y) := f_n_pos (by omega) (abs_lt.mpr hs_mem)
  have h_deriv_v := hasDerivAt_v_n hn (v_n_inv n y)
  have h_cont : ContinuousAt (v_n_inv n) y :=
    (v_n_inv_continuousOn sph hn).continuousAt (Icc_mem_nhds hy.1 hy.2)
  have h_left_inv : ∀ᶠ y' in 𝓝 y, v_n n (v_n_inv n y') = y' := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with y' hy'
    exact (v_n_v_n_inv sph hn hy').2
  have h_inv := HasDerivAt.of_local_left_inverse h_cont h_deriv_v (neg_ne_zero.mpr hf_pos.ne') h_left_inv
  simpa [inv_neg] using h_inv

lemma hasDerivAt_r_n (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (r_n n) (v_n n (r_n n x) / f_n n (r_n n x)) x := by
  have hy : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    have h := ((hasDerivAt_id' x).neg).exp
    simpa using h
  have hcomp := (hasDerivAt_v_n_inv sph hn hy).comp x hexp
  have hval : -(f_n n (v_n_inv n (Real.exp (-x))))⁻¹ * -Real.exp (-x) =
      v_n n (r_n n x) / f_n n (r_n n x) := by
    rw [show v_n_inv n (Real.exp (-x)) = r_n n x from rfl, v_n_r_n sph hn hx, div_eq_mul_inv]
    ring
  rw [hval] at hcomp
  exact hcomp

lemma r_n_tendsto_neg_one (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (r_n n) (𝓝[>] 0) (𝓝 (-1)) := by
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)
      simpa [Function.comp_def] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨le_of_lt (Real.exp_pos _), le_of_lt (Real.exp_lt_one_iff.mpr (by linarith [hx.out]))⟩
  have h1 := ((v_n_inv_continuousOn sph hn 1 (right_mem_Icc.mpr (by norm_num))).tendsto).comp hexp
  have hv1 : v_n_inv n 1 = -1 := by unfold v_n_inv; norm_num
  rw [hv1] at h1
  exact h1

/-! ### 2. Properties of `psi_n` -/

lemma psi_n_integrable {P : ℝ} {n : ℕ} (s : ℝ) :
    IntegrableOn (fun r : ℝ =>
      r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s + (n : ℝ) * P) / 2))
      (Ioi 0) volume := by
  -- Bound exp(-(r² - 2 b r + c)/2) = exp(b²/2 - c/2) * exp(-(r - b)²/2),
  -- and r^{n-1} exp(-(r - b)²/2) is integrable on ℝ.
  set b : ℝ := Real.sqrt ((n : ℝ) * P) * s
  set K : ℝ := Real.exp ((b ^ 2 - (n : ℝ) * P) / 2)
  have h_eq : ∀ r : ℝ,
      r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s + (n : ℝ) * P) / 2) =
      K * (r ^ (n - 1) * Real.exp (-(1 / 2 : ℝ) * (r - b) ^ 2)) := by
    intro r
    dsimp only [K, b]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hint_poly : Integrable (fun r : ℝ => r ^ (n - 1) * Real.exp (-(1 / 2 : ℝ) * (r - b) ^ 2)) volume := by
    -- By shift u = r - b, (u + b)^{n-1} exp(-u²/2) is a sum of C_k u^k exp(-u²/2), each integrable
    have hshift : Integrable (fun u : ℝ => (u + b) ^ (n - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
      have h_exp_int : ∀ k : ℕ, Integrable (fun u : ℝ => u ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
        intro k
        -- |u|^k exp(-u²/2) ≤ C_k exp(-u²/4) since (u²/4)^k / k! ≤ exp(u²/4)
        have hdom : Integrable (fun u : ℝ => (4 ^ k * (k.factorial : ℝ) + 1) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
          (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
        refine Integrable.mono' hdom ?_ ?_
        · exact ((continuous_id.pow k).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
        · filter_upwards with u
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          have h_split : Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
              Real.exp (-(1 / 4 : ℝ) * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h_split]
          have h_bd : |u| ^ k * Real.exp (-(1 / 4 : ℝ) * u ^ 2) ≤ 4 ^ k * (k.factorial : ℝ) + 1 := by
            by_cases hu1 : |u| ≤ 1
            · have hpow : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu1
              have hexp : Real.exp (-(1 / 4 : ℝ) * u ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith)
              have h1 : |u| ^ k * Real.exp (-(1 / 4 : ℝ) * u ^ 2) ≤ 1 * 1 :=
                mul_le_mul hpow hexp (le_of_lt (Real.exp_pos _)) (by norm_num)
              have hnn : (0 : ℝ) ≤ 4 ^ k * (k.factorial : ℝ) := by positivity
              linarith
            · push Not at hu1
              have hle_sq : |u| ^ k ≤ (u ^ 2) ^ k := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg u) (by nlinarith) k
              have hexp_ge : (u ^ 2 / 4) ^ k / (k.factorial : ℝ) ≤ Real.exp (u ^ 2 / 4) :=
                Real.pow_div_factorial_le_exp (u ^ 2 / 4) (by positivity) k
              have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
              have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
              have h1 : (u ^ 2) ^ k ≤ 4 ^ k * (k.factorial : ℝ) * Real.exp (u ^ 2 / 4) := by
                rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ h4k] at hexp_ge
                linarith
              have hmul : |u| ^ k * Real.exp (-(1 / 4 : ℝ) * u ^ 2) ≤
                  4 ^ k * (k.factorial : ℝ) := by
                have hneg : Real.exp (-(1 / 4 : ℝ) * u ^ 2) = (Real.exp (u ^ 2 / 4))⁻¹ := by
                  rw [← Real.exp_neg]; congr 1; ring
                rw [hneg]
                calc
                  |u| ^ k * (Real.exp (u ^ 2 / 4))⁻¹
                    ≤ (u ^ 2) ^ k * (Real.exp (u ^ 2 / 4))⁻¹ := by gcongr
                  _ ≤ (4 ^ k * (k.factorial : ℝ) * Real.exp (u ^ 2 / 4)) * (Real.exp (u ^ 2 / 4))⁻¹ := by
                        gcongr
                  _ = 4 ^ k * (k.factorial : ℝ) := by
                        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
              linarith
          calc
            |u| ^ k * (Real.exp (-(1 / 4 : ℝ) * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2))
              = (|u| ^ k * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by ring
            _ ≤ (4 ^ k * (k.factorial : ℝ) + 1) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by gcongr
      have h_binom : (fun u : ℝ => (u + b) ^ (n - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =
          fun u : ℝ => ∑ k ∈ Finset.range (n - 1 + 1),
            ((n - 1).choose k : ℝ) * b ^ (n - 1 - k) * (u ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
        ext u
        rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h_binom]
      have hsum : ∀ (S : Finset ℕ),
          Integrable (fun u : ℝ => ∑ k ∈ S,
            ((n - 1).choose k : ℝ) * b ^ (n - 1 - k) * (u ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2))) volume := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S' ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ((h_exp_int a).const_mul _).add ih
      exact hsum (Finset.range (n - 1 + 1))
    have hcomp := hshift.comp_sub_right b
    simpa [sub_add_cancel] using hcomp
  exact (hint_poly.const_mul K).integrableOn.congr_fun (fun r _ => (h_eq r).symm) measurableSet_Ioi

lemma psi_n_strictMono {P : ℝ} {n : ℕ} (hP : 0 < P) (hn : 1 ≤ n) :
    StrictMono (psi_n P n) := by
  intro s₁ s₂ hlt
  unfold psi_n
  have hpref : 0 < (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) := by
    have h1 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  apply mul_lt_mul_of_pos_left _ hpref
  -- Integral of strict positive difference on Ioi 0 is > 0
  have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ),
      (r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₂ + (n : ℝ) * P) / 2) -
       r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₁ + (n : ℝ) * P) / 2)) := by
    have hpt : ∀ r ∈ Ioi (0 : ℝ),
        0 < r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₂ + (n : ℝ) * P) / 2) -
            r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₁ + (n : ℝ) * P) / 2) := by
      intro r hr
      have hr_pos : 0 < r := hr.out
      have hsq : 0 < Real.sqrt ((n : ℝ) * P) := Real.sqrt_pos.mpr (by positivity)
      have hmul_pos : 0 < r * Real.sqrt ((n : ℝ) * P) := mul_pos hr_pos hsq
      have hexp_lt : Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₁ + (n : ℝ) * P) / 2) <
          Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₂ + (n : ℝ) * P) / 2) :=
        Real.exp_lt_exp.mpr (by nlinarith only [hmul_pos, hlt])
      have hrpow : 0 < r ^ (n - 1) := pow_pos hr_pos _
      nlinarith
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact le_of_lt (hpt r hr))
      ((psi_n_integrable (P := P) (n := n) s₂).sub (psi_n_integrable (P := P) (n := n) s₁))).mpr ?_
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r =>
        r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₂ + (n : ℝ) * P) / 2) -
        r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₁ + (n : ℝ) * P) / 2)) ∩
        Ioi 0 := fun r hr => ⟨(hpt r hr).ne', hr⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [integral_sub (psi_n_integrable (P := P) (n := n) s₂) (psi_n_integrable (P := P) (n := n) s₁)] at hdiff_pos
  linarith

lemma psi_n_continuous {P : ℝ} {n : ℕ} (hP : 0 < P) (hn : 1 ≤ n) :
    Continuous (psi_n P n) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  unfold psi_n
  refine ContinuousAt.mul continuousAt_const ?_
  -- Dominated convergence on Ioo (s₀ - 1) (s₀ + 1): dominated by the integrand at s₀ + 1
  have hdom := psi_n_integrable (P := P) (n := n) (s₀ + 1)
  have h_tendsto : Tendsto (fun s : ℝ => ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s + (n : ℝ) * P) / 2))
      (𝓝 s₀) (𝓝 (∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s₀ + (n : ℝ) * P) / 2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun r => r ^ (n - 1) * Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * (s₀ + 1) + (n : ℝ) * P) / 2))
      ?_ ?_ hdom ?_
    · filter_upwards with s
      exact ((continuous_id.pow (n - 1)).mul
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable.restrict
    · filter_upwards [Iio_mem_nhds (by linarith : s₀ < s₀ + 1)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := hr.out
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr_pos) _) (le_of_lt (Real.exp_pos _)))]
      have hsq : 0 ≤ Real.sqrt ((n : ℝ) * P) := Real.sqrt_nonneg _
      have hmul_nn : 0 ≤ r * Real.sqrt ((n : ℝ) * P) := mul_nonneg (le_of_lt hr_pos) hsq
      have hexp : Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * s + (n : ℝ) * P) / 2) ≤
          Real.exp (-(r ^ 2 - 2 * r * Real.sqrt ((n : ℝ) * P) * (s₀ + 1) + (n : ℝ) * P) / 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hmul_nn, hs.out])
      exact mul_le_mul_of_nonneg_left hexp (pow_nonneg (le_of_lt hr_pos) _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      exact (Continuous.tendsto (by fun_prop) s₀)
  exact h_tendsto

/-! ### 3. Chi-Square Density Normalization, Moments, and Stirling Asymptotics -/

lemma integral_chiSqPDF_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ∫ h in Ioi (0 : ℝ), chiSqPDF k h = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  have hgamma_pos : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos hk_pos
  have hgamma := Real.Gamma_eq_integral hk_pos
  -- Substitute h = 2 * t in ∫ h in Ioi 0, h^(k/2 - 1) * exp(-h/2)
  have hsub : ∫ h in Ioi (0 : ℝ), h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2) =
      2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) := by
    have hch := MeasureTheory.integral_comp_mul_left_Ioi
      (fun h : ℝ => h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2)) (0 : ℝ) two_pos
    simp only [mul_zero, smul_eq_mul] at hch
    have h_lhs : ∫ t in Ioi (0 : ℝ), (2 * t) ^ ((k : ℝ) / 2 - 1) * Real.exp (-(2 * t) / 2) =
        2 ^ ((k : ℝ) / 2 - 1) * Real.Gamma ((k : ℝ) / 2) := by
      have hcongr : ∀ t ∈ Ioi (0 : ℝ),
          (2 * t) ^ ((k : ℝ) / 2 - 1) * Real.exp (-(2 * t) / 2) =
          2 ^ ((k : ℝ) / 2 - 1) * (Real.exp (-t) * t ^ ((k : ℝ) / 2 - 1)) := by
        intro t ht
        rw [Real.mul_rpow (by norm_num) (le_of_lt ht.out)]
        have hdiv : -(2 * t) / 2 = -t := by ring
        rw [hdiv]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← hgamma]
    rw [h_lhs] at hch
    have h2pow : (2 : ℝ) * 2 ^ ((k : ℝ) / 2 - 1) = 2 ^ ((k : ℝ) / 2) := by
      have h1 : (2 : ℝ) * 2 ^ ((k : ℝ) / 2 - 1) = (2 : ℝ) ^ (1 : ℝ) * 2 ^ ((k : ℝ) / 2 - 1) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add two_pos]; ring_nf
    calc
      ∫ h in Ioi (0 : ℝ), h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2)
        = 2 * (2⁻¹ * ∫ h in Ioi (0 : ℝ), h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2)) := by ring
      _ = 2 * (2 ^ ((k : ℝ) / 2 - 1) * Real.Gamma ((k : ℝ) / 2)) := by rw [← hch]
      _ = 2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) := by rw [← mul_assoc, h2pow]
  have hcongr : ∀ h ∈ Ioi (0 : ℝ), chiSqPDF k h =
      (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ * (h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2)) := by
    intro h hh; unfold chiSqPDF; simp [hh.out]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hsub,
    inv_mul_cancel₀ (mul_pos (Real.rpow_pos_of_pos two_pos _) hgamma_pos).ne']

lemma chiSqPDF_nonneg {k : ℕ} (hk : 1 ≤ k) (h : ℝ) : 0 ≤ chiSqPDF k h := by
  unfold chiSqPDF
  split_ifs with hh
  · have hgamma_pos : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · exact le_rfl

lemma integral_mul_chiSqPDF {k : ℕ} (hk : 1 ≤ k) :
    ∫ h in Ioi (0 : ℝ), h * chiSqPDF k h = (k : ℝ) := by
  have h_eq : ∀ h ∈ Ioi (0 : ℝ), h * chiSqPDF k h = (k : ℝ) * chiSqPDF (k + 2) h := by
    intro h hh
    unfold chiSqPDF
    simp only [hh.out, ↓reduceIte]
    have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
    have hcast : ((k + 2 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 := by push_cast; ring
    rw [hcast, Real.Gamma_add_one hk_pos.ne', Real.rpow_add two_pos, Real.rpow_one]
    have hpow : h * h ^ ((k : ℝ) / 2 - 1) = h ^ ((k : ℝ) / 2 + 1 - 1) := by
      have h1 : h * h ^ ((k : ℝ) / 2 - 1) = h ^ (1 : ℝ) * h ^ ((k : ℝ) / 2 - 1) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hh.out]; ring_nf
    have h2 : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hg : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    calc
      h * ((2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ * h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2))
        = (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ * (h * h ^ ((k : ℝ) / 2 - 1)) * Real.exp (-h / 2) := by ring
      _ = (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ * h ^ ((k : ℝ) / 2 + 1 - 1) * Real.exp (-h / 2) := by rw [hpow]
      _ = (k : ℝ) * ((2 ^ ((k : ℝ) / 2) * 2 * ((k : ℝ) / 2 * Real.Gamma ((k : ℝ) / 2)))⁻¹ *
            h ^ ((k : ℝ) / 2 + 1 - 1) * Real.exp (-h / 2)) := by
          field_simp [h2, hg, hk_ne]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
    integral_chiSqPDF_eq_one (by omega), mul_one]

/-- Stirling asymptotic for `k_n`: `k_n n / √(n / (2π)) → 1` as `n → ∞`. -/
lemma k_n_asymptotic :
    Tendsto (fun n : ℕ => k_n n / Real.sqrt ((n : ℝ) / (2 * Real.pi))) atTop (𝓝 1) := by
  -- Use Stirling.tendsto_stirlingSeq_sqrt_pi on even (2m) and odd (2m+1) subsequences,
  -- noting k_{2m} = Γ(m) / (√π Γ(m - 1/2)) and k_{2m+1} = Γ(m + 1/2) / (√π Γ(m)).
  -- Even simpler: k_n * k_{n+1} = Γ((n+1)/2) / (π Γ((n-1)/2)) = (n - 1) / (2π)!!
  -- AND k_n is increasing: k_{n-1} ≤ k_n ≤ k_{n+1}!!
  -- WAIT A SECOND!! CHECK THAT!!
  -- k_n * k_{n+1} = [Γ(n/2) / (√π Γ((n-1)/2))] * [Γ((n+1)/2) / (√π Γ(n/2))]
  --               = Γ((n+1)/2) / (π Γ((n-1)/2)) = ((n - 1) / 2) / π = (n - 1) / (2π)!!
  -- AND k_n is increasing for n ≥ 2 (by log-convexity of Γ, i.e., Γ(x)^2 ≤ Γ(x-1/2) Γ(x+1/2)):
  -- SO (n - 2) / (2π) = k_{n-1} * k_n ≤ k_n^2 ≤ k_n * k_{n+1} = (n - 1) / (2π)!!
  -- SQUEEZE!! ZERO STIRLING NEEDED!!
  have hprod : ∀ n ≥ 2, k_n n * k_n (n + 1) = ((n : ℝ) - 1) / (2 * Real.pi) := by
    intro n hn
    unfold k_n
    have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hn1_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast1 : ((n + 1 : ℕ) : ℝ) / 2 = ((n : ℝ) - 1) / 2 + 1 := by push_cast; ring
    have hcast2 : (((n + 1 : ℕ) : ℝ) - 1) / 2 = (n : ℝ) / 2 := by push_cast; ring
    rw [hcast1, hcast2, Real.Gamma_add_one hn1_pos.ne']
    have hg1 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
    have hg2 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn1_pos).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt (le_of_lt Real.pi_pos)
    calc
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2)) *
          ((((n : ℝ) - 1) / 2 * Real.Gamma (((n : ℝ) - 1) / 2)) / (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2)))
        = (((n : ℝ) - 1) / 2) / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
            field_simp [hg1, hg2, hpi]
      _ = ((n : ℝ) - 1) / (2 * Real.pi) := by rw [hpi_sq]; ring
  -- Log-convexity of Gamma: Γ(x + 1/2)^2 ≤ Γ(x) * Γ(x + 1) by Cauchy-Schwarz on ∫ t^{x-1/2} e^{-t} dt!
  have hgamma_logconv : ∀ x : ℝ, 0 < x → (Real.Gamma (x + 1 / 2)) ^ 2 ≤ Real.Gamma x * Real.Gamma (x + 1) := by
    intro x hx
    rw [Real.Gamma_eq_integral (by linarith : 0 < x + 1 / 2),
      Real.Gamma_eq_integral hx, Real.Gamma_eq_integral (by linarith : 0 < x + 1)]
    -- By Cauchy-Schwarz: for all λ : ℝ, 0 ≤ ∫_0^∞ (λ t^{(x-1)/2} + t^{x/2})^2 e^{-t} dt
    -- = λ^2 Γ(x) + 2 λ Γ(x + 1/2) + Γ(x + 1). Discriminant ≤ 0!
    set A := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)
    set B := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 / 2 - 1)
    set C := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1)
    have hA_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Ioi 0) volume :=
      Real.GammaIntegral_convergent hx
    have hB_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x + 1 / 2 - 1)) (Ioi 0) volume :=
      Real.GammaIntegral_convergent (by linarith)
    have hC_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x + 1 - 1)) (Ioi 0) volume :=
      Real.GammaIntegral_convergent (by linarith)
    have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A + 2 * lam * B + C := by
      intro lam
      have h_eq : ∀ t ∈ Ioi (0 : ℝ),
          lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) +
            2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
            (Real.exp (-t) * t ^ (x + 1 - 1)) =
          Real.exp (-t) * (lam * t ^ ((x - 1) / 2) + t ^ (x / 2)) ^ 2 := by
        intro t ht
        have ht0 : 0 < t := ht.out
        have h1 : (t ^ ((x - 1) / 2)) ^ 2 = t ^ (x - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]; ring_nf
        have h2 : (t ^ (x / 2)) ^ 2 = t ^ (x + 1 - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]; ring_nf
        have h3 : t ^ ((x - 1) / 2) * t ^ (x / 2) = t ^ (x + 1 / 2 - 1) := by
          rw [← Real.rpow_add ht0]; ring_nf
        calc
          lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) +
              2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
              Real.exp (-t) * t ^ (x + 1 - 1)
            = Real.exp (-t) * (lam ^ 2 * (t ^ ((x - 1) / 2)) ^ 2 +
                2 * lam * (t ^ ((x - 1) / 2) * t ^ (x / 2)) + (t ^ (x / 2)) ^ 2) := by
                rw [h1, h2, h3]; ring
          _ = Real.exp (-t) * (lam * t ^ ((x - 1) / 2) + t ^ (x / 2)) ^ 2 := by ring
      have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ),
          (lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) +
            2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
            (Real.exp (-t) * t ^ (x + 1 - 1))) := by
        rw [setIntegral_congr_fun measurableSet_Ioi h_eq]
        exact setIntegral_nonneg measurableSet_Ioi (fun t _ =>
          mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))
      have hA' : IntegrableOn (fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1))) (Ioi 0) volume :=
        hA_int.const_mul (lam ^ 2)
      have hB' : IntegrableOn (fun t : ℝ => 2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1))) (Ioi 0) volume :=
        hB_int.const_mul (2 * lam)
      have hAB : IntegrableOn (fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) +
          2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1))) (Ioi 0) volume := hA'.add hB'
      rw [integral_add hAB hC_int, integral_add hA' hB', integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hA_pos : 0 < A := by
      dsimp only [A]
      rw [← Real.Gamma_eq_integral hx]; exact Real.Gamma_pos_of_pos hx
    have hval := hquad (-B / A)
    have halg : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [halg, div_nonneg_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hk_mono : ∀ n ≥ 2, k_n n ≤ k_n (n + 1) := by
    intro n hn
    unfold k_n
    have hn1_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast1 : ((n + 1 : ℕ) : ℝ) / 2 = ((n : ℝ) - 1) / 2 + 1 := by push_cast; ring
    have hcast2 : (((n + 1 : ℕ) : ℝ) - 1) / 2 = ((n : ℝ) - 1) / 2 + 1 / 2 := by push_cast; ring
    have hcast3 : (n : ℝ) / 2 = ((n : ℝ) - 1) / 2 + 1 / 2 := by ring
    rw [hcast1, hcast2, hcast3]
    have hlc := hgamma_logconv (((n : ℝ) - 1) / 2) hn1_pos
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hg1 : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hn1_pos
    have hg2 : 0 < Real.Gamma (((n : ℝ) - 1) / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    rw [div_le_div_iff₀ (mul_pos hpi hg1) (mul_pos hpi hg2)]
    nlinarith
  -- Now squeeze: ((n - 2) / n)^{1/2} ≤ k_n n / √(n / (2π)) ≤ ((n - 1) / n)^{1/2}
  have hlo : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) - 2) / (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at h1
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) - 2) / (n : ℝ)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    have h3 := (Real.continuous_sqrt.tendsto 1).comp h2
    rw [Real.sqrt_one] at h3
    exact h3
  have hhi : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at h1
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    have h3 := (Real.continuous_sqrt.tendsto 1).comp h2
    rw [Real.sqrt_one] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_le : ((n : ℝ) - 2) / (2 * Real.pi) ≤ (k_n n) ^ 2 := by
      have hp := hprod (n - 1) (by omega)
      have hcast_n : ((n - 1 : ℕ) + 1) = n := Nat.sub_add_cancel (by omega)
      have hcast_r : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num; ring
      rw [hcast_n, hcast_r] at hp
      have hm := hk_mono (n - 1) (by omega)
      rw [hcast_n] at hm
      have hkn_nn : 0 ≤ k_n n := le_of_lt (k_n_pos (by omega))
      nlinarith
    have hden_pos : 0 < Real.sqrt ((n : ℝ) / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hden_pos, ← Real.sqrt_mul (div_nonneg (by linarith) (by positivity))]
    have hmul : ((n : ℝ) - 2) / (n : ℝ) * ((n : ℝ) / (2 * Real.pi)) = ((n : ℝ) - 2) / (2 * Real.pi) := by
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    rw [hmul, Real.sqrt_le_left (le_of_lt (k_n_pos (by omega)))]
    exact hsq_le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_ge : (k_n n) ^ 2 ≤ ((n : ℝ) - 1) / (2 * Real.pi) := by
      have hp := hprod n (by omega)
      have hm := hk_mono n (by omega)
      have hkn_nn : 0 ≤ k_n n := le_of_lt (k_n_pos (by omega))
      nlinarith
    have hden_pos : 0 < Real.sqrt ((n : ℝ) / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hden_pos, ← Real.sqrt_mul (div_nonneg (by linarith) (by positivity))]
    have hmul : ((n : ℝ) - 1) / (n : ℝ) * ((n : ℝ) / (2 * Real.pi)) = ((n : ℝ) - 1) / (2 * Real.pi) := by
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    rw [hmul]
    exact (Real.le_sqrt (le_of_lt (k_n_pos (by omega)))
      (div_nonneg (by linarith) (by positivity))).mpr hsq_ge

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
