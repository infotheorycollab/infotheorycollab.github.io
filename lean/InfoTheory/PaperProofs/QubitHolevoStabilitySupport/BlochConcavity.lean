import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lemma 3: `(1 / ln 2)`-Strong Concavity of Qubit Bloch-Ball Entropy

Formalizes Lemma 3 of the manuscript:
1. `blochEntropy_strong_concavity`: `f(w) = H₂((1 + ‖w‖₂) / 2)` is `(1 / ln 2)`-strongly concave
   on the closed unit ball `B₁(0) ⊂ ℝ³`:
   `f((1-p) w₀ + p w₁) - (1-p) f(w₀) - p f(w₁) ≥ (p (1 - p) / (2 ln 2)) ‖w₁ - w₀‖₂²`.
2. `constrainedHolevo_ge_det`: for every qubit channel `N` with Bloch linear singular value
   `s = ‖T_N‖_op` and every qubit state `a`, `h_N(a) ≥ (2 s² / ln 2) det(a)`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-- Auxiliary 1D function `h(r) = H₂((1 + r) / 2) + r² / (2 ln 2)`. -/
private def hRad (r : ℝ) : ℝ :=
  binaryEntropy ((1 + r) / 2) + r ^ 2 / (2 * Real.log 2)

/-- Derivative of `hRad` on `[0, 1)`. -/
private def hRadDeriv (r : ℝ) : ℝ :=
  (r - (1 / 2) * Real.log ((1 + r) / (1 - r))) / Real.log 2

private lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma negPLogP_eq_negMulLog_div (x : ℝ) (hx : 0 ≤ x) :
    negPLogP x = Real.negMulLog x / Real.log 2 := by
  by_cases h0 : x = 0
  · subst h0; simp [negPLogP, Real.negMulLog]
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have hnot : ¬ (x ≤ 0) := not_le.mpr hpos
    unfold negPLogP log2 Real.negMulLog
    rw [if_neg hnot]
    ring

private lemma continuousOn_hRad : ContinuousOn hRad (Set.Icc 0 1) := by
  have heq : Set.EqOn hRad
      (fun r => (Real.negMulLog ((1 + r) / 2) + Real.negMulLog ((1 - r) / 2)) / Real.log 2 +
        r ^ 2 / (2 * Real.log 2)) (Set.Icc 0 1) := by
    intro r ⟨hr0, hr1⟩
    unfold hRad binaryEntropy
    have h1 : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
    rw [h1, negPLogP_eq_negMulLog_div _ (by linarith),
      negPLogP_eq_negMulLog_div _ (by linarith)]
    ring
  refine ContinuousOn.congr ?_ heq
  have hc1 : Continuous (fun r : ℝ => Real.negMulLog ((1 + r) / 2)) :=
    Real.continuous_negMulLog.comp (by fun_prop)
  have hc2 : Continuous (fun r : ℝ => Real.negMulLog ((1 - r) / 2)) :=
    Real.continuous_negMulLog.comp (by fun_prop)
  have hc3 : Continuous (fun r : ℝ => r ^ 2 / (2 * Real.log 2)) := by fun_prop
  exact (((hc1.add hc2).div_const (Real.log 2)).add hc3).continuousOn

private lemma hasDerivAt_hRad {r : ℝ} (hr0 : -1 < r) (hr1 : r < 1) :
    HasDerivAt hRad (hRadDeriv r) r := by
  have hp : 0 < (1 + r) / 2 := by linarith
  have hm : 0 < (1 - r) / 2 := by linarith
  have hloc : hRad =ᶠ[nhds r]
      fun x => (-(1 + x) / 2 * Real.log ((1 + x) / 2) -
        (1 - x) / 2 * Real.log ((1 - x) / 2) + x ^ 2 / 2) / Real.log 2 := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds r := Ioo_mem_nhds hr0 hr1
    filter_upwards [hmem] with x ⟨hx0, hx1⟩
    unfold hRad binaryEntropy
    have h1 : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
    rw [h1, negPLogP_eq_negMulLog_div _ (by linarith),
      negPLogP_eq_negMulLog_div _ (by linarith)]
    unfold Real.negMulLog
    ring
  rw [hloc.hasDerivAt_iff]
  have hd_p : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) r := by
    simpa using ((hasDerivAt_id r).const_add 1).div_const 2
  have hd_m : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-1 / 2) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
    simpa using h.div_const 2
  have hd_logp : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / 2))
      ((1 / 2) / ((1 + r) / 2)) r := hd_p.log (ne_of_gt hp)
  have hd_logm : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / 2))
      ((-1 / 2) / ((1 - r) / 2)) r := hd_m.log (ne_of_gt hm)
  have hd_t1 : HasDerivAt (fun x : ℝ => -(1 + x) / 2 * Real.log ((1 + x) / 2))
      ((-1 / 2) * Real.log ((1 + r) / 2) + (-(1 + r) / 2) * ((1 / 2) / ((1 + r) / 2))) r := by
    have hneg : HasDerivAt (fun x : ℝ => -(1 + x) / 2) (-1 / 2) r := by
      have := hd_p.neg
      convert this using 1
      · funext x; simp [Pi.neg_apply]; ring
      · ring
    exact hneg.mul hd_logp
  have hd_t2 : HasDerivAt (fun x : ℝ => (1 - x) / 2 * Real.log ((1 - x) / 2))
      ((-1 / 2) * Real.log ((1 - r) / 2) + ((1 - r) / 2) * ((-1 / 2) / ((1 - r) / 2))) r :=
    hd_m.mul hd_logm
  have hd_t3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) r r := by
    have h := (hasDerivAt_pow 2 r).div_const 2
    simpa using h
  have hd_all := ((hd_t1.sub hd_t2).add hd_t3).div_const (Real.log 2)
  refine hd_all.congr_deriv ?_
  unfold hRadDeriv
  have hlog_div : Real.log ((1 + r) / (1 - r)) =
      Real.log ((1 + r) / 2) - Real.log ((1 - r) / 2) := by
    have h1 : (1 + r) / (1 - r) = ((1 + r) / 2) / ((1 - r) / 2) := by field_simp
    rw [h1, Real.log_div (ne_of_gt hp) (ne_of_gt hm)]
  rw [hlog_div]
  have hne_p : (1 + r) / 2 ≠ 0 := ne_of_gt hp
  have hne_m : (1 - r) / 2 ≠ 0 := ne_of_gt hm
  have hne_l : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have hne1 : 1 + r ≠ 0 := by linarith
  have hne2 : 1 - r ≠ 0 := by linarith
  field_simp [hne_p, hne_m, hne_l, hne1, hne2]
  ring

private lemma hasDerivAt_hRadDeriv {r : ℝ} (hr0 : -1 < r) (hr1 : r < 1) :
    HasDerivAt hRadDeriv (-r ^ 2 / ((1 - r ^ 2) * Real.log 2)) r := by
  have hp : 0 < 1 + r := by linarith
  have hm : 0 < 1 - r := by linarith
  have hloc : hRadDeriv =ᶠ[nhds r]
      fun x => (x - (1 / 2) * (Real.log (1 + x) - Real.log (1 - x))) / Real.log 2 := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds r := Ioo_mem_nhds hr0 hr1
    filter_upwards [hmem] with x ⟨hx0, hx1⟩
    unfold hRadDeriv
    rw [Real.log_div (by linarith) (by linarith)]
  rw [hloc.hasDerivAt_iff]
  have hd_p : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + r)) r := by
    simpa using ((hasDerivAt_id r).const_add 1).log (ne_of_gt hp)
  have hd_m : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - r)) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
    simpa using h.log (ne_of_gt hm)
  have hd := ((hasDerivAt_id r).sub ((hd_p.sub hd_m).const_mul (1 / 2))).div_const (Real.log 2)
  refine hd.congr_deriv ?_
  have hne_p : 1 + r ≠ 0 := ne_of_gt hp
  have hne_m : 1 - r ≠ 0 := ne_of_gt hm
  have hne_l : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have hne_sq : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [hne_p, hne_m, hne_l, hne_sq]
  ring

private lemma antitoneOn_hRadDeriv : AntitoneOn hRadDeriv (Set.Ico 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
  · intro r ⟨hr0, hr1⟩
    exact (hasDerivAt_hRadDeriv (by linarith) hr1).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    exact (hasDerivAt_hRadDeriv (by linarith [hr.1]) hr.2).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    rw [(hasDerivAt_hRadDeriv (by linarith [hr.1]) hr.2).deriv]
    have hden : 0 < (1 - r ^ 2) * Real.log 2 := mul_pos (by nlinarith [hr.1, hr.2]) log2_pos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hden)

private lemma hRadDeriv_nonpos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    hRadDeriv r ≤ 0 := by
  have h0 : hRadDeriv 0 = 0 := by simp [hRadDeriv]
  rw [← h0]
  exact antitoneOn_hRadDeriv ⟨le_rfl, by norm_num⟩ ⟨hr0, hr1⟩ hr0

private lemma antitoneOn_hRad_Ico : AntitoneOn hRad (Set.Ico 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
  · exact continuousOn_hRad.mono Set.Ico_subset_Icc_self
  · intro r hr
    rw [interior_Ico] at hr
    exact (hasDerivAt_hRad (by linarith [hr.1]) hr.2).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    rw [(hasDerivAt_hRad (by linarith [hr.1]) hr.2).deriv]
    exact hRadDeriv_nonpos (le_of_lt hr.1) hr.2

private lemma antitoneOn_hRad : AntitoneOn hRad (Set.Icc 0 1) := by
  intro x hx y hy hxy
  by_cases hy1 : y < 1
  · exact antitoneOn_hRad_Ico ⟨hx.1, lt_of_le_of_lt hxy hy1⟩ ⟨hy.1, hy1⟩ hxy
  · have hy_eq : y = 1 := le_antisymm hy.2 (not_lt.mp hy1)
    subst hy_eq
    by_cases hx1 : x = 1
    · subst hx1; exact le_rfl
    · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have htend : Filter.Tendsto (fun n : ℕ => 1 - (1 - x) / ((n : ℝ) + 2))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 - x) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h1
      have hmem : ∀ n : ℕ, 1 - (1 - x) / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
        intro n
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle1 : (1 - x) / ((n : ℝ) + 2) ≤ 1 - x := by
          rw [div_le_iff₀ hn]
          have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
          nlinarith
        exact ⟨by linarith [hx.1], by linarith [div_pos (sub_pos.mpr hxlt) hn]⟩
      have hle_seq : ∀ n : ℕ, hRad (1 - (1 - x) / ((n : ℝ) + 2)) ≤ hRad x := by
        intro n
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt1 : 1 - (1 - x) / ((n : ℝ) + 2) < 1 := by
          linarith [div_pos (sub_pos.mpr hxlt) hn]
        have hxle : x ≤ 1 - (1 - x) / ((n : ℝ) + 2) := by
          have : (1 - x) / ((n : ℝ) + 2) ≤ 1 - x := by
            rw [div_le_iff₀ hn]
            have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
            nlinarith
          linarith
        exact antitoneOn_hRad_Ico ⟨hx.1, hxlt⟩ ⟨(hmem n).1, hlt1⟩ hxle
      have hcont_at : Filter.Tendsto (fun n : ℕ => hRad (1 - (1 - x) / ((n : ℝ) + 2)))
          Filter.atTop (nhds (hRad 1)) :=
        (continuousOn_hRad 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
            (Filter.Eventually.of_forall hmem))
      exact le_of_tendsto hcont_at (Filter.Eventually.of_forall hle_seq)

private lemma concaveOn_hRad_Ico : ConcaveOn ℝ (Set.Ico 0 1) hRad := by
  apply concaveOn_of_deriv2_nonpos (convex_Ico 0 1)
  · exact continuousOn_hRad.mono Set.Ico_subset_Icc_self
  · intro r hr
    rw [interior_Ico] at hr
    exact (hasDerivAt_hRad (by linarith [hr.1]) hr.2).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    have hloc : deriv hRad =ᶠ[nhds r] hRadDeriv := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds r := Ioo_mem_nhds (by linarith [hr.1]) hr.2
      filter_upwards [hmem] with x ⟨hx0, hx1⟩
      exact (hasDerivAt_hRad hx0 hx1).deriv
    exact ((hasDerivAt_hRadDeriv (by linarith [hr.1]) hr.2).congr_of_eventuallyEq
      hloc).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    have hloc : deriv hRad =ᶠ[nhds r] hRadDeriv := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds r := Ioo_mem_nhds (by linarith [hr.1]) hr.2
      filter_upwards [hmem] with x ⟨hx0, hx1⟩
      exact (hasDerivAt_hRad hx0 hx1).deriv
    have hd2 : deriv^[2] hRad r = -r ^ 2 / ((1 - r ^ 2) * Real.log 2) := by
      change deriv (deriv hRad) r = _
      exact ((hasDerivAt_hRadDeriv (by linarith [hr.1]) hr.2).congr_of_eventuallyEq hloc).deriv
    rw [hd2]
    have hden : 0 < (1 - r ^ 2) * Real.log 2 := mul_pos (by nlinarith [hr.1, hr.2]) log2_pos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hden)

private lemma concaveOn_hRad : ConcaveOn ℝ (Set.Icc 0 1) hRad := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn]; linarith
    dsimp only [seq]; linarith
  have hseq_lt : ∀ n : ℕ, seq n < 1 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    dsimp only [seq]; linarith [one_div_pos.mpr hn]
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h1
  have hineq : ∀ n : ℕ,
      a * hRad (seq n * x) + b * hRad (seq n * y) ≤ hRad (seq n * (a * x + b * y)) := by
    intro n
    have hs0 : 0 ≤ seq n := le_of_lt (hseq_pos n)
    have hs1 : seq n < 1 := hseq_lt n
    have hx' : seq n * x ∈ Set.Ico (0 : ℝ) 1 := ⟨mul_nonneg hs0 hx.1, by nlinarith [hx.1, hx.2, hs0, hs1]⟩
    have hy' : seq n * y ∈ Set.Ico (0 : ℝ) 1 := ⟨mul_nonneg hs0 hy.1, by nlinarith [hy.1, hy.2, hs0, hs1]⟩
    have hcomb : a * (seq n * x) + b * (seq n * y) = seq n * (a * x + b * y) := by ring
    simpa [smul_eq_mul, hcomb] using concaveOn_hRad_Ico.2 hx' hy' ha hb hab
  have hcont_mul : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => hRad (seq n * z)) Filter.atTop (nhds (hRad z)) := by
    intro z hz
    have ht : Filter.Tendsto (fun n : ℕ => seq n * z) Filter.atTop (nhds z) := by
      simpa using hseq_tend.mul_const z
    have hmem : ∀ n : ℕ, seq n * z ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨mul_nonneg (le_of_lt (hseq_pos n)) hz.1, by nlinarith [hseq_pos n, hseq_lt n, hz.1, hz.2]⟩
    exact (continuousOn_hRad z hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
        (Filter.Eventually.of_forall hmem))
  have hlhs : Filter.Tendsto (fun n : ℕ => a * hRad (seq n * x) + b * hRad (seq n * y))
      Filter.atTop (nhds (a * hRad x + b * hRad y)) :=
    ((hcont_mul x hx).const_mul a).add ((hcont_mul y hy).const_mul b)
  have hmid : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hrhs := hcont_mul (a * x + b * y) hmid
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hineq)

private lemma bloch_cauchy_schwarz (u v : Fin 3 → ℝ) :
    (∑ j : Fin 3, u j * v j) ^ 2 ≤ blochNormSq u * blochNormSq v := by
  unfold blochNormSq
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

private lemma blochNorm_convex (w₀ w₁ : Fin 3 → ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    blochNorm (fun j => (1 - p) * w₀ j + p * w₁ j) ≤
      (1 - p) * blochNorm w₀ + p * blochNorm w₁ := by
  have hrhs_nn : 0 ≤ (1 - p) * blochNorm w₀ + p * blochNorm w₁ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (blochNorm_nonneg w₀))
      (mul_nonneg hp0 (blochNorm_nonneg w₁))
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hcs : ∑ j : Fin 3, w₀ j * w₁ j ≤ blochNorm w₀ * blochNorm w₁ := by
    have hsq := bloch_cauchy_schwarz w₀ w₁
    have hnn : 0 ≤ blochNorm w₀ * blochNorm w₁ :=
      mul_nonneg (blochNorm_nonneg w₀) (blochNorm_nonneg w₁)
    rw [← blochNorm_sq w₀, ← blochNorm_sq w₁, ← mul_pow] at hsq
    nlinarith [sq_nonneg (blochNorm w₀ * blochNorm w₁ - ∑ j : Fin 3, w₀ j * w₁ j)]
  have hexp : blochNormSq (fun j => (1 - p) * w₀ j + p * w₁ j) =
      (1 - p) ^ 2 * blochNormSq w₀ + 2 * (1 - p) * p * (∑ j : Fin 3, w₀ j * w₁ j) +
      p ^ 2 * blochNormSq w₁ := by
    unfold blochNormSq
    simp only [Fin.sum_univ_three]
    ring
  rw [hexp, ← blochNorm_sq w₀, ← blochNorm_sq w₁]
  have hp_prod : 0 ≤ (1 - p) * p := mul_nonneg (sub_nonneg.mpr hp1) hp0
  nlinarith

/-- **Lemma 3 (Part 1):** `(1 / ln 2)`-strong concavity of the qubit Bloch-ball entropy
`f(w) = H₂((1 + ‖w‖₂) / 2)` on the closed unit ball `B₁(0) ⊂ ℝ³`. -/
theorem blochEntropy_strong_concavity (w₀ w₁ : Fin 3 → ℝ)
    (hw₀ : blochNormSq w₀ ≤ 1) (hw₁ : blochNormSq w₁ ≤ 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy ((1 + blochNorm (fun j => (1 - p) * w₀ j + p * w₁ j)) / 2) -
      (1 - p) * binaryEntropy ((1 + blochNorm w₀) / 2) -
      p * binaryEntropy ((1 + blochNorm w₁) / 2) ≥
      p * (1 - p) / (2 * Real.log 2) * blochNormSq (fun j => w₁ j - w₀ j) := by
  let w := fun j : Fin 3 => (1 - p) * w₀ j + p * w₁ j
  have hr₀ : blochNorm w₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨blochNorm_nonneg w₀, by rw [blochNorm]; exact (Real.sqrt_le_sqrt hw₀).trans_eq Real.sqrt_one⟩
  have hr₁ : blochNorm w₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨blochNorm_nonneg w₁, by rw [blochNorm]; exact (Real.sqrt_le_sqrt hw₁).trans_eq Real.sqrt_one⟩
  have hconv_n : blochNorm w ≤ (1 - p) * blochNorm w₀ + p * blochNorm w₁ :=
    blochNorm_convex w₀ w₁ hp0 hp1
  have hrw : blochNorm w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨blochNorm_nonneg w, hconv_n.trans (by nlinarith [hr₀.2, hr₁.2])⟩
  have hrmid : (1 - p) * blochNorm w₀ + p * blochNorm w₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hr₀.1, hr₁.1], by nlinarith [hr₀.2, hr₁.2]⟩
  have hstep1 : hRad ((1 - p) * blochNorm w₀ + p * blochNorm w₁) ≤ hRad (blochNorm w) :=
    antitoneOn_hRad hrw hrmid hconv_n
  have hstep2 : (1 - p) * hRad (blochNorm w₀) + p * hRad (blochNorm w₁) ≤
      hRad ((1 - p) * blochNorm w₀ + p * blochNorm w₁) := by
    simpa [smul_eq_mul] using concaveOn_hRad.2 hr₀ hr₁ (sub_nonneg.mpr hp1) hp0 (by ring)
  have hcomb : (1 - p) * hRad (blochNorm w₀) + p * hRad (blochNorm w₁) ≤ hRad (blochNorm w) :=
    hstep2.trans hstep1
  unfold hRad at hcomb
  rw [blochNorm_sq w₀, blochNorm_sq w₁, blochNorm_sq w] at hcomb
  have hvar : (1 - p) * blochNormSq w₀ + p * blochNormSq w₁ - blochNormSq w =
      p * (1 - p) * blochNormSq (fun j => w₁ j - w₀ j) := by
    unfold blochNormSq
    simp only [w, Fin.sum_univ_three]
    ring
  have hdiff : ((1 - p) * blochNormSq w₀ + p * blochNormSq w₁ - blochNormSq w) /
      (2 * Real.log 2) =
      p * (1 - p) / (2 * Real.log 2) * blochNormSq (fun j => w₁ j - w₀ j) := by
    rw [hvar]; ring
  have hrearr : (1 - p) * (blochNormSq w₀ / (2 * Real.log 2)) +
      p * (blochNormSq w₁ / (2 * Real.log 2)) - blochNormSq w / (2 * Real.log 2) =
      ((1 - p) * blochNormSq w₀ + p * blochNormSq w₁ - blochNormSq w) / (2 * Real.log 2) := by
    ring
  linarith

/-- **Lemma 3 (Part 2):** For every qubit channel `N` with Bloch linear singular value
`s = ‖T_N‖_op` and every qubit state `a`, `h_N(a) ≥ (2 s² / ln 2) det(a)`. -/
theorem constrainedHolevo_ge_det (N : QuantumChannel 2 2) (a : DensityMatrix 2) :
    constrainedHolevo N a ≥ 2 * (blochOpNorm N) ^ 2 / Real.log 2 * a.mat.det.re := by
  have hdet_eq : a.mat.det.re = (1 - blochNormSq (blochVec a.mat)) / 4 := det_qubit_eq_bloch a
  have hdet_nn : 0 ≤ a.mat.det.re := by
    rw [hdet_eq]; linarith [blochNormSq_le_one a]
  by_cases htriv : blochOpNorm N = 0 ∨ a.mat.det.re = 0
  · rcases htriv with hs0 | hd0
    · rw [hs0]; simp [constrainedHolevo_nonneg N a]
    · rw [hd0]; simp [constrainedHolevo_nonneg N a]
  push Not at htriv
  have hs_pos : 0 < blochOpNorm N := lt_of_le_of_ne (blochOpNorm_nonneg N) (Ne.symm htriv.1)
  have hdet_pos : 0 < a.mat.det.re := lt_of_le_of_ne hdet_nn (Ne.symm htriv.2)
  set v := blochVec a.mat
  have hc_pos : 0 < 1 - blochNormSq v := by linarith
  obtain ⟨e, he_norm, he_op⟩ := blochOpNorm_attained N
  set b := ∑ j : Fin 3, v j * e j
  set c := 1 - blochNormSq v
  set Δ := b ^ 2 + c
  have hΔ_pos : 0 < Δ := by positivity
  set sΔ := Real.sqrt Δ
  have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  have htp_pos : 0 < -b + sΔ := by
    have : b ^ 2 < sΔ ^ 2 := by rw [hsΔ_sq]; linarith
    have : |b| < sΔ := by nlinarith [sq_abs b, Real.sqrt_nonneg Δ]
    linarith [le_abs_self b, neg_le_abs b]
  have htm_pos : 0 < b + sΔ := by
    have : b ^ 2 < sΔ ^ 2 := by rw [hsΔ_sq]; linarith
    have : |b| < sΔ := by nlinarith [sq_abs b, Real.sqrt_nonneg Δ]
    linarith [le_abs_self b, neg_le_abs b]
  set tp := -b + sΔ
  set tm := b + sΔ
  have ht_prod : tp * tm = c := by
    have : tp * tm = sΔ ^ 2 - b ^ 2 := by ring
    rw [this, hsΔ_sq]; ring
  have ht_sum_pos : 0 < tp + tm := add_pos htp_pos htm_pos
  let v₀ : Fin 3 → ℝ := fun j => v j - tm * e j
  let v₁ : Fin 3 → ℝ := fun j => v j + tp * e j
  have hv₀_sq : blochNormSq v₀ = 1 := by
    have hexp : blochNormSq v₀ = blochNormSq v - 2 * tm * b + tm ^ 2 * blochNormSq e := by
      unfold blochNormSq; simp only [v₀, b, Fin.sum_univ_three]; ring
    rw [hexp, he_norm, mul_one]
    have htm_eq : tm ^ 2 - 2 * tm * b = sΔ ^ 2 - b ^ 2 := by ring
    linarith [hsΔ_sq]
  have hv₁_sq : blochNormSq v₁ = 1 := by
    have hexp : blochNormSq v₁ = blochNormSq v + 2 * tp * b + tp ^ 2 * blochNormSq e := by
      unfold blochNormSq; simp only [v₁, b, Fin.sum_univ_three]; ring
    rw [hexp, he_norm, mul_one]
    have htp_eq : tp ^ 2 + 2 * tp * b = sΔ ^ 2 - b ^ 2 := by ring
    linarith [hsΔ_sq]
  let a₀ : DensityMatrix 2 := blochDensity v₀ (le_of_eq hv₀_sq)
  let a₁ : DensityMatrix 2 := blochDensity v₁ (le_of_eq hv₁_sq)
  set p := tm / (tp + tm)
  have hp0 : 0 ≤ p := div_nonneg (le_of_lt htm_pos) (le_of_lt ht_sum_pos)
  have hp1 : p ≤ 1 := (div_le_one ht_sum_pos).mpr (by linarith)
  have h1mp : 1 - p = tp / (tp + tm) := by
    have hne : tp + tm ≠ 0 := ne_of_gt ht_sum_pos
    dsimp only [p]
    field_simp [hne]; ring
  have hv_comb : ∀ j : Fin 3, (1 - p) * v₀ j + p * v₁ j = v j := by
    intro j
    rw [h1mp]
    have hne : tp + tm ≠ 0 := ne_of_gt ht_sum_pos
    dsimp only [p, v₀, v₁]
    field_simp [hne]
    ring
  have ha_decomp : a.mat = ((1 - p : ℝ) : ℂ) • a₀.mat + (p : ℂ) • a₁.mat := by
    rw [← blochMat_blochVec a.posSemidef.isHermitian a.trace_one]
    change blochMat v = ((1 - p : ℝ) : ℂ) • blochMat v₀ + (p : ℂ) • blochMat v₁
    unfold blochMat
    ext r s
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three]
    have h0 := congrArg (fun x : ℝ => (x : ℂ)) (hv_comb 0)
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) (hv_comb 1)
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) (hv_comb 2)
    push_cast at h0 h1 h2 ⊢
    rw [← h0, ← h1, ← h2]
    ring
  let P : ProbDist (Fin 2) :=
    { pmf := ![1 - p, p]
      nonneg := fun i => by fin_cases i <;> [exact sub_nonneg.mpr hp1; exact hp0]
      sum_one := by simp [Fin.sum_univ_two] }
  let φ : Fin 2 → DensityMatrix 2 := ![a₀, a₁]
  have hroof : convexRoof N a ≤
      (1 - p) * matEntropy (N.applyMat a₀.mat) + p * matEntropy (N.applyMat a₁.mat) := by
    have h := convexRoof_le_decomp N a P φ (by
      simp only [P, φ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ha_decomp)
    simpa [P, φ, Fin.sum_univ_two] using h
  let Na : DensityMatrix 2 := applyDensity N a
  let Na₀ : DensityMatrix 2 := applyDensity N a₀
  let Na₁ : DensityMatrix 2 := applyDensity N a₁
  have hS_a : matEntropy (N.applyMat a.mat) =
      binaryEntropy ((1 + blochNorm (blochVec Na.mat)) / 2) := by
    rw [show N.applyMat a.mat = Na.mat from rfl, matEntropy_eq_vonNeumannEntropy,
      vonNeumannEntropy_qubit_eq_binaryEntropy]
  have hS_a₀ : matEntropy (N.applyMat a₀.mat) =
      binaryEntropy ((1 + blochNorm (blochVec Na₀.mat)) / 2) := by
    rw [show N.applyMat a₀.mat = Na₀.mat from rfl, matEntropy_eq_vonNeumannEntropy,
      vonNeumannEntropy_qubit_eq_binaryEntropy]
  have hS_a₁ : matEntropy (N.applyMat a₁.mat) =
      binaryEntropy ((1 + blochNorm (blochVec Na₁.mat)) / 2) := by
    rw [show N.applyMat a₁.mat = Na₁.mat from rfl, matEntropy_eq_vonNeumannEntropy,
      vonNeumannEntropy_qubit_eq_binaryEntropy]
  have hNa_bloch : blochVec Na.mat =
      fun j => (1 - p) * blochVec Na₀.mat j + p * blochVec Na₁.mat j := by
    have h1 := blochVec_applyMat N a
    have h2 := blochVec_applyMat N a₀
    have h3 := blochVec_applyMat N a₁
    have hv0_eq : blochVec a₀.mat = v₀ := blochVec_blochMat v₀
    have hv1_eq : blochVec a₁.mat = v₁ := blochVec_blochMat v₁
    ext i
    change blochVec (N.applyMat a.mat) i =
      (1 - p) * blochVec (N.applyMat a₀.mat) i + p * blochVec (N.applyMat a₁.mat) i
    rw [h1, h2, h3, hv0_eq, hv1_eq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have c0 := hv_comb 0; have c1 := hv_comb 1; have c2 := hv_comb 2
    dsimp only [v] at c0 c1 c2
    rw [← c0, ← c1, ← c2]
    ring
  have hdiff_bloch : (fun j => blochVec Na₁.mat j - blochVec Na₀.mat j) =
      fun j => (tp + tm) * (blochLinearMap N *ᵥ e) j := by
    have h2 := blochVec_applyMat N a₀
    have h3 := blochVec_applyMat N a₁
    have hv0_eq : blochVec a₀.mat = v₀ := blochVec_blochMat v₀
    have hv1_eq : blochVec a₁.mat = v₁ := blochVec_blochMat v₁
    ext i
    change blochVec (N.applyMat a₁.mat) i - blochVec (N.applyMat a₀.mat) i =
      (tp + tm) * (blochLinearMap N *ᵥ e) i
    rw [h2, h3, hv0_eq, hv1_eq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v₀, v₁]
    ring
  have hdiff_normSq : blochNormSq (fun j => blochVec Na₁.mat j - blochVec Na₀.mat j) =
      (tp + tm) ^ 2 * (blochOpNorm N) ^ 2 := by
    rw [hdiff_bloch]
    have hTe : blochNormSq (blochLinearMap N *ᵥ e) = (blochOpNorm N) ^ 2 := by
      rw [← blochNorm_sq, he_op]
    rw [← hTe]
    unfold blochNormSq
    simp only [Fin.sum_univ_three]
    ring
  have hsc := blochEntropy_strong_concavity (blochVec Na₀.mat) (blochVec Na₁.mat)
    (blochNormSq_le_one Na₀) (blochNormSq_le_one Na₁) hp0 hp1
  rw [← hNa_bloch, hdiff_normSq] at hsc
  have hfinal : p * (1 - p) / (2 * Real.log 2) * ((tp + tm) ^ 2 * (blochOpNorm N) ^ 2) =
      2 * (blochOpNorm N) ^ 2 / Real.log 2 * a.mat.det.re := by
    rw [h1mp, hdet_eq]
    have hne : tp + tm ≠ 0 := ne_of_gt ht_sum_pos
    have hne_l : Real.log 2 ≠ 0 := ne_of_gt log2_pos
    dsimp only [p]
    field_simp [hne, hne_l]
    nlinarith [ht_prod]
  unfold constrainedHolevo
  rw [hS_a₀, hS_a₁] at hroof
  rw [hS_a]
  linarith [hroof, hsc, hfinal]

end

end InfoTheory.PaperProofs.QubitHolevoStability
