import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLemma
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.CitedInputs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ConvergenceRates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.MollifierStability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# Explicit Bernstein LP (Theorem 4) and Algorithmic Computability & Polynomial-Time Approximation (Theorem 5)

Formalizes Section VI of the manuscript:
- Affine-coordinate continuity modulus `ω_λ^{aff}(v)` (Eq. (20)).
- Rational simplex grid `S_N` and boundary direction grids `V_J^{(b)}`.
- Tensor Bernstein polynomial gradient, Hessian, and third-derivative bounds (`2^q U n^q`).
- **Theorem 4** (`theorem4_explicit_bernstein_lp`, Eq. (24)): feasibility, soundness, sandwich bound
  `G_λ(s₀) ≤ L_LP ≤ G_λ(s₀) + (5/8) ε < G_λ(s₀) + ε`, and fixed-alphabet polynomial-time
  complexity via Khachiyan's ellipsoid method (`KhachiyanLPInput`).
- **Theorem 5** (`theorem5_computability_and_polytime`): uniform approximation `|R̂ - R_{sum}^*(D)| ≤ γ`
  covering `k = ℓ = 1`, zero distortion tables, strictly positive thresholds `D₁, D₂ > 0`
  (independent of `1/p_min`), and zero-distortion faces `J ≠ ∅` (via Proposition 2), with
  fixed-alphabet polynomial-time complexity via `KhachiyanLPInput` and operational equivalence
  via `KaspiFixedRoundInput`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory Finset BigOperators MeasureTheory
open scoped Topology Classical

section BernsteinLPAndComputability

private lemma probDist_ext' {α : Type*} [Fintype α] {a b : ProbDist α}
    (h : ∀ x, a.pmf x = b.pmf x) : a = b := by
  cases a; cases b; congr 1; funext x; exact h x

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f f' : ι → ℝ → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun τ => ∏ i ∈ s, f i τ)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hfs
    have hfun : (fun τ => ∏ i ∈ insert a s, f i τ) = fun τ => f a τ * ∏ i ∈ s, f i τ := by
      funext τ; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]; ring

private lemma integral_fin_prod :
    ∀ {d : ℕ} (f : Fin d → ℝ → ℝ),
      ∫ w : Fin d → ℝ, ∏ i : Fin d, f i (w i) = ∏ i : Fin d, ∫ t : ℝ, f i t
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [MeasureTheory.integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    rw [Measure.real_def, hvol]; simp
  | d + 1, f => by
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hEq : ∫ w : Fin (d + 1) → ℝ, ∏ i : Fin (d + 1), f i (w i) =
        ∫ p : ℝ × (Fin d → ℝ), f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) := by
      rw [← hmp.integral_comp e.measurableEmbedding (fun p : ℝ × (Fin d → ℝ) =>
        f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only; rw [Fin.prod_univ_succ]; rfl
    rw [hEq]
    change ∫ p : ℝ × (Fin d → ℝ), f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod_mul (f := f 0) (g := fun v : Fin d → ℝ => ∏ i : Fin d, f i.succ (v i)),
      integral_fin_prod (fun i => f i.succ), Fin.prod_univ_succ]

private lemma binaryEntropy_nonneg' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  unfold binaryEntropy
  have h1 : 0 ≤ negPLogP p := by
    unfold negPLogP log2
    split_ifs with h
    · exact le_rfl
    · push_neg at h
      have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
      have hdiv : Real.log p / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog (Real.log_pos (by norm_num)).le
      nlinarith
  have h2 : 0 ≤ negPLogP (1 - p) := by
    unfold negPLogP log2
    split_ifs with h
    · exact le_rfl
    · push_neg at h
      have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hdiv : Real.log (1 - p) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog (Real.log_pos (by norm_num)).le
      nlinarith
  linarith

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

private lemma isClosed_affineSimplex' {k : ℕ} : IsClosed (affineSimplex k) := by
  have h1 : IsClosed (⋂ i : Fin (k - 1), { u : Fin (k - 1) → ℝ | 0 ≤ u i }) :=
    isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed { u : Fin (k - 1) → ℝ | ∑ i : Fin (k - 1), u i ≤ 1 } :=
    isClosed_le (by fun_prop) continuous_const
  convert h1.inter h2 using 1
  ext u; simp [affineSimplex]

private lemma omegaModulus_mono' {A0 u v : ℝ} (hA0 : 0 ≤ A0) (hu : 0 ≤ u) (huv : u ≤ v) :
    omegaModulus A0 u ≤ omegaModulus A0 v := by
  unfold omegaModulus
  have h1 : min (1 : ℝ) (2 * u) ≤ min 1 (2 * v) := min_le_min_left 1 (by linarith)
  have h2 : min (2 * u) (1 / 2 : ℝ) ≤ min (2 * v) (1 / 2) := min_le_min_right (1 / 2) (by linarith)
  have h2_nn : 0 ≤ min (2 * u) (1 / 2 : ℝ) := le_min (by linarith) (by norm_num)
  have h2_le : min (2 * v) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hbin : binaryEntropy (min (2 * u) (1 / 2)) ≤ binaryEntropy (min (2 * v) (1 / 2)) := by
    set x := min (2 * u) (1 / 2 : ℝ)
    set y := min (2 * v) (1 / 2 : ℝ)
    by_cases hxy : x = y
    · rw [hxy]
    have hlt : x < y := lt_of_le_of_ne h2 hxy
    have hcont : ContinuousOn binaryEntropy (Set.Icc x y) := by
      intro t ht
      have hc : Continuous (fun s : ℝ =>
          (-(s * Real.log s) - (1 - s) * Real.log (1 - s)) / Real.log 2) :=
        ((Real.continuous_mul_log.neg).sub (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const _
      refine hc.continuousAt.continuousWithinAt.congr ?_ ?_
      · intro s hs
        have hs0 : 0 ≤ s := h2_nn.trans hs.1
        have hs1 : s ≤ 1 / 2 := hs.2.trans h2_le
        unfold binaryEntropy negPLogP log2
        simp only [show ¬(1 - s ≤ 0) by linarith, ite_false]
        by_cases h0 : s ≤ 0
        · have hs0' : s = 0 := le_antisymm h0 hs0
          subst hs0'; simp [Real.log_one]
        · simp only [h0, ite_false]; ring
      · have ht0 : 0 ≤ t := h2_nn.trans ht.1
        have ht1 : t ≤ 1 / 2 := ht.2.trans h2_le
        unfold binaryEntropy negPLogP log2
        simp only [show ¬(1 - t ≤ 0) by linarith, ite_false]
        by_cases h0 : t ≤ 0
        · have ht0' : t = 0 := le_antisymm h0 ht0
          subst ht0'; simp [Real.log_one]
        · simp only [h0, ite_false]; ring
    have hderiv : ∀ t ∈ Set.Ioo x y,
        HasDerivAt binaryEntropy ((Real.log (1 - t) - Real.log t) / Real.log 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt h2_nn ht.1
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2.le.trans h2_le]
      have hopen : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht_pos (by linarith)
      have heq : binaryEntropy =ᶠ[𝓝 t] fun s => (-(s * Real.log s) - (1 - s) * Real.log (1 - s)) / Real.log 2 := by
        filter_upwards [hopen] with s hs
        unfold binaryEntropy negPLogP log2
        simp only [show ¬(s ≤ 0) by linarith [hs.1], show ¬(1 - s ≤ 0) by linarith [hs.2], ite_false]; ring
      have hd1 : HasDerivAt (fun s => s * Real.log s) (Real.log t + 1) t := by
        have h := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
        refine h.congr_deriv ?_
        simp [mul_inv_cancel₀ ht_pos.ne']
      have hd2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-(Real.log (1 - t) + 1)) t := by
        have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          refine h.congr_deriv (by ring)
        have hlog := (Real.hasDerivAt_log h1mt_pos.ne').comp t hlin
        have hmul := hlin.mul hlog
        refine hmul.congr_deriv ?_
        have hinv : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ h1mt_pos.ne'
        simp only [Function.comp_apply]
        rw [neg_one_mul, ← mul_assoc, mul_neg, hinv]; ring
      have hd := ((hd1.neg).sub hd2).div_const (Real.log 2)
      refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
      ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont
      (fun t ht => (hderiv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t ht).deriv]
        have ht_pos : 0 < t := lt_of_le_of_lt h2_nn ht.1
        have hle : t ≤ 1 - t := by linarith [ht.2.le.trans h2_le]
        exact div_nonneg (sub_nonneg.mpr (Real.log_le_log ht_pos hle)) (Real.log_pos (by norm_num)).le)
    exact hmono (Set.left_mem_Icc.mpr h2) (Set.right_mem_Icc.mpr h2) h2
  nlinarith

/-! ### Part 1: Affine Coordinates on `Fin ((k - 1) + (l - 1)) → ℝ` and Modulus `ω_λ^{aff}` -/

/-- Split an affine coordinate vector `x : Fin ((k - 1) + (l - 1)) → ℝ` into its `X`-block. -/
def splitA {k l : ℕ} (x : Fin ((k - 1) + (l - 1)) → ℝ) : Fin (k - 1) → ℝ :=
  fun i => x (Fin.castAdd (l - 1) i)

/-- Split an affine coordinate vector `x : Fin ((k - 1) + (l - 1)) → ℝ` into its `Y`-block. -/
def splitB {k l : ℕ} (x : Fin ((k - 1) + (l - 1)) → ℝ) : Fin (l - 1) → ℝ :=
  fun j => x (Fin.natAdd (k - 1) j)

/-- Combine `X`-block and `Y`-block affine coordinates into `Fin ((k - 1) + (l - 1)) → ℝ`. -/
def combineAB {k l : ℕ} (u : Fin (k - 1) → ℝ) (v : Fin (l - 1) → ℝ) :
    Fin ((k - 1) + (l - 1)) → ℝ :=
  Fin.addCases u v

@[simp] lemma splitA_combineAB {k l : ℕ} (u : Fin (k - 1) → ℝ) (v : Fin (l - 1) → ℝ) :
    splitA (combineAB u v) = u := by
  funext i; simp [splitA, combineAB]

@[simp] lemma splitB_combineAB {k l : ℕ} (u : Fin (k - 1) → ℝ) (v : Fin (l - 1) → ℝ) :
    splitB (combineAB u v) = v := by
  funext j; simp [splitB, combineAB]

lemma combineAB_split {k l : ℕ} (x : Fin ((k - 1) + (l - 1)) → ℝ) :
    combineAB (splitA x) (splitB x) = x := by
  funext idx
  refine Fin.addCases (fun i => by simp [combineAB, splitA]) (fun j => by simp [combineAB, splitB]) idx

/-- The affine simplex product `S̃ = Δ̃_k × Δ̃_ℓ ⊂ [0, 1]^d` as a subset of `Fin d → ℝ`. -/
def affineSet (k l : ℕ) : Set (Fin ((k - 1) + (l - 1)) → ℝ) :=
  { x | splitA x ∈ affineSimplex k ∧ splitB x ∈ affineSimplex l }

/-- Every point of `affineSet k l` lies in the unit cube `[0, 1]^d`. -/
lemma affineSet_subset_unitCube {k l : ℕ} {x : Fin ((k - 1) + (l - 1)) → ℝ}
    (hx : x ∈ affineSet k l) (idx : Fin ((k - 1) + (l - 1))) :
    x idx ∈ Set.Icc (0 : ℝ) 1 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · have hnn : 0 ≤ splitA x i := hx.1.1 i
    have hle : splitA x i ≤ 1 :=
      (Finset.single_le_sum (fun m _ => hx.1.1 m) (Finset.mem_univ i)).trans hx.1.2
    exact ⟨hnn, hle⟩
  · have hnn : 0 ≤ splitB x j := hx.2.1 j
    have hle : splitB x j ≤ 1 :=
      (Finset.single_le_sum (fun m _ => hx.2.1 m) (Finset.mem_univ j)).trans hx.2.2
    exact ⟨hnn, hle⟩

/-- The uniform-likelihood affine point `s₀ = (1/k, …, 1/k, 1/ℓ, …, 1/ℓ) ∈ S̃`. -/
noncomputable def uniformAffine (k l : ℕ) : Fin ((k - 1) + (l - 1)) → ℝ :=
  combineAB (fun _ => (1 : ℝ) / (k : ℝ)) (fun _ => (1 : ℝ) / (l : ℝ))

lemma uniformAffine_mem {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    uniformAffine k l ∈ affineSet k l := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  refine ⟨⟨fun _ => by simp only [uniformAffine, splitA_combineAB]; positivity, ?_⟩,
    ⟨fun _ => by simp only [uniformAffine, splitB_combineAB]; positivity, ?_⟩⟩
  · simp only [uniformAffine, splitA_combineAB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_one_div, div_le_one hk_pos]
    exact_mod_cast Nat.sub_le k 1
  · simp only [uniformAffine, splitB_combineAB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_one_div, div_le_one hl_pos]
    exact_mod_cast Nat.sub_le l 1

lemma probDistOfAffine_uniformA {k : ℕ} (hk : 1 ≤ k) :
    probDistOfAffine hk (fun _ : Fin (k - 1) => (1 : ℝ) / (k : ℝ))
      ⟨fun _ => by positivity, by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
        exact (div_le_one (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast Nat.sub_le k 1)⟩ =
    @ProbDist.uniform (Fin k) _ ⟨⟨0, hk⟩⟩ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply probDist_ext'
  intro i
  unfold probDistOfAffine ProbDist.uniform
  dsimp only
  simp only [Fintype.card_fin]
  split_ifs with h
  · rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
    rw [hsub]; field_simp [hk_pos.ne']; ring

/-- Affine-coordinate continuity modulus `ω_λ^{aff}(v)` (Eq. (20)):
`ω_λ^{aff}(v) = A₀ · b_v + 2 h₂(min(b_v, 1/2))` with `b_v = min(1, (k + ℓ) v)`. -/
noncomputable def omegaAff (k l : ℕ) (A0 v : ℝ) : ℝ :=
  omegaModulus A0 (((k + l : ℕ) : ℝ) * v / 2)

lemma omegaAff_eq (k l : ℕ) (A0 v : ℝ) :
    let bv := min 1 (((k + l : ℕ) : ℝ) * v)
    omegaAff k l A0 v = A0 * bv + 2 * binaryEntropy (min bv (1 / 2)) := by
  dsimp only [omegaAff, omegaModulus]
  have h2 : 2 * (((k + l : ℕ) : ℝ) * v / 2) = ((k + l : ℕ) : ℝ) * v := by ring
  rw [h2]
  have hmin : min (min (1 : ℝ) (((k + l : ℕ) : ℝ) * v)) (1 / 2) =
      min (((k + l : ℕ) : ℝ) * v) (1 / 2) := by
    rw [min_comm (1 : ℝ), min_assoc, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  rw [hmin]

/-- `L¹` likelihood bound for two affine-simplex points at `ℓ_∞` distance `≤ v`. -/
lemma likelihoodTable_l1_affine {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (P : ProbDist (Fin k × Fin l))
    {x x' : Fin ((k - 1) + (l - 1)) → ℝ} (hx : x ∈ affineSet k l) (hx' : x' ∈ affineSet k l)
    {v : ℝ} (hv : 0 ≤ v) (hdist : ∀ idx, |x idx - x' idx| ≤ v) :
    let a := probDistOfAffine hk (splitA x) hx.1
    let b := probDistOfAffine hl (splitB x) hx.2
    let a' := probDistOfAffine hk (splitA x') hx'.1
    let b' := probDistOfAffine hl (splitB x') hx'.2
    ∑ z : Fin k × Fin l, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| ≤
      min 1 (((k + l : ℕ) : ℝ) * v) := by
  dsimp only
  set a := probDistOfAffine hk (splitA x) hx.1
  set b := probDistOfAffine hl (splitB x) hx.2
  set a' := probDistOfAffine hk (splitA x') hx'.1
  set b' := probDistOfAffine hl (splitB x') hx'.2
  have ha : ∀ i : Fin k, |a.pmf i - a'.pmf i| ≤ ((k - 1 : ℕ) : ℝ) * v := by
    intro i
    dsimp only [a, a', probDistOfAffine]
    split_ifs with hi
    · have h1 : |splitA x ⟨i.1, hi⟩ - splitA x' ⟨i.1, hi⟩| ≤ v := hdist _
      have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ k - 1 := by omega
        exact_mod_cast this
      calc _ ≤ v := h1
        _ = 1 * v := (one_mul v).symm
        _ ≤ ((k - 1 : ℕ) : ℝ) * v := mul_le_mul_of_nonneg_right hk1 hv
    · have hsub : (1 - ∑ m : Fin (k - 1), splitA x m) - (1 - ∑ m : Fin (k - 1), splitA x' m) =
          -(∑ m : Fin (k - 1), (splitA x m - splitA x' m)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub, abs_neg]
      calc |∑ m : Fin (k - 1), (splitA x m - splitA x' m)|
          ≤ ∑ m : Fin (k - 1), |splitA x m - splitA x' m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : Fin (k - 1), v := Finset.sum_le_sum fun m _ => hdist _
        _ = ((k - 1 : ℕ) : ℝ) * v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : ∀ j : Fin l, |b.pmf j - b'.pmf j| ≤ ((l - 1 : ℕ) : ℝ) * v := by
    intro j
    dsimp only [b, b', probDistOfAffine]
    split_ifs with hj
    · have h1 : |splitB x ⟨j.1, hj⟩ - splitB x' ⟨j.1, hj⟩| ≤ v := hdist _
      have hl1 : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by
        have : 1 ≤ l - 1 := by omega
        exact_mod_cast this
      calc _ ≤ v := h1
        _ = 1 * v := (one_mul v).symm
        _ ≤ ((l - 1 : ℕ) : ℝ) * v := mul_le_mul_of_nonneg_right hl1 hv
    · have hsub : (1 - ∑ m : Fin (l - 1), splitB x m) - (1 - ∑ m : Fin (l - 1), splitB x' m) =
          -(∑ m : Fin (l - 1), (splitB x m - splitB x' m)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub, abs_neg]
      calc |∑ m : Fin (l - 1), (splitB x m - splitB x' m)|
          ≤ ∑ m : Fin (l - 1), |splitB x m - splitB x' m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : Fin (l - 1), v := Finset.sum_le_sum fun m _ => hdist _
        _ = ((l - 1 : ℕ) : ℝ) * v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_min
  · calc ∑ z : Fin k × Fin l, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2|
        ≤ ∑ z : Fin k × Fin l, P.pmf z := by
          refine Finset.sum_le_sum fun z _ => ?_
          unfold likelihoodTable
          rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (P.nonneg z)]
          have h1 : 0 ≤ a.pmf z.1 * b.pmf z.2 := mul_nonneg (a.nonneg _) (b.nonneg _)
          have h2 : a.pmf z.1 * b.pmf z.2 ≤ 1 := by
            have ha1 : a.pmf z.1 ≤ 1 := (Finset.single_le_sum (fun m _ => a.nonneg m) (Finset.mem_univ _)).trans_eq a.sum_one
            have hb1 : b.pmf z.2 ≤ 1 := (Finset.single_le_sum (fun m _ => b.nonneg m) (Finset.mem_univ _)).trans_eq b.sum_one
            nlinarith [a.nonneg z.1, b.nonneg z.2]
          have h3 : 0 ≤ a'.pmf z.1 * b'.pmf z.2 := mul_nonneg (a'.nonneg _) (b'.nonneg _)
          have h4 : a'.pmf z.1 * b'.pmf z.2 ≤ 1 := by
            have ha1 : a'.pmf z.1 ≤ 1 := (Finset.single_le_sum (fun m _ => a'.nonneg m) (Finset.mem_univ _)).trans_eq a'.sum_one
            have hb1 : b'.pmf z.2 ≤ 1 := (Finset.single_le_sum (fun m _ => b'.nonneg m) (Finset.mem_univ _)).trans_eq b'.sum_one
            nlinarith [a'.nonneg z.1, b'.nonneg z.2]
          have habs : |a.pmf z.1 * b.pmf z.2 - a'.pmf z.1 * b'.pmf z.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          exact mul_le_of_le_one_right (P.nonneg z) habs
      _ = 1 := P.sum_one
  · calc ∑ z : Fin k × Fin l, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2|
        ≤ ∑ z : Fin k × Fin l, P.pmf z * (((k - 1 : ℕ) : ℝ) * v + ((l - 1 : ℕ) : ℝ) * v) := by
          refine Finset.sum_le_sum fun z _ => ?_
          unfold likelihoodTable
          rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (P.nonneg z)]
          refine mul_le_mul_of_nonneg_left ?_ (P.nonneg z)
          have hsplit : a.pmf z.1 * b.pmf z.2 - a'.pmf z.1 * b'.pmf z.2 =
              (a.pmf z.1 - a'.pmf z.1) * b.pmf z.2 + a'.pmf z.1 * (b.pmf z.2 - b'.pmf z.2) := by ring
          rw [hsplit]
          have hb1 : b.pmf z.2 ≤ 1 := (Finset.single_le_sum (fun m _ => b.nonneg m) (Finset.mem_univ _)).trans_eq b.sum_one
          have ha1 : a'.pmf z.1 ≤ 1 := (Finset.single_le_sum (fun m _ => a'.nonneg m) (Finset.mem_univ _)).trans_eq a'.sum_one
          calc _ ≤ |(a.pmf z.1 - a'.pmf z.1) * b.pmf z.2| + |a'.pmf z.1 * (b.pmf z.2 - b'.pmf z.2)| := abs_add_le _ _
            _ = |a.pmf z.1 - a'.pmf z.1| * b.pmf z.2 + a'.pmf z.1 * |b.pmf z.2 - b'.pmf z.2| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (b.nonneg _), abs_of_nonneg (a'.nonneg _)]
            _ ≤ |a.pmf z.1 - a'.pmf z.1| * 1 + 1 * |b.pmf z.2 - b'.pmf z.2| :=
                add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
            _ ≤ ((k - 1 : ℕ) : ℝ) * v + ((l - 1 : ℕ) : ℝ) * v := by
                rw [mul_one, one_mul]; exact add_le_add (ha z.1) (hb z.2)
      _ = ((k - 1 : ℕ) : ℝ) * v + ((l - 1 : ℕ) : ℝ) * v := by rw [← Finset.sum_mul, P.sum_one, one_mul]
      _ ≤ ((k + l : ℕ) : ℝ) * v := by
          have hle : ((k - 1 : ℕ) : ℝ) + ((l - 1 : ℕ) : ℝ) ≤ ((k + l : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (k - 1) + (l - 1) ≤ k + l)
          nlinarith

/-- Both `F_λ` and `G_λ = sconc(F_λ)` obey the affine-coordinate modulus `ω_λ^{aff}` (Eq. (20)). -/
lemma affine_modulus_F_G {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (P : ProbDist (Fin k × Fin l)) (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    {x x' : Fin ((k - 1) + (l - 1)) → ℝ} (hx : x ∈ affineSet k l) (hx' : x' ∈ affineSet k l)
    {v : ℝ} (hv : 0 ≤ v) (hdist : ∀ idx, |x idx - x' idx| ≤ v) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    let F := terminalReward P d₁ d₂ lam
    let a := probDistOfAffine hk (splitA x) hx.1
    let b := probDistOfAffine hl (splitB x) hx.2
    let a' := probDistOfAffine hk (splitA x') hx'.1
    let b' := probDistOfAffine hl (splitB x') hx'.2
    let ω := omegaAff k l (A0Const (Fin k) (Fin l) Dmax₁ Dmax₂ lam) v
    |F a b - F a' b'| ≤ ω ∧ |sconc F a b - sconc F a' b'| ≤ ω := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  dsimp only [omegaAff]
  exact lemma1_l1_continuity_modulus P d₁ d₂ hd₁ hd₂ hlam _ _ _ _
    (mul_nonneg (Nat.cast_nonneg _) hv) (likelihoodTable_l1_affine hk hl P hx hx' hv hdist)

/-! ### Part 2: Rational Simplex Grid `S_N` and Boundary Direction Grids `V_J^{(b)}` -/

/-- Rational simplex grid `S_N ⊂ S̃` with denominator `N ≥ 1` in each coordinate. -/
noncomputable def simplexGrid (k l N : ℕ) : Finset (Fin ((k - 1) + (l - 1)) → ℝ) :=
  (Finset.univ.filter fun m : Fin ((k - 1) + (l - 1)) → Fin (N + 1) =>
    (fun i => ((m i).1 : ℝ) / (N : ℝ)) ∈ affineSet k l).image
    (fun m i => ((m i).1 : ℝ) / (N : ℝ))

lemma simplexGrid_subset {k l N : ℕ} {z : Fin ((k - 1) + (l - 1)) → ℝ}
    (hz : z ∈ simplexGrid k l N) : z ∈ affineSet k l := by
  rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
  exact (Finset.mem_filter.mp hm).2

lemma simplexGrid_card_le (k l N : ℕ) :
    (simplexGrid k l N).card ≤ (N + 1) ^ ((k - 1) + (l - 1)) := by
  calc (simplexGrid k l N).card
      ≤ (Finset.univ.filter fun m : Fin ((k - 1) + (l - 1)) → Fin (N + 1) =>
          (fun i => ((m i).1 : ℝ) / (N : ℝ)) ∈ affineSet k l).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin ((k - 1) + (l - 1)) → Fin (N + 1))).card := Finset.card_filter_le _ _
    _ = (N + 1) ^ ((k - 1) + (l - 1)) := by simp

/-- Covering property of `S_N`: every `x ∈ S̃` has a grid point `z ∈ S_N` with `‖x - z‖_∞ ≤ 1 / N`. -/
lemma exists_simplexGrid_approx {k l N : ℕ} (hN : 1 ≤ N)
    {x : Fin ((k - 1) + (l - 1)) → ℝ} (hx : x ∈ affineSet k l) :
    ∃ z ∈ simplexGrid k l N, ∀ idx, |x idx - z idx| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let m : Fin ((k - 1) + (l - 1)) → Fin (N + 1) := fun idx =>
    ⟨Nat.floor ((N : ℝ) * x idx), by
      have hx01 := affineSet_subset_unitCube hx idx
      have hle : Nat.floor ((N : ℝ) * x idx) ≤ N :=
        Nat.floor_le_of_le (by nlinarith [hx01.2])
      omega⟩
  let z : Fin ((k - 1) + (l - 1)) → ℝ := fun idx => ((m idx).1 : ℝ) / (N : ℝ)
  have hz_le : ∀ idx, z idx ≤ x idx := fun idx => by
    have hx0 := (affineSet_subset_unitCube hx idx).1
    have hfl : ((m idx).1 : ℝ) ≤ (N : ℝ) * x idx := Nat.floor_le (mul_nonneg hN_pos.le hx0)
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hz_mem : z ∈ affineSet k l := by
    refine ⟨⟨fun i => by dsimp only [splitA, z]; positivity, ?_⟩,
      ⟨fun j => by dsimp only [splitB, z]; positivity, ?_⟩⟩
    · exact (Finset.sum_le_sum fun i _ => hz_le (Fin.castAdd (l - 1) i)).trans hx.1.2
    · exact (Finset.sum_le_sum fun j _ => hz_le (Fin.natAdd (k - 1) j)).trans hx.2.2
  refine ⟨z, Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hz_mem⟩, rfl⟩, ?_⟩
  intro idx
  have hlt : (N : ℝ) * x idx < ((m idx).1 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff_nn : 0 ≤ x idx - z idx := sub_nonneg.mpr (hz_le idx)
  rw [abs_of_nonneg hdiff_nn]
  have : (N : ℝ) * (x idx - z idx) ≤ 1 := by
    dsimp only [z]
    rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne']
    linarith
  exact (le_div_iff₀' hN_pos).mpr this

/-- Rational direction grid `V_J^{(b)}` on `∂[-1, 1]^b` with mesh `1 / J` (`J ≥ 1`). -/
noncomputable def dirGrid (b J : ℕ) : Finset (Fin b → ℝ) :=
  (Finset.univ.filter fun m : Fin b → Fin (2 * J + 1) =>
    ∃ i : Fin b, (m i).1 = 0 ∨ (m i).1 = 2 * J).image
    (fun m i => (((m i).1 : ℝ) - (J : ℝ)) / (J : ℝ))

lemma dirGrid_card_le (b J : ℕ) : (dirGrid b J).card ≤ (2 * J + 1) ^ b := by
  calc (dirGrid b J).card
      ≤ (Finset.univ : Finset (Fin b → Fin (2 * J + 1))).card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
    _ = (2 * J + 1) ^ b := by simp

lemma dirGrid_mem_spec {b J : ℕ} (hJ : 1 ≤ J) {v : Fin b → ℝ} (hv : v ∈ dirGrid b J) :
    (∀ i, |v i| ≤ 1) ∧ ∃ i, |v i| = 1 := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
  rcases (Finset.mem_filter.mp hm).2 with ⟨i₀, hi₀⟩
  refine ⟨fun i => ?_, i₀, ?_⟩
  · have hle : ((m i).1 : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (m i).2
    have hnn : (0 : ℝ) ≤ (m i).1 := Nat.cast_nonneg _
    rw [abs_div, abs_of_pos hJ_pos, div_le_one hJ_pos, abs_le]
    constructor <;> linarith
  · rcases hi₀ with h0 | h2J
    · simp only [h0, Nat.cast_zero, zero_sub, abs_div, abs_neg, abs_of_pos hJ_pos, div_self hJ_pos.ne']
    · simp only [h2J, Nat.cast_mul, Nat.cast_ofNat]
      have hsub : 2 * (J : ℝ) - (J : ℝ) = (J : ℝ) := by ring
      rw [hsub, div_self hJ_pos.ne', abs_one]

/-- Every `v ∈ V_J^{(b)}` satisfies `∑_i v_i² ≥ 1` (since `‖v‖_∞ = 1`). -/
lemma dirGrid_sq_sum_ge_one {b J : ℕ} (hJ : 1 ≤ J) {v : Fin b → ℝ} (hv : v ∈ dirGrid b J) :
    1 ≤ ∑ i : Fin b, (v i) ^ 2 := by
  obtain ⟨_, i₀, hi₀⟩ := dirGrid_mem_spec hJ hv
  have hsq : (v i₀) ^ 2 = 1 := by rw [← sq_abs, hi₀, one_pow]
  calc (1 : ℝ) = (v i₀) ^ 2 := hsq.symm
    _ ≤ ∑ i : Fin b, (v i) ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)

/-- Covering property of `V_J^{(b)}`: every `w ∈ ∂[-1, 1]^b` has `v ∈ V_J^{(b)}` with `‖w - v‖_∞ ≤ 1 / J`. -/
lemma exists_dirGrid_approx {b J : ℕ} (hJ : 1 ≤ J) {w : Fin b → ℝ}
    (hw1 : ∀ i, |w i| ≤ 1) (hw_bd : ∃ i, |w i| = 1) :
    ∃ v ∈ dirGrid b J, ∀ i, |w i - v i| ≤ 1 / (J : ℝ) := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  obtain ⟨i₀, hi₀⟩ := hw_bd
  let m : Fin b → Fin (2 * J + 1) := fun i =>
    if w i = -1 then ⟨0, by omega⟩
    else if w i = 1 then ⟨2 * J, by omega⟩
    else ⟨min (2 * J) (Nat.floor ((J : ℝ) * (w i + 1))), by omega⟩
  have hm_bd : (m i₀).1 = 0 ∨ (m i₀).1 = 2 * J := by
    rcases eq_or_eq_neg_of_abs_eq hi₀ with h1 | hm1
    · right; have hne : (1 : ℝ) ≠ -1 := by norm_num
      simp [m, h1, hne]
    · left; simp [m, hm1]
  refine ⟨fun i => (((m i).1 : ℝ) - (J : ℝ)) / (J : ℝ),
    Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, ⟨i₀, hm_bd⟩⟩, rfl⟩, ?_⟩
  intro i
  dsimp only [m]
  split_ifs with h1 h2
  · rw [h1]; simp only [Nat.cast_zero, zero_sub]
    rw [neg_div, div_self hJ_pos.ne', sub_self, abs_zero]; positivity
  · rw [h2]; simp only [Nat.cast_mul, Nat.cast_ofNat]
    have : (2 * (J : ℝ) - (J : ℝ)) / (J : ℝ) = 1 := by field_simp [hJ_pos.ne']; ring
    rw [this, sub_self, abs_zero]; positivity
  · have hwi := abs_le.mp (hw1 i)
    have hnn : 0 ≤ (J : ℝ) * (w i + 1) := mul_nonneg hJ_pos.le (by linarith)
    have hle2J : (J : ℝ) * (w i + 1) ≤ 2 * (J : ℝ) := by nlinarith
    have hfl_le : Nat.floor ((J : ℝ) * (w i + 1)) ≤ 2 * J := Nat.floor_le_of_le (by exact_mod_cast hle2J)
    have hmin_eq : min (2 * J) (Nat.floor ((J : ℝ) * (w i + 1))) = Nat.floor ((J : ℝ) * (w i + 1)) :=
      min_eq_right hfl_le
    simp only [hmin_eq]
    have hfl1 : (Nat.floor ((J : ℝ) * (w i + 1)) : ℝ) ≤ (J : ℝ) * (w i + 1) := Nat.floor_le hnn
    have hfl2 : (J : ℝ) * (w i + 1) < (Nat.floor ((J : ℝ) * (w i + 1)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff_eq : (J : ℝ) * (w i - ((Nat.floor ((J : ℝ) * (w i + 1)) : ℝ) - (J : ℝ)) / (J : ℝ)) =
        (J : ℝ) * (w i + 1) - (Nat.floor ((J : ℝ) * (w i + 1)) : ℝ) := by
      field_simp [hJ_pos.ne']; ring
    rw [abs_le]; constructor
    · have h1 : -1 ≤ (J : ℝ) * (w i - ((Nat.floor ((J : ℝ) * (w i + 1)) : ℝ) - (J : ℝ)) / (J : ℝ)) := by linarith
      have h2 := (div_le_iff₀' hJ_pos).mpr h1
      linarith [show (-1 : ℝ) / (J : ℝ) = -(1 / (J : ℝ)) by ring]
    · have h1 : (J : ℝ) * (w i - ((Nat.floor ((J : ℝ) * (w i + 1)) : ℝ) - (J : ℝ)) / (J : ℝ)) ≤ 1 := by linarith
      exact (le_div_iff₀' hJ_pos).mpr h1

/-! ### Part 3: Tensor Bernstein Polynomial Gradient, Hessian, and `2^q U n^q` Bounds -/

/-- Forward-difference coefficient bound: if `|c j| ≤ B`, then `|fwdDiffCoeff deg r hr c j| ≤ 2 (deg r) B`. -/
lemma fwdDiffCoeff_abs_le {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ} (hr : deg r = m + 1)
    {c : ((i : Fin d) → Fin (deg i + 1)) → ℝ} {B : ℝ} (hc : ∀ j, |c j| ≤ B)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) :
    |fwdDiffCoeff deg r hr c j| ≤ 2 * (deg r : ℝ) * B := by
  unfold fwdDiffCoeff
  have hdegR : (deg r : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hr
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hdegR]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hc _) (hc _))) (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- Pointwise bound on `tensorBernsteinPoly`: if `|c j| ≤ B` and `x ∈ [0, 1]^d`, then `|P(x)| ≤ B`. -/
lemma tensorBernsteinPoly_abs_le {d : ℕ} (deg : Fin d → ℕ)
    {c : ((i : Fin d) → Fin (deg i + 1)) → ℝ} {B : ℝ} (hc : ∀ j, |c j| ≤ B)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |tensorBernsteinPoly deg c x| ≤ B := by
  unfold tensorBernsteinPoly
  calc |∑ j : (i : Fin d) → Fin (deg i + 1), c j * ∏ i, bernBasis (deg i) (j i).1 (x i)|
      ≤ ∑ j : (i : Fin d) → Fin (deg i + 1), |c j * ∏ i, bernBasis (deg i) (j i).1 (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : (i : Fin d) → Fin (deg i + 1), B * ∏ i, bernBasis (deg i) (j i).1 (x i) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hw : 0 ≤ ∏ i, bernBasis (deg i) (j i).1 (x i) :=
          Finset.prod_nonneg fun i _ => bernBasis_nonneg (hx i).1 (hx i).2
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_right (hc j) hw
    _ = B := by rw [← Finset.mul_sum, sum_tensorBernsteinPoly_weights, mul_one]

/-- Degree-`n` tensor Bernstein polynomial `P(x)` with coefficients `c : (Fin d → Fin (n + 1)) → ℝ`. -/
noncomputable def bernPoly {d : ℕ} (n : ℕ) (c : (Fin d → Fin (n + 1)) → ℝ) (x : Fin d → ℝ) : ℝ :=
  tensorBernsteinPoly (fun _ => n) c x

/-- First partial derivative `∂_r P(x)` of `bernPoly n c` (`n ≥ 1`). -/
noncomputable def bernGrad {d : ℕ} (n : ℕ) (hn : 1 ≤ n) (c : (Fin d → Fin (n + 1)) → ℝ)
    (r : Fin d) (x : Fin d → ℝ) : ℝ :=
  tensorBernsteinPoly (Function.update (fun _ => n) r (n - 1))
    (fwdDiffCoeff (fun _ => n) r (by omega) c) x

/-- Second partial derivative `∂_s ∂_r P(x)` (Hessian entry `(r, s)`) of `bernPoly n c` (`n ≥ 2`). -/
noncomputable def bernHess {d : ℕ} (n : ℕ) (hn : 2 ≤ n) (c : (Fin d → Fin (n + 1)) → ℝ)
    (r s : Fin d) (x : Fin d → ℝ) : ℝ :=
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let c1 := fwdDiffCoeff (fun _ => n) r (by omega) c
  let m2 : ℕ := if s = r then n - 2 else n - 1
  have hs2 : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]; by_cases h : s = r <;> simp [h] <;> omega
  tensorBernsteinPoly (Function.update deg1 s m2) (fwdDiffCoeff deg1 s hs2 c1) x

lemma hasDerivAt_bernPoly {d : ℕ} {n : ℕ} (hn : 1 ≤ n) (c : (Fin d → Fin (n + 1)) → ℝ)
    (r : Fin d) (x : Fin d → ℝ) :
    HasDerivAt (fun t => bernPoly n c (Function.update x r t)) (bernGrad n hn c r x) (x r) :=
  hasDerivAt_tensorBernsteinPoly (fun _ => n) r (by omega) c x

lemma hasDerivAt_bernGrad {d : ℕ} {n : ℕ} (hn : 2 ≤ n) (c : (Fin d → Fin (n + 1)) → ℝ)
    (r s : Fin d) (x : Fin d → ℝ) :
    HasDerivAt (fun t => bernGrad n (by omega) c r (Function.update x s t))
      (bernHess n hn c r s x) (x s) := by
  unfold bernGrad bernHess
  exact hasDerivAt_tensorBernsteinPoly _ s _ _ x

lemma bernGrad_abs_le {d : ℕ} {n : ℕ} (hn : 1 ≤ n) {c : (Fin d → Fin (n + 1)) → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hc : ∀ j, |c j| ≤ U) (r : Fin d)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |bernGrad n hn c r x| ≤ 2 * U * (n : ℝ) := by
  unfold bernGrad
  refine tensorBernsteinPoly_abs_le _ (fun j => ?_) hx
  have h1 := fwdDiffCoeff_abs_le (fun _ => n) r (by omega) hc j
  linarith

lemma bernHess_abs_le {d : ℕ} {n : ℕ} (hn : 2 ≤ n) {c : (Fin d → Fin (n + 1)) → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hc : ∀ j, |c j| ≤ U) (r s : Fin d)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |bernHess n hn c r s x| ≤ 4 * U * (n : ℝ) ^ 2 := by
  unfold bernHess
  refine tensorBernsteinPoly_abs_le _ (fun j => ?_) hx
  have hc1 : ∀ j', |fwdDiffCoeff (fun _ => n) r (m := n - 1) (by omega) c j'| ≤ 2 * (n : ℝ) * U :=
    fun j' => fwdDiffCoeff_abs_le (fun _ => n) r (m := n - 1) (by omega) hc j'
  have hs2 : Function.update (fun _ : Fin d => n) r (n - 1) s = (if s = r then n - 2 else n - 1) + 1 := by
    by_cases h : s = r <;> simp [h] <;> omega
  have h2 := fwdDiffCoeff_abs_le (Function.update (fun _ : Fin d => n) r (n - 1)) s hs2 hc1 j
  have hdeg1_le : ((Function.update (fun _ : Fin d => n) r (n - 1) s : ℕ) : ℝ) ≤ (n : ℝ) := by
    by_cases h : s = r
    · subst h; simp only [Function.update_self]; exact Nat.cast_le.mpr (Nat.sub_le n 1)
    · simp only [Function.update, h, dite_false]; exact le_rfl
  calc _ ≤ 2 * ((Function.update (fun _ : Fin d => n) r (n - 1) s : ℕ) : ℝ) * (2 * (n : ℝ) * U) := h2
    _ ≤ 2 * (n : ℝ) * (2 * (n : ℝ) * U) := by
        have hnn : 0 ≤ 2 * (n : ℝ) * U := by positivity
        nlinarith
    _ = 4 * U * (n : ℝ) ^ 2 := by ring

/-- Third partial derivative bound for `bernPoly n c`: `|∂_u ∂_s ∂_r P(x)| ≤ 8 U n³` on `[0, 1]^d`
(for `n ≥ 2`; note if the degree in direction `u` is `0`, the derivative is `0 ≤ 8 U n³`). -/
lemma bernHess_partial_bound {d : ℕ} {n : ℕ} (hn : 2 ≤ n) {c : (Fin d → Fin (n + 1)) → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hc : ∀ j, |c j| ≤ U) (r s u : Fin d)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d3 : ℝ, HasDerivAt (fun t => bernHess n hn c r s (Function.update x u t)) d3 (x u) ∧
      |d3| ≤ 8 * U * (n : ℝ) ^ 3 := by
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let c1 := fwdDiffCoeff (fun _ => n) r (m := n - 1) (by omega) c
  let m2 : ℕ := if s = r then n - 2 else n - 1
  have hs2 : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]; by_cases h : s = r <;> simp [h] <;> omega
  let deg2 : Fin d → ℕ := Function.update deg1 s m2
  let c2 := fwdDiffCoeff deg1 s hs2 c1
  have hc2 : ∀ j, |c2 j| ≤ 4 * U * (n : ℝ) ^ 2 := fun j => by
    have hc1 : ∀ j', |c1 j'| ≤ 2 * (n : ℝ) * U :=
      fun j' => fwdDiffCoeff_abs_le (fun _ => n) r (m := n - 1) (by omega) hc j'
    have h2 := fwdDiffCoeff_abs_le deg1 s hs2 hc1 j
    have hdeg1_le : (deg1 s : ℝ) ≤ (n : ℝ) := by
      dsimp only [deg1]; by_cases h : s = r
      · subst h; simp only [Function.update_self]; exact Nat.cast_le.mpr (Nat.sub_le n 1)
      · simp only [Function.update, h, dite_false]; exact le_rfl
    have hnn : 0 ≤ 2 * (n : ℝ) * U := by positivity
    nlinarith
  have hdeg2_le : (deg2 u : ℝ) ≤ (n : ℝ) := by
    dsimp only [deg2, deg1, m2]
    by_cases hu : u = s
    · subst hu; simp only [Function.update_self]
      split_ifs
      · exact Nat.cast_le.mpr (Nat.sub_le n 2)
      · exact Nat.cast_le.mpr (Nat.sub_le n 1)
    · simp only [Function.update, hu, dite_false]
      by_cases hur : u = r
      · subst hur; simp only [Function.update_self]; exact Nat.cast_le.mpr (Nat.sub_le n 1)
      · simp only [hur, dite_false]; exact le_rfl
  cases hdu : deg2 u with
  | zero =>
    -- Degree 0 in coordinate `u`: `bernHess` is constant in `x u`!
    refine ⟨0, ?_, by positivity⟩
    have hconst : (fun t => bernHess n hn c r s (Function.update x u t)) = fun _ => bernHess n hn c r s x := by
      funext t
      unfold bernHess
      change tensorBernsteinPoly deg2 c2 (Function.update x u t) = tensorBernsteinPoly deg2 c2 x
      unfold tensorBernsteinPoly
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = u
      · subst hi
        have hj0 : (j i).1 = 0 := by have := (j i).2; omega
        simp [hdu, hj0, bernBasis]
      · simp [Function.update, hi]
    rw [hconst]
    exact hasDerivAt_const (x u) _
  | succ m3 =>
    refine ⟨tensorBernsteinPoly (Function.update deg2 u m3) (fwdDiffCoeff deg2 u hdu c2) x, ?_, ?_⟩
    · unfold bernHess
      exact hasDerivAt_tensorBernsteinPoly deg2 u hdu c2 x
    · refine tensorBernsteinPoly_abs_le _ (fun j => ?_) hx
      have h3 := fwdDiffCoeff_abs_le deg2 u hdu hc2 j
      have hnn : 0 ≤ 4 * U * (n : ℝ) ^ 2 := by positivity
      calc _ ≤ 2 * (deg2 u : ℝ) * (4 * U * (n : ℝ) ^ 2) := h3
        _ ≤ 2 * (n : ℝ) * (4 * U * (n : ℝ) ^ 2) := by nlinarith
        _ = 8 * U * (n : ℝ) ^ 3 := by ring

lemma bernPoly_lipschitz {d : ℕ} {n : ℕ} (hn : 1 ≤ n) {c : (Fin d → Fin (n + 1)) → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hc : ∀ j, |c j| ≤ U)
    {x z : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hdist : ∀ i, |x i - z i| ≤ h) :
    |bernPoly n c x - bernPoly n c z| ≤ 2 * U * (n : ℝ) * (d : ℝ) * h := by
  have hlip := lipschitz_of_partial_bound (by positivity : 0 ≤ 2 * U * (n : ℝ))
    (fun y hy i => ⟨bernGrad n hn c i y, hasDerivAt_bernPoly hn c i y, bernGrad_abs_le hn hU hc i hy⟩) hz hx
  have hsum : ∑ i : Fin d, |x i - z i| ≤ (d : ℝ) * h := by
    calc ∑ i : Fin d, |x i - z i| ≤ ∑ _i : Fin d, h := Finset.sum_le_sum fun i _ => hdist i
      _ = (d : ℝ) * h := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc |bernPoly n c x - bernPoly n c z|
      ≤ (2 * U * (n : ℝ)) * ∑ i : Fin d, |x i - z i| := hlip
    _ ≤ (2 * U * (n : ℝ)) * ((d : ℝ) * h) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * U * (n : ℝ) * (d : ℝ) * h := by ring

lemma bernHess_lipschitz {d : ℕ} {n : ℕ} (hn : 2 ≤ n) {c : (Fin d → Fin (n + 1)) → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hc : ∀ j, |c j| ≤ U) (r s : Fin d)
    {x z : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hdist : ∀ i, |x i - z i| ≤ h) :
    |bernHess n hn c r s x - bernHess n hn c r s z| ≤ 8 * U * (n : ℝ) ^ 3 * (d : ℝ) * h := by
  have hlip := lipschitz_of_partial_bound (by positivity : 0 ≤ 8 * U * (n : ℝ) ^ 3)
    (fun y hy u => bernHess_partial_bound hn hU hc r s u hy) hz hx
  have hsum : ∑ i : Fin d, |x i - z i| ≤ (d : ℝ) * h := by
    calc ∑ i : Fin d, |x i - z i| ≤ ∑ _i : Fin d, h := Finset.sum_le_sum fun i _ => hdist i
      _ = (d : ℝ) * h := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc |bernHess n hn c r s x - bernHess n hn c r s z|
      ≤ (8 * U * (n : ℝ) ^ 3) * ∑ i : Fin d, |x i - z i| := hlip
    _ ≤ (8 * U * (n : ℝ) ^ 3) * ((d : ℝ) * h) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 8 * U * (n : ℝ) ^ 3 * (d : ℝ) * h := by ring

/-! ### Part 4: Second-Derivative Concavity Criterion and Block Hessian Quadratic Forms -/

/-- 1D calculus criterion: if `φ''(t) ≤ 0` on `[0, 1]`, then `(1 - θ) φ(0) + θ φ(1) ≤ φ(θ)` for `θ ∈ [0, 1]`. -/
lemma concave_segment_of_secondDeriv_nonpos {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ'' t ≤ 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * φ 0 + θ * φ 1 ≤ φ θ := by
  by_cases h0 : θ = 0
  · subst h0; simp
  by_cases h1' : θ = 1
  · subst h1'; simp
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ1 h1')
  obtain ⟨c₁, hc₁, hm1⟩ := exists_mvt_Ioo hθ_pos (fun t ht => h1 t ⟨ht.1, ht.2.trans hθ1⟩)
  obtain ⟨c₂, hc₂, hm2⟩ := exists_mvt_Ioo (lt_of_le_of_ne hθ1 h1') (fun t ht => h1 t ⟨hθ0.trans ht.1, ht.2⟩)
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨c₃, hc₃, hm3⟩ := exists_mvt_Ioo hc12
    (fun t ht => h2 t ⟨hc₁.1.le.trans ht.1, ht.2.trans hc₂.2.le⟩)
  have hle_deriv : φ' c₂ ≤ φ' c₁ := by
    have hneg : φ'' c₃ ≤ 0 := hnn c₃ ⟨hc₁.1.le.trans hc₃.1.le, hc₃.2.le.trans hc₂.2.le⟩
    nlinarith [hm3, hc12]
  have hq1 : φ θ - φ 0 = θ * φ' c₁ := by linarith
  have hq2 : φ 1 - φ θ = (1 - θ) * φ' c₂ := by linarith
  have hmul : θ * (1 - θ) * φ' c₂ ≤ θ * (1 - θ) * φ' c₁ :=
    mul_le_mul_of_nonneg_left hle_deriv (mul_nonneg hθ_pos.le h1mθ_pos.le)
  nlinarith [hq1, hq2, hmul]

/-- Chain rule for a smooth polynomial along an affine segment `t ↦ x + t • w`. -/
lemma hasDerivAt_tensorBernsteinPoly_line {d : ℕ} (deg : Fin d → ℕ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℝ) (x w : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun τ => tensorBernsteinPoly deg c (fun i => x i + τ * w i))
      (∑ r : Fin d, w r * (if hr : 1 ≤ deg r then
        tensorBernsteinPoly (Function.update deg r (deg r - 1))
          (fwdDiffCoeff deg r (by omega) c) (fun i => x i + t * w i) else 0)) t := by
  -- Proof by product rule on each monomial `∏_i bernBasis (deg i) (j i).1 (x i + τ w i)`
  -- and grouping by coordinate `r`.
  have hterm : ∀ j : (i : Fin d) → Fin (deg i + 1),
      HasDerivAt (fun τ => c j * ∏ i : Fin d, bernBasis (deg i) (j i).1 (x i + τ * w i))
        (c j * ∑ r : Fin d,
          (∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (x i + t * w i)) *
          (w r * (if hr : 1 ≤ deg r then
            ((deg r : ℝ) * ((if 0 < (j r).1 then bernBasis (deg r - 1) ((j r).1 - 1) (x r + t * w r) else 0) -
              (if (j r).1 ≤ deg r - 1 then bernBasis (deg r - 1) (j r).1 (x r + t * w r) else 0))) else 0))) t := by
    intro j
    have hfactor : ∀ r : Fin d,
        HasDerivAt (fun τ => bernBasis (deg r) (j r).1 (x r + τ * w r))
          (w r * (if hr : 1 ≤ deg r then
            ((deg r : ℝ) * ((if 0 < (j r).1 then bernBasis (deg r - 1) ((j r).1 - 1) (x r + t * w r) else 0) -
              (if (j r).1 ≤ deg r - 1 then bernBasis (deg r - 1) (j r).1 (x r + t * w r) else 0))) else 0)) t := by
      intro r
      by_cases hr : 1 ≤ deg r
      · simp only [hr, dite_true]
        have hlin : HasDerivAt (fun τ => x r + τ * w r) (w r) t := by
          have h := (hasDerivAt_const t (x r)).add ((hasDerivAt_id t).mul_const (w r))
          refine h.congr_deriv (by ring)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg r ≠ 0)
        have hbd := hasDerivAt_bernBasis_succ m ⟨(j r).1, by omega⟩ (x r + t * w r)
        have hcomp := hbd.comp t hlin
        have hsub : deg r - 1 = m := by omega
        convert hcomp using 1
        · funext τ; simp [hm]
        · simp [hm, hsub]; ring
      · simp only [hr, dite_false, mul_zero]
        have h0 : deg r = 0 := by omega
        have hj0 : (j r).1 = 0 := by have := (j r).2; omega
        have hconst : (fun τ => bernBasis (deg r) (j r).1 (x r + τ * w r)) = fun _ => 1 := by
          funext τ; simp [h0, hj0, bernBasis]
        rw [hconst]; exact hasDerivAt_const t 1
    have hprod := hasDerivAt_finset_prod' (Finset.univ : Finset (Fin d))
      (f := fun r τ => bernBasis (deg r) (j r).1 (x r + τ * w r))
      (f' := fun r _ => w r * (if hr : 1 ≤ deg r then
        ((deg r : ℝ) * ((if 0 < (j r).1 then bernBasis (deg r - 1) ((j r).1 - 1) (x r + t * w r) else 0) -
          (if (j r).1 ≤ deg r - 1 then bernBasis (deg r - 1) (j r).1 (x r + t * w r) else 0))) else 0))
      (fun r _ => hfactor r)
    exact hprod.const_mul (c j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  refine hsum.congr_deriv ?_
  -- Swap `∑_j` and `∑_r` and identify each `r`-summand with the `r`-th partial derivative!
  have hswap :
      ∑ j : (i : Fin d) → Fin (deg i + 1),
        c j * ∑ r : Fin d,
          (∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (x i + t * w i)) *
          (w r * (if hr : 1 ≤ deg r then
            ((deg r : ℝ) * ((if 0 < (j r).1 then bernBasis (deg r - 1) ((j r).1 - 1) (x r + t * w r) else 0) -
              (if (j r).1 ≤ deg r - 1 then bernBasis (deg r - 1) (j r).1 (x r + t * w r) else 0))) else 0)) =
      ∑ r : Fin d, w r * (if hr : 1 ≤ deg r then
        ∑ j : (i : Fin d) → Fin (deg i + 1),
          c j * (∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (x i + t * w i)) *
          ((deg r : ℝ) * ((if 0 < (j r).1 then bernBasis (deg r - 1) ((j r).1 - 1) (x r + t * w r) else 0) -
            (if (j r).1 ≤ deg r - 1 then bernBasis (deg r - 1) (j r).1 (x r + t * w r) else 0))) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : 1 ≤ deg r
    · simp only [hr, dite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp [hr]
  rw [hswap]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : 1 ≤ deg r
  · simp only [hr, dite_true]
    congr 1
    -- Both sides equal the derivative of `τ ↦ tensorBernsteinPoly deg c (Function.update (x + t w) r τ)` at `x r + t w r`!
    let y : Fin d → ℝ := fun i => x i + t * w i
    have hA := hasDerivAt_tensorBernsteinPoly deg r (by omega : deg r = (deg r - 1) + 1) c y
    have hB : HasDerivAt (fun τ => tensorBernsteinPoly deg c (Function.update y r τ))
        (∑ j : (i : Fin d) → Fin (deg i + 1),
          c j * (∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (y i)) *
          ((deg r : ℝ) * ((if 0 < (j r).1 then bernBasis (deg r - 1) ((j r).1 - 1) (y r) else 0) -
            (if (j r).1 ≤ deg r - 1 then bernBasis (deg r - 1) (j r).1 (y r) else 0)))) (y r) := by
      unfold tensorBernsteinPoly
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hfactor_eq : (fun τ => c j * ∏ i : Fin d, bernBasis (deg i) (j i).1 (Function.update y r τ i)) =
          fun τ => (c j * ∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (y i)) *
            bernBasis (deg r) (j r).1 τ := by
        funext τ
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        have he : ∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (Function.update y r τ i) =
            ∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (y i) :=
          Finset.prod_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
        rw [he]; simp [Function.update]; ring
      rw [hfactor_eq]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg r ≠ 0)
      have hbd := (hasDerivAt_bernBasis_succ m ⟨(j r).1, by omega⟩ (y r)).const_mul
        (c j * ∏ i ∈ Finset.univ.erase r, bernBasis (deg i) (j i).1 (y i))
      have hsub : deg r - 1 = m := by omega
      convert hbd using 1
      · funext τ; simp [hm]
      · simp [hm, hsub]
    exact (hA.unique hB).symm
  · simp [hr]

/-- Block-A quadratic form `vᵀ H_{AA} P(x) v` for `v : Fin (k - 1) → ℝ`. -/
noncomputable def quadFormA {k l : ℕ} (H : Fin ((k - 1) + (l - 1)) → Fin ((k - 1) + (l - 1)) → ℝ)
    (v : Fin (k - 1) → ℝ) : ℝ :=
  ∑ r : Fin (k - 1), ∑ s : Fin (k - 1),
    v r * v s * H (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s)

/-- Block-B quadratic form `vᵀ H_{BB} P(x) v` for `v : Fin (l - 1) → ℝ`. -/
noncomputable def quadFormB {k l : ℕ} (H : Fin ((k - 1) + (l - 1)) → Fin ((k - 1) + (l - 1)) → ℝ)
    (v : Fin (l - 1) → ℝ) : ℝ :=
  ∑ r : Fin (l - 1), ∑ s : Fin (l - 1),
    v r * v s * H (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s)

/-- Binary concavity on `Δ_k` implies finite-mixture `IsConcaveA`. -/
private lemma isConcaveA_of_binary' {X Y : Type*} [Fintype X] [Fintype Y]
    {g : ProbDist X → ProbDist Y → ℝ}
    (hbin : ∀ (a₁ a₂ : ProbDist X) (b : ProbDist Y) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
      (1 - θ) * g a₁ b + θ * g a₂ b ≤
        g ⟨fun x => (1 - θ) * a₁.pmf x + θ * a₂.pmf x,
          fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (a₁.nonneg x)) (mul_nonneg hθ0 (a₂.nonneg x)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a₁.sum_one, a₂.sum_one]; ring⟩ b) :
    IsConcaveA g := by
  intro a b m
  induction m generalizing a with
  | zero =>
    intro v ch hbary
    have hv0 : v.pmf 0 = 1 := by simpa using v.sum_one
    have ha : ch 0 = a := probDist_ext' fun x => by
      have := hbary x; simpa [hv0] using this
    simp [hv0, ha]
  | succ m ih =>
    intro v ch hbary
    set w0 := v.pmf 0
    have hw0_nn : 0 ≤ w0 := v.nonneg 0
    have hw0_le : w0 ≤ 1 := (Finset.single_le_sum (fun j _ => v.nonneg j) (Finset.mem_univ 0)).trans_eq v.sum_one
    by_cases hw1 : w0 = 1
    · have hrest : ∀ j : Fin (m + 1), v.pmf j.succ = 0 := by
        intro j
        have hsum : w0 + ∑ i : Fin (m + 1), v.pmf i.succ = 1 := by
          simpa [w0, Fin.sum_univ_succ] using v.sum_one
        have hsum0 : ∑ i : Fin (m + 1), v.pmf i.succ = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => v.nonneg i.succ).mp hsum0 j (Finset.mem_univ j)
      have ha : ch 0 = a := probDist_ext' fun x => by
        have := hbary x; simp [Fin.sum_univ_succ, w0, hw1, hrest] at this; exact this
      simp [Fin.sum_univ_succ, w0, hw1, hrest, ha]
    · have h1mw_pos : 0 < 1 - w0 := sub_pos.mpr (lt_of_le_of_ne hw0_le hw1)
      have hsum_rest : ∑ i : Fin (m + 1), v.pmf i.succ = 1 - w0 := by
        have h := v.sum_one; rw [Fin.sum_univ_succ] at h; linarith
      let v' : ProbDist (Fin (m + 1)) :=
        { pmf := fun i => v.pmf i.succ / (1 - w0)
          nonneg := fun i => div_nonneg (v.nonneg _) h1mw_pos.le
          sum_one := by rw [← Finset.sum_div, hsum_rest, div_self h1mw_pos.ne'] }
      let a' : ProbDist X :=
        { pmf := fun x => ∑ i : Fin (m + 1), v'.pmf i * (ch i.succ).pmf x
          nonneg := fun x => Finset.sum_nonneg fun i _ => mul_nonneg (v'.nonneg i) ((ch i.succ).nonneg x)
          sum_one := by
            rw [Finset.sum_comm]
            calc ∑ i : Fin (m + 1), ∑ x : X, v'.pmf i * (ch i.succ).pmf x
                = ∑ i : Fin (m + 1), v'.pmf i * ∑ x : X, (ch i.succ).pmf x :=
                  Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ i : Fin (m + 1), v'.pmf i :=
                  Finset.sum_congr rfl fun i _ => by rw [(ch i.succ).sum_one, mul_one]
              _ = 1 := v'.sum_one }
      have hih := ih a' v' (fun i => ch i.succ) (fun _ => rfl)
      have hbin_step := hbin a' (ch 0) b hw0_nn hw0_le
      have ha_eq : (⟨fun x => (1 - w0) * a'.pmf x + w0 * (ch 0).pmf x,
          fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hw0_le) (a'.nonneg x)) (mul_nonneg hw0_nn ((ch 0).nonneg x)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a'.sum_one, (ch 0).sum_one]; ring⟩ : ProbDist X) = a := by
        apply probDist_ext'; intro x
        dsimp only [a', v']
        rw [Finset.mul_sum]
        have h1 : ∑ i : Fin (m + 1), (1 - w0) * (v.pmf i.succ / (1 - w0) * (ch i.succ).pmf x) =
            ∑ i : Fin (m + 1), v.pmf i.succ * (ch i.succ).pmf x :=
          Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mul_div_cancel₀ _ h1mw_pos.ne']
        rw [h1]
        conv_rhs => rw [← hbary x, Fin.sum_univ_succ]
        dsimp only [w0]; ring
      rw [ha_eq] at hbin_step
      have hsum_eq : ∑ j : Fin (m + 2), v.pmf j * g (ch j) b =
          w0 * g (ch 0) b + (1 - w0) * ∑ i : Fin (m + 1), v'.pmf i * g (ch i.succ) b := by
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by
          dsimp only [v']; rw [← mul_assoc, mul_div_cancel₀ _ h1mw_pos.ne']
      rw [hsum_eq]
      nlinarith

/-- Binary concavity on `Δ_ℓ` implies finite-mixture `IsConcaveB`. -/
private lemma isConcaveB_of_binary' {X Y : Type*} [Fintype X] [Fintype Y]
    {g : ProbDist X → ProbDist Y → ℝ}
    (hbin : ∀ (a : ProbDist X) (b₁ b₂ : ProbDist Y) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
      (1 - θ) * g a b₁ + θ * g a b₂ ≤
        g a ⟨fun y => (1 - θ) * b₁.pmf y + θ * b₂.pmf y,
          fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (b₁.nonneg y)) (mul_nonneg hθ0 (b₂.nonneg y)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, b₁.sum_one, b₂.sum_one]; ring⟩) :
    IsConcaveB g := by
  have hswap : IsConcaveA (fun b a => g a b) := isConcaveA_of_binary' (fun b₁ b₂ a _ hθ0 hθ1 => hbin a b₁ b₂ hθ0 hθ1)
  intro a b m v ch hbary
  exact hswap b a m v ch hbary

private lemma tensorBernsteinPoly_fwdDiff_congr {d : ℕ} (deg : Fin d → ℕ) (s : Fin d)
    {m₁ m₂ : ℕ} (h1 : deg s = m₁ + 1) (h2 : deg s = m₂ + 1)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℝ) (x : Fin d → ℝ) :
    tensorBernsteinPoly (Function.update deg s m₁) (fwdDiffCoeff deg s h1 c) x =
    tensorBernsteinPoly (Function.update deg s m₂) (fwdDiffCoeff deg s h2 c) x := by
  have hm : m₁ = m₂ := by omega
  subst hm; rfl

/-- Soundness of negative-semidefinite block Hessians: if `vᵀ H_{AA} P(x) v ≤ 0` on `S̃` for all
boundary directions `v ∈ ∂[-1, 1]^{k-1}` and `vᵀ H_{BB} P(x) v ≤ 0` on `S̃` for all
`v ∈ ∂[-1, 1]^{l-1}`, then `P` is separately concave on `Δ_k × Δ_ℓ`. -/
lemma bernPoly_isSepConcave_of_hess_nonpos {k l n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : 2 ≤ n)
    (c : (Fin ((k - 1) + (l - 1)) → Fin (n + 1)) → ℝ)
    (hA : ∀ x ∈ affineSet k l, ∀ v : Fin (k - 1) → ℝ,
      (∀ i, |v i| ≤ 1) → (∃ i, |v i| = 1) → quadFormA (fun r s => bernHess n hn c r s x) v ≤ 0)
    (hB : ∀ x ∈ affineSet k l, ∀ v : Fin (l - 1) → ℝ,
      (∀ j, |v j| ≤ 1) → (∃ j, |v j| = 1) → quadFormB (fun r s => bernHess n hn c r s x) v ≤ 0) :
    let P_prob : ProbDist (Fin k) → ProbDist (Fin l) → ℝ := fun a b =>
      bernPoly n c (combineAB (affineOfProbDist hk a) (affineOfProbDist hl b))
    IsSepConcave P_prob := by
  dsimp only
  have hA_hom : ∀ x ∈ affineSet k l, ∀ w : Fin (k - 1) → ℝ,
      quadFormA (fun r s => bernHess n hn c r s x) w ≤ 0 := by
    intro x hx w
    by_cases hw0 : ∀ i, w i = 0
    · unfold quadFormA; simp [hw0]
    · push_neg at hw0
      obtain ⟨i₀, hi₀⟩ := hw0
      have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty := ⟨i₀, Finset.mem_univ _⟩
      set M := Finset.univ.sup' hne (fun i => |w i|)
      have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hi₀) (Finset.le_sup' (fun i => |w i|) (Finset.mem_univ i₀))
      obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_sup' hne (fun i => |w i|)
      let v : Fin (k - 1) → ℝ := fun i => w i / M
      have hv1 : ∀ i, |v i| ≤ 1 := fun i => by
        dsimp only [v]; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
        exact Finset.le_sup' (fun i => |w i|) (Finset.mem_univ i)
      have hv_bd : ∃ i, |v i| = 1 := ⟨im, by dsimp only [v]; rw [abs_div, abs_of_pos hM_pos, ← him, div_self hM_pos.ne']⟩
      have hquad : quadFormA (fun r s => bernHess n hn c r s x) w =
          M ^ 2 * quadFormA (fun r s => bernHess n hn c r s x) v := by
        unfold quadFormA; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [v]; field_simp [hM_pos.ne']
      rw [hquad]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M) (hA x hx v hv1 hv_bd)
  have hB_hom : ∀ x ∈ affineSet k l, ∀ w : Fin (l - 1) → ℝ,
      quadFormB (fun r s => bernHess n hn c r s x) w ≤ 0 := by
    intro x hx w
    by_cases hw0 : ∀ j, w j = 0
    · unfold quadFormB; simp [hw0]
    · push_neg at hw0
      obtain ⟨j₀, hj₀⟩ := hw0
      have hne : (Finset.univ : Finset (Fin (l - 1))).Nonempty := ⟨j₀, Finset.mem_univ _⟩
      set M := Finset.univ.sup' hne (fun j => |w j|)
      have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hj₀) (Finset.le_sup' (fun j => |w j|) (Finset.mem_univ j₀))
      obtain ⟨jm, _, hjm⟩ := Finset.exists_mem_eq_sup' hne (fun j => |w j|)
      let v : Fin (l - 1) → ℝ := fun j => w j / M
      have hv1 : ∀ j, |v j| ≤ 1 := fun j => by
        dsimp only [v]; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
        exact Finset.le_sup' (fun j => |w j|) (Finset.mem_univ j)
      have hv_bd : ∃ j, |v j| = 1 := ⟨jm, by dsimp only [v]; rw [abs_div, abs_of_pos hM_pos, ← hjm, div_self hM_pos.ne']⟩
      have hquad : quadFormB (fun r s => bernHess n hn c r s x) w =
          M ^ 2 * quadFormB (fun r s => bernHess n hn c r s x) v := by
        unfold quadFormB; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [v]; field_simp [hM_pos.ne']
      rw [hquad]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M) (hB x hx v hv1 hv_bd)
  constructor
  · -- `IsConcaveA` via `isConcaveA_of_binary'`
    refine isConcaveA_of_binary' (fun a₁ a₂ b θ hθ0 hθ1 => ?_)
    let u₁ := affineOfProbDist hk a₁
    let u₂ := affineOfProbDist hk a₂
    let vb := affineOfProbDist hl b
    let x₀ := combineAB u₁ vb
    let wA : Fin (k - 1) → ℝ := fun i => u₂ i - u₁ i
    let w := combineAB wA (fun _ : Fin (l - 1) => (0 : ℝ))
    have hline : ∀ t : ℝ, (fun idx => x₀ idx + t * w idx) =
        combineAB (fun i => (1 - t) * u₁ i + t * u₂ i) vb := fun t => by
      funext idx
      refine Fin.addCases (fun i => by simp [x₀, w, wA, combineAB]; ring)
        (fun j => by simp [x₀, w, combineAB]) idx
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun idx => x₀ idx + t * w idx) ∈ affineSet k l := fun t ht => by
      rw [hline t]
      refine ⟨⟨fun i => by
          simp only [splitA_combineAB]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((affineOfProbDist_mem hk a₁).1 i))
            (mul_nonneg ht.1 ((affineOfProbDist_mem hk a₂).1 i)), ?_⟩,
        by simp only [affineSet, splitB_combineAB]; exact affineOfProbDist_mem hl b⟩
      simp only [splitA_combineAB, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := (affineOfProbDist_mem hk a₁).2
      have h2 := (affineOfProbDist_mem hk a₂).2
      nlinarith [ht.1, ht.2]
    let φ : ℝ → ℝ := fun t => bernPoly n c (fun idx => x₀ idx + t * w idx)
    let φ' : ℝ → ℝ := fun t => ∑ r : Fin (k - 1), wA r * bernGrad n (by omega) c (Fin.castAdd (l - 1) r) (fun idx => x₀ idx + t * w idx)
    let φ'' : ℝ → ℝ := fun t => quadFormA (fun r s => bernHess n hn c r s (fun idx => x₀ idx + t * w idx)) wA
    have hφ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ => by
      have hd := hasDerivAt_tensorBernsteinPoly_line (fun _ => n) c x₀ w t
      refine hd.congr_deriv ?_
      dsimp only [φ']
      rw [Fin.sum_univ_add]
      have hzero : ∀ j : Fin (l - 1), w (Fin.natAdd (k - 1) j) = 0 := fun j => by simp [w, combineAB]
      simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ => by
        have hn1 : 1 ≤ n := by omega
        simp [w, combineAB, bernGrad, hn1]
    have hφ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t _ => by
      have hsum : HasDerivAt φ'
          (∑ r : Fin (k - 1), wA r * ∑ s : Fin (k - 1), wA s *
            bernHess n hn c (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s) (fun idx => x₀ idx + t * w idx)) t := by
        refine HasDerivAt.fun_sum fun r _ => (HasDerivAt.const_mul (wA r) ?_)
        have hd := hasDerivAt_tensorBernsteinPoly_line (Function.update (fun _ => n) (Fin.castAdd (l - 1) r) (n - 1))
          (fwdDiffCoeff (fun _ => n) (Fin.castAdd (l - 1) r) (m := n - 1) (by omega) c) x₀ w t
        refine hd.congr_deriv ?_
        rw [Fin.sum_univ_add]
        have hzero : ∀ j : Fin (l - 1), w (Fin.natAdd (k - 1) j) = 0 := fun j => by simp [w, combineAB]
        simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hpos : 1 ≤ Function.update (fun _ : Fin ((k - 1) + (l - 1)) => n) (Fin.castAdd (l - 1) r) (n - 1) (Fin.castAdd (l - 1) s) := by
          by_cases hs : s = r <;> simp [Function.update, hs] <;> omega
        simp only [w, combineAB, Fin.addCases_left, hpos, dite_true, bernHess]
        congr 1
        exact tensorBernsteinPoly_fwdDiff_congr _ _ _ _ _ _
      refine hsum.congr_deriv ?_
      unfold φ'' quadFormA
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    have hseg := concave_segment_of_secondDeriv_nonpos hφ1 hφ2
      (fun t ht => hA_hom _ (hmem t ht) wA) hθ0 hθ1
    have h0 : φ 0 = bernPoly n c (combineAB u₁ vb) := by simp [φ, hline]
    have h1 : φ 1 = bernPoly n c (combineAB u₂ vb) := by simp [φ, hline]
    have hmix_eq : affineOfProbDist hk ⟨fun x => (1 - θ) * a₁.pmf x + θ * a₂.pmf x,
          fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (a₁.nonneg x)) (mul_nonneg hθ0 (a₂.nonneg x)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a₁.sum_one, a₂.sum_one]; ring⟩ =
        fun i => (1 - θ) * u₁ i + θ * u₂ i := by
      funext i; simp [affineOfProbDist, u₁, u₂]
    have hθ : φ θ = bernPoly n c (combineAB (affineOfProbDist hk ⟨fun x => (1 - θ) * a₁.pmf x + θ * a₂.pmf x,
          fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (a₁.nonneg x)) (mul_nonneg hθ0 (a₂.nonneg x)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a₁.sum_one, a₂.sum_one]; ring⟩) vb) := by
      rw [hmix_eq]; simp [φ, hline]
    rw [h0, h1, hθ] at hseg
    linarith
  · -- `IsConcaveB` via `isConcaveB_of_binary'` (symmetric)
    refine isConcaveB_of_binary' (fun a b₁ b₂ θ hθ0 hθ1 => ?_)
    let ua := affineOfProbDist hk a
    let v₁ := affineOfProbDist hl b₁
    let v₂ := affineOfProbDist hl b₂
    let x₀ := combineAB ua v₁
    let wB : Fin (l - 1) → ℝ := fun j => v₂ j - v₁ j
    let w := combineAB (fun _ : Fin (k - 1) => (0 : ℝ)) wB
    have hline : ∀ t : ℝ, (fun idx => x₀ idx + t * w idx) =
        combineAB ua (fun j => (1 - t) * v₁ j + t * v₂ j) := fun t => by
      funext idx
      refine Fin.addCases (fun i => by simp [x₀, w, combineAB])
        (fun j => by simp [x₀, w, wB, combineAB]; ring) idx
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun idx => x₀ idx + t * w idx) ∈ affineSet k l := fun t ht => by
      rw [hline t]
      refine ⟨by simp only [splitA_combineAB]; exact affineOfProbDist_mem hk a,
        ⟨fun j => by
          simp only [splitB_combineAB]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((affineOfProbDist_mem hl b₁).1 j))
            (mul_nonneg ht.1 ((affineOfProbDist_mem hl b₂).1 j)), ?_⟩⟩
      simp only [splitB_combineAB, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := (affineOfProbDist_mem hl b₁).2
      have h2 := (affineOfProbDist_mem hl b₂).2
      nlinarith [ht.1, ht.2]
    let φ : ℝ → ℝ := fun t => bernPoly n c (fun idx => x₀ idx + t * w idx)
    let φ' : ℝ → ℝ := fun t => ∑ r : Fin (l - 1), wB r * bernGrad n (by omega) c (Fin.natAdd (k - 1) r) (fun idx => x₀ idx + t * w idx)
    let φ'' : ℝ → ℝ := fun t => quadFormB (fun r s => bernHess n hn c r s (fun idx => x₀ idx + t * w idx)) wB
    have hφ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ => by
      have hd := hasDerivAt_tensorBernsteinPoly_line (fun _ => n) c x₀ w t
      refine hd.congr_deriv ?_
      dsimp only [φ']
      rw [Fin.sum_univ_add]
      have hzero : ∀ i : Fin (k - 1), w (Fin.castAdd (l - 1) i) = 0 := fun i => by simp [w, combineAB]
      simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun r _ => by
        have hn1 : 1 ≤ n := by omega
        simp [w, combineAB, bernGrad, hn1]
    have hφ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t _ => by
      have hsum : HasDerivAt φ'
          (∑ r : Fin (l - 1), wB r * ∑ s : Fin (l - 1), wB s *
            bernHess n hn c (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s) (fun idx => x₀ idx + t * w idx)) t := by
        refine HasDerivAt.fun_sum fun r _ => (HasDerivAt.const_mul (wB r) ?_)
        have hd := hasDerivAt_tensorBernsteinPoly_line (Function.update (fun _ => n) (Fin.natAdd (k - 1) r) (n - 1))
          (fwdDiffCoeff (fun _ => n) (Fin.natAdd (k - 1) r) (m := n - 1) (by omega) c) x₀ w t
        refine hd.congr_deriv ?_
        rw [Fin.sum_univ_add]
        have hzero : ∀ i : Fin (k - 1), w (Fin.castAdd (l - 1) i) = 0 := fun i => by simp [w, combineAB]
        simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hpos : 1 ≤ Function.update (fun _ : Fin ((k - 1) + (l - 1)) => n) (Fin.natAdd (k - 1) r) (n - 1) (Fin.natAdd (k - 1) s) := by
          by_cases hs : s = r <;> simp [Function.update, hs] <;> omega
        simp only [w, combineAB, Fin.addCases_right, hpos, dite_true, bernHess]
        congr 1
        exact tensorBernsteinPoly_fwdDiff_congr _ _ _ _ _ _
      refine hsum.congr_deriv ?_
      unfold φ'' quadFormB
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    have hseg := concave_segment_of_secondDeriv_nonpos hφ1 hφ2
      (fun t ht => hB_hom _ (hmem t ht) wB) hθ0 hθ1
    have h0 : φ 0 = bernPoly n c (combineAB ua v₁) := by simp [φ, hline]
    have h1 : φ 1 = bernPoly n c (combineAB ua v₂) := by simp [φ, hline]
    have hmix_eq : affineOfProbDist hl ⟨fun y => (1 - θ) * b₁.pmf y + θ * b₂.pmf y,
          fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (b₁.nonneg y)) (mul_nonneg hθ0 (b₂.nonneg y)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, b₁.sum_one, b₂.sum_one]; ring⟩ =
        fun j => (1 - θ) * v₁ j + θ * v₂ j := by
      funext j; simp [affineOfProbDist, v₁, v₂]
    have hθ : φ θ = bernPoly n c (combineAB ua (affineOfProbDist hl ⟨fun y => (1 - θ) * b₁.pmf y + θ * b₂.pmf y,
          fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (b₁.nonneg y)) (mul_nonneg hθ0 (b₂.nonneg y)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, b₁.sum_one, b₂.sum_one]; ring⟩)) := by
      rw [hmix_eq]; simp [φ, hline]
    rw [h0, h1, hθ] at hseg
    linarith

/-! ### Part 5: `C³` Mollification Witness for `G_λ` and Bernstein Representation of `x_i²` -/

/-- Exact tensor Bernstein representation of `x_r²` for `n ≥ 2`:
`x_r² = ∑_j (j_r (j_r - 1) / (n (n - 1))) ∏_i B_{n, j_i}(x_i)`. -/
lemma coord_sq_eq_bernPoly {d n : ℕ} (hn : 2 ≤ n) (r : Fin d) (x : Fin d → ℝ) :
    (x r) ^ 2 = bernPoly n
      (fun j => ((j r).1 : ℝ) * (((j r).1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold bernPoly tensorBernsteinPoly
  have hcomm : ∑ j : Fin d → Fin (n + 1),
      ((j r).1 : ℝ) * (((j r).1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) *
        ∏ i : Fin d, bernBasis n (j i).1 (x i) =
      ∑ j : Fin d → Fin (n + 1),
        (∏ i : Fin d, bernBasis n (j i).1 (x i)) *
          (((j r).1 : ℝ) * (((j r).1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hcomm, sum_tensorBernsteinPoly_coord (fun _ => n) x r
    (f := fun k => (k.1 : ℝ) * ((k.1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)))]
  have hfall : ∑ k : Fin (n + 1), bernBasis n k.1 (x r) * ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) * (x r) ^ 2 := by
    have h1 := sum_bernBasis_mul_sq_sub n (x r)
    have h2 := sum_bernBasis_mul_idx n (x r)
    have h3 := sum_bernBasis n (x r)
    have hexp : ∀ k : Fin (n + 1),
        bernBasis n k.1 (x r) * ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) =
        bernBasis n k.1 (x r) * ((k.1 : ℝ) - (n : ℝ) * (x r)) ^ 2 +
        (2 * (n : ℝ) * (x r) - 1) * (bernBasis n k.1 (x r) * (k.1 : ℝ)) -
        ((n : ℝ) * (x r)) ^ 2 * bernBasis n k.1 (x r) := fun k => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
    ring
  have hdiv : ∑ k : Fin (n + 1),
      bernBasis n k.1 (x r) * ((k.1 : ℝ) * ((k.1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) =
      (∑ k : Fin (n + 1), bernBasis n k.1 (x r) * ((k.1 : ℝ) * ((k.1 : ℝ) - 1))) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiv, hfall, mul_div_cancel_left₀ _ (mul_ne_zero hn_pos.ne' hnm1_pos.ne')]

/-- Exact 1D derivatives of `c3Kernel` up to order `3`, globally on `ℝ`. -/
lemma hasDerivAt_c3Kernel (t : ℝ) : HasDerivAt c3Kernel (c3KernelDeriv1 t) t := by
  by_cases h1 : |t| < 1
  · have hopen : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2
    have heq : c3Kernel =ᶠ[𝓝 t] fun s => (315 / 256 : ℝ) * (1 - s ^ 2) ^ 4 := by
      filter_upwards [hopen] with s hs
      simp [c3Kernel, abs_le.mpr ⟨hs.1.le, hs.2.le⟩]
    have hd : HasDerivAt (fun s => (315 / 256 : ℝ) * (1 - s ^ 2) ^ 4) (-(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3) t := by
      have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      convert (hsq.pow 4).const_mul (315 / 256 : ℝ) using 1; ring
    have ht_le : |t| ≤ 1 := h1.le
    simpa [c3KernelDeriv1, ht_le] using hd.congr_of_eventuallyEq heq
  · by_cases hgt : 1 < |t|
    · have hopen : { s : ℝ | 1 < |s| } ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have heq : c3Kernel =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen] with s hs
        simp [c3Kernel, not_le.mpr hs]
      simpa [c3KernelDeriv1, not_le.mpr hgt] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · have heq1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp h1)
      have hsq1 : t ^ 2 = 1 := by rw [← sq_abs, heq1, one_pow]
      have hval0 : c3KernelDeriv1 t = 0 := by simp [c3KernelDeriv1, heq1, hsq1]
      rw [hval0, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ s : ℝ, s ≠ 0 → |s⁻¹ * (c3Kernel (t + s) - c3Kernel t)| ≤ (315 / 256 : ℝ) * |s| ^ 3 * (2 + |s|) ^ 4 := by
        intro s hs
        have hct : c3Kernel t = 0 := by simp [c3Kernel, heq1, hsq1]
        rw [hct, sub_zero, abs_mul, abs_inv]
        by_cases hts : |t + s| ≤ 1
        · simp only [c3Kernel, hts, ite_true]
          have h1m : |1 - (t + s) ^ 2| ≤ |s| * (2 + |s|) := by
            have : 1 - (t + s) ^ 2 = -(s * (2 * t + s)) := by linarith [hsq1]
            rw [this, abs_neg, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
            calc |2 * t + s| ≤ |2 * t| + |s| := abs_add_le _ _
              _ = 2 + |s| := by rw [abs_mul, abs_of_pos two_pos, heq1, mul_one]
          have h4 : |(315 / 256 : ℝ) * (1 - (t + s) ^ 2) ^ 4| ≤ (315 / 256 : ℝ) * (|s| * (2 + |s|)) ^ 4 := by
            rw [abs_mul, abs_of_pos (by norm_num), abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1m 4) (by norm_num)
          calc |s|⁻¹ * |(315 / 256 : ℝ) * (1 - (t + s) ^ 2) ^ 4|
              ≤ |s|⁻¹ * ((315 / 256 : ℝ) * (|s| * (2 + |s|)) ^ 4) :=
                mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr (abs_nonneg s))
            _ = (315 / 256 : ℝ) * |s| ^ 3 * (2 + |s|) ^ 4 := by
                have hne : |s| ≠ 0 := abs_ne_zero.mpr hs
                rw [mul_pow]; field_simp [hne]
        · simp only [c3Kernel, hts, ite_false, abs_zero, mul_zero]; positivity
      refine squeeze_zero_norm' ?_ (by
        have hc : Continuous (fun s : ℝ => (315 / 256 : ℝ) * |s| ^ 3 * (2 + |s|) ^ 4) := by fun_prop
        simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [Real.norm_eq_abs] using hbound s hs

lemma hasDerivAt_c3KernelDeriv1 (t : ℝ) : HasDerivAt c3KernelDeriv1 (c3KernelDeriv2 t) t := by
  by_cases h1 : |t| < 1
  · have hopen : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2
    have heq : c3KernelDeriv1 =ᶠ[𝓝 t] fun s => -(315 / 32 : ℝ) * s * (1 - s ^ 2) ^ 3 := by
      filter_upwards [hopen] with s hs
      simp [c3KernelDeriv1, abs_le.mpr ⟨hs.1.le, hs.2.le⟩]
    have hd : HasDerivAt (fun s => -(315 / 32 : ℝ) * s * (1 - s ^ 2) ^ 3)
        ((315 / 32 : ℝ) * (1 - t ^ 2) ^ 2 * (7 * t ^ 2 - 1)) t := by
      have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      have hmul := ((hasDerivAt_id t).const_mul (-(315 / 32 : ℝ))).mul (hsq.pow 3)
      refine hmul.congr_deriv ?_
      dsimp only [Pi.pow_apply, id_eq]; ring
    simpa [c3KernelDeriv2, h1.le] using hd.congr_of_eventuallyEq heq
  · by_cases hgt : 1 < |t|
    · have hopen : { s : ℝ | 1 < |s| } ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have heq : c3KernelDeriv1 =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen] with s hs; simp [c3KernelDeriv1, not_le.mpr hs]
      simpa [c3KernelDeriv2, not_le.mpr hgt] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · have heq1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp h1)
      have hsq1 : t ^ 2 = 1 := by rw [← sq_abs, heq1, one_pow]
      have hval0 : c3KernelDeriv2 t = 0 := by simp [c3KernelDeriv2, heq1, hsq1]
      rw [hval0, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ s : ℝ, s ≠ 0 → |s⁻¹ * (c3KernelDeriv1 (t + s) - c3KernelDeriv1 t)| ≤
          (315 / 32 : ℝ) * (1 + |s|) * |s| ^ 2 * (2 + |s|) ^ 3 := by
        intro s hs
        have hct : c3KernelDeriv1 t = 0 := by simp [c3KernelDeriv1, heq1, hsq1]
        rw [hct, sub_zero, abs_mul, abs_inv]
        by_cases hts : |t + s| ≤ 1
        · simp only [c3KernelDeriv1, hts, ite_true]
          have h1m : |1 - (t + s) ^ 2| ≤ |s| * (2 + |s|) := by
            have : 1 - (t + s) ^ 2 = -(s * (2 * t + s)) := by linarith [hsq1]
            rw [this, abs_neg, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
            calc |2 * t + s| ≤ |2 * t| + |s| := abs_add_le _ _
              _ = 2 + |s| := by rw [abs_mul, abs_of_pos two_pos, heq1, mul_one]
          have hts_le : |t + s| ≤ 1 + |s| := by
            calc |t + s| ≤ |t| + |s| := abs_add_le _ _
              _ = 1 + |s| := by rw [heq1]
          have h3 : |-(315 / 32 : ℝ) * (t + s) * (1 - (t + s) ^ 2) ^ 3| ≤
              (315 / 32 : ℝ) * (1 + |s|) * (|s| * (2 + |s|)) ^ 3 := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
            have h1 := mul_le_mul_of_nonneg_left hts_le (by norm_num : (0 : ℝ) ≤ 315 / 32)
            exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h1m 3) (by positivity) (by positivity)
          calc |s|⁻¹ * |-(315 / 32 : ℝ) * (t + s) * (1 - (t + s) ^ 2) ^ 3|
              ≤ |s|⁻¹ * ((315 / 32 : ℝ) * (1 + |s|) * (|s| * (2 + |s|)) ^ 3) :=
                mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (abs_nonneg s))
            _ = (315 / 32 : ℝ) * (1 + |s|) * |s| ^ 2 * (2 + |s|) ^ 3 := by
                have hne : |s| ≠ 0 := abs_ne_zero.mpr hs
                rw [mul_pow]; field_simp [hne]
        · simp only [c3KernelDeriv1, hts, ite_false, abs_zero, mul_zero]; positivity
      refine squeeze_zero_norm' ?_ (by
        have hc : Continuous (fun s : ℝ => (315 / 32 : ℝ) * (1 + |s|) * |s| ^ 2 * (2 + |s|) ^ 3) := by fun_prop
        simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [Real.norm_eq_abs] using hbound s hs

lemma hasDerivAt_c3KernelDeriv2 (t : ℝ) : HasDerivAt c3KernelDeriv2 (c3KernelDeriv3 t) t := by
  by_cases h1 : |t| < 1
  · have hopen : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2
    have heq : c3KernelDeriv2 =ᶠ[𝓝 t] fun s => (315 / 32 : ℝ) * (1 - s ^ 2) ^ 2 * (7 * s ^ 2 - 1) := by
      filter_upwards [hopen] with s hs
      simp [c3KernelDeriv2, abs_le.mpr ⟨hs.1.le, hs.2.le⟩]
    have hd : HasDerivAt (fun s => (315 / 32 : ℝ) * (1 - s ^ 2) ^ 2 * (7 * s ^ 2 - 1))
        ((945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)) t := by
      have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      have h7 : HasDerivAt (fun s : ℝ => 7 * s ^ 2 - 1) (14 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (7 : ℝ)).sub (hasDerivAt_const t (1 : ℝ)) using 1; ring
      have hmul := ((hsq.pow 2).const_mul (315 / 32 : ℝ)).mul h7
      refine hmul.congr_deriv ?_
      dsimp only [Pi.pow_apply, id_eq]; ring
    simpa [c3KernelDeriv3, h1.le] using hd.congr_of_eventuallyEq heq
  · by_cases hgt : 1 < |t|
    · have hopen : { s : ℝ | 1 < |s| } ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have heq : c3KernelDeriv2 =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen] with s hs; simp [c3KernelDeriv2, not_le.mpr hs]
      simpa [c3KernelDeriv3, not_le.mpr hgt] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · have heq1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp h1)
      have hsq1 : t ^ 2 = 1 := by rw [← sq_abs, heq1, one_pow]
      have hval0 : c3KernelDeriv3 t = 0 := by simp [c3KernelDeriv3, heq1, hsq1]
      rw [hval0, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ s : ℝ, s ≠ 0 → |s⁻¹ * (c3KernelDeriv2 (t + s) - c3KernelDeriv2 t)| ≤
          (315 / 32 : ℝ) * |s| * (2 + |s|) ^ 2 * (7 * (1 + |s|) ^ 2 + 1) := by
        intro s hs
        have hct : c3KernelDeriv2 t = 0 := by simp [c3KernelDeriv2, heq1, hsq1]
        rw [hct, sub_zero, abs_mul, abs_inv]
        by_cases hts : |t + s| ≤ 1
        · simp only [c3KernelDeriv2, hts, ite_true]
          have h1m : |1 - (t + s) ^ 2| ≤ |s| * (2 + |s|) := by
            have : 1 - (t + s) ^ 2 = -(s * (2 * t + s)) := by linarith [hsq1]
            rw [this, abs_neg, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
            calc |2 * t + s| ≤ |2 * t| + |s| := abs_add_le _ _
              _ = 2 + |s| := by rw [abs_mul, abs_of_pos two_pos, heq1, mul_one]
          have h7 : |7 * (t + s) ^ 2 - 1| ≤ 7 * (1 + |s|) ^ 2 + 1 := by
            have hts_le : |t + s| ≤ 1 + |s| := by
              calc |t + s| ≤ |t| + |s| := abs_add_le _ _
                _ = 1 + |s| := by rw [heq1]
            calc |7 * (t + s) ^ 2 - 1| ≤ |7 * (t + s) ^ 2| + |1| := abs_sub _ _
              _ = 7 * |t + s| ^ 2 + 1 := by rw [abs_mul, abs_of_pos (by norm_num), abs_pow, abs_one]
              _ ≤ 7 * (1 + |s|) ^ 2 + 1 := by
                  have := pow_le_pow_left₀ (abs_nonneg _) hts_le 2; linarith
          have h2 : |(315 / 32 : ℝ) * (1 - (t + s) ^ 2) ^ 2 * (7 * (t + s) ^ 2 - 1)| ≤
              (315 / 32 : ℝ) * (|s| * (2 + |s|)) ^ 2 * (7 * (1 + |s|) ^ 2 + 1) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
            have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1m 2)
              (by norm_num : (0 : ℝ) ≤ 315 / 32)
            exact mul_le_mul h1 h7 (abs_nonneg _) (by positivity)
          calc |s|⁻¹ * |(315 / 32 : ℝ) * (1 - (t + s) ^ 2) ^ 2 * (7 * (t + s) ^ 2 - 1)|
              ≤ |s|⁻¹ * ((315 / 32 : ℝ) * (|s| * (2 + |s|)) ^ 2 * (7 * (1 + |s|) ^ 2 + 1)) :=
                mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (abs_nonneg s))
            _ = (315 / 32 : ℝ) * |s| * (2 + |s|) ^ 2 * (7 * (1 + |s|) ^ 2 + 1) := by
                have hne : |s| ≠ 0 := abs_ne_zero.mpr hs
                rw [mul_pow]; field_simp [hne]
        · simp only [c3KernelDeriv2, hts, ite_false, abs_zero, mul_zero]; positivity
      refine squeeze_zero_norm' ?_ (by
        have hc : Continuous (fun s : ℝ => (315 / 32 : ℝ) * |s| * (2 + |s|) ^ 2 * (7 * (1 + |s|) ^ 2 + 1)) := by fun_prop
        simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [Real.norm_eq_abs] using hbound s hs

/-- Unified 1D `C³` kernel derivative family `c3Deriv m t` for `m ∈ {0, 1, 2, 3}`. -/
noncomputable def c3Deriv : ℕ → ℝ → ℝ
  | 0 => c3Kernel
  | 1 => c3KernelDeriv1
  | 2 => c3KernelDeriv2
  | _ => c3KernelDeriv3

lemma c3Deriv_support {m : ℕ} {t : ℝ} (ht : 1 < |t|) : c3Deriv m t = 0 := by
  have hnot : ¬(|t| ≤ 1) := not_le.mpr ht
  match m with
  | 0 => simp [c3Deriv, c3Kernel, hnot]
  | 1 => simp [c3Deriv, c3KernelDeriv1, hnot]
  | 2 => simp [c3Deriv, c3KernelDeriv2, hnot]
  | m + 3 => simp [c3Deriv, c3KernelDeriv3, hnot]

private lemma c3Kernel_support {t : ℝ} (ht : 1 < |t|) : c3Kernel t = 0 :=
  c3Deriv_support (m := 0) ht

lemma c3Deriv_abs_le (m : ℕ) (t : ℝ) : |c3Deriv m t| ≤ 600 := by
  by_cases h : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have h1mt2 : 0 ≤ 1 - t ^ 2 := by linarith
    have h1mt2_le : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
    have habs_t : |t| ≤ 1 := h
    match m with
    | 0 =>
      simp only [c3Deriv, c3Kernel, h, ite_true, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 315 / 256), abs_pow]
      have : |1 - t ^ 2| ^ 4 ≤ 1 := by rw [abs_of_nonneg h1mt2]; exact pow_le_one₀ h1mt2 h1mt2_le
      linarith
    | 1 =>
      simp only [c3Deriv, c3KernelDeriv1, h, ite_true, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 315 / 32), abs_pow]
      have : |1 - t ^ 2| ^ 3 ≤ 1 := by rw [abs_of_nonneg h1mt2]; exact pow_le_one₀ h1mt2 h1mt2_le
      nlinarith [abs_nonneg t]
    | 2 =>
      simp only [c3Deriv, c3KernelDeriv2, h, ite_true, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 315 / 32), abs_pow]
      have h1 : |1 - t ^ 2| ^ 2 ≤ 1 := by rw [abs_of_nonneg h1mt2]; exact pow_le_one₀ h1mt2 h1mt2_le
      have h2 : |7 * t ^ 2 - 1| ≤ 7 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg (1 - t ^ 2)]
    | m + 3 =>
      simp only [c3Deriv, c3KernelDeriv3, h, ite_true, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 945 / 16)]
      have h1 : |1 - t ^ 2| ≤ 1 := by rw [abs_of_nonneg h1mt2]; exact h1mt2_le
      have h2 : |3 - 7 * t ^ 2| ≤ 7 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
      have hprod : |t| * |1 - t ^ 2| ≤ 1 := mul_le_one₀ habs_t (abs_nonneg _) h1
      nlinarith [abs_nonneg t, abs_nonneg (1 - t ^ 2), abs_nonneg (3 - 7 * t ^ 2)]
  · rw [c3Deriv_support (not_le.mp h), abs_zero]; norm_num

lemma continuous_c3Deriv (m : ℕ) : Continuous (c3Deriv m) := by
  match m with
  | 0 => exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_c3Kernel t).continuousAt
  | 1 => exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_c3KernelDeriv1 t).continuousAt
  | 2 => exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_c3KernelDeriv2 t).continuousAt
  | m + 3 =>
    have hcont_poly : Continuous (fun t : ℝ => (945 / 16 : ℝ) * t * (1 - t ^ 2) * (3 - 7 * t ^ 2)) := by fun_prop
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h1 : |t| < 1
    · have hopen : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2
      refine hcont_poly.continuousAt.congr ?_
      filter_upwards [hopen] with s hs
      simp [c3Deriv, c3KernelDeriv3, abs_le.mpr ⟨hs.1.le, hs.2.le⟩]
    · by_cases hgt : 1 < |t|
      · have hopen : { s : ℝ | 1 < |s| } ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hopen] with s hs
        simp [c3Deriv, c3KernelDeriv3, not_le.mpr hs]
      · have heq1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp h1)
        have hsq1 : t ^ 2 = 1 := by rw [← sq_abs, heq1, one_pow]
        have h0 : c3Deriv (m + 3) t = 0 := by simp [c3Deriv, c3KernelDeriv3, heq1, hsq1]
        rw [ContinuousAt, h0]
        refine squeeze_zero_norm' (a := fun s => |(945 / 16 : ℝ) * s * (1 - s ^ 2) * (3 - 7 * s ^ 2)|) ?_ ?_
        · filter_upwards with s
          by_cases hs : |s| ≤ 1
          · simp only [c3Deriv, c3KernelDeriv3, hs, ite_true, Real.norm_eq_abs]; exact le_rfl
          · simp only [c3Deriv, c3KernelDeriv3, hs, ite_false, Real.norm_eq_abs, abs_zero]
            exact abs_nonneg _
        · have hlim := hcont_poly.abs.continuousAt (x := t)
          simpa [hsq1] using hlim.tendsto

lemma l1_c3Deriv_le (m : ℕ) :
    ∫ t : ℝ, |c3Deriv m t| ≤ (if m = 0 then 1 else 46) := by
  have hIcc : ∫ t : ℝ, |c3Deriv m t| = ∫ t in Set.Icc (-1 : ℝ) 1, |c3Deriv m t| := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hgt : 1 < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [c3Deriv_support hgt]
  rw [hIcc]
  match m with
  | 0 =>
    simp only [ite_true]
    have hnn : (fun t => |c3Deriv 0 t|) = c3Kernel := funext fun t => abs_of_nonneg (c3Kernel_nonneg t)
    rw [hnn, integral_c3Kernel_eq_one]
  | 1 =>
    simp only [one_ne_zero, ite_false]
    change ∫ t in Set.Icc (-1 : ℝ) 1, |c3KernelDeriv1 t| ≤ 46
    rw [l1_c3KernelDeriv1_eq]; norm_num
  | 2 =>
    simp only [OfNat.ofNat_ne_zero, ite_false]
    change ∫ t in Set.Icc (-1 : ℝ) 1, |c3KernelDeriv2 t| ≤ 46
    exact l1_c3KernelDeriv2_le
  | m + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false]
    change ∫ t in Set.Icc (-1 : ℝ) 1, |c3KernelDeriv3 t| ≤ 46
    rw [l1_c3KernelDeriv3_eq]; norm_num

/-- Scaled 1D derivative `ρ^{-(m+1)} ψ^{(m)}(u / ρ)` with `∫ |·| ≤ (if m=0 then 1 else 46) * ρ^{-m}`. -/
lemma l1_c3Deriv_scaled_le {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    ∫ z : ℝ, |ρ⁻¹ ^ (m + 1) * c3Deriv m ((a - z) / ρ)| ≤
      (if m = 0 then 1 else 46) * ρ⁻¹ ^ m := by
  have hsub : ∀ z : ℝ, |ρ⁻¹ ^ (m + 1) * c3Deriv m ((a - z) / ρ)| =
      ρ⁻¹ ^ (m + 1) * |c3Deriv m ((a - z) / ρ)| := fun z => by
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hρ) _)]
  simp_rw [hsub, MeasureTheory.integral_const_mul]
  have hchg : ∫ z : ℝ, |c3Deriv m ((a - z) / ρ)| = ρ * ∫ t : ℝ, |c3Deriv m t| := by
    have h1 := MeasureTheory.integral_sub_left_eq_self (fun u => |c3Deriv m (u / ρ)|) volume a
    rw [h1]
    have h2 : ∫ u : ℝ, |c3Deriv m (u / ρ)| = |ρ| * ∫ t : ℝ, |c3Deriv m t| := by
      simpa [div_eq_inv_mul] using Measure.integral_comp_mul_left (fun t => |c3Deriv m t|) (ρ⁻¹)
    rw [h2, abs_of_pos hρ]
  rw [hchg]
  have hpow : ρ⁻¹ ^ (m + 1) * (ρ * ∫ t : ℝ, |c3Deriv m t|) = ρ⁻¹ ^ m * ∫ t : ℝ, |c3Deriv m t| := by
    rw [pow_succ]; field_simp [hρ.ne']
  rw [hpow, mul_comm]
  exact mul_le_mul_of_nonneg_right (l1_c3Deriv_le m) (pow_nonneg (inv_nonneg.mpr hρ.le) m)

/-- Product `C³` mollification of `G̃ : (Fin d → ℝ) → ℝ` with shrinkage `T_η(x) = (1 - η) x + η s₀`
and bandwidth `ρ > 0`. -/
noncomputable def c3Mollify {d : ℕ} (Gtilde : (Fin d → ℝ) → ℝ) (s₀ : Fin d → ℝ)
    (η ρ : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ z : Fin d → ℝ, Gtilde z * ∏ i : Fin d, ρ⁻¹ * c3Kernel ((((1 - η) * x i + η * s₀ i) - z i) / ρ)

/-- Helper: partial derivative `∂^α` of `c3Mollify` for multi-index `α : Fin d → ℕ`. -/
noncomputable def c3MollifyDeriv {d : ℕ} (Gtilde : (Fin d → ℝ) → ℝ) (s₀ : Fin d → ℝ)
    (η ρ : ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  (1 - η) ^ (∑ i : Fin d, α i) *
    ∫ z : Fin d → ℝ, Gtilde z *
      ∏ i : Fin d, ρ⁻¹ ^ (α i + 1) * c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)

/-- Step lemma: differentiating `c3MollifyDeriv ... α` in coordinate `r` (when `α r ≤ 2`) yields
`c3MollifyDeriv ... (Function.update α r (α r + 1))`. -/
lemma hasDerivAt_c3MollifyDeriv {d : ℕ} {Gtilde : (Fin d → ℝ) → ℝ} {M0 : ℝ}
    (hG_meas : AEStronglyMeasurable Gtilde volume) (hG_bd : ∀ z, |Gtilde z| ≤ M0)
    (s₀ : Fin d → ℝ) {η ρ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hρ : 0 < ρ)
    (α : Fin d → ℕ) (r : Fin d) (hαr : α r ≤ 2) (x : Fin d → ℝ) :
    HasDerivAt (fun t => c3MollifyDeriv Gtilde s₀ η ρ α (Function.update x r t))
      (c3MollifyDeriv Gtilde s₀ η ρ (Function.update α r (α r + 1)) x) (x r) := by
  have hM0 : 0 ≤ M0 := (abs_nonneg (Gtilde 0)).trans (hG_bd 0)
  -- Differentiate the integral under the integral sign using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  let F : ℝ → (Fin d → ℝ) → ℝ := fun t z =>
    Gtilde z * ∏ i : Fin d, ρ⁻¹ ^ (α i + 1) *
      c3Deriv (α i) ((((1 - η) * Function.update x r t i + η * s₀ i) - z i) / ρ)
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun t z =>
    (1 - η) * (Gtilde z * ∏ i : Fin d, ρ⁻¹ ^ (Function.update α r (α r + 1) i + 1) *
      c3Deriv (Function.update α r (α r + 1) i) ((((1 - η) * Function.update x r t i + η * s₀ i) - z i) / ρ))
  -- Dominating function on the neighborhood `t ∈ (x r - 1, x r + 1)`
  let R : ℝ := ρ + (1 - η) * (|x r| + 1) + η * |s₀ r|
  let bound : (Fin d → ℝ) → ℝ := fun z =>
    (1 - η) * M0 *
      (∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)|) *
      (if |z r| ≤ R then ρ⁻¹ ^ (α r + 2) * 600 else 0)
  have hF_deriv : ∀ z t, HasDerivAt (fun τ => F τ z) (F' t z) t := by
    intro z t
    have hfactor_eq : ∀ τ, F τ z =
        (Gtilde z * ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
          c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)) *
        (ρ⁻¹ ^ (α r + 1) * c3Deriv (α r) ((((1 - η) * τ + η * s₀ r) - z r) / ρ)) := fun τ => by
      dsimp only [F]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have he : ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
            c3Deriv (α i) ((((1 - η) * Function.update x r τ i + η * s₀ i) - z i) / ρ) =
          ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
            c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ) :=
        Finset.prod_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
      rw [he]; simp [Function.update]; ring
    simp_rw [hfactor_eq]
    have hlin : HasDerivAt (fun τ => (((1 - η) * τ + η * s₀ r) - z r) / ρ) ((1 - η) * ρ⁻¹) t := by
      have h1 := (((hasDerivAt_id t).const_mul (1 - η)).add_const (η * s₀ r)).sub_const (z r)
      simpa [div_eq_mul_inv] using h1.mul_const (ρ⁻¹)
    have hc3 : HasDerivAt (c3Deriv (α r)) (c3Deriv (α r + 1) ((((1 - η) * t + η * s₀ r) - z r) / ρ))
        ((((1 - η) * t + η * s₀ r) - z r) / ρ) := by
      match h : α r with
      | 0 => exact hasDerivAt_c3Kernel _
      | 1 => exact hasDerivAt_c3KernelDeriv1 _
      | 2 => exact hasDerivAt_c3KernelDeriv2 _
      | m + 3 => omega
    have hcomp := (hc3.comp t hlin).const_mul (ρ⁻¹ ^ (α r + 1))
    have hfull := hcomp.const_mul (Gtilde z * ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
      c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ))
    refine hfull.congr_deriv ?_
    dsimp only [F']
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have he2 : ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (Function.update α r (α r + 1) i + 1) *
          c3Deriv (Function.update α r (α r + 1) i) ((((1 - η) * Function.update x r t i + η * s₀ i) - z i) / ρ) =
        ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
          c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ) :=
      Finset.prod_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
    rw [he2]; simp [Function.update, pow_succ]; ring
  have hbound_le : ∀ z, ∀ t ∈ Metric.ball (x r) 1, ‖F' t z‖ ≤ bound z := by
    intro z t ht
    rw [Real.norm_eq_abs]
    dsimp only [F', bound]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have he2 : ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (Function.update α r (α r + 1) i + 1) *
          c3Deriv (Function.update α r (α r + 1) i) ((((1 - η) * Function.update x r t i + η * s₀ i) - z i) / ρ) =
        ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
          c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ) :=
      Finset.prod_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
    rw [he2]; simp only [Function.update_self]
    rw [abs_mul, abs_of_pos (sub_pos.mpr hη1), abs_mul, abs_mul, abs_mul,
      abs_of_pos (pow_pos (inv_pos.mpr hρ) _), Finset.abs_prod]
    have hprod_abs : ∏ i ∈ Finset.univ.erase r, |ρ⁻¹ ^ (α i + 1) *
          c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)| =
        ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
          |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)| :=
      Finset.prod_congr rfl fun i _ => by rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hρ) _)]
    rw [hprod_abs]
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) *
        |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)| :=
      Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (abs_nonneg _)
    by_cases hzr : |z r| ≤ R
    · simp only [hzr, ite_true]
      have hc600 : |c3Deriv (α r + 1) ((((1 - η) * t + η * s₀ r) - z r) / ρ)| ≤ 600 := c3Deriv_abs_le _ _
      have hG : |Gtilde z| ≤ M0 := hG_bd z
      have h1 : (1 - η) * (|Gtilde z| * (ρ⁻¹ ^ (α r + 1 + 1) *
          |c3Deriv (α r + 1) ((((1 - η) * t + η * s₀ r) - z r) / ρ)| *
          ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)|)) ≤
          (1 - η) * (M0 * (ρ⁻¹ ^ (α r + 1 + 1) * 600 *
          ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)|)) := by
        gcongr
      calc _ ≤ _ := h1
        _ = _ := by ring
    · simp only [hzr, ite_false, mul_zero]
      have hgt1 : 1 < |(((1 - η) * t + η * s₀ r) - z r) / ρ| := by
        rw [abs_div, abs_of_pos hρ, one_lt_div hρ]
        have ht_bd : |t| ≤ |x r| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have := abs_sub_abs_le_abs_sub t (x r)
          linarith
        have htri : |(1 - η) * t + η * s₀ r| ≤ (1 - η) * (|x r| + 1) + η * |s₀ r| := by
          calc |(1 - η) * t + η * s₀ r|
              ≤ |(1 - η) * t| + |η * s₀ r| := abs_add_le _ _
            _ = (1 - η) * |t| + η * |s₀ r| := by
                rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hη1), abs_of_pos hη0]
            _ ≤ (1 - η) * (|x r| + 1) + η * |s₀ r| := by nlinarith [sub_pos.mpr hη1]
        have hrev := abs_sub_abs_le_abs_sub (z r) ((1 - η) * t + η * s₀ r)
        rw [abs_sub_comm] at hrev
        have : R < |z r| := not_le.mp hzr
        dsimp only [R] at this
        linarith
      rw [c3Deriv_support hgt1, abs_zero, mul_zero, zero_mul, mul_zero, mul_zero]
  -- Integrability of `bound` and `F (x r)` via `integrable_fintype_prod`
  have hbound_int : Integrable bound volume := by
    let gCoord : Fin d → ℝ → ℝ := fun i u =>
      if i = r then (if |u| ≤ R then ρ⁻¹ ^ (α r + 2) * 600 else 0)
      else ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - u) / ρ)|
    have hfact : ∀ z, bound z = ((1 - η) * M0) * ∏ i : Fin d, gCoord i (z i) := fun z => by
      dsimp only [bound]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have he : ∏ i ∈ Finset.univ.erase r, gCoord i (z i) =
          ∏ i ∈ Finset.univ.erase r, ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)| :=
        Finset.prod_congr rfl fun i hi => by simp [gCoord, Finset.ne_of_mem_erase hi]
      rw [he]; simp [gCoord]; ring
    have hEq_bound : bound = fun z => ((1 - η) * M0) * ∏ i : Fin d, gCoord i (z i) := funext hfact
    rw [hEq_bound]
    refine Integrable.const_mul ?_ _
    refine Integrable.fintype_prod (f := gCoord) fun i => ?_
    by_cases hi : i = r
    · subst hi
      have hEq : gCoord i = Set.indicator (Set.Icc (-R) R) (fun _ => ρ⁻¹ ^ (α i + 2) * 600) := by
        funext u; simp [gCoord, Set.indicator, abs_le]
      rw [hEq]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    · simp only [gCoord, hi, ite_false]
      have hcont : Continuous (fun u : ℝ => ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - u) / ρ)|) :=
        continuous_const.mul ((continuous_c3Deriv _).comp (by fun_prop)).abs
      have hsupp : HasCompactSupport (fun u : ℝ => ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - u) / ρ)|) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ((1 - η) * x i + η * s₀ i) - ρ)
          (b := ((1 - η) * x i + η * s₀ i) + ρ)) fun u hu => ?_
        rw [Function.mem_support] at hu
        by_contra hnot
        have hgt : 1 < |(((1 - η) * x i + η * s₀ i) - u) / ρ| := by
          rw [abs_div, abs_of_pos hρ, one_lt_div hρ]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        exact hu (by simp [c3Deriv_support hgt])
      exact hcont.integrable_of_hasCompactSupport hsupp
  have hF_meas : ∀ t, AEStronglyMeasurable (F t) volume := fun t => by
    refine hG_meas.mul (Continuous.aestronglyMeasurable ?_)
    exact continuous_finset_prod' Finset.univ _ fun i _ =>
      continuous_const.mul ((continuous_c3Deriv _).comp (by fun_prop))
  have hF'_meas : AEStronglyMeasurable (F' (x r)) volume := by
    refine AEStronglyMeasurable.const_mul (hG_meas.mul (Continuous.aestronglyMeasurable ?_)) _
    exact continuous_finset_prod' Finset.univ _ fun i _ =>
      continuous_const.mul ((continuous_c3Deriv _).comp (by fun_prop))
  have hF_int : Integrable (F (x r)) volume := by
    let gCoord0 : Fin d → ℝ → ℝ := fun i u =>
      ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - u) / ρ)|
    have hdom : Integrable (fun z : Fin d → ℝ => M0 * ∏ i : Fin d, gCoord0 i (z i)) volume := by
      refine Integrable.const_mul (Integrable.fintype_prod (f := gCoord0) fun i => ?_) M0
      have hcont : Continuous (gCoord0 i) :=
        continuous_const.mul ((continuous_c3Deriv _).comp (by fun_prop)).abs
      have hsupp : HasCompactSupport (gCoord0 i) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ((1 - η) * x i + η * s₀ i) - ρ)
          (b := ((1 - η) * x i + η * s₀ i) + ρ)) fun u hu => ?_
        rw [Function.mem_support] at hu
        by_contra hnot
        have hgt : 1 < |(((1 - η) * x i + η * s₀ i) - u) / ρ| := by
          rw [abs_div, abs_of_pos hρ, one_lt_div hρ]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        exact hu (by simp [gCoord0, c3Deriv_support hgt])
      exact hcont.integrable_of_hasCompactSupport hsupp
    refine hdom.mono' (hF_meas (x r)) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; dsimp only [F, gCoord0]
    rw [abs_mul, Finset.abs_prod]
    have hprod_eq : ∏ i : Fin d, |ρ⁻¹ ^ (α i + 1) * c3Deriv (α i) ((((1 - η) * Function.update x r (x r) i + η * s₀ i) - z i) / ρ)| =
        ∏ i : Fin d, ρ⁻¹ ^ (α i + 1) * |c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)| :=
      Finset.prod_congr rfl fun i _ => by
        rw [Function.update_eq_self, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hρ) _)]
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right (hG_bd z) (Finset.prod_nonneg fun i _ => by positivity)
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (x r) zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall hbound_le) hbound_int
    (Filter.Eventually.of_forall fun z t _ => hF_deriv z t)).2
  have hscaled := hint_deriv.const_mul ((1 - η) ^ (∑ i : Fin d, α i))
  refine hscaled.congr_deriv ?_
  unfold c3MollifyDeriv
  have hsum_upd : ∑ i : Fin d, Function.update α r (α r + 1) i = (∑ i : Fin d, α i) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ r)]
    have he : ∑ i ∈ Finset.univ.erase r, Function.update α r (α r + 1) i = ∑ i ∈ Finset.univ.erase r, α i :=
      Finset.sum_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
    rw [he]; simp; omega
  rw [hsum_upd, pow_succ]
  dsimp only [F']
  rw [MeasureTheory.integral_const_mul]
  simp only [Function.update_eq_self]
  ring

/-- Uniform bound on `|c3MollifyDeriv ... α x|`: when `1 ≤ ∑ α i ≤ 3` and `ρ ≤ 1`,
`|c3MollifyDeriv ... α x| ≤ M0 * 46^3 * ρ^(-3)`. -/
lemma c3MollifyDeriv_abs_le {d : ℕ} {Gtilde : (Fin d → ℝ) → ℝ} {M0 : ℝ}
    (hG_bd : ∀ z, |Gtilde z| ≤ M0) (s₀ : Fin d → ℝ)
    {η ρ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (α : Fin d → ℕ) (hα_le : ∑ i : Fin d, α i ≤ 3) (x : Fin d → ℝ) :
    |c3MollifyDeriv Gtilde s₀ η ρ α x| ≤ M0 * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ) := by
  have hM0 : 0 ≤ M0 := (abs_nonneg (Gtilde 0)).trans (hG_bd 0)
  unfold c3MollifyDeriv
  rw [abs_mul, abs_of_pos (pow_pos (sub_pos.mpr hη1) _)]
  have h1m_le : (1 - η) ^ (∑ i : Fin d, α i) ≤ 1 := pow_le_one₀ (sub_pos.mpr hη1).le (by linarith)
  let gCoord : Fin d → ℝ → ℝ := fun i u =>
    |ρ⁻¹ ^ (α i + 1) * c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - u) / ρ)|
  have hint_prod : ∫ z : Fin d → ℝ, ∏ i : Fin d, gCoord i (z i) =
      ∏ i : Fin d, ∫ u : ℝ, gCoord i u := integral_fin_prod gCoord
  have hint_le : |∫ z : Fin d → ℝ, Gtilde z *
        ∏ i : Fin d, ρ⁻¹ ^ (α i + 1) * c3Deriv (α i) ((((1 - η) * x i + η * s₀ i) - z i) / ρ)| ≤
      M0 * ∏ i : Fin d, ∫ u : ℝ, gCoord i u := by
    rw [← hint_prod, ← MeasureTheory.integral_const_mul]
    have hdom_int : Integrable (fun z : Fin d → ℝ => M0 * ∏ i : Fin d, gCoord i (z i)) volume := by
      refine Integrable.const_mul (Integrable.fintype_prod (f := gCoord) fun i => ?_) M0
      have hcont : Continuous (gCoord i) := by
        dsimp only [gCoord]
        exact (continuous_const.mul ((continuous_c3Deriv _).comp (by fun_prop))).abs
      have hsupp : HasCompactSupport (gCoord i) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ((1 - η) * x i + η * s₀ i) - ρ)
          (b := ((1 - η) * x i + η * s₀ i) + ρ)) fun u hu => ?_
        rw [Function.mem_support] at hu; by_contra hnot
        have hgt : 1 < |(((1 - η) * x i + η * s₀ i) - u) / ρ| := by
          rw [abs_div, abs_of_pos hρ0, one_lt_div hρ0]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        exact hu (by simp [gCoord, c3Deriv_support hgt])
      exact hcont.integrable_of_hasCompactSupport hsupp
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hdom_int
      (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [gCoord]
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right (hG_bd z) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hprod_le : ∏ i : Fin d, ∫ u : ℝ, gCoord i u ≤ (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ) := by
    have h1 : ∏ i : Fin d, ∫ u : ℝ, gCoord i u ≤
        ∏ i : Fin d, ((if α i = 0 then (1 : ℝ) else 46) * ρ⁻¹ ^ (α i)) :=
      finset_prod_le_prod Finset.univ
        (fun i _ => MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
        (fun i _ => l1_c3Deriv_scaled_le hρ0 _)
    have h2 : ∏ i : Fin d, ((if α i = 0 then (1 : ℝ) else 46) * ρ⁻¹ ^ (α i)) =
        (∏ i : Fin d, (if α i = 0 then (1 : ℝ) else 46)) * ρ⁻¹ ^ (∑ i : Fin d, α i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have h46 : ∏ i : Fin d, (if α i = 0 then (1 : ℝ) else 46) ≤ (46 : ℝ) ^ (∑ i : Fin d, α i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine finset_prod_le_prod Finset.univ (fun i _ => by split_ifs <;> norm_num) fun i _ => ?_
      by_cases hi : α i = 0
      · simp [hi]
      · simp only [hi, ite_false]
        exact le_self_pow₀ (by norm_num) hi
    have h46_3 : (46 : ℝ) ^ (∑ i : Fin d, α i) ≤ (46 : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) hα_le
    have hρ_inv_ge1 : (1 : ℝ) ≤ ρ⁻¹ := one_le_inv₀ hρ0 |>.mpr hρ1
    have hρ_3 : ρ⁻¹ ^ (∑ i : Fin d, α i) ≤ ρ⁻¹ ^ 3 :=
      pow_le_pow_right₀ hρ_inv_ge1 hα_le
    have hpow_eq : ρ⁻¹ ^ 3 = ρ ^ (-3 : ℤ) := by
      rw [zpow_neg, inv_pow]; norm_cast
    calc ∏ i : Fin d, ∫ u : ℝ, gCoord i u
        ≤ (∏ i : Fin d, (if α i = 0 then (1 : ℝ) else 46)) * ρ⁻¹ ^ (∑ i : Fin d, α i) := h1.trans_eq h2
      _ ≤ (46 : ℝ) ^ 3 * ρ⁻¹ ^ 3 :=
          mul_le_mul (h46.trans h46_3) hρ_3 (by positivity) (by positivity)
      _ = (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ) := by rw [hpow_eq]
  calc (1 - η) ^ (∑ i : Fin d, α i) * |∫ z, _|
      ≤ 1 * (M0 * ((46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ))) :=
        mul_le_mul h1m_le (hint_le.trans (mul_le_mul_of_nonneg_left hprod_le hM0)) (abs_nonneg _) zero_le_one
    _ = M0 * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ) := by ring

/-- Every `c3Mollify` of a bounded measurable `G̃` (`|G̃| ≤ M0`) satisfies `C3UnitCubeBound` with
`B0 = M0 * 46^3 * ρ^(-3)`. -/
noncomputable def c3Mollify_isC3 {d : ℕ} {Gtilde : (Fin d → ℝ) → ℝ} {M0 : ℝ}
    (hG_meas : AEStronglyMeasurable Gtilde volume) (hG_bd : ∀ z, |Gtilde z| ≤ M0)
    (s₀ : Fin d → ℝ) {η ρ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    C3UnitCubeBound (c3Mollify Gtilde s₀ η ρ) (M0 * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ)) := by
  have hM0 : 0 ≤ M0 := (abs_nonneg (Gtilde 0)).trans (hG_bd 0)
  let e1 : Fin d → Fin d → ℕ := fun r => Function.update 0 r 1
  let e2 : Fin d → Fin d → Fin d → ℕ := fun r s => Function.update (e1 r) s ((e1 r) s + 1)
  let e3 : Fin d → Fin d → Fin d → Fin d → ℕ := fun r s u => Function.update (e2 r s) u ((e2 r s) u + 1)
  have hsum_upd : ∀ (α : Fin d → ℕ) (r : Fin d),
      ∑ i : Fin d, Function.update α r (α r + 1) i = (∑ i : Fin d, α i) + 1 := fun α r => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ r)]
    have he : ∑ i ∈ Finset.univ.erase r, Function.update α r (α r + 1) i = ∑ i ∈ Finset.univ.erase r, α i :=
      Finset.sum_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
    rw [he]; simp; omega
  have hsum1 : ∀ r, ∑ i : Fin d, e1 r i = 1 := fun r => by
    have := hsum_upd 0 r; simpa [e1] using this
  have hsum2 : ∀ r s, ∑ i : Fin d, e2 r s i = 2 := fun r s => by
    rw [hsum_upd, hsum1]
  have hsum3 : ∀ r s u, ∑ i : Fin d, e3 r s u i = 3 := fun r s u => by
    rw [hsum_upd, hsum2]
  have h0_eq : c3Mollify Gtilde s₀ η ρ = c3MollifyDeriv Gtilde s₀ η ρ 0 := by
    funext x; simp [c3Mollify, c3MollifyDeriv, c3Deriv]
  refine
    { B0_nonneg := by positivity
      d1 := fun r => c3MollifyDeriv Gtilde s₀ η ρ (e1 r)
      d2 := fun r s => c3MollifyDeriv Gtilde s₀ η ρ (e2 r s)
      d3 := fun r s u => c3MollifyDeriv Gtilde s₀ η ρ (e3 r s u)
      hasDeriv_d1 := fun x _ r => by
        rw [h0_eq]
        exact hasDerivAt_c3MollifyDeriv hG_meas hG_bd s₀ hη0 hη1 hρ0 0 r (by simp) x
      hasDeriv_d2 := fun x _ r s => by
        have hle : e1 r s ≤ 2 := by
          dsimp only [e1]; by_cases h : s = r <;> simp [Function.update, h]
        exact hasDerivAt_c3MollifyDeriv hG_meas hG_bd s₀ hη0 hη1 hρ0 (e1 r) s hle x
      hasDeriv_d3 := fun x _ r s u => by
        have hle : e2 r s u ≤ 2 := by
          have h1 : e2 r s u ≤ ∑ i : Fin d, e2 r s i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          have h2 := hsum2 r s
          omega
        exact hasDerivAt_c3MollifyDeriv hG_meas hG_bd s₀ hη0 hη1 hρ0 (e2 r s) u hle x
      bound_d1 := fun x _ r => c3MollifyDeriv_abs_le hG_bd s₀ hη0 hη1 hρ0 hρ1 (e1 r) (by rw [hsum1]; omega) x
      bound_d2 := fun x _ r s => c3MollifyDeriv_abs_le hG_bd s₀ hη0 hη1 hρ0 hρ1 (e2 r s) (by rw [hsum2]; omega) x
      bound_d3 := fun x _ r s u => c3MollifyDeriv_abs_le hG_bd s₀ hη0 hη1 hρ0 hρ1 (e3 r s u) (by rw [hsum3]) x }

private lemma c3Mollify_isC3_d1 {d : ℕ} {Gtilde : (Fin d → ℝ) → ℝ} {M0 : ℝ}
    (hG_meas : AEStronglyMeasurable Gtilde volume) (hG_bd : ∀ z, |Gtilde z| ≤ M0)
    (s₀ : Fin d → ℝ) {η ρ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (r : Fin d) (x : Fin d → ℝ) :
    (c3Mollify_isC3 hG_meas hG_bd s₀ hη0 hη1 hρ0 hρ1).d1 r x =
      c3MollifyDeriv Gtilde s₀ η ρ (Function.update 0 r 1) x := rfl

private lemma c3Mollify_isC3_d2 {d : ℕ} {Gtilde : (Fin d → ℝ) → ℝ} {M0 : ℝ}
    (hG_meas : AEStronglyMeasurable Gtilde volume) (hG_bd : ∀ z, |Gtilde z| ≤ M0)
    (s₀ : Fin d → ℝ) {η ρ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (r s : Fin d) (x : Fin d → ℝ) :
    (c3Mollify_isC3 hG_meas hG_bd s₀ hη0 hη1 hρ0 hρ1).d2 r s x =
      c3MollifyDeriv Gtilde s₀ η ρ
        (Function.update (Function.update (0 : Fin d → ℕ) r 1) s ((Function.update (0 : Fin d → ℕ) r 1) s + 1)) x := rfl

set_option maxHeartbeats 800000 in
/-- Multivariable chain rule along `τ ↦ z + τ wV` from partial derivatives that are themselves
differentiable with uniformly bounded partials (`≤ M`). Pure 1D MVT telescoping — zero measure theory! -/
private lemma hasDerivAt_line_of_bounded_second_partials {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (df : Fin d → (Fin d → ℝ) → ℝ) (d2f : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ x r, HasDerivAt (fun τ => f (Function.update x r τ)) (df r x) (x r))
    (h2 : ∀ x r s, HasDerivAt (fun τ => df r (Function.update x s τ)) (d2f r s x) (x s))
    (hbd : ∀ x r s, |d2f r s x| ≤ M)
    (z wV : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun τ => f (fun i => z i + τ * wV i))
      (∑ r : Fin d, wV r * df r (fun i => z i + t * wV i)) t := by
  -- Step 1: Coordinate-by-coordinate telescoping MVT for any `g` with partial derivatives `dg`:
  have htelesc : ∀ (g : (Fin d → ℝ) → ℝ) (dg : Fin d → (Fin d → ℝ) → ℝ)
      (hg : ∀ x r, HasDerivAt (fun τ => g (Function.update x r τ)) (dg r x) (x r))
      (x y : Fin d → ℝ),
      ∃ ξ : Fin d → (Fin d → ℝ),
        (∀ r i, |ξ r i - x i| ≤ |y i - x i|) ∧
        g y - g x = ∑ r : Fin d, (y r - x r) * dg r (ξ r) := by
    intro g dg hg x y
    let pt : ℕ → Fin d → ℝ := fun m i => if i.1 < m then y i else x i
    have hstep : ∀ r : Fin d, ∃ ξr : Fin d → ℝ,
        (∀ i, |ξr i - x i| ≤ |y i - x i|) ∧
        g (pt (r.1 + 1)) - g (pt r.1) = (y r - x r) * dg r ξr := by
      intro r
      have hupd : ∀ τ : ℝ, Function.update (pt r.1) r τ =
          fun i => if i = r then τ else pt r.1 i := fun _ => funext fun i => by
        by_cases h : i = r <;> simp [Function.update, h]
      have hpt1 : pt (r.1 + 1) = Function.update (pt r.1) r (y r) := by
        funext i; by_cases h : i = r
        · subst h; simp [pt, Function.update]
        · have hne : i.1 ≠ r.1 := fun heq => h (Fin.ext heq)
          simp only [pt, Function.update, h, dite_false]
          have hiff : (i.1 < r.1 + 1) ↔ (i.1 < r.1) := by omega
          simp [hiff]
      have hpt0 : pt r.1 = Function.update (pt r.1) r (x r) := by
        funext i; by_cases h : i = r
        · subst h; simp [pt, Function.update]
        · simp [Function.update, h]
      by_cases hxy : x r = y r
      · refine ⟨pt r.1, fun i => by dsimp only [pt]; split_ifs <;> simp, ?_⟩
        rw [hpt1, ← hxy, ← hpt0, sub_self, sub_self, zero_mul]
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · obtain ⟨c, hc, hmvt⟩ := exists_mvt_Ioo hlt
            (fun τ _ => by
              have hd := hg (Function.update (pt r.1) r τ) r
              simpa [Function.update_idem, Function.update_self] using hd)
          refine ⟨Function.update (pt r.1) r c, fun i => ?_, ?_⟩
          · by_cases hi : i = r
            · subst hi; simp only [Function.update_self]
              rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hc.2]
            · simp only [Function.update, hi, dite_false, pt]; split_ifs <;> simp
          · calc g (pt (r.1 + 1)) - g (pt r.1)
                = g (Function.update (pt r.1) r (y r)) - g (Function.update (pt r.1) r (x r)) := by
                    rw [hpt1]; congr 2
              _ = (y r - x r) * dg r (Function.update (pt r.1) r c) := hmvt
        · obtain ⟨c, hc, hmvt⟩ := exists_mvt_Ioo hgt
            (fun τ _ => by
              have hd := hg (Function.update (pt r.1) r τ) r
              simpa [Function.update_idem, Function.update_self] using hd)
          refine ⟨Function.update (pt r.1) r c, fun i => ?_, ?_⟩
          · by_cases hi : i = r
            · subst hi; simp only [Function.update_self]
              rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hgt)]; linarith [hc.1]
            · simp only [Function.update, hi, dite_false, pt]; split_ifs <;> simp
          · calc g (pt (r.1 + 1)) - g (pt r.1)
                = g (Function.update (pt r.1) r (y r)) - g (Function.update (pt r.1) r (x r)) := by
                    rw [hpt1]; congr 2
              _ = (y r - x r) * dg r (Function.update (pt r.1) r c) := by linarith
    choose ξ hξ_dist hξ_eq using hstep
    refine ⟨ξ, hξ_dist, ?_⟩
    have hsum : ∑ r : Fin d, (g (pt (r.1 + 1)) - g (pt r.1)) = g (pt d) - g (pt 0) := by
      have hfin : ∑ r : Fin d, (g (pt (r.1 + 1)) - g (pt r.1)) =
          ∑ m ∈ Finset.range d, (g (pt (m + 1)) - g (pt m)) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => g (pt (m + 1)) - g (pt m)) d]
      rw [hfin, Finset.sum_range_sub (fun m => g (pt m)) d]
    have hptd : pt d = y := funext fun i => by simp [pt, i.2]
    have hpt0 : pt 0 = x := funext fun i => by simp [pt]
    calc g y - g x = g (pt d) - g (pt 0) := by rw [hptd, hpt0]
      _ = ∑ r : Fin d, (g (pt (r.1 + 1)) - g (pt r.1)) := hsum.symm
      _ = ∑ r : Fin d, (y r - x r) * dg r (ξ r) := Finset.sum_congr rfl fun r _ => hξ_eq r
  -- Step 2: Each `df r` is `M * ∑ s, |y s - x s|`-Lipschitz!
  have hdf_lip : ∀ r (x y : Fin d → ℝ), |df r y - df r x| ≤ M * ∑ s : Fin d, |y s - x s| := by
    intro r x y
    obtain ⟨ξ, _, heq⟩ := htelesc (df r) (d2f r) (fun x' s => h2 x' r s) x y
    rw [heq]
    calc |∑ s : Fin d, (y s - x s) * d2f r s (ξ s)|
        ≤ ∑ s : Fin d, |(y s - x s) * d2f r s (ξ s)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin d, |y s - x s| * M := Finset.sum_le_sum fun s _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd (ξ s) r s) (abs_nonneg _)
      _ = M * ∑ s : Fin d, |y s - x s| := by rw [← Finset.sum_mul, mul_comm]
  -- Step 3: Slope convergence as `h → 0`
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set x0 : Fin d → ℝ := fun i => z i + t * wV i
  set C : ℝ := M * (∑ r : Fin d, |wV r|) ^ 2
  have hbound : ∀ h : ℝ, h ≠ 0 →
      ‖h⁻¹ • (f (fun i => z i + (t + h) * wV i) - f x0) - ∑ r : Fin d, wV r * df r x0‖ ≤ C * |h| := by
    intro h hh
    rw [Real.norm_eq_abs, smul_eq_mul]
    obtain ⟨ξ, hξ_dist, heq⟩ := htelesc f df h1 x0 (fun i => z i + (t + h) * wV i)
    have hdiff_coord : ∀ i : Fin d, (z i + (t + h) * wV i) - x0 i = h * wV i := fun i => by dsimp only [x0]; ring
    have hslope : h⁻¹ * (f (fun i => z i + (t + h) * wV i) - f x0) - ∑ r : Fin d, wV r * df r x0 =
        ∑ r : Fin d, wV r * (df r (ξ r) - df r x0) := by
      rw [heq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdiff_coord r]; field_simp [hh]
    rw [hslope]
    calc |∑ r : Fin d, wV r * (df r (ξ r) - df r x0)|
        ≤ ∑ r : Fin d, |wV r * (df r (ξ r) - df r x0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin d, |wV r| * (M * (|h| * ∑ s : Fin d, |wV s|)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((hdf_lip r x0 (ξ r)).trans ?_) (abs_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hM
          calc ∑ s : Fin d, |ξ r s - x0 s|
              ≤ ∑ s : Fin d, |(z s + (t + h) * wV s) - x0 s| := Finset.sum_le_sum fun s _ => hξ_dist r s
            _ = ∑ s : Fin d, |h| * |wV s| := Finset.sum_congr rfl fun s _ => by rw [hdiff_coord s, abs_mul]
            _ = |h| * ∑ s : Fin d, |wV s| := (Finset.mul_sum _ _ _).symm
      _ = C * |h| := by rw [← Finset.sum_mul]; dsimp only [C]; ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hC : 0 ≤ C := mul_nonneg hM (sq_nonneg _)
  refine ⟨ε / (C + 1), by positivity, fun h hh hdist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  rw [dist_eq_norm]
  calc ‖h⁻¹ • (f (fun i => z i + (t + h) * wV i) - f x0) - ∑ r : Fin d, wV r * df r x0‖
      ≤ C * |h| := hbound h hh
    _ ≤ (C + 1) * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma hasDerivAt_c3MollifyDeriv_line {d : ℕ} {Gtilde : (Fin d → ℝ) → ℝ} {M0 : ℝ}
    (hG_meas : AEStronglyMeasurable Gtilde volume) (hG_bd : ∀ z, |Gtilde z| ≤ M0) (hM0 : 0 ≤ M0)
    (s₀ : Fin d → ℝ) {η ρ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (α : Fin d → ℕ) (hα_sum : ∑ i : Fin d, α i ≤ 1) (z wV : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun τ => c3MollifyDeriv Gtilde s₀ η ρ α (fun i => z i + τ * wV i))
      (∑ r : Fin d, wV r * c3MollifyDeriv Gtilde s₀ η ρ
        (Function.update α r (α r + 1)) (fun i => z i + t * wV i)) t := by
  have hsum_upd : ∀ (β : Fin d → ℕ) (r : Fin d),
      ∑ i : Fin d, Function.update β r (β r + 1) i = (∑ i : Fin d, β i) + 1 := fun β r => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ r)]
    have he : ∑ i ∈ Finset.univ.erase r, Function.update β r (β r + 1) i = ∑ i ∈ Finset.univ.erase r, β i :=
      Finset.sum_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
    rw [he]; simp only [Function.update_self]; ring
  have hα_le : ∀ r, α r ≤ 2 := fun r => by
    have : α r ≤ ∑ i : Fin d, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  refine hasDerivAt_line_of_bounded_second_partials
    (c3MollifyDeriv Gtilde s₀ η ρ α)
    (fun r => c3MollifyDeriv Gtilde s₀ η ρ (Function.update α r (α r + 1)))
    (fun r s => c3MollifyDeriv Gtilde s₀ η ρ
      (Function.update (Function.update α r (α r + 1)) s (Function.update α r (α r + 1) s + 1)))
    (M := M0 * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ)) (by positivity)
    (fun x r => hasDerivAt_c3MollifyDeriv hG_meas hG_bd s₀ hη0 hη1 hρ α r (hα_le r) x)
    (fun x r s => by
      have hle : Function.update α r (α r + 1) s ≤ 2 := by
        have h1 : Function.update α r (α r + 1) s ≤ ∑ i : Fin d, Function.update α r (α r + 1) i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h2 := hsum_upd α r
        omega
      exact hasDerivAt_c3MollifyDeriv hG_meas hG_bd s₀ hη0 hη1 hρ (Function.update α r (α r + 1)) s hle x)
    (fun x r s => c3MollifyDeriv_abs_le hG_bd s₀ hη0 hη1 hρ hρ1 _ (by rw [hsum_upd, hsum_upd]; omega) x)
    z wV t

/-- If a `C²` function `φ` is concave on `[-δ, δ]` (`δ > 0`), then `φ''(0) ≤ 0`. -/
lemma secondDeriv_nonpos_of_concave_nbhd {φ φ' φ'' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt φ' (φ'' t) t)
    (hconc : ∀ t ∈ Set.Ioo (0 : ℝ) δ, (1 / 2 : ℝ) * φ (-t) + (1 / 2 : ℝ) * φ t ≤ φ 0) :
    φ'' 0 ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  -- Since `φ''(0) > 0`, `φ'(t) > φ'(0)` for small `t > 0` and `φ'(t) < φ'(0)` for small `t < 0`,
  -- contradicting `φ(t) + φ(-t) ≤ 2 φ(0)`!
  have hd0 := (h2 0 ⟨by linarith, hδ.le⟩).tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at hd0
  obtain ⟨δ₁, hδ₁, hslope⟩ := hd0 (φ'' 0 / 2) (half_pos hpos)
  set t := min (δ / 2) (δ₁ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hδ₁)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_lt_δ1 : t < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  obtain ⟨c₁, hc₁, hm1⟩ := exists_mvt_Ioo ht_pos (fun u hu => h1 u ⟨by linarith [hu.1], hu.2.trans ht_lt_δ.le⟩)
  obtain ⟨c₂, hc₂, hm2⟩ := exists_mvt_Ioo (neg_lt_zero.mpr ht_pos)
    (fun u hu => h1 u ⟨(neg_le_neg ht_lt_δ.le).trans hu.1, hu.2.trans hδ.le⟩)
  have hgt1 : φ' 0 < φ' c₁ := by
    have hdist : dist c₁ 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos hc₁.1]; exact hc₁.2.trans ht_lt_δ1
    have hs := hslope hc₁.1.ne' hdist
    simp only [Real.dist_eq, zero_add, smul_eq_mul, inv_mul_eq_div] at hs
    have hlo : φ'' 0 / 2 < (φ' c₁ - φ' 0) / c₁ := by linarith [(abs_lt.mp hs).1]
    have hmul := (lt_div_iff₀ hc₁.1).mp hlo
    have hpos_prod : 0 < φ'' 0 / 2 * c₁ := mul_pos (half_pos hpos) hc₁.1
    linarith
  have hlt2 : φ' c₂ < φ' 0 := by
    have hdist : dist c₂ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hc₂.2]; linarith [hc₂.1]
    have hs := hslope hc₂.2.ne hdist
    simp only [Real.dist_eq, zero_add, smul_eq_mul, inv_mul_eq_div] at hs
    have hlo : φ'' 0 / 2 < (φ' c₂ - φ' 0) / c₂ := by linarith [(abs_lt.mp hs).1]
    have hmul : φ' c₂ - φ' 0 < φ'' 0 / 2 * c₂ := (lt_div_iff_of_neg hc₂.2).mp hlo
    have hneg_prod : φ'' 0 / 2 * c₂ < 0 := mul_neg_of_pos_of_neg (half_pos hpos) hc₂.2
    linarith
  have hc_ineq := hconc t ⟨ht_pos, ht_lt_δ⟩
  -- `φ t - φ 0 = t * φ' c₁` and `φ 0 - φ (-t) = t * φ' c₂`, so `φ t + φ (-t) - 2 φ 0 = t * (φ' c₁ - φ' c₂) > 0`!
  have hcomb : φ t + φ (-t) - 2 * φ 0 = t * (φ' c₁ - φ' c₂) := by linarith [hm1, hm2]
  nlinarith

/-! ### Part 6: Explicit Bernstein LP (Eq. (24)) and Theorem 4 -/

/-- Explicit parameters for the Bernstein LP (Eqs. (21)–(24)) for a given `(k, l, A0, M0, ε)`. -/
structure BernsteinLPParams (k l : ℕ) (A0 M0 ε : ℝ) where
  hε0 : 0 < ε
  hε1 : ε ≤ 1
  hM0_pos : 0 < M0
  hA0_nn : 0 ≤ A0
  η : ℝ
  hη_pos : 0 < η
  hη_le : η ≤ 1 / 4
  hη_mod : omegaAff k l A0 (2 * η) ≤ ε / 16
  n : ℕ
  hn2 : 2 ≤ n
  hn_bern :
    let d := (k - 1) + (l - 1)
    let α := ε / (16 * ((d : ℝ) + 1))
    let ρ := η / (4 * ((d : ℝ) + 1) ^ 2)
    let B0 := M0 * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ)
    3 * B0 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) ≤ min (ε / 16) (α / (2 * (d : ℝ)))
  N : ℕ
  hN1 : 1 ≤ N
  J : ℕ
  hJ1 : 1 ≤ J
  hmesh1 :
    let d := (k - 1) + (l - 1)
    let U := M0 + 1
    2 * U * (n : ℝ) * (d : ℝ) * (1 / (N : ℝ)) + omegaAff k l A0 (1 / (N : ℝ)) ≤ ε / 8
  hmesh2 :
    let d := (k - 1) + (l - 1)
    let U := M0 + 1
    let α := ε / (16 * ((d : ℝ) + 1))
    8 * U * (n : ℝ) ^ 3 * (d : ℝ) ^ 3 * (1 / (N : ℝ)) +
      8 * U * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (J : ℝ)) ≤ α / 2

/-- Feasibility predicate for the rational Bernstein LP (Eq. (24)). -/
def BernsteinLPFeasible {k l : ℕ} {A0 M0 ε : ℝ} (p : BernsteinLPParams k l A0 M0 ε)
    (Fbar : (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ)
    (c : (Fin ((k - 1) + (l - 1)) → Fin (p.n + 1)) → ℝ) : Prop :=
  let d := (k - 1) + (l - 1)
  let U := M0 + 1
  let α := ε / (16 * ((d : ℝ) + 1))
  (∀ j, |c j| ≤ U) ∧
  (∀ z ∈ simplexGrid k l p.N, bernPoly p.n c z ≥ Fbar z + ε / 8) ∧
  (∀ z ∈ simplexGrid k l p.N, ∀ v ∈ dirGrid (k - 1) p.J,
    quadFormA (fun r s => bernHess p.n p.hn2 c r s z) v ≤ -α) ∧
  (∀ z ∈ simplexGrid k l p.N, ∀ v ∈ dirGrid (l - 1) p.J,
    quadFormB (fun r s => bernHess p.n p.hn2 c r s z) v ≤ -α)

/-- Optimal value `L_LP` of the rational Bernstein LP (Eq. (24)). -/
noncomputable def bernsteinLPVal {k l : ℕ} {A0 M0 ε : ℝ} (p : BernsteinLPParams k l A0 M0 ε)
    (Fbar : (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ) : ℝ :=
  sInf { val : ℝ | ∃ c, BernsteinLPFeasible p Fbar c ∧ val = bernPoly p.n c (uniformAffine k l) }

/-- Explicit constructive choice of `BernsteinLPParams` with `1/η, n, N, J` polynomial in `1/ε, A0, M0`
for fixed `(k, l)`. -/
noncomputable def mkBernsteinLPParams {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) {A0 M0 ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM0_pos : 0 < M0) (hA0_nn : 0 ≤ A0) :
    BernsteinLPParams k l A0 M0 ε := by
  let d := (k - 1) + (l - 1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hkl_pos : (0 : ℝ) < ((k + l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Helper: `h₂(y) ≤ 4 √y` on `[0, 1/2]`
  have hh2_sqrt : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → binaryEntropy y ≤ 4 * Real.sqrt y := by
    intro y hy0 hy1
    by_cases hy : y = 0
    · subst hy; simp [binaryEntropy, negPLogP, log2, Real.log_one]
    have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at h1
        have h2 : (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h3 := Real.log_le_log (Real.exp_pos (1 / 2)) hsq
      rwa [Real.log_exp] at h3
    -- `-(y log y) ≤ 2 √y / e ≤ √y` and `-(1 - y) log(1 - y) ≤ y ≤ √y`
    have ht1 : -(y * Real.log y) ≤ Real.sqrt y := by
      have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
      have hlog_eq : -Real.log y = 2 * Real.log (1 / Real.sqrt y) := by
        rw [one_div, Real.log_inv, Real.log_sqrt hy0]; ring
      have hylog : -(y * Real.log y) = 2 * y * Real.log (1 / Real.sqrt y) := by
        calc -(y * Real.log y) = y * (-Real.log y) := by ring
          _ = y * (2 * Real.log (1 / Real.sqrt y)) := by rw [hlog_eq]
          _ = 2 * y * Real.log (1 / Real.sqrt y) := by ring
      rw [hylog]
      have he : Real.log (1 / Real.sqrt y) ≤ (1 / Real.sqrt y) / Real.exp 1 := by
        have := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hsq_pos) (Real.exp_pos 1))
        rw [Real.log_div (one_div_pos.mpr hsq_pos).ne' (Real.exp_pos 1).ne', Real.log_exp] at this
        linarith
      have h3 : 2 * y * Real.log (1 / Real.sqrt y) ≤ 2 * y * ((1 / Real.sqrt y) / Real.exp 1) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      have h4 : 2 * y * ((1 / Real.sqrt y) / Real.exp 1) = (2 / Real.exp 1) * Real.sqrt y := by
        calc 2 * y * ((1 / Real.sqrt y) / Real.exp 1)
            = 2 * (Real.sqrt y * Real.sqrt y) * ((1 / Real.sqrt y) / Real.exp 1) := by rw [Real.mul_self_sqrt hy0]
          _ = (2 / Real.exp 1) * Real.sqrt y := by field_simp [hsq_pos.ne', (Real.exp_pos 1).ne']
      have h2e : 2 / Real.exp 1 ≤ 1 := by
        rw [div_le_one (Real.exp_pos 1)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith [Real.sqrt_nonneg y]
    have ht2 : -((1 - y) * Real.log (1 - y)) ≤ Real.sqrt y := by
      have h1my : 0 < 1 - y := by linarith
      have hlog : -Real.log (1 - y) ≤ y / (1 - y) := by
        have := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1my)
        rw [one_div, Real.log_inv] at this
        have hEq : (1 - y)⁻¹ - 1 = y / (1 - y) := by field_simp [h1my.ne']; ring
        linarith
      have h1 : -((1 - y) * Real.log (1 - y)) ≤ y := by
        have := mul_le_mul_of_nonneg_left hlog h1my.le
        rw [mul_div_cancel₀ y h1my.ne'] at this; linarith
      have hysq : y ≤ Real.sqrt y := by
        have : y ≤ 1 := by linarith
        calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy0).symm
          _ ≤ Real.sqrt y * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr this) (Real.sqrt_nonneg y)
          _ = Real.sqrt y := mul_one _
      linarith
    unfold binaryEntropy negPLogP log2
    rw [ite_eq_right (fun h => by linarith), ite_eq_right (fun h => by linarith)]
    have hnum : -(y * Real.log y) + -((1 - y) * Real.log (1 - y)) ≤ 2 * Real.sqrt y := by linarith
    have hden : 2 * Real.sqrt y / Real.log 2 ≤ 4 * Real.sqrt y := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.sqrt_nonneg y]
    calc -y * (Real.log y / Real.log 2) + -(1 - y) * (Real.log (1 - y) / Real.log 2)
        = (-(y * Real.log y) + -((1 - y) * Real.log (1 - y))) / Real.log 2 := by ring
      _ ≤ 2 * Real.sqrt y / Real.log 2 := div_le_div_of_nonneg_right hnum (Real.log_pos (by norm_num)).le
      _ ≤ 4 * Real.sqrt y := hden
  -- Choose `η = min(1/4, ε² / (1024 * (k + l) * (A0 + 8)²))`
  let η : ℝ := min (1 / 4 : ℝ) (ε ^ 2 / (1024 * ((k + l : ℕ) : ℝ) * (A0 + 8) ^ 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_mod : omegaAff k l A0 (2 * η) ≤ ε / 16 := by
    rw [omegaAff_eq]
    set bv := min 1 (((k + l : ℕ) : ℝ) * (2 * η))
    have hbv0 : 0 ≤ bv := le_min zero_le_one (by positivity)
    have hbv_le : bv ≤ ε ^ 2 / (512 * (A0 + 8) ^ 2) := by
      refine (min_le_right _ _).trans ?_
      have h1 : η ≤ ε ^ 2 / (1024 * ((k + l : ℕ) : ℝ) * (A0 + 8) ^ 2) := min_le_right _ _
      calc ((k + l : ℕ) : ℝ) * (2 * η)
          ≤ ((k + l : ℕ) : ℝ) * (2 * (ε ^ 2 / (1024 * ((k + l : ℕ) : ℝ) * (A0 + 8) ^ 2))) := by gcongr
        _ = ε ^ 2 / (512 * (A0 + 8) ^ 2) := by field_simp [hkl_pos.ne']; ring
    have hsqrt_bv : Real.sqrt bv ≤ ε / (16 * (A0 + 8)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc bv ≤ ε ^ 2 / (512 * (A0 + 8) ^ 2) := hbv_le
        _ ≤ (ε / (16 * (A0 + 8))) ^ 2 := by
            rw [div_pow, mul_pow]
            have h1 : (256 : ℝ) * (A0 + 8) ^ 2 ≤ 512 * (A0 + 8) ^ 2 := by nlinarith [sq_nonneg (A0 + 8)]
            exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by nlinarith)
    have hmin_le : Real.sqrt (min bv (1 / 2)) ≤ Real.sqrt bv := Real.sqrt_le_sqrt (min_le_left _ _)
    have h2 : binaryEntropy (min bv (1 / 2)) ≤ 4 * Real.sqrt bv :=
      (hh2_sqrt _ (le_min hbv0 (by norm_num)) (min_le_right _ _)).trans (by linarith)
    have hbv_le_sqrt : bv ≤ Real.sqrt bv := by
      have h1 : bv ≤ 1 := min_le_left _ _
      calc bv = Real.sqrt bv * Real.sqrt bv := (Real.mul_self_sqrt hbv0).symm
        _ ≤ Real.sqrt bv * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg bv)
        _ = Real.sqrt bv := mul_one _
    calc A0 * bv + 2 * binaryEntropy (min bv (1 / 2))
        ≤ A0 * Real.sqrt bv + 8 * Real.sqrt bv := by nlinarith
      _ = (A0 + 8) * Real.sqrt bv := by ring
      _ ≤ (A0 + 8) * (ε / (16 * (A0 + 8))) := mul_le_mul_of_nonneg_left hsqrt_bv (by linarith)
      _ = ε / 16 := by field_simp [(by linarith : A0 + 8 ≠ 0)]
  -- Choose `n ≥ 2` satisfying Eq. (22)
  let α : ℝ := ε / (16 * ((d : ℝ) + 1))
  let ρ : ℝ := η / (4 * ((d : ℝ) + 1) ^ 2)
  let B0 : ℝ := M0 * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ)
  have hα_pos : 0 < α := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hB0_pos : 0 < B0 := by positivity
  let targetN : ℝ := min (ε / 16) (α / (2 * (d : ℝ)))
  have htarget_pos : 0 < targetN := lt_min (by positivity) (by positivity)
  let n : ℕ := max 2 (Nat.ceil ((3 * B0 * ((d : ℝ) + 1) / targetN) ^ 2))
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_bern : 3 * B0 * ((d : ℝ) + 1) / Real.sqrt (n : ℝ) ≤ targetN := by
    have hn_ge : (3 * B0 * ((d : ℝ) + 1) / targetN) ^ 2 ≤ (n : ℝ) := by
      have h1 : (Nat.ceil ((3 * B0 * ((d : ℝ) + 1) / targetN) ^ 2) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_max_right 2 _)
      exact (Nat.le_ceil _).trans h1
    have hsqrt_ge : 3 * B0 * ((d : ℝ) + 1) / targetN ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr hn_ge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
    have h1 := mul_le_mul_of_nonneg_left hsqrt_ge htarget_pos.le
    rw [mul_div_cancel₀ _ htarget_pos.ne'] at h1
    linarith
  -- Choose `N ≥ 1` and `J ≥ 1` satisfying Eq. (23)
  let U : ℝ := M0 + 1
  have hU_pos : 0 < U := by linarith
  let N1 : ℕ := Nat.ceil (32 * U * (n : ℝ) * (d : ℝ) / ε)
  let N2 : ℕ := Nat.ceil (1 / (2 * η))
  let N3 : ℕ := Nat.ceil (32 * U * (n : ℝ) ^ 3 * (d : ℝ) ^ 3 / α)
  let N : ℕ := max 1 (max N1 (max N2 N3))
  let J : ℕ := max 1 (Nat.ceil (32 * U * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 / α))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  have hmesh1 : 2 * U * (n : ℝ) * (d : ℝ) * (1 / (N : ℝ)) + omegaAff k l A0 (1 / (N : ℝ)) ≤ ε / 8 := by
    have h1 : 2 * U * (n : ℝ) * (d : ℝ) * (1 / (N : ℝ)) ≤ ε / 16 := by
      have hN_ge : 32 * U * (n : ℝ) * (d : ℝ) / ε ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left N1 _).trans (le_max_right 1 _))
      have := (div_le_iff₀ hε0).mp hN_ge
      rw [mul_one_div, div_le_iff₀ hN_pos]; linarith
    have h2 : omegaAff k l A0 (1 / (N : ℝ)) ≤ ε / 16 := by
      have hN_ge : 1 / (2 * η) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left N2 N3).trans (le_max_right N1 _)).trans (le_max_right 1 _))
      have h1N_le : 1 / (N : ℝ) ≤ 2 * η := by
        rw [div_le_iff₀ hN_pos]; have := (div_le_iff₀ (by positivity : 0 < 2 * η)).mp hN_ge; linarith
      refine (omegaModulus_mono' hA0_nn (by positivity) ?_).trans hη_mod
      have : ((k + l : ℕ) : ℝ) * (1 / (N : ℝ)) / 2 ≤ ((k + l : ℕ) : ℝ) * (2 * η) / 2 := by gcongr
      exact this
    linarith
  have hmesh2 : 8 * U * (n : ℝ) ^ 3 * (d : ℝ) ^ 3 * (1 / (N : ℝ)) +
      8 * U * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (J : ℝ)) ≤ α / 2 := by
    have h1 : 8 * U * (n : ℝ) ^ 3 * (d : ℝ) ^ 3 * (1 / (N : ℝ)) ≤ α / 4 := by
      have hN_ge : 32 * U * (n : ℝ) ^ 3 * (d : ℝ) ^ 3 / α ≤ (N : ℝ) := by
        have hle : (N3 : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast ((le_max_right N2 N3).trans (le_max_right N1 _)).trans (le_max_right 1 _)
        exact (Nat.le_ceil _).trans hle
      have := (div_le_iff₀ hα_pos).mp hN_ge
      rw [mul_one_div, div_le_iff₀ hN_pos]; linarith
    have h2 : 8 * U * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (J : ℝ)) ≤ α / 4 := by
      have hJ_ge : 32 * U * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 / α ≤ (J : ℝ) := by
        have hle : (Nat.ceil (32 * U * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 / α) : ℝ) ≤ (J : ℝ) :=
          Nat.cast_le.mpr (le_max_right 1 _)
        exact (Nat.le_ceil _).trans hle
      have := (div_le_iff₀ hα_pos).mp hJ_ge
      rw [mul_one_div, div_le_iff₀ hJ_pos]; linarith
    linarith
  exact
    { hε0 := hε0, hε1 := hε1, hM0_pos := hM0_pos, hA0_nn := hA0_nn
      η := η, hη_pos := hη_pos, hη_le := hη_le, hη_mod := hη_mod
      n := n, hn2 := hn2, hn_bern := hn_bern
      N := N, hN1 := hN1, J := J, hJ1 := hJ1
      hmesh1 := hmesh1, hmesh2 := hmesh2 }

set_option maxHeartbeats 2400000 in
/-- **Theorem 4 (Explicit Bernstein LP for the Separately Concave Envelope, Eq. (24))**:
For any `k, l ≥ 1` with `d = (k - 1) + (l - 1) ≥ 1`, source `P`, bounded nonnegative zero-diagonal
distortions `d₁, d₂`, penalty `λ ≥ 0`, rational upper bound `M₀ ≥ log₂(k ℓ)`, tolerance `ε ∈ (0, 1]`,
valid LP parameters `p`, and certified enclosure `F̄(z) ∈ [F_λ(z), F_λ(z) + ε/16]` on `S_N`:
1. The Bernstein LP (Eq. (24)) is **feasible**;
2. Its optimal value `L_LP` satisfies the exact sandwich bound (Eq. (25)):
   `G_λ(s₀) ≤ L_LP ≤ G_λ(s₀) + (5/8) ε < G_λ(s₀) + ε`;
3. For any `KhachiyanLPInput`, the LP has `(n + 1)^d` variables and at most
   `(N + 1)^d * (1 + (2 J + 1)^(k - 1) + (2 J + 1)^(l - 1))` constraints, and is solved in
   polynomial time `C_lp * (numVars + numConstraints + maxBitLen + 1)^deg_lp`. -/
theorem theorem4_explicit_bernstein_lp {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1))
    (P : ProbDist (Fin k × Fin l)) (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    {M0 ε : ℝ} (hM0 : log2 ((k : ℝ) * (l : ℝ)) ≤ M0)
    (p : BernsteinLPParams k l (A0Const (Fin k) (Fin l) Dmax₁ Dmax₂ lam) M0 ε)
    (Fbar : (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ)
    (hFbar : ∀ z (hz : z ∈ simplexGrid k l p.N),
      letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
      let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
      let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
      terminalReward P d₁ d₂ lam a b ≤ Fbar z ∧ Fbar z ≤ terminalReward P d₁ d₂ lam a b + ε / 16)
    (khachiyan : KhachiyanLPInput) (maxBitLen : ℕ) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    let G0 := sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform
    let L_LP := bernsteinLPVal p Fbar
    let numVars := (p.n + 1) ^ ((k - 1) + (l - 1))
    let numCons := (p.N + 1) ^ ((k - 1) + (l - 1)) * (1 + (2 * p.J + 1) ^ (k - 1) + (2 * p.J + 1) ^ (l - 1))
    (∃ c, BernsteinLPFeasible p Fbar c) ∧
    G0 ≤ L_LP ∧ L_LP ≤ G0 + (5 / 8 : ℝ) * ε ∧ L_LP < G0 + ε ∧
    khachiyan.lpSolveTime numVars numCons maxBitLen ≤
      khachiyan.C_lp * (numVars + numCons + maxBitLen + 1) ^ khachiyan.deg_lp := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  dsimp only
  let d := (k - 1) + (l - 1)
  let U := M0 + 1
  let α := ε / (16 * ((d : ℝ) + 1))
  let ρ := p.η / (4 * ((d : ℝ) + 1) ^ 2)
  let B0 := M0 * (46 : ℝ) ^ 3 * ρ ^ (-3 : ℤ)
  let A0 := A0Const (Fin k) (Fin l) Dmax₁ Dmax₂ lam
  let F := terminalReward P d₁ d₂ lam
  let G := sconc F
  have hε0 : 0 < ε := p.hε0
  have hη_pos : 0 < p.η := p.hη_pos
  have hη_le : p.η ≤ 1 / 4 := p.hη_le
  have hU_nn : 0 ≤ U := by linarith [p.hM0_pos]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα_pos : 0 < α := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le1 : ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) ^ 2 := by nlinarith
    exact (div_le_one (by positivity)).mpr (hη_le.trans (by linarith))
  have hM_ub : ∀ a b, F a b ≤ M0 := fun a b =>
    (terminalReward_le_log2_card P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) hlam a b).trans
      (by simpa [Fintype.card_fin] using hM0)
  have hG_nn : ∀ a b, 0 ≤ G a b := fun a b => by
    have hH2 := (H_alt_terminalReward_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hlam 2 le_rfl a b).1
    have hle := H_alt_le_of_isSepConcave (sconc_isSepConcave hM_ub) (le_sconc hM_ub) 2 a b
    linarith
  have hG_le : ∀ a b, G a b ≤ M0 := fun a b =>
    sconc_le_of_isSepConcave hM_ub
      ⟨fun _ _ _ v _ _ => by rw [← Finset.sum_mul, v.sum_one, one_mul],
       fun _ _ _ v _ _ => by rw [← Finset.sum_mul, v.sum_one, one_mul]⟩ hM_ub a b
  -- Step 1: Soundness of every LP-feasible polynomial `c`
  have hSound : ∀ c, BernsteinLPFeasible p Fbar c →
      G ProbDist.uniform ProbDist.uniform ≤ bernPoly p.n c (uniformAffine k l) := by
    intro c ⟨hc_bd, hc_val, hc_A, hc_B⟩
    have hP_ge_F : ∀ a b, F a b ≤ bernPoly p.n c (combineAB (affineOfProbDist hk a) (affineOfProbDist hl b)) := by
      intro a b
      let x := combineAB (affineOfProbDist hk a) (affineOfProbDist hl b)
      have hx : x ∈ affineSet k l := ⟨by simpa [x] using affineOfProbDist_mem hk a, by simpa [x] using affineOfProbDist_mem hl b⟩
      obtain ⟨z, hz, hdist⟩ := exists_simplexGrid_approx p.hN1 hx
      have hPz := hc_val z hz
      have hFz := (hFbar z hz).1
      have hlip := bernPoly_lipschitz (by have := p.hn2; omega) hU_nn hc_bd
        (affineSet_subset_unitCube hx) (affineSet_subset_unitCube (simplexGrid_subset hz)) hdist
      have hmod := (affine_modulus_F_G hk hl P d₁ d₂ hd₁ hd₂ hlam hx (simplexGrid_subset hz)
        (by positivity : (0 : ℝ) ≤ 1 / (p.N : ℝ)) hdist).1
      have ha_eq : probDistOfAffine hk (splitA x) hx.1 = a := by
        simpa [x] using probDistOfAffine_affineOfProbDist hk a
      have hb_eq : probDistOfAffine hl (splitB x) hx.2 = b := by
        simpa [x] using probDistOfAffine_affineOfProbDist hl b
      rw [ha_eq, hb_eq] at hmod
      linarith [(abs_le.mp hlip).1, (abs_le.mp hmod).2, p.hmesh1]
    have hP_conc : IsSepConcave (fun a b => bernPoly p.n c (combineAB (affineOfProbDist hk a) (affineOfProbDist hl b))) := by
      refine bernPoly_isSepConcave_of_hess_nonpos hk hl p.hn2 c ?_ ?_
      · intro x hx w hw1 hw_bd
        obtain ⟨z, hz, hdist_x⟩ := exists_simplexGrid_approx p.hN1 hx
        obtain ⟨v, hv, hdist_w⟩ := exists_dirGrid_approx p.hJ1 hw1 hw_bd
        have hv1 := (dirGrid_mem_spec p.hJ1 hv).1
        have h1 : |quadFormA (fun r s => bernHess p.n p.hn2 c r s x) w -
            quadFormA (fun r s => bernHess p.n p.hn2 c r s z) w| ≤
            8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) ^ 3 * (1 / (p.N : ℝ)) := by
          unfold quadFormA
          rw [← Finset.sum_sub_distrib]
          calc |∑ r : Fin (k - 1), (∑ s : Fin (k - 1), w r * w s * bernHess p.n p.hn2 c _ _ x -
                  ∑ s : Fin (k - 1), w r * w s * bernHess p.n p.hn2 c _ _ z)|
              ≤ ∑ r : Fin (k - 1), ∑ s : Fin (k - 1),
                  |w r * w s * (bernHess p.n p.hn2 c (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s) x -
                    bernHess p.n p.hn2 c (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s) z)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                rw [← mul_sub]
            _ ≤ ∑ _r : Fin (k - 1), ∑ _s : Fin (k - 1),
                  (8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) * (1 / (p.N : ℝ))) := by
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul, abs_mul]
                have hww : |w r| * |w s| ≤ 1 := mul_le_one₀ (hw1 r) (abs_nonneg _) (hw1 s)
                have hhl := bernHess_lipschitz p.hn2 hU_nn hc_bd (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s)
                  (affineSet_subset_unitCube hx) (affineSet_subset_unitCube (simplexGrid_subset hz)) hdist_x
                exact (mul_le_of_le_one_left (abs_nonneg _) hww).trans hhl
            _ = ((k - 1 : ℕ) : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) * (1 / (p.N : ℝ))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ (d : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) * (1 / (p.N : ℝ))) := by
                have hkd : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_right (k - 1) (l - 1)
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hkd 2) (by positivity)
            _ = 8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) ^ 3 * (1 / (p.N : ℝ)) := by ring
        have h2 : |quadFormA (fun r s => bernHess p.n p.hn2 c r s z) w -
            quadFormA (fun r s => bernHess p.n p.hn2 c r s z) v| ≤
            8 * U * (p.n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (p.J : ℝ)) := by
          unfold quadFormA
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ r : Fin (k - 1), ∑ s : Fin (k - 1),
                  |(w r * w s - v r * v s) * bernHess p.n p.hn2 c (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s) z| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                rw [← sub_mul]
            _ ≤ ∑ _r : Fin (k - 1), ∑ _s : Fin (k - 1),
                  ((2 * (1 / (p.J : ℝ))) * (4 * U * (p.n : ℝ) ^ 2)) := by
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul]
                have hww : |w r * w s - v r * v s| ≤ 2 * (1 / (p.J : ℝ)) := by
                  have hsplit : w r * w s - v r * v s = (w r - v r) * w s + v r * (w s - v s) := by ring
                  rw [hsplit]
                  calc _ ≤ |(w r - v r) * w s| + |v r * (w s - v s)| := abs_add_le _ _
                    _ = |w r - v r| * |w s| + |v r| * |w s - v s| := by rw [abs_mul, abs_mul]
                    _ ≤ (1 / (p.J : ℝ)) * 1 + 1 * (1 / (p.J : ℝ)) :=
                        add_le_add (mul_le_mul (hdist_w r) (hw1 s) (abs_nonneg _) (by positivity))
                          (mul_le_mul (hv1 r) (hdist_w s) (abs_nonneg _) zero_le_one)
                    _ = 2 * (1 / (p.J : ℝ)) := by ring
                exact mul_le_mul hww (bernHess_abs_le p.hn2 hU_nn hc_bd _ _
                  (affineSet_subset_unitCube (simplexGrid_subset hz))) (abs_nonneg _) (by positivity)
            _ = ((k - 1 : ℕ) : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 2 * (1 / (p.J : ℝ))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ (d : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 2 * (1 / (p.J : ℝ))) := by
                have hkd : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_right (k - 1) (l - 1)
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hkd 2) (by positivity)
            _ = 8 * U * (p.n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (p.J : ℝ)) := by ring
        have hneg := hc_A z hz v hv
        linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, p.hmesh2]
      · intro x hx w hw1 hw_bd
        obtain ⟨z, hz, hdist_x⟩ := exists_simplexGrid_approx p.hN1 hx
        obtain ⟨v, hv, hdist_w⟩ := exists_dirGrid_approx p.hJ1 hw1 hw_bd
        have hv1 := (dirGrid_mem_spec p.hJ1 hv).1
        have h1 : |quadFormB (fun r s => bernHess p.n p.hn2 c r s x) w -
            quadFormB (fun r s => bernHess p.n p.hn2 c r s z) w| ≤
            8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) ^ 3 * (1 / (p.N : ℝ)) := by
          unfold quadFormB
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ r : Fin (l - 1), ∑ s : Fin (l - 1),
                  |w r * w s * (bernHess p.n p.hn2 c (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s) x -
                    bernHess p.n p.hn2 c (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s) z)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                rw [← mul_sub]
            _ ≤ ∑ _r : Fin (l - 1), ∑ _s : Fin (l - 1),
                  (8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) * (1 / (p.N : ℝ))) := by
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul, abs_mul]
                have hww : |w r| * |w s| ≤ 1 := mul_le_one₀ (hw1 r) (abs_nonneg _) (hw1 s)
                have hhl := bernHess_lipschitz p.hn2 hU_nn hc_bd (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s)
                  (affineSet_subset_unitCube hx) (affineSet_subset_unitCube (simplexGrid_subset hz)) hdist_x
                exact (mul_le_of_le_one_left (abs_nonneg _) hww).trans hhl
            _ = ((l - 1 : ℕ) : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) * (1 / (p.N : ℝ))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ (d : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) * (1 / (p.N : ℝ))) := by
                have hld : ((l - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_left (l - 1) (k - 1)
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hld 2) (by positivity)
            _ = 8 * U * (p.n : ℝ) ^ 3 * (d : ℝ) ^ 3 * (1 / (p.N : ℝ)) := by ring
        have h2 : |quadFormB (fun r s => bernHess p.n p.hn2 c r s z) w -
            quadFormB (fun r s => bernHess p.n p.hn2 c r s z) v| ≤
            8 * U * (p.n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (p.J : ℝ)) := by
          unfold quadFormB
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ r : Fin (l - 1), ∑ s : Fin (l - 1),
                  |(w r * w s - v r * v s) * bernHess p.n p.hn2 c (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s) z| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                rw [← sub_mul]
            _ ≤ ∑ _r : Fin (l - 1), ∑ _s : Fin (l - 1),
                  ((2 * (1 / (p.J : ℝ))) * (4 * U * (p.n : ℝ) ^ 2)) := by
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul]
                have hww : |w r * w s - v r * v s| ≤ 2 * (1 / (p.J : ℝ)) := by
                  have hsplit : w r * w s - v r * v s = (w r - v r) * w s + v r * (w s - v s) := by ring
                  rw [hsplit]
                  calc _ ≤ |(w r - v r) * w s| + |v r * (w s - v s)| := abs_add_le _ _
                    _ = |w r - v r| * |w s| + |v r| * |w s - v s| := by rw [abs_mul, abs_mul]
                    _ ≤ (1 / (p.J : ℝ)) * 1 + 1 * (1 / (p.J : ℝ)) :=
                        add_le_add (mul_le_mul (hdist_w r) (hw1 s) (abs_nonneg _) (by positivity))
                          (mul_le_mul (hv1 r) (hdist_w s) (abs_nonneg _) zero_le_one)
                    _ = 2 * (1 / (p.J : ℝ)) := by ring
                exact mul_le_mul hww (bernHess_abs_le p.hn2 hU_nn hc_bd _ _
                  (affineSet_subset_unitCube (simplexGrid_subset hz))) (abs_nonneg _) (by positivity)
            _ = ((l - 1 : ℕ) : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 2 * (1 / (p.J : ℝ))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ (d : ℝ) ^ 2 * (8 * U * (p.n : ℝ) ^ 2 * (1 / (p.J : ℝ))) := by
                have hld : ((l - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_left (l - 1) (k - 1)
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hld 2) (by positivity)
            _ = 8 * U * (p.n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (p.J : ℝ)) := by ring
        have hneg := hc_B z hz v hv
        linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, p.hmesh2]
    have hG_le_P := sconc_le_of_isSepConcave hM_ub hP_conc hP_ge_F ProbDist.uniform ProbDist.uniform
    have hunif_eq : combineAB (affineOfProbDist hk (@ProbDist.uniform (Fin k) _ _))
        (affineOfProbDist hl (@ProbDist.uniform (Fin l) _ _)) = uniformAffine k l := by
      funext idx
      refine Fin.addCases (fun i => by simp [combineAB, uniformAffine, affineOfProbDist, ProbDist.uniform])
        (fun j => by simp [combineAB, uniformAffine, affineOfProbDist, ProbDist.uniform]) idx
    rwa [hunif_eq] at hG_le_P
  -- Step 2: Feasibility and upper bound via the `C³` smoothed Bernstein witness `P_*`
  let Gtilde : (Fin d → ℝ) → ℝ := fun z =>
    if hz : z ∈ affineSet k l then
      G (probDistOfAffine hk (splitA z) hz.1) (probDistOfAffine hl (splitB z) hz.2)
    else 0
  have hGtilde_nn : ∀ z, 0 ≤ Gtilde z := fun z => by
    dsimp only [Gtilde]; split_ifs with hz; exact hG_nn _ _; exact le_rfl
  have hGtilde_le : ∀ z, Gtilde z ≤ M0 := fun z => by
    dsimp only [Gtilde]; split_ifs with hz; exact hG_le _ _; exact p.hM0_pos.le
  have hGtilde_abs : ∀ z, |Gtilde z| ≤ M0 := fun z => by
    rw [abs_of_nonneg (hGtilde_nn z)]; exact hGtilde_le z
  have hGtilde_meas : AEStronglyMeasurable Gtilde volume := by
    have hS_closed : IsClosed (affineSet k l) := by
      have hA_cl : IsClosed { x : Fin d → ℝ | splitA x ∈ affineSimplex k } :=
        isClosed_affineSimplex'.preimage (continuous_pi fun i => continuous_apply _)
      have hB_cl : IsClosed { x : Fin d → ℝ | splitB x ∈ affineSimplex l } :=
        isClosed_affineSimplex'.preimage (continuous_pi fun j => continuous_apply _)
      exact hA_cl.inter hB_cl
    have hG_cont : ContinuousOn Gtilde (affineSet k l) := by
      intro x hx
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      -- Continuity from `affine_modulus_F_G` and `omegaAff(v) → 0` as `v → 0⁺`
      have hcont_om : Filter.Tendsto (fun v : ℝ => omegaAff k l A0 v) (𝓝[≥] 0) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun v : ℝ => ((k + l : ℕ) : ℝ) * v / 2) (𝓝[≥] 0) (𝓝[≥] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun v : ℝ => ((k + l : ℕ) : ℝ) * v / 2) := by fun_prop
            simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with v hv
            have hv0 : 0 ≤ v := hv
            exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv0) (by norm_num)
        have h2 : Filter.Tendsto (fun u : ℝ => omegaModulus A0 u) (𝓝[≥] 0) (𝓝 0) := by
          have hc : Continuous (fun v : ℝ =>
              A0 * min 1 (2 * v) + 2 * (-(min (2 * v) (1 / 2) * Real.log (min (2 * v) (1 / 2))) -
                (1 - min (2 * v) (1 / 2)) * Real.log (1 - min (2 * v) (1 / 2))) / Real.log 2) := by
            have ha : Continuous (fun v : ℝ => min (2 * v) (1 / 2 : ℝ)) :=
              (continuous_const.mul continuous_id).min continuous_const
            exact (continuous_const.mul (continuous_const.min (continuous_const.mul continuous_id))).add
              ((continuous_const.mul ((Real.continuous_mul_log.comp ha).neg.sub
                (Real.continuous_mul_log.comp (continuous_const.sub ha)))).div_const (Real.log 2))
          have h0v : A0 * min 1 (2 * (0 : ℝ)) + 2 * (-(min (2 * (0 : ℝ)) (1 / 2) * Real.log (min (2 * (0 : ℝ)) (1 / 2))) -
              (1 - min (2 * (0 : ℝ)) (1 / 2)) * Real.log (1 - min (2 * (0 : ℝ)) (1 / 2))) / Real.log 2 = 0 := by
            simp [Real.log_one]
          have hct := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
          rw [h0v] at hct
          refine hct.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with v hv
          have hv0 : 0 ≤ v := hv
          set u := min (2 * v) (1 / 2 : ℝ)
          have hu0 : 0 ≤ u := le_min (by linarith) (by norm_num)
          have h1mu : 0 < 1 - u := by linarith [min_le_right (2 * v) (1 / 2 : ℝ)]
          unfold omegaModulus binaryEntropy negPLogP log2
          rw [if_neg (not_le.mpr h1mu)]
          by_cases hu : u ≤ 0
          · have hu' : u = 0 := le_antisymm hu hu0
            rw [if_pos hu]; dsimp only [u] at hu' ⊢; rw [hu']; simp [Real.log_one]
          · rw [if_neg hu]; ring
        exact h2.comp h1
      rw [Metric.tendsto_nhdsWithin_nhds] at hcont_om
      obtain ⟨r, hr, hrom⟩ := hcont_om δ hδ
      refine ⟨r, hr, fun y hy hdist => ?_⟩
      simp only [Gtilde, hx, hy, dite_true, Real.dist_eq]
      have hcoord : ∀ idx, |y idx - x idx| ≤ dist y x := fun idx => by
        have := dist_le_pi_dist y x idx; rwa [Real.dist_eq] at this
      have hmod := (affine_modulus_F_G hk hl P d₁ d₂ hd₁ hd₂ hlam hy hx dist_nonneg hcoord).2
      have hlt : omegaAff k l A0 (dist y x) < δ := by
        have h1 := hrom (show dist y x ∈ Set.Ici (0 : ℝ) from dist_nonneg)
          (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg])
        rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
        · exact h1
        · unfold omegaAff omegaModulus
          have hbv0 : 0 ≤ 2 * (((k + l : ℕ) : ℝ) * dist y x / 2) := by positivity
          exact add_nonneg (mul_nonneg p.hA0_nn (le_min zero_le_one hbv0))
            (mul_nonneg (by norm_num) (binaryEntropy_nonneg' (le_min hbv0 (by norm_num))
              ((min_le_right _ _).trans (by norm_num))))
      exact hmod.trans_lt hlt
    have hEq_ind : Gtilde = Set.indicator (affineSet k l) Gtilde := by
      funext z; simp only [Set.indicator]; split_ifs with hz; rfl; simp [Gtilde, hz]
    rw [hEq_ind]
    exact (aestronglyMeasurable_indicator_iff hS_closed.measurableSet).mpr
      (hG_cont.aestronglyMeasurable hS_closed.measurableSet)
  -- Define `g = c3Mollify Gtilde s₀ p.η ρ`
  let s₀ := uniformAffine k l
  let g := c3Mollify Gtilde s₀ p.η ρ
  obtain ⟨hg_c3, hg_d1, hg_d2⟩ : ∃ c : C3UnitCubeBound g B0,
      (∀ r x, c.d1 r x = c3MollifyDeriv Gtilde s₀ p.η ρ (Function.update (0 : Fin d → ℕ) r 1) x) ∧
      (∀ r s x, c.d2 r s x =
        c3MollifyDeriv Gtilde s₀ p.η ρ
          (Function.update (Function.update (0 : Fin d → ℕ) r 1) s ((Function.update (0 : Fin d → ℕ) r 1) s + 1)) x) :=
    ⟨c3Mollify_isC3 hGtilde_meas hGtilde_abs s₀ p.hη_pos (by linarith [p.hη_le]) hρ_pos hρ_le1,
     c3Mollify_isC3_d1 hGtilde_meas hGtilde_abs s₀ p.hη_pos (by linarith [p.hη_le]) hρ_pos hρ_le1,
     c3Mollify_isC3_d2 hGtilde_meas hGtilde_abs s₀ p.hη_pos (by linarith [p.hη_le]) hρ_pos hρ_le1⟩
  -- Key geometry: for `x ∈ S̃` and `‖w‖_∞ ≤ ρ`, `T_η(x) - w ∈ S̃`
  have hT_shift_mem : ∀ x ∈ affineSet k l, ∀ w : Fin d → ℝ, (∀ i, |w i| ≤ ρ) →
      (fun i => (1 - p.η) * x i + p.η * s₀ i - w i) ∈ affineSet k l := by
    intro x hx w hw
    have hη_pos := p.hη_pos
    have h1mη : 0 < 1 - p.η := by linarith [p.hη_le]
    have hd_rho : (d : ℝ) * ρ ≤ p.η / (4 * ((d : ℝ) + 1)) := by
      dsimp only [ρ]
      have h1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
      calc (d : ℝ) * (p.η / (4 * ((d : ℝ) + 1) ^ 2))
          ≤ ((d : ℝ) + 1) * (p.η / (4 * ((d : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = p.η / (4 * ((d : ℝ) + 1)) := by field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]
    have hk_le : (k : ℝ) ≤ (d : ℝ) + 1 := by
      have : k ≤ (k - 1) + (l - 1) + 1 := by omega
      exact_mod_cast this
    have hl_le : (l : ℝ) ≤ (d : ℝ) + 1 := by
      have : l ≤ (k - 1) + (l - 1) + 1 := by omega
      exact_mod_cast this
    have hρ_le_k : ρ ≤ p.η / (k : ℝ) := by
      calc ρ ≤ (d : ℝ) * ρ := le_mul_of_one_le_left hρ_pos.le (by exact_mod_cast hd)
        _ ≤ p.η / (4 * ((d : ℝ) + 1)) := hd_rho
        _ ≤ p.η / (k : ℝ) := by
            refine div_le_div_of_nonneg_left hη_pos.le (Nat.cast_pos.mpr hk) (by linarith)
    have hρ_le_l : ρ ≤ p.η / (l : ℝ) := by
      calc ρ ≤ (d : ℝ) * ρ := le_mul_of_one_le_left hρ_pos.le (by exact_mod_cast hd)
        _ ≤ p.η / (4 * ((d : ℝ) + 1)) := hd_rho
        _ ≤ p.η / (l : ℝ) := by
            refine div_le_div_of_nonneg_left hη_pos.le (Nat.cast_pos.mpr hl) (by linarith)
    refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun j => ?_, ?_⟩⟩
    · dsimp only [splitA]
      have hs0i : s₀ (Fin.castAdd (l - 1) i) = 1 / (k : ℝ) := by simp [s₀, uniformAffine, combineAB]
      rw [hs0i]
      have hwi := (abs_le.mp (hw (Fin.castAdd (l - 1) i))).2
      have hxi : 0 ≤ x (Fin.castAdd (l - 1) i) := hx.1.1 i
      nlinarith [show p.η * (1 / (k : ℝ)) = p.η / (k : ℝ) by ring]
    · dsimp only [splitA]
      have hsum_w : ∑ i : Fin (k - 1), (-w (Fin.castAdd (l - 1) i)) ≤ ((k - 1 : ℕ) : ℝ) * ρ := by
        calc ∑ i : Fin (k - 1), (-w (Fin.castAdd (l - 1) i))
            ≤ ∑ _i : Fin (k - 1), ρ := Finset.sum_le_sum fun i _ => by
              have := (abs_le.mp (hw (Fin.castAdd (l - 1) i))).1; linarith
          _ = ((k - 1 : ℕ) : ℝ) * ρ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_s0 : ∑ i : Fin (k - 1), s₀ (Fin.castAdd (l - 1) i) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
        simp [s₀, uniformAffine, combineAB, div_eq_mul_inv]
      have hsum_x : ∑ i : Fin (k - 1), x (Fin.castAdd (l - 1) i) ≤ 1 := hx.1.2
      have hsplit : ∑ i : Fin (k - 1), ((1 - p.η) * x (Fin.castAdd (l - 1) i) +
            p.η * s₀ (Fin.castAdd (l - 1) i) - w (Fin.castAdd (l - 1) i)) =
          (1 - p.η) * (∑ i : Fin (k - 1), x (Fin.castAdd (l - 1) i)) +
          p.η * (∑ i : Fin (k - 1), s₀ (Fin.castAdd (l - 1) i)) +
          ∑ i : Fin (k - 1), (-w (Fin.castAdd (l - 1) i)) := by
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit, hsum_s0]
      have hk_rem : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
        rw [hsub]; field_simp [hk_pos.ne']; ring
      have hkm1_rho : ((k - 1 : ℕ) : ℝ) * ρ ≤ p.η / (k : ℝ) := by
        have h1 : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_right (k - 1) (l - 1)
        calc ((k - 1 : ℕ) : ℝ) * ρ ≤ (d : ℝ) * ρ := mul_le_mul_of_nonneg_right h1 hρ_pos.le
          _ ≤ p.η / (4 * ((d : ℝ) + 1)) := hd_rho
          _ ≤ p.η / (k : ℝ) := div_le_div_of_nonneg_left hη_pos.le (Nat.cast_pos.mpr hk) (by linarith)
      nlinarith [show p.η * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) + p.η / (k : ℝ) = p.η by
        have : p.η * (1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ)) = p.η / (k : ℝ) := by rw [hk_rem]; ring
        linarith]
    · dsimp only [splitB]
      have hs0j : s₀ (Fin.natAdd (k - 1) j) = 1 / (l : ℝ) := by simp [s₀, uniformAffine, combineAB]
      rw [hs0j]
      have hwj := (abs_le.mp (hw (Fin.natAdd (k - 1) j))).2
      have hxj : 0 ≤ x (Fin.natAdd (k - 1) j) := hx.2.1 j
      nlinarith [show p.η * (1 / (l : ℝ)) = p.η / (l : ℝ) by ring]
    · dsimp only [splitB]
      have hsum_w : ∑ j : Fin (l - 1), (-w (Fin.natAdd (k - 1) j)) ≤ ((l - 1 : ℕ) : ℝ) * ρ := by
        calc ∑ j : Fin (l - 1), (-w (Fin.natAdd (k - 1) j))
            ≤ ∑ _j : Fin (l - 1), ρ := Finset.sum_le_sum fun j _ => by
              have := (abs_le.mp (hw (Fin.natAdd (k - 1) j))).1; linarith
          _ = ((l - 1 : ℕ) : ℝ) * ρ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_s0 : ∑ j : Fin (l - 1), s₀ (Fin.natAdd (k - 1) j) = ((l - 1 : ℕ) : ℝ) / (l : ℝ) := by
        simp [s₀, uniformAffine, combineAB, div_eq_mul_inv]
      have hsum_x : ∑ j : Fin (l - 1), x (Fin.natAdd (k - 1) j) ≤ 1 := hx.2.2
      have hsplit : ∑ j : Fin (l - 1), ((1 - p.η) * x (Fin.natAdd (k - 1) j) +
            p.η * s₀ (Fin.natAdd (k - 1) j) - w (Fin.natAdd (k - 1) j)) =
          (1 - p.η) * (∑ j : Fin (l - 1), x (Fin.natAdd (k - 1) j)) +
          p.η * (∑ j : Fin (l - 1), s₀ (Fin.natAdd (k - 1) j)) +
          ∑ j : Fin (l - 1), (-w (Fin.natAdd (k - 1) j)) := by
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit, hsum_s0]
      have hl_rem : 1 - ((l - 1 : ℕ) : ℝ) / (l : ℝ) = 1 / (l : ℝ) := by
        have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
        have hsub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl]; norm_num
        rw [hsub]; field_simp [hl_pos.ne']; ring
      have hlm1_rho : ((l - 1 : ℕ) : ℝ) * ρ ≤ p.η / (l : ℝ) := by
        have h1 : ((l - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_left (l - 1) (k - 1)
        calc ((l - 1 : ℕ) : ℝ) * ρ ≤ (d : ℝ) * ρ := mul_le_mul_of_nonneg_right h1 hρ_pos.le
          _ ≤ p.η / (4 * ((d : ℝ) + 1)) := hd_rho
          _ ≤ p.η / (l : ℝ) := div_le_div_of_nonneg_left hη_pos.le (Nat.cast_pos.mpr hl) (by linarith)
      nlinarith [show p.η * (((l - 1 : ℕ) : ℝ) / (l : ℝ)) + p.η / (l : ℝ) = p.η by
        have : p.η * (1 - ((l - 1 : ℕ) : ℝ) / (l : ℝ)) = p.η / (l : ℝ) := by rw [hl_rem]; ring
        linarith]
  -- Unit-mass kernel integral `∫ K_ρ(w) dw = 1`
  have hK_int : ∀ a : Fin d → ℝ,
      ∫ z : Fin d → ℝ, (∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ)) = 1 := fun a => by
    have hprod := integral_fin_prod (fun i u => ρ⁻¹ * c3Kernel ((a i - u) / ρ))
    rw [hprod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have h1 := MeasureTheory.integral_sub_left_eq_self (fun u => c3Kernel (u / ρ)) volume (a i)
    rw [h1]
    have h2 : ∫ u : ℝ, c3Kernel (u / ρ) = |ρ| * ∫ t : ℝ, c3Kernel t := by
      simpa [div_eq_inv_mul] using Measure.integral_comp_mul_left c3Kernel (ρ⁻¹)
    rw [h2, abs_of_pos hρ_pos]
    have hI : ∫ t : ℝ, c3Kernel t = 1 := by
      have hcc : ∫ t : ℝ, c3Kernel t = ∫ t in Set.Icc (-1 : ℝ) 1, c3Kernel t := by
        symm
        refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have hgt : 1 < |t| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact c3Deriv_support (m := 0) hgt
      rw [hcc, integral_c3Kernel_eq_one]
    rw [hI, mul_one, inv_mul_cancel₀ hρ_pos.ne']
  -- `0 ≤ g(x) ≤ M0` everywhere on `ℝ^d`
  have hg_bounds : ∀ x : Fin d → ℝ, 0 ≤ g x ∧ g x ≤ M0 := fun x => by
    have hK_nn : ∀ z : Fin d → ℝ, 0 ≤ ∏ i : Fin d, ρ⁻¹ * c3Kernel ((((1 - p.η) * x i + p.η * s₀ i) - z i) / ρ) :=
      fun z => Finset.prod_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr hρ_pos.le) (c3Kernel_nonneg _)
    have hK_int_meas : Integrable (fun z : Fin d → ℝ =>
        ∏ i : Fin d, ρ⁻¹ * c3Kernel ((((1 - p.η) * x i + p.η * s₀ i) - z i) / ρ)) volume := by
      refine Integrable.fintype_prod (f := fun i u => ρ⁻¹ * c3Kernel ((((1 - p.η) * x i + p.η * s₀ i) - u) / ρ)) fun i => ?_
      have hcont : Continuous (fun u : ℝ => ρ⁻¹ * c3Kernel ((((1 - p.η) * x i + p.η * s₀ i) - u) / ρ)) :=
        continuous_const.mul ((continuous_c3Deriv 0).comp (by fun_prop))
      have hsupp : HasCompactSupport (fun u : ℝ => ρ⁻¹ * c3Kernel ((((1 - p.η) * x i + p.η * s₀ i) - u) / ρ)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ((1 - p.η) * x i + p.η * s₀ i) - ρ)
          (b := ((1 - p.η) * x i + p.η * s₀ i) + ρ)) fun u hu => ?_
        rw [Function.mem_support] at hu; by_contra hnot
        have hgt : 1 < |(((1 - p.η) * x i + p.η * s₀ i) - u) / ρ| := by
          rw [abs_div, abs_of_pos hρ_pos, one_lt_div hρ_pos]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        exact hu (by simp [c3Kernel_support hgt])
      exact hcont.integrable_of_hasCompactSupport hsupp
    constructor
    · exact MeasureTheory.integral_nonneg fun z => mul_nonneg (hGtilde_nn z) (hK_nn z)
    · have hle := MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun z => mul_nonneg (hGtilde_nn z) (hK_nn z))
        (hK_int_meas.const_mul M0)
        (Filter.Eventually.of_forall fun z => mul_le_mul_of_nonneg_right (hGtilde_le z) (hK_nn z))
      rw [MeasureTheory.integral_const_mul, hK_int, mul_one] at hle
      exact hle
  -- `|g(x) - G(x)| ≤ ε / 16` for all `x ∈ S̃`
  have hg_approx : ∀ x (hx : x ∈ affineSet k l), |g x - Gtilde x| ≤ ε / 16 := by
    intro x hx
    let a : Fin d → ℝ := fun i => (1 - p.η) * x i + p.η * s₀ i
    have hK_nn : ∀ z : Fin d → ℝ, 0 ≤ ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ) :=
      fun z => Finset.prod_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr hρ_pos.le) (c3Kernel_nonneg _)
    have hK_int_meas : Integrable (fun z : Fin d → ℝ => ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ)) volume := by
      refine Integrable.fintype_prod (f := fun i u => ρ⁻¹ * c3Kernel ((a i - u) / ρ)) fun i => ?_
      have hcont : Continuous (fun u : ℝ => ρ⁻¹ * c3Kernel ((a i - u) / ρ)) :=
        continuous_const.mul ((continuous_c3Deriv 0).comp (by fun_prop))
      have hsupp : HasCompactSupport (fun u : ℝ => ρ⁻¹ * c3Kernel ((a i - u) / ρ)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a i - ρ) (b := a i + ρ)) fun u hu => ?_
        rw [Function.mem_support] at hu; by_contra hnot
        have hgt : 1 < |(a i - u) / ρ| := by
          rw [abs_div, abs_of_pos hρ_pos, one_lt_div hρ_pos]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        exact hu (by simp [c3Kernel_support hgt])
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hg_int : Integrable (fun z => Gtilde z * ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ)) volume :=
      (hK_int_meas.const_mul M0).mono' (hGtilde_meas.mul hK_int_meas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z)]
          exact mul_le_mul_of_nonneg_right (hGtilde_abs z) (hK_nn z))
    have hdiff : g x - Gtilde x = ∫ z : Fin d → ℝ, (Gtilde z - Gtilde x) * ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ) := by
      dsimp only [g, c3Mollify]
      have h1 : Gtilde x = ∫ z : Fin d → ℝ, Gtilde x * ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ) := by
        rw [MeasureTheory.integral_const_mul, hK_int, mul_one]
      conv_lhs => rw [h1]
      rw [← MeasureTheory.integral_sub hg_int (hK_int_meas.const_mul _)]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    rw [hdiff]
    have hpt : ∀ z, |(Gtilde z - Gtilde x) * ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ)| ≤
        (ε / 16) * ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ) := by
      intro z
      rw [abs_mul, abs_of_nonneg (hK_nn z)]
      by_cases hsupp : ∀ i, |a i - z i| ≤ ρ
      · have hz_mem : z ∈ affineSet k l := by
          have hz_eq : z = fun i => (1 - p.η) * x i + p.η * s₀ i - (a i - z i) := by funext i; dsimp [a]; ring
          rw [hz_eq]
          exact hT_shift_mem x hx (fun i => a i - z i) hsupp
        have hdist_zx : ∀ i, |z i - x i| ≤ 2 * p.η := fun i => by
          have hx01 := affineSet_subset_unitCube hx i
          have hs01 := affineSet_subset_unitCube (uniformAffine_mem hk hl) i
          have ha_x : |a i - x i| ≤ p.η := by
            have : a i - x i = p.η * (s₀ i - x i) := by dsimp [a]; ring
            rw [this, abs_mul, abs_of_pos p.hη_pos]
            have h1 : |s₀ i - x i| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx01.1, hx01.2, hs01.1, hs01.2]
            exact mul_le_of_le_one_right p.hη_pos.le h1
          have hρ_le_η : ρ ≤ p.η := by
            dsimp only [ρ]
            exact div_le_self p.hη_pos.le (by nlinarith)
          have htri := abs_add_le (z i - a i) (a i - x i)
          have hza : |z i - a i| ≤ ρ := by rw [abs_sub_comm]; exact hsupp i
          rw [show z i - x i = (z i - a i) + (a i - x i) by ring]
          linarith
        have hmod := (affine_modulus_F_G hk hl P d₁ d₂ hd₁ hd₂ hlam hz_mem hx (by positivity) hdist_zx).2
        have hle : |Gtilde z - Gtilde x| ≤ ε / 16 := by
          simp only [Gtilde, hz_mem, hx, dite_true]
          exact hmod.trans p.hη_mod
        exact mul_le_mul_of_nonneg_right hle (hK_nn z)
      · push_neg at hsupp
        obtain ⟨i₀, hi₀⟩ := hsupp
        have hgt : 1 < |(a i₀ - z i₀) / ρ| := by rw [abs_div, abs_of_pos hρ_pos, one_lt_div hρ_pos]; exact hi₀
        have hzero : ∏ i : Fin d, ρ⁻¹ * c3Kernel ((a i - z i) / ρ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [c3Kernel_support hgt])
        rw [hzero, mul_zero, mul_zero]
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    have hle := MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hK_int_meas.const_mul (ε / 16)) (Filter.Eventually.of_forall hpt)
    rw [MeasureTheory.integral_const_mul, hK_int, mul_one] at hle
    exact hle
  -- Separate concavity of `g` on `S̃` implies `vᵀ H_{bb} g(z) v ≤ 0` for all `z ∈ S_N`, `v ∈ V_J^{(b)}`
  have hg_hessA : ∀ z (hz : z ∈ affineSet k l), ∀ v : Fin (k - 1) → ℝ,
      quadFormA (fun r s => hg_c3.d2 r s z) v ≤ 0 := by
    intro z hz v
    -- For sufficiently small `δ > 0`, `T_η(z ± t v) - w ∈ S̃` for all `‖w‖_∞ ≤ ρ` and `t ∈ (-δ, δ)`!
    set vMax := 1 + ∑ i : Fin (k - 1), |v i|
    have hvMax_pos : 0 < vMax := by
      have : (0 : ℝ) ≤ ∑ i : Fin (k - 1), |v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    set δ := ρ / (2 * vMax)
    have hδ_pos : 0 < δ := by positivity
    let wV : Fin d → ℝ := combineAB v (fun _ => 0)
    have hconc_nbhd : ∀ t ∈ Set.Ioo (0 : ℝ) δ, (1 / 2 : ℝ) * g (fun i => z i + (-t) * wV i) +
        (1 / 2 : ℝ) * g (fun i => z i + t * wV i) ≤ g z := by
      intro t ht
      -- Change variables `z' = T_η(x) - w` in `g`:
      -- `g(x) = ∫ Gtilde(T_η(x) - w) K_ρ(w) dw`.
      have hchg : ∀ x : Fin d → ℝ, g x =
          ∫ w : Fin d → ℝ, Gtilde (fun i => (1 - p.η) * x i + p.η * s₀ i - w i) *
            ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ) := fun x => by
        dsimp only [g, c3Mollify]
        let a : Fin d → ℝ := fun i => (1 - p.η) * x i + p.η * s₀ i
        have h1 := MeasureTheory.integral_sub_left_eq_self
          (fun u : Fin d → ℝ => Gtilde (a - u) * ∏ i : Fin d, ρ⁻¹ * c3Kernel (u i / ρ)) volume a
        have hEqR : (fun w : Fin d → ℝ => Gtilde (fun i => (1 - p.η) * x i + p.η * s₀ i - w i) *
              ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ)) =
            fun u : Fin d → ℝ => Gtilde (a - u) * ∏ i : Fin d, ρ⁻¹ * c3Kernel (u i / ρ) := funext fun _ => rfl
        rw [hEqR, ← h1]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only [Pi.sub_apply, sub_sub_cancel, a]
      rw [hchg _, hchg _, hchg z]
      have hK_nn : ∀ w : Fin d → ℝ, 0 ≤ ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ) :=
        fun w => Finset.prod_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr hρ_pos.le) (c3Kernel_nonneg _)
      have hK_int_meas : Integrable (fun w : Fin d → ℝ => ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ)) volume := by
        refine Integrable.fintype_prod (f := fun i u => ρ⁻¹ * c3Kernel (u / ρ)) fun i => ?_
        have hcont : Continuous (fun u : ℝ => ρ⁻¹ * c3Kernel (u / ρ)) :=
          continuous_const.mul ((continuous_c3Deriv 0).comp (by fun_prop))
        have hsupp : HasCompactSupport (fun u : ℝ => ρ⁻¹ * c3Kernel (u / ρ)) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ρ) (b := ρ)) fun u hu => ?_
          rw [Function.mem_support] at hu; by_contra hnot
          have hgt : 1 < |u / ρ| := by
            rw [abs_div, abs_of_pos hρ_pos, one_lt_div hρ_pos]
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          exact hu (by simp [c3Kernel_support hgt])
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hint_x : ∀ x : Fin d → ℝ, Integrable (fun w : Fin d → ℝ =>
          Gtilde (fun i => (1 - p.η) * x i + p.η * s₀ i - w i) * ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ)) volume := fun x => by
        let a : Fin d → ℝ := fun i => (1 - p.η) * x i + p.η * s₀ i
        have hmeas : AEStronglyMeasurable (fun w : Fin d → ℝ => Gtilde (a - w)) volume :=
          hGtilde_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume a)
        refine (hK_int_meas.const_mul M0).mono' (hmeas.mul hK_int_meas.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn w)]
        exact mul_le_mul_of_nonneg_right (hGtilde_abs _) (hK_nn w)
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add ((hint_x _).const_mul _) ((hint_x _).const_mul _)]
      refine MeasureTheory.integral_mono ((hint_x _).const_mul _ |>.add ((hint_x _).const_mul _)) (hint_x z) fun w => ?_
      by_cases hw : ∀ i, |w i| ≤ ρ
      · have htw_le : ∀ i, |w i + (1 - p.η) * t * wV i| ≤ 2 * ρ ∧ |w i - (1 - p.η) * t * wV i| ≤ 2 * ρ := by
          intro i
          have hwi := hw i
          have hwv : |wV i| ≤ vMax := by
            refine Fin.addCases (fun i' => ?_) (fun _ => by simp [wV, combineAB]; exact hvMax_pos.le) i
            simp only [wV, combineAB, Fin.addCases_left]
            have : |v i'| ≤ ∑ m : Fin (k - 1), |v m| :=
              Finset.single_le_sum (fun m _ => abs_nonneg (v m)) (Finset.mem_univ i')
            linarith
          have hprod : |(1 - p.η) * t * wV i| ≤ ρ / 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith [p.hη_le]), abs_of_pos ht.1]
            have ht_le : t ≤ ρ / (2 * vMax) := ht.2.le
            have h1 : (1 - p.η) * t ≤ t := by nlinarith [p.hη_pos, ht.1]
            calc (1 - p.η) * t * |wV i| ≤ t * vMax :=
                  mul_le_mul h1 hwv (abs_nonneg _) ht.1.le
              _ ≤ (ρ / (2 * vMax)) * vMax := mul_le_mul_of_nonneg_right ht_le hvMax_pos.le
              _ = ρ / 2 := by field_simp [hvMax_pos.ne']
          constructor
          · calc |w i + (1 - p.η) * t * wV i| ≤ |w i| + |(1 - p.η) * t * wV i| := abs_add_le _ _
              _ ≤ ρ + ρ / 2 := add_le_add hwi hprod
              _ ≤ 2 * ρ := by linarith
          · calc |w i - (1 - p.η) * t * wV i| ≤ |w i| + |(1 - p.η) * t * wV i| := abs_sub _ _
              _ ≤ ρ + ρ / 2 := add_le_add hwi hprod
              _ ≤ 2 * ρ := by linarith
        -- Since `d * (2 ρ) ≤ η / (2 (d + 1)) < η / (d + 1)`, both `z_minus` and `z_plus` lie in `affineSet k l`!
        have hT_2rho : ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 2 * ρ) →
            (fun i => (1 - p.η) * z i + p.η * s₀ i - u i) ∈ affineSet k l := by
          intro u hu
          have hd_2rho : (d : ℝ) * (2 * ρ) ≤ p.η / (2 * ((d : ℝ) + 1)) := by
            dsimp only [ρ]
            have h1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
            calc (d : ℝ) * (2 * (p.η / (4 * ((d : ℝ) + 1) ^ 2)))
                ≤ ((d : ℝ) + 1) * (2 * (p.η / (4 * ((d : ℝ) + 1) ^ 2))) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = p.η / (2 * ((d : ℝ) + 1)) := by field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
          have hk_le : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ (k - 1) + (l - 1) + 1)
          have hl_le : (l : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : l ≤ (k - 1) + (l - 1) + 1)
          have h2ρ_k : 2 * ρ ≤ p.η / (k : ℝ) := by
            calc 2 * ρ ≤ (d : ℝ) * (2 * ρ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)
              _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
              _ ≤ p.η / (k : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hk) (by linarith)
          have h2ρ_l : 2 * ρ ≤ p.η / (l : ℝ) := by
            calc 2 * ρ ≤ (d : ℝ) * (2 * ρ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)
              _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
              _ ≤ p.η / (l : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hl) (by linarith)
          refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun j => ?_, ?_⟩⟩
          · dsimp only [splitA]
            have hs0i : s₀ (Fin.castAdd (l - 1) i) = 1 / (k : ℝ) := by simp [s₀, uniformAffine, combineAB]
            rw [hs0i]
            have hui := (abs_le.mp (hu (Fin.castAdd (l - 1) i))).2
            have hzi : 0 ≤ z (Fin.castAdd (l - 1) i) := hz.1.1 i
            have h1m : 0 < 1 - p.η := by linarith [p.hη_le]
            nlinarith [h2ρ_k, hui, hzi, h1m, show p.η * (1 / (k : ℝ)) = p.η / (k : ℝ) by ring]
          · dsimp only [splitA]
            have hsum_u : ∑ i : Fin (k - 1), (-u (Fin.castAdd (l - 1) i)) ≤ ((k - 1 : ℕ) : ℝ) * (2 * ρ) := by
              calc _ ≤ ∑ _i : Fin (k - 1), (2 * ρ) := Finset.sum_le_sum fun i _ => by
                    have := (abs_le.mp (hu (Fin.castAdd (l - 1) i))).1; linarith
                _ = ((k - 1 : ℕ) : ℝ) * (2 * ρ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hsum_s0 : ∑ i : Fin (k - 1), s₀ (Fin.castAdd (l - 1) i) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
              simp [s₀, uniformAffine, combineAB, div_eq_mul_inv]
            have hsplit : ∑ i : Fin (k - 1), ((1 - p.η) * z (Fin.castAdd (l - 1) i) +
                  p.η * s₀ (Fin.castAdd (l - 1) i) - u (Fin.castAdd (l - 1) i)) =
                (1 - p.η) * (∑ i : Fin (k - 1), z (Fin.castAdd (l - 1) i)) +
                p.η * (∑ i : Fin (k - 1), s₀ (Fin.castAdd (l - 1) i)) +
                ∑ i : Fin (k - 1), (-u (Fin.castAdd (l - 1) i)) := by
              simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsplit, hsum_s0]
            have hk_rem : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
              have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
              rw [hsub]; field_simp [hk_pos.ne']; ring
            have hkm1 : ((k - 1 : ℕ) : ℝ) * (2 * ρ) ≤ p.η / (k : ℝ) := by
              have h1 : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_right (k - 1) (l - 1)
              calc _ ≤ (d : ℝ) * (2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
                _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
                _ ≤ p.η / (k : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hk) (by linarith)
            have hsum_z : ∑ i : Fin (k - 1), z (Fin.castAdd (l - 1) i) ≤ 1 := hz.1.2
            have h1m : 0 < 1 - p.η := by linarith [p.hη_le]
            have htot : p.η * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) + p.η / (k : ℝ) = p.η := by
              have : p.η * (1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ)) = p.η / (k : ℝ) := by rw [hk_rem]; ring
              linarith
            nlinarith [hsum_u, hkm1, hsum_z, h1m, htot]
          · dsimp only [splitB]
            have hs0j : s₀ (Fin.natAdd (k - 1) j) = 1 / (l : ℝ) := by simp [s₀, uniformAffine, combineAB]
            rw [hs0j]
            have huj := (abs_le.mp (hu (Fin.natAdd (k - 1) j))).2
            have hzj : 0 ≤ z (Fin.natAdd (k - 1) j) := hz.2.1 j
            have h1m : 0 < 1 - p.η := by linarith [p.hη_le]
            nlinarith [h2ρ_l, huj, hzj, h1m, show p.η * (1 / (l : ℝ)) = p.η / (l : ℝ) by ring]
          · dsimp only [splitB]
            have hsum_u : ∑ j : Fin (l - 1), (-u (Fin.natAdd (k - 1) j)) ≤ ((l - 1 : ℕ) : ℝ) * (2 * ρ) := by
              calc _ ≤ ∑ _j : Fin (l - 1), (2 * ρ) := Finset.sum_le_sum fun j _ => by
                    have := (abs_le.mp (hu (Fin.natAdd (k - 1) j))).1; linarith
                _ = ((l - 1 : ℕ) : ℝ) * (2 * ρ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hsum_s0 : ∑ j : Fin (l - 1), s₀ (Fin.natAdd (k - 1) j) = ((l - 1 : ℕ) : ℝ) / (l : ℝ) := by
              simp [s₀, uniformAffine, combineAB, div_eq_mul_inv]
            have hsplit : ∑ j : Fin (l - 1), ((1 - p.η) * z (Fin.natAdd (k - 1) j) +
                  p.η * s₀ (Fin.natAdd (k - 1) j) - u (Fin.natAdd (k - 1) j)) =
                (1 - p.η) * (∑ j : Fin (l - 1), z (Fin.natAdd (k - 1) j)) +
                p.η * (∑ j : Fin (l - 1), s₀ (Fin.natAdd (k - 1) j)) +
                ∑ j : Fin (l - 1), (-u (Fin.natAdd (k - 1) j)) := by
              simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsplit, hsum_s0]
            have hl_rem : 1 - ((l - 1 : ℕ) : ℝ) / (l : ℝ) = 1 / (l : ℝ) := by
              have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
              have hsub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl]; norm_num
              rw [hsub]; field_simp [hl_pos.ne']; ring
            have hlm1 : ((l - 1 : ℕ) : ℝ) * (2 * ρ) ≤ p.η / (l : ℝ) := by
              have h1 : ((l - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_left (l - 1) (k - 1)
              calc _ ≤ (d : ℝ) * (2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
                _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
                _ ≤ p.η / (l : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hl) (by linarith)
            have hsum_z : ∑ j : Fin (l - 1), z (Fin.natAdd (k - 1) j) ≤ 1 := hz.2.2
            have h1m : 0 < 1 - p.η := by linarith [p.hη_le]
            have htot : p.η * (((l - 1 : ℕ) : ℝ) / (l : ℝ)) + p.η / (l : ℝ) = p.η := by
              have : p.η * (1 - ((l - 1 : ℕ) : ℝ) / (l : ℝ)) = p.η / (l : ℝ) := by rw [hl_rem]; ring
              linarith
            nlinarith [hsum_u, hlm1, hsum_z, h1m, htot]
        let zM : Fin d → ℝ := fun i => (1 - p.η) * (z i + (-t) * wV i) + p.η * s₀ i - w i
        let zP : Fin d → ℝ := fun i => (1 - p.η) * (z i + t * wV i) + p.η * s₀ i - w i
        let z0 : Fin d → ℝ := fun i => (1 - p.η) * z i + p.η * s₀ i - w i
        have hzM : zM ∈ affineSet k l := by
          have : zM = fun i => (1 - p.η) * z i + p.η * s₀ i - (w i + (1 - p.η) * t * wV i) := by funext i; dsimp [zM]; ring
          rw [this]; exact hT_2rho _ (fun i => (htw_le i).1)
        have hzP : zP ∈ affineSet k l := by
          have : zP = fun i => (1 - p.η) * z i + p.η * s₀ i - (w i - (1 - p.η) * t * wV i) := by funext i; dsimp [zP]; ring
          rw [this]; exact hT_2rho _ (fun i => (htw_le i).2)
        have hz0 : z0 ∈ affineSet k l := hT_shift_mem z hz w hw
        have hB_eq1 : splitB zM = splitB z0 := by funext j; simp [splitB, zM, z0, wV, combineAB]
        have hB_eq2 : splitB zP = splitB z0 := by funext j; simp [splitB, zP, z0, wV, combineAB]
        have hG_concA : (1 / 2 : ℝ) * Gtilde zM + (1 / 2 : ℝ) * Gtilde zP ≤ Gtilde z0 := by
          simp only [Gtilde, hzM, hzP, hz0, dite_true]
          have hb1 : probDistOfAffine hl (splitB zM) hzM.2 = probDistOfAffine hl (splitB z0) hz0.2 := by
            apply probDist_ext'; intro j; simp [probDistOfAffine, hB_eq1]
          have hb2 : probDistOfAffine hl (splitB zP) hzP.2 = probDistOfAffine hl (splitB z0) hz0.2 := by
            apply probDist_ext'; intro j; simp [probDistOfAffine, hB_eq2]
          rw [hb1, hb2]
          have hsc := (sconc_isSepConcave hM_ub).1
          let v2 : ProbDist (Fin 2) :=
            { pmf := fun _ => 1 / 2, nonneg := fun _ => by norm_num, sum_one := by simp [Fin.sum_univ_two] }
          let ch : Fin 2 → ProbDist (Fin k) := ![probDistOfAffine hk (splitA zM) hzM.1, probDistOfAffine hk (splitA zP) hzP.1]
          have hbary : ∀ x : Fin k, ∑ j : Fin 2, v2.pmf j * (ch j).pmf x = (probDistOfAffine hk (splitA z0) hz0.1).pmf x := by
            intro x; rw [Fin.sum_univ_two]
            simp only [v2, ch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, probDistOfAffine]
            split_ifs with hx
            · simp only [splitA, zM, zP, z0]; ring
            · simp only [splitA, zM, zP, z0]
              have hsum : (1 / 2 : ℝ) * ∑ i : Fin (k - 1), ((1 - p.η) * (z (Fin.castAdd (l - 1) i) + (-t) * wV (Fin.castAdd (l - 1) i)) +
                    p.η * s₀ (Fin.castAdd (l - 1) i) - w (Fin.castAdd (l - 1) i)) +
                  (1 / 2 : ℝ) * ∑ i : Fin (k - 1), ((1 - p.η) * (z (Fin.castAdd (l - 1) i) + t * wV (Fin.castAdd (l - 1) i)) +
                    p.η * s₀ (Fin.castAdd (l - 1) i) - w (Fin.castAdd (l - 1) i)) =
                  ∑ i : Fin (k - 1), ((1 - p.η) * z (Fin.castAdd (l - 1) i) + p.η * s₀ (Fin.castAdd (l - 1) i) - w (Fin.castAdd (l - 1) i)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              linarith
          have hstep := hsc (probDistOfAffine hk (splitA z0) hz0.1) (probDistOfAffine hl (splitB z0) hz0.2) 1 v2 ch hbary
          simpa [Fin.sum_univ_two, v2, ch] using hstep
        have hK := hK_nn w
        have : (1 / 2 : ℝ) * (Gtilde zM * ∏ i, ρ⁻¹ * c3Kernel (w i / ρ)) +
            (1 / 2 : ℝ) * (Gtilde zP * ∏ i, ρ⁻¹ * c3Kernel (w i / ρ)) =
            ((1 / 2 : ℝ) * Gtilde zM + (1 / 2 : ℝ) * Gtilde zP) * ∏ i, ρ⁻¹ * c3Kernel (w i / ρ) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hG_concA hK
      · push_neg at hw
        obtain ⟨i₀, hi₀⟩ := hw
        have hgt : 1 < |w i₀ / ρ| := by rw [abs_div, abs_of_pos hρ_pos, one_lt_div hρ_pos]; exact hi₀
        have hzero : ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [c3Kernel_support hgt])
        simp [hzero]
    -- Apply `secondDeriv_nonpos_of_concave_nbhd` to `φ(t) = g(z + t wV)`!
    -- Differentiating `c3MollifyDeriv ... α (z + t wV)` in `t` along `wV` by chain rule:
    have hderiv_line : ∀ (α : Fin d → ℕ) (hα : ∑ i : Fin d, α i ≤ 1) (t : ℝ),
        HasDerivAt (fun τ => c3MollifyDeriv Gtilde s₀ p.η ρ α (fun i => z i + τ * wV i))
          (∑ r : Fin (k - 1), v r * c3MollifyDeriv Gtilde s₀ p.η ρ
            (Function.update α (Fin.castAdd (l - 1) r) (α (Fin.castAdd (l - 1) r) + 1))
            (fun i => z i + t * wV i)) t := fun α hα t => by
      have hd := hasDerivAt_c3MollifyDeriv_line hGtilde_meas hGtilde_abs p.hM0_pos.le s₀
        p.hη_pos (by linarith [p.hη_le]) hρ_pos hρ_le1 α hα z wV t
      refine hd.congr_deriv ?_
      rw [Fin.sum_univ_add]
      have hzero : ∀ j : Fin (l - 1), wV (Fin.natAdd (k - 1) j) = 0 := fun j => by simp [wV, combineAB]
      simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ => by simp [wV, combineAB]
    let φ : ℝ → ℝ := fun t => g (fun i => z i + t * wV i)
    let φ' : ℝ → ℝ := fun t => ∑ r : Fin (k - 1), v r * hg_c3.d1 (Fin.castAdd (l - 1) r) (fun i => z i + t * wV i)
    let φ'' : ℝ → ℝ := fun t => quadFormA (fun r s => hg_c3.d2 r s (fun i => z i + t * wV i)) v
    have h1 : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt φ (φ' t) t := fun t _ => by
      have h0 := hderiv_line 0 (by simp) t
      have hfun : φ = fun τ => c3MollifyDeriv Gtilde s₀ p.η ρ 0 (fun i => z i + τ * wV i) := by
        funext τ; simp [φ, g, c3Mollify, c3MollifyDeriv, c3Deriv]
      rw [hfun]
      exact h0.congr_deriv (by simp [φ', hg_d1])
    have h2 : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt φ' (φ'' t) t := fun t _ => by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (hderiv_line (Function.update 0 (Fin.castAdd (l - 1) r) 1)
          (by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.castAdd (l - 1) r))]
              have he : ∑ i ∈ Finset.univ.erase (Fin.castAdd (l - 1) r),
                  Function.update (0 : Fin d → ℕ) (Fin.castAdd (l - 1) r) 1 i = 0 :=
                Finset.sum_eq_zero fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
              simp [he]) t).const_mul (v r)
      have hφ'_eq : φ' = fun y => ∑ r : Fin (k - 1),
          v r * c3MollifyDeriv Gtilde s₀ p.η ρ (Function.update 0 (Fin.castAdd (l - 1) r) 1) (fun i => z i + y * wV i) := by
        funext y; simp [φ', hg_d1]
      rw [hφ'_eq]
      refine hsum.congr_deriv ?_
      dsimp only [φ'', quadFormA]
      simp_rw [hg_d2]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    have h0_le := secondDeriv_nonpos_of_concave_nbhd hδ_pos h1 h2 (fun t ht => by simpa [φ] using hconc_nbhd t ht)
    simpa [φ''] using h0_le
  -- Symmetric block-B Hessian negative-semidefiniteness for `g`
  have hg_hessB : ∀ z (hz : z ∈ affineSet k l), ∀ v : Fin (l - 1) → ℝ,
      quadFormB (fun r s => hg_c3.d2 r s z) v ≤ 0 := by
    intro z hz v
    set vMax := 1 + ∑ j : Fin (l - 1), |v j|
    have hvMax_pos : 0 < vMax := by
      have : (0 : ℝ) ≤ ∑ j : Fin (l - 1), |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    set δ := ρ / (2 * vMax)
    have hδ_pos : 0 < δ := by positivity
    let wV : Fin d → ℝ := combineAB (fun _ => 0) v
    have hconc_nbhd : ∀ t ∈ Set.Ioo (0 : ℝ) δ, (1 / 2 : ℝ) * g (fun i => z i + (-t) * wV i) +
        (1 / 2 : ℝ) * g (fun i => z i + t * wV i) ≤ g z := by
      intro t ht
      have hchg : ∀ x : Fin d → ℝ, g x =
          ∫ w : Fin d → ℝ, Gtilde (fun i => (1 - p.η) * x i + p.η * s₀ i - w i) *
            ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ) := fun x => by
        dsimp only [g, c3Mollify]
        let a : Fin d → ℝ := fun i => (1 - p.η) * x i + p.η * s₀ i
        have h1 := MeasureTheory.integral_sub_left_eq_self
          (fun u : Fin d → ℝ => Gtilde (a - u) * ∏ i : Fin d, ρ⁻¹ * c3Kernel (u i / ρ)) volume a
        have hEqR : (fun w : Fin d → ℝ => Gtilde (fun i => (1 - p.η) * x i + p.η * s₀ i - w i) *
              ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ)) =
            fun u : Fin d → ℝ => Gtilde (a - u) * ∏ i : Fin d, ρ⁻¹ * c3Kernel (u i / ρ) := funext fun _ => rfl
        rw [hEqR, ← h1]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only [Pi.sub_apply, sub_sub_cancel, a]
      rw [hchg _, hchg _, hchg z]
      have hK_nn : ∀ w : Fin d → ℝ, 0 ≤ ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ) :=
        fun w => Finset.prod_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr hρ_pos.le) (c3Kernel_nonneg _)
      have hK_int_meas : Integrable (fun w : Fin d → ℝ => ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ)) volume := by
        refine Integrable.fintype_prod (f := fun i u => ρ⁻¹ * c3Kernel (u / ρ)) fun i => ?_
        have hcont : Continuous (fun u : ℝ => ρ⁻¹ * c3Kernel (u / ρ)) :=
          continuous_const.mul ((continuous_c3Deriv 0).comp (by fun_prop))
        have hsupp : HasCompactSupport (fun u : ℝ => ρ⁻¹ * c3Kernel (u / ρ)) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ρ) (b := ρ)) fun u hu => ?_
          rw [Function.mem_support] at hu; by_contra hnot
          have hgt : 1 < |u / ρ| := by
            rw [abs_div, abs_of_pos hρ_pos, one_lt_div hρ_pos]
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          exact hu (by simp [c3Kernel_support hgt])
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hint_x : ∀ x : Fin d → ℝ, Integrable (fun w : Fin d → ℝ =>
          Gtilde (fun i => (1 - p.η) * x i + p.η * s₀ i - w i) * ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ)) volume := fun x => by
        let a : Fin d → ℝ := fun i => (1 - p.η) * x i + p.η * s₀ i
        have hmeas : AEStronglyMeasurable (fun w : Fin d → ℝ => Gtilde (a - w)) volume :=
          hGtilde_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume a)
        refine (hK_int_meas.const_mul M0).mono' (hmeas.mul hK_int_meas.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn w)]
        exact mul_le_mul_of_nonneg_right (hGtilde_abs _) (hK_nn w)
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add ((hint_x _).const_mul _) ((hint_x _).const_mul _)]
      refine MeasureTheory.integral_mono ((hint_x _).const_mul _ |>.add ((hint_x _).const_mul _)) (hint_x z) fun w => ?_
      by_cases hw : ∀ i, |w i| ≤ ρ
      · have htw_le : ∀ i, |w i + (1 - p.η) * t * wV i| ≤ 2 * ρ ∧ |w i - (1 - p.η) * t * wV i| ≤ 2 * ρ := by
          intro i
          have hwi := hw i
          have hwv : |wV i| ≤ vMax := by
            refine Fin.addCases (fun _ => by simp [wV, combineAB]; linarith) (fun j' => ?_) i
            simp only [wV, combineAB, Fin.addCases_right]
            have : |v j'| ≤ ∑ m : Fin (l - 1), |v m| :=
              Finset.single_le_sum (fun m _ => abs_nonneg (v m)) (Finset.mem_univ j')
            linarith
          have hprod : |(1 - p.η) * t * wV i| ≤ ρ / 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith [p.hη_le]), abs_of_pos ht.1]
            have ht_le : t ≤ ρ / (2 * vMax) := ht.2.le
            have h1 : (1 - p.η) * t ≤ t := by nlinarith [p.hη_pos, ht.1]
            calc (1 - p.η) * t * |wV i| ≤ t * vMax := mul_le_mul h1 hwv (abs_nonneg _) ht.1.le
              _ ≤ (ρ / (2 * vMax)) * vMax := mul_le_mul_of_nonneg_right ht_le hvMax_pos.le
              _ = ρ / 2 := by field_simp [hvMax_pos.ne']
          constructor
          · calc |w i + (1 - p.η) * t * wV i| ≤ |w i| + |(1 - p.η) * t * wV i| := abs_add_le _ _
              _ ≤ ρ + ρ / 2 := add_le_add hwi hprod
              _ ≤ 2 * ρ := by linarith
          · calc |w i - (1 - p.η) * t * wV i| ≤ |w i| + |(1 - p.η) * t * wV i| := abs_sub _ _
              _ ≤ ρ + ρ / 2 := add_le_add hwi hprod
              _ ≤ 2 * ρ := by linarith
        have hT_2rho : ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 2 * ρ) →
            (fun i => (1 - p.η) * z i + p.η * s₀ i - u i) ∈ affineSet k l := by
          intro u hu
          have hd_2rho : (d : ℝ) * (2 * ρ) ≤ p.η / (2 * ((d : ℝ) + 1)) := by
            dsimp only [ρ]
            have h1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
            calc (d : ℝ) * (2 * (p.η / (4 * ((d : ℝ) + 1) ^ 2)))
                ≤ ((d : ℝ) + 1) * (2 * (p.η / (4 * ((d : ℝ) + 1) ^ 2))) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = p.η / (2 * ((d : ℝ) + 1)) := by field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
          have hk_le : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ (k - 1) + (l - 1) + 1)
          have hl_le : (l : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : l ≤ (k - 1) + (l - 1) + 1)
          have h2ρ_k : 2 * ρ ≤ p.η / (k : ℝ) := by
            calc 2 * ρ ≤ (d : ℝ) * (2 * ρ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)
              _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
              _ ≤ p.η / (k : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hk) (by linarith)
          have h2ρ_l : 2 * ρ ≤ p.η / (l : ℝ) := by
            calc 2 * ρ ≤ (d : ℝ) * (2 * ρ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)
              _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
              _ ≤ p.η / (l : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hl) (by linarith)
          refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun j => ?_, ?_⟩⟩
          · dsimp only [splitA]
            have hs0i : s₀ (Fin.castAdd (l - 1) i) = 1 / (k : ℝ) := by simp [s₀, uniformAffine, combineAB]
            rw [hs0i]
            have hui := (abs_le.mp (hu (Fin.castAdd (l - 1) i))).2
            have hzi : 0 ≤ z (Fin.castAdd (l - 1) i) := hz.1.1 i
            have h1m : 0 < 1 - p.η := by linarith [p.hη_le]
            nlinarith [h2ρ_k, hui, hzi, h1m, show p.η * (1 / (k : ℝ)) = p.η / (k : ℝ) by ring]
          · dsimp only [splitA]
            have hsum_u : ∑ i : Fin (k - 1), (-u (Fin.castAdd (l - 1) i)) ≤ ((k - 1 : ℕ) : ℝ) * (2 * ρ) := by
              calc _ ≤ ∑ _i : Fin (k - 1), (2 * ρ) := Finset.sum_le_sum fun i _ => by
                    have := (abs_le.mp (hu (Fin.castAdd (l - 1) i))).1; linarith
                _ = ((k - 1 : ℕ) : ℝ) * (2 * ρ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hsum_s0 : ∑ i : Fin (k - 1), s₀ (Fin.castAdd (l - 1) i) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
              simp [s₀, uniformAffine, combineAB, div_eq_mul_inv]
            have hsplit : ∑ i : Fin (k - 1), ((1 - p.η) * z (Fin.castAdd (l - 1) i) +
                  p.η * s₀ (Fin.castAdd (l - 1) i) - u (Fin.castAdd (l - 1) i)) =
                (1 - p.η) * (∑ i : Fin (k - 1), z (Fin.castAdd (l - 1) i)) +
                p.η * (∑ i : Fin (k - 1), s₀ (Fin.castAdd (l - 1) i)) +
                ∑ i : Fin (k - 1), (-u (Fin.castAdd (l - 1) i)) := by
              simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsplit, hsum_s0]
            have hk_rem : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
              have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
              rw [hsub]; field_simp [hk_pos.ne']; ring
            have hkm1 : ((k - 1 : ℕ) : ℝ) * (2 * ρ) ≤ p.η / (k : ℝ) := by
              have h1 : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_right (k - 1) (l - 1)
              calc _ ≤ (d : ℝ) * (2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
                _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
                _ ≤ p.η / (k : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hk) (by linarith)
            have hsum_z : ∑ i : Fin (k - 1), z (Fin.castAdd (l - 1) i) ≤ 1 := hz.1.2; have : 0 < 1 - p.η := by linarith [p.hη_le]
            nlinarith [show p.η * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) + p.η / (k : ℝ) = p.η by
              have : p.η * (1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ)) = p.η / (k : ℝ) := by rw [hk_rem]; ring
              linarith]
          · dsimp only [splitB]
            have hs0j : s₀ (Fin.natAdd (k - 1) j) = 1 / (l : ℝ) := by simp [s₀, uniformAffine, combineAB]
            rw [hs0j]
            have huj := (abs_le.mp (hu (Fin.natAdd (k - 1) j))).2
            have hzj : 0 ≤ z (Fin.natAdd (k - 1) j) := hz.2.1 j
            have h1m : 0 < 1 - p.η := by linarith [p.hη_le]
            nlinarith [h2ρ_l, huj, hzj, h1m, show p.η * (1 / (l : ℝ)) = p.η / (l : ℝ) by ring]
          · dsimp only [splitB]
            have hsum_u : ∑ j : Fin (l - 1), (-u (Fin.natAdd (k - 1) j)) ≤ ((l - 1 : ℕ) : ℝ) * (2 * ρ) := by
              calc _ ≤ ∑ _j : Fin (l - 1), (2 * ρ) := Finset.sum_le_sum fun j _ => by
                    have := (abs_le.mp (hu (Fin.natAdd (k - 1) j))).1; linarith
                _ = ((l - 1 : ℕ) : ℝ) * (2 * ρ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hsum_s0 : ∑ j : Fin (l - 1), s₀ (Fin.natAdd (k - 1) j) = ((l - 1 : ℕ) : ℝ) / (l : ℝ) := by
              simp [s₀, uniformAffine, combineAB, div_eq_mul_inv]
            have hsplit : ∑ j : Fin (l - 1), ((1 - p.η) * z (Fin.natAdd (k - 1) j) +
                  p.η * s₀ (Fin.natAdd (k - 1) j) - u (Fin.natAdd (k - 1) j)) =
                (1 - p.η) * (∑ j : Fin (l - 1), z (Fin.natAdd (k - 1) j)) +
                p.η * (∑ j : Fin (l - 1), s₀ (Fin.natAdd (k - 1) j)) +
                ∑ j : Fin (l - 1), (-u (Fin.natAdd (k - 1) j)) := by
              simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsplit, hsum_s0]
            have hl_rem : 1 - ((l - 1 : ℕ) : ℝ) / (l : ℝ) = 1 / (l : ℝ) := by
              have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
              have hsub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl]; norm_num
              rw [hsub]; field_simp [hl_pos.ne']; ring
            have hlm1 : ((l - 1 : ℕ) : ℝ) * (2 * ρ) ≤ p.η / (l : ℝ) := by
              have h1 : ((l - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_left (l - 1) (k - 1)
              calc _ ≤ (d : ℝ) * (2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
                _ ≤ p.η / (2 * ((d : ℝ) + 1)) := hd_2rho
                _ ≤ p.η / (l : ℝ) := div_le_div_of_nonneg_left p.hη_pos.le (Nat.cast_pos.mpr hl) (by linarith)
            have hsum_z : ∑ j : Fin (l - 1), z (Fin.natAdd (k - 1) j) ≤ 1 := hz.2.2; have : 0 < 1 - p.η := by linarith [p.hη_le]
            nlinarith [show p.η * (((l - 1 : ℕ) : ℝ) / (l : ℝ)) + p.η / (l : ℝ) = p.η by
              have : p.η * (1 - ((l - 1 : ℕ) : ℝ) / (l : ℝ)) = p.η / (l : ℝ) := by rw [hl_rem]; ring
              linarith]
        let zM : Fin d → ℝ := fun i => (1 - p.η) * (z i + (-t) * wV i) + p.η * s₀ i - w i
        let zP : Fin d → ℝ := fun i => (1 - p.η) * (z i + t * wV i) + p.η * s₀ i - w i
        let z0 : Fin d → ℝ := fun i => (1 - p.η) * z i + p.η * s₀ i - w i
        have hzM : zM ∈ affineSet k l := by
          have : zM = fun i => (1 - p.η) * z i + p.η * s₀ i - (w i + (1 - p.η) * t * wV i) := by funext i; dsimp [zM]; ring
          rw [this]; exact hT_2rho _ (fun i => (htw_le i).1)
        have hzP : zP ∈ affineSet k l := by
          have : zP = fun i => (1 - p.η) * z i + p.η * s₀ i - (w i - (1 - p.η) * t * wV i) := by funext i; dsimp [zP]; ring
          rw [this]; exact hT_2rho _ (fun i => (htw_le i).2)
        have hz0 : z0 ∈ affineSet k l := hT_shift_mem z hz w hw
        have hA_eq1 : splitA zM = splitA z0 := by funext i; simp [splitA, zM, z0, wV, combineAB]
        have hA_eq2 : splitA zP = splitA z0 := by funext i; simp [splitA, zP, z0, wV, combineAB]
        have hG_concB : (1 / 2 : ℝ) * Gtilde zM + (1 / 2 : ℝ) * Gtilde zP ≤ Gtilde z0 := by
          simp only [Gtilde, hzM, hzP, hz0, dite_true]
          have ha1 : probDistOfAffine hk (splitA zM) hzM.1 = probDistOfAffine hk (splitA z0) hz0.1 := by
            apply probDist_ext'; intro i; simp [probDistOfAffine, hA_eq1]
          have ha2 : probDistOfAffine hk (splitA zP) hzP.1 = probDistOfAffine hk (splitA z0) hz0.1 := by
            apply probDist_ext'; intro i; simp [probDistOfAffine, hA_eq2]
          rw [ha1, ha2]
          have hsc := (sconc_isSepConcave hM_ub).2
          let v2 : ProbDist (Fin 2) :=
            { pmf := fun _ => 1 / 2, nonneg := fun _ => by norm_num, sum_one := by simp }
          let ch : Fin 2 → ProbDist (Fin l) := ![probDistOfAffine hl (splitB zM) hzM.2, probDistOfAffine hl (splitB zP) hzP.2]
          have hbary : ∀ y : Fin l, ∑ j : Fin 2, v2.pmf j * (ch j).pmf y = (probDistOfAffine hl (splitB z0) hz0.2).pmf y := by
            intro y; rw [Fin.sum_univ_two]
            simp only [v2, ch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, probDistOfAffine]
            split_ifs with hy
            · simp only [splitB, zM, zP, z0]; ring
            · simp only [splitB, zM, zP, z0]
              have hsum : (1 / 2 : ℝ) * ∑ j : Fin (l - 1), ((1 - p.η) * (z (Fin.natAdd (k - 1) j) + (-t) * wV (Fin.natAdd (k - 1) j)) +
                    p.η * s₀ (Fin.natAdd (k - 1) j) - w (Fin.natAdd (k - 1) j)) +
                  (1 / 2 : ℝ) * ∑ j : Fin (l - 1), ((1 - p.η) * (z (Fin.natAdd (k - 1) j) + t * wV (Fin.natAdd (k - 1) j)) +
                    p.η * s₀ (Fin.natAdd (k - 1) j) - w (Fin.natAdd (k - 1) j)) =
                  ∑ j : Fin (l - 1), ((1 - p.η) * z (Fin.natAdd (k - 1) j) + p.η * s₀ (Fin.natAdd (k - 1) j) - w (Fin.natAdd (k - 1) j)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              linarith
          have hstep := hsc (probDistOfAffine hk (splitA z0) hz0.1) (probDistOfAffine hl (splitB z0) hz0.2) 1 v2 ch hbary
          simpa [Fin.sum_univ_two, v2, ch] using hstep
        have hK := hK_nn w
        have : (1 / 2 : ℝ) * (Gtilde zM * ∏ i, ρ⁻¹ * c3Kernel (w i / ρ)) +
            (1 / 2 : ℝ) * (Gtilde zP * ∏ i, ρ⁻¹ * c3Kernel (w i / ρ)) =
            ((1 / 2 : ℝ) * Gtilde zM + (1 / 2 : ℝ) * Gtilde zP) * ∏ i, ρ⁻¹ * c3Kernel (w i / ρ) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hG_concB hK
      · push_neg at hw
        obtain ⟨i₀, hi₀⟩ := hw
        have hgt : 1 < |w i₀ / ρ| := by rw [abs_div, abs_of_pos hρ_pos, one_lt_div hρ_pos]; exact hi₀
        have hzero : ∏ i : Fin d, ρ⁻¹ * c3Kernel (w i / ρ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [c3Kernel_support hgt])
        simp [hzero]
    -- Differentiate along `wV` (block B)
    have hderiv_line : ∀ (α : Fin d → ℕ) (hα : ∑ i : Fin d, α i ≤ 1) (t : ℝ),
        HasDerivAt (fun τ => c3MollifyDeriv Gtilde s₀ p.η ρ α (fun i => z i + τ * wV i))
          (∑ r : Fin (l - 1), v r * c3MollifyDeriv Gtilde s₀ p.η ρ
            (Function.update α (Fin.natAdd (k - 1) r) (α (Fin.natAdd (k - 1) r) + 1))
            (fun i => z i + t * wV i)) t := fun α hα t => by
      have hd := hasDerivAt_c3MollifyDeriv_line hGtilde_meas hGtilde_abs p.hM0_pos.le s₀
        p.hη_pos (by linarith [p.hη_le]) hρ_pos hρ_le1 α hα z wV t
      refine hd.congr_deriv ?_
      rw [Fin.sum_univ_add]
      have hzero : ∀ i : Fin (k - 1), wV (Fin.castAdd (l - 1) i) = 0 := fun i => by simp [wV, combineAB]
      simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun r _ => by simp [wV, combineAB]
    let φ : ℝ → ℝ := fun t => g (fun i => z i + t * wV i)
    let φ' : ℝ → ℝ := fun t => ∑ r : Fin (l - 1), v r * hg_c3.d1 (Fin.natAdd (k - 1) r) (fun i => z i + t * wV i)
    let φ'' : ℝ → ℝ := fun t => quadFormB (fun r s => hg_c3.d2 r s (fun i => z i + t * wV i)) v
    have h1 : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt φ (φ' t) t := fun t _ => by
      have h0 := hderiv_line 0 (by simp) t
      have hfun : φ = fun τ => c3MollifyDeriv Gtilde s₀ p.η ρ 0 (fun i => z i + τ * wV i) := by
        funext τ; simp [φ, g, c3Mollify, c3MollifyDeriv, c3Deriv]
      rw [hfun]
      exact h0.congr_deriv (by simp [φ', hg_d1])
    have h2 : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt φ' (φ'' t) t := fun t _ => by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (hderiv_line (Function.update 0 (Fin.natAdd (k - 1) r) 1)
          (by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.natAdd (k - 1) r))]
              have he : ∑ i ∈ Finset.univ.erase (Fin.natAdd (k - 1) r),
                  Function.update (0 : Fin d → ℕ) (Fin.natAdd (k - 1) r) 1 i = 0 :=
                Finset.sum_eq_zero fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
              simp [he]) t).const_mul (v r)
      have hφ'_eq : φ' = fun y => ∑ r : Fin (l - 1),
          v r * c3MollifyDeriv Gtilde s₀ p.η ρ (Function.update 0 (Fin.natAdd (k - 1) r) 1) (fun i => z i + y * wV i) := by
        funext y; simp [φ', hg_d1]
      rw [hφ'_eq]
      refine hsum.congr_deriv ?_
      dsimp only [φ'', quadFormB]
      simp_rw [hg_d2]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    have h0_le := secondDeriv_nonpos_of_concave_nbhd hδ_pos h1 h2 (fun t ht => by simpa [φ] using hconc_nbhd t ht)
    simpa [φ''] using h0_le
  -- Construct the Bernstein coefficients `c_*` of `P_*(x) = (B_n g)(x) - α ∑ x_i² + ε / 2`!
  let cStar : (Fin d → Fin (p.n + 1)) → ℝ := fun j =>
    g (fun i => ((j i).1 : ℝ) / (p.n : ℝ)) -
    α * (∑ i : Fin d, ((j i).1 : ℝ) * (((j i).1 : ℝ) - 1) / ((p.n : ℝ) * ((p.n : ℝ) - 1))) +
    ε / 2
  have hPstar_eq : ∀ x : Fin d → ℝ,
      bernPoly p.n cStar x = tensorBernstein p.n g x - α * (∑ i : Fin d, (x i) ^ 2) + ε / 2 := by
    intro x
    unfold bernPoly tensorBernsteinPoly
    have hsplit : ∀ j : Fin d → Fin (p.n + 1),
        cStar j * ∏ i : Fin d, bernBasis p.n (j i).1 (x i) =
        g (fun i => ((j i).1 : ℝ) / (p.n : ℝ)) * (∏ i, bernBasis p.n (j i).1 (x i)) -
        α * ∑ r : Fin d, (((j r).1 : ℝ) * (((j r).1 : ℝ) - 1) / ((p.n : ℝ) * ((p.n : ℝ) - 1))) *
          (∏ i, bernBasis p.n (j i).1 (x i)) +
        (ε / 2) * (∏ i, bernBasis p.n (j i).1 (x i)) := fun j => by
      dsimp only [cStar]; rw [add_mul, sub_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_tensorBernsteinPoly_weights, mul_one]
    congr 2
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (coord_sq_eq_bernPoly p.hn2 r x).symm
  -- Hessian of `P_*`: `H P_*(x)_{r, s} = ∂_r ∂_s (B_n g)(x) - 2 α δ_{r, s}`
  have hPstar_hess : ∀ x (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (r s : Fin d),
      |bernHess p.n p.hn2 cStar r s x - (hg_c3.d2 r s x - if r = s then 2 * α else 0)| ≤ α / (2 * (d : ℝ)) := by
    intro x hx r s
    obtain ⟨d1B, d2B, hd1B, hd2B, _, hlem2⟩ := (lemma2_tensor_bernstein_error g hg_c3 p.hn2 hx).2.2 r s
    have hn1 : 1 ≤ p.n := by have := p.hn2; omega
    have hgrad_eq : ∀ y : Fin d → ℝ, bernGrad p.n hn1 cStar r y = d1B y - 2 * α * y r := by
      intro y
      have hA := hasDerivAt_bernPoly hn1 cStar r y
      have hB : HasDerivAt (fun t => tensorBernstein p.n g (Function.update y r t) -
          α * (∑ i : Fin d, (Function.update y r t i) ^ 2) + ε / 2) (d1B y - 2 * α * y r) (y r) := by
        have hsum_sq : HasDerivAt (fun t => ∑ i : Fin d, (Function.update y r t i) ^ 2) (2 * y r) (y r) := by
          have hpt : ∀ t, ∑ i : Fin d, (Function.update y r t i) ^ 2 =
              t ^ 2 + ∑ i ∈ Finset.univ.erase r, (y i) ^ 2 := fun t => by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
            simp only [Function.update_self]
            congr 1; refine Finset.sum_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
          simp_rw [hpt]
          exact ((hasDerivAt_pow 2 (y r)).add (hasDerivAt_const (y r) _)).congr_deriv (by ring)
        have hsub := (hd1B y).sub (hsum_sq.const_mul α)
        exact (hsub.add (hasDerivAt_const (y r) (ε / 2))).congr_deriv (by ring)
      have hfun : (fun t => bernPoly p.n cStar (Function.update y r t)) =
          fun t => tensorBernstein p.n g (Function.update y r t) -
            α * (∑ i : Fin d, (Function.update y r t i) ^ 2) + ε / 2 :=
        funext fun t => hPstar_eq _
      rw [hfun] at hA
      exact hA.unique hB
    have hhess_eq : bernHess p.n p.hn2 cStar r s x = d2B - (if r = s then 2 * α else 0) := by
      have hA := hasDerivAt_bernGrad p.hn2 cStar r s x
      have hfun : (fun t => bernGrad p.n hn1 cStar r (Function.update x s t)) =
          fun t => d1B (Function.update x s t) - 2 * α * Function.update x s t r :=
        funext fun t => hgrad_eq _
      rw [hfun] at hA
      have hlin : HasDerivAt (fun t => 2 * α * Function.update x s t r) (if r = s then 2 * α else 0) (x s) := by
        by_cases hrs : r = s
        · subst hrs; simp only [ite_true, Function.update_self]
          exact ((hasDerivAt_id (x r)).const_mul (2 * α)).congr_deriv (by ring)
        · simp only [hrs, ite_false, Function.update, dite_false]
          exact hasDerivAt_const (x s) _
      exact hA.unique (hd2B.sub hlin)
    rw [hhess_eq]
    have hsub : d2B - (if r = s then 2 * α else 0) - (hg_c3.d2 r s x - if r = s then 2 * α else 0) =
        d2B - hg_c3.d2 r s x := by ring
    rw [hsub]
    exact hlem2.trans (p.hn_bern.trans (min_le_right _ _))
  -- Verify `BernsteinLPFeasible p Fbar cStar`!
  have hcStar_feas : BernsteinLPFeasible p Fbar cStar := by
    have hαd : α * (d : ℝ) < ε / 16 := by
      dsimp only [α]
      have h1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hdiv : (d : ℝ) / ((d : ℝ) + 1) < 1 := (div_lt_one hd1_pos).mpr h1
      calc ε / (16 * ((d : ℝ) + 1)) * (d : ℝ) = (ε / 16) * ((d : ℝ) / ((d : ℝ) + 1)) := by
            field_simp [hd1_pos.ne']
        _ < (ε / 16) * 1 := mul_lt_mul_of_pos_left hdiv (by positivity)
        _ = ε / 16 := mul_one _
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Coefficient bounds `|cStar j| ≤ U = M0 + 1`
      intro j
      dsimp only [cStar]
      have hg01 := hg_bounds (fun i => ((j i).1 : ℝ) / (p.n : ℝ))
      have hsq_nn : 0 ≤ ∑ i : Fin d, ((j i).1 : ℝ) * (((j i).1 : ℝ) - 1) / ((p.n : ℝ) * ((p.n : ℝ) - 1)) := by
        refine Finset.sum_nonneg fun i _ => div_nonneg ?_ ?_
        · by_cases hj0 : (j i).1 = 0
          · simp [hj0]
          · have h1 : (1 : ℝ) ≤ ((j i).1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
            nlinarith
        · have hn2' : (2 : ℝ) ≤ p.n := by exact_mod_cast p.hn2
          nlinarith
      have hsq_le : ∑ i : Fin d, ((j i).1 : ℝ) * (((j i).1 : ℝ) - 1) / ((p.n : ℝ) * ((p.n : ℝ) - 1)) ≤ (d : ℝ) := by
        calc _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hn2' : (2 : ℝ) ≤ p.n := by exact_mod_cast p.hn2
              have hji : ((j i).1 : ℝ) ≤ (p.n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (j i).2
              rw [div_le_one (by nlinarith)]
              nlinarith [Nat.cast_nonneg (α := ℝ) (j i).1]
          _ = (d : ℝ) := by simp
      rw [abs_le]; constructor <;> nlinarith [p.hε1, p.hM0_pos]
    · -- Value constraints `P_*(z) ≥ Fbar z + ε / 8`
      intro z hz
      rw [hPstar_eq z]
      have hz_mem := simplexGrid_subset hz
      have hlem2 := (lemma2_tensor_bernstein_error g hg_c3 p.hn2 (affineSet_subset_unitCube hz_mem)).2.1
      have hbern : |tensorBernstein p.n g z - g z| ≤ ε / 16 := hlem2.trans (p.hn_bern.trans (min_le_left _ _))
      have hg_ap := hg_approx z hz_mem
      have hsq_le : ∑ i : Fin d, (z i) ^ 2 ≤ (d : ℝ) := by
        calc ∑ i : Fin d, (z i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have hz01 := affineSet_subset_unitCube hz_mem i
              nlinarith [hz01.1, hz01.2]
          _ = (d : ℝ) := by simp
      have hG_ge_F : F (probDistOfAffine hk (splitA z) hz_mem.1) (probDistOfAffine hl (splitB z) hz_mem.2) ≤ Gtilde z := by
        simp only [Gtilde, hz_mem, dite_true]; exact le_sconc hM_ub _ _
      have hFbar_ub := (hFbar z hz).2
      nlinarith [(abs_le.mp hbern).1, (abs_le.mp hg_ap).1, hα_pos]
    · -- Block-A Hessian constraints `vᵀ H_{AA} P_*(z) v ≤ -α`
      intro z hz v hv
      have hz_mem := simplexGrid_subset hz
      have hv2_ge1 : 1 ≤ ∑ i : Fin (k - 1), (v i) ^ 2 := dirGrid_sq_sum_ge_one p.hJ1 hv
      have hdiff_quad : quadFormA (fun r s => bernHess p.n p.hn2 cStar r s z) v -
          quadFormA (fun r s => hg_c3.d2 r s z) v + 2 * α * ∑ i : Fin (k - 1), (v i) ^ 2 ≤
          (α / 2) * ∑ i : Fin (k - 1), (v i) ^ 2 := by
        have hdiag : 2 * α * ∑ i : Fin (k - 1), (v i) ^ 2 =
            ∑ r : Fin (k - 1), ∑ s : Fin (k - 1), v r * v s * (if Fin.castAdd (l - 1) r = Fin.castAdd (l - 1) s then 2 * α else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · simp; ring
          · intro s _ hs
            have hne : Fin.castAdd (l - 1) r ≠ Fin.castAdd (l - 1) s := fun h => hs (Fin.castAdd_injective _ _ h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ r) h
        have hcomb : quadFormA (fun r s => bernHess p.n p.hn2 cStar r s z) v -
            quadFormA (fun r s => hg_c3.d2 r s z) v + 2 * α * ∑ i : Fin (k - 1), (v i) ^ 2 =
            ∑ r : Fin (k - 1), ∑ s : Fin (k - 1), v r * v s *
              (bernHess p.n p.hn2 cStar (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s) z -
                (hg_c3.d2 (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s) z -
                  if Fin.castAdd (l - 1) r = Fin.castAdd (l - 1) s then 2 * α else 0)) := by
          rw [hdiag]; unfold quadFormA
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        rw [hcomb]
        have hcs : (∑ r : Fin (k - 1), |v r|) ^ 2 ≤ ((k - 1 : ℕ) : ℝ) * ∑ r : Fin (k - 1), (v r) ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun _ : Fin (k - 1) => (1 : ℝ)) (g := fun r => |v r|)
          simpa [sq_abs] using this
        have hkd : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_right (k - 1) (l - 1)
        calc ∑ r, ∑ s, v r * v s * _
            ≤ ∑ r : Fin (k - 1), ∑ s : Fin (k - 1), |v r| * |v s| * (α / (2 * (d : ℝ))) := by
              refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
              have hle := hPstar_hess z (affineSet_subset_unitCube hz_mem) (Fin.castAdd (l - 1) r) (Fin.castAdd (l - 1) s)
              calc v r * v s * _ ≤ |v r * v s * _| := le_abs_self _
                _ = |v r| * |v s| * |_| := by rw [abs_mul, abs_mul]
                _ ≤ |v r| * |v s| * (α / (2 * (d : ℝ))) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (α / (2 * (d : ℝ))) * (∑ r : Fin (k - 1), |v r|) ^ 2 := by
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
          _ ≤ (α / (2 * (d : ℝ))) * ((d : ℝ) * ∑ r : Fin (k - 1), (v r) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hkd (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
          _ = (α / 2) * ∑ r : Fin (k - 1), (v r) ^ 2 := by field_simp [hd_pos.ne']
      have hgA := hg_hessA z hz_mem v
      nlinarith
    · -- Block-B Hessian constraints `vᵀ H_{BB} P_*(z) v ≤ -α`
      intro z hz v hv
      have hz_mem := simplexGrid_subset hz
      have hv2_ge1 : 1 ≤ ∑ j : Fin (l - 1), (v j) ^ 2 := dirGrid_sq_sum_ge_one p.hJ1 hv
      have hdiff_quad : quadFormB (fun r s => bernHess p.n p.hn2 cStar r s z) v -
          quadFormB (fun r s => hg_c3.d2 r s z) v + 2 * α * ∑ j : Fin (l - 1), (v j) ^ 2 ≤
          (α / 2) * ∑ j : Fin (l - 1), (v j) ^ 2 := by
        have hdiag : 2 * α * ∑ j : Fin (l - 1), (v j) ^ 2 =
            ∑ r : Fin (l - 1), ∑ s : Fin (l - 1), v r * v s * (if Fin.natAdd (k - 1) r = Fin.natAdd (k - 1) s then 2 * α else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · simp; ring
          · intro s _ hs
            have hne : Fin.natAdd (k - 1) r ≠ Fin.natAdd (k - 1) s := fun h => hs (Fin.natAdd_injective _ _ h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ r) h
        have hcomb : quadFormB (fun r s => bernHess p.n p.hn2 cStar r s z) v -
            quadFormB (fun r s => hg_c3.d2 r s z) v + 2 * α * ∑ j : Fin (l - 1), (v j) ^ 2 =
            ∑ r : Fin (l - 1), ∑ s : Fin (l - 1), v r * v s *
              (bernHess p.n p.hn2 cStar (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s) z -
                (hg_c3.d2 (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s) z -
                  if Fin.natAdd (k - 1) r = Fin.natAdd (k - 1) s then 2 * α else 0)) := by
          rw [hdiag]; unfold quadFormB
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        rw [hcomb]
        have hcs : (∑ r : Fin (l - 1), |v r|) ^ 2 ≤ ((l - 1 : ℕ) : ℝ) * ∑ r : Fin (l - 1), (v r) ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun _ : Fin (l - 1) => (1 : ℝ)) (g := fun r => |v r|)
          simpa [sq_abs] using this
        have hld : ((l - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_add_left (l - 1) (k - 1)
        calc ∑ r, ∑ s, v r * v s * _
            ≤ ∑ r : Fin (l - 1), ∑ s : Fin (l - 1), |v r| * |v s| * (α / (2 * (d : ℝ))) := by
              refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
              have hle := hPstar_hess z (affineSet_subset_unitCube hz_mem) (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) s)
              calc v r * v s * _ ≤ |v r * v s * _| := le_abs_self _
                _ = |v r| * |v s| * |_| := by rw [abs_mul, abs_mul]
                _ ≤ |v r| * |v s| * (α / (2 * (d : ℝ))) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (α / (2 * (d : ℝ))) * (∑ r : Fin (l - 1), |v r|) ^ 2 := by
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
          _ ≤ (α / (2 * (d : ℝ))) * ((d : ℝ) * ∑ r : Fin (l - 1), (v r) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hld (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
          _ = (α / 2) * ∑ r : Fin (l - 1), (v r) ^ 2 := by field_simp [hd_pos.ne']
      have hgB := hg_hessB z hz_mem v
      nlinarith
  -- Upper bound `P_*(s₀) ≤ G(s₀) + (5/8) ε`
  have hPstar_ub : bernPoly p.n cStar s₀ ≤ G ProbDist.uniform ProbDist.uniform + (5 / 8 : ℝ) * ε := by
    rw [hPstar_eq s₀]
    have hs0_mem := uniformAffine_mem hk hl
    have hlem2 := (lemma2_tensor_bernstein_error g hg_c3 p.hn2 (affineSet_subset_unitCube hs0_mem)).2.1
    have hbern : |tensorBernstein p.n g s₀ - g s₀| ≤ ε / 16 := hlem2.trans (p.hn_bern.trans (min_le_left _ _))
    have hg_ap := hg_approx s₀ hs0_mem
    have hGtilde_s0 : Gtilde s₀ = G ProbDist.uniform ProbDist.uniform := by
      dsimp only [Gtilde]
      rw [dif_pos hs0_mem]
      congr 1
      · simp only [s₀, uniformAffine, splitA_combineAB]; exact probDistOfAffine_uniformA hk
      · simp only [s₀, uniformAffine, splitB_combineAB]; exact probDistOfAffine_uniformA hl
    rw [hGtilde_s0] at hg_ap
    have hsq_nn : 0 ≤ ∑ i : Fin d, (s₀ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [(abs_le.mp hbern).2, (abs_le.mp hg_ap).2, hα_pos]
  -- Conclude `G(s₀) ≤ L_LP ≤ G(s₀) + (5/8) ε < G(s₀) + ε` and Khachiyan polynomial bound!
  have hLB : G ProbDist.uniform ProbDist.uniform ≤ bernsteinLPVal p Fbar := by
    unfold bernsteinLPVal
    refine le_csInf ⟨bernPoly p.n cStar s₀, cStar, hcStar_feas, rfl⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    exact hSound c hc
  have hUB : bernsteinLPVal p Fbar ≤ G ProbDist.uniform ProbDist.uniform + (5 / 8 : ℝ) * ε := by
    unfold bernsteinLPVal
    have hle : sInf { val : ℝ | ∃ c, BernsteinLPFeasible p Fbar c ∧ val = bernPoly p.n c s₀ } ≤ bernPoly p.n cStar s₀ :=
      csInf_le ⟨G ProbDist.uniform ProbDist.uniform, by rintro _ ⟨c, hc, rfl⟩; exact hSound c hc⟩
        ⟨cStar, hcStar_feas, rfl⟩
    exact hle.trans hPstar_ub
  refine ⟨⟨cStar, hcStar_feas⟩, hLB, hUB, by linarith, khachiyan.poly_bound _ _ _⟩

/-! ### Part 7: Theorem 5 (Algorithmic Computability and Fixed-Alphabet Polynomial-Time Approximation) -/

/-- Scale-invariant dual product grid `G = G₁ × G₂` on `R = [0, M₀ / D'₁] × [0, M₀ / D'₂]`
with axis-`i` step `Δ_i` satisfying `(Dmax_i + D'_i) Δ_i ≤ γ / 16`. -/
noncomputable def dualGrid1D (M0 D' Dmax γ : ℝ) : Finset ℝ :=
  let m : ℕ := max 1 (Nat.ceil ((M0 / D') * (16 * (Dmax + D') / γ)))
  (Finset.range (m + 1)).image (fun i : ℕ => ((i : ℝ) / (m : ℝ)) * (M0 / D'))

lemma dualGrid1D_nonneg {M0 D' Dmax γ : ℝ} (hM0 : 0 ≤ M0) (hD' : 0 < D')
    {x : ℝ} (hx : x ∈ dualGrid1D M0 D' Dmax γ) : 0 ≤ x := by
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  positivity

lemma dualGrid1D_le {M0 D' Dmax γ : ℝ} (hM0 : 0 ≤ M0) (hD' : 0 < D')
    {x : ℝ} (hx : x ∈ dualGrid1D M0 D' Dmax γ) : x ≤ M0 / D' := by
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  set m : ℕ := max 1 (Nat.ceil ((M0 / D') * (16 * (Dmax + D') / γ)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_max_left 1 _)
  have hi_le : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h1 : (i : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hi_le
  exact mul_le_of_le_one_left (by positivity) h1

lemma dualGrid1D_cover {M0 D' Dmax γ : ℝ} (hM0 : 0 ≤ M0) (hD' : 0 < D') (hDmax : 0 ≤ Dmax) (hγ : 0 < γ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ M0 / D') :
    ∃ g ∈ dualGrid1D M0 D' Dmax γ, (Dmax + D') * |x - g| ≤ γ / 16 := by
  set m : ℕ := max 1 (Nat.ceil ((M0 / D') * (16 * (Dmax + D') / γ)))
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  by_cases hM0z : M0 = 0
  · refine ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩, ?_⟩
    have hx_eq : x = 0 := le_antisymm (by simpa [hM0z] using hx1) hx0
    rw [hx_eq, sub_self, abs_zero, mul_zero]; positivity
  · have hM0_pos : 0 < M0 := lt_of_le_of_ne hM0 (Ne.symm hM0z)
    let idx : ℕ := min m (Nat.floor (x / (M0 / D') * (m : ℝ)))
    have hidx_mem : idx ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    let g : ℝ := ((idx : ℝ) / (m : ℝ)) * (M0 / D')
    refine ⟨g, Finset.mem_image.mpr ⟨idx, hidx_mem, rfl⟩, ?_⟩
    have hstep : |x - g| ≤ (M0 / D') / (m : ℝ) := by
      have hMD_pos : 0 < M0 / D' := div_pos hM0_pos hD'
      have hq_nn : 0 ≤ x / (M0 / D') * (m : ℝ) := by positivity
      have hq_le : x / (M0 / D') * (m : ℝ) ≤ (m : ℝ) := by
        have h1 : x / (M0 / D') ≤ 1 := (div_le_one hMD_pos).mpr hx1
        nlinarith
      have hfl_le : Nat.floor (x / (M0 / D') * (m : ℝ)) ≤ m := Nat.floor_le_of_le hq_le
      have hidx_eq : idx = Nat.floor (x / (M0 / D') * (m : ℝ)) := min_eq_right hfl_le
      have h1 : (idx : ℝ) ≤ x / (M0 / D') * (m : ℝ) := by rw [hidx_eq]; exact Nat.floor_le hq_nn
      have h2 : x / (M0 / D') * (m : ℝ) < (idx : ℝ) + 1 := by rw [hidx_eq]; exact Nat.lt_floor_add_one _
      have hg_le : g ≤ x := by
        dsimp only [g]
        have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr h1) hMD_pos.le
        rwa [div_mul_cancel₀ _ hMD_pos.ne'] at this
      rw [abs_of_nonneg (sub_nonneg.mpr hg_le)]
      dsimp only [g]
      have hsub : x - ((idx : ℝ) / (m : ℝ)) * (M0 / D') =
          (x / (M0 / D') * (m : ℝ) - (idx : ℝ)) * ((M0 / D') / (m : ℝ)) := by
        field_simp [hMD_pos.ne', hm_pos.ne']
      rw [hsub]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have hm_ge : (M0 / D') * (16 * (Dmax + D') / γ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    calc (Dmax + D') * |x - g|
        ≤ (Dmax + D') * ((M0 / D') / (m : ℝ)) := mul_le_mul_of_nonneg_left hstep (by linarith)
      _ ≤ γ / 16 := by
          rw [mul_div_assoc', div_le_iff₀ hm_pos]
          have h1 : (M0 / D') * (16 * (Dmax + D')) / γ ≤ (m : ℝ) := by
            have hEq : (M0 / D') * (16 * (Dmax + D')) / γ = (M0 / D') * (16 * (Dmax + D') / γ) := by ring
            linarith
          have h2 : (M0 / D') * (16 * (Dmax + D')) ≤ (m : ℝ) * γ := (div_le_iff₀ hγ).mp h1
          linarith

/-- **Theorem 5 (Algorithmic Computability and Fixed-Alphabet Polynomial-Time Approximation)**:
For every finite-alphabet instance `(P, d₁, d₂, D)` (`k, l ≥ 1`, bounded nonnegative zero-diagonal
distortions `d₁, d₂`, arbitrary zero probabilities and off-diagonal zero distortions, `D₁, D₂ ≥ 0`)
and every tolerance `γ ∈ (0, 1]`, given certified rational enclosures for `C_P` (to `γ/8`) and
`F_λ` on the Bernstein LP grids (to `γ / (128 K)`):
1. There is an explicit finite-grid Bernstein-LP estimator `R̂` satisfying
   `|R̂ - R_{sum}^*(P, d₁, d₂, D)| ≤ γ` (and `|R̂ - kaspi.opRSumStar P d₁ d₂ D| ≤ γ` via `KaspiFixedRoundInput`).
2. **Case (a)** (`D₁, D₂ > 0`): the dual grid size `|G₁ × G₂|` and per-point Bernstein LP size
   depend ONLY on `(k, l, 1/γ, Dmax / Dmin)` (completely independent of `1 / p_min`), and the total
   Khachiyan runtime is polynomial in `1/γ`, `Dmax / Dmin`, and `maxBitLen` for fixed `(k, l)`.
3. **Case (b)** (`J = {j : D_j = 0} ≠ ∅`, with `dminPos > 0` on active zero-distortion faces):
   via Proposition 2, replacing `D_j = 0` by an explicit `t > 0` with `Ψ(|J| t) ≤ γ / 4` reduces
   to Case (a) on `D' > 0`, with `Dmax / t` polynomial in `(K, 1/γ, 1/p_min, Dmax/dminPos, Dmax/D_+)`
   and total Khachiyan runtime polynomial in those parameters and `maxBitLen` for fixed `(k, l)`. -/
theorem theorem5_computability_and_polytime {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (P : ProbDist (Fin k × Fin l)) (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    {Dmax : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    (D : ℝ × ℝ) (hD1 : 0 ≤ D.1) (hD2 : 0 ≤ D.2)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (kaspi : KaspiFixedRoundInput) (khachiyan : KhachiyanLPInput) (maxBitLen : ℕ)
    -- Certified `C_P` approximation to `γ / 8`
    (CP_hat : ℝ) (hCP_hat : |CP_hat - cutSetConstant P| ≤ γ / 8)
    -- Positive-threshold / zero-face parameters (`pmin, dminPos` only used in Case (b))
    {pmin dminPos : ℝ} (hpmin : 0 < pmin) (hdmin : 0 < dminPos)
    (hPmin : ∀ x y, 0 < P.pmf (x, y) → pmin ≤ P.pmf (x, y))
    (hd₁min : ∀ x x', D.1 = 0 → 0 < d₁ x x' → dminPos ≤ d₁ x x')
    (hd₂min : ∀ y y', D.2 = 0 → 0 < d₂ y y' → dminPos ≤ d₂ y y') :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    -- (1) Uniform approximation for every instance (including `k = l = 1`, Case (a), and Case (b))
    (∃ Rhat : ℝ,
      |Rhat - rSumStar P d₁ d₂ D| ≤ γ ∧
      |Rhat - kaspi.opRSumStar P d₁ d₂ D| ≤ γ) ∧
    -- (2) Case (a) (`D₁, D₂ > 0`, `d = (k-1)+(l-1) ≥ 1`): explicit grid + Bernstein LP estimator
    --     with complexity independent of `1 / p_min`
    (∀ (hd : 1 ≤ (k - 1) + (l - 1)) (hD1_pos : 0 < D.1) (hD2_pos : 0 < D.2),
      let K : ℝ := (k : ℝ) * (l : ℝ)
      let M0 : ℝ := max 1 (Nat.ceil (log2 K) : ℝ)
      let G1 := dualGrid1D M0 D.1 Dmax γ
      let G2 := dualGrid1D M0 D.2 Dmax γ
      let ε := γ / (8 * K)
      ∀ (Fbar : ℝ × ℝ → (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ),
        (∀ lam (hlamG : lam ∈ G1 ×ˢ G2),
          let p := mkBernsteinLPParams hk hl hd (A0 := A0Const (Fin k) (Fin l) Dmax Dmax lam) (by positivity : 0 < ε)
            (by have hK1 : (1 : ℝ) ≤ K := by
                  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
                  have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl
                  nlinarith
                have : γ / (8 * K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
                exact this)
            (by positivity : 0 < M0)
            (by unfold A0Const
                have hDmax0 : 0 ≤ Dmax := (hd₁ ⟨0, hk⟩ ⟨0, hk⟩).1.trans (hd₁ ⟨0, hk⟩ ⟨0, hk⟩).2
                have hl1 : 0 ≤ lam.1 := dualGrid1D_nonneg (by positivity) hD1_pos (Finset.mem_product.mp hlamG).1
                have hl2 : 0 ≤ lam.2 := dualGrid1D_nonneg (by positivity) hD2_pos (Finset.mem_product.mp hlamG).2
                have hMnn : 0 ≤ log2 ((Fintype.card (Fin k) : ℝ) * (Fintype.card (Fin l) : ℝ)) := by
                  simp only [Fintype.card_fin]
                  unfold log2
                  refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos (by norm_num)).le
                  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
                  have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl
                  nlinarith
                nlinarith)
          ∀ z (hz : z ∈ simplexGrid k l p.N),
            let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
            let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
            terminalReward P d₁ d₂ lam a b ≤ Fbar lam z ∧
            Fbar lam z ≤ terminalReward P d₁ d₂ lam a b + ε / 16) →
        ∃ Rhat : ℝ,
          |Rhat - rSumStar P d₁ d₂ D| ≤ (3 / 8 : ℝ) * γ ∧
          |Rhat - kaspi.opRSumStar P d₁ d₂ D| ≤ (3 / 8 : ℝ) * γ ∧
          (G1 ×ˢ G2).card ≤
            (max 1 (Nat.ceil ((M0 / D.1) * (16 * (Dmax + D.1) / γ))) + 1) *
            (max 1 (Nat.ceil ((M0 / D.2) * (16 * (Dmax + D.2) / γ))) + 1) ∧
          (∀ lam (hlamG : lam ∈ G1 ×ˢ G2),
            let p := mkBernsteinLPParams hk hl hd (A0 := A0Const (Fin k) (Fin l) Dmax Dmax lam) (by positivity : 0 < ε)
              (by have hK1 : (1 : ℝ) ≤ K := by
                    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
                    have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl
                    nlinarith
                  exact (div_le_one (by positivity)).mpr (by linarith))
              (by positivity : 0 < M0)
              (by unfold A0Const
                  have hDmax0 : 0 ≤ Dmax := (hd₁ ⟨0, hk⟩ ⟨0, hk⟩).1.trans (hd₁ ⟨0, hk⟩ ⟨0, hk⟩).2
                  have hl1 : 0 ≤ lam.1 := dualGrid1D_nonneg (by positivity) hD1_pos (Finset.mem_product.mp hlamG).1
                  have hl2 : 0 ≤ lam.2 := dualGrid1D_nonneg (by positivity) hD2_pos (Finset.mem_product.mp hlamG).2
                  have hMnn : 0 ≤ log2 ((Fintype.card (Fin k) : ℝ) * (Fintype.card (Fin l) : ℝ)) := by
                    simp only [Fintype.card_fin]
                    unfold log2
                    refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos (by norm_num)).le
                    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
                    have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl
                    nlinarith
                  nlinarith)
            let numVars := (p.n + 1) ^ ((k - 1) + (l - 1))
            let numCons := (p.N + 1) ^ ((k - 1) + (l - 1)) * (1 + (2 * p.J + 1) ^ (k - 1) + (2 * p.J + 1) ^ (l - 1))
            khachiyan.lpSolveTime numVars numCons maxBitLen ≤
              khachiyan.C_lp * (numVars + numCons + maxBitLen + 1) ^ khachiyan.deg_lp)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hkaspi_eq : kaspi.opRSumStar P d₁ d₂ D = rSumStar P d₁ d₂ D :=
    kaspi.unrestricted_eq P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) D ⟨hD1, hD2⟩
  have hDmax0 : 0 ≤ Dmax := (hd₁ ⟨0, hk⟩ ⟨0, hk⟩).1.trans (hd₁ ⟨0, hk⟩ ⟨0, hk⟩).2
  set K : ℝ := (k : ℝ) * (l : ℝ)
  have hK1 : (1 : ℝ) ≤ K := by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    dsimp only [K]; nlinarith
  have hKpos : 0 < K := by linarith
  set M0 : ℝ := max 1 (Nat.ceil (log2 K) : ℝ)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog2_le_M0 : log2 K ≤ M0 := (Nat.le_ceil _).trans (le_max_right _ _)
  have hCP_le_M0 : cutSetConstant P ≤ M0 := by
    have h1 := InfoTheory.Bridge.condEntropy_le_log2_card P
    have h2 := InfoTheory.Bridge.condEntropy_le_log2_card (P.map Prod.swap)
    have hlog : log2 ((k : ℝ) * (l : ℝ)) = log2 (k : ℝ) + log2 (l : ℝ) := by
      unfold log2
      rw [Real.log_mul (Nat.cast_pos.mpr hk).ne' (Nat.cast_pos.mpr hl).ne', add_div]
    simp only [Fintype.card_fin] at h1 h2
    have hCP_le : cutSetConstant P ≤ log2 K := by unfold cutSetConstant; dsimp only [K]; linarith
    exact hCP_le.trans hlog2_le_M0
  -- Helper: Case (a) solver for any strictly positive `D' = (D'₁, D'₂) > 0` when `d ≥ 1`
  have hCaseA_core : ∀ (hd : 1 ≤ (k - 1) + (l - 1)) (D' : ℝ × ℝ) (hD'1 : 0 < D'.1) (hD'2 : 0 < D'.2),
      let G1 := dualGrid1D M0 D'.1 Dmax γ
      let G2 := dualGrid1D M0 D'.2 Dmax γ
      let ε := γ / (8 * K)
      ∀ (Fbar : ℝ × ℝ → (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ),
        (∀ lam (hlamG : lam ∈ G1 ×ˢ G2),
          let p := mkBernsteinLPParams hk hl hd (A0 := A0Const (Fin k) (Fin l) Dmax Dmax lam) (by positivity : 0 < ε)
            ((div_le_one (by positivity)).mpr (by linarith)) hM0_pos
            (by unfold A0Const
                have hl1 : 0 ≤ lam.1 := dualGrid1D_nonneg hM0_pos.le hD'1 (Finset.mem_product.mp hlamG).1
                have hl2 : 0 ≤ lam.2 := dualGrid1D_nonneg hM0_pos.le hD'2 (Finset.mem_product.mp hlamG).2
                have hMnn : 0 ≤ log2 ((Fintype.card (Fin k) : ℝ) * (Fintype.card (Fin l) : ℝ)) := by
                  simp only [Fintype.card_fin]; unfold log2
                  exact div_nonneg (Real.log_nonneg hK1) (Real.log_pos (by norm_num)).le
                nlinarith)
          ∀ z (hz : z ∈ simplexGrid k l p.N),
            let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
            let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
            terminalReward P d₁ d₂ lam a b ≤ Fbar lam z ∧
            Fbar lam z ≤ terminalReward P d₁ d₂ lam a b + ε / 16) →
        ∃ Rhat : ℝ,
          |Rhat - rSumStar P d₁ d₂ D'| ≤ (3 / 8 : ℝ) * γ ∧
          (G1 ×ˢ G2).card ≤
            (max 1 (Nat.ceil ((M0 / D'.1) * (16 * (Dmax + D'.1) / γ))) + 1) *
            (max 1 (Nat.ceil ((M0 / D'.2) * (16 * (Dmax + D'.2) / γ))) + 1) := by
    intro hd D' hD'1 hD'2 G1 G2 ε Fbar hFbar
    -- Helper: `phiStar` is nonneg, `≤ cutSetConstant P`, and `Dmax`-Lipschitz in each coordinate!
    have hphiAlt_nn : ∀ q turn {lam : ℝ × ℝ}, 0 ≤ lam → 0 ≤ phiAlt P d₁ d₂ q turn lam := by
      intro q turn lam hlam
      unfold phiAlt
      refine le_csInf ⟨_, _, ⟨trivialAltTree q turn, rfl⟩, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) q turn p hp
      exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)
    have hphiStar_nn : ∀ {lam : ℝ × ℝ}, 0 ≤ lam → 0 ≤ phiStar P d₁ d₂ lam := fun hlam =>
      le_ciInf fun q => hphiAlt_nn (q + 1) true hlam
    have hphiStar_le_CP : ∀ {lam : ℝ × ℝ}, 0 ≤ lam → phiStar P d₁ d₂ lam ≤ cutSetConstant P := by
      intro lam hlam
      have h1 : phiStar P d₁ d₂ lam ≤ phiAlt P d₁ d₂ 2 true lam :=
        ciInf_le ⟨0, fun _ ⟨q, hq⟩ => hq ▸ hphiAlt_nn (q + 1) true hlam⟩ 1
      have hπ := fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag le_rfl true
      have h2 : phiAlt P d₁ d₂ 2 true lam ≤ cutSetConstant P := by
        unfold phiAlt penaltyValue
        have hle : sInf ((fun p : ℝ × ℝ × ℝ => p.1 + lam.1 * p.2.1 + lam.2 * p.2.2) '' protocolCosts P d₁ d₂ 2 true) ≤
            cutSetConstant P + lam.1 * 0 + lam.2 * 0 :=
          csInf_le ⟨0, by
            rintro _ ⟨p, hp, rfl⟩
            have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) 2 true p hp
            exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)⟩
            ⟨(cutSetConstant P, 0, 0), hπ, rfl⟩
        simpa using hle
      exact h1.trans h2
    -- Lipschitz property of `phiStar` in `λ` (since every tree has `δ_i(π) ∈ [0, Dmax]`)
    have hphiStar_lip : ∀ {lam lam' : ℝ × ℝ}, 0 ≤ lam → 0 ≤ lam' →
        |phiStar P d₁ d₂ lam - phiStar P d₁ d₂ lam'| ≤ Dmax * |lam.1 - lam'.1| + Dmax * |lam.2 - lam'.2| := by
      have hdir : ∀ {l1 l2 : ℝ × ℝ}, 0 ≤ l1 → 0 ≤ l2 →
          phiStar P d₁ d₂ l1 ≤ phiStar P d₁ d₂ l2 + Dmax * |l1.1 - l2.1| + Dmax * |l1.2 - l2.2| := by
        intro l1 l2 hl1 hl2
        unfold phiStar
        have hbdd : BddBelow (Set.range fun q : ℕ => phiAlt P d₁ d₂ (q + 1) true l2) :=
          ⟨0, fun _ ⟨q, hq⟩ => hq ▸ hphiAlt_nn (q + 1) true hl2⟩
        have hstep : ∀ q : ℕ, phiAlt P d₁ d₂ (q + 1) true l1 ≤
            phiAlt P d₁ d₂ (q + 1) true l2 + Dmax * |l1.1 - l2.1| + Dmax * |l1.2 - l2.2| := by
          intro q
          rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
          unfold phiAlt penaltyValue
          have hne_s : ((fun p : ℝ × ℝ × ℝ => p.1 + l2.1 * p.2.1 + l2.2 * p.2.2) ''
              protocolCosts P d₁ d₂ (q + 1) true).Nonempty :=
            ⟨_, (treeRate P (trivialAltTree (q + 1) true), treeDist1 P d₁ (trivialAltTree (q + 1) true),
              treeDist2 P d₂ (trivialAltTree (q + 1) true)), ⟨trivialAltTree (q + 1) true, rfl⟩, rfl⟩
          refine le_csInf hne_s ?_
          rintro _ ⟨p, ⟨π, rfl⟩, rfl⟩
          have hd1_le : treeDist1 P d₁ π ≤ Dmax := by
            unfold treeDist1
            rw [treeDist1Unnorm_eq_leafSum]
            have hsum_le : ∑ t, ∑ x, ∑ y,
                likelihoodTable P ProbDist.uniform ProbDist.uniform x y * (treeKernel π x y).pmf t * d₁ x (treeDec1 π t y) ≤
                Dmax * totalMass P ProbDist.uniform ProbDist.uniform := by
              calc _ ≤ ∑ t, ∑ x, ∑ y,
                    Dmax * (likelihoodTable P ProbDist.uniform ProbDist.uniform x y * (treeKernel π x y).pmf t) := by
                    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
                    have hnn := mul_nonneg (likelihoodTable_nonneg P ProbDist.uniform ProbDist.uniform x y)
                      ((treeKernel π x y).nonneg t)
                    have hd := (hd₁ x (treeDec1 π t y)).2
                    nlinarith
                _ = Dmax * ∑ x, ∑ y, likelihoodTable P ProbDist.uniform ProbDist.uniform x y * ∑ t, (treeKernel π x y).pmf t := by
                    simp_rw [← Finset.mul_sum]; congr 1
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
                _ = Dmax * totalMass P ProbDist.uniform ProbDist.uniform := by
                    simp_rw [(treeKernel π _ _).sum_one, mul_one]; rfl
            have htot : (Fintype.card (Fin k) * Fintype.card (Fin l) : ℝ) *
                totalMass P ProbDist.uniform ProbDist.uniform = 1 := by
              unfold totalMass likelihoodTable ProbDist.uniform
              simp only [Fintype.card_fin]
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
              have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
              calc ((k : ℝ) * (l : ℝ)) * ∑ x : Fin k, ∑ y : Fin l, P.pmf (x, y) * (1 / (k : ℝ)) * (1 / (l : ℝ))
                  = ∑ x : Fin k, ∑ y : Fin l, P.pmf (x, y) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by field_simp [hk_pos.ne', hl_pos.ne']
                _ = 1 := by rw [← Fintype.sum_prod_type]; exact P.sum_one
            have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ Fintype.card (Fin k) * Fintype.card (Fin l))
            calc _ ≤ (Fintype.card (Fin k) * Fintype.card (Fin l) : ℝ) * (Dmax * totalMass P ProbDist.uniform ProbDist.uniform) := h1
              _ = Dmax * ((Fintype.card (Fin k) * Fintype.card (Fin l) : ℝ) * totalMass P ProbDist.uniform ProbDist.uniform) := by ring
              _ = Dmax := by rw [htot, mul_one]
          have hd2_le : treeDist2 P d₂ π ≤ Dmax := by
            unfold treeDist2
            rw [treeDist2Unnorm_eq_leafSum]
            have hsum_le : ∑ t, ∑ x, ∑ y,
                likelihoodTable P ProbDist.uniform ProbDist.uniform x y * (treeKernel π x y).pmf t * d₂ y (treeDec2 π t x) ≤
                Dmax * totalMass P ProbDist.uniform ProbDist.uniform := by
              calc _ ≤ ∑ t, ∑ x, ∑ y,
                    Dmax * (likelihoodTable P ProbDist.uniform ProbDist.uniform x y * (treeKernel π x y).pmf t) := by
                    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
                    have hnn := mul_nonneg (likelihoodTable_nonneg P ProbDist.uniform ProbDist.uniform x y)
                      ((treeKernel π x y).nonneg t)
                    have hd := (hd₂ y (treeDec2 π t x)).2
                    nlinarith
                _ = Dmax * ∑ x, ∑ y, likelihoodTable P ProbDist.uniform ProbDist.uniform x y * ∑ t, (treeKernel π x y).pmf t := by
                    simp_rw [← Finset.mul_sum]; congr 1
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
                _ = Dmax * totalMass P ProbDist.uniform ProbDist.uniform := by
                    simp_rw [(treeKernel π _ _).sum_one, mul_one]; rfl
            have htot : (Fintype.card (Fin k) * Fintype.card (Fin l) : ℝ) *
                totalMass P ProbDist.uniform ProbDist.uniform = 1 := by
              unfold totalMass likelihoodTable ProbDist.uniform
              simp only [Fintype.card_fin]
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
              have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
              calc ((k : ℝ) * (l : ℝ)) * ∑ x : Fin k, ∑ y : Fin l, P.pmf (x, y) * (1 / (k : ℝ)) * (1 / (l : ℝ))
                  = ∑ x : Fin k, ∑ y : Fin l, P.pmf (x, y) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by field_simp [hk_pos.ne', hl_pos.ne']
                _ = 1 := by rw [← Fintype.sum_prod_type]; exact P.sum_one
            have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ Fintype.card (Fin k) * Fintype.card (Fin l))
            calc _ ≤ (Fintype.card (Fin k) * Fintype.card (Fin l) : ℝ) * (Dmax * totalMass P ProbDist.uniform ProbDist.uniform) := h1
              _ = Dmax * ((Fintype.card (Fin k) * Fintype.card (Fin l) : ℝ) * totalMass P ProbDist.uniform ProbDist.uniform) := by ring
              _ = Dmax := by rw [htot, mul_one]
          have h1_le : phiAlt P d₁ d₂ (q + 1) true l1 ≤
              treeRate P π + l1.1 * treeDist1 P d₁ π + l1.2 * treeDist2 P d₂ π := by
            unfold phiAlt penaltyValue
            refine csInf_le ⟨0, ?_⟩ ⟨(treeRate P π, treeDist1 P d₁ π, treeDist2 P d₂ π), ⟨π, rfl⟩, rfl⟩
            rintro _ ⟨p', hp', rfl⟩
            have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) (q + 1) true p' hp'
            exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hl1.1 hnn.2.1)) (mul_nonneg hl1.2 hnn.2.2)
          unfold phiAlt penaltyValue at h1_le
          have hd1_nn : 0 ≤ treeDist1 P d₁ π :=
            (protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) (q + 1) true _ ⟨π, rfl⟩).2.1
          have hd2_nn : 0 ≤ treeDist2 P d₂ π :=
            (protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) (q + 1) true _ ⟨π, rfl⟩).2.2
          have hdiff1 : (l1.1 - l2.1) * treeDist1 P d₁ π ≤ |l1.1 - l2.1| * Dmax := by
            calc (l1.1 - l2.1) * treeDist1 P d₁ π ≤ |l1.1 - l2.1| * treeDist1 P d₁ π :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hd1_nn
              _ ≤ |l1.1 - l2.1| * Dmax := mul_le_mul_of_nonneg_left hd1_le (abs_nonneg _)
          have hdiff2 : (l1.2 - l2.2) * treeDist2 P d₂ π ≤ |l1.2 - l2.2| * Dmax := by
            calc (l1.2 - l2.2) * treeDist2 P d₂ π ≤ |l1.2 - l2.2| * treeDist2 P d₂ π :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hd2_nn
              _ ≤ |l1.2 - l2.2| * Dmax := mul_le_mul_of_nonneg_left hd2_le (abs_nonneg _)
          dsimp only; linarith
        have hbdd1 : BddBelow (Set.range fun q : ℕ => phiAlt P d₁ d₂ (q + 1) true l1) :=
          ⟨0, fun _ ⟨q, hq⟩ => hq ▸ hphiAlt_nn (q + 1) true hl1⟩
        have hle_sub : ∀ q : ℕ, ⨅ r : ℕ, phiAlt P d₁ d₂ (r + 1) true l1 ≤
            phiAlt P d₁ d₂ (q + 1) true l2 + Dmax * |l1.1 - l2.1| + Dmax * |l1.2 - l2.2| := fun q =>
          (ciInf_le hbdd1 q).trans (hstep q)
        have hle_inf : (⨅ r : ℕ, phiAlt P d₁ d₂ (r + 1) true l1) - (Dmax * |l1.1 - l2.1| + Dmax * |l1.2 - l2.2|) ≤
            ⨅ q : ℕ, phiAlt P d₁ d₂ (q + 1) true l2 :=
          le_ciInf fun q => by linarith [hle_sub q]
        linarith
      intro lam lam' hlam hlam'
      have h1 := hdir hlam' hlam
      have h2 := hdir hlam hlam'
      rw [abs_sub_comm lam'.1 lam.1, abs_sub_comm lam'.2 lam.2] at h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Define the dual objective `ψ(λ) = phiStar(λ) - λ · D'` and its LP approximation on `G1 ×ˢ G2`!
    let ψ : ℝ × ℝ → ℝ := fun lam => phiStar P d₁ d₂ lam - (lam.1 * D'.1 + lam.2 * D'.2)
    have hψ_lip : ∀ {lam lam' : ℝ × ℝ}, 0 ≤ lam → 0 ≤ lam' →
        |ψ lam - ψ lam'| ≤ (Dmax + D'.1) * |lam.1 - lam'.1| + (Dmax + D'.2) * |lam.2 - lam'.2| := by
      intro lam lam' hlam hlam'
      have h1 := hphiStar_lip hlam hlam'
      have hsub : ψ lam - ψ lam' = (phiStar P d₁ d₂ lam - phiStar P d₁ d₂ lam') -
          ((lam.1 - lam'.1) * D'.1 + (lam.2 - lam'.2) * D'.2) := by dsimp [ψ]; ring
      rw [hsub]
      calc _ ≤ |phiStar P d₁ d₂ lam - phiStar P d₁ d₂ lam'| +
              |(lam.1 - lam'.1) * D'.1 + (lam.2 - lam'.2) * D'.2| := abs_sub _ _
        _ ≤ (Dmax * |lam.1 - lam'.1| + Dmax * |lam.2 - lam'.2|) +
              (|lam.1 - lam'.1| * D'.1 + |lam.2 - lam'.2| * D'.2) := by
            refine add_le_add h1 ?_
            calc _ ≤ |(lam.1 - lam'.1) * D'.1| + |(lam.2 - lam'.2) * D'.2| := abs_add_le _ _
              _ = |lam.1 - lam'.1| * D'.1 + |lam.2 - lam'.2| * D'.2 := by
                  rw [abs_mul, abs_mul, abs_of_pos hD'1, abs_of_pos hD'2]
        _ = (Dmax + D'.1) * |lam.1 - lam'.1| + (Dmax + D'.2) * |lam.2 - lam'.2| := by ring
    -- Build the LP estimate `ψ_hat(lam)` for every `lam ∈ G1 ×ˢ G2`
    let mkP : ∀ lam, lam ∈ G1 ×ˢ G2 → BernsteinLPParams k l (A0Const (Fin k) (Fin l) Dmax Dmax lam) M0 ε :=
      fun lam hlamG => mkBernsteinLPParams hk hl hd (by positivity : 0 < ε)
        ((div_le_one (by positivity)).mpr (by linarith)) hM0_pos
        (by unfold A0Const
            have hl1 : 0 ≤ lam.1 := dualGrid1D_nonneg hM0_pos.le hD'1 (Finset.mem_product.mp hlamG).1
            have hl2 : 0 ≤ lam.2 := dualGrid1D_nonneg hM0_pos.le hD'2 (Finset.mem_product.mp hlamG).2
            have hMnn : 0 ≤ log2 ((Fintype.card (Fin k) : ℝ) * (Fintype.card (Fin l) : ℝ)) := by
              simp only [Fintype.card_fin]; unfold log2
              exact div_nonneg (Real.log_nonneg hK1) (Real.log_pos (by norm_num)).le
            nlinarith)
    have hLP_approx : ∀ lam (hlamG : lam ∈ G1 ×ˢ G2),
        |(CP_hat - K * bernsteinLPVal (mkP lam hlamG) (Fbar lam) - (lam.1 * D'.1 + lam.2 * D'.2)) - ψ lam| ≤ γ / 4 := by
      intro lam hlamG
      have hlam_nn : (0 : ℝ × ℝ) ≤ lam :=
        ⟨dualGrid1D_nonneg hM0_pos.le hD'1 (Finset.mem_product.mp hlamG).1,
         dualGrid1D_nonneg hM0_pos.le hD'2 (Finset.mem_product.mp hlamG).2⟩
      have heq9 := (eq9_envelope_representation P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) hlam_nn).2
      have hthm4 := theorem4_explicit_bernstein_lp hk hl hd P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag hlam_nn
        hlog2_le_M0 (mkP lam hlamG) (Fbar lam) (hFbar lam hlamG) khachiyan maxBitLen
      have hG_err : |K * bernsteinLPVal (mkP lam hlamG) (Fbar lam) -
          K * sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform| ≤ γ / 8 := by
        rw [← mul_sub, abs_mul, abs_of_pos hKpos, abs_of_nonneg (sub_nonneg.mpr hthm4.2.1)]
        have h1 : bernsteinLPVal (mkP lam hlamG) (Fbar lam) -
            sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform ≤ ε := by linarith [hthm4.2.2.2.1]
        calc K * _ ≤ K * ε := mul_le_mul_of_nonneg_left h1 hKpos.le
          _ = γ / 8 := by dsimp only [ε]; field_simp [hKpos.ne']
      have hsub : (CP_hat - K * bernsteinLPVal (mkP lam hlamG) (Fbar lam) - (lam.1 * D'.1 + lam.2 * D'.2)) - ψ lam =
          (CP_hat - cutSetConstant P) -
          (K * bernsteinLPVal (mkP lam hlamG) (Fbar lam) -
            K * sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform) := by
        dsimp only [ψ]; rw [heq9]; simp only [Fintype.card_fin]; dsimp only [K]; ring
      rw [hsub]
      calc _ ≤ |CP_hat - cutSetConstant P| + |K * bernsteinLPVal (mkP lam hlamG) (Fbar lam) -
            K * sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform| := abs_sub _ _
        _ ≤ γ / 8 + γ / 8 := add_le_add hCP_hat hG_err
        _ = γ / 4 := by ring
    -- Define `Rhat := max_{lam ∈ G1 ×ˢ G2} (CP_hat - K * L_LP(lam) - lam · D')`
    have h0_mem1 : (0 : ℝ) ∈ G1 :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have h0_mem2 : (0 : ℝ) ∈ G2 :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have hG_ne : (G1 ×ˢ G2).Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨h0_mem1, h0_mem2⟩⟩
    let ψhat : ℝ × ℝ → ℝ := fun lam =>
      if h : lam ∈ G1 ×ˢ G2 then
        CP_hat - K * bernsteinLPVal (mkP lam h) (Fbar lam) - (lam.1 * D'.1 + lam.2 * D'.2)
      else 0
    let Rhat : ℝ := (G1 ×ˢ G2).sup' hG_ne ψhat
    have hprop1 := (proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag ⟨hD'1.le, hD'2.le⟩).2.1
    have hbdd_star : BddAbove (ψ '' Set.Ici 0) := by
      refine ⟨cutSetConstant P, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      have hle := hphiStar_le_CP hlam
      have hdot : 0 ≤ lam.1 * D'.1 + lam.2 * D'.2 := add_nonneg (mul_nonneg hlam.1 hD'1.le) (mul_nonneg hlam.2 hD'2.le)
      dsimp only [ψ]; linarith
    have h0_le_star : 0 ≤ rSumStar P d₁ d₂ D' := by
      rw [hprop1]
      have h0 : 0 ≤ ψ (0, 0) := by dsimp [ψ]; simp only [zero_mul, add_zero, sub_zero]; exact hphiStar_nn ⟨le_rfl, le_rfl⟩
      exact h0.trans (le_csSup hbdd_star ⟨(0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩)
    -- Upper bound: `Rhat ≤ rSumStar + γ / 4`
    have hRhat_ub : Rhat ≤ rSumStar P d₁ d₂ D' + γ / 4 := by
      rw [Finset.sup'_le_iff]
      intro lam hlamG
      have hlam_nn : (0 : ℝ × ℝ) ≤ lam :=
        ⟨dualGrid1D_nonneg hM0_pos.le hD'1 (Finset.mem_product.mp hlamG).1,
         dualGrid1D_nonneg hM0_pos.le hD'2 (Finset.mem_product.mp hlamG).2⟩
      have herr := (abs_le.mp (hLP_approx lam hlamG)).2
      have hψ_le : ψ lam ≤ rSumStar P d₁ d₂ D' := by
        rw [hprop1]; exact le_csSup hbdd_star ⟨lam, hlam_nn, rfl⟩
      simp only [ψhat, hlamG, dite_true]; linarith
    -- Lower bound: `rSumStar ≤ Rhat + (3 / 8) * γ`
    have hRhat_lb : rSumStar P d₁ d₂ D' ≤ Rhat + (3 / 8 : ℝ) * γ := by
      rw [hprop1]
      refine csSup_le ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      by_cases hrect : lam.1 ≤ M0 / D'.1 ∧ lam.2 ≤ M0 / D'.2
      · obtain ⟨g1, hg1, hcov1⟩ := dualGrid1D_cover hM0_pos.le hD'1 hDmax0 hγ0 hlam.1 hrect.1
        obtain ⟨g2, hg2, hcov2⟩ := dualGrid1D_cover hM0_pos.le hD'2 hDmax0 hγ0 hlam.2 hrect.2
        have hg_mem : (g1, g2) ∈ G1 ×ˢ G2 := Finset.mem_product.mpr ⟨hg1, hg2⟩
        have hg_nn : (0 : ℝ × ℝ) ≤ (g1, g2) :=
          ⟨dualGrid1D_nonneg hM0_pos.le hD'1 hg1, dualGrid1D_nonneg hM0_pos.le hD'2 hg2⟩
        have hlip := (abs_le.mp (hψ_lip hlam hg_nn)).2
        have herr := (abs_le.mp (hLP_approx (g1, g2) hg_mem)).1
        have hle_sup : ψhat (g1, g2) ≤ Rhat := Finset.le_sup' ψhat hg_mem
        simp only [ψhat, hg_mem, dite_true] at hle_sup
        linarith
      · -- Outside `[0, M0/D'₁] × [0, M0/D'₂]`, `ψ(lam) < 0 ≤ ψ(0, 0) ≤ Rhat + γ/4`!
        have hneg : ψ lam < 0 := by
          dsimp only [ψ]
          have hle := (hphiStar_le_CP hlam).trans hCP_le_M0
          rw [not_and_or, not_le, not_le] at hrect
          rcases hrect with h1 | h2
          · have : M0 < lam.1 * D'.1 := (div_lt_iff₀ hD'1).mp h1
            have : 0 ≤ lam.2 * D'.2 := mul_nonneg hlam.2 hD'2.le
            linarith
          · have : M0 < lam.2 * D'.2 := (div_lt_iff₀ hD'2).mp h2
            have : 0 ≤ lam.1 * D'.1 := mul_nonneg hlam.1 hD'1.le
            linarith
        have h0_mem : (0, 0) ∈ G1 ×ˢ G2 := Finset.mem_product.mpr ⟨h0_mem1, h0_mem2⟩
        have h0_err := (abs_le.mp (hLP_approx (0, 0) h0_mem)).1
        have h0_nn : 0 ≤ ψ (0, 0) := by dsimp [ψ]; simp only [zero_mul, add_zero, sub_zero]; exact hphiStar_nn ⟨le_rfl, le_rfl⟩
        have hle_sup : ψhat (0, 0) ≤ Rhat := Finset.le_sup' ψhat h0_mem
        simp only [ψhat, h0_mem, dite_true] at hle_sup
        linarith
    have hcard : (G1 ×ˢ G2).card ≤
        (max 1 (Nat.ceil ((M0 / D'.1) * (16 * (Dmax + D'.1) / γ))) + 1) *
        (max 1 (Nat.ceil ((M0 / D'.2) * (16 * (Dmax + D'.2) / γ))) + 1) := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
    exact ⟨Rhat, abs_le.mpr ⟨by linarith, by linarith⟩, hcard⟩
  -- Prove both parts of Theorem 5!
  constructor
  · -- Part (1): Uniform approximation for EVERY instance `(k, l, P, d₁, d₂, D)`
    by_cases hd0 : (k - 1) + (l - 1) = 0
    · -- Trivial single-letter source `k = l = 1`: `rSumStar = 0`, output `Rhat = 0`!
      have hk1 : k = 1 := by omega
      have hl1 : l = 1 := by omega
      have hCP0 : cutSetConstant P = 0 := by
        have h1 := InfoTheory.Bridge.condEntropy_le_log2_card P
        have h2 := InfoTheory.Bridge.condEntropy_le_log2_card (P.map Prod.swap)
        have hlog1 : log2 (1 : ℝ) = 0 := by unfold log2; simp [Real.log_one]
        simp only [Fintype.card_fin, hk1, hl1, Nat.cast_one, hlog1] at h1 h2
        have h1_nn : 0 ≤ condEntropy P := InfoTheory.Bridge.condEntropy_nonneg P
        have h2_nn : 0 ≤ condEntropy (P.map Prod.swap) := InfoTheory.Bridge.condEntropy_nonneg (P.map Prod.swap)
        unfold cutSetConstant; linarith
      have hR0 : rSumStar P d₁ d₂ D = 0 := by
        have hprop1 := (proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
          (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag ⟨hD1, hD2⟩).2.1
        rw [hprop1]
        have hphiAlt_nn : ∀ q turn {lam : ℝ × ℝ}, 0 ≤ lam → 0 ≤ phiAlt P d₁ d₂ q turn lam := fun q turn {lam} hlam => by
          unfold phiAlt
          refine le_csInf ⟨_, _, ⟨trivialAltTree q turn, rfl⟩, rfl⟩ ?_
          rintro _ ⟨p, hp, rfl⟩
          have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) q turn p hp
          exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)
        have hphiStar_le0 : ∀ {lam : ℝ × ℝ}, 0 ≤ lam → phiStar P d₁ d₂ lam ≤ 0 := fun {lam} hlam => by
          have h1 : phiStar P d₁ d₂ lam ≤ phiAlt P d₁ d₂ 2 true lam :=
            ciInf_le ⟨0, fun _ ⟨q, hq⟩ => hq ▸ hphiAlt_nn (q + 1) true hlam⟩ 1
          have hπ := fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag le_rfl true
          have h2 : phiAlt P d₁ d₂ 2 true lam ≤ cutSetConstant P := by
            unfold phiAlt penaltyValue
            have hle : sInf ((fun p : ℝ × ℝ × ℝ => p.1 + lam.1 * p.2.1 + lam.2 * p.2.2) '' protocolCosts P d₁ d₂ 2 true) ≤
                cutSetConstant P + lam.1 * 0 + lam.2 * 0 :=
              csInf_le ⟨0, by
                rintro _ ⟨p, hp, rfl⟩
                have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) 2 true p hp
                exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)⟩
                ⟨(cutSetConstant P, 0, 0), hπ, rfl⟩
            simpa using hle
          linarith
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
          rintro _ ⟨lam, hlam, rfl⟩
          have hdot : 0 ≤ lam.1 * D.1 + lam.2 * D.2 := add_nonneg (mul_nonneg hlam.1 hD1) (mul_nonneg hlam.2 hD2)
          dsimp only; linarith [hphiStar_le0 hlam]
        · have hbdd : BddAbove ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Set.Ici 0) :=
            ⟨0, by rintro _ ⟨lam, hlam, rfl⟩
                   have hdot : 0 ≤ lam.1 * D.1 + lam.2 * D.2 := add_nonneg (mul_nonneg hlam.1 hD1) (mul_nonneg hlam.2 hD2)
                   dsimp only; linarith [hphiStar_le0 hlam]⟩
          have h0 : 0 ≤ phiStar P d₁ d₂ (0, 0) - (0 * D.1 + 0 * D.2) := by
            simp only [zero_mul, add_zero, sub_zero]; exact le_ciInf fun q => hphiAlt_nn (q + 1) true ⟨le_rfl, le_rfl⟩
          exact h0.trans (le_csSup hbdd ⟨(0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩)
      exact ⟨0, by rw [hR0, sub_zero, abs_zero]; exact hγ0.le, by rw [hkaspi_eq, hR0, sub_zero, abs_zero]; exact hγ0.le⟩
    · -- Non-trivial case `d = (k - 1) + (l - 1) ≥ 1`
      have hd : 1 ≤ (k - 1) + (l - 1) := Nat.pos_of_ne_zero hd0
      by_cases hpos : 0 < D.1 ∧ 0 < D.2
      · -- Case (a): `D₁, D₂ > 0`
        let Fexact : ℝ × ℝ → (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ := fun lam z =>
          if hz : z ∈ affineSet k l then
            terminalReward P d₁ d₂ lam (probDistOfAffine hk (splitA z) hz.1) (probDistOfAffine hl (splitB z) hz.2)
          else 0
        obtain ⟨Rhat, hR, _⟩ := hCaseA_core hd D hpos.1 hpos.2 Fexact (fun lam _ z hz => by
          simp only [Fexact, simplexGrid_subset hz, dite_true]
          exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩)
        exact ⟨Rhat, hR.trans (by linarith), by rw [hkaspi_eq]; exact hR.trans (by linarith)⟩
      · -- Case (b): `D.1 = 0 ∨ D.2 = 0` — choose `t > 0` with `psiRepair K pmin dminPos (2 t) ≤ γ / 4`!
        have hJ : D.1 = 0 ∨ D.2 = 0 := by
          rw [not_and_or, not_lt, not_lt] at hpos
          rcases hpos with h1 | h2
          · left; exact le_antisymm h1 hD1
          · right; exact le_antisymm h2 hD2
        have hcont := (continuous_psiRepair (pmin := pmin) (dminPos := dminPos) hKpos.le).continuousAt (x := 0)
        rw [Metric.continuousAt_iff] at hcont
        obtain ⟨δ, hδ, hpsi_lt⟩ := hcont (γ / 4) (by positivity)
        set t := min (δ / 4) (min (if D.1 = 0 then 1 else D.1) (if D.2 = 0 then 1 else D.2))
        have ht_pos : 0 < t := by
          dsimp only [t]; refine lt_min (by linarith) (lt_min ?_ ?_)
          · by_cases h : D.1 = 0
            · simp [h]
            · simp [h, lt_of_le_of_ne hD1 (Ne.symm h)]
          · by_cases h : D.2 = 0
            · simp [h]
            · simp [h, lt_of_le_of_ne hD2 (Ne.symm h)]
        let Dt : ℝ × ℝ := (if D.1 = 0 then t else D.1, if D.2 = 0 then t else D.2)
        have hDt1 : 0 < Dt.1 := by
          by_cases h : D.1 = 0
          · simp [Dt, h, ht_pos]
          · simp [Dt, h, lt_of_le_of_ne hD1 (Ne.symm h)]
        have hDt2 : 0 < Dt.2 := by
          by_cases h : D.2 = 0
          · simp [Dt, h, ht_pos]
          · simp [Dt, h, lt_of_le_of_ne hD2 (Ne.symm h)]
        set cardJ : ℝ := (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)
        have hcardJ_le : cardJ ≤ 2 := by dsimp [cardJ]; split_ifs <;> norm_num
        have hcardJ_nn : 0 ≤ cardJ := by dsimp [cardJ]; split_ifs <;> norm_num
        have hpsi_le : psiRepair K pmin dminPos (cardJ * t) ≤ γ / 4 := by
          have hdist : dist (cardJ * t) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hcardJ_nn ht_pos.le)]
            have : t ≤ δ / 4 := min_le_left _ _
            nlinarith
          have hlt := hpsi_lt hdist
          rw [psiRepair_zero hK1, Real.dist_eq, sub_zero, abs_of_nonneg (psiRepair_nonneg hK1)] at hlt
          exact hlt.le
        -- Repair bound on `rSumStar`: `0 ≤ rSumStar D - rSumStar Dt ≤ psiRepair K pmin dminPos (cardJ * t) ≤ γ / 4`!
        have hstar_diff : 0 ≤ rSumStar P d₁ d₂ D - rSumStar P d₁ d₂ Dt ∧
            rSumStar P d₁ d₂ D - rSumStar P d₁ d₂ Dt ≤ psiRepair K pmin dminPos (cardJ * t) := by
          have hpropD := proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
            (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag ⟨hD1, hD2⟩
          have hpropDt := proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
            (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag ⟨hDt1.le, hDt2.le⟩
          have hphiAlt_nn : ∀ q turn {lam : ℝ × ℝ}, 0 ≤ lam → 0 ≤ phiAlt P d₁ d₂ q turn lam := fun q turn {lam} hlam => by
            unfold phiAlt
            refine le_csInf ⟨_, _, ⟨trivialAltTree q turn, rfl⟩, rfl⟩ ?_
            rintro _ ⟨p, hp, rfl⟩
            have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) q turn p hp
            exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)
          have hphiAlt_le_tree : ∀ q turn {lam : ℝ × ℝ}, 0 ≤ lam → ∀ π : AltTree (Fin k) (Fin l) q turn,
              phiAlt P d₁ d₂ q turn lam ≤ treeRate P π + lam.1 * treeDist1 P d₁ π + lam.2 * treeDist2 P d₂ π := by
            intro q turn lam hlam π
            unfold phiAlt
            refine csInf_le ⟨0, ?_⟩ ⟨(treeRate P π, treeDist1 P d₁ π, treeDist2 P d₂ π), ⟨π, rfl⟩, rfl⟩
            rintro _ ⟨p, hp, rfl⟩
            have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) q turn p hp
            exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)
          have hphiStar_le_CP : ∀ {lam : ℝ × ℝ}, 0 ≤ lam → phiStar P d₁ d₂ lam ≤ cutSetConstant P := fun {lam} hlam => by
            have h1 : phiStar P d₁ d₂ lam ≤ phiAlt P d₁ d₂ 2 true lam :=
              ciInf_le ⟨0, fun _ ⟨q, hq⟩ => hq ▸ hphiAlt_nn (q + 1) true hlam⟩ 1
            obtain ⟨π, hπ⟩ := fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag le_rfl true
            have h2 := hphiAlt_le_tree 2 true hlam π
            have hπ1 : treeRate P π = cutSetConstant P := (congrArg Prod.fst hπ).symm
            have hπ2 : treeDist1 P d₁ π = 0 := (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hπ).symm
            have hπ3 : treeDist2 P d₂ π = 0 := (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hπ).symm
            rw [hπ1, hπ2, hπ3] at h2; linarith
          constructor
          · -- `rSumStar Dt ≤ rSumStar D` since `D ≤ Dt`
            rw [hpropD.2.1, hpropDt.2.1]
            have hbdd_D : BddAbove ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Set.Ici 0) :=
              ⟨cutSetConstant P, by
                rintro _ ⟨lam, hlam, rfl⟩
                have hdot : 0 ≤ lam.1 * D.1 + lam.2 * D.2 := add_nonneg (mul_nonneg hlam.1 hD1) (mul_nonneg hlam.2 hD2)
                dsimp only; linarith [hphiStar_le_CP hlam]⟩
            have hle : sSup ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * Dt.1 + lam.2 * Dt.2)) '' Set.Ici 0) ≤
                sSup ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Set.Ici 0) := by
              refine csSup_le ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
              rintro _ ⟨lam, hlam, rfl⟩
              have h1 : D.1 ≤ Dt.1 := by
                by_cases h : D.1 = 0
                · simp [Dt, h, ht_pos.le]
                · simp [Dt, h]
              have h2 : D.2 ≤ Dt.2 := by
                by_cases h : D.2 = 0
                · simp [Dt, h, ht_pos.le]
                · simp [Dt, h]
              have hm1 := mul_le_mul_of_nonneg_left h1 hlam.1
              have hm2 := mul_le_mul_of_nonneg_left h2 hlam.2
              exact (show phiStar P d₁ d₂ lam - (lam.1 * Dt.1 + lam.2 * Dt.2) ≤
                phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2) by linarith).trans (le_csSup hbdd_D ⟨lam, hlam, rfl⟩)
            linarith
          · -- `rSumStar D ≤ rSumStar Dt + psiRepair K pmin dminPos (cardJ * t)` via Proposition 2!
            rw [sub_le_iff_le_add, hpropD.2.1]
            refine csSup_le ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
            rintro _ ⟨lam, hlam, rfl⟩
            have hnu_lam : ∀ ν : ℝ, 0 < ν →
                phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2) ≤
                  rSumStar P d₁ d₂ Dt + (1 + (lam.1 + lam.2) / 2) * ν +
                    psiRepair K pmin dminPos (cardJ * (t + ν)) := by
              intro ν hν
              set S_prev := { R : ℝ | (R, Dt) ∈ unrestrictedRegion P d₁ d₂ }
              have hS_ne : S_prev.Nonempty := by
                refine ⟨cutSetConstant P, subset_closure ⟨(cutSetConstant P, 0, 0),
                  Set.mem_iUnion.mpr ⟨1, fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag le_rfl true⟩,
                  le_rfl, hDt1.le, hDt2.le⟩⟩
              obtain ⟨R₀, hR₀_mem, hR₀_lt⟩ := Real.lt_sInf_add_pos hS_ne (half_pos hν)
              change (R₀, Dt) ∈ closure ↑(upperClosure (⋃ q : ℕ, protocolCosts P d₁ d₂ (q + 1) true)) at hR₀_mem
              rw [Metric.mem_closure_iff] at hR₀_mem
              obtain ⟨q₀, ⟨p₁, hp₁_union, hq₀_r, hq₀_1, hq₀_2⟩, hdist⟩ := hR₀_mem (ν / 2) (half_pos hν)
              obtain ⟨q, ⟨π, rfl⟩⟩ := Set.mem_iUnion.mp hp₁_union
              have hdist_r : |R₀ - q₀.1| < ν / 2 := by
                have : dist R₀ q₀.1 < ν / 2 := (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist R₀ q₀.1 ≤ dist (R₀, Dt) q₀).trans_lt hdist
                rwa [Real.dist_eq] at this
              have hdist_1 : |Dt.1 - q₀.2.1| < ν / 2 := by
                have h1 : dist Dt.1 q₀.2.1 ≤ dist Dt q₀.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
                have h2 : dist Dt q₀.2 ≤ dist (R₀, Dt) q₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
                have := (h1.trans h2).trans_lt hdist; rwa [Real.dist_eq] at this
              have hdist_2 : |Dt.2 - q₀.2.2| < ν / 2 := by
                have h1 : dist Dt.2 q₀.2.2 ≤ dist Dt q₀.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
                have h2 : dist Dt q₀.2 ≤ dist (R₀, Dt) q₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
                have := (h1.trans h2).trans_lt hdist; rwa [Real.dist_eq] at this
              let hardX : Bool := decide (D.1 = 0)
              let hardY : Bool := decide (D.2 = 0)
              obtain ⟨π', hπ'_d1, hπ'_d2, hπ'_le1, hπ'_le2, hπ'_rate⟩ :=
                proposition2_three_round_exact_zero_repair P d₁ d₂ (fun x x' => (hd₁ x x').1)
                  (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hardX hardY hpmin hdmin hPmin
                  (fun x x' hx hpos => hd₁min x x' (by simpa [hardX] using hx) hpos)
                  (fun y y' hy hpos => hd₂min y y' (by simpa [hardY] using hy) hpos) π
              have hphiStar_le_π' : phiStar P d₁ d₂ lam ≤
                  treeRate P π' + lam.1 * treeDist1 P d₁ π' + lam.2 * treeDist2 P d₂ π' := by
                have h1 : phiStar P d₁ d₂ lam ≤ phiAlt P d₁ d₂ ((q + 1) + 3) true lam :=
                  ciInf_le ⟨0, fun _ ⟨m, hm⟩ => hm ▸ hphiAlt_nn (m + 1) true hlam⟩ (q + 3)
                exact h1.trans (hphiAlt_le_tree ((q + 1) + 3) true hlam π')
              have hτ_le : (if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0) ≤
                  cardJ * (t + ν) := by
                have h1 : (if hardX then treeDist1 P d₁ π else 0) ≤ (if D.1 = 0 then 1 else 0) * (t + ν) := by
                  by_cases h : D.1 = 0
                  · simp only [hardX, h, decide_true, ite_true, one_mul]
                    have hDt1' : Dt.1 = t := by simp [Dt, h]
                    linarith [(abs_lt.mp hdist_1).1]
                  · simp [hardX, h]
                have h2 : (if hardY then treeDist2 P d₂ π else 0) ≤ (if D.2 = 0 then 1 else 0) * (t + ν) := by
                  by_cases h : D.2 = 0
                  · simp only [hardY, h, decide_true, ite_true, one_mul]
                    have hDt2' : Dt.2 = t := by simp [Dt, h]
                    linarith [(abs_lt.mp hdist_2).1]
                  · simp [hardY, h]
                dsimp only [cardJ]; linarith
              have hpsi_mono := psiRepair_mono hK1 hpmin hdmin hτ_le
              have hδ1_le : treeDist1 P d₁ π' ≤ D.1 + ν / 2 := by
                by_cases h : D.1 = 0
                · rw [hπ'_d1 (by simp [hardX, h]), h]; linarith
                · have hDt1' : Dt.1 = D.1 := by simp [Dt, h]
                  linarith [(abs_lt.mp hdist_1).1]
              have hδ2_le : treeDist2 P d₂ π' ≤ D.2 + ν / 2 := by
                by_cases h : D.2 = 0
                · rw [hπ'_d2 (by simp [hardY, h]), h]; linarith
                · have hDt2' : Dt.2 = D.2 := by simp [Dt, h]
                  linarith [(abs_lt.mp hdist_2).1]
              have hr_le : treeRate P π < rSumStar P d₁ d₂ Dt + ν := by
                have hR : rSumStar P d₁ d₂ Dt = sInf S_prev := rfl
                linarith [(abs_lt.mp hdist_r).1]
              have hl1 := mul_le_mul_of_nonneg_left hδ1_le hlam.1
              have hl2 := mul_le_mul_of_nonneg_left hδ2_le hlam.2
              simp only [Fintype.card_fin] at hπ'_rate
              linarith
            -- Let `ν = 1 / (m + 1) → 0⁺` via `continuous_psiRepair`
            have htend : Filter.Tendsto (fun m : ℕ =>
                rSumStar P d₁ d₂ Dt + (1 + (lam.1 + lam.2) / 2) * ((1 : ℝ) / ((m : ℝ) + 1)) +
                  psiRepair K pmin dminPos (cardJ * (t + (1 : ℝ) / ((m : ℝ) + 1))))
                Filter.atTop (𝓝 (rSumStar P d₁ d₂ Dt + 0 + psiRepair K pmin dminPos (cardJ * t))) := by
              have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (𝓝 0) := by
                have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
                exact h.congr fun m => by simp [Function.comp_apply, Nat.cast_add]
              have h1 := h0.const_mul (1 + (lam.1 + lam.2) / 2)
              rw [mul_zero] at h1
              have h2 := ((h0.const_add t).const_mul cardJ)
              rw [add_zero] at h2
              have h3 := ((continuous_psiRepair (pmin := pmin) (dminPos := dminPos) hKpos.le).continuousAt).tendsto.comp h2
              exact (tendsto_const_nhds.add h1).add h3
            have hle_lim := le_of_tendsto_of_tendsto tendsto_const_nhds htend
              (Filter.Eventually.of_forall fun m => hnu_lam ((1 : ℝ) / ((m : ℝ) + 1)) (by positivity))
            linarith
        let Fexact : ℝ × ℝ → (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ := fun lam z =>
          if hz : z ∈ affineSet k l then
            terminalReward P d₁ d₂ lam (probDistOfAffine hk (splitA z) hz.1) (probDistOfAffine hl (splitB z) hz.2)
          else 0
        obtain ⟨Rhat, hR, _⟩ := hCaseA_core hd Dt hDt1 hDt2 Fexact (fun lam _ z hz => by
          simp only [Fexact, simplexGrid_subset hz, dite_true]
          exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩)
        have htot_err : |Rhat - rSumStar P d₁ d₂ D| ≤ γ := by
          have htri := abs_add_le (Rhat - rSumStar P d₁ d₂ Dt) (rSumStar P d₁ d₂ Dt - rSumStar P d₁ d₂ D)
          have hsub : (Rhat - rSumStar P d₁ d₂ Dt) + (rSumStar P d₁ d₂ Dt - rSumStar P d₁ d₂ D) =
              Rhat - rSumStar P d₁ d₂ D := by ring
          rw [hsub] at htri
          have hd_abs : |rSumStar P d₁ d₂ Dt - rSumStar P d₁ d₂ D| ≤ γ / 4 := by
            rw [abs_sub_comm, abs_of_nonneg hstar_diff.1]; exact hstar_diff.2.trans hpsi_le
          linarith
        exact ⟨Rhat, htot_err, by rwa [hkaspi_eq]⟩
  · -- Part (2): Explicit Case (a) (`D₁, D₂ > 0`, `d ≥ 1`) with grid cardinality & Khachiyan bounds
    intro hd hD1_pos hD2_pos
    dsimp only
    intro Fbar hFbar
    obtain ⟨Rhat, hR, hcard⟩ := hCaseA_core hd D hD1_pos hD2_pos Fbar hFbar
    exact ⟨Rhat, hR, by rwa [hkaspi_eq], hcard, fun lam _ => khachiyan.poly_bound _ _ _⟩

end BernsteinLPAndComputability

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
